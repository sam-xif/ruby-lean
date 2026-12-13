"""One contract, from its extracted form to a proof or a reason there is none.

`prove_contract` is what `bin/prove-contracts` and the contract server both run.
It

  1. states the contract in Lean (`lean.header`),
  2. runs it on sample inputs on the model (`falsify`), and stops at a
     counterexample, or, with `cruby`, at a disagreement with CRuby,
  3. checks each known proof it was given (a saved one, one sent by a client),
  4. otherwise, if allowed, asks the agent,

and reports each step to `emit(event, data)` as it happens. A run can be
cancelled from another thread with the `cancel` event: Lean processes are killed
and the agent stops before its next turn.
"""

from __future__ import annotations

import hashlib
import json
import logging
import re
import threading
import traceback
from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
from dataclasses import asdict, dataclass, field

from . import falsify, lean, skeleton

# A contract's outcome.
PROVED = "proved"
FALSE = "false"
MODEL_BUG = "model_bug"
UNPROVED = "unproved"
UNSTATABLE = "unstatable"
CANCELLED = "cancelled"
ERROR = "error"
FINAL = {PROVED, FALSE, MODEL_BUG, UNPROVED, UNSTATABLE, CANCELLED, ERROR}
# Not an outcome: a subprocess was stopped from outside, so the work is to be redone.
INTERRUPTED = "interrupted"

Emit = Callable[[str, dict], None]


@dataclass
class Options:
    samples: int = 40
    test: bool = True
    cruby: bool = False
    agent: bool = True
    model: str = "claude-opus-5-5"
    effort: str = "high"
    max_turns: int = 60
    # State a contract with only Integer arguments the typed way too (`HoldsAt`),
    # which the program logic can prove; one with an Array is always stated so.
    typed: bool = True


@dataclass
class Result:
    status: str
    detail: str = ""
    name: str | None = None
    statement_hash: str | None = None
    lean_file: str | None = None
    proof: str | None = None
    audit: str | None = None
    # The program logic's theorems the proof used (`lean.Outcome.uses`).
    uses: list[str] | None = None
    tests: dict | None = None
    turns: int = 0
    transcript: str | None = field(default=None, repr=False)

    def to_json(self) -> dict:
        out = asdict(self)
        out.pop("transcript")
        return out


def label(contract: dict) -> str:
    """`Owner.method` for a singleton method, `Owner#method` for an instance one."""
    sep = "." if contract["kind"] == "singleton" else "#"
    return f"{contract['owner']}{sep}{contract['method']}"


def statement_hash(h: lean.Header) -> str:
    """The theorem's identity: the header states it, programs included, so two
    contracts with the same header are the same theorem."""
    return hashlib.sha256(h.text.encode()).hexdigest()


def first_look(h: lean.Header) -> str:
    """Where each program first stops for the kernel: the agent's starting point.
    The three surveys run as separate Lean processes, at once."""
    if h.typed:
        codes = typed_surveys(h)
    else:
        fn = f"fun {h.binder} => " if h.params else ""
        codes = [
            f"#kernel_steps 20000 ({fn}start ({h.apply(p)}))\n" for p in ("pre", "post", "setup")
        ]
    event = lean.cancel_event()

    def survey(code: str) -> str:
        with lean.cancellation(event):
            return lean.explore(h, code)

    with ThreadPoolExecutor(max_workers=len(codes)) as pool:
        outs = list(pool.map(survey, codes))
    return "\n\n".join(
        f"```lean\n{code}```\n\nanswered:\n\n```\n{out[:2000]}\n```"
        for code, out in zip(codes, outs, strict=True)
    )


# The sample a typed survey runs on: each array argument holds these, each integer is 1.
SURVEY_ARRAY = "#[.int 1, .int 2]"


def typed_surveys(h: lean.Header) -> list[str]:
    """For a typed statement: the precondition, the call, and the postcondition
    after the call, on one sample in a world with nothing after the arguments. The
    statement's own runs have unknown arrays, and may stop sooner."""
    t = h.contract["typed"]
    _, _, arrays, args, placed = lean.typed_params(h.contract)
    # Every value the statement quantifies over is 1 here, an object's fields
    # included, and every array is `SURVEY_ARRAY`.
    one = dict.fromkeys(arrays, f"({SURVEY_ARRAY})")
    one.update({n: ".int 1" for o in lean.world_objects(h.contract) for _, n in o.fields})
    objects = [re.sub(r'"[^"]*"|[A-Za-z_][A-Za-z0-9_\']*',
                      lambda w: one.get(w.group(0), w.group(0)), p) for p in placed]  # fmt: skip
    world = f"world m₀ [{', '.join(objects)}] []"
    args = [a if a.startswith("slot m₀ ") else ".int 1" for a in args]
    arglist = f"[{', '.join(args)}]"
    pre = lean._strings(t["pre_params"])
    post = lean._strings(t["post_params"])
    called = f"(walk 20000 0 (bindIn ({world}) (argNames {len(args)}) {arglist} call)).2"
    return [
        f"#kernel_steps 20000 (bindIn ({world}) {pre} {arglist} pre)\n",
        f"#kernel_steps 20000 (bindIn ({world}) (argNames {len(args)}) {arglist} call)\n",
        f"#kernel_steps 20000 (bindIn (outcome {called}).2 {post} ({arglist} ++ [(outcome {called}).1]) post)\n",
    ]


def prove_contract(
    contract: dict,
    sentinels: list | None,
    sources: dict[str, str],
    options: Options,
    proofs: list[tuple[str, str]] = (),
    emit: Emit | None = None,
    cancel: threading.Event | None = None,
    client=None,
    known: Callable[[str], list[tuple[str, str]]] | None = None,
) -> Result:
    """Take `contract` (one entry of the extractor's output) as far as it goes.
    `proofs` are (description, Lean text) pairs to check before the agent;
    `known(statement_hash)` gives more, once the statement is known."""
    emit = emit or (lambda _event, _data: None)
    try:
        with lean.cancellation(cancel):
            result = _prove(contract, sentinels, sources, options, list(proofs), emit, cancel,
                            client, known)  # fmt: skip
    except lean.Cancelled:
        result = Result(CANCELLED, "cancelled")
    except lean.Interrupted as e:
        result = Result(INTERRUPTED, str(e))
    except Exception as e:  # any failure is this contract's outcome, not the caller's crash
        logging.getLogger(__name__).exception("proving %s failed", label(contract))
        result = Result(ERROR, f"{type(e).__name__}: {e}\n{traceback.format_exc()[-2000:]}")
    emit("result", result.to_json())
    return result


def _prove(contract, sentinels, sources, options, proofs, emit, cancel, client, known) -> Result:
    emit("phase", {"phase": "stating"})
    try:
        h = lean.header(contract, sentinels, options.typed)
    except lean.ContractError as e:
        return Result(UNSTATABLE, f"cannot state it in Lean: {e}")
    base = {"name": h.name, "statement_hash": statement_hash(h)}
    emit("stated", base)
    if known:
        proofs = proofs + list(known(base["statement_hash"]))
    for w in contract.get("warnings", []):
        emit("log", {"line": f"warning: {w}"})

    tests = None
    if options.test:
        emit("phase", {"phase": "testing"})
        found = falsify.falsify(
            contract,
            sentinels,
            limit=options.samples,
            cruby=options.cruby,
            stop=lambda: bool(cancel and cancel.is_set()),
        )
        if cancel and cancel.is_set():
            raise lean.Cancelled
        tests = found.to_json()
        emit("tested", tests)
        if found.counterexamples:
            c = found.counterexamples[0]
            return Result(FALSE, f"counterexample: arguments {c['args']}: the postcondition "
                          f"program ends {c['post']}", tests=tests, **base)  # fmt: skip
        if found.disagreements:
            d = found.disagreements[0]
            return Result(MODEL_BUG, f"the model and CRuby disagree on the {d['program']} program "
                          f"for {d['args']}: CRuby {d['cruby']}, model {d['model']}",
                          tests=tests, **base)  # fmt: skip

    failed = None
    for what, text in proofs:
        emit("phase", {"phase": "checking", "what": what})
        outcome = lean.check(h, text)
        emit("check", {"what": what, "ok": outcome.ok, "messages": outcome.messages[-3000:]})
        if outcome.ok:
            return _proved(h, text, outcome, tests, base, f"{what} checks")
        failed = (what, outcome.messages)

    # The standard proof (skeleton.py), which needs no agent when the prover can
    # write all of it; otherwise the agent starts from it.
    standard = skeleton.generate(h) if h.typed else None
    standard_messages = ""
    if standard is not None:
        emit("phase", {"phase": "checking", "what": "the standard proof"})
        if standard.holes:
            standard_messages = lean.explore(h, standard.text)
            emit("check", {"what": "the standard proof", "ok": False,
                           "messages": ("holes: " + "; ".join(standard.holes))[:3000]})  # fmt: skip
        else:
            outcome = lean.check(h, standard.text)
            emit("check", {"what": "the standard proof", "ok": outcome.ok,
                           "messages": outcome.messages[-3000:]})  # fmt: skip
            if outcome.ok:
                return _proved(h, standard.text, outcome, tests, base, "the standard proof checks")
            standard_messages = outcome.messages
        if not failed:
            failed = ("the standard proof", standard_messages)

    if not options.agent:
        if failed:
            detail = f"{failed[0]} does not check:\n{failed[1][-3000:].strip()}"
        else:
            detail = "no proof given, and the agent is off"
        return Result(UNPROVED, detail, tests=tests, **base)

    from . import agent  # imported here so stating and testing need no SDK

    emit("phase", {"phase": "proving", "model": options.model, "effort": options.effort})
    prover = agent.Prover(h, client=client, model=options.model, effort=options.effort,
                          max_turns=options.max_turns,
                          log=lambda line: emit("log", {"line": line.strip()}))  # fmt: skip
    summary = falsify_summary(tests)
    if standard is not None:
        # The agent works on what the standard proof left; the surveys would only
        # repeat what its goals show.
        message = agent.first_message(h, sources, summary, standard=(standard, standard_messages))
    else:
        message = agent.first_message(h, sources, summary, first_look(h))
    run = prover.run(message)
    transcript = agent.transcript_json(run.transcript)
    if run.proved:
        r = _proved(h, run.proof, run, tests, base, f"proved in {run.turns} turns")
        r.turns, r.transcript = run.turns, transcript
        return r
    return Result(UNPROVED, f"not proved after {run.turns} turns: {run.reason[:1500]}",
                  tests=tests, turns=run.turns, transcript=transcript, **base)  # fmt: skip


def _proved(h, proof, checked, tests, base, detail) -> Result:
    """`checked` is what accepted the proof: its audit and what it used of the logic."""
    return Result(PROVED, detail, lean_file=lean.final_file(h, proof, checked.audit),
                  proof=proof, audit=checked.audit, uses=checked.uses, tests=tests,
                  **base)  # fmt: skip


def falsify_summary(tests: dict | None) -> str:
    """The test results as the agent's first message gives them."""
    if tests is None:
        return "(not tested)"
    return json.dumps(tests, indent=1)
