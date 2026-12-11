"""prove-contracts: prove the contracts in a Ruby program, or say why not.

    bin/prove-contracts prog.rb                 # every contract in prog.rb and what it loads
    bin/prove-contracts prog.rb --method sum_to # one method
    bin/prove-contracts prog.rb --no-agent      # state and test only; re-check saved proofs
    bin/prove-contracts prog.rb --proof p.lean --method m   # check a proof you wrote

For each method with a `sig` and a `pre` or `post` block (see
books/Books/Contracts/README.md) it

  1. states the contract in Lean (books/Books/Contracts/Contract.lean),
  2. runs it on sample inputs under CRuby and the model, and stops at a
     counterexample or a disagreement,
  3. re-checks a proof saved by an earlier run, if there is one,
  4. otherwise asks Claude for a proof, checking each attempt with Lean,

and writes each proved contract to OUT/<Name>.lean, a Lean file that states the
contract, proves it, and audits the proof's axioms.

The agent uses the Anthropic API with the credentials the Anthropic SDK finds
in the environment: `ant auth login`, or ANTHROPIC_API_KEY.

Exit status: 0 every contract proved, 1 some contract not proved (or false),
2 usage, 3 the program cannot be read or linked.
"""

from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys

from . import falsify, lean
from .paths import EXTRACT, PROVED, RUBY

PROOF_START = lean.SEPARATOR
PROOF_END = "\n/-! ## The check -/"


def extract(path: str) -> dict:
    p = subprocess.run([RUBY, EXTRACT, path], capture_output=True, text=True, check=False)
    if p.returncode != 0:
        sys.stderr.write(f"prove-contracts: {p.stderr.strip() or 'the extractor failed'}\n")
        raise SystemExit(3)
    return json.loads(p.stdout)


def saved_proof(path: str) -> str | None:
    """The proof part of a file an earlier run wrote."""
    if not os.path.isfile(path):
        return None
    with open(path) as fh:
        return saved_proof_text(fh.read())


def saved_proof_text(text: str) -> str | None:
    if PROOF_START not in text or PROOF_END not in text:
        return None
    return text.split(PROOF_START, 1)[1].split(PROOF_END, 1)[0].strip() + "\n"


def rel(path: str) -> str:
    try:
        r = os.path.relpath(path)
    except ValueError:
        return path
    return path if r.startswith("..") else r


def sources(result: dict) -> dict[str, str]:
    out = {}
    for f in result["files"]:
        with open(f) as fh:
            text = fh.read()
        if "ruby-lean: contracts-runtime" not in text:
            out[rel(f)] = text
    return out


def first_look(h: lean.Header) -> str:
    fn = f"fun {h.binder} => " if h.params else ""
    code = (
        f"#kernel_steps 20000 ({fn}start ({h.apply('pre')}))\n"
        f"#kernel_steps 20000 ({fn}start ({h.apply('post')}))\n"
        f"#kernel_steps 20000 ({fn}start ({h.apply('setup')}))\n"
    )
    out = lean.explore(h, code)
    return f"```lean\n{code}```\n\nanswered:\n\n```\n{out[:6000]}\n```"


def report(line: str) -> None:
    print(line, flush=True)


def prove_one(c: dict, args, srcs: dict[str, str]) -> str:
    """The contract's status: proved, false, model-bug, unproved or unstatable."""
    sentinels = args.sentinels
    try:
        h = lean.header(c, sentinels)
    except lean.ContractError as e:
        report(f"  cannot state it in Lean: {e}")
        return "unstatable"
    target = os.path.join(args.out, f"{h.name}.lean")
    for w in c["warnings"]:
        report(f"  warning: {w}")

    if not args.no_test:
        found = falsify.falsify(c, sentinels, limit=args.samples)
        report("  " + found.summary().replace("\n", "\n  "))
        if found.counterexamples:
            report("  FALSE: the contract does not hold")
            return "false"
        if found.disagreements:
            report(
                "  the model disagrees with CRuby on this program; that is a bug in the model, not a proof"
            )
            return "model-bug"

    candidates = []
    if args.proof:
        with open(args.proof) as fh:
            candidates.append(("the given proof", fh.read()))
    elif (old := saved_proof(target)) is not None:
        candidates.append((f"the proof saved in {rel(target)}", old))
    for what, proof in candidates:
        report(f"  checking {what}")
        outcome = lean.check(h, proof)
        if outcome.ok:
            return save(h, proof, outcome.audit, target)
        report(f"  {what} no longer checks:\n" + _indent(outcome.messages[-3000:]))

    if args.no_agent or args.proof:
        return "unproved"

    from . import agent  # imported here so stating and testing need no SDK

    report(
        f"  asking {args.model} for a proof (effort {args.effort}, at most {args.max_turns} turns)"
    )
    prover = agent.Prover(h, model=args.model, effort=args.effort, max_turns=args.max_turns,
                          log=lambda m: report("  " + m))  # fmt: skip
    found_text = found.summary() if not args.no_test else "(not tested)"
    result = prover.run(agent.first_message(h, srcs, found_text, first_look(h)))
    if args.transcripts:
        os.makedirs(args.out, exist_ok=True)
        with open(os.path.join(args.out, f"{h.name}.transcript.json"), "w") as fh:
            fh.write(agent.transcript_json(result.transcript))
    if result.proved:
        return save(h, result.proof, result.audit, target)
    report(f"  not proved after {result.turns} turns: {result.reason[:1500]}")
    return "unproved"


def save(h: lean.Header, proof: str, audit: str, target: str) -> str:
    os.makedirs(os.path.dirname(target), exist_ok=True)
    with open(target, "w") as fh:
        fh.write(lean.final_file(h, proof, audit))
    report(f"  PROVED: {rel(target)}")
    return "proved"


def _indent(text: str) -> str:
    return "\n".join("    " + ln for ln in text.splitlines())


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(prog="prove-contracts", description=__doc__.split("\n\n")[0])
    ap.add_argument(
        "program", help="the Ruby file to read; what it loads with require_relative is read too"
    )
    ap.add_argument("--method", action="append", help="only this method (repeatable)")
    ap.add_argument(
        "--out", default=PROVED, help=f"where proved contracts are written (default {rel(PROVED)})"
    )
    ap.add_argument(
        "--proof", help="check this Lean proof instead of asking the agent (one --method)"
    )
    ap.add_argument(
        "--no-agent", action="store_true", help="state, test and re-check saved proofs only"
    )
    ap.add_argument(
        "--no-test", action="store_true", help="skip the sample runs under CRuby and the model"
    )
    ap.add_argument(
        "--samples", type=int, default=40, help="sample inputs per contract (default 40)"
    )
    ap.add_argument("--model", default="claude-opus-5-5")
    ap.add_argument("--effort", default="high", choices=["low", "medium", "high", "xhigh", "max"])
    ap.add_argument("--max-turns", type=int, default=60)
    ap.add_argument(
        "--transcripts", action="store_true", help="save each agent conversation beside its proof"
    )
    ap.add_argument("--list", action="store_true", help="list the contracts and stop")
    args = ap.parse_args(argv)

    if args.proof and (not args.method or len(args.method) != 1):
        ap.error("--proof needs exactly one --method")

    result = extract(args.program)
    args.sentinels = [int(s) for s in result["sentinels"]]
    report(f"read {len(result['files'])} file(s) from {rel(result['entry'])}")
    for d in result["dropped"]:
        report(f"  not part of the definitions: {rel(d['file'])}:{d['line']}: {d['source']}")
    for d in result["declined"]:
        report(f"declined {d['method']} ({rel(d['file'])}:{d['line']}): {d['reason']}")

    contracts = [c for c in result["contracts"] if not args.method or c["method"] in args.method]
    if args.method and not contracts:
        report(f"no contract on {', '.join(args.method)}")
        return 1
    if args.list:
        for c in contracts:
            report(f"{c['owner']}.{c['method']}  {rel(c['file'])}:{c['line']}")
        return 0

    srcs = sources(result)
    status = {}
    for c in contracts:
        report(
            f"\n{c['owner']}{'.' if c['kind'] == 'singleton' else '#'}{c['method']} ({rel(c['file'])}:{c['line']})"
        )
        status[c["method"]] = prove_one(c, args, srcs)

    report("\n" + ", ".join(f"{m}: {s}" for m, s in status.items()))
    ok = all(s == "proved" for s in status.values()) and not result["declined"]
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
