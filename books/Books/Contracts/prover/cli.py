"""prove-contracts: prove the contracts in a Ruby program, or say why not.

    bin/prove-contracts prog.rb                 # every contract in prog.rb and what it loads
    bin/prove-contracts prog.rb --method sum_to # one method
    bin/prove-contracts prog.rb --no-agent      # state and test only; re-check saved proofs
    bin/prove-contracts prog.rb --proof p.lean --method m   # check a proof you wrote

For each method with a `sig` and a `pre` or `post` block (see
books/Books/Contracts/README.md) it

  1. states the contract in Lean (books/Books/Contracts/Contract.lean),
  2. runs it on sample inputs on the model, and stops at a counterexample
     (with --cruby, under CRuby as well, and stops at a disagreement),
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

from . import lean, pipeline, types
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
    return pipeline.first_look(h)


def report(line: str) -> None:
    print(line, flush=True)


def show(event: str, data: dict) -> None:
    """A pipeline event, as a line of the command's output."""
    if event == "log":
        report(f"  {data['line']}")
    elif event == "tested":
        r = data
        on = " and CRuby" if "cruby" in r["engines"] else ""
        report(
            f"  {r['tried']} inputs tried on the model{on}, {r['accepted']} accepted by the precondition"
        )
        for c in r["counterexamples"][:5]:
            report(
                f"    counterexample: arguments {c['args']}: postcondition program ends {c['post']}"
            )
        for u in r["unsupported"][:3]:
            report(f"    the model does not support: {u}")
    elif event == "phase" and data["phase"] == "checking":
        report(f"  checking {data['what']}")
    elif event == "phase" and data["phase"] == "proving":
        report(f"  asking {data['model']} for a proof (effort {data['effort']})")
    elif event == "check" and not data["ok"]:
        report(f"  {data['what']} does not check:\n" + _indent(data["messages"]))


def prove_one(c: dict, args, srcs: dict[str, str]) -> str:
    """The contract's status (`pipeline.FINAL`)."""
    proofs = []
    if args.proof:
        with open(args.proof) as fh:
            proofs.append(("the given proof", fh.read()))
    options = pipeline.Options(
        samples=args.samples,
        test=not args.no_test,
        cruby=args.cruby,
        agent=not (args.no_agent or args.proof),
        model=args.model,
        effort=args.effort,
        max_turns=args.max_turns,
        typed=not args.untyped,
    )
    try:
        name = lean.header(c, args.sentinels, not args.untyped).name
    except lean.ContractError:
        name = None
    target = os.path.join(args.out, f"{name}.lean") if name else None
    if not args.proof and target and (old := saved_proof(target)) is not None:
        proofs.append((f"the proof saved in {rel(target)}", old))
    result = pipeline.prove_contract(c, args.sentinels, srcs, options, proofs, emit=show)
    if args.transcripts and result.transcript:
        os.makedirs(args.out, exist_ok=True)
        with open(os.path.join(args.out, f"{result.name}.transcript.json"), "w") as fh:
            fh.write(result.transcript)
    if result.status == pipeline.PROVED:
        os.makedirs(args.out, exist_ok=True)
        with open(target, "w") as fh:
            fh.write(result.lean_file)
        report(f"  PROVED: {rel(target)}")
    elif result.status == pipeline.FALSE:
        report(f"  FALSE: {result.detail}")
    elif result.status == pipeline.MODEL_BUG:
        report(f"  {result.detail}; that is a bug in the model, not a proof")
    else:
        report(f"  {result.status}: {result.detail[:1500]}")
    return result.status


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
    ap.add_argument("--no-test", action="store_true", help="skip the sample runs on the model")
    ap.add_argument(
        "--cruby",
        action="store_true",
        help="also run the samples under CRuby, and stop if it disagrees with the model "
        "(this runs the program: use it on code you trust)",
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
    ap.add_argument(
        "--untyped",
        action="store_true",
        help="state contracts with only Integer arguments the older way (Accepts), which the "
        "program logic cannot prove; by default they are stated the typed way when they can be",
    )
    ap.add_argument("--list", action="store_true", help="list the contracts and stop")
    args = ap.parse_args(argv)

    if args.proof and (not args.method or len(args.method) != 1):
        ap.error("--proof needs exactly one --method")

    result = extract(args.program)
    if not args.untyped:
        types.annotate(result, lambda text: lean.lean(text, timeout=300))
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
