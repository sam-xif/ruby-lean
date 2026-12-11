"""Look for a counterexample before trying to prove anything.

Each input is run through the two programs a contract is about, under CRuby and
under the model. An input the precondition accepts and the postcondition does not
is a counterexample, and no proof is attempted. An input on which CRuby and the
model disagree is a bug in the model (AGENTS.md rule 3), and is reported as one.
"""

from __future__ import annotations

import itertools
import json
import random
import subprocess
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field

from .lean import leaves_of, run
from .paths import RUBY, RUBY_LEAN

# Values small enough that a loop bounded by one finishes quickly.
POOL = [0, 1, -1, 2, -2, 3, 5, 7, 10, -10, 64, 100, -100, 999]

# Strings: empty, one character, a space, a quote and a backslash, and longer.
STRING_POOL = ["", "a", "ab", " ", "Ruby", 'q"\\', "hello world", "zz"]

POOLS = {"Int": POOL, "String": STRING_POOL}

CRUBY = (
    "src = $stdin.read\n"
    "begin\n"
    "  v = TOPLEVEL_BINDING.eval(src)\n"
    "  print(v ? 'T' : 'F')\n"
    "rescue Exception => e\n"
    "  print('E:' + e.class.name)\n"
    "end\n"
)


def inputs(arity: int | list[str], limit: int, seed: int = 0) -> list[tuple]:
    """Small and boundary values first, then a random sample of the rest.
    `arity` is a number of Integers or a list of leaf types."""
    types = ["Int"] * arity if isinstance(arity, int) else arity
    if not types:
        return [()]
    pools = [POOLS[t] for t in types]
    every = list(itertools.product(*pools))
    if len(every) <= limit:
        return every
    head = list(itertools.product(*(p[:3] for p in pools)))
    rest = [x for x in every if x not in set(head)]
    random.Random(seed).shuffle(rest)
    return (head + rest)[:limit]


def ruby_literal(value) -> str:
    """`value` as Ruby source: an Integer, or a double-quoted String."""
    if isinstance(value, str):
        return json.dumps(value).replace("#", "\\#")
    return str(value)


def instantiate(program: str, sentinels: list, args: tuple) -> str:
    for s, a in zip(sentinels, args, strict=False):
        if isinstance(a, str):
            program = program.replace(f'"{s}"', ruby_literal(a))
        else:
            program = program.replace(str(s), str(a))
    return program


def cruby(program: str) -> str:
    """`T`, `F` or `E:<class>`: how CRuby ends the program."""
    try:
        p = run([RUBY, "-e", CRUBY], stdin=program, timeout=10)
    except subprocess.TimeoutExpired:
        return "?:timeout"
    return p.stdout.strip() or f"E:status {p.returncode}"


def model(program: str) -> str:
    """The same, for the model."""
    try:
        p = run([RUBY_LEAN, "--json"], stdin=program, timeout=60)
    except subprocess.TimeoutExpired:
        return "?:timeout"
    if p.returncode == 3:
        return "U:" + (p.stderr or p.stdout).strip().splitlines()[-1]
    try:
        obs = json.loads(p.stdout)
    except json.JSONDecodeError:
        return f"E:status {p.returncode}"
    if obs.get("timed_out"):
        return "E:timeout"
    if obs.get("exception"):
        return "E:" + str(obs["exception"]).split(":")[0].split()[0]
    return "F" if obs.get("result_repr") in ("nil", "false") else "T"


@dataclass
class Report:
    tried: int = 0
    accepted: int = 0
    counterexamples: list[dict] = field(default_factory=list)
    disagreements: list[dict] = field(default_factory=list)
    unsupported: list[str] = field(default_factory=list)

    def summary(self) -> str:
        lines = [f"{self.tried} inputs tried, {self.accepted} accepted by the precondition"]
        for c in self.counterexamples[:5]:
            lines.append(
                f"  counterexample: arguments {c['args']}: postcondition program ends {c['post']}"
            )
        for d in self.disagreements[:5]:
            lines.append(
                f"  the model and CRuby disagree on the {d['program']} program for {d['args']}: "
                f"CRuby {d['cruby']}, model {d['model']}"
            )
        for u in sorted(set(self.unsupported))[:3]:
            lines.append(f"  the model does not support: {u}")
        return "\n".join(lines)


def falsify(
    contract: dict, sentinels: list | None = None, limit: int = 40, jobs: int = 8
) -> Report:
    leaves = leaves_of(contract, sentinels)
    sentinels = [leaf["sentinel"] for leaf in leaves]
    cases = inputs([leaf["type"] for leaf in leaves], limit)

    def one(args):
        out = {"args": list(args)}
        for kind in ("pre", "post"):
            prog = instantiate(contract[f"{kind}_program"], sentinels, args)
            out[kind] = (cruby(prog), model(prog))
        return out

    report = Report()
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for r in pool.map(one, cases):
            report.tried += 1
            for kind in ("pre", "post"):
                c, m = r[kind]
                if c.startswith("?") or m.startswith("?"):
                    continue
                if m.startswith("U:"):
                    report.unsupported.append(m[2:])
                elif c != m and not (c.startswith("E:") and m.startswith("E:")):
                    report.disagreements.append(
                        {"args": r["args"], "program": kind, "cruby": c, "model": m}
                    )
            if r["pre"][0] == "T" and not r["post"][0].startswith("?"):
                report.accepted += 1
                if r["post"][0] != "T":
                    report.counterexamples.append({"args": r["args"], "post": r["post"][0]})
    return report
