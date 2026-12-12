"""Look for a counterexample before trying to prove anything.

Each input is run through the precondition and postcondition programs on the
model (`bin/ruby-lean`), the semantics the theorem is about. An input the
precondition accepts and the postcondition does not is a counterexample to the
theorem, and no proof is attempted. The model is an interpreter with no real
input or output, so this runs no uploaded code natively.

With `cruby=True` each program also runs under CRuby, and an input on which the
two disagree is a bug in the model (AGENTS.md rule 3), reported as one. That runs
the program for real, so it is for code you trust: your own, on your machine.
"""

from __future__ import annotations

import itertools
import json
import math
import random
import subprocess
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field

from .lean import leaves_of, run, stopped_from_outside
from .paths import RUBY, RUBY_LEAN

# Values small enough that a loop bounded by one finishes quickly.
POOL = [0, 1, -1, 2, -2, 3, 5, 7, 10, -10, 64, 100, -100, 999]

# Strings: empty, one character, a space, a quote and a backslash, and longer.
STRING_POOL = ["", "a", "ab", " ", "Ruby", 'q"\\', "hello world", "zz"]

# Arrays of Integers: empty, one element, sorted, reversed, with duplicates and negatives.
INT_ARRAY_POOL = [
    [],
    [0],
    [5],
    [1, 2, 3],
    [3, 2, 1],
    [2, 2],
    [-1, 0, 1],
    [5, -3, 0, 7],
    [1, 1, 2, 3, 5, 8],
]

POOLS = {"Int": POOL, "String": STRING_POOL, "IntArray": INT_ARRAY_POOL}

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
    `arity` is a number of Integers or a list of leaf types. The cost follows
    `limit`, not the number of combinations, which grows as a power of the
    number of leaves."""
    types = ["Int"] * arity if isinstance(arity, int) else arity
    if not types:
        return [()]
    pools = [POOLS[t] for t in types]
    sizes = [len(p) for p in pools]
    if math.prod(sizes) <= limit:
        return list(itertools.product(*pools))
    # Indices into the pools, which hash where an Array sample does not.
    chosen = list(itertools.islice(itertools.product(*(range(min(3, n)) for n in sizes)), limit))
    seen = set(chosen)
    rng = random.Random(seed)
    while len(chosen) < limit:
        pick = tuple(rng.randrange(n) for n in sizes)
        if pick not in seen:
            seen.add(pick)
            chosen.append(pick)
    return [tuple(p[k] for p, k in zip(pools, pick, strict=True)) for pick in chosen]


def ruby_literal(value) -> str:
    """`value` as Ruby source: an Integer, a double-quoted String, or an Array's
    elements (the program has the brackets around the sentinel)."""
    if isinstance(value, list):
        return ", ".join(str(v) for v in value)
    if isinstance(value, str):
        return json.dumps(value).replace("#", "\\#")
    return str(value)


def instantiate(program: str, sentinels: list, args: tuple) -> str:
    for s, a in zip(sentinels, args, strict=False):
        if isinstance(a, str):
            program = program.replace(f'"{s}"', ruby_literal(a))
        else:
            program = program.replace(str(s), ruby_literal(a))
    return program


def cruby(program: str) -> str:
    """`T`, `F` or `E:<class>`: how CRuby ends the program."""
    try:
        p = run([RUBY, "-e", CRUBY], stdin=program, timeout=10)
    except subprocess.TimeoutExpired:
        return "?:timeout"
    if stopped_from_outside(p.returncode):
        return "?:signal"
    return p.stdout.strip() or f"E:status {p.returncode}"


def model(program: str) -> str:
    """The same, for the model."""
    try:
        p = run([RUBY_LEAN, "--json"], stdin=program, timeout=60)
    except subprocess.TimeoutExpired:
        return "?:timeout"
    # A run stopped from outside says nothing; read as a failure it would make a
    # counterexample out of a server shutting down.
    if stopped_from_outside(p.returncode):
        return "?:signal"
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
    inconclusive: int = 0
    cruby: bool = False

    def to_json(self) -> dict:
        return {
            "tried": self.tried,
            "accepted": self.accepted,
            "inconclusive": self.inconclusive,
            "counterexamples": self.counterexamples[:20],
            "disagreements": self.disagreements[:20],
            "unsupported": sorted(set(self.unsupported))[:20],
            "engines": ["model", "cruby"] if self.cruby else ["model"],
        }

    def summary(self) -> str:
        on = "the model and CRuby" if self.cruby else "the model"
        lines = [f"{self.tried} inputs tried on {on}, {self.accepted} accepted by the precondition"]
        if self.inconclusive:
            lines.append(f"  {self.inconclusive} ran out of time")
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
    contract: dict,
    sentinels: list | None = None,
    limit: int = 40,
    jobs: int = 8,
    cruby: bool = False,
    stop=None,
) -> Report:
    """Run the contract on up to `limit` inputs. `stop()`, if given, is asked
    before each input, and ends the search early when it answers true."""
    leaves = leaves_of(contract, sentinels)
    sentinels = [leaf["sentinel"] for leaf in leaves]
    cases = inputs([leaf["type"] for leaf in leaves], limit)
    engines = (globals()["cruby"],) if cruby else ()

    def one(args):
        if stop and stop():
            return None
        out = {"args": list(args)}
        for kind in ("pre", "post"):
            prog = instantiate(contract[f"{kind}_program"], sentinels, args)
            out[kind] = (model(prog), *(e(prog) for e in engines))
        return out

    report = Report(cruby=cruby)
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for r in pool.map(one, cases):
            if r is None:
                continue
            report.tried += 1
            pre, post = r["pre"][0], r["post"][0]
            if pre.startswith("?") or (pre == "T" and post.startswith("?")):
                report.inconclusive += 1
            for kind in ("pre", "post"):
                m = r[kind][0]
                if m.startswith("U:"):
                    report.unsupported.append(m[2:])
                elif cruby:
                    c = r[kind][1]
                    if c.startswith("?") or m.startswith("?"):
                        continue
                    if c != m and not (c.startswith("E:") and m.startswith("E:")):
                        report.disagreements.append(
                            {"args": r["args"], "program": kind, "cruby": c, "model": m}
                        )
            if pre == "T" and not post.startswith("?"):
                report.accepted += 1
                if post != "T" and not post.startswith("U:"):
                    report.counterexamples.append({"args": r["args"], "post": post})
    return report
