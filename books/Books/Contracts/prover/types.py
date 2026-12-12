"""The types of a contract's object arguments, from the type checker.

A contract whose arguments are instances of the program's classes can be stated
the typed way (`Books/Contracts/Denotation.lean`) only with each object's type:
its class and the instance variables `initialize` sets, with their types
(`Checker.Ty.inst`). The program does not say them; the type checker
(`Books/TypeSoundness/`) works them out from the `sig` on `initialize`, and proves
them. So this runs the checker's own pipeline on the program, as its corpus does:

  1. `read_sigs.rb` over the definitions with their `sig`s -> the signatures
  2. `export-json` over the definitions                    -> the program
  3. `emit_deriv.rb`                                        -> a proposed derivation
  4. `validateD`, and the fields of each class's initializer
     (`Books/Contracts/CheckedTypes.lean`)

The program checked is the contract's own definitions, the program `m₀` comes from.
Steps 1-3 are untrusted, as they are for the corpus: the checker decides. The fields
are not trusted either: they choose what the statement quantifies over, and the
statement is printed in the header.

A contract is stated the typed way with object arguments only when

* the checker accepts the whole program;
* each field's type is a value that is not an object (an Integer, a Boolean, nil,
  a Symbol or a Float), so that no field can be another argument; and
* nothing in the program writes an instance variable outside an `initialize`.

The statement places each object argument in its own new object, so it says
nothing about a call whose two arguments are one object. With no field written
after `initialize`, a method cannot tell the difference; where it might, the
contract is stated the older way instead (or, if it has an Array argument, which
only the typed way can state, declined). Reasoning about objects that may be
shared would need a separation logic, which the program logic does not have yet.
"""

from __future__ import annotations

import json
import os
import re
import subprocess
import tempfile
from collections.abc import Callable
from dataclasses import dataclass

from .paths import BOOKS, EXPORT_JSON, RUBY

SCRIPTS = os.path.join(BOOKS, "Books", "TypeSoundness", "scripts")
READ_SIGS = os.path.join(SCRIPTS, "read_sigs.rb")
EMIT_DERIV = os.path.join(SCRIPTS, "emit_deriv.rb")

# Field types an object argument may have: values that are not objects.
IMMEDIATE = {
    "Checker.Ty.int": "Integer",
    "Checker.Ty.bool": "Boolean",
    "Checker.Ty.nilT": "nil",
    "Checker.Ty.sym": "Symbol",
    "Checker.Ty.float": "Float",
}


@dataclass
class Checked:
    """What the checker answered: the fields of each class it accepted, or why not."""

    fields: dict[str, list[tuple[str, str]]]  # class -> [(ivar, Checker.Ty term)]
    spines: dict[str, str]  # class -> the spine, as a Lean term
    reason: str | None = None


def _run(argv: list[str], stdin: str | None = None) -> tuple[int, str, str]:
    p = subprocess.run(argv, input=stdin, capture_output=True, text=True, check=False, timeout=300)
    return p.returncode, p.stdout, p.stderr


def parse_spine(term: str) -> list[tuple[str, str]] | None:
    """`Checker.Ty.ivarCons "@x" (T) (rest)`, as Lean prints a spine, to its fields;
    None if a field's type is not a plain constructor."""
    fields = []
    rest = term.strip()
    pat = re.compile(
        r'^Checker\.Ty\.ivarCons "(@[A-Za-z_][A-Za-z0-9_]*)" \(([A-Za-z.]+)\) \((.*)\)$'
    )
    while rest != "Checker.Ty.ivar0":
        m = pat.match(rest)
        if not m:
            return None
        fields.append((m.group(1), m.group(2)))
        rest = m.group(3)
    return fields


def check(extraction: dict, lean: Callable[[str], tuple[int, str]],
          run: Callable[..., tuple[int, str, str]] = _run) -> Checked:  # fmt: skip
    """Run the checker's pipeline on the extraction's definitions."""
    with tempfile.TemporaryDirectory() as d:
        defs = os.path.join(d, "defs.rb")
        with open(defs, "w") as fh:
            fh.write(extraction["definitions"])
        rc, sigs, err = run([RUBY, READ_SIGS], extraction["signed_definitions"])
        if rc != 0:
            return Checked({}, {}, f"the signatures cannot be read: {err.strip()[:300]}")
        rc, ast, err = run([EXPORT_JSON, defs])
        if rc != 0:
            return Checked({}, {}, f"the desugarer cannot read the program: {err.strip()[:300]}")
        sp, ap = os.path.join(d, "sigs.json"), os.path.join(d, "ast.json")
        with open(sp, "w") as fh:
            fh.write(sigs)
        with open(ap, "w") as fh:
            fh.write(ast)
        rc, out, err = run([RUBY, EMIT_DERIV, "--ast", ap, "--sigs", sp])
        if rc != 0:
            return Checked({}, {}, f"no typing derivation: {err.strip()[:300]}")
        emitted = json.loads(out)
        if emitted.get("status") != "ok":
            return Checked({}, {}, f"the type checker's front end stops: {emitted.get('why')}")
        one = os.path.join(d, "one.json")
        with open(one, "w") as fh:
            json.dump({"program": json.loads(ast), "deriv": emitted["deriv"]}, fh)
        rc, report = lean(
            "import Books.Contracts.CheckedTypes\n"
            f"#eval do IO.println (Books.Contracts.CheckedTypes.report "
            f"(← IO.FS.readFile {json.dumps(one)}))\n"
        )
    lines = report.strip().splitlines()
    if rc != 0 or not lines or lines[0] != "ACCEPTED":
        why = lines[0] if lines else report.strip()[:300]
        return Checked({}, {}, f"the type checker does not accept the program ({why})")
    fields, spines = {}, {}
    for line in lines[1:]:
        if line.startswith("FIELDS "):
            _, cls, term = line.split(" ", 2)
            spines[cls] = term
            parsed = parse_spine(term)
            if parsed is not None:
                fields[cls] = parsed
    return Checked(fields, spines)


def ident(name: str) -> str:
    return re.sub(r"[^A-Za-z0-9_]", "_", name)


def annotate(extraction: dict, lean: Callable[[str], tuple[int, str]],
             run: Callable[..., tuple[int, str, str]] = _run) -> None:  # fmt: skip
    """Give each typed contract's object arguments their types, in place. A contract
    whose objects cannot be typed loses its typed statement, with the reason in its
    warnings, or, if only that statement can state it, carries the reason as
    `typed.error`, which the header raises."""
    wanted = [c for c in extraction["contracts"] if (c.get("typed") or {}).get("objects")]
    if not wanted:
        return
    checked = check(extraction, lean, run)
    writes = extraction.get("ivar_writes", [])
    for c in wanted:
        t = c["typed"]
        reason = _mixed(t) or checked.reason or _object_problem(t["objects"], checked, writes)
        if reason:
            if t.get("required", True):
                t["error"] = reason
            else:
                c["typed"] = None
                c.setdefault("warnings", []).append(f"stated the older way: {reason}")
            continue
        args = list(t["arguments"])
        objects = []
        for o in t["objects"]:
            fs = checked.fields[o["class"]]
            leaves = [f"{ident(o['param'])}_{ident(iv[1:])}" for iv, _ in fs]
            args[o["index"]] = f'(.inst "{o["class"]}" ({checked.spines[o["class"]]}))'
            objects.append({**o, "fields": [list(f) for f in fs], "leaves": leaves})
        t["arguments"] = args
        t["objects"] = objects


def _mixed(typed: dict) -> str | None:
    """Arrays and objects in one statement: the program logic's world for object
    arguments (`HeapWorld.objects`) has no arrays yet."""
    if any(isinstance(a, str) and a.startswith("(.arrayOf") for a in typed["arguments"]):
        return (
            "it has both Array and object arguments, which the typed statement does not combine yet"
        )
    return None


def _object_problem(objects: list[dict], checked: Checked, writes: list[dict]) -> str | None:
    for o in objects:
        cls = o["class"]
        if cls not in checked.spines:
            return f"the type checker proved no fields for {cls}'s initialize"
        fs = checked.fields.get(cls)
        if fs is None or any(ty not in IMMEDIATE for _, ty in fs):
            return (f"{cls} has a field that may hold an object, and an object argument's "
                    "fields must not alias another argument")  # fmt: skip
    if writes:
        w = writes[0]
        return (f"`{w['method']}` writes an instance variable (line {w['line']}), so two "
                "arguments that are one object could behave differently")  # fmt: skip
    return None
