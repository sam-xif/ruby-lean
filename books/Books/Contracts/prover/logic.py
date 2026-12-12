"""The program logic (`Books/ProgramLogic/`), as the agent's prompt gives it.

The index is read from the logic's own files each time, so a rule added to the
registry, or a lemma added for `derive_triple`, is in the prompt with no change
here:

  * the rules: the names `Registry.lean` lists, each with the file that defines it;
  * the lemmas `derive_triple` applies (`@[triple_rule]` in `Tactic/Backward.lean`),
    with their statements: what a derivation is built from;
  * the facts a rule needs of the world (`@[triple_fact]`), which the agent proves
    and puts in the context before calling the tactic.
"""

from __future__ import annotations

import os
import re

from .paths import BOOKS

LOGIC = os.path.join(BOOKS, "Books", "ProgramLogic")


def _read(*parts: str) -> str:
    with open(os.path.join(LOGIC, *parts)) as fh:
        return fh.read()


def registry() -> list[str]:
    """The rules' Lean names, in the order `Registry.lean` lists them."""
    m = re.search(r"def registry : List Rule :=\s*\[(.*?)\]", _read("Registry.lean"), re.DOTALL)
    if m is None:
        raise ValueError("Registry.lean has no `def registry : List Rule := [...]`")
    return [n.strip() for n in m.group(1).replace("\n", " ").split(",") if n.strip()]


def rule_files() -> dict[str, str]:
    """Each rule's Lean name, and the file under `Books/ProgramLogic/` that defines it."""
    out = {}
    for name in sorted(os.listdir(os.path.join(LOGIC, "Rules"))):
        if not name.endswith(".lean"):
            continue
        for rule in re.findall(r"^def (\S+) : Rule where", _read("Rules", name), re.MULTILINE):
            out[rule] = f"Rules/{name}"
    return out


def backward_lemmas() -> list[tuple[str, str]]:
    """The lemmas `derive_triple` applies: each name, and its statement as written."""
    text = _read("Tactic", "Backward.lean")
    found = re.findall(r"^@\[triple_rule\] theorem (\S+)(.*?):=", text, re.MULTILINE | re.DOTALL)
    return [(name, " ".join(stmt.split())) for name, stmt in found]


def facts() -> list[str]:
    """The definitions labelled `@[triple_fact]`: what a rule needs of the world."""
    text = _read("Tactic", "Backward.lean")
    return [n for line in re.findall(r"^attribute \[triple_fact\] (.*)$", text, re.MULTILINE)
            for n in line.split()]  # fmt: skip


def index() -> str:
    """The rules, the lemmas `derive_triple` uses and the facts, as Markdown."""
    files = rule_files()
    rules = "\n".join(f"  * `{r}` ({files.get(r, '?')})" for r in registry())
    lemmas = "\n".join(f"theorem {name} {stmt}" for name, stmt in backward_lemmas())
    return f"""The registry's rules (`Books/ProgramLogic/Registry.lean`), each with its
soundness proof in the file named:

{rules}

What `derive_triple` applies (`Books/ProgramLogic/Tactic/Backward.lean`). Each is
one rule, stated backwards: its conclusion is a triple with an unknown
precondition, so the tactic can work from the postcondition back. In those after
`back_args_cons`, `J` is a judgment closed under the registry
(`hJ : Closed registry J`, which is how `Derivable` reads) and `W` the world. A
premise whose
type is one of the facts {", ".join(f"`{f}`" for f in facts())} must be a
hypothesis when the tactic runs: prove it, then `have := …` it.

```lean
{lemmas}
```"""
