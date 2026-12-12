"""The object arguments' types, from the type checker (`types.py`), with the
checker's pipeline scripted."""

from __future__ import annotations

import json

from prover import types

SPINE = 'Checker.Ty.ivarCons "@x" (Checker.Ty.int) (Checker.Ty.ivarCons "@y" (Checker.Ty.int) (Checker.Ty.ivar0))'


def extraction(objects=None, required=False, writes=()):
    typed = {
        "required": required,
        "arguments": [None, ".int"],
        "objects": objects
        if objects is not None
        else [{"index": 0, "param": "p", "class": "Point"}],
    }
    return {
        "definitions": "class Point\nend\n",
        "signed_definitions": "class Point\nend\n",
        "ivar_writes": list(writes),
        "contracts": [{"method": "f", "params": ["p", "n"], "typed": typed, "warnings": []}],
    }


class Pipeline:
    """Answers the three scripts, then the checker's report."""

    def __init__(self, fail=None, emitted=None, report=None):
        self.fail = fail
        self.emitted = emitted or {"status": "ok", "deriv": {"rule": "seq"}}
        self.report = report if report is not None else f"ACCEPTED\nFIELDS Point {SPINE}\n"
        self.calls: list[list[str]] = []
        self.lean_files: list[str] = []

    def run(self, argv, stdin=None):
        self.calls.append(argv)
        script = argv[1] if len(argv) > 1 else argv[0]
        if self.fail and self.fail in " ".join(argv):
            return 1, "", "it broke"
        if script.endswith("read_sigs.rb"):
            return 0, '{"sigs": []}', ""
        if script.endswith("emit_deriv.rb"):
            return 0, json.dumps(self.emitted), ""
        return 0, '{"v": 1}', ""  # export-json

    def lean(self, text):
        self.lean_files.append(text)
        return 0, self.report


def test_spines():
    assert types.parse_spine(SPINE) == [("@x", "Checker.Ty.int"), ("@y", "Checker.Ty.int")]
    assert types.parse_spine("Checker.Ty.ivar0") == []
    nested = (
        'Checker.Ty.ivarCons "@p" (Checker.Ty.inst "Point" (Checker.Ty.ivar0)) (Checker.Ty.ivar0)'
    )
    assert types.parse_spine(nested) is None


def test_an_accepted_program_gives_each_object_its_type():
    pipe = Pipeline()
    e = extraction()
    types.annotate(e, pipe.lean, pipe.run)
    t = e["contracts"][0]["typed"]
    assert t["arguments"] == [f'(.inst "Point" ({SPINE}))', ".int"]
    assert t["objects"][0]["fields"] == [["@x", "Checker.Ty.int"], ["@y", "Checker.Ty.int"]]
    assert t["objects"][0]["leaves"] == ["p_x", "p_y"]
    # The checker reads the signed definitions; the program it checks is the definitions.
    assert pipe.calls[0][1].endswith("read_sigs.rb")
    assert pipe.calls[1][1].endswith("defs.rb")
    assert "Books.Contracts.CheckedTypes.report" in pipe.lean_files[0]


def test_without_objects_nothing_runs():
    pipe = Pipeline()
    e = extraction(objects=[])
    types.annotate(e, pipe.lean, pipe.run)
    assert pipe.calls == []


def reason(pipe, **kw):
    e = extraction(**kw)
    types.annotate(e, pipe.lean, pipe.run)
    c = e["contracts"][0]
    assert c["typed"] is None
    return c["warnings"][-1]


def test_a_program_the_checker_does_not_type_is_stated_the_older_way():
    assert "signatures cannot be read" in reason(Pipeline(fail="read_sigs"))
    assert "desugarer cannot read" in reason(Pipeline(fail="export-json"))
    assert "no typing derivation" in reason(Pipeline(fail="emit_deriv"))
    blocked = Pipeline(emitted={"status": "blocked", "why": "a constant outside the top level"})
    assert "front end stops: a constant outside the top level" in reason(blocked)
    assert "does not accept the program (REJECTED)" in reason(Pipeline(report="REJECTED"))
    assert "no fields for Point" in reason(Pipeline(report="ACCEPTED\n"))


def test_when_aliasing_could_matter_it_is_stated_the_older_way():
    nested = 'Checker.Ty.ivarCons "@p" (Checker.Ty.cls "String") (Checker.Ty.ivar0)'
    assert "may hold an object" in reason(Pipeline(report=f"ACCEPTED\nFIELDS Point {nested}\n"))
    writes = [{"method": "move", "file": "a.rb", "line": 12}]
    assert "`move` writes an instance variable (line 12)" in reason(Pipeline(), writes=writes)


def test_a_contract_only_the_typed_way_can_state_carries_the_reason():
    e = extraction(required=True)
    pipe = Pipeline(report="REJECTED")
    types.annotate(e, pipe.lean, pipe.run)
    assert "does not accept" in e["contracts"][0]["typed"]["error"]


def test_arrays_and_objects_together_are_not_combined_yet():
    e = extraction(required=True)
    e["contracts"][0]["typed"]["arguments"] = [None, "(.arrayOf .int)"]
    pipe = Pipeline()
    types.annotate(e, pipe.lean, pipe.run)
    assert "both Array and object arguments" in e["contracts"][0]["typed"]["error"]
