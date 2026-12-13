"""The world's facts a typed header states (`world.py`), with Lean scripted."""

from __future__ import annotations

import re

from prover import world

BODY = 'RubyCore.Expr.send\n  (some (RubyCore.Expr.var (RubyCore.VarKind.lvar) "arr"))\n  "push" [] none'
PROBE_OUT = f'BODY\n{BODY}\nPARAMS [RubyCore.Param.req "arr", RubyCore.Param.req "x"]\n'


def contract(owner="Lists", array=True):
    leaves = [{"name": "arr", "type": "IntArray" if array else "Int"}, {"name": "x", "type": "Int"}]
    return {"owner": owner, "method": "add", "params": ["arr", "x"], "leaves": leaves}


def names(text: str) -> list[str]:
    return re.findall(r"^theorem (\S+)", text, re.MULTILINE)


def test_candidates_come_from_the_programs():
    texts = ['"push" "<" "last" "==" "equal?"']
    got = [f.statement for f in world.candidates(contract(), texts, BODY)]
    assert got[0] == "Checker.Soundness.rootCleanB m₀ = true"
    assert '"Lists" = some ownerV' in got[1]
    assert '"add" [a0, a1] none []' in got[2]
    assert ["<" in g and "compare x y == .lt" in g for g in got].count(True) == 1
    assert any('"push" [.int n]' in g for g in got)
    assert any('"last" []' in g and "xs.back?.getD .nil" in g for g in got)
    assert any('"equal?" [slot m₀ 0]' in g for g in got)
    assert not any('"+"' in g or '"size"' in g for g in got)
    # Without an array argument there are no Array facts; without the body, no entry;
    # for a nested owner, no constant or entry.
    assert len(world.candidates(contract(array=False), texts, BODY)) == 5
    assert len(world.candidates(contract(), texts, None)) == 7
    assert len(world.candidates(contract(owner="A::B"), texts, BODY)) == 6


def test_paths_and_the_block():
    assert [world.path(i, 3) for i in range(3)] == [
        "world_dispatch.1", "world_dispatch.2.1", "world_dispatch.2.2"]  # fmt: skip
    facts = world.candidates(contract(), ['"push"'], BODY)
    text = world.block(contract(), BODY, facts)
    assert names(text) == ["world_dispatch", "rootClean_world", "rootClean_grow", "owner_const", "method_entry",
                           "push_spec"]  # fmt: skip
    assert "def methBody : Expr :=\n  RubyCore.Expr.send\n" in text
    assert "push_spec_of world_dispatch.2.2.2" in text
    assert "  | [a0, a1], _ =>" in text
    assert "exact world_dispatch.2.2.1 m site a0 a1 extra" in text
    one = world.block(contract(owner="A::B"), None, facts[:1])
    assert "refine" not in one
    assert "rootCleanB_sound world_dispatch)" in one
    assert "ownerV" not in one


def test_a_method_without_parameters():
    entry = world.method_entry("f", [])
    assert "(m : Machine) (site : SendSite) (extra" in entry.statement
    assert "exact R m site extra" in entry.instance("R")


def test_the_body_probe():
    assert '"add" with' in world.body_probe(contract(), "def m₀ : Machine := M", "D")
    assert world.parse_body(PROBE_OUT, ["arr", "x"]) == BODY
    assert world.parse_body(PROBE_OUT, ["arr"]) is None
    assert world.parse_body("NONE", ["arr", "x"]) is None


class FakeLean:
    """Answers the probe, then fails any file that contains one of `bad`, at its
    line; `broken` fails every file after the probe."""

    def __init__(self, *bad, probe=PROBE_OUT, broken=False):
        self.bad, self.probe, self.broken = bad, probe, broken
        self.files: list[str] = []

    def __call__(self, text):
        self.files.append(text)
        if text.startswith("import Books.Contracts.MachineTerm"):
            return 0, self.probe
        if self.broken:
            return 1, "out of memory"
        for i, line in enumerate(text.splitlines(), 1):
            if any(b in line for b in self.bad):
                return 1, f"Proof.lean:{i}:2: error: no"
        return 0, ""


def generate(fake, texts=('"push" "last"',)):
    return world.generate(contract(), "HEADER\n", "end X\n", "def m₀ : Machine := M", "DEFS",
                          list(texts), fake)  # fmt: skip


def test_every_candidate_checks():
    fake = FakeLean()
    text = generate(fake)
    assert names(text) == ["world_dispatch", "rootClean_world", "rootClean_grow", "owner_const", "method_entry",
                           "push_spec", "last_spec"]  # fmt: skip
    assert len(fake.files) == 2
    assert fake.files[1].startswith("HEADER\n\n/-! ## The world's facts")


def test_a_candidate_that_fails_is_left_out():
    fake = FakeLean('"last" [] none [] =')
    text = generate(fake)
    assert names(text) == ["world_dispatch", "rootClean_world", "rootClean_grow", "owner_const", "method_entry",
                           "push_spec"]  # fmt: skip
    # The probe, the whole block, the candidates alone, and the block again.
    assert len(fake.files) == 4
    assert "theorem world_candidate_4 :" in fake.files[2]


def test_without_a_body_or_any_fact():
    assert "method_entry" not in generate(FakeLean(probe="NONE"))
    assert generate(FakeLean(broken=True)) == ""
    assert generate(FakeLean("theorem")) == ""
    # A block that fails though each candidate checks alone is left out too.
    fake = FakeLean()
    calls = iter([(0, PROBE_OUT), (1, "x:1:1: error: a"), (0, ""), (1, "x:1:1: error: b")])
    assert world.generate(contract(), "H\n", "end\n", "M", "D", [], lambda t: next(calls)) == ""
    assert fake.files == []


# ── object arguments ─────────────────────────────────────────────────────────

OBJS = [world.Obj(0, "Point", [("@x", "p_x"), ("@y", "p_y")]),
        world.Obj(1, "Point", [("@x", "q_x"), ("@y", "q_y")])]  # fmt: skip
READERS_FOUND = {("Point", "x"): "@x", ("Point", "y"): "@y"}
DOT_BODY = (
    'RubyCore.Expr.send\n  (some (RubyCore.Expr.send (some (RubyCore.Expr.var (RubyCore.VarKind.lvar) "p")) "x" [] none))\n'
    '  "*"\n  [RubyCore.Expr.send (some (RubyCore.Expr.var (RubyCore.VarKind.lvar) "q")) "x" [] none]\n  none'
)


def dot_contract():
    return {"owner": "Plane", "method": "dot", "params": ["p", "q"], "leaves": []}


def test_the_methods_a_program_sends():
    assert world.method_names([DOT_BODY]) == ["*", "x"]


def test_the_probe_asks_about_the_objects_methods():
    probe = world.body_probe(dot_contract(), "def m₀ : Machine := M", "D", [("Point", "x")])
    assert 'classNamed? m₀.heap "Point"' in probe
    assert '"METHOD Point x "' in probe
    out = (f"BODY\n{DOT_BODY}\nPARAMS [RubyCore.Param.req \"p\", RubyCore.Param.req \"q\"]\n"
           'METHOD Point x RubyCore.Expr.var (RubyCore.VarKind.ivar) "@x"\n'
           "METHOD Point move RubyCore.Expr.nil\nNOPE\n")  # fmt: skip
    assert world.parse_body(out, ["p", "q"]) == DOT_BODY
    assert world.parse_readers(out) == {("Point", "x"): "@x"}


def test_object_facts():
    facts = world.candidates(dot_contract(), [DOT_BODY], DOT_BODY, READERS_FOUND, OBJS)
    entries = [f for f in facts if getattr(f, "reader", None)]
    # `x` is called, and both arguments are Points: one fact for the class, with
    # the receiver at any id. `y` is not called.
    assert [f.reader for f in entries] == [("Point", "x", "@x")]
    assert 'OfClass (grownHeap m₀.heap extra) o (classIdOf m₀ "Point") →' in entries[0].statement
    assert '(.ref o) site "x" []' in entries[0].statement
    assert entries[0].tactic == "ref_dispatch"
    text = world.block(dot_contract(), DOT_BODY, facts, OBJS)
    placement = "{p_x p_y q_x q_y : Value} (P : Placement m₀ (argObjects p_x p_y q_x q_y))"
    assert f"abbrev ObjWorld {placement} : Assn :=" in text
    assert "PlacedWorld m₀.heap (P.ids.zip (argObjects p_x p_y q_x q_y))" in text
    assert f"theorem reader_x {placement} :" in text
    assert "(s, g.2) ∈ [(P.arg 0, p_x), (P.arg 1, q_x)]" in text
    assert "P.ofClass_arg hw (i := 1) (by simp) rfl rfl rfl" in text
    assert "argObjects (" not in text  # the statement defines it
    assert "slot m₀" not in text
    assert "reader_y" not in text


def test_objects_reach_the_facts_through_generate():
    out = (f"BODY\n{DOT_BODY}\nPARAMS [RubyCore.Param.req \"p\", RubyCore.Param.req \"q\"]\n"
           'METHOD Point x RubyCore.Expr.var (RubyCore.VarKind.ivar) "@x"\n')  # fmt: skip
    fake = FakeLean(probe=out)
    text = world.generate(dot_contract(), "HEADER\n", "end X\n", "def m₀ : Machine := M", DOT_BODY,
                          [], fake, OBJS)  # fmt: skip
    assert "theorem reader_x" in text
    assert "#eval IO.println (match lookupInChain" in fake.files[0]
