"""The program logic's index for the agent's prompt, read from the logic's files."""

from __future__ import annotations

import pytest
from prover import logic


def test_every_registered_rule_has_its_file():
    rules = logic.registry()
    files = logic.rule_files()
    assert {"conseq", "if_else", "int_binop", "method_call"} <= set(rules)
    assert set(rules) <= set(files)
    assert files["method_call"] == "Rules/Call.lean"


def test_backward_lemmas_and_facts():
    lemmas = dict(logic.backward_lemmas())
    assert "back_call" in lemmas
    assert lemmas["back_seq_one"].endswith(": J W P (.seq [e]) Q")
    assert "\n" not in lemmas["back_call"]
    assert {"IntBinop", "TopConst", "Spec"} <= set(logic.facts())


def test_the_index_lists_them_all():
    text = logic.index()
    for rule in logic.registry():
        assert f"* `{rule}` (Rules/" in text
    for name, _ in logic.backward_lemmas():
        assert f"theorem {name} " in text
    assert "`IntBinop`, `TopConst`, `Spec`" in text


def test_a_registry_that_cannot_be_read(monkeypatch):
    monkeypatch.setattr(logic, "_read", lambda *parts: "no registry here")
    with pytest.raises(ValueError, match="has no"):
        logic.registry()
