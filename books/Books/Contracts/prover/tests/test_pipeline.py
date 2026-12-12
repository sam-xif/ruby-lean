"""`pipeline.prove_contract` with Lean, the model and the agent scripted."""

from __future__ import annotations

import threading
from types import SimpleNamespace as NS
from unittest import mock

import pytest
from prover import falsify, lean, pipeline

CONTRACT = {"owner": "M", "method": "inc", "kind": "singleton", "warnings": ["post: calls `x`"]}
HEADER = lean.Header("MInc", ["n"], ["1"], "HEADER", CONTRACT)
CLEAN = falsify.Report(tried=3, accepted=3)


def run(proofs=(), options=None, tests=CLEAN, check=None, known=None, cancel=None):
    events = []
    with (
        mock.patch.object(lean, "header", return_value=HEADER),
        mock.patch.object(falsify, "falsify", return_value=tests),
        mock.patch.object(
            lean, "check", side_effect=check or (lambda h, p: lean.Outcome(False, "nope"))
        ),
    ):
        result = pipeline.prove_contract(
            CONTRACT, None, {}, options or pipeline.Options(agent=False), list(proofs),
            emit=lambda e, d: events.append((e, d)), cancel=cancel, known=known,
        )  # fmt: skip
    return result, events


def test_a_known_proof_that_checks():
    def ok(h, p):
        return lean.Outcome(p == "good", "", "AUDIT", ["back_seq_one"])

    result, events = run([("mine", "bad")], check=ok, known=lambda h: [("stored", "good")])
    assert result.status == pipeline.PROVED
    assert result.detail == "stored checks"
    assert (result.audit, result.uses) == ("AUDIT", ["back_seq_one"])
    assert result.statement_hash == pipeline.statement_hash(HEADER)
    assert [e for e, _ in events] == ["phase", "stated", "log", "phase", "tested", "phase",
                                      "check", "phase", "check", "result"]  # fmt: skip


def test_the_typed_option_reaches_the_statement():
    with mock.patch.object(lean, "header", side_effect=lean.ContractError("x")) as hd:
        pipeline.prove_contract(CONTRACT, [1], {}, pipeline.Options(agent=False, typed=True))
    assert hd.call_args[0] == (CONTRACT, [1], True)


def test_a_failed_check_says_why():
    result, _ = run([("the proof sent with the job", "bad")])
    assert result.status == pipeline.UNPROVED
    assert result.detail == "the proof sent with the job does not check:\nnope"
    result, _ = run()
    assert result.detail == "no proof given, and the agent is off"


def test_counterexamples_and_disagreements_stop_before_proving():
    false = falsify.Report(tried=1, accepted=1, counterexamples=[{"args": [0], "post": "F"}])
    result, events = run([("p", "x")], tests=false)
    assert result.status == pipeline.FALSE
    assert "check" not in [e for e, _ in events]
    bug = falsify.Report(
        tried=1, disagreements=[{"args": [0], "program": "post", "cruby": "T", "model": "F"}]
    )
    assert run(tests=bug)[0].status == pipeline.MODEL_BUG


def test_cancelled_interrupted_and_failing_runs():
    event = threading.Event()
    event.set()
    assert run([("p", "x")], cancel=event)[0].status == pipeline.CANCELLED

    def interrupted(h, p):
        raise lean.Interrupted("Lean was stopped by signal 15")

    result, events = run([("p", "x")], check=interrupted)
    assert result.status == pipeline.INTERRUPTED
    assert events[-1][0] == "result"

    def broken(h, p):
        raise RuntimeError("boom")

    result, _ = run([("p", "x")], check=broken)
    assert result.status == pipeline.ERROR
    assert "RuntimeError: boom" in result.detail


def test_unstatable():
    with mock.patch.object(lean, "header", side_effect=lean.ContractError("no")):
        result = pipeline.prove_contract(CONTRACT, None, {}, pipeline.Options(agent=False))
    assert result.status == pipeline.UNSTATABLE


@pytest.mark.parametrize(
    ("returncode", "outside"), [(-15, True), (-9, True), (-24, False), (1, False)]
)
def test_signals_from_outside(returncode, outside):
    assert lean.stopped_from_outside(returncode) is outside


def test_a_killed_model_run_is_not_a_counterexample():
    with mock.patch.object(falsify, "run", return_value=NS(returncode=-15, stdout="", stderr="")):
        assert falsify.model("x") == "?:signal"
        assert falsify.cruby("x") == "?:signal"
    killed = NS(returncode=-15, stdout="", stderr="", args=["ruby-lean"])
    with mock.patch.object(lean, "run", return_value=killed), pytest.raises(lean.Interrupted):
        lean.export_json("1")


def test_labels():
    assert pipeline.label(CONTRACT) == "M.inc"
    assert pipeline.label({**CONTRACT, "kind": "instance"}) == "M#inc"
    assert pipeline.falsify_summary(None) == "(not tested)"


TYPED = lean.Header("MInc", ["n"], ["1"], "HEADER", {**CONTRACT, "invariants": []}, typed=True)


def test_the_standard_proof_needs_no_agent():
    from prover import skeleton

    def ok(h, p):
        return lean.Outcome(p == "STANDARD", "", "AUDIT", ["back_call"])

    with (
        mock.patch.object(lean, "header", return_value=TYPED),
        mock.patch.object(falsify, "falsify", return_value=CLEAN),
        mock.patch.object(lean, "check", side_effect=ok),
        mock.patch.object(skeleton, "generate", return_value=skeleton.Skeleton("STANDARD")),
    ):
        result = pipeline.prove_contract(CONTRACT, None, {}, pipeline.Options(agent=False))
    assert result.status == pipeline.PROVED
    assert result.detail == "the standard proof checks"
    assert result.proof == "STANDARD"


def test_a_standard_proof_with_holes_goes_to_the_agent_as_it_is():
    from prover import agent, skeleton

    sk = skeleton.Skeleton("def result : Value := sorry", ["`result`: the method's answer (x)"])
    seen = {}

    class FakeProver:
        def __init__(self, *a, **kw):
            pass

        def run(self, message):
            seen["message"] = message
            return agent.Result(False, reason="gave up")

    with (
        mock.patch.object(lean, "header", return_value=TYPED),
        mock.patch.object(falsify, "falsify", return_value=CLEAN),
        mock.patch.object(skeleton, "generate", return_value=sk),
        mock.patch.object(lean, "explore", return_value="error: declaration uses 'sorry'"),
        mock.patch.object(agent, "Prover", FakeProver),
        mock.patch.object(pipeline, "first_look", side_effect=AssertionError("no surveys")),
    ):
        result = pipeline.prove_contract(TYPED.contract, None, {}, pipeline.Options(agent=True))
    assert result.status == pipeline.UNPROVED
    m = seen["message"]
    assert "## The prover's proof" in m
    assert "* `result`: the method's answer (x)" in m
    assert "def result : Value := sorry" in m
    assert "declaration uses 'sorry'" in m
