"""The decline record: a tier-3 program or a `fixed` regression that the model
starts to decline fails `make conformance` unless declined-baseline.json records
it, and the record may only shrink without a deliberate --save."""

import json

import pytest
from difftest.cli import main
from difftest.declines import (
    DECLINES_BASELINE,
    check_report,
    compare_declines,
    load_recorded,
    observed_declines,
    save_recorded,
)
from difftest.sources import REGRESSION_FAILURES, regression_outcome


def _row(cid, verdict, status=None, reason=None):
    prov = {} if status is None else {"status": status}
    return {"id": cid, "verdict": verdict, "provenance": prov, "reason": reason}


def _report(tmp_path, rows):
    report = tmp_path / "report"
    report.mkdir()
    (report / "cases.jsonl").write_text("".join(json.dumps(r) + "\n" for r in rows))
    return report


# ─── which declines the record covers ───────────────────────────────────────


def test_every_tier3_decline_is_covered():
    rows = [
        _row("a.rb", "agree"),
        _row("b.rb", "sut_unsupported", reason="out of fragment: Marshal"),
        _row("c.rb", "disagree"),
        _row("d.rb", "harness_error"),
    ]
    assert observed_declines(rows, "tier3") == {"b.rb": "out of fragment: Marshal"}


def test_only_fixed_regressions_are_covered():
    """An `open` case pins a wrong answer; declining it is not a lost guard."""
    rows = [
        _row("open.rb", "sut_unsupported", status="open", reason="r"),
        _row("fixed.rb", "sut_unsupported", status="fixed"),
        _row("held.rb", "agree", status="fixed"),
    ]
    assert observed_declines(rows, "regressions") == {"fixed.rb": "?"}


def test_a_declined_fixed_regression_is_reported_as_declined():
    assert regression_outcome("fixed", "sut_unsupported") == "declined"
    assert regression_outcome("open", "sut_unsupported") == "gated"
    # the regressions run itself leaves it to `difftest declines`
    assert "declined" not in REGRESSION_FAILURES


# ─── comparison with the record ─────────────────────────────────────────────


def test_an_unrecorded_decline_fails():
    result = compare_declines({"a.rb", "b.rb"}, ["a.rb"])
    assert result.failed
    assert result.new == ["b.rb"]
    assert result.gone == []


def test_a_recorded_decline_that_went_away_is_an_improvement():
    result = compare_declines(set(), ["a.rb"])
    assert not result.failed
    assert result.gone == ["a.rb"]


def test_a_missing_record_allows_no_decline(tmp_path):
    assert load_recorded(tmp_path / "missing.json", "tier3") == []


def test_save_keeps_the_other_corpus(tmp_path):
    path = tmp_path / "declined.json"
    save_recorded(path, "regressions", ["x.rb"])
    save_recorded(path, "tier3", ["b.rb", "a.rb"])
    assert json.loads(path.read_text()) == {"regressions": ["x.rb"], "tier3": ["a.rb", "b.rb"]}


def test_the_committed_record_names_known_corpora():
    data = json.loads(DECLINES_BASELINE.read_text())
    assert set(data) == {"tier3", "regressions"}
    for ids in data.values():
        assert ids == sorted(ids)


# ─── the command `make conformance` runs ────────────────────────────────────


def test_check_fails_on_a_new_decline_and_prints_the_save_command(tmp_path, capsys):
    report = _report(tmp_path, [_row("kwargs/000.rb", "sut_unsupported", reason="nope")])
    baseline = tmp_path / "declined.json"
    baseline.write_text(json.dumps({"tier3": [], "regressions": []}))

    assert check_report("tier3", report, baseline) == 1
    out = capsys.readouterr().out
    assert "DECLINES FAILED" in out
    assert "kwargs/000.rb: nope" in out
    assert f"difftest declines tier3 {report} --save" in out

    assert check_report("tier3", report, baseline, save=True) == 0
    assert json.loads(baseline.read_text())["tier3"] == ["kwargs/000.rb"]
    assert check_report("tier3", report, baseline) == 0


def test_check_reports_an_improvement(tmp_path, capsys):
    report = _report(tmp_path, [_row("a.rb", "agree")])
    baseline = tmp_path / "declined.json"
    baseline.write_text(json.dumps({"tier3": ["a.rb"]}))
    assert check_report("tier3", report, baseline) == 0
    assert "DECLINES IMPROVED -- no longer declined: a.rb" in capsys.readouterr().out


def test_check_rejects_an_unknown_corpus(tmp_path):
    with pytest.raises(ValueError, match="bootstraptest"):
        check_report("bootstraptest", tmp_path)


def test_cli_runs_the_check(tmp_path):
    report = _report(tmp_path, [_row("a.rb", "agree", status="fixed")])
    assert main(["declines", "regressions", str(report)]) == 0
