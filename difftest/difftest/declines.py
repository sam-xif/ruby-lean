"""The programs the model is allowed to decline, and the check that holds it there.

`make conformance` replays two corpora whose programs the model is expected to
run: the hand-written adversarial programs (`corpus/tier3/`) and the `fixed`
cases of the regressions corpus (`corpus/regressions/`). A run of either fails
on a disagreement. Without this check it would not fail if the model started to
*decline* one of those programs (verdict `sut_unsupported`): the program would
stop testing anything, and the run would stay green.

`declined-baseline.json` records, per corpus, the programs the model declines
today. A run passes only if every program it declines is recorded there. A
recorded program the model no longer declines is an improvement: the check
says so and prints the command that records the shorter list. Recording a new
decline uses the same command, and `scripts/check-not-weakened.py` fails a
change whose list grew, so that a new decline needs a maintainer's review.
"""

from __future__ import annotations

import json
from collections.abc import Iterable
from dataclasses import dataclass
from pathlib import Path

BASE = Path(__file__).resolve().parents[1]  # difftest/
DECLINES_BASELINE = BASE / "declined-baseline.json"

# corpus name -> which of its cases the record covers. In the regressions corpus
# an `open` case pins a known wrong answer, and a decline there turns the wrong
# answer into a refusal; only a `fixed` case is expected to keep agreeing.
DECLINE_CORPORA = ("tier3", "regressions")

SUT_UNSUPPORTED = "sut_unsupported"


def is_guarded(row: dict, corpus: str) -> bool:
    """Whether the record covers this case of a report's cases.jsonl."""
    if corpus == "regressions":
        return row.get("provenance", {}).get("status") == "fixed"
    return True


def observed_declines(rows: Iterable[dict], corpus: str) -> dict[str, str]:
    """The guarded cases a run declined, with the model's reason for each."""
    return {
        row["id"]: row.get("reason") or "?"
        for row in rows
        if row.get("verdict") == SUT_UNSUPPORTED and is_guarded(row, corpus)
    }


@dataclass(frozen=True)
class DeclineCheck:
    new: list[str]  # declined now and not recorded: the check fails
    gone: list[str]  # recorded and no longer declined: an improvement to record

    @property
    def failed(self) -> bool:
        return bool(self.new)


def compare_declines(observed: Iterable[str], recorded: Iterable[str]) -> DeclineCheck:
    observed, recorded = set(observed), set(recorded)
    return DeclineCheck(new=sorted(observed - recorded), gone=sorted(recorded - observed))


def load_recorded(path: Path, corpus: str) -> list[str]:
    """The recorded declines of one corpus. A missing file or corpus records
    none, which is the strictest reading."""
    if not path.exists():
        return []
    return list(json.loads(path.read_text()).get(corpus, []))


def save_recorded(path: Path, corpus: str, declined: Iterable[str]) -> None:
    data = json.loads(path.read_text()) if path.exists() else {}
    data[corpus] = sorted(declined)
    path.write_text(json.dumps(dict(sorted(data.items())), indent=2) + "\n")


def read_report(report: Path) -> list[dict]:
    return [json.loads(line) for line in (report / "cases.jsonl").read_text().splitlines() if line]


def check_report(
    corpus: str, report: Path, baseline: Path = DECLINES_BASELINE, save: bool = False
) -> int:
    """Compare a run's declines with the record; print the result; 0 or 1."""
    if corpus not in DECLINE_CORPORA:
        raise ValueError(f"unknown corpus {corpus!r}; expected one of {DECLINE_CORPORA}")
    declined = observed_declines(read_report(report), corpus)
    save_cmd = f"cd difftest && uv run difftest declines {corpus} {report} --save"

    if save:
        save_recorded(baseline, corpus, declined)
        print(f"{corpus}: recorded {len(declined)} declined programs in {baseline.name}")
        return 0

    result = compare_declines(declined, load_recorded(baseline, corpus))
    print(f"{corpus}: the model declines {len(declined)} programs the record covers")
    if result.failed:
        print(f"\nDECLINES FAILED -- the model now declines {len(result.new)} {corpus} programs:")
        for cid in result.new:
            print(f"  {cid}: {declined[cid]}")
        print(
            "A declined program no longer tests anything. Make the model run it again, or,"
            f" if the decline is intended, record it in {baseline.name}:\n  {save_cmd}"
        )
        return 1
    if result.gone:
        print(f"\nDECLINES IMPROVED -- no longer declined: {', '.join(result.gone)}")
        print(f"  Record it: {save_cmd}")
    return 0
