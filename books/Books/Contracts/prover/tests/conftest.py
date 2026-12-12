"""Make `prover` importable from the tests, as bin/prove-contracts does."""

import os
import sys

import pytest

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))


@pytest.fixture(autouse=True)
def compiled_headers(tmp_path, monkeypatch):
    """Compiled headers go to a temporary folder, never to the books' `.lake`."""
    from prover import lean

    monkeypatch.setattr(lean, "HEADERS", str(tmp_path / "headers"))
