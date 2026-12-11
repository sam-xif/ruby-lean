"""Where the prover finds the rest of the repository."""

from __future__ import annotations

import os

HERE = os.path.dirname(os.path.abspath(__file__))
CONTRACTS = os.path.dirname(HERE)
BOOKS = os.path.dirname(os.path.dirname(CONTRACTS))
ROOT = os.path.dirname(BOOKS)

RUBY = os.environ.get("RUBY", "ruby")
RUBY_LEAN = os.path.join(ROOT, "bin", "ruby-lean")
EXPORT_JSON = os.path.join(ROOT, "desugar", "bin", "export-json")
EXTRACT = os.path.join(CONTRACTS, "extract", "bin", "extract-contracts")
PROVED = os.path.join(CONTRACTS, "Proved")
