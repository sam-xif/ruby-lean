"""Make `prover` importable from the tests, as bin/prove-contracts does."""

import os
import sys

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
