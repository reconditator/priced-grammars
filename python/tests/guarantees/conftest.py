"""Setup for the guarantee tests: the paths to `tests/grammars.py` and the oracles; the `slow` marker."""

import os
import sys

_HERE = os.path.dirname(os.path.abspath(__file__))
for _p in (_HERE, os.path.dirname(_HERE)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from conftest_l1 import pytest_configure  # noqa: E402,F401  (registers the `slow` marker)

# The battery fixtures (`grammar`, `real_grammar`) live in `tests/conftest.py`, which pytest loads for every test file
# under `tests/`, so a guarantee test keeps them in any mix of files and workers.
