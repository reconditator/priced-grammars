"""Suite-wide test setup: one math thread per parallel test worker.

Under `pytest -n K` each worker process would otherwise let NumPy's linear algebra start a thread per core, and
`K` workers then compete for `K ×` the machine. When the process is an xdist worker (`PYTEST_XDIST_WORKER` is set
before this file is imported), the BLAS/OpenMP pools are capped at one thread unless the caller set them. A serial
run keeps the library defaults, which is how the `timing` tests' budgets are calibrated. Verdicts do not depend on
the thread count: the certification kernels hold one BLAS thread themselves (`scfg.certify.one_math_thread`), so
this cap only keeps the workers' other numerics from oversubscribing the machine.
"""

import os

if os.environ.get("PYTEST_XDIST_WORKER"):
    for _var in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "BLIS_NUM_THREADS",
                 "VECLIB_MAXIMUM_THREADS", "NUMEXPR_NUM_THREADS"):
        os.environ.setdefault(_var, "1")


# ---- the battery fixtures, shared by every test file under tests/ (the guarantee tests above all); kept here, not
# in tests/guarantees/conftest.py, so that a run over any mix of files and parallel workers finds them
import sys

import pytest

_TESTS = os.path.dirname(os.path.abspath(__file__))
if _TESTS not in sys.path:
    sys.path.insert(0, _TESTS)

from skips import pytest_addoption, pytest_sessionfinish, pytest_terminal_summary  # noqa: E402, F401  (the skipped tests, counted)

from grammars import BATTERY  # noqa: E402


@pytest.fixture(params=BATTERY, ids=[f.__name__ for f in BATTERY])
def grammar(request):
    """Every shape of the battery, one at a time."""
    return request.param()


# ---- the real grammars (grammars/real/*.json): c, java, python in the default run, plsql (5208 rules) marked slow
_REAL_DIR = os.path.join(os.path.dirname(_TESTS), "grammars", "real")
REAL_NAMES = ("c", "java", "python", "plsql")


@pytest.fixture(
    params=[pytest.param(n, marks=pytest.mark.slow) if n == "plsql" else n for n in REAL_NAMES],
    ids=list(REAL_NAMES),
)
def real_grammar(request):
    """One of the four real-world grammars, loaded (`Grammar.load`; unreachable rules pruned)."""
    import scfg

    return scfg.Grammar.load(os.path.join(_REAL_DIR, request.param + ".json"))
