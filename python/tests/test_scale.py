"""Scale: every public operation family at ~2,000 rules, within time and memory.

The grammar is the size-ladder harness's synthetic one (`examples/scale_check.py`: chains of acyclic,
linear and branching components, 2–5 references per exit), at `RULES` rules (about 11,000
productions). Each test runs every operation of one family — the same operations the harness times —
and asserts that each one finishes (or is refused with its reason: a `Refused` is an answer) within
`SECONDS` and that the peak resident memory it adds stays under `MEMORY`. The bounds are generous
(roughly ten times what the operations take): a failure means an operation's cost
class changed (a dense whole-grammar array, a solve per rule), not that the machine was busy.
Memory is read from `/proc/self/status` (`VmHWM`, reset through `clear_refs`); where that is not
available the memory clause is skipped. The probability order (`kbest`) and the sweep stage are timed
by the harness but not guarded here. The count conditions are guarded twice: the harness's own pair
(inside the target family) and, at 1,000 rules, single inequality targets on the expected size on
both sides of the base (`test_count_conditions_inequality_targets`).
"""

import importlib.util
import pathlib
import time

import pytest

import scfg

pytestmark = pytest.mark.slow

RULES = 2000
HARNESS = pathlib.Path(__file__).resolve().parent.parent / "examples" / "scale_check.py"
SECONDS = {"load": 20.0, "measure": 60.0, "moves": 60.0, "estimate": 30.0, "target": 30.0,
           "structure": 60.0, "enumerate": 20.0}
MEMORY = 1.5 * 2**30  # bytes an operation may add at its peak
NOT_GUARDED = {"probability 20", "sweep stage 1"}


def _harness():
    spec = importlib.util.spec_from_file_location("scale_check", HARNESS)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


@pytest.fixture(scope="module")
def harness():
    return _harness()


@pytest.fixture(scope="module")
def state(harness):
    return harness.State(lambda: harness.synthetic(RULES, 0))


def _peak_reset() -> bool:
    try:
        with open("/proc/self/clear_refs", "w") as fh:
            fh.write("5")
        return True
    except OSError:
        return False


def _vm(field: str) -> int:
    with open("/proc/self/status") as f:
        for line in f:
            if line.startswith(field):
                return int(line.split()[1]) * 1024
    return 0


@pytest.mark.timing
@pytest.mark.parametrize("family", sorted(SECONDS))
def test_family_within_time_and_memory(family, harness, state):
    ops = [o for o in harness._operations() if o[0] == family and o[1] not in NOT_GUARDED]
    assert ops, family
    slow, heavy = [], []
    for _, name, uses, f in ops:
        for key in uses:
            state.get(key)
        tracked = _peak_reset()
        before = _vm("VmRSS:") if tracked else 0
        t = time.perf_counter()
        try:
            f(state)
        except scfg.Refused:
            pass  # an answer with its reason
        elapsed = time.perf_counter() - t
        added = _vm("VmHWM:") - before if tracked else 0
        if elapsed > SECONDS[family]:
            slow.append(f"{name}: {elapsed:.1f} s")
        if added > MEMORY:
            heavy.append(f"{name}: {added / 2**20:.0f} MiB")
    assert not slow, f"past {SECONDS[family]} s at {RULES} rules: {slow}"
    assert not heavy, f"past {MEMORY / 2**20:.0f} MiB at {RULES} rules: {heavy}"


def test_the_flat_base_of_a_deep_grammar_covers_every_derivation(harness):
    """At 1,000 rules the flat law has probabilities below 1e-308: read in logs, no production is masked."""
    g = harness.synthetic(1000, 0)
    base = g.flat_base()
    assert base.imported is None and len(base.grammar.productions) == len(g.productions)
    assert (base.probabilities.array == 0).sum() > 0
    import numpy as np
    assert np.all(np.isfinite(base.probabilities.log)) and np.all(np.isfinite(base.shares.log))


@pytest.mark.timing
@pytest.mark.parametrize("sense,factor", [("<=", 0.9), ("<=", 0.99), (">=", 1.05)])
def test_count_conditions_inequality_targets(harness, sense, factor):
    """An inequality on the expected size, `≤ 0.9`, `≤ 0.99` or `≥ 1.05` times the base's, at 1,000
    rules (about 5,700 productions): the closest law is found within the target family's budget, meets
    its condition with equality (the base violates it), and its multiplier has the condition's sign.
    (A barrier on the slack ran toward a face here: its pull in nats against a multiplier of
    `10⁻¹⁰`–`10⁻¹¹` per unit of size; the inequality is now held as an equality first, `uses.py`.)"""
    import numpy as np

    g = harness.synthetic(1000, 0)
    base = g.price()
    size = scfg.measure.expected_size(base)
    bound = factor * size
    condition = scfg.Expect.total_size() <= bound if sense == "<=" else scfg.Expect.total_size() >= bound
    t = time.perf_counter()
    answer = scfg.count_conditions(base, [condition])
    elapsed = time.perf_counter() - t
    assert elapsed < SECONDS["target"], f"{sense} {factor}·size: {elapsed:.1f} s"
    assert scfg.measure.expected_size(answer.priced) == pytest.approx(bound, rel=1e-6)
    (zeta,) = answer.multipliers
    assert (zeta > 0) if sense == "<=" else (zeta < 0)
    assert answer.stationarity_residual < 1e-9
    assert np.isfinite(answer.divergence) and answer.divergence > 0
