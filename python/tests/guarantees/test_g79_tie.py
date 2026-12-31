"""G79 at a persistent heavy derivation: V.24(h), V.36 and V.36′ (the exact tie) on V.22's grammar at `a = b`.

Guarantee G79 (quoted):

    "… the largest expected size among the stage laws used up to a checkpoint grows linearly in the count; where a
    cyclic component is reachable and the heavy mass, read at one threshold for all sizes, stays in every size at or
    above one bound larger than the budget, … the expected size of the stage law in force grows linearly in the
    count; at the collision
    measure one heavy derivation in every size is enough, at every budget"

V.24(h), a small budget: if for some `θ, ε > 0` every attainable size has heavy mass `P^≥_n(θ) ≥ ε` and
`δ < ε(e − 1)/(8e)`, every stage law at count `N` has expected size at least `θ (1 − 1/e) N / 16`, at every
repeat measure; at every budget `δ < ε` the law in force has expected size at least `θ (ε − δ)² N / 16` from some count
on. V.36: on V.22's grammar
at `a = b` with start row `(π_A, π_B)`, `A`'s one derivation of each size carries the share `π_A` of the size, so
`P^≥_n(π_A) ≥ π_A` and V.24(h) gives linear cost below `π_A (e − 1)/(8e)`; at the exact measure the cost is linear for
every `δ < π_A` and `O(ln N)` for every `δ ≥ π_A`; at the collision measure it is linear at every budget
(`≥ c′ π_A² N/δ`).

Through the public surface: the witness `witnesses.W_V_36` (the rows entered by the chart), `SizeTables.heavy_mass`,
`Sweep(..., measure="exact" | "collision")` (the exact measure read block by block, `staleness.BlockStaleness`),
`Stage.expected_size`, `Stage.last` (`N_{j+1}`). My oracle: the closed-form size strata of the tie.

THIS FILE IS NUMERICAL EVIDENCE for asymptotic statements, as `test_g79_cost.py`: "linear" is checked as `E|τ| ≥ c N`
at every stage computed, with `c` stated once from the claim's shape; "O(ln N)" as `E|τ| ≤ C ln N` with `C` taken at
the first stage that leaves the base. The constants `c(δ, π_A)` and `c′` are not given by the book; the checks use
`c = 0.15` (linear arm, `δ = 0.1`, `π_A = 0.3`) and `c′ = 0.25` (collision arm). At `δ = π_A` itself the book
proves the logarithmic arm (V.36′); it is not run. The exact measure at small budgets is costly (the frontier grows with the count): the longer
runs are marked slow.
"""

import math
import warnings

import pytest
from conftest_l1 import slow
from witnesses import W_V_36

from scfg.counting import SizeTables
from scfg.sweep import Sweep

PI_A, A = W_V_36.PI_A, W_V_36.A
E = math.e


def _sweep(budget, measure, pi_a=PI_A, a=A):
    with warnings.catch_warnings():
        warnings.simplefilter("ignore", RuntimeWarning)
        return Sweep(W_V_36.priced(pi_a, a), budget=budget, measure=measure)


def _stages(sw, last_count):
    with warnings.catch_warnings():
        warnings.simplefilter("ignore", RuntimeWarning)
        sw.stage(last_count)
    return list(sw._stages)


# -- the heavy mass at the tie (V.36, witness: the heavy mass) -------------------------------------


@pytest.mark.parametrize("pi_a,a", [(0.3, 0.5), (0.2, 0.7), (0.6, 0.4)])
def test_a_carries_the_share_pi_a_of_every_size_and_is_heavy(pi_a, a):
    """V.36: "at every attainable size n, A's one derivation of size n carries the share π_A of the size's mass (the
    B-derivations of size n carry π_B b^{n−2}(1 − b) in all, A's carries π_A a^{n−2}(1 − a) …), so the heavy mass of
    V.24(h) satisfies P^≥_n(θ) ≥ π_A at θ = π_A for every n"."""
    tab = SizeTables.of(W_V_36.priced(pi_a, a), horizon=80)
    for n in range(2, 81):
        p_n = tab.mass("S")[n]
        assert p_n == pytest.approx(W_V_36.a_size_stratum(n, pi_a, a) + W_V_36.b_size_stratum(n, pi_a, a), rel=1e-11)
        assert W_V_36.a_size_stratum(n, pi_a, a) / p_n == pytest.approx(pi_a, rel=1e-11)
        assert tab.heavy_mass(n, pi_a) >= pi_a * (1 - 1e-9)
    assert tab.heavy_mass(1, pi_a) == 0.0  # size one is unattainable (both sides of the share identity vanish)


# -- V.24(h) at the tie: linear below the threshold, at every repeat measure (V.36, witness: linear) ---


def _linear_floor(stages, pi_a):
    """V.24(h) at θ = ε = π_A: every stage law j has expected size ≥ π_A (1 − 1/e) N_{j+1} / 16."""
    for st in stages:
        assert st.expected_size >= pi_a * (1 - 1 / E) * st.last / 16, (st.index, st.last, st.expected_size)


def test_linear_floor_below_the_threshold_collision_measure():
    """δ = 0.02 < π_A (e − 1)/(8e) ≈ 0.0237 at the collision measure: the floor at every stage through N = 68."""
    assert PI_A * (E - 1) / (8 * E) > 0.02
    _linear_floor(_stages(_sweep(0.02, "collision"), 68), PI_A)


def test_linear_floor_below_the_threshold_exact_measure_first_stage():
    """The same budget at the exact measure, read block by block: the floor at the first stage."""
    sw = _sweep(0.02, "exact")
    assert sw.blocks is not None
    _linear_floor(_stages(sw, 3), PI_A)


@slow
def test_linear_floor_below_the_threshold_exact_measure():
    """The exact measure through N = 25 (each stage a frontier of about four times the count)."""
    _linear_floor(_stages(_sweep(0.02, "exact"), 25), PI_A)


# -- the sharp threshold at the exact measure (V.36-sharp: linear below π_A, logarithmic from it on) -------


def test_exact_measure_linear_below_pi_a():
    """V.36′: "at the exact measure, for every budget δ < π_A the stage law at count N has expected size at least
    c(δ, π_A)·N for all large N": δ = 0.1 < π_A = 0.3, `E|τ| ≥ 0.15 N` at every stage from N = 25 on, through N = 68."""
    stages = [st for st in _stages(_sweep(0.1, "exact"), 68) if st.last >= 25]
    assert stages
    for st in stages:
        assert st.expected_size >= 0.15 * st.last, (st.last, st.expected_size)


@slow
def test_exact_measure_linear_below_pi_a_longer():
    """The same through N = 503: the ratio `E|τ|/N` settles (0.35, 0.26, 0.22, 0.21 at N = 25, 68, 185, 503)."""
    stages = [st for st in _stages(_sweep(0.1, "exact"), 503) if st.last >= 25]
    ratios = [st.expected_size / st.last for st in stages]
    assert min(ratios) >= 0.15 and ratios[-1] >= 0.8 * ratios[-2]


def test_exact_measure_logarithmic_above_pi_a():
    """V.36′: "for every δ ≥ π_A the stage laws' expected sizes are O(ln N)": δ = 0.5, `E|τ| ≤ C ln N` with `C` read at
    the first stage that leaves the base (strength > 0) and doubled, through N = 503; the share `E|τ|/N` falls."""
    stages = _stages(_sweep(0.5, "exact"), 503)
    moved = [st for st in stages if st.strength > 0]
    assert len(moved) >= 3
    C = 2 * moved[0].expected_size / math.log(moved[0].last)
    for st in moved:
        assert st.expected_size <= C * math.log(st.last), (st.last, st.expected_size)
    assert moved[-1].expected_size / moved[-1].last <= 0.3 * moved[0].expected_size / moved[0].last


# -- no threshold at the collision measure (V.36-sharp-collision) ----------------------------------


@pytest.mark.parametrize("budget", [0.5, 0.9])
def test_collision_measure_linear_at_every_budget(budget):
    """V.36′: "At the collision measure the cost is linear at every budget: … the stage law at count N has expected
    size at least c′·π_A² N/δ": with c′ = 0.25, every stage from N = 25 on, through N = 503, budgets above π_A."""
    stages = [st for st in _stages(_sweep(budget, "collision"), 503) if st.last >= 25]
    for st in stages:
        assert st.expected_size >= 0.25 * PI_A ** 2 * st.last / budget, (st.last, st.expected_size)


@slow
def test_collision_measure_linear_longer():
    """δ = 0.5 through N = 10,110: the share `E|τ|/N` settles at about 0.055 (c′ ≈ 0.31)."""
    stages = [st for st in _stages(_sweep(0.5, "collision"), 10_110) if st.last >= 25]
    ratios = [st.expected_size / st.last for st in stages]
    assert min(ratios) >= 0.25 * PI_A ** 2 / 0.5 and ratios[-1] >= 0.9 * ratios[-2]
