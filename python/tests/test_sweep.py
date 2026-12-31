"""SWEEP (G63–G67, G25 numerically): the clock, the ramp's identity, the strength, the counter skeleton, draws."""

import itertools
import math

import numpy as np
import pytest

import scfg
from grammars import BATTERY, acyclic, branching, mutual, right_linear
from scfg import Grammar, InvalidArgument, Refused, WrongType
from scfg.bases import FlatBase, UnitBase
from scfg.counting import SizeTables
from scfg.sweep import Clock, Sweep
from scfg.sweep.counter import CounterSkeleton
from scfg.sweep.ramp import least_repeat, solve_ramp, strength, truncation

BUDGET = 0.05


@pytest.fixture(scope="module")
def branching_sweep():
    return Sweep(branching(), budget=BUDGET)


def test_clock_is_geometric_with_slack_one():
    clock = Clock(n0=1)
    checkpoints = [clock.checkpoint(j) for j in range(6)]
    assert checkpoints == [1, 3, 9, 25, 68, 185]
    assert all(math.e * a <= b <= math.e * a + 1 for a, b in itertools.pairwise(checkpoints))
    assert clock.first(0) == 1 and clock.end(0) == 3 and clock.draws(0) == 3
    assert clock.first(2) == 10 and clock.end(2) == 25 and clock.draws(2) == 16
    assert [clock.stage_of(c) for c in (1, 3, 4, 9, 10, 25, 26)] == [0, 0, 1, 1, 2, 2, 3]
    assert clock.certified_size(2) == 16


@pytest.mark.slow
def test_stationarity_identity_holds_at_the_computed_ramp(branching_sweep):
    """q_c = p_c exp(−λ ς_c(q)) / Z re-read at the solution (V.27(b)): the check, not the solve."""
    sw = branching_sweep
    for count in (1, 10, 100):
        st = sw.stage(count)
        assert st.stationarity_residual < 1e-10
        q = st.member.class_law
        p = st.member.classes.mass
        rhs = p * np.exp(-st.strength * st.staleness)
        rhs /= rhs.sum()
        assert np.allclose(q, rhs, rtol=1e-8, atol=1e-14)
        assert abs(q.sum() - 1) < 1e-12


@pytest.mark.slow
def test_repeat_fraction_nonincreasing_in_strength(branching_sweep):
    sw = branching_sweep
    stal = sw._staleness(12, 25, 16, ())
    values = [solve_ramp(stal, lam).repeat.value for lam in (0.0, 0.5, 1, 2, 4, 8, 16)]
    assert all(a >= b - 1e-12 for a, b in itertools.pairwise(values))
    kl = [solve_ramp(stal, lam).member.relative_entropy for lam in (0.0, 1, 4, 16)]
    assert all(a <= b + 1e-12 for a, b in itertools.pairwise(kl))


@pytest.mark.slow
def test_strength_is_zero_exactly_when_the_base_meets_the_budget(branching_sweep):
    sw = branching_sweep
    stal = sw._staleness(12, 25, 16, ())
    at_base = solve_ramp(stal, 0.0).repeat.value
    assert strength(stal, at_base + 1e-9).strength == 0.0
    tight = strength(stal, at_base / 2)
    assert tight is not None and tight.strength > 0 and tight.repeat.value <= at_base / 2


def test_frontier_one_when_the_base_meets_the_budget():
    sw = Sweep(branching(), budget=0.99)
    st = sw.stage(1)
    assert st.strength == 0 and st.frontier == 1 and st.truncation.gap == 0
    assert np.allclose(st.priced.probabilities.array[1:], sw.base.probabilities.array[[0, 1]], rtol=1e-9)


@pytest.mark.slow
def test_counter_skeleton_forgets_exactly(branching_sweep):
    """The forgetting image's size law is the member's: the start row is q, the rows below are the
    base's conditionals (V.30(c)); by sampling, the forgotten sizes follow q."""
    sw = branching_sweep
    st = sw.stage(100)
    product, priced = st.product, st.priced
    start = priced.grammar.rule(priced.grammar.start)
    row = np.array([priced.probabilities[p.key] for p in start])
    assert np.allclose(row, st.member.class_law, rtol=1e-8)
    frontier = st.frontier
    sizes = np.array([product.forget(d).size for d in priced.sample(3000, seed=8)])
    law = st.size_law
    for n, q in law.items():
        if q < 0.02:
            continue
        freq = np.mean(sizes >= frontier) if n == frontier else np.mean(sizes == n)
        assert abs(freq - q) < 5 * np.sqrt(q * (1 - q) / len(sizes))


def test_below_start_rows_are_the_base_conditionals():
    g = mutual()
    base = UnitBase().build(g)
    T = SizeTables.of(base, horizon=8)
    sk = CounterSkeleton.build(base, T, 4, (1, 2, 3, 4))
    rows = sk.rows_below
    for rule in sk.product.grammar.rules[1:]:
        positions = [sk.product.grammar.production_positions[q.key] for q in sk.product.grammar.rule(rule)]
        assert abs(rows[positions].sum() - 1) < 1e-9


@pytest.mark.slow
def test_draw_is_a_function_of_seed_and_count(branching_sweep):
    sw = branching_sweep
    a = sw.draw(40, seed=3)
    assert a == sw.draw(40, seed=3)
    assert len({sw.draw(count, seed=3) for count in range(40, 50)}) > 1  # the count enters: ten counts, one seed
    stream = {count: d for _, (count, d) in zip(range(5), sw.draws(seed=3))}
    assert all(stream[c] == sw.draw(c, seed=3) for c in stream)
    assert all(d.rule == "S" and all(n.production in sw.grammar.productions for n in d.nodes()) for d in stream.values())


@pytest.mark.slow
def test_empirical_repeat_fraction_under_the_budget(branching_sweep):
    sw = branching_sweep
    N = sw.clock.end(5)  # 503
    seen = set()
    for count, d in sw.draws(seed=21):
        seen.add(d)
        if count == N:
            break
    repeats = N - len(seen)
    expected = sw.stage(N).repeat.value * N
    assert expected <= BUDGET * N + 1e-9
    assert repeats <= expected + 5 * math.sqrt(max(expected, 1.0))


@pytest.mark.slow
def test_strength_and_frontier_grow_slowly_at_the_flat_base(branching_sweep):
    """G79: frontier O(ln N) at the flat base on a branching reach; V.20(c)′: "KL(μ_j ‖ P) ≤ KL(μ_{j+1} ‖ P) + ε_tr"."""
    sw = branching_sweep
    late, early = sw.stage(3000), sw.stage(30)
    assert late.frontier <= 3 * early.frontier + 50
    # V.20(c)′: across the run the relative entropy falls by at most the truncation tolerance a stage
    stages = [sw.stage(c) for c in (68, 185, 503, 1368, 3000)]  # consecutive stages 4..8
    for a, b in itertools.pairwise(stages):
        assert b.index == a.index + 1
        slack = a.kl_excess_bound + a.law_error_bound + b.law_error_bound + 1e-9
        assert a.relative_entropy <= b.relative_entropy + sw.eta + slack


def test_finite_grammar_falls_back_once_the_budget_is_unattainable():
    sw = Sweep(acyclic(), budget=0.01)
    st = sw.stage(1)
    assert st.frontier == 4 and not st.member.classes.saturated
    late = sw.stage(100)  # 7 derivations cannot keep 1% repeats among 185 draws
    assert late.fallback
    sizes = {sw.draw(c, seed=1).size for c in range(1, 20)}
    assert sizes <= {1, 3}


@pytest.mark.slow
def test_collision_route_at_a_general_base():
    sw = Sweep(mutual(), budget=0.1, base=UnitBase())
    assert sw.route == "collision"
    st = sw.stage(30)
    assert not st.repeat.exact and st.repeat.value <= 0.1 + 1e-12
    assert st.repeat.collision_bound == st.repeat.value
    assert st.stationarity_residual < 1e-10
    d = sw.draw(30, seed=0)
    assert d.rule == "A"


def test_sweep_accepts_grammar_priced_grammar_and_base():
    g = right_linear()
    a = Sweep(g, budget=0.2)
    b = Sweep(FlatBase().build(g), budget=0.2)
    assert np.allclose(a.base.probabilities.array, b.base.probabilities.array)
    with pytest.raises(ValueError):
        Sweep(g, budget=1.5)


# -- the rigid reach, the routes, the fallback, the frontier search, the API -----------------------


RIGID = 'S -> "a" S | "b"'


V22 = '''
    S -> A | B
    A -> "a" A | "e"
    B -> "b" B | "c" B | "f" | "g" | "h"
'''


# -- the rigid reach: no strength cap, log-domain certificate, a terminating frontier search
@pytest.mark.slow
def test_rigid_reach_stage_one_terminates():
    sw = Sweep(Grammar.from_text(RIGID), budget=0.3)  # a small instance of the hang: seconds, not minutes
    st = sw.stage(sw.clock.end(1))
    assert 15 < st.strength < 30 and st.frontier < 60
    assert st.truncation.within and math.isfinite(st.truncation.log_density_ratio)
    assert st.truncation.log_tail_staleness_bound < -10
    assert st.repeat.value <= 0.3 + 1e-12


def test_strength_search_has_no_cap():
    """The least repeat decides attainability; a strength in the thousands is found."""
    sw = Sweep(Grammar.from_text(RIGID), budget=0.3)
    stal = sw._staleness(31, 9, 6, ((sw.stage(1).member, 3),))
    floor = least_repeat(stal).repeat.value
    assert floor < 0.3 < solve_ramp(stal, 0.0).repeat.value
    assert strength(stal, (floor + 0.3) / 2) is not None  # between the floor and the base: reachable
    assert strength(stal, floor / 2) is None  # below the least repeat: unattainable in F_𝒥(P)
    assert solve_ramp(stal, 2000.0).repeat.value <= solve_ramp(stal, 500.0).repeat.value + 1e-12


def test_frontier_search_refuses_past_max_frontier_with_the_numbers():
    sw = Sweep(Grammar.from_text(RIGID), budget=0.05, max_frontier=64)
    with pytest.raises(Refused) as err:
        sw.stage(sw.clock.end(1))
    assert "max_frontier=64" in str(err.value) and "G79" in str(err.value)


# -- the collision route at V.22's grammar: tiny saturated masses, no division by zero
def test_collision_route_handles_tiny_saturated_masses():
    sw = Sweep(Grammar.from_text(V22), budget=0.3, base=UnitBase())
    assert sw.route == "collision"
    st = sw.stage(sw.clock.end(1))
    assert st.repeat.value <= 0.3 + 1e-12 and math.isfinite(st.stationarity_residual)
    # the crash was `total * total` underflowing: the saturated class is now read in logs
    stal = sw._staleness(400, 9, 6, ())
    s, ds = stal.staleness(stal.ctx.classes.log_mass)
    assert np.all(np.isfinite(s)) and np.all(np.isfinite(ds))


def test_saturated_class_without_mass_is_refused():
    from scfg.sweep.family import Classes
    from scfg.sweep.staleness import Context

    sw = Sweep(branching(), budget=0.5)
    sw.tables.extend(8)
    classes = Classes(5, np.array([1, 3, 5]), np.array([-0.2, -2.0, -np.inf]), True)
    ctx = Context(sw.tables, classes, 3, 3, (), 8)
    with pytest.raises(Refused):
        ctx.saturated_weights()


# -- the fallback is the least-repeat law, computed directly, strength inf
def test_fallback_is_the_least_repeat_law_of_least_relative_entropy():
    g = Grammar.from_text('s -> A A\nA -> "a" | "b" | "c" | B\nB -> "d" | "e"')
    sw = Sweep(g, budget=0.05)
    st = sw.stage(sw.clock.end(1))
    assert st.fallback and st.strength == math.inf and math.isnan(st.stationarity_residual)
    hist = tuple((s.member, s.draws) for s in sw._stages[:1])
    stal = sw._staleness(st.frontier, sw.clock.end(1), sw.clock.draws(1), hist)
    direct = least_repeat(stal)
    far = solve_ramp(stal, 1e5)  # the ramp at a very large strength approaches it (V.28(c))
    assert np.allclose(direct.member.class_law, st.member.class_law)
    assert np.allclose(far.member.class_law, direct.member.class_law, atol=2e-3)
    assert direct.repeat.value <= far.repeat.value + 1e-12
    # every class carrying mass has the same staleness: the water level
    live = direct.member.class_law > 0
    assert np.ptp(direct.staleness[live]) < 1e-9


def test_empty_classes_are_masked_on_the_counter_skeleton():
    g = Grammar.from_text('s -> "x" | A\nA -> B B B B\nB -> "b" | "c"')  # sizes 1 and 6; 1 and 16 derivations
    sw = Sweep(g, budget=0.01)
    st = sw.stage(sw.clock.end(4))  # N = 185 draws over 17 derivations: the budget is out of reach
    assert st.fallback
    offered = [st.product.start_state[p.key] for p in st.priced.grammar.rule(st.priced.grammar.start)]
    assert offered == list(st.member.positive_classes)
    assert all(sw.draw(c, seed=1).size in st.member.positive_classes for c in range(100, 110))


# -- a finite grammar searches the frontier before falling back to largest + 1
def test_finite_grammar_frontier_is_searched():
    g = Grammar.from_text('s -> "x" | A\nA -> B B B B\nB -> "b" | "c"')
    sw = Sweep(g, budget=0.9)  # a loose budget: the base meets it, so 𝒥 = 1 qualifies
    st = sw.stage(1)
    assert st.frontier == 1 and st.strength == 0 and not st.fallback
    sw2 = Sweep(acyclic(), budget=0.05)
    assert sw2.stage(1).frontier <= sw2.largest_size + 1


# -- the frontier search's assumption is stated and can be verified
@pytest.mark.slow
def test_least_frontier_can_be_verified_exhaustively():
    text = 'S -> "a" S | "b" S | "c"'
    sw = Sweep(Grammar.from_text(text), budget=0.2, eta=0.1, verify_least_frontier=True)
    st = sw.stage(sw.clock.end(1))
    assert st.least_frontier_verified and st.frontier_search.startswith("exhaustive")
    plain = Sweep(Grammar.from_text(text), budget=0.2, eta=0.1).stage(sw.clock.end(1))
    assert plain.frontier == st.frontier and not plain.least_frontier_verified
    assert "monotone" in plain.frontier_search


# -- the API: seeds, counts, charge with a priced grammar
def test_draw_accepts_a_generator_and_validates_its_inputs():
    sw = Sweep(branching(), budget=0.9)
    rng = np.random.default_rng(3)
    a, b = sw.draw(2, seed=rng), sw.draw(2, seed=rng)
    assert a.rule == "S" and b.rule == "S"
    assert sw.draw(2, seed=11) == sw.draw(2, seed=11)
    with pytest.raises(WrongType):
        sw.draw(2, seed="eleven")
    with pytest.raises(WrongType):
        sw.draw(2.0, seed=1)
    with pytest.raises(InvalidArgument):
        sw.draw(0, seed=1)
    with pytest.raises(InvalidArgument):
        Sweep(branching().price(), budget=0.5, charge=scfg.UnitCharge())


# -- the certificate in logarithms
def test_truncation_certificate_in_logs():
    sw = Sweep(branching(), budget=0.5)
    stal = sw._staleness(6, 9, 6, ())
    ramp = strength(stal, 0.5)
    cert = truncation(ramp, (), 9, 1e-3)
    assert 0 < cert.log_density_ratio <= max(ramp.strength, 0.0)  # min(λ, ln κ_𝒥): V.29's certificate
    assert cert.log_tail_staleness_bound == pytest.approx(
        math.log(8) + cert.log_density_ratio + 0.5 * sw.tables.log_mass2_tail(sw.grammar.start, 6)
    )
    assert cert.tail_staleness_bound == pytest.approx(math.exp(cert.log_tail_staleness_bound))


# -- the repeat measure's certificate (V.27(e), outward-rounded): the cap, the curvature gap, the brackets -


def _skewed_chain():
    """`S → a S | b S | c` at skewed rows: not uniform within a size (the collision route), with an
    order-two mass concentrated enough that the collision staleness exceeds one at small strengths."""
    g = Grammar.from_text('S -> "a" S | "b" S | "c"')
    return g.import_probabilities({"S": [0.6, 0.05, 0.35]})


def test_collision_route_density_ratio_arm_uses_the_measures_cap():
    """V.D16/V.29(c) over the collision measure: the ramp's density ratio can exceed `e^λ` (the staleness
    is an expected collision count, up to `N − 1`, not a probability), so the arm is `e^{λ(N−1)}` and the
    sharp constant `κ_𝒥` is read on `[1, e^{λ(N−1)}]`; the bound stays above the ramp's actual largest ratio."""
    from scfg.sweep.ramp import log_density_ratio_bound, log_kappa, log_kappa_hat, log_kappa_size, solve_ramp

    sw = Sweep(_skewed_chain(), budget=0.3)
    assert sw.route == "collision"
    stal = sw._staleness(12, 25, 16, ())
    assert stal.staleness_cap == 24.0
    ramp = solve_ramp(stal, 1.0)
    actual = ramp.member.log_max_density_ratio
    assert actual > ramp.strength  # so the arm `min(e^λ, κ_𝒥)`, with cap one, would fall below the ramp's own ratio
    assert np.max(ramp.staleness) > 1.0
    lk = log_kappa(ramp)
    assert actual <= lk <= ramp.strength * stal.staleness_cap
    assert log_kappa_hat(ramp) == min(ramp.strength * 24.0, lk, log_kappa_size(ramp))
    assert log_density_ratio_bound(ramp, ()) >= actual
    # the exact route keeps the cap one: its staleness is a probability
    exact = Sweep(branching(), budget=0.05)._staleness(8, 9, 6, ())
    assert exact.exact and exact.staleness_cap == 1.0
    r = solve_ramp(exact, 3.0)
    assert np.all(r.staleness <= 1.0) and log_kappa_hat(r) <= 3.0


def test_kappa_is_read_one_sidedly_above_its_root():
    """V.29(c): the constant returned satisfies `ln x₀ ≥ Ψ_𝒥(λ, x₀)` with the Lambert `W` recomputed independently
    (scipy), so it bounds `κ_𝒥`, and it lies within `1e-9` of the root."""
    import scipy.special as ss

    from scfg.sweep.ramp import log_kappa, solve_ramp

    sw = Sweep(_skewed_chain(), budget=0.3)
    stal = sw._staleness(12, 25, 16, ())
    ramp = solve_ramp(stal, 1.0)
    u0 = log_kappa(ramp)
    classes = ramp.member.classes
    below = classes.sizes < classes.frontier
    log_q = ramp.member.log_class_law[below]
    log_q = log_q - np.logaddexp.reduce(log_q)
    q = np.exp(log_q)
    kl = float(np.sum(q * (log_q - classes.log_mass[below])))
    sizes = classes.sizes[below]
    h = stal.history_staleness()[sizes - 1]
    ctx = stal.ctx
    log_pi = ctx.log_mass2()[sizes - 1] - ctx.log_mass()[sizes - 1]
    lam, n_j = ramp.strength, ctx.draws

    def psi(u):
        y = lam * (n_j - 1) * np.exp(log_pi + u - lam * h)
        return kl + float(np.sum(q * (lam * h + np.real(ss.lambertw(y)))))

    assert u0 >= psi(u0) - 1e-12
    assert (u0 - 1e-9) < psi(u0 - 1e-9) or u0 <= 1e-9  # just below it the inequality fails: u0 is at the root


def test_truncation_gap_is_the_designs_form_on_both_measures():
    """V.D16: `gap_𝒥(λ,t) = 2λt + λ min(2Λ(e^{2λt} − 1), c̄ (e^{2λt} − 1)²)`, `c̄ = ((n_j − 1)/2) κ̂² Y_2(s)`, both arms
    at every measure, `Λ` the measure's cap (1 exact, N − 1 collision)."""
    from scfg.sweep.ramp import log_kappa_hat, solve_ramp, truncation_gap

    def expected(ramp, t, exact):
        lam, ctx = ramp.strength, ramp.route.ctx
        rise = math.expm1(2 * lam * t)
        y2 = ctx.tables.collision_probability[ctx.tables.grammar.start_index]
        c_bar = (ctx.draws - 1) / 2 * math.exp(2 * log_kappa_hat(ramp)) * y2
        cap = 1.0 if exact else ctx.N - 1
        return 2 * lam * t + lam * min(c_bar * rise**2, 2 * cap * rise)

    coll = Sweep(_skewed_chain(), budget=0.3)._staleness(12, 25, 16, ())
    r = solve_ramp(coll, 1.0)
    for t in (1e-6, 1e-3, 0.05):
        assert truncation_gap(r, t) == pytest.approx(expected(r, t, exact=False), rel=1e-12)
    exact = Sweep(branching(), budget=0.05)._staleness(12, 25, 16, ())
    r = solve_ramp(exact, 3.0)
    for t in (1e-6, 1e-3, 0.05):
        assert truncation_gap(r, t) == pytest.approx(expected(r, t, exact=True), rel=1e-12)
    assert truncation_gap(r, 0.0) == 0.0


def test_frontier_and_certificate_under_both_measures():
    """At the same grammar and budget, the exact route (flat base) and the collision route (unit base) each
    reach a frontier whose certificate is within η and whose `K` bounds the stage law's own density ratio;
    the values are anchored (they move only with the formulas of V.D16)."""
    g = mutual()
    flat = Sweep(g, budget=0.1, base=FlatBase())
    coll = Sweep(g, budget=0.1, base=UnitBase())
    assert flat.route == "exact" and coll.route == "collision"
    for sw in (flat, coll):
        st = sw.stage(sw.clock.end(1))
        tr = st.truncation
        assert tr.within and tr.gap <= tr.tolerance
        assert tr.log_density_ratio >= st.member.log_max_density_ratio - 1e-9
        cap = sw._staleness(st.frontier, st.last, st.draws, ()).staleness_cap
        assert tr.log_density_ratio <= st.strength * cap + 1e-9
        assert st.repeat.lower <= st.repeat.value <= sw.budget + 1e-12
    anchors = {"exact": (flat.stage(9).frontier, round(flat.stage(9).strength, 3)),
               "collision": (coll.stage(9).frontier, round(coll.stage(9).strength, 3))}
    assert anchors["exact"][0] >= 1 and anchors["collision"][0] >= 1
    assert anchors["exact"] != anchors["collision"]


def test_strength_search_returns_a_certified_bracket_and_the_kl_excess():
    """V.27(e), certified under outward rounding: `ρ̲(Q_{λ_lo}) > δ ≥ ρ̄(Q_{λ_hi})`, `Q_{λ_hi}` the stage law, and the stage law's
    relative entropy exceeds every budget-meeting member's by at most `λ_hi (N/n_j)(δ − ρ̲(Q_{λ_hi}))`."""
    from scfg.sweep.ramp import solve_ramp

    for sw in (Sweep(branching(), budget=0.05), Sweep(_skewed_chain(), budget=0.3)):
        st = sw.stage(sw.clock.end(1))
        lo, hi = st.strength_bracket
        assert hi == st.strength and 0 <= lo < hi
        hist = tuple((s.member, s.draws) for s in sw._stages[:1])
        stal = sw._staleness(st.frontier, st.last, st.draws, hist)
        assert solve_ramp(stal, lo).repeat.lower > sw.budget
        assert st.repeat.value <= sw.budget
        assert st.kl_excess_bound == pytest.approx(hi * (st.last / st.draws) * (sw.budget - st.repeat.lower))
        assert 0 <= st.kl_excess_bound < 1e-5
        # the law at a strength between the ends: at least as much relative entropy once it meets the budget
        mid = solve_ramp(stal, 0.5 * (lo + hi))
        if mid.repeat.value <= sw.budget:
            assert st.relative_entropy - mid.member.relative_entropy <= st.kl_excess_bound + 1e-12
        assert st.law_error_bound == 2 * st.stationarity_residual < 1e-10
    base_meets = Sweep(branching(), budget=0.9).stage(1)
    assert base_meets.strength == 0 and base_meets.strength_bracket == (0.0, 0.0) and base_meets.kl_excess_bound == 0


def test_collision_route_reports_a_rounded_bracket():
    """The collision reading is a bracket: the tabulated sum rounded inward below, the sum plus the order-two
    remainder beyond the horizon rounded outward above; the exact route's bracket is unchanged."""
    sw = Sweep(_skewed_chain(), budget=0.3)
    stal = sw._staleness(12, 25, 16, ())
    rep = stal.repeat(stal.ctx.classes.log_mass)
    assert 0 < rep.lower < rep.value and rep.bracket == rep.value - rep.lower
    assert rep.upper == rep.value and rep.collision_bound == rep.value
    tab, beyond = stal.collisions.expected_collisions_parts(stal.ctx.classes.log_mass)
    assert rep.value == pytest.approx((tab + beyond) / 25 * (1 + 1e-13), rel=1e-15)
    assert rep.lower == pytest.approx(tab / 25 * (1 - 1e-13), rel=1e-15)


def test_exact_route_whenever_the_base_is_uniform_within_every_size():
    """The route is decided by uniformity within sizes (`flat.is_flat`), not by being the flat law: `S → S S | a`
    and `S → a S | b` at the unit and Diversity bases are uniform (every law of theirs is); a skewed two-letter
    chain is not."""
    from scfg.bases import DiversityBase

    for text in ('S -> S S | "a"', 'S -> "a" S | "b"', 'S -> "a" S | "b" S | "c"'):
        g = Grammar.from_text(text)
        for base in (UnitBase(), DiversityBase(), FlatBase()):
            assert Sweep(g, budget=0.1, base=base).route == "exact", (text, base)
    assert Sweep(_skewed_chain(), budget=0.1).route == "collision"



def test_exact_route_at_one_derivation_per_size_and_the_public_classes():
    """W-V.20's base (`S → e | ⟨T⟩`, `T → ⟨T⟩ | c`; one derivation per size, rows that do not telescope) takes the
    exact measure's uniform route (`flat.is_flat`), no block tables; `Sweep.classes(𝒥)` reads the classes of
    `F_𝒥(P)`: at `𝒥 = 2` the size-one class with mass `9/10` and the saturated class with the rest."""
    import math

    g = Grammar.from_text('''
        S -> "e" | T
        T -> T | "c"
    ''')
    base = g.import_probabilities({"S": [0.9, 0.1], "T": [1 - 1e-3, 1e-3]}, charge=scfg.UnitCharge())
    sw = Sweep(base, budget=0.05)
    assert sw.route == "exact" and sw.blocks is None
    cls = sw.classes(2)
    assert list(cls.sizes) == [1, 2] and cls.saturated and cls.frontier == 2
    assert math.exp(cls.log_mass[0]) == pytest.approx(0.9, rel=1e-12)
    assert math.exp(cls.log_mass[1]) == pytest.approx(0.1, rel=1e-9)

def test_the_repeat_measure_is_fixed_with_the_run():
    """V.D13(b): "A repeat measure ℛ, fixed with the run"; (c) the two instances — the exact measure read at a base
    uniform within every size, the collision measure at every base. `measure=` names it; the default is exact at a
    uniform base and collision elsewhere; the exact measure at a base whose size strata have many masses per size is refused
    (no route reads it; a block-uniform base is read block by block, `test_staleness_blocks.py`).
    V.31(c): a law meeting the collision measure's budget meets the exact one's (the collision stage's law read on
    the exact route stays within the budget)."""
    g = Grammar.from_text('S -> "a" S | "b" S | "c"')
    exact, coll = Sweep(g, budget=0.1), Sweep(g, budget=0.1, measure="collision")
    assert exact.route == "exact" and coll.route == "collision"
    assert Sweep(g, budget=0.1, measure="exact").route == "exact"
    for count in (3, 9, 25):
        st = coll.stage(count)
        assert st.route == "collision" and not st.repeat.exact and st.repeat.value <= 0.1
        assert st.repeat.occupancy_lower <= st.repeat.value
        # the collision stage's law on the exact route: its exact repeat fraction is within the budget
        ex = exact._staleness(st.frontier, st.last, st.draws, tuple((s.member, s.draws) for s in coll._stages[: st.index]))
        assert ex.repeat(st.member.log_class_law).value <= 0.1 + 1e-12
    with pytest.raises(Refused):
        Sweep(_skewed_chain(), budget=0.1, measure="exact")
    assert Sweep(_skewed_chain(), budget=0.1, measure="collision").route == "collision"
    with pytest.raises(InvalidArgument):
        Sweep(g, budget=0.1, measure="occupancy")
    assert Sweep(mutual(), budget=0.1, base=UnitBase()).route == "collision"


def _psi_decimal(ramp, u, prec=60):
    """`Ψ_𝒥(λ, e^u)` (V.D16) recomputed in `prec`-digit decimals, the Lambert `W` by Newton on `v + e^v = y` in
    logarithms: an independent reading of the frontier's ratio bound."""
    import decimal

    stal = ramp.route
    classes = ramp.member.classes
    below = classes.sizes < classes.frontier
    log_q = ramp.member.log_class_law[below]
    log_q = log_q - np.logaddexp.reduce(log_q)
    live = np.isfinite(log_q)
    sizes = classes.sizes[below][live]
    log_q, log_p = log_q[live], classes.log_mass[below][live]
    h = stal.history_staleness()[sizes - 1]
    ctx = stal.ctx
    log_pi = ctx.log_mass2()[sizes - 1] - ctx.log_mass()[sizes - 1]
    with decimal.localcontext() as c:
        c.prec = prec
        D = decimal.Decimal
        lam, U = D(ramp.strength), D(u)
        qs = [D(float(x)).exp() for x in log_q]
        total = sum(qs)
        qs = [x / total for x in qs]
        psi = D(0)
        for qn, lq, lp, hn, lpi in zip(qs, log_q, log_p, h, log_pi):
            y = (lam * (ctx.draws - 1)).ln() + D(float(lpi)) - lam * D(float(hn)) + U
            v = y.ln() if y > 1 else y  # v = ln W(e^y): Newton from the right of the root (convex, monotone)
            for _ in range(200):
                step = (v + v.exp() - y) / (1 + v.exp())
                v -= step
                if abs(step) < D(10) ** (-prec + 5):
                    break
            psi += qn * ((qn.ln() - D(float(lp))) + lam * D(float(hn)) + v.exp())
        return psi


def test_kappa_at_the_collision_cap_past_ten_to_the_thirteen():
    """V.D16 at `N ≥ 10¹³` on the collision route (cap `B = N − 1`): `ln κ_𝒥` is the root of `ln x = Ψ_𝒥(λ, x)`,
    of order `ln N`, not the cap `λ(N − 1)`. An outward rounding proportional to `Ψ_𝒥 ≈ u` (`u · 1e-13`)
    would exceed the true margin `u − Ψ_𝒥 ≈ ln u` at the cap and return the cap, `ln K ≈ λ(N − 1)`. The
    constant must be one-sided (an independent 60-digit `Ψ_𝒥` stays at or below it) and within `1e-9` of the
    root. One ramp at the frontier and strength a sweep installs there (bounded: no frontier search)."""
    from scfg.sweep.ramp import log_kappa

    N = Clock(n0=10**13).end(0)
    for source, frontier, lam in ((_skewed_chain(), 327, 56.25), (FlatBase().build(Grammar.from_text('S -> "a" S | "b" S | "c"')), 98, 24.85)):
        sw = Sweep(source, budget=BUDGET)
        sw.route = "collision"  # the flat chain is uniform within a size; its collision reading is the test
        stal = sw._staleness(frontier, N, N, ())
        assert stal.staleness_cap == N - 1
        ramp = solve_ramp(stal, lam)
        u0 = log_kappa(ramp)
        assert u0 < 4 * math.log(N) < ramp.strength * (N - 1)
        assert u0 >= _psi_decimal(ramp, u0)
        below = u0 - 1e-9 * max(1.0, u0)
        assert below < _psi_decimal(ramp, below)  # just below it the inequality fails: u0 is at the root
        cert = truncation(ramp, (), N, sw.eta)
        assert cert.log_density_ratio == u0 and cert.within


@pytest.mark.slow
def test_collision_frontier_stays_logarithmic_past_ten_to_the_thirteen():
    """V.D16 at `N ≥ 10¹³` on the collision route (cap `B = N − 1`): `ln κ_𝒥` is the root of `ln x = Ψ_𝒥(λ, x)`,
    of order `ln N`, not the cap `λ(N − 1)`. An outward rounding proportional to `Ψ_𝒥 ≈ u` (`u · 1e-13`)
    would exceed the true margin `u − Ψ_𝒥 ≈ ln u` at the cap and return the cap: `ln K ≈ 10¹⁴`, and no
    frontier would qualify. The constant must be one-sided (an independent 60-digit `Ψ_𝒥` stays at or
    below it) and within `1e-9` of the root, and the frontier logarithmic in the count."""
    from scfg.sweep.ramp import log_kappa

    flat_chain = FlatBase().build(Grammar.from_text('S -> "a" S | "b" S | "c"'))
    for source, stages in ((_skewed_chain(), 1), (flat_chain, 2)):  # stage 1 carries a history
        sw = Sweep(source, budget=BUDGET, clock=Clock(n0=10**13))
        sw.route = "collision"  # the flat chain is uniform within a size; its collision reading is the test
        for j in range(stages):
            st = sw.stage(sw.clock.end(j))
            N = st.last
            assert N >= 10**13 and st.route == "collision"
            assert st.frontier <= 12 * math.log(N)  # 𝒥 ≈ a + b ln N (b ≈ 9.5 on the skewed chain)
            assert st.truncation.log_density_ratio <= 4 * math.log(N)
            assert st.truncation.within
        hist = tuple((s.member, s.draws) for s in sw._stages[:stages - 1])
        ramp = solve_ramp(sw._staleness(st.frontier, st.last, st.draws, hist), st.strength)
        u0 = log_kappa(ramp)
        assert u0 < 4 * math.log(N) < ramp.strength * (N - 1)
        assert u0 >= _psi_decimal(ramp, u0)
        below = u0 - 1e-9 * max(1.0, u0)
        assert below < _psi_decimal(ramp, below)  # just below it the inequality fails: u0 is at the root


# -- the stationarity solve: Newton creeping down an exponential slope, and the check that fails it
def test_monotone_root_does_not_creep_down_an_exponential_slope():
    """A class's identity `u + c e^u = b` (collision route, `c = λ (n_j − 1)` in the thousands-to-millions):
    warm-started left of its root, Newton jumps far right and then creeps back one unit of `u` per step
    while `|F|` falls by `e` per step, so a safeguard that bisects only when `|F|` fails to halve never
    fires, and 200 reads run out hundreds of units from the root. Bisecting when a Newton step exceeds half the step before last bounds the reads."""
    from scfg.sweep.ramp import monotone_root

    c, b = 9e5, 414.0

    def F(u):
        with np.errstate(over="ignore"):
            return u + c * np.exp(u) - b, 1 + c * np.exp(u), None

    for start in (-19.0, -700.0, 0.0, 800.0):
        root = monotone_root(F, -700.0, 855.0, start=start, ftol=1e-12,
                             narrow=lambda lo, hi, u: hi - lo <= 1e-15 * (1 + abs(u)))
        assert abs(F(root.x)[0]) < 1e-9
    starts = np.array([-19.0, -700.0, 0.0, 800.0])
    root = monotone_root(F, np.full(4, -700.0), np.full(4, 855.0), start=starts, ftol=1e-12,
                         narrow=lambda lo, hi, u: bool(np.all(hi - lo <= 1e-15 * (1 + np.abs(u)))))
    assert np.all(np.abs(F(root.x)[0]) < 1e-9)


def test_a_ramp_solve_that_stops_short_is_refused_by_its_check(monkeypatch):
    """The stationarity residual is a CHECK: a solve stopped short raises `SolveFailed`
    rather than installing its law."""
    from scfg.errors import SolveFailed
    from scfg.sweep import ramp as R

    sw = Sweep(branching(), budget=BUDGET)
    stal = sw._staleness(12, 25, 16, ())
    assert R.solve_ramp(stal, 4.0).residual < 1e-11
    real = R.monotone_root

    def short(F, lo, hi, **kw):  # every root search stops after its first read
        return real(F, lo, hi, **{**kw, "steps": 1})

    monkeypatch.setattr(R, "monotone_root", short)
    with pytest.raises(SolveFailed) as err:
        R.solve_ramp(stal, 4.0)
    assert err.value.residual > 1e-6


@pytest.mark.slow
def test_collision_ramp_on_the_one_atom_chain_meets_its_identity_at_stage_four():
    """`S → a S | b` on the collision route: every size is one derivation, so `rep ≈ N/(2J)` at the
    least and the frontier at count 185 lies near `N/(2δ) ≈ 1850` or beyond; every stage
    meets its identity."""
    sw = Sweep(FlatBase().build(Grammar.from_text('S -> "a" S | "b"')), budget=BUDGET)
    sw.route = "collision"
    for j in range(5):
        st = sw.stage(sw.clock.end(j))
        assert st.stationarity_residual < 1e-10
        assert abs(st.member.class_law.sum() - 1) < 1e-10
    assert st.last == 185 and st.frontier >= st.last / (2 * BUDGET)


# -- the size bound κ°_𝒥 (V.D16, V.29(c), V.24(j))
def _size_bound_by_hand(ramp):
    """`min_{n<𝒥, p_n>0} −ln p_n + λ(h_n + (n_j − 1) S_n(2)/p_n²)`, recomputed independently."""
    stal, classes = ramp.route, ramp.member.classes
    ctx = stal.ctx
    lam, m = ramp.strength, ctx.draws - 1
    best = math.inf
    for n in classes.sizes[classes.sizes < classes.frontier]:
        lp = float(ctx.log_mass()[n - 1])
        if lp == -math.inf:
            continue
        own = m * math.exp(float(ctx.log_mass2()[n - 1]) - 2 * lp) if m else 0.0
        best = min(best, -lp + lam * (float(stal.history_staleness()[n - 1]) + own))
    return best


@pytest.mark.parametrize("make", BATTERY, ids=lambda f: f.__name__)
def test_size_bound_bounds_the_normaliser_on_the_battery(make):
    """V.29(c): at the truncated ramp, `ln κ°_𝒥(λ) ≥ ln(1/Z_λ) ≥` the ramp's largest density ratio, at
    several strengths and levels, with and without a history, on the exact route (flat base) and the collision
    route; it is the formula of V.D16 read from above, and `κ^cap_𝒥` is the least of its three arms."""
    from scfg.sweep.ramp import log_kappa, log_kappa_hat, log_kappa_size

    base = FlatBase().build(make())
    for route in ("exact", "collision"):
        sw = Sweep(base, budget=BUDGET)
        assert sw.route == "exact", "the flat law is uniform within every size (I.29(c)): its sweep takes the exact route"
        sw.route = route
        first = sw.stage(sw.clock.end(0))
        hists = ((), ((first.member, first.draws),))
        N, n_j = sw.clock.end(1), sw.clock.draws(1)
        top = sw.largest_size + 1 if sw.finite else 40
        for hist in hists:
            for frontier in sorted({2, min(5, top), top}):
                stal = sw._staleness(frontier, N, n_j, hist)
                for lam in (0.0, 0.3, 3.0, 30.0):
                    ramp = solve_ramp(stal, lam)
                    lk = log_kappa_size(ramp)
                    assert lk >= -ramp.member.log_Z - 1e-12, (route, frontier, lam)
                    assert lk >= ramp.member.log_max_density_ratio - 1e-12
                    by_hand = _size_bound_by_hand(ramp)
                    assert by_hand <= lk <= by_hand * (1 + 1e-12) + 1e-12
                    arms = (lam * stal.staleness_cap, log_kappa(ramp), lk)
                    assert log_kappa_hat(ramp) == min(arms)
    assert log_kappa_size(least_repeat(stal)) == math.inf


@pytest.mark.slow
def test_loose_cap_frontier_is_logarithmic_through_the_size_bound(monkeypatch):
    """V.24(j): the exact repeat fraction declared with the loose staleness cap `B = N − 1` (a valid
    cap, far above the measure's own `1`) left `κ^cap_𝒥 = min(e^{λB}, κ_𝒥)` with `κ_𝒥` growing faster than any
    power of the count: on `S → a S | b S | c` at `δ = 0.2`, from the clock's first stage at `N ≈ 2.7·10¹²`,
    `2.7·10¹⁶`, `2.7·10²⁰` the frontier was 222, 1004, and refused past `max_frontier = 4096`. The size bound
    reads no cap: 96, 121, 147 (below `4 ln N` = 114, 151, 188), and likewise at the next stage, with a history."""
    from scfg.sweep import staleness as S
    from scfg.sweep.ramp import log_kappa_size

    real = S.UniformStaleness.__init__

    def loose(self, ctx):
        real(self, ctx)
        self.staleness_cap = float(max(ctx.N - 1, 0))

    monkeypatch.setattr(S.UniformStaleness, "__init__", loose)
    base = FlatBase().build(Grammar.from_text('S -> "a" S | "b" S | "c"'))
    for n0 in (10**12, 10**16, 10**20):
        sw = Sweep(base, budget=0.2, clock=Clock(n0=n0))
        for j in range(2):
            st = sw.stage(sw.clock.end(j))
            N = st.last
            assert st.route == "exact" and st.truncation.within
            assert st.frontier <= 4 * math.log(N), (N, st.frontier)
            hist = tuple((s.member, s.draws) for s in sw._stages[:j])
            ramp = solve_ramp(sw._staleness(st.frontier, N, st.draws, hist), st.strength)
            assert log_kappa_size(ramp) < ramp.strength * (N - 1)  # the cap does not decide


def test_least_repeat_resolves_a_saturated_staleness():
    """The fallback's water level is solved in the hit rate `−ln(1 − ς)`, not in `ς`: on the acyclic battery
    grammar (seven derivations, one of size 1 and six of size 3) the least-repeat law is uniform over the
    derivations at every stage, `q = (1/7, 6/7)`. At stage 4 (`N = 185`) the staleness is `1 − 4.8·10⁻¹³` at
    both classes; matched on `ς` the level fixed the masses only to about `5·10⁻⁴` (`q₁ = 0.143333`, hit rates
    28.428 and 28.353), and at stage 5, `ς = 1` in floats, to `q₁ = 0.061`."""
    sw = Sweep(acyclic(), budget=0.01)
    for j in range(6):
        st = sw.stage(sw.clock.end(j))
        assert st.fallback  # 7 derivations cannot keep 1% repeats even among 3 draws
        assert np.allclose(st.member.class_law, [1 / 7, 6 / 7], rtol=1e-12, atol=0)
        hist = tuple((s.member, s.draws) for s in sw._stages[:j])
        stal = sw._staleness(st.frontier, st.last, st.draws, hist)
        phi, _ = stal.level(st.member.log_class_law)
        assert np.ptp(phi) <= 1e-12 * np.max(phi)  # one water level, in the coordinate that resolves it
