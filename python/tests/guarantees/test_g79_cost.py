"""G79 -- cost per distinct derivation.

Guarantee G79 (quoted):

    "At the flat base, on a reach with a non-rigid cyclic component, every stage law of the sweep through count `N`
    has strength, relative entropy from the base, frontier and expected size `O(ln N)` at every repeat measure, and
    the stage law in force at `N` has expected size at least `c ln N`: the sweep generates `Θ(N ln N)` nodes in
    expectation for at least `(1 − δ)(N − Δ)/e` expected distinct derivations, `δ` the budget and `Δ` the slack of
    the checkpoints (V.D9). The same holds at every base with a
    positive order-one gap (the base's order-one pressure above its asymptotic slope: each size's mass spreads faster
    than its heaviest derivation keeps; the gap is zero exactly when a reachable rigid component attains that
    pressure), at the flat law at every parameter below the singular point, and the stage law in force has expected
    size at least `c ln N` at every base with a reachable cyclic component. The gap is not needed: the logarithmic
    bounds hold wherever some sizes of logarithmic length are spread, each derivation holding a vanishing share of its
    size, and, the frontier's aside, at a repeat measure of bounded gradient where such sizes are spread outside a set
    of derivations whose share times that bound lies below the budget. A non-rigid reach alone does not suffice: at a
    base whose rigid cyclic component outweighs a cyclic component with choices (linear, several stays) (the unit base
    and the reference instance's Diversity base, each on a stated grammar), the largest expected size among the stage
    laws used up to a checkpoint grows linearly in the count; where a cyclic component is reachable and the heavy mass,
    read at one threshold for all sizes, stays in every size at or above one bound larger than the budget, and where
    one is reachable and each size has boundedly many derivations, the expected size of the stage law in force grows
    linearly in the count; at
    the collision measure one heavy derivation in every size is enough, at every budget; and where the derivations
    below each size are polynomially few it grows at least as a power of the count. A rigid reach alone does not make
    it linear: on one grammar of two rigid components in series whose stays have the same output it is, at the
    checkpoints, of the order of the square root of the count."

Chapter 12: V.24 (a)-(m). V.24(k) (the gap criterion: "gap₁(P) = 0 exactly when some reachable rigid component attains
𝒫(1)") is read by `scfg.sweep.order_one_gap`; V.24(l) (the floor beyond the short derivations: "𝔼_{μ_j}|τ| ≥
(1 − (δ + c)/(1 − 1/e)) · m_P(L)" at `D_{<L} ≤ cN`, item (l7) beyond the frontier, (l6) under a rising factor) by
`Stage.size_floor` and `scfg.bases.stall_guard`. V.24(h), V.36 and V.36′ (the exact tie) are run in `test_g79_tie.py`.

THIS FILE IS NUMERICAL EVIDENCE for asymptotic statements: O(ln N) and Theta(N ln N) cannot be proved on a finite run, so
each claim is checked as a finite-count regularity on the library's own stages, with the constants chosen once from the
statement's shape (stated in each docstring) and no tuning to the data:
 * flat base, non-rigid reach (lin2 = S -> a S | b S | c, delta = 0.05, counts 9 ... 1368, seven stages): strength,
   relative entropy, frontier and expected size stay below C ln N_{j+1} with C taken at the first stage and the ratio
   to ln N_{j+1} not increasing over the last four stages; expected size at least ln N_{j+1} (c = 1) and below 4 ln N;
   nodes generated through N, sum_j n_j 𝔼|t|_j, between 0.5 and 5 times N ln N; 𝔼 U(N) >= (1 - delta)(N - 1)/e from
   my oracle (the claim's second half); nodes per distinct derivation grow like ln N;
 * the flat law at other parameters (x = 0.1 and 0.35 below rho = 1/2): the same logarithmic regularity;
 * contrast witnesses: the grammar S -> a S | b, one derivation per size, obeys the exact lower bound 𝔼|t| >= (1 - delta)^2 N/4 of V.24(d) and
   𝔼 U(N) <= 2 sqrt(N l) with l the largest expected size used; the unit base on V.22's grammar (S -> <A> | <B>,
   A -> <A> | eps, B -> b1 <B> | b2 <B> | e1 | e2 | e3, delta = 0.2) has expected size at N = 25 above the lower bound of V.24(c)
   ((1 - 5 delta/4)^2 N/4) and growing in proportion to N where the flat base on the same grammar grows with ln N.
Not tested here: the heavy-derivation witness V.24(h) and V.36's tie, V.36′ (in `test_g79_tie.py`), and the constants'
dependence on the grammar; the square root on two rigid components in series; "at every repeat measure" (each instance runs under one measure, the
sweep's default); "every base with a positive order-one gap" (no sweep is run at such a base other than the flat one:
the gap is only read by `order_one_gap`); the reference instance's Diversity-base linear-growth witness (V.22's grammar
is run at the unit base only).
"""

import math

import l1oracle as L
import l1ramp as R
import numpy as np
import pytest
from conftest_l1 import slow, sweep

import scfg
from scfg import flat
from scfg.bases import FlatBase, UnitBase
from scfg.sweep import Sweep

E = math.e
V22 = '''
S -> A | B
A -> A | ε
B -> "b1" B | "b2" B | "e1" | "e2" | "e3"
'''
_RC = {}
_BASE = {}


def EL(st):
    """MY expected size of the stage law (`l1ramp.my_expected_size`); the base was registered at creation."""
    return R.my_expected_size(_BASE[id(st)], st)


def reg(chain, base):
    for s in chain:
        _BASE[id(s)] = base
    return chain


def lin2_stages(top=1368):
    return reg(R.chain_of("lin2", top), scfg.Grammar.from_text('S -> "a" S | "b" S | "c"').flat_base())


# ------------------------------------------------------------------------ flat base, non-rigid reach
@slow
def test_strength_divergence_frontier_size_are_logarithmic():
    chain = lin2_stages()
    rows = [(math.log(s.last), s.strength, s.relative_entropy, s.frontier, EL(s)) for s in chain[1:]]
    for col, name in ((1, "strength"), (2, "relative entropy"), (3, "frontier"), (4, "expected size")):
        ratio = [r[col] / r[0] for r in rows]  # value / ln N_{j+1}
        assert max(ratio) <= ratio[0] * 1.05, (name, ratio)  # O(ln N): bounded by the constant at the first stage
        assert ratio[-1] <= ratio[-4] * 1.05, (name, ratio)  # not growing over the last four stages
    # the growth is sublinear in N by far: the last stage's values are within a factor 3 of the first stage's
    # although N grew by 150-fold
    first, last = chain[1], chain[-1]
    assert last.last / first.last > 100
    for a, b in ((first.strength, last.strength), (first.frontier, last.frontier), (EL(first), EL(last))):
        assert b <= 3.0 * a


@slow
def test_stage_in_force_has_expected_size_at_least_c_ln_N():
    """c = 1: 𝔼|t| of the stage law in force at N (stage containing N, N_{j} < N <= N_{j+1}) is at least ln N, and the
    growth rate of 𝔼|t| in ln N between the last stages is positive (it keeps growing: 1.4 per e-fold)."""
    chain = lin2_stages()
    for s in chain:
        assert EL(s) >= math.log(s.last), (s.index, EL(s))
        assert EL(s) >= math.log(s.first)  # also at the first count of the stage
        assert EL(s) <= 4 * math.log(s.last)
    ell = [EL(s) for s in chain]
    assert all(ell[i] < ell[i + 1] for i in range(len(ell) - 1))
    slope = (EL(chain[-1]) - EL(chain[-4])) / (math.log(chain[-1].last) - math.log(chain[-4].last))
    assert slope > 0.5


@slow
def test_nodes_generated_are_theta_N_ln_N_for_the_stated_distinct_count():
    chain = lin2_stages()
    g, _ = sweep("lin2")
    x = flat.unit_parameter(g)
    rc = R.RunOfChain(g, x, chain)
    delta = 0.05
    ratios, per_distinct = [], []
    for k, s in enumerate(chain):
        if s.last < 9:
            continue
        nodes = sum(c.draws * EL(c) for c in chain[: k + 1])  # 𝔼 nodes through N_{k+1}
        # the counter skeleton's fresh root is not a node of YOUR grammar: expected_size excludes it (stage doc)
        N = s.last
        ratios.append(nodes / (N * math.log(N)))
        eu = rc.eu(N)
        assert eu >= (1 - delta) * (N - 1) / E
        per_distinct.append(nodes / eu)
    assert all(0.5 <= r <= 5.0 for r in ratios), ratios
    # nodes per distinct derivation grow slowly, like ln N: below 6 ln N and increasing
    assert all(per_distinct[i] < per_distinct[i + 1] for i in range(len(per_distinct) - 1))
    assert all(p <= 6 * math.log(c.last) for p, c in zip(per_distinct, [c for c in chain if c.last >= 9]))


# ------------------------------------------------- the flat law at every parameter below the singular point
_FLATX = {}


def flat_x_stage(x, count):
    key = (x, count)
    if key not in _FLATX:
        g = scfg.Grammar.from_text('S -> "a" S | "b" S | "c"')
        if x not in _FLATX:
            _FLATX[x] = Sweep(g, budget=0.05, eta=0.05, base=FlatBase(x=x))
        _FLATX[key] = reg([_FLATX[x].stage(count)], FlatBase(x=x).build(g))[0]
    return _FLATX[key]


@slow
@pytest.mark.parametrize("x", [0.1, 0.35])
def test_flat_law_at_other_parameters_is_logarithmic_too(x):
    """V.24(g): at the flat law with parameter x < rho (here 0.1 and 0.35, rho = 1/2) the sweep's expected size is
    O(ln N) and at least c ln N (c = 0.5 here; the constants depend on x)."""
    chain = [flat_x_stage(x, c) for c in (9, 25, 68)]
    ell = [EL(s) for s in chain]
    lnN = [math.log(s.last) for s in chain]
    assert all(e >= 0.5 * v for e, v in zip(ell, lnN))
    assert all(e <= 6 * v for e, v in zip(ell, lnN))
    ratio = [e / v for e, v in zip(ell, lnN)]
    assert ratio[-1] <= ratio[0] * 1.05  # 𝔼|t|/ln N does not grow
    assert ell[-1] < 4 * ell[0] and chain[-1].last / chain[0].last > 7  # while N grew 7.5-fold
    assert chain[-1].strength <= 2 * chain[0].strength


# ----------------------------------------------------------------------- witnesses: linear cost
@slow
def test_one_derivation_per_size_is_linear():
    """V.24(d) (`PricedGrammars.Book.ChapterV.lawMeanSize_stageLaws_linear_of_exactCount_le_one`): with one derivation per size, "the budget forces
    ℓ ≥ (1 − δ)² N/4 at every checkpoint N = N_{j+1}", ℓ the LARGEST expected size of the stage laws used up to N —
    some law used up to N_{j+1} has that size, not every stage law — and 𝔼 U(N) <= 2 sqrt(N l). Checked on the running
    maximum over the stages used (exact constants)."""
    delta = 0.1
    chain = R.chain_of("rigid", 25)
    g, _ = sweep("rigid")
    reg(chain, g.flat_base())
    x = flat.unit_parameter(g)
    rc = R.RunOfChain(g, x, chain)
    ell_max = 0.0
    for s in chain:
        ell_max = max(ell_max, EL(s))                          # the largest expected size used up to s.last
        assert ell_max >= (1 - delta) ** 2 * s.last / 4, (s.last, ell_max)
        assert rc.eu(s.last) <= 2 * math.sqrt(s.last * ell_max) * (1 + 1e-9)
    # linear growth: 𝔼|t| / N is bounded below, unlike lin2 where it decays
    ratios = [EL(s) / s.last for s in chain]
    assert ratios[-1] >= 0.5 * ratios[1]


_V22 = {}


def v22_stage(kind, count):
    key = (kind, count)
    if key not in _V22:
        g = scfg.Grammar.from_text(V22)
        base = UnitBase() if kind == "unit" else FlatBase()
        if kind not in _V22:
            _V22[kind] = Sweep(g, budget=0.2, eta=0.1, base=base)
        _V22[key] = reg([_V22[kind].stage(count)], base.build(g))[0]
    return _V22[key]


@slow
def test_unit_base_on_the_nonrigid_witness_grows_linearly_while_flat_grows_with_ln_N():
    """V.24(c) (`PricedGrammars.Book.ChapterV.witness_tiedBranchGrammar_lawMeanSize_linear`): on S -> <A> | <B>, A -> <A> | eps, B -> b1<B> | b2<B> |
    e1 | e2 | e3 the unit base (the rigid component A outweighs B's two stays) forces "the largest expected size ℓ of
    the stage laws used up to N to satisfy ℓ ≥ (1 − 5δ/4)² N/4 − O(1) at every checkpoint" (delta = 0.2: 0.14 N) —
    checked on the largest expected size among the stages I read up to each checkpoint (a subset of those used, so
    the check implies the clause; it is not claimed of every stage law) — and the ratio 𝔼|t|/N does not decay between N = 9 and 25; the flat base on the same grammar has 𝔼|t|/N decaying (logarithmic
    growth). (The delta = 0.1 run is the last test.)"""
    delta = 0.2
    bound = (1 - 5 * delta / 4) ** 2 / 4
    u9, u25 = v22_stage("unit", 9), v22_stage("unit", 25)
    f9, f25 = v22_stage("flat", 9), v22_stage("flat", 25)
    assert u25.route == "collision" and f25.route == "exact"
    for s, used in ((u9, (u9,)), (u25, (u9, u25))):
        assert max(EL(t) for t in used) >= bound * s.last
    assert EL(u25) / u25.last >= EL(u9) / u9.last * 0.9  # proportional to N
    assert EL(f25) / f25.last <= EL(f9) / f9.last * 0.7  # decays: logarithmic
    assert EL(u25) > 2.5 * EL(f25)  # far costlier than the flat base at the same count


@slow
def test_unit_base_collision_route_runs_at_delta_one_tenth():
    g = scfg.Grammar.from_text(V22)
    sw = Sweep(g, budget=0.1, eta=0.1, base=UnitBase())
    sw.stage(9)
    st = sw.stage(25)
    assert st.frontier > 0


@slow
def test_stage_expected_size_property_is_the_mean_of_the_stage_law():
    """`Stage.expected_size` (documented: 𝔼_{mu_j}|t|) equals my reading of V.D17 (classes below 𝒥 plus the saturated
    class's mass times the base's conditional mean size beyond 𝒥)."""
    chain = lin2_stages(25)
    for s in chain:
        assert s.expected_size == pytest.approx(EL(s), rel=1e-6), (s.index, s.expected_size, EL(s))


# ------------------------------------------------------------------- V.24(k): the gap criterion
V22_ONE_EXIT = '''
S -> A | B
A -> A | ε
B -> "b1" B | "b2" B | "e"
'''
K_PAREN = '''
S -> A | B
A -> A T | "e"
T -> "t"
B -> B | B | "f"
'''


def test_gap_criterion_on_v22_both_sides():
    """V.24(i), (k): on V.22's grammar at the unit base (`a = 1 − 1/√2 > b`) the rigid `A` turns at the top rate
    `ln a = 𝒫(1)` (V.22: `𝒫(1) = max(ln a, ln 2 + ln(b/2))`): the gap is zero, not certified positive; with `B`'s exits
    reduced to one the unit base has `b > a` and the gap is positive (V.24(e) applies)."""
    from scfg.sweep import order_one_gap

    p = scfg.Grammar.from_text(V22).unit_base()
    a, b = float(p.probabilities[("A", 0)]), 2 * float(p.probabilities[("B", 0)])
    assert a == pytest.approx(1 - 1 / math.sqrt(2), rel=1e-9) and a > b
    gap = order_one_gap(p)
    assert gap.cyclic and gap.positive is None and not gap.logarithmic
    assert [comp.rules for comp in gap.top] == [("A",)] and gap.top[0].nodes == 1
    assert gap.top[0].rate == pytest.approx(math.log(a), rel=1e-12)
    lo, hi = gap.pressure
    assert lo - 1e-9 <= max(math.log(a), math.log(2) + math.log(b / 2)) <= hi + 1e-9
    p2 = scfg.Grammar.from_text(V22_ONE_EXIT).unit_base()
    a2, b2 = float(p2.probabilities[("A", 0)]), 2 * float(p2.probabilities[("B", 0)])
    assert b2 > a2
    gap2 = order_one_gap(p2)
    assert gap2.positive is True and gap2.logarithmic and gap2.top == ()
    assert [comp.rules for comp in gap2.rigid] == [("A",)] and gap2.rigid[0].rate_upper < gap2.pressure[0]


def test_gap_criterion_counts_the_nodes_per_turn():
    """V.24(k)'s parenthesis: on S -> <A> | <B>, A -> <A><T> | e, T -> t, B -> <B> | <B> | f at the unit base, `A`'s rate
    is `ln(0.2192…)/2 = 𝒫(1)` with two nodes per turn (the hanging single-derivation `T`): the gap is zero."""
    from scfg.sweep import order_one_gap

    p = scfg.Grammar.from_text(K_PAREN).unit_base()
    gap = order_one_gap(p)
    (comp,) = gap.rigid
    assert comp.rules == ("A",) and comp.nodes == 2
    assert math.exp(2 * comp.rate) == pytest.approx(0.2192, abs=1e-4)
    assert gap.positive is None and gap.top == (comp,)
    lo, hi = gap.pressure
    assert lo - 1e-9 <= comp.rate <= hi + 1e-9


def test_gap_criterion_at_a_tie_of_rigid_components_and_with_no_rigid_component():
    """V.24′: A -> x<A> | <B>, B -> x<B> | e at both stay outputs 3/5: both cyclic components rigid at the rate ln(3/5),
    the gap zero, and size n has exactly n − 1 derivations, each of mass (3/5)^(n−2)(2/5)² (no derivation is heavy). With no reachable rigid component the gap is positive at every base (V.24(k)), nothing computed; on a finite
    Der(s) the gap is undefined (V.D19)."""
    from scfg.sweep import order_one_gap

    g = scfg.Grammar.from_text('A -> "x" A | B\nB -> "x" B | "e"')
    p = g.import_probabilities({("A", 0): 0.6, ("A", 1): 0.4, ("B", 0): 0.6, ("B", 1): 0.4})
    gap = order_one_gap(p)
    assert sorted(comp.rules for comp in gap.top) == [("A",), ("B",)] and gap.positive is None
    assert all(comp.rate == pytest.approx(math.log(0.6), rel=1e-12) for comp in gap.rigid)
    # W-V.24′'s count and masses (`PricedGrammars.Book.ChapterV.witness_rigidSeriesGrammar_orderOneGap_eq_zero`): size n has exactly n − 1
    # derivations, each of mass (3/5)^(n−2) (2/5)^2 — my brute enumeration of every derivation up to size 10, the
    # masses read on the library's rows.
    import l4oracle as L4

    Pr = np.asarray(p.probabilities.array, dtype=float)
    pn = L4.pindex(g)
    by_size = {}
    for d in L4.derivations(g, 10):
        by_size.setdefault(L4.size_of(d), []).append(L4.prob(d, Pr, pn))
    for n_ in range(1, 11):
        masses = by_size.get(n_, [])
        assert len(masses) == max(n_ - 1, 0), (n_, len(masses))
        assert masses == pytest.approx([0.6 ** (n_ - 2) * 0.4**2] * (n_ - 1), rel=1e-12)
    for text in ('S -> S S | "a"', 'S -> "a" S | "b" S | "c"'):
        gap = order_one_gap(scfg.Grammar.from_text(text).unit_base())
        assert gap.positive is True and gap.rigid == () and gap.pressure is None and gap.logarithmic
    gap = order_one_gap(scfg.Grammar.from_text('S -> "a" | "b"').unit_base())
    assert not gap.cyclic and gap.positive is None


# --------------------------------------------- V.24(l): the floor beyond the short derivations
def _my_floor(g, x, N, delta, c, size=None, H=200):
    """MY floor at the flat law x: L_c from my exact counting sequence (D_{<L} ≤ cN), m_P(L) from my size law and my n̄."""
    p, d = L.flat_size_law(g, x, H)
    short = np.cumsum(d)  # short[n] = D_{<n+1}
    Lc = max(n for n in range(1, H) if short[n - 1] <= c * N)
    size = Lc if size is None else size
    nbar = L.expected_size_from_series(g, x)
    m = (nbar - sum(n * p[n] for n in range(size))) / (1 - sum(p[:size]))
    return Lc, (1 - (delta + c) / (1 - math.exp(-1))) * m


@slow
def test_size_floor_holds_on_every_stage_of_the_flat_run():
    """V.24(l), items (l6) and (l7) of Theorem 12.19, on lin2 at the flat base (δ = 0.05): at every stage `Stage.size_floor()` names the largest L
    with D_{<L} ≤ c·N_{j+1} (c = (1 − 1/e − δ)/2), its floor equals MY (1 − (δ + c)/(1 − 1/e))·m_P(L), and the stage
    law's expected size is at least it."""
    chain = lin2_stages()
    g = scfg.Grammar.from_text('S -> "a" S | "b" S | "c"')
    x = flat.unit_parameter(g)
    delta = 0.05
    c = (1 - 1 / E - delta) / 2
    for s in chain:
        f = s.size_floor()
        Lc, mine = _my_floor(g, x, s.last, delta, c)
        assert f.size == Lc and f.c == pytest.approx(c) and f.clause in ("(l6)", "(l7)")
        assert f.clause == ("(l7)" if Lc >= s.frontier else "(l6)")
        assert f.floor == pytest.approx(mine, rel=1e-8)
        assert EL(s) >= f.floor


def test_size_floor_beyond_the_frontier_and_its_refusals():
    """V.24(l), item (l7): a stage whose frontier is at most L carries the floor unconditionally — here a base meeting the
    budget alone (strength 0, frontier 1) on S -> T T T T T T, T -> t1 | … | t20 | u<T> (D_{<7} = 0); an L beyond
    the largest one D_{<L} ≤ cN admits is refused, as is a finite Der(s)."""
    T = " | ".join(f'"t{i}"' for i in range(20))
    g = scfg.Grammar.from_text(f'S -> T T T T T T\nT -> {T} | "u" T')
    sw = Sweep(g, budget=0.05)
    for count in (1, 25, 185):
        st = sw.stage(count)
        assert st.frontier == 1
        f = st.size_floor()
        assert f.size == 7 and f.clause == "(l7)" and f.tail_mass == pytest.approx(1.0)
        assert f.floor == pytest.approx(f.coefficient * st.expected_size, rel=1e-9) and f.floor <= st.expected_size
        with pytest.raises(scfg.Refused):
            st.size_floor(size=8)  # D_{<8} = 20^6 > c·N
    with pytest.raises(scfg.Refused):
        Sweep(scfg.Grammar.from_text('S -> "a" | "b"'), budget=0.3).stage(1).size_floor()
