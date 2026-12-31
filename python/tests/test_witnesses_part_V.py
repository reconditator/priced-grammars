"""Chapter 12's witness grammars against the book's statements: V.25(c) (a small frontier), W-V.20 (the strength dips),
V.31(d) (the exact fraction is no function of the size strata), V.24(i) (the Diversity base), W-V.24′ (rigid
components in series), V.43(e)″ (bounded entries never lower the exponent), V.43‴ (an infinite density ratio). Every number a statement gives for its witness is reproduced to the stated precision; where
the package cannot hold the statement's base (W-V.20's `u = 10^{−30}`) its numbers are reproduced by the two-class
model its Lean docstring names, and the package is read at a representable `u` on the same side of every comparison."""

import math
from fractions import Fraction

import numpy as np
import pytest
from witnesses import W_V_22, W_V_20_dip, W_V_24_prime, W_V_25_tail, W_V_31_d, W_V_43_prime, W_V_43_ratio

import scfg
from scfg.draw import log_probability
from scfg.sweep import Clock, Sweep, order_one_gap
from scfg.sweep.laps import ForcedLaw, Ranges
from scfg.sweep.ramp import solve_ramp, strength
from scfg.sweep.staleness import CollisionStaleness, Context, UniformStaleness

# ---------------------------------------------------------------- V.25(c): the truncated ramp at a small frontier

def _derivations(priced, count=40):
    return scfg.enumerate(priced, first=0, count=count)


def _truncated_ramps(base):
    """Ramps at the frontier `2` over several stages, histories and strengths (the statement reads every one)."""
    sw = Sweep(base, budget=0.05, clock=Clock(1))
    H = 400
    sw.tables.extend(H)
    out, hist = [], ()
    for j in range(3):
        N, nj = sw.clock.end(j), sw.clock.draws(j)
        stal = CollisionStaleness(Context(sw.tables, sw.classes(2), N, nj, hist, H))
        ramps = [solve_ramp(stal, lam) for lam in (0.0, 0.7, 3.0, 11.0)]
        out += ramps
        hist += ((ramps[2].member, nj),)
    return out


@pytest.mark.parametrize("charge", [None, scfg.UnitCharge(), {("s", 0): 0.3, ("s", 1): 2.0, ("A", 0): 1.7, ("A", 1): 0.05}])
def test_v25c_the_truncated_ramp_at_frontier_two_is_a_pricing(charge):
    """V.25(c) witness (`PricedGrammars.Book.ChapterV.witness_selfLoopTailGrammar_chart_eq_truncatedProjection`): on `s → a | ⟨A⟩`, `A → ⟨A⟩ | b` a cyclic component is reachable and the
    truncated ramp at the frontier `2` is the pricing of `G` at a share vector, at every positive charge. The ramp's
    factor `ln(q_n/p_n)` is one value on every size `≥ 2` (all in the saturated class); the law it gives, `P(τ)·q_c/p_c`,
    is entered by IMPORT (the chart: rows `(q_1, 1 − q_1)` at `s`, the base's at `A`) at each charge, and the pricing
    output of that share vector reproduces every enumerated derivation's mass to `1e-12`."""
    base = W_V_25_tail.priced()
    assert {r for comp in order_one_gap(base).rigid for r in comp.rules} == {"A"}  # the cyclic {A} is reached
    pA = [float(base.probabilities[("A", i)]) for i in (0, 1)]
    for ramp in _truncated_ramps(base):
        m = ramp.member
        factor = np.asarray(m.log_ratio(np.arange(1, 30)), dtype=float)
        assert np.allclose(factor[1:], factor[1], atol=1e-12)  # constant through {A}
        q1 = math.exp(float(m.log_class_law[0]))
        q = W_V_25_tail.grammar().import_probabilities({"s": [q1, 1 - q1], "A": pA}, charge=charge)
        if charge is not None:
            assert q.shares is not None  # a share vector at that charge prices it
        for d in _derivations(base):
            want = log_probability(base, d) + float(m.log_ratio(np.array([d.size]))[0])
            assert log_probability(q, d) == pytest.approx(want, abs=1e-12)


def test_v25c_at_a_larger_frontier_the_ramp_is_no_pricing():
    """V.25(c)'s main clause on the same skeleton: every pricing of `G` has a geometric factor from size `2` on
    (V.25(e)), while the ramp at strength `λ > 0` and frontier `6` has a factor `exp(−λ ς_n)` that is not affine in `n`
    over the sizes `2..6` through `{A}`: no share vector at any charge prices it."""
    base = W_V_25_tail.priced()
    sw = Sweep(base, budget=0.05, clock=Clock(1))
    sw.tables.extend(400)
    stal = CollisionStaleness(Context(sw.tables, sw.classes(6), 3, 3, (), 400))
    f = np.asarray(solve_ramp(stal, 3.0).member.log_ratio(np.arange(2, 7)), dtype=float)
    assert np.max(np.abs(np.diff(f, 2))) > 1e-3


# ---------------------------------------------------------------- W-V.20: the strength dips

def _two_class_strengths(delta=Fraction(1, 20)):
    """The two-class model of V.20(c)'s witness (`PricedGrammars.Book.ChapterV.witness_selfLoopTailGrammar_strength_dip`, its docstring), in the `u → 0` limit: at the frontier `2` two classes, the block `{e}` (base mass `9/10`) and
    the sea of long derivations, whose atoms never collide. With the block at mass `q` at stage `j` (`n_j` draws,
    history masses `q_i` with `n_i` draws, `N` draws through the stage): `𝔼U(N) = 1 − A(1 − q)^{n_j} + Σ_i n_i(1 − q_i)
    + n_j(1 − q)`, `A = Π_i(1 − q_i)^{n_i}`; `rep = 1 − 𝔼U/N` decreases in `λ`, the budget is met at `rep = δ`; the
    stationarity form `q/(1 − q) = 9 e^{−λ ς}` (V.27(a)) with the block's staleness `ς = 1 − A(1 − q)^{n_j − 1}` (the sea's
    is `0`) gives `λ = (ln 9 − logit q)/ς`. Returns `[(q_j, λ_j, λ_j(·))]` for stages `0, 1` of the clock `1, 3, 9`,
`λ_j(q)` the strength read at a block mass `q` (decreasing in `q`)."""
    clock, out, hist = Clock(1), [], []
    for j in (0, 1):
        N, nj = clock.end(j), clock.draws(j)
        A = math.prod((1 - qi) ** ni for qi, ni in hist)
        hist_draws = sum(ni * (1 - qi) for qi, ni in hist)

        def rep(q):
            return 1 - (1 - A * (1 - q) ** nj + hist_draws + nj * (1 - q)) / N

        assert rep(0.9) > float(delta)  # the base misses: λ > 0, and F_1 = {P} cannot meet the budget
        lo, hi = 0.0, 0.9
        for _ in range(200):
            mid = (lo + hi) / 2
            lo, hi = (mid, hi) if rep(mid) <= float(delta) else (lo, mid)
        q = lo
        lam = (math.log(9) - math.log(q / (1 - q))) / (1 - A * (1 - q) ** (nj - 1))
        out.append((q, lam, lambda x, A=A, nj=nj: (math.log(9) - math.log(x / (1 - x))) / (1 - A * (1 - x) ** (nj - 1))))
        hist.append((q, nj))
    return out


def test_w_v20_the_pin_numbers_in_the_two_class_model():
    """V.20(c) witness W-V.20 (`PricedGrammars.Book.ChapterV.witness_selfLoopTailGrammar_strength_dip`): the clock `1, 3, 9`; stage `0` meets the budget at a block output in
    `[2328/10⁴, 2329/10⁴]` and `λ_0 > 8.23`; stage `1` at `q ≈ 794/10⁴` and `λ_1 < 6.63`: the strength dips. The
    guide's power inequality `(9/r_c)^42 < (9/r_a)^70`, `r = q/(1 − q)` at `q_c = 794/10⁴`, `q_a = 2329/10⁴`, exactly."""
    clock = Clock(W_V_20_dip.N0)
    assert [clock.checkpoint(k) for k in range(3)] == [1, 3, 9]
    (q0, lam0, at0), (q1, lam1, at1) = _two_class_strengths()
    assert 0.2328 <= q0 <= 0.2329 and lam0 >= at0(0.2329) > 8.23
    assert q1 >= 0.0794 and lam1 <= at1(0.0794) < 6.63  # the budget is already met at 794/10⁴
    assert lam0 > 8.23 > 6.63 > lam1
    r = lambda q: q / (1 - q)  # noqa: E731
    qc, qa = Fraction(794, 10**4), Fraction(2329, 10**4)
    assert (9 / r(qc)) ** 42 < (9 / r(qa)) ** 70


def test_w_v20_the_package_strengths_dip_at_frontier_two():
    """W-V.20 on the package (`PricedGrammars.Book.ChapterV.witness_selfLoopTailGrammar_strength_dip`): the exact repeat measure at the frontier `2` (the uniform route: every
    size has one derivation, `d_n = 1`, so the base is uniform within every size), the stage strengths of the clock
    `1, 3, 9` at `δ = 1/20`. A double cannot hold `u = 10^{−30}`; at `u = 10^{−3}` the sea's collisions are `≈ u/200`
    and the readings sit on the statement's side of `8.23` and below `λ_0`: `λ_0 = 8.286 > 8.23`, `λ_1 = 6.770 < λ_0`; at
    `u → 0` they tend to the two-class model's (`λ_1 < 6.63`). Each strength is certified to its bracket, and the
    package's block mass at stage `0` lies within `10^{-3}` of the statement's `[0.2328, 0.2329]`. The frontier itself is
    not reproduced: the package's truncation certificate (V.29) does not qualify `2` on this reach."""
    u = 1e-3
    base = W_V_20_dip.priced(u)
    sw = Sweep(base, budget=W_V_20_dip.DELTA, eta=W_V_20_dip.ETA, clock=Clock(W_V_20_dip.N0))
    assert sw.route == "exact" and sw.blocks is None  # `flat.is_flat`: one derivation per size, the uniform route
    H = int(25 / u)
    sw.tables.extend(H)
    assert np.allclose(sw.tables.count("S")[1:H + 1], 1.0)  # one derivation per size: uniform within every size
    hist, lams, qs = (), [], []
    for j in (0, 1):
        N, nj = sw.clock.end(j), sw.clock.draws(j)
        ramp = strength(UniformStaleness(Context(sw.tables, sw.classes(2), N, nj, hist, H)), W_V_20_dip.DELTA)
        assert ramp is not None and ramp.repeat.value <= W_V_20_dip.DELTA
        lo, hi = ramp.strength_bracket
        assert hi - lo <= 1e-6 * hi
        lams.append(ramp.strength)
        qs.append(math.exp(float(ramp.member.log_class_law[0])))
        hist += ((ramp.member, nj),)
    assert lams[0] > 8.23 and lams[1] < lams[0]
    assert lams[0] == pytest.approx(8.286, abs=1e-3) and lams[1] == pytest.approx(6.770, abs=1e-3)
    assert abs(qs[0] - 0.23285) < 1e-3
    (_, lam0, _), (_, lam1, _) = _two_class_strengths()
    assert lam0 < lams[0] and lam1 < lams[1]  # the sea's collisions only raise the strength; the limit is below


# ---------------------------------------------------------------- V.31(d): the exact fraction

def test_v31d_same_size_strata_different_expected_distinct():
    """V.31(d) (`PricedGrammars.Book.ChapterV.lintegral_distinctCount_sweepMeasure_eq_tsum`): `S → a | b | c` at `(1/2, 1/4, 1/4)` and `(1/6, 5/12, 5/12)` — both pricing outputs
    (IMPORT reads them, I.21) — have equal size strata at orders one and two (`3/8` at size 1, `0` elsewhere) and different
    `𝔼 U(3)` under three draws from the one law: `65/32` against `583/288` (`Σ P³ = 5/32` against `43/288`). The
    collision route, which reads the size strata only, cannot tell them apart; the exact `𝔼 U(3)`, a sum over the
    derivations of the package's masses, can."""
    assert sum(r ** 2 for r in W_V_31_d.ROWS_P) == sum(r ** 2 for r in W_V_31_d.ROWS_Q) == Fraction(3, 8)
    assert sum(r ** 3 for r in W_V_31_d.ROWS_P) == Fraction(5, 32)
    assert sum(r ** 3 for r in W_V_31_d.ROWS_Q) == Fraction(43, 288)
    exact = {}
    readings = []
    for rows in (W_V_31_d.ROWS_P, W_V_31_d.ROWS_Q):
        p = W_V_31_d.priced(rows)
        tables = scfg.counting.SizeTables.of(p, horizon=4)
        assert tables.mass("S")[1:5] == pytest.approx([1.0, 0, 0, 0], abs=1e-15)
        assert tables.mass2("S")[1:5] == pytest.approx([3 / 8, 0, 0, 0], abs=1e-15)
        ders = _derivations(p, 3)
        assert len(ders) == 3
        exact[rows] = sum(1 - (1 - math.exp(log_probability(p, d))) ** 3 for d in ders)
        sw = Sweep(p, budget=0.05, clock=Clock(1), measure="collision")
        sw.tables.extend(4)
        ctx = Context(sw.tables, sw.classes(2), 3, 3, (), 4)
        readings.append(CollisionStaleness(ctx).repeat(np.zeros(len(ctx.classes.sizes))).value)
    assert exact[W_V_31_d.ROWS_P] == pytest.approx(65 / 32, abs=1e-12)
    assert exact[W_V_31_d.ROWS_Q] == pytest.approx(583 / 288, abs=1e-12)
    assert Fraction(65, 32) == 3 - Fraction(9, 8) + Fraction(5, 32)
    assert Fraction(583, 288) == 3 - Fraction(9, 8) + Fraction(43, 288)
    assert Fraction(65, 32) != Fraction(583, 288)
    assert readings[0] == pytest.approx(readings[1], abs=1e-14)


# ---------------------------------------------------------------- V.24(i): the Diversity base on V.22's grammar

def test_v24i_the_diversity_base_is_among_the_bases_of_c():
    """V.24(i) Diversity witness (`PricedGrammars.Book.ChapterV.witness_tiedBranchGrammar_diversityBase_rows`): on V.22's grammar the Diversity base's rows at `A` and
    `B` are the unit base's (those rules reference nothing outside their components), of V.22's form `(a, 1 − a)`,
    `(b/2, b/2, (1 − b)/3 ×3)` with `0 < b < a < 1` (`a = 1 − 1/√2`), and proper, strictly positive, subcritical;
    by `PricedGrammars.Book.ChapterV.witness_tiedBranchGrammar_orderOneGap` (`a ≥ b`) its order-one gap is `0`: the rigid `{A}` turns at the top rate `ln a`."""
    div, unit = W_V_22.diversity_base(), W_V_22.unit_base()
    P = {k: float(v) for k, v in div.probabilities.items()}
    for key in [("A", 0), ("A", 1)] + [("B", i) for i in range(5)]:
        assert P[key] == pytest.approx(float(unit.probabilities[key]), rel=1e-12)
    a, b = P[("A", 0)], 2 * P[("B", 0)]
    assert a == pytest.approx(1 - 1 / math.sqrt(2), rel=1e-12)
    assert 0 < b < a < 1
    assert P[("A", 1)] == pytest.approx(1 - a, rel=1e-12) and P[("B", 1)] == pytest.approx(b / 2, rel=1e-12)
    assert all(P[("B", i)] == pytest.approx((1 - b) / 3, rel=1e-12) for i in (2, 3, 4))
    assert all(v > 0 for v in P.values())
    for rule in ("S", "A", "B"):
        assert sum(v for (r, _), v in P.items() if r == rule) == pytest.approx(1.0, abs=1e-12)
    assert math.isfinite(div.expected_size())  # subcritical
    gap = order_one_gap(div)
    assert gap.positive is None and [c.rules for c in gap.top] == [("A",)]
    assert gap.top[0].rate == pytest.approx(math.log(a), rel=1e-12)


def test_an_outside_rule_with_two_derivations_makes_the_order_one_gap_positive():
    """V.24(k): a component is rigid when nothing is chosen round its turn. In `S → A S | c` each turn of `S` chooses one
    of the two derivations of `A`, so nothing is rigid and the gap is positive; with `A → a` alone the turn has no choice."""
    chooses = order_one_gap(scfg.Grammar.from_text('S -> A S | "c"\nA -> "a" | "b"').price())
    assert chooses.cyclic and chooses.rigid == () and chooses.positive is True and chooses.logarithmic
    fixed = order_one_gap(scfg.Grammar.from_text('S -> A S | "c"\nA -> "a"').price())
    assert [c.rules for c in fixed.rigid] == [("S",)] and fixed.positive is None


# ---------------------------------------------------------------- V.43(e)″: bounded entries never lower the exponent

def _critical(law, lo, hi, steps=30):
    for _ in range(steps):
        mid = (lo + hi) / 2
        lo, hi = (lo, mid) if math.isfinite(law.powered_sum(mid).value) else (mid, hi)
    return lo, hi


def _jensen_floor(L, beta):
    """W-V.43′'s forced powered sum from below, independent of the package (as in `test_laps_exponent`): Jensen over
    the decorations gives a level system whose value is at most the stage law's powered sum; `inf` once it diverges."""
    a, c, h = 0.3 ** beta, 0.7 ** beta, 0.5 ** beta
    A, B, C = a * h, a * h + c * h - 1, c * h
    disc = B * B - 4 * A * C
    if disc < 0:
        return math.inf
    X = [(-B - math.sqrt(disc)) / (2 * A)]
    Y = [h * (X[0] + 1)]
    for ell in range(1, L + 1):
        FY, FX = sum(Y) / ell, sum(X) / ell
        yy = X[ell - 1]
        den = 1 - a * 0.5 * FY
        if den <= 0:
            return math.inf
        X.append((a * 0.5 * FX * yy + c * yy) / den)
        Y.append(yy)
    return X[L]


def test_v43e_lower_bound_on_w_v43_prime():
    """V.43(e) (`PricedGrammars.Book.ChapterV.lawCriticalOrder_derivationMeasure_le_forcedLaw`): under the entry bound alone, `β*(μ) ≥ β*(P)`. W-V.43′ has entry bound `K = 1`
    (and no forced-stay bound, so V.43(e)′'s density constant is `inf` and nothing else applies); the base's exponent
    is `0.9692…` (bisection on the package's powered sum) and at every order below it — `0.95`, `0.96`, `0.969` — the
    Jensen floor of the stage law's powered sum diverges for the minima `L = 1, 4, 8, 12`: the stage law's exponent is
    at least the base's."""
    q = W_V_43_prime.priced()
    lo, hi = _critical(ForcedLaw.base_law(q), 0.9, 1.0)
    assert lo >= 0.9692 and hi < 0.9693
    for L in (1, 4, 8, 12):
        assert ForcedLaw(q, Ranges((L,), (1,))).density_bound().K == 1
        for beta in (0.95, 0.96, 0.969):
            assert not math.isfinite(_jensen_floor(L, beta))


@pytest.mark.parametrize("text,rows,L", [
    ('A -> A | A T | "a"\nT -> "t"', {"A": [0.3, 0.3, 0.4], "T": [1.0]}, (1, 2, 4)),
    ('A -> "c" A | "a"', {"A": [0.4, 0.6]}, (1, 3, 7)),
])
def test_v43e_lower_bound_with_one_decoration_per_derivation(text, rows, L):
    """V.43(e) where the decorated powered sum is the stage law's own (one decoration per derivation, width one, one
    entry: `K = 1`): the stage law's critical order, by bisection on the package's powered sum, is never below the
    base's (`0.5757…` on W-V.43's `A`; `0` on the chain, where both sums converge at every `β > 0`)."""
    q = scfg.Grammar.from_text(text).import_probabilities(rows)
    base_lo, _ = _critical(ForcedLaw.base_law(q), 0.01, 1.0)
    for ell in L:
        law = ForcedLaw(q, Ranges((ell,), (1,)))
        assert law.density_bound().K == 1
        _, hi = _critical(law, 0.01, 1.0)
        assert hi >= base_lo


# ---------------------------------------------------------------- W-V.24′: two rigid components in series

def test_w_v24_prime_size_n_has_n_minus_one_derivations_of_one_mass():
    """W-V.24′ (`PricedGrammars.Book.ChapterV.witness_rigidSeriesGrammar_orderOneGap_eq_zero`): on `A → x⟨A⟩ | ⟨B⟩`, `B → x⟨B⟩ | e` at both
    stay outputs `3/5` both components are rigid at the rate `ln(3/5)` and the gap is zero (the floats report the tie,
    `positive is None`, both on top); size `n` has exactly `n − 1` derivations, each of mass `(3/5)^{n−2}(2/5)²`
    (sizes ≤ 12, enumerated in the canonical order, which runs by size)."""
    from scfg.counting.size_strata import counting_sequence

    p = W_V_24_prime.priced()
    gap = order_one_gap(p)
    assert sorted(c.rules for c in gap.rigid) == [("A",), ("B",)] and gap.positive is None
    assert sorted(c.rules for c in gap.top) == [("A",), ("B",)]
    assert all(c.rate == pytest.approx(math.log(3 / 5), rel=1e-12) for c in gap.rigid)
    top = 12
    d = counting_sequence(p.grammar, top)
    assert d == [max(n - 1, 0) for n in range(top + 1)]
    ders = scfg.enumerate(p, first=0, count=sum(d))
    assert [x.size for x in ders] == [n for n in range(top + 1) for _ in range(max(n - 1, 0))]
    for x in ders:
        n = x.size
        assert log_probability(p, x) == pytest.approx((n - 2) * math.log(3 / 5) + 2 * math.log(2 / 5), rel=1e-12)


# ---------------------------------------------------------------- V.43‴: a forced law's density ratio is unbounded

def _ratio_law(q=W_V_43_ratio.Q):
    base = W_V_43_ratio.priced(q)
    sk = ForcedLaw.base_law(base).sk
    rules = [sk.comps[k].rules for k in sk.cyclic]
    A = sk.grammar.rule_positions["A"]
    L = tuple(1 if rs == (A,) else 0 for rs in rules)
    return base, ForcedLaw(base, Ranges(L, (1,) * len(L)))


@pytest.mark.parametrize("q", [0.3, 0.6])
def test_v43_ratio_witness_the_density_ratio_is_q_to_the_minus_k(q):
    """V.43‴ ratio witness (`PricedGrammars.Book.ChapterV.witness_forcedDensityGrammar_maxDensityRatio_eq_top`): on `S → ⟨S⟩⟨A⟩ | b`, `A → c⟨A⟩ | a`
    at minimum one and width one on `A`, switch off, every derivation has forced mass `0` (an `A`-piece without a
    stay) or `q^{−k}` times its base mass, `k` its entries into `A`; every `k` has a charged derivation (`k` stays of
    `S`, each `A`-piece `c a`), so `sup μ/P = ∞`. Checked on every derivation of size ≤ 12 and on the chains to
    `k = 40`, where the ratio is `40 ln(1/q)` nats."""
    from forced_oracle import derivations, outcomes

    base, law = _ratio_law(q)
    lnq = math.log(1 / q)
    charged = 0
    for d, _ in derivations(law, outcomes(ForcedLaw.base_law(base), max_size=12)):
        k = sum(1 for node in d.nodes() if node.production.key == ("S", 0))
        lm = law.log_mass(d)
        bare = any(c.production.key == ("A", 1) for node in d.nodes() if node.rule == "S" for c in node.children)
        assert (lm == -math.inf) == bare  # an A-piece that takes no stay: forced mass zero
        if bare:
            continue
        charged += 1
        assert lm - log_probability(base, d) == pytest.approx(k * lnq, abs=1e-12)
    assert charged > 3
    for k in (0, 1, 2, 5, 13, 40):
        d = W_V_43_ratio.chain(k)
        lm = law.log_mass(d)
        assert math.isfinite(lm) and lm - log_probability(base, d) == pytest.approx(k * lnq, rel=1e-12, abs=1e-12)
