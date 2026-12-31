"""G44 -- convexity by coordinate, and the mean of a law on share vectors.

Guarantee G44 (quoted):

    "Under any probability law carried by share vectors, at every charge and on either arm, the mean of the share vectors is a
    share vector that prices safely, and a derivation drawn from the pricing of a share vector drawn by that probability law
    finishes; the law of that derivation is read and installed nowhere, and its expected size need not be finite (VI.15(d))."

    "Convexity depends on the coordinate (VI.45): along share segments neither the solved charge from the start nor the
    spectral radius is quasi-convex (stated witnesses; when only one rule's row moves the solved charge along a share
    segment stays between its values at the ends), and the share segment is neither the geometric mixture nor the expected-uses
    segment (a stated witness); in expected uses the expected charge is linear, the derivation divergence from a base
    pricing is convex, and the expected uses of the share vectors are exactly the strictly positive vectors conserving
    flow with unit root mass at the start, a convex set; in log-weights the logarithm of the tree total is convex on its
    convex domain; and the laws with given expected charges form a set affine in shares, in rows (every point safe) and
    in expected uses."

Chapter 11: VI.45(a)(i)–(iv), (b), (c), (d); Chapter 10: VI.15(d) with its witness. Lean:
`PricedGrammars.Book.ChapterVI.witness_wallTwoTablesGrammar_chargedLfp_not_quasiconvex`,
`PricedGrammars.Book.ChapterVI.witness_shareMixingGrammar_radius_not_quasiconvex`,
`PricedGrammars.Book.ChapterVI.witness_chainTruncationGrammar_three_segments`,
`PricedGrammars.Book.ChapterVI.cutIf_chargedLfp_segment_mem_of_unique`,
`PricedGrammars.Book.ChapterVI.countDivergence_convexOn_drawnUses`,
`PricedGrammars.Book.ChapterVI.naturalDomain_treeTotal_exp_convex`,
`PricedGrammars.Book.ChapterVI.chargedLfp_eq_iff_affine_shares_rows_uses`,
`PricedGrammars.Book.ChapterVI.integral_pricesSafely_and_bind_shareLaw`,
`PricedGrammars.Book.ChapterVI.witness_treeSkeleton_chargedLfp_branchShares`,
`PricedGrammars.Book.ChapterVI.witness_treeSkeleton_lintegral_nodeCount_bind_eq_top`,
`PricedGrammars.Book.ChapterVI.witness_treeSkeleton_not_hasFiniteMeanSize_bind`,
`PricedGrammars.Book.ChapterVI.witness_treeSkeleton_uniformSegmentLaw_bind_ne_shareLaw`. Public entries (no new
function: each reading is one a caller already runs): the pricing (`Grammar.price`), its expected uses
(`measure.production_visits`), the divergence (`measure.divergence`), the read-back of expected uses as shares
(`target.from_expected_counts`, VI.24(b)), the geometric mixture (`moves.geometric_mix`), IMPORT
(`Grammar.import_probabilities`), the tree total and the lines of its domain (`domain.log_tree_total`,
`domain.line_exit`), the sampler (`PricedGrammar.sample`).

Oracles (independent): my own fixed point (`oracle.solve_fixed_point`), pricing output, mean matrix and spectral radius
(`oracle.py`); my own visits `(I − M_Pᵀ)^{-1} 𝟙_s` and the count divergence `𝒦(N) = Σ_p N_p ln(N_p/(N_R P_b(p|R)))`
from the uses; my own flow check; my own tree total by plain Kleene iteration of `Z = Σ_p e^{θ_p} Π_S Z_S^{c_p(S)}`
from zero (finite when it converges, infinite when it passes 1e60); the closed forms of the witnesses. Every claim
that is not a witness runs on every battery shape at four charges through `charge.resolve` (the step charge, the unit
charge, the Diversity family — a cut pricing, VI's either arm by (C) — and a random fixed charge) and random share
vectors (log-normal spread 1); (a)(iv) on every one-rule battery shape; (c) needs no charge (II.53).

NOT CHECKED: VI.45(c)'s domain is checked at sampled points and along sampled lines, not as a set; VI.15(d) for a law
on share vectors that is not a finite mixture or a product of scaled Dirichlet laws (two families of laws are
checked, one discrete, one continuous); "read and installed nowhere" is a property of the program (no function takes
a law on share vectors), not a computation; the last sentence of VI.15(d) (a law on row assignments,
I.42(g)) is I.42(g), checked in `test_g105_phases.py::test_I42_g_a_law_on_rows`.
"""

from __future__ import annotations

import itertools
import math

import numpy as np
import oracle as O
import pytest
from witnesses import W_VI_15_d, W_VI_45_a

import scfg
from scfg import charge, domain, moves, target
from scfg.measure import divergence, expected_size, production_visits

FAMILIES = ("step", "unit", "diversity", "fixed")
TS = np.linspace(0.0, 1.0, 11)


def spec_of(g, family, rng):
    return {"step": scfg.StepCharge(), "unit": scfg.UnitCharge(), "diversity": scfg.DiversityCharge(),
            "fixed": O.random_charge(g, rng, 0.2, 5.0)}[family]


def priced(g, spec, m):
    return g.price(charge=spec, shares=O.shares_dict(g, m))


def visits(g, P, s):
    """My own visits from `s`: `(I − M_Pᵀ)^{-1} 𝟙_s`."""
    e = np.zeros(len(g.n))
    e[s] = 1.0
    return np.linalg.solve(np.eye(len(g.n)) - O.mean_matrix(g, P).T, e)


def uses(g, P):
    return visits(g, P, g.start_index)[g.prod_rule] * P


def count_divergence(g, N, base):
    """`𝒦(N) = Σ_p N_p ln(N_p / (N_R P_b(p|R)))` (`0 ln 0 = 0`)."""
    NR = np.bincount(g.prod_rule, N, minlength=len(g.n))[g.prod_rule]
    with np.errstate(divide="ignore", invalid="ignore"):
        terms = np.where(N > 0, N * np.log(N / (NR * base)), 0.0)
    return float(terms.sum())


def conserves_flow(g, N, tol=1e-9):
    NR = np.bincount(g.prod_rule, N, minlength=len(g.n))
    root = np.zeros(len(g.n))
    root[g.start_index] = 1.0
    return np.allclose(NR, root + g.C.T @ N, rtol=tol, atol=tol)


def rho_of(p):
    return O.rho(O.mean_matrix(p.grammar, p.probabilities.array))


# ------------------------------------------------------------------------------------ VI.45(a): the witnesses
def test_VI45_a_i_the_solved_charge_is_not_quasiconvex_in_shares():
    """VI.45(a)(i): `Γ̄(A)` at the two share vectors and their midpoint is `≈ 2.0323`, `≈ 2.0957`, `≈ 2.1949` (the book's
    four places; my own fixed point agrees to 1e-10): the midpoint is above both ends."""
    g = W_VI_45_a.grammar(W_VI_45_a.TWO_RULES)
    a = np.concatenate([W_VI_45_a.FIRST["A"], W_VI_45_a.FIRST["B"]])
    b = np.concatenate([W_VI_45_a.SECOND["A"], W_VI_45_a.SECOND["B"]])
    got = []
    for m in (a, b, (a + b) / 2):
        p = priced(g, scfg.UnitCharge(), m)
        mine = O.solve_fixed_point(g, np.ones(len(m)), m)
        assert np.allclose(p.solved_charge.array, mine, rtol=1e-10)
        got.append(p.solved_charge["A"])
    assert [round(x, 4) for x in got] == list(W_VI_45_a.DECIMALS)
    assert got[2] > max(got[0], got[1])


def test_VI45_a_ii_the_radius_is_not_quasiconvex_in_shares():
    """VI.45(a)(ii): the radius of the priced law (my eig) is `√0.72` at both ends of VI.15(c)'s segment and
    `(15 − √42)/10 > √0.72` at its midpoint."""
    g = W_VI_45_a.grammar(W_VI_45_a.MIXING)
    a = np.concatenate([W_VI_45_a.MIXING_A["R1"], W_VI_45_a.MIXING_A["R2"]])
    b = np.concatenate([W_VI_45_a.MIXING_B["R1"], W_VI_45_a.MIXING_B["R2"]])
    radii = [rho_of(priced(g, scfg.UnitCharge(), m)) for m in (a, b, (a + b) / 2)]
    assert radii == pytest.approx([W_VI_45_a.END_RADIUS] * 2 + [W_VI_45_a.MID_RADIUS], abs=1e-12)
    assert W_VI_45_a.MID_RADIUS > W_VI_45_a.END_RADIUS


def test_VI45_a_iii_three_segments():
    """VI.45(a)(iii): IMPORT reads the shares `(18/25, 32/25)`, `(48/25, 2/25)` off the laws of stay 1/5, 4/5; the share
    midpoint prices stay `1 − √0.34`; `moves.geometric_mix` at order 1/2 gives stay `2/5`; the expected-uses midpoint read
    back by `target.from_expected_counts` gives stay `17/25`: three different laws."""
    g = W_VI_45_a.grammar(W_VI_45_a.STAY)
    ends = [g.import_probabilities([q, 1 - q], charge=scfg.UnitCharge()) for q in W_VI_45_a.STAYS]
    for p, want, q in zip(ends, W_VI_45_a.SHARES, W_VI_45_a.STAYS):
        assert p.shares.array == pytest.approx(want, abs=1e-13)
        assert W_VI_45_a.stay_shares(q) == pytest.approx(want, abs=1e-15)
    mid = priced(g, scfg.UnitCharge(), (ends[0].shares.array + ends[1].shares.array) / 2)
    assert mid.probabilities.array[0] == pytest.approx(W_VI_45_a.SHARE_MIDPOINT_STAY, abs=1e-13)
    geo = moves.geometric_mix(ends[0], ends[1], 0.5)
    assert geo.probabilities.array[0] == pytest.approx(W_VI_45_a.GEOMETRIC_STAY, abs=1e-13)
    N = (production_visits(ends[0]).array + production_visits(ends[1]).array) / 2
    assert pytest.approx([(0.25 + 4) / 2, 1.0], abs=1e-13) == N  # by hand: (q/(1 − q), 1)
    back = target.from_expected_counts(g, N, charge=scfg.UnitCharge())
    assert back.probabilities.array[0] == pytest.approx(W_VI_45_a.USES_MIDPOINT_STAY, abs=1e-13)
    stays = {W_VI_45_a.SHARE_MIDPOINT_STAY, W_VI_45_a.GEOMETRIC_STAY, W_VI_45_a.USES_MIDPOINT_STAY}
    assert len(stays) == 3 and min(abs(x - y) for x in stays for y in stays if x != y) > 0.01


ONE_RULE = ("right_linear", "left_linear", "middle_linear", "branching", "ternary", "epsilon")


@pytest.mark.parametrize("family", FAMILIES)
def test_VI45_a_iv_one_rule_stays_between_the_ends(grammar, family):
    """VI.45(a)(iv): on a one-rule skeleton, at every charge, the solved charge along a share segment (11 points, my own
    fixed point) stays between its values at the ends; five random segments (spread 1 and 3) per shape and charge. On
    the other shapes the test checks nothing: (a)(i) is the witness that two rules break it."""
    g = grammar
    if len(g.rules) != 1:
        return
    rng = np.random.default_rng([FAMILIES.index(family), len(g.productions)])
    for k in range(5):
        spec = spec_of(g, family, rng)
        m0, m1 = O.random_shares(g, rng, 1.0 + 2 * (k % 2)), O.random_shares(g, rng, 1.0 + 2 * (k % 2))
        vals = [priced(g, spec, (1 - t) * m0 + t * m1).solved_charge.array[0] for t in TS]
        gamma = np.asarray(charge.resolve(spec, g).values, dtype=float)
        assert vals[5] == pytest.approx(O.solve_fixed_point(g, gamma, (m0 + m1) / 2)[0], rel=1e-10)
        lo, hi = min(vals[0], vals[-1]), max(vals[0], vals[-1])
        assert all(lo * (1 - 1e-12) <= v <= hi * (1 + 1e-12) for v in vals)


# ------------------------------------------------------------------------------------ VI.45(b): expected uses
@pytest.mark.parametrize("family", FAMILIES)
def test_VI45_b_linear_and_convex_in_expected_uses(grammar, family):
    """VI.45(b): (1) `Γ̄(s) = Σ_p γ(p) t_s(p)` — the expected charge of the drawn law is linear in its expected uses (my
    own visits; at the full arm also the solved charge); (2) `KL_s(P_m ‖ P_b) = 𝒦(t^m_s)` (`measure.divergence`
    against my count divergence; the base at another charge and shares); (3) `𝒦` is convex on nonnegative vectors
    (random pairs, 11 points); (4) along the segment of the expected uses of two share vectors the read-back shares
    (`target.from_expected_counts`) have those uses, their divergence lies below the chord and their expected charge on
    it."""
    g = grammar
    rng = np.random.default_rng([3, FAMILIES.index(family), len(g.productions)])
    spec = spec_of(g, family, rng)
    gamma = np.asarray(charge.resolve(spec, g).values, dtype=float)
    base = priced(g, spec_of(g, FAMILIES[(FAMILIES.index(family) + 1) % 4], rng), O.random_shares(g, rng, 1.0))
    Pb = base.probabilities.array
    ends = [priced(g, spec, O.random_shares(g, rng, 1.0)) for _ in range(2)]
    N, D, G = [], [], []
    for p in ends:
        P = p.probabilities.array
        t = uses(g, P)
        assert np.allclose(production_visits(p).array, t, rtol=1e-9)
        Gs = float(gamma @ t)
        assert Gs == pytest.approx(O.expected_charge_of_law(g, gamma, P)[g.start_index], rel=1e-9)
        if family != "diversity":
            assert Gs == pytest.approx(p.solved_charge.array[g.start_index], rel=1e-9)
        assert divergence(p, base) == pytest.approx(count_divergence(g, t, Pb), rel=1e-8, abs=1e-12)
        N.append(t), D.append(divergence(p, base)), G.append(Gs)
    for _ in range(3):
        a, b = rng.exponential(1.0, len(Pb)), rng.exponential(1.0, len(Pb))
        for t in TS:
            assert count_divergence(g, (1 - t) * a + t * b, Pb) <= (
                (1 - t) * count_divergence(g, a, Pb) + t * count_divergence(g, b, Pb) + 1e-10)
    for t in TS[1:-1]:
        Nt = (1 - t) * N[0] + t * N[1]
        pt = target.from_expected_counts(g, Nt, charge=spec)
        assert np.allclose(production_visits(pt).array, Nt, rtol=1e-8)
        assert divergence(pt, base) <= (1 - t) * D[0] + t * D[1] + 1e-9 * (1 + max(D))
        assert float(gamma @ Nt) == pytest.approx((1 - t) * G[0] + t * G[1], rel=1e-12)
        assert O.expected_charge_of_law(g, gamma, pt.probabilities.array)[g.start_index] == pytest.approx(
            float(gamma @ Nt), rel=1e-8)


@pytest.mark.parametrize("family", FAMILIES)
def test_VI45_b_the_uses_of_the_share_vectors(grammar, family):
    """VI.45(b): the expected uses of share vectors are strictly positive and conserve flow with root mass `𝟙_s` (my own
    check, five random share vectors, spread 1 and 3); conversely every strictly positive vector conserving flow — here
    convex combinations of three such vectors, so the set is convex — is the expected uses of the share vector
    `target.from_expected_counts` reads back (rows summing to `n_R`)."""
    g = grammar
    rng = np.random.default_rng([5, FAMILIES.index(family), len(g.productions)])
    spec = spec_of(g, family, rng)
    Ns = []
    for k in range(5):
        t = production_visits(priced(g, spec, O.random_shares(g, rng, 1.0 + 2 * (k % 2)))).array
        assert np.all(t > 0) and conserves_flow(g, t)
        Ns.append(t)
    for _ in range(3):
        w = rng.dirichlet(np.ones(3))
        Nt = sum(wi * Ni for wi, Ni in zip(w, Ns[:3]))
        assert np.all(Nt > 0) and conserves_flow(g, Nt)
        back = target.from_expected_counts(g, Nt, charge=spec)
        assert np.allclose(np.bincount(g.prod_rule, back.shares.array), g.n, rtol=1e-12)
        assert np.allclose(production_visits(back).array, Nt, rtol=1e-8)


# ------------------------------------------------------------------------------------ VI.45(c): log-weights
def tree_total(g, theta, cap=1e60, steps=200_000):
    """My own `Z_s(θ)`: the Kleene iteration of the tree system at `e^θ` from zero; `inf` past `cap`, None when neither
    settles within `steps` (too near the boundary to decide)."""
    w = np.exp(theta)
    Z = np.zeros(len(g.n))
    for _ in range(steps):
        with np.errstate(over="ignore", invalid="ignore"):
            new = np.bincount(g.prod_rule, w * np.prod(Z[None, :] ** g.C, axis=1), minlength=len(g.n))
        if not np.all(np.isfinite(new)) or new.max() > cap:
            return math.inf
        if np.max(np.abs(new - Z) / np.maximum(new, 1e-300)) < 1e-14:
            return float(new[g.start_index])
        Z = new
    return None


def domain_points(g, rng, count):
    """Log-weight tables near the domain's boundary: `ln P + a(f)` for a random pricing output `P` and a random tilt
    `a·f` of size up to 1.5 (some inside, some outside)."""
    out = []
    for _ in range(count):
        P = priced(g, scfg.UnitCharge(), O.random_shares(g, rng, 1.0)).probabilities.array
        out.append(np.log(P) + rng.uniform(0, 1.5) * rng.normal(0, 1, len(P)))
    return out


def test_VI45_c_straight_in_log_weights(grammar):
    """VI.45(c): at sampled tables `θ₀, θ₁` with `Z_s` finite (my own iteration), every point of the segment has `Z_s`
    finite (the domain is convex there) and `ln Z_s` lies on or below the chord (11 points); the package's
    `domain.log_tree_total` agrees with my iteration where both are finite. Pairs whose segment my iteration cannot
    decide are skipped, and at least three pairs are checked per shape."""
    g = grammar
    rng = np.random.default_rng([11, len(g.productions)])
    inside = [th for th in domain_points(g, rng, 40) if (z := tree_total(g, th)) is not None and z < math.inf]
    checked = 0
    for i in range(0, len(inside) - 1, 2):
        a, b = inside[i], inside[i + 1]
        z = [tree_total(g, (1 - t) * a + t * b) for t in TS]
        if any(v is None for v in z):
            continue
        assert all(v < math.inf for v in z)
        lz = np.log(z)
        assert np.all(lz <= (1 - TS) * lz[0] + TS * lz[-1] + 1e-9 * (1 + np.abs(lz)))
        assert domain.log_tree_total(g, (a + b) / 2) == pytest.approx(lz[5], rel=1e-9, abs=1e-12)
        checked += 1
    assert checked >= 3


def test_VI45_c_every_line_meets_the_domain_in_an_interval(grammar):
    """VI.45(c): along `θ₀ + t v` through an interior table, the `t` with `Z_s` finite form an interval — my own
    iteration on a grid of 41 points of `[−3, 3]` finds no infinite point between two finite ones (a point it cannot
    decide in 20,000 steps, next to an end, is left out; two random lines per shape) — and
    `domain.line_exit`'s interval agrees: finite at seven points inside its certified interval (cut at ±3), infinite
    just beyond its ends."""
    g = grammar
    rng = np.random.default_rng([13, len(g.productions)])
    for _ in range(2):
        P = priced(g, scfg.UnitCharge(), O.random_shares(g, rng, 1.0)).probabilities.array
        th0, v = np.log(P), rng.normal(0, 1, len(P))
        z = [tree_total(g, th0 + t * v, steps=20_000) for t in np.linspace(-3, 3, 41)]
        marks = "".join("?" if v_ is None else ("1" if v_ < math.inf else "0") for v_ in z)
        assert "0" not in marks.strip("0?")  # no infinite point between two finite ones
        assert marks.count("1") >= 3
        line = domain.line_exit(g, th0, v)
        lo, hi = max(line.certified_interval[0], -3.0), min(line.certified_interval[1], 3.0)
        for t in np.linspace(lo, hi, 9)[1:-1]:  # inside, away from the ends (where my iteration slows to a stop)
            assert tree_total(g, th0 + t * v) not in (None, math.inf)
        for end in (line.lower, line.upper):
            if end.t is not None and abs(end.t) < 3:
                beyond = end.t + 0.05 * end.side * (1 + abs(end.t))
                assert tree_total(g, th0 + beyond * v) == math.inf


# ------------------------------------------------------------------------------------ VI.45(d): flat in all three
def fibre_direction(g, R, through, rng):
    """A direction on the productions of `R` with `Σ d = 0` and `Σ d/γ_y = 0` (None when `R` has fewer than three)."""
    idx = np.flatnonzero(g.prod_rule == R)
    if len(idx) < 3:
        return None
    A = np.vstack([np.ones(len(idx)), 1.0 / through[idx]])
    d = rng.normal(0, 1, len(idx))
    d -= A.T @ np.linalg.lstsq(A.T, d, rcond=None)[0]
    out = np.zeros(len(g.productions))
    out[idx] = d / np.abs(d).max()
    return out


@pytest.mark.parametrize("family", FAMILIES)
def test_VI45_d_flat_in_shares_rows_and_uses(grammar, family):
    """VI.45(d) at `y = Γ̄` of a random share vector (on the cut arm at the Diversity family: `γ_y` reads the references
    inside a component): (shares) `Σ_p m_p/γ_y(p) = n_R/y(R)` at it, and moving the shares inside that affine set (at
    every rule with three or more productions) keeps `Γ̄ = y`, while a share vector off it has `Γ̄ ≠ y`; (rows)
    `Σ_p Q(p|R)γ_y(p) = y(R)` at the pricing output, and moving the rows inside that affine set keeps `Γ̄^γ_Q = y` (my own
    solve) with `ρ(M_Q) < 1` (every point safe); (uses) `Σ_p (γ_y(p) − y(R)) t(p) = 0` at every rule; (the diagonal
    map) the pricing output of every share vector of the fibre is `m_p y(R)/(n_R γ_y(p))`, and its read-off is the shares."""
    g = grammar
    rng = np.random.default_rng([17, FAMILIES.index(family), len(g.productions)])
    spec = spec_of(g, family, rng)
    resolved = charge.resolve(spec, g)
    gamma, cut = np.asarray(resolved.values, dtype=float), bool(resolved.cut)
    refs = g.references(cut)
    r = g.prod_rule
    m0 = O.random_shares(g, rng, 1.0)
    p0 = priced(g, spec, m0)
    y = p0.solved_charge.array
    through = gamma + refs @ y
    assert np.allclose(np.bincount(r, m0 / through), g.n / y, rtol=1e-10)
    fibre = [m0]
    for R in range(len(g.n)):
        d = fibre_direction(g, R, through, rng)
        if d is not None:
            step = 0.5 * np.min(np.where(d < 0, m0 / -np.where(d < 0, d, -1), np.inf))
            fibre.append(m0 + step * d)
    for m in fibre:
        p = priced(g, spec, m)
        assert np.allclose(p.solved_charge.array, y, rtol=1e-9)
        P = p.probabilities.array
        assert np.allclose(P, m * y[r] / (g.n[r] * through), rtol=1e-9)
        assert np.allclose(np.bincount(r, P * through), y, rtol=1e-9)
        assert np.allclose(np.bincount(r, (through - y[r]) * production_visits(p).array), 0,
                           atol=1e-9 * float(np.max(through * production_visits(p).array)))
        assert np.allclose(g.import_probabilities(P, charge=spec).shares.array, m, rtol=1e-8)
    off = O.random_shares(g, rng, 1.0)
    if not np.allclose(np.bincount(r, off / through), g.n / y, rtol=1e-6):
        assert not np.allclose(priced(g, spec, off).solved_charge.array, y, rtol=1e-6)
    P0 = p0.probabilities.array
    for R in range(len(g.n)):
        d = fibre_direction(g, R, 1.0 / through, rng)  # Σ d = 0, Σ d·γ_y = 0
        if d is None:
            continue
        step = 0.9 * np.min(np.where(d < 0, P0 / -np.where(d < 0, d, -1), np.inf))
        Q = P0 + step * d
        assert np.all(Q > 0) and np.allclose(np.bincount(r, Q), 1.0)
        M = O.mean_matrix(g, Q)
        assert O.rho(M) < 1
        Mpiece = np.zeros_like(M)
        np.add.at(Mpiece, r, Q[:, None] * refs.toarray())
        assert np.allclose(np.linalg.solve(np.eye(len(y)) - Mpiece, np.bincount(r, Q * gamma)), y, rtol=1e-9)


# ------------------------------------------------------------------------------------ VI.15(d)
def scaled_dirichlet(g, rng, alpha, size):
    """`size` share vectors with every row `n_R · Dirichlet(alpha_R)`, independent across rules."""
    out = np.empty((size, len(g.productions)))
    for R in range(len(g.n)):
        idx = np.flatnonzero(g.prod_rule == R)
        out[:, idx] = g.n[R] * rng.dirichlet(alpha[idx], size)
    return out


@pytest.mark.parametrize("family", FAMILIES)
def test_VI15_d_the_mean_prices_safely_and_a_drawn_derivation_finishes(grammar, family):
    """VI.15(d) at two laws on share vectors: a discrete law on four share vectors (spread 3, near the faces) with random
    weights, and a product of scaled Dirichlet laws (exact mean `n_R α_p/Σ α`; and the average of 2000 of its draws).
    Each mean is a share vector (rows `n_R`) and prices safely: my own fixed point, a proper output, `ρ < 1`. A
    derivation drawn in two stages finishes: under the discrete law each atom's pricing finishes with probability one (my
    own iteration of `q = T_P(q)` from zero reaches one), so the mixture is a probability law; under the Dirichlet law
    30 two-stage draws through `PricedGrammar.sample` each return a finite derivation."""
    g = grammar
    rng = np.random.default_rng([19, FAMILIES.index(family), len(g.productions)])
    spec = spec_of(g, family, rng)
    gamma = np.asarray(charge.resolve(spec, g).values, dtype=float)
    atoms = np.array([O.random_shares(g, rng, 3.0) for _ in range(4)])
    weights = rng.dirichlet(np.ones(4))
    alpha = rng.uniform(0.3, 3.0, len(g.productions))
    exact = g.n[g.prod_rule] * alpha / np.bincount(g.prod_rule, alpha)[g.prod_rule]
    for mean in (weights @ atoms, exact, scaled_dirichlet(g, rng, alpha, 2000).mean(axis=0)):
        assert np.all(mean > 0) and np.allclose(np.bincount(g.prod_rule, mean), g.n, rtol=1e-12)
        p = priced(g, spec, mean)
        P = p.probabilities.array
        assert np.allclose(np.bincount(g.prod_rule, P), 1.0) and rho_of(p) < 1
        if family != "diversity":
            assert np.allclose(p.solved_charge.array, O.solve_fixed_point(g, gamma, mean), rtol=1e-9)
    for m in atoms:
        P = priced(g, spec, m).probabilities.array
        q = np.zeros(len(g.n))
        for _ in range(100_000):
            new = np.bincount(g.prod_rule, P * np.prod(q[None, :] ** g.C, axis=1), minlength=len(g.n))
            if np.max(np.abs(new - q)) < 1e-15:
                break
            q = new
        assert np.allclose(q, 1.0, atol=1e-9)
    for i, m in enumerate(scaled_dirichlet(g, rng, alpha, 30)):
        d = priced(g, spec, m).sample(seed=np.random.default_rng([23, i]))
        assert d.rule == g.rules[g.start_index]


@pytest.mark.parametrize("cut", [False, True])
def test_VI15_d_the_witness_expected_size(cut):
    """W-VI.15(d): on `S → ⟨S⟩⟨S⟩ | ε` at the unit charge (the cut arm by the Diversity family read at its frozen
    values, which on one rule is the unit charge times a constant: the same pricing), the expected size from `S` at the
    shares `(u, 2 − u)` is `(1 + √(9 − 4u))/(2(2 − u))` (`measure.expected_size` and my own `1/(1 − 2P(⟨S⟩⟨S⟩))`), finite
    and at least `1/(2 − u)`, for 40 values of `u` up to `2 − 10⁻⁶`."""
    g = W_VI_15_d.grammar()
    spec = scfg.DiversityCharge() if cut else scfg.UnitCharge()
    for u in np.concatenate([np.linspace(0.05, 1.95, 33), 2 - 10.0 ** -np.arange(1, 8)]):
        p = g.price(charge=spec, shares={"S": [u, 2 - u]})
        want = W_VI_15_d.expected_size(u)
        assert expected_size(p) == pytest.approx(want, rel=1e-6)  # near u = 2 the solve carries 1/(2 − u) times rounding
        assert 1 / (1 - 2 * p.probabilities.array[0]) == pytest.approx(want, rel=1e-6)
        assert 1 / (2 - u) <= want < math.inf


def test_VI15_d_the_two_stage_law_has_infinite_expected_size():
    """W-VI.15(d): the uniform law on `u ∈ (0, 2)` (and every law at least `c` times length on some `(a, 2)`) gives the
    two-stage law infinite expected size. Its finite form: `I(δ) = ∫_0^{2−δ} Γ̄(u) du/2` grows like `(1/2) ln(1/δ)` —
    `I(δ) − (1/2)ln(1/δ)` settles (successive differences shrink tenfold as `δ` falls tenfold), and so does
    `c∫_a^{2−δ} Γ̄ − c ln(1/δ)` at `c = 1/2`, `a = 1.5`; the integral is my own (Gauss–Legendre on a geometric grid
    towards 2, against the closed form of the witness, which `test_VI15_d_the_witness_expected_size` ties to the
    pricing). Every pricing has finite expected size (the witness above, at every `u`), so the two-stage law is the
    law of no pricing."""
    xs, ws = np.polynomial.legendre.leggauss(40)

    def integral(a, delta):
        edges = [a]
        while 2 - edges[-1] > delta * 1.0001:
            edges.append(min(2 - (2 - edges[-1]) / 2, 2 - delta))
        total = 0.0
        for lo, hi in itertools.pairwise(edges):
            u = (hi - lo) / 2 * xs + (hi + lo) / 2
            total += (hi - lo) / 2 * float(ws @ np.array([W_VI_15_d.expected_size(x) for x in u]))
        return total

    for a, c in ((0.0, 0.5), (1.5, 0.5)):
        gaps = [c * integral(a, 10.0**-k) - c * math.log(10.0**k) for k in range(2, 9)]
        diffs = np.abs(np.diff(gaps))
        assert np.all(diffs[1:] <= 0.2 * diffs[:-1] + 1e-12)
        assert c * integral(a, 1e-8) > c * integral(a, 1e-4) + 0.5 * c * math.log(1e4) - 1e-6
