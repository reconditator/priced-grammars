"""G99 -- the tail of the dearest chain of calls, a priori, at every charge.

Guarantee G99 (quoted):

    "At every charge a derivation from `R` has a node with at least `x` of charge above it (the dearest chain of calls)
    with probability at most `Γ̄(R)/γ_min` times `e` to the power minus `x` times any nonnegative rate at which the mean
    matrix discounted by the charge does not raise the solved charges, a condition read off the shares and the solved
    charges; some positive rate exists at every priced grammar, and no irreducibility is read (I.56)."

I.56: the discounted mean matrix `M^γ_𝔱` (`M^γ_0 = M_Q`); (a) the event at the unit charge and its two halves at a
table; (b) the bound from a vector the discounted matrix does not raise; (c) read off the pricing, a positive rate,
every safe law at every charge; (d) the unit charge, constant included; (e) the charged height; (f) a Perron vector;
(g) a law priced at unnormalised shares. Lean: `PricedGrammars.Book.ChapterI.chargeDiscountedMeanMatrix_zero`,
`PricedGrammars.Book.ChapterI.hasChargeDepth_unitCharge_iff_and_chargedHeight`,
`PricedGrammars.Book.ChapterI.le_chargedHeight_of_hasChargeDepth`,
`PricedGrammars.Book.ChapterI.hasChargeDepth_sub_of_lt_chargedHeight`,
`PricedGrammars.Book.ChapterI.derivationMeasure_hasChargeDepth_le_div`,
`PricedGrammars.Book.ChapterI.derivationMeasure_hasChargeDepth_le`, `PricedGrammars.Book.ChapterI.exists_pos_chargeDepthRow`,
`PricedGrammars.Book.ChapterI.exists_pos_derivationMeasure_hasChargeDepth_le`,
`PricedGrammars.Book.ChapterI.derivationMeasure_lt_height_le_of_unitCharge`,
`PricedGrammars.Book.ChapterI.derivationMeasure_lt_chargedHeight_le`,
`PricedGrammars.Book.ChapterI.derivationMeasure_hasChargeDepth_le_of_perron`,
`PricedGrammars.Book.ChapterI.derivationMeasure_hasChargeDepth_le_of_unnormalizedShares`. Public entries:
`chains.discounted_mean_matrix`, `chains.chain_rate`, `chains.dearest_chain`, `chains.law_chain`
(`scfg.measure.chains`); `PricedGrammar.sample`, `Grammar.import_probabilities`, and the hand-built system's
output (`solve_calculus.output_at`) for (g).

Oracles (independent): (i) the EXACT probability that a derivation from `R` has a node with at least `x` of charge
above it, by my own recursion on `x` over a grid (`f(R, x) = 1 − Σ_p Q(p|R) Π_S (1 − f(S, x − γ(p)))^{c_p(S)}`,
`f = 1` at `x ≤ 0`), at tables whose values are multiples of `δ`; at a signed table the same recursion truncated at
depth 40 is a LOWER bound of the probability, so a bound above it is checked on every grid point (a narrower check than
the exact one, said so); (ii) the exact law of the charged height by the analogous recursion; (iii) the event identities
of (a) on drawn derivations (400 per shape), node by node; (iv) my own mean matrices and linear solves. Every claim runs
on every battery shape, at the unit charge, the step charge and random grid charges through `charge.resolve`, at
random share vectors and at random safe laws (`moracle.make`, radius at most 0.8).
NOT CHECKED: nothing; "not claimed" (the exact rate) is not a claim.
"""

from __future__ import annotations

import functools
import math

import moracle as X
import numpy as np
import oracle as O
import pytest
from scipy.sparse import csgraph

import scfg
from scfg import charge, operator, solve, solve_calculus
from scfg.measure import chains

DELTA = 0.25
GRID = 48  # x = 0, δ, …, 48δ


def grid_charge(g, rng, family):
    """A charge whose values are multiples of `DELTA`, read through `charge.resolve`."""
    spec = {"unit": scfg.UnitCharge(), "step": scfg.StepCharge(),
            "grid": DELTA * rng.integers(1, 11, len(g.productions)).astype(float)}[family]
    values = np.asarray(charge.resolve(spec, g).values, dtype=float)
    assert np.allclose(values / DELTA, np.rint(values / DELTA))
    return values


def exact_node_tail(g, Q, gamma, K=GRID):
    """`f[k, R]`: the probability that a derivation from `R` has a node with at least `kδ` of charge above it, exact,
    for a positive table on the grid."""
    steps = np.rint(gamma / DELTA).astype(int)
    assert np.all(steps >= 1)
    ch = X.n_children(g)
    f = np.zeros((K + 1, len(g.rules)))
    f[0] = 1.0
    for k in range(1, K + 1):  # f = Σ_p Q(p|R)(1 − Π_S (1 − f_S)), in the complement form: no cancellation
        for p, kids in enumerate(ch):
            j = max(k - steps[p], 0)
            f[k, g.prod_rule[p]] += Q[p] * either(f[j, S] for S in kids)
    return f


def either(probabilities):
    """`1 − Π (1 − f)`, kept to relative precision when every `f` is small."""
    return -math.expm1(sum(math.log1p(-f) if f < 1 else -math.inf for f in probabilities))


def exact_height_tail(g, Q, gamma, K=GRID):
    """`H[k, R]`: the probability that the charged height of a derivation from `R` exceeds `kδ`, exact."""
    steps = np.rint(gamma / DELTA).astype(int)
    ch = X.n_children(g)
    high = np.zeros((K + 1, len(g.rules)))  # P(height_γ > kδ), in the complement form
    for k in range(K + 1):
        for p, kids in enumerate(ch):
            j = k - steps[p]
            high[k, g.prod_rule[p]] += Q[p] * (1.0 if j < 0 else either(high[j, S] for S in kids))
    return high


def truncated_node_tail(g, Q, gamma, K=GRID, depth=40):
    """At a signed table on the grid: the probability that a node of depth at most `depth` has at least `kδ` above
    it, a lower bound of the event's probability (exact recursion on `(depth, x)`)."""
    steps = np.rint(gamma / DELTA).astype(int)
    ch = X.n_children(g)

    @functools.cache
    def f(d, R, k):
        if k <= 0:
            return 1.0
        if d == 0:
            return 0.0
        return sum(Q[p] * either(f(d - 1, S, k - steps[p]) for S in ch[p]) for p in np.flatnonzero(g.prod_rule == R))

    return np.array([[f(depth, R, k) for R in range(len(g.rules))] for k in range(K + 1)])


def my_mean_matrix(g, Q, gamma, t):
    M = np.zeros((len(g.rules),) * 2)
    for p, kids in enumerate(X.n_children(g)):
        for S in kids:
            M[g.prod_rule[p], S] += Q[p] * math.exp(t * gamma[p])
    return M


def radius(M):
    return float(max(abs(np.linalg.eigvals(M))))


def rate_at_radius(g, Q, gamma, target, cap=64.0):
    """The rate at which `ρ(M^γ_𝔱)` reaches `target` (bisection; positive table, so `ρ` is nondecreasing in `𝔱`),
    from below; `cap` when it never does (a nilpotent `M`)."""
    lo, hi = 0.0, 1.0
    while radius(my_mean_matrix(g, Q, gamma, hi)) < target:
        if hi >= cap:
            return cap
        lo, hi = hi, 2 * hi
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if radius(my_mean_matrix(g, Q, gamma, mid)) < target else (lo, mid)
    return lo


def tails(chain, K=GRID):
    return np.array([chain.node_tail(k * DELTA).array for k in range(K + 1)])


# ------------------------------------------------------------------------------------- M^γ_𝔱, (a)


def test_discounted_mean_matrix(grammar):
    """I.56, `M^γ_𝔱(R, S) = Σ_p Q(p|R) e^{𝔱γ(p)} c_p(S)` (my own) and `M^γ_0 = M_Q` (`PricedGrammar.mean_matrix`)."""
    I = X.make(grammar, 1)
    p = I.priced()
    rng = np.random.default_rng(56)
    gamma = rng.uniform(-2, 2, len(grammar.productions))
    assert np.allclose(chains.discounted_mean_matrix(grammar, I.P, 0.0, table=gamma), p.mean_matrix(), atol=1e-15)
    for t in (0.3, 1.7):
        assert np.allclose(chains.discounted_mean_matrix(grammar, I.P, t, table=gamma),
                           my_mean_matrix(grammar, I.P, gamma, t), rtol=1e-14, atol=1e-15)


def above_and_height(d, gamma, index):
    """`(max over nodes of the charge above it, the charged height)` of a drawn derivation, node by node."""
    best, height = -math.inf, -math.inf
    stack = [(d, 0.0)]
    while stack:
        node, above = stack.pop()
        best = max(best, above)
        here = above + gamma[index[node.production.key]]
        if not node.children:
            height = max(height, here)
        stack.extend((c, here) for c in node.children)
    return best, height


def test_the_event_at_the_unit_charge_and_its_two_halves(grammar):
    """I.56(a) on 400 drawn derivations per shape, node by node: at the unit charge a node with at least `n` above
    exists iff a node at depth `n` does (`n < height`), and `height_𝟙 = height`; at a nonnegative table the largest
    charge above a node is at most the charged height; at a signed table bounded by `b`, the charged height exceeding
    `x ≥ 0` gives a node with at least `x − b` above (equivalently: largest charge above ≥ charged height − b)."""
    I = X.make(grammar, 3)
    p = I.priced()
    index = grammar.production_positions
    rng = np.random.default_rng(57)
    draws = p.sample(400, seed=np.random.default_rng(58))
    nonneg = rng.uniform(0, 3, len(grammar.productions))
    signed = rng.uniform(-2, 2, len(grammar.productions))
    for d in draws:
        top, h = above_and_height(d, np.ones(len(grammar.productions)), index)
        depth = 1 + max_depth(d)
        assert h == depth and top == depth - 1  # a node at depth n exists iff n ≤ depth − 1 = largest count above
        top, h = above_and_height(d, nonneg, index)
        assert top <= h + 1e-12
        top, h = above_and_height(d, signed, index)
        assert top >= h - signed.max() - 1e-12


def max_depth(d):
    return 0 if not d.children else 1 + max(max_depth(c) for c in d.children)


# ------------------------------------------------------------------------------------- (b), (f), (g): a law


def test_bound_from_a_vector_the_discounted_matrix_does_not_raise(grammar):
    """I.56(b) at a caller's safe law, a positive grid table and the vector `h = (I − M^γ_𝔱)^{-1} 𝟙` (which `M^γ_𝔱`
    does not raise) at half the rate where `ρ(M^γ_𝔱) = 1`: `law_chain(..., vector=h)` is `e^{−𝔱x} h(R)/min h` and lies
    above the exact probability at every grid point; a vector that the matrix raises is refused."""
    I = X.make(grammar, 4)
    rng = np.random.default_rng(59)
    gamma = DELTA * rng.integers(1, 9, len(grammar.productions)).astype(float)
    t = rate_at_radius(grammar, I.P, gamma, 1.0) / 2
    M = my_mean_matrix(grammar, I.P, gamma, t)
    h = np.linalg.solve(np.eye(len(M)) - M, np.ones(len(M)))
    chain = chains.law_chain(grammar, I.P, t, table=gamma, vector=h)
    assert chain.source == "vector" and chain.floor == pytest.approx(h.min())
    xs = DELTA * np.arange(GRID + 1)
    bound = np.exp(-t * xs)[:, None] * h[None, :] / h.min()
    assert np.allclose(tails(chain), bound, rtol=1e-13)
    assert np.all(exact_node_tail(grammar, I.P, gamma) <= bound * (1 + 1e-12))
    steep = my_mean_matrix(grammar, I.P, gamma, 4 * t + 8)
    if np.any(steep @ np.ones(len(M)) > 1 + 1e-6):  # a vector the matrix raises
        with pytest.raises(scfg.InvalidArgument):
            chains.law_chain(grammar, I.P, 4 * t + 8, table=gamma, vector=np.ones(len(M)))


def test_bound_at_a_signed_table(grammar):
    """I.56(b) at a signed table ("`γ` any real values"): the bound `e^{−𝔱x} h(R)/min h` lies above the probability of
    a node with at least `x` above within depth 40 (a lower bound of the event, exact on the grid)."""
    I = X.make(grammar, 5)
    rng = np.random.default_rng(60)
    gamma = DELTA * rng.integers(-6, 9, len(grammar.productions)).astype(float)
    for t in (0.4, 0.2, 0.1, 0.05):
        M = my_mean_matrix(grammar, I.P, gamma, t)
        if radius(M) < 0.95:
            break
    h = np.linalg.solve(np.eye(len(M)) - M, np.ones(len(M)))
    chain = chains.law_chain(grammar, I.P, t, table=gamma, vector=h)
    K = 24
    assert np.all(truncated_node_tail(grammar, I.P, gamma, K) <= tails(chain, K) * (1 + 1e-12))


def test_bound_from_a_perron_vector(grammar):
    """I.56(f): where `M^γ_𝔱` is irreducible with `ρ ≤ 1` (here at the rate where `ρ(M^γ_𝔱) = 1/2 … 1`), the Perron
    vector `v > 0` has `M v = ρ v` and the bound `e^{−𝔱x} v(R)/min v` lies above the exact probability; a reducible
    discounted matrix is refused (the statement reads irreducibility)."""
    I = X.make(grammar, 6)
    rng = np.random.default_rng(61)
    gamma = DELTA * rng.integers(1, 9, len(grammar.productions)).astype(float)
    M0 = my_mean_matrix(grammar, I.P, gamma, 0.0)
    count, _ = csgraph.connected_components(M0 > 0, directed=True, connection="strong")
    if count > 1:
        with pytest.raises(scfg.InvalidArgument):
            chains.law_chain(grammar, I.P, 0.1, table=gamma)
        return
    for target in (0.5, 0.9, 1.0):
        t = rate_at_radius(grammar, I.P, gamma, target)
        chain = chains.law_chain(grammar, I.P, t, table=gamma)
        v = chain.vector.array
        M = my_mean_matrix(grammar, I.P, gamma, t)
        assert chain.source == "perron" and np.all(v > 0)
        assert np.allclose(M @ v, radius(M) * v, rtol=1e-9, atol=1e-14)
        assert np.all(exact_node_tail(grammar, I.P, gamma) <= tails(chain) * (1 + 1e-10))


def test_bound_at_a_law_priced_at_unnormalised_shares(grammar):
    """I.56(g): at `m″ = e^{−𝔱γ} m` the pricing output of the hand-built system (`solve_calculus.output_at`) is proper,
    strictly positive and subcritical, `Σ m″ ≤ n_R`; its `Γ̄_{γ,m″}` is a vector the discounted matrix does not raise
    (`law_chain` checks it) and `e^{−𝔱x} Γ̄″(R)/min Γ̄″` lies above the exact probability."""
    rng = np.random.default_rng(62)
    gamma = grid_charge(grammar, rng, "grid")
    m = O.random_shares(grammar, rng, 1.0)
    for t in (0.05, 0.3, 1.0):
        m2 = np.exp(-t * gamma) * m
        sys = operator.global_system(grammar, gamma, m2, cut=False)
        x, _, _ = solve.solve_system(sys)
        out = solve_calculus.output_at(sys, x)
        assert np.allclose(out.row_sums, 1.0, atol=1e-12) and np.all(out.rows > 0) and out.subcritical
        assert np.all(out.share_sums <= grammar.n + 1e-12)
        chain = chains.law_chain(grammar, out.rows, t, table=gamma, vector=x)
        assert chain.floor == pytest.approx(x.min())
        assert np.all(exact_node_tail(grammar, out.rows, gamma) <= tails(chain) * (1 + 1e-10))


def test_law_chain_reads_only_a_proper_subcritical_law():
    """I.56(b)'s hypotheses: an improper law and a supercritical law are refused; nothing is installed."""
    g = scfg.Grammar.from_text('S -> S S | "a"')
    with pytest.raises(scfg.InvalidArgument):
        chains.law_chain(g, [0.3, 0.6], 0.1, table=[1.0, 1.0], vector=[1.0])
    with pytest.raises(scfg.Refused):
        chains.law_chain(g, [0.6, 0.4], 0.1, table=[1.0, 1.0], vector=[1.0])


# ------------------------------------------------------------------------------------- (c), (d), (e): a pricing


@pytest.mark.parametrize("family", ("unit", "step", "grid"))
def test_bound_read_off_the_pricing(grammar, family):
    """I.56(c): at a priced grammar the read-off rate satisfies the row condition (my own row), it is the right end of
    the rates that do (the row exceeds one just above it), and `e^{−𝔱x} Γ̄(R)/γ_min` lies above the exact probability
    at every grid point."""
    rng = np.random.default_rng([63, len(grammar.productions)])
    gamma = grid_charge(grammar, rng, family)
    m = O.random_shares(grammar, rng, 1.0)
    p = grammar.price(charge=gamma, shares=m)
    chain = chains.dearest_chain(p)
    t = chain.rate
    G, Gp, r = p.solved_charge.array, p.solved_charge_through.array, grammar.prod_rule

    def row(s):
        return np.bincount(r, m / grammar.n[r] * np.exp(s * gamma) * (1 - gamma / Gp), minlength=len(G))

    assert t > 0 and np.all(row(t) <= 1 + 1e-12) and np.any(row(t * (1 + 1e-9)) > 1)
    assert np.allclose(chain.row.array, row(t), rtol=1e-12)
    assert np.allclose(chain.vector.array, G) and chain.floor == gamma.min()
    xs = DELTA * np.arange(GRID + 1)
    assert np.allclose(tails(chain), np.exp(-t * xs)[:, None] * G[None, :] / gamma.min(), rtol=1e-13)
    assert np.all(exact_node_tail(grammar, p.probabilities.array, gamma) <= tails(chain) * (1 + 1e-12))
    with pytest.raises(scfg.InvalidArgument):
        chains.dearest_chain(p, rate=2 * t + 1)


def test_some_positive_rate_at_every_priced_grammar(grammar):
    """I.56(c), "some `𝔱 > 0` satisfies the inequality": at the step charge, the unit charge and log-uniform charges
    with ratios up to 1e6, at share vectors of spread 1 and 3, the read-off rate is positive and satisfies my row."""
    rng = np.random.default_rng([64, len(grammar.productions)])
    for spec in (scfg.StepCharge(), scfg.UnitCharge(), O.random_charge(grammar, rng, 1e-3, 1e3)):
        for spread in (1.0, 3.0):
            gamma = np.asarray(charge.resolve(spec, grammar).values)
            m = O.random_shares(grammar, rng, spread)
            p = grammar.price(charge=gamma, shares=m)
            t = chains.chain_rate(p)
            Gp, r = p.solved_charge_through.array, grammar.prod_rule
            lean = (grammar.C @ p.solved_charge.array) / Gp
            row = np.bincount(r, m / grammar.n[r] * np.exp(t * gamma) * lean, minlength=len(grammar.rules))
            assert t > 0 and np.all(row <= 1 + 1e-12)


def test_every_safe_law_at_every_charge(grammar):
    """I.56(c), "by I.21(a) this covers every safe law at every charge": a random safe law `Q` imported at a grid
    charge `γ` (`Grammar.import_probabilities`) prices to `Q`, its solved charge is the expected charge `Γ̄^γ_Q` (my
    own `(I − M_Q)^{-1} d`), and the bound at the read-off rate lies above the exact probability under `Q`."""
    I = X.make(grammar, 7)
    rng = np.random.default_rng(65)
    gamma = grid_charge(grammar, rng, "grid")
    p = grammar.import_probabilities(I.P, charge=gamma)
    assert np.allclose(p.probabilities.array, I.P, rtol=1e-9, atol=1e-14)
    d = np.bincount(grammar.prod_rule, I.P * gamma, minlength=len(grammar.rules))
    expected = np.linalg.solve(np.eye(len(d)) - my_mean_matrix(grammar, I.P, gamma, 0.0), d)
    assert np.allclose(p.solved_charge.array, expected, rtol=1e-9)
    chain = chains.dearest_chain(p)
    assert chain.rate > 0
    assert np.all(exact_node_tail(grammar, I.P, gamma) <= tails(chain) * (1 + 1e-9))


def test_the_unit_charge_constant_included(grammar):
    """I.56(d): at the unit charge, the rate `−ln(1 − min_R d(R)/Γ̄(R))` (`d ≡ 1`) satisfies the row condition, and
    the bound is `(Γ̄(R)/γ_min)(1 − min d/Γ̄)^n` exactly, above the exact probability of a node at depth `n`."""
    rng = np.random.default_rng([66, len(grammar.productions)])
    p = grammar.price(charge=scfg.UnitCharge(), shares=O.random_shares(grammar, rng, 1.0))
    G = p.solved_charge.array
    d = np.bincount(grammar.prod_rule, p.probabilities.array, minlength=len(G))  # Σ_p P(p|R)·1
    q = 1 - np.min(d / G)
    chain = chains.dearest_chain(p, rate=-math.log(q))
    for n in range(GRID + 1):
        assert np.allclose(chain.node_tail(n).array, G * q**n, rtol=1e-12)
    exact = exact_node_tail(grammar, p.probabilities.array, np.full(len(grammar.productions), 1.0), K=GRID * 4)
    assert np.all(exact[::4][: GRID + 1] <= G[None, :] * q ** np.arange(GRID + 1)[:, None] * (1 + 1e-12))


@pytest.mark.parametrize("family", ("unit", "step", "grid"))
def test_the_charged_height(grammar, family):
    """I.56(e): under (c)'s condition, with `b` the largest charge, the probability that the charged height exceeds
    `x ≥ 0` is at most `e^{𝔱b} e^{−𝔱x} Γ̄(R)/γ_min` (`DearestChain.height_tail`), against the exact law; `x < 0` is
    refused."""
    rng = np.random.default_rng([67, len(grammar.productions)])
    gamma = grid_charge(grammar, rng, family)
    p = grammar.price(charge=gamma, shares=O.random_shares(grammar, rng, 1.0))
    chain = chains.dearest_chain(p)
    xs = DELTA * np.arange(GRID + 1)
    bound = np.array([chain.height_tail(x).array for x in xs])
    G = p.solved_charge.array
    assert np.allclose(bound, np.exp(chain.rate * (gamma.max() - xs))[:, None] * G[None, :] / gamma.min(), rtol=1e-13)
    assert np.all(exact_height_tail(grammar, p.probabilities.array, gamma) <= bound * (1 + 1e-12))
    with pytest.raises(scfg.InvalidArgument):
        chain.height_tail(-1.0)


def test_dearest_chain_refuses_a_cut_pricing():
    """Scope: the reading is of the pricing of the full grammar; a cut pricing is refused."""
    g = scfg.Grammar.from_text('S -> "s" S | T\nT -> T T | "a"')
    cut = scfg.priced.price(g, charge=np.ones(len(g.productions)), cut=True)
    with pytest.raises(scfg.Refused):
        chains.dearest_chain(cut)
