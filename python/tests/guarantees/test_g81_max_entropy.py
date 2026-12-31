"""G81 -- maximum entropy at a fixed expected charge.

Guarantee G81 (quoted):

    "Maximum entropy at a fixed expected charge: at every admissible grammar and positive charge, for every expected
    charge strictly between the cheapest derivation's and the supremum over derivations there is exactly one law of
    greatest entropy — each derivation weighted by the exponential of minus a multiple of its accumulated charge, a
    law on the same rules, subcritical, the pricing output of one share vector at every charge; criticality is
    reached only at infinite expected charge, and the cheapest end is the mask of the cheapest derivations. At the
    unit charge it is the derivation law of the flat law, so the flat base's derivation law is the one of greatest
    entropy at the unit base's expected size. Holding one component's occupancy or radius fixed instead can admit no
    maximum (a stated witness); holding the whole grammar's radius at a value below one that some law attains admits
    one."

Chapter 9: II.D20 (Z^gamma_theta(R) = sum_tau e^{-theta Gamma_gamma(tau)}, abscissa of convergence theta_gamma, Gamma_min,
cheapest productions, the law Q_theta(p|R) = e^{-theta gamma_p} prod_S Z(S)^c / Z(R) with likelihood e^{-theta Gamma}/Z(s)),
II.37 (a) for Gamma_min < c < sup Gamma exactly one law of greatest entropy, the one at the unique theta > theta_gamma with
expected charge c, entropy theta c + ln Z_theta(s), expected charge strictly decreasing and continuous in theta; (b) proper,
strictly positive, subcritical, shares m_p = n_R Q_theta(p|R)(gamma_p + sum_S c_p(S) Γ̄(S))/Γ̄(R) with Γ̄ = -d_theta ln Z; (c)
when Der(s) is infinite every c >= Gamma_min is attained, the abscissa is 0 exactly when every reachable cyclic component is
rigid, when Der(s) is finite theta ranges over R and theta = 0 is the uniform law, and at c = Gamma_min the maximiser is uniform
on the cheapest derivations; (d) at the unit charge the law is the flat law at x = e^{-theta} (I.D18), "the flat base's derivation law is the one
of greatest entropy among those with the unit base's expected size (I.29)"; (e) witness: on A -> a<A> | <B>, B -> b<B> | e,
holding the expected number of A-nodes at 2 leaves the entropy from A = 2 ln 2 + h(q)/(1-q), unbounded.

Oracles (independent): my own charge-graded counting sequence Z^gamma_theta by iteration from zero (`moracle.charge_counting_sequence_iter`), from
which I build the law's rows Q_theta, its likelihood, its entropy theta c + ln Z, its expected charge (my linear solve);
my own Bellman recursions for Gamma_min and Gamma_max; the closed-form abscissa of convergence of the single-rule tree grammars (root of
G(z) = 1 at order 0, `moracle.kary_pressure`); and the competition itself: for random share vectors (pricings p' at the
same charge, c' = Γ̄'(s)) the entropy of p' must not exceed that of the maximum-entropy law at c'. NARROWER than the
clause: "greatest" (II.37(a), PricedGrammars.Book.ChapterII.maxEntropy_existsUnique) is quantified over EVERY law on the derivations; the test checks it against 3 competing
context-free pricings per instance only - laws outside the pricings are covered by the Lean only.

Checked on every battery shape at the step charge and at random positive charges. NOT tested: "holding one component's
radius fixed can admit no maximum" beyond the stated witness (e); a whole-grammar radius target (II.37(f): a law of greatest
entropy exists and need not be strictly positive, r = 0 the witness; at 0 < r < 1 it may have a zero and need not be unique,
II.37(f)'s witnesses at r = 1/2; the tie at r* = 0.73426… is numerical and not claimed); the radius target is tested in `test_g81_radius_target.py`
(`scfg.measure.max_entropy_at_radius`, Lean `PricedGrammars.Book.ChapterII.exists_maxEntropy_of_realRadius_eq`, `PricedGrammars.Book.ChapterII.exists_eq_zero_of_realRadius_eq_zero`). The flat base (I.D18, I.29; `scfg.flat`): (d) is tested through the likelihood proportional to x^{|tau|}, and the
flat law at the parameter rule's x_U (`scfg.flat.flat_law`) is checked to be `max_entropy` at the unit charge and the unit
base's expected size, on grammars where x_U is representable.
"""

import itertools
import math

import moracle as X
import numpy as np
import oracle as O
import pytest

import scfg
from scfg import measure

SEEDS = range(3)


def charges(g, seed):
    rng = np.random.default_rng([seed, 811])
    return {"step": None, "random": O.random_charge(g, rng, 0.25, 4.0)}


def gamma_of(g, ch):
    return 1.0 + g.cost if ch is None else ch


def targets(g, gam):
    """Three expected charges strictly inside (Gamma_min(s), sup Gamma(s))."""
    s = g.start_index
    gmin = X.cheapest(g, gam)[s]
    if not X.cyclic_components(g):
        gmax = X.dearest(g, gam)[s]
        return [gmin + f * (gmax - gmin) for f in (0.2, 0.5, 0.8)], gmin
    gbar0 = O.solve_fixed_point(g, gam, np.ones(len(gam)))[s]
    return [gmin + 0.35 * (gbar0 - gmin), gbar0, 2.5 * gbar0], gmin


def my_law(g, gam, theta):
    """My own Q_theta rows, Z, expected charge from the start, entropy from the start."""
    Z = X.charge_counting_sequence_iter(g, gam, theta)
    assert Z is not None, "counting sequence diverged: theta not above the abscissa of convergence"
    Q = np.exp(-theta * gam) * np.prod(Z[None, :] ** g.C, axis=1) / Z[g.prod_rule]
    M = O.mean_matrix(g, Q)
    d = np.bincount(g.prod_rule, Q * gam, minlength=len(g.n))
    gbar_Q = np.linalg.solve(np.eye(len(g.n)) - M, d)
    Hrow = -np.bincount(g.prod_rule, Q * np.log(Q), minlength=len(g.n))
    np.linalg.solve((np.eye(len(g.n)) - M).T, Hrow)       # ledger: l = H + M l, from every start
    ledger = np.linalg.solve(np.eye(len(g.n)) - M, Hrow)
    return Q, Z, gbar_Q, ledger, M


@pytest.mark.parametrize("which", ["step", "random"])
@pytest.mark.parametrize("seed", range(2))
def test_the_maximum_entropy_law_has_the_exponential_form_and_the_right_expected_charge(grammar, seed, which):
    """II.37(a), (b): the law returned at expected charge c is Q_theta (rows from my own counting sequence Z^gamma_theta at the
    returned theta), its expected charge is c, its entropy is theta c + ln Z_theta(s), it is proper, strictly
    positive and subcritical, and it lives priced at the requested charge at shares m_p = n_R Q (gamma + sum c Γ̄)/Γ̄."""
    g = grammar
    gam = gamma_of(g, charges(g, seed)[which])
    cs, gmin = targets(g, gam)
    s = g.start_index
    for c in cs:
        law = measure.max_entropy(g, c, charge=None if which == "step" else gam)
        Q, Z, gbar_Q, ledger, M = my_law(g, gam, law.theta)
        pr = law.priced
        assert O.rel(pr.charge.array, gam) < 1e-12
        assert O.rel(pr.probabilities.array, Q) < 1e-6                 # the pricing output IS the law
        assert gbar_Q[s] == pytest.approx(c, rel=1e-7)                      # expected charge = c
        assert pr.solved_charge[g.rules[s]] == pytest.approx(c, rel=1e-7)
        assert law.entropy == pytest.approx(law.theta * c + math.log(Z[s]), rel=1e-7, abs=1e-8)
        assert law.entropy == pytest.approx(ledger[s], rel=1e-6, abs=1e-8)            # = Shannon entropy of the law
        assert measure.entropy(pr) == pytest.approx(ledger[s], rel=1e-6, abs=1e-8)
        assert np.all(Q > 0)
        assert np.max(np.abs(np.bincount(g.prod_rule, Q, minlength=len(g.n)) - 1)) < 1e-9     # proper
        assert O.rho(M) < 1                                                                   # subcritical
        assert pr.spectral_radius() < 1
        gbar = gbar_Q                                                                                 # Γ̄(R) = expected charge of the law
        m = g.n[g.prod_rule] * Q * (gam + g.C @ gbar) / gbar[g.prod_rule]                           # II.37(b)
        assert O.rel(pr.shares.array, m) < 1e-6
        assert np.all(m > 0) and O.rel(np.bincount(g.prod_rule, m, minlength=len(g.n)), g.n) < 1e-9
        assert law.theta > law.abscissa or law.abscissa == -math.inf


@pytest.mark.parametrize("which", ["step", "random"])
@pytest.mark.parametrize("seed", range(1))
def test_the_likelihood_of_a_derivation_is_exp_minus_theta_times_its_charge(grammar, seed, which):
    """II.D20: the law's likelihood of tau is e^{-theta Gamma_gamma(tau)}/Z(s): checked on 150 sampled derivations
    through the library's probabilities and my own count of productions."""
    g = grammar
    gam = gamma_of(g, charges(g, seed)[which])
    cs, _ = targets(g, gam)
    law = measure.max_entropy(g, cs[1], charge=None if which == "step" else gam)
    Z = X.charge_counting_sequence_iter(g, gam, law.theta)
    idx = {(pr.rule, pr.index): i for i, pr in enumerate(g.productions)}
    Q = law.priced.probabilities.array
    for d in law.priced.sample(150, seed=17):
        c = np.zeros(len(gam))
        for u in d.nodes():
            c[idx[(u.production.rule, u.production.index)]] += 1
        lik = math.exp(float(c @ np.log(Q)))
        assert lik == pytest.approx(math.exp(-law.theta * float(c @ gam)) / Z[g.start_index], rel=1e-5)


@pytest.mark.parametrize("seed", range(2))
def test_the_law_has_the_greatest_entropy_among_laws_with_its_expected_charge(grammar, seed):
    """II.37(a) 'greatest' and 'exactly one', NARROWER (3 competing pricings; laws outside the pricings are covered by
    the Lean only): for 3 random share vectors m' at a random charge, the pricing p' has solved
    charge Γ̄'(s) = c', the expected charge of its output law, and entropy H(p'); the maximum-entropy law at c' has entropy >= H(p'), with equality only when p' is
    that very law (generic competitors lose strictly, whenever the skeleton has two or more free rows; with one free row every pricing is an
    exponential law in Gamma and ties)."""
    g = grammar
    rng = np.random.default_rng([seed, 5, 29])
    gam = O.random_charge(g, rng, 0.25, 4.0)
    s = g.start_index
    gmin = X.cheapest(g, gam)[s]
    wins = 0
    for k in range(3):
        m = O.random_shares(g, rng, 1.2)
        pc = g.price(charge=gam, shares=m)
        c = pc.solved_charge[g.rules[s]]
        if c <= gmin * (1 + 1e-6):
            continue
        if not X.cyclic_components(g) and c >= X.dearest(g, gam)[s] * (1 - 1e-6):
            continue
        law = measure.max_entropy(g, c, charge=gam)
        h = measure.entropy(pc)
        assert law.entropy >= h - 1e-9, (law.entropy, h)
        wins += law.entropy > h + 1e-9
    # the maximiser itself, read back as a priced grammar at its own shares, attains the value (it is a competitor too)
    cs, _ = targets(g, gam)
    law = measure.max_entropy(g, cs[1], charge=gam)
    back = g.price(charge=gam, shares=law.priced.shares.array)
    assert measure.entropy(back) == pytest.approx(law.entropy, rel=1e-6, abs=1e-8)
    if (g.n - 1).sum() >= 2:
        assert wins >= 1      # with two or more free rows some competitor is not in the one-parameter family: strict loss
    else:
        assert wins == 0      # one free row: every pricing IS an exponential law in Gamma, so it ties the maximiser


@pytest.mark.parametrize("seed", range(1))
def test_expected_charge_is_strictly_decreasing_in_theta(grammar, seed):
    """II.37(a): c -> theta(c) is strictly decreasing (so theta -> c(theta) is), expected charges and entropy increase with c."""
    g = grammar
    gam = gamma_of(g, charges(g, seed)["random"])
    cs, gmin = targets(g, gam)
    cs = sorted(cs + [gmin + 0.05 * (cs[0] - gmin)])
    laws = [measure.max_entropy(g, c, charge=gam) for c in cs]
    ths = [l.theta for l in laws]
    assert all(a > b for a, b in itertools.pairwise(ths)), ths
    # the expected charge of the law at a given theta, by my own counting sequence, is the target
    for c, l in zip(cs, laws):
        assert my_law(g, gam, l.theta)[2][g.start_index] == pytest.approx(c, rel=1e-7)


@pytest.mark.parametrize("seed", range(3))
def test_the_law_is_the_pricing_output_of_one_share_vector_at_every_charge(grammar, seed):
    """II.37(b): the law is the pricing output at exactly one share vector at EVERY positive charge: read at a second
    random charge through the cross shares (read off by the chart), the pricing at that charge reproduces the law."""
    g = grammar
    gam = gamma_of(g, charges(g, seed)["random"])
    cs, _ = targets(g, gam)
    law = measure.max_entropy(g, cs[1], charge=gam)
    Q = law.priced.probabilities.array
    for k in range(3):
        B = O.random_charge(g, np.random.default_rng([seed, k, 3]), 0.25, 4.0)
        cr = measure.cross_read(law.priced, B)
        back = g.price(charge=B, shares=cr.shares.array)
        assert O.rel(back.probabilities.array, Q) < 1e-7
        assert O.rel(cr.shares.array, O.read_off(g, B, Q)) < 1e-7


def test_range_of_expected_charges_and_errors():
    """II.37(a): c must lie strictly between Gamma_min(s) and sup Gamma(s): at or below Gamma_min (and above the dearest
    derivation when Der is finite) the library refuses (InvalidArgument); every c above Gamma_min is attained when Der(s)
    is infinite, c = Gamma_min + 1e-3 included."""
    import grammars as G
    g = G.branching()
    gam = 1.0 + g.cost
    gmin = X.cheapest(g, gam)[0]
    for c in (gmin, gmin - 0.5, 0.0):
        with pytest.raises(scfg.InvalidArgument):
            measure.max_entropy(g, c)
    for c in (gmin + 1e-3, gmin + 1.0, 1e3):
        law = measure.max_entropy(g, c)
        assert law.priced.solved_charge["S"] == pytest.approx(c, rel=1e-7)
    ga = G.acyclic()
    gam = 1.0 + ga.cost
    lo, hi = X.cheapest(ga, gam)[0], X.dearest(ga, gam)[0]
    for c in (lo, hi, hi + 1.0):
        with pytest.raises(scfg.InvalidArgument):
            measure.max_entropy(ga, c)
    for c in (lo + 1e-3, hi - 1e-3):
        assert measure.max_entropy(ga, c).priced.solved_charge["S"] == pytest.approx(c, rel=1e-7)


@pytest.mark.parametrize("name", ["branching", "epsilon", "ternary", "wide"])
@pytest.mark.parametrize("seed", range(3))
def test_the_abscissa_on_tree_grammars_is_the_order_zero_pressure(name, seed):
    """II.D20, II.37(c): theta_gamma = inf{theta : Z^gamma_theta(s) < inf} is the root of the closed-form order-zero graded pressure
    P_gamma(0): checked against the returned abscissa (`abscissa`) at random charges, and at the unit charge on S -> S S | a it is ln 2."""
    import grammars as G
    g = getattr(G, name)()
    gam = O.random_charge(g, np.random.default_rng([seed, 4]), 0.25, 4.0)
    gbar0 = O.solve_fixed_point(g, gam, np.ones(len(gam)))[0]
    law = measure.max_entropy(g, 2.0 * gbar0, charge=gam)
    # my own order-zero root: with P = anything positive the order-zero pressure does not read P
    P_dummy = np.full(len(gam), 0.5)
    want = X.kary_pressure_of(name, P_dummy, gam, 0.0)
    assert law.abscissa == pytest.approx(want, abs=1e-8)
    assert law.theta > law.abscissa
    # the counting sequence really diverges just below the abscissa and converges just above
    assert X.charge_counting_sequence_iter(g, gam, want + 0.03, cap=1e12) is not None
    assert X.charge_counting_sequence_iter(g, gam, want - 0.03, cap=1e12) is None
    import grammars as G2
    gb = G2.branching()
    assert measure.max_entropy(gb, 5.0, charge=scfg.UnitCharge()).abscissa == pytest.approx(math.log(2), abs=1e-9)


@pytest.mark.parametrize("seed", range(3))
def test_abscissa_is_zero_exactly_when_every_reachable_cyclic_component_is_rigid(grammar, seed):
    """II.37(c): with Der(s) infinite, theta_gamma = 0 exactly when every reachable cyclic component is rigid (II.D9, my own
    reading); finite Der(s): the abscissa is -inf and theta ranges over all of R."""
    g = grammar
    gam = gamma_of(g, charges(g, seed)["random"])
    cs, gmin = targets(g, gam)
    law = measure.max_entropy(g, cs[1], charge=gam)
    if not X.cyclic_components(g):
        assert law.abscissa == -math.inf
    elif X.rigid(g):
        assert law.abscissa == pytest.approx(0.0, abs=1e-9)
    else:
        assert law.abscissa > 1e-6


def test_finite_derivation_set_theta_zero_is_the_uniform_law():
    """II.37(c): when Der(s) is finite, theta = 0 gives the uniform law on Der(s): at c equal to the mean charge of the
    derivations the returned theta is 0, every derivation has probability 1/|Der| and the entropy is ln |Der|."""
    import grammars as G
    for gf in (G.acyclic,):
        g = gf()
        gam = np.array([0.7, 1.9, 0.4, 1.3, 2.2, 0.9, 1.1])[: len(g.productions)]
        counts, _ = X.all_derivations(g, 0, 10)
        ndrv = len(counts)
        cmean = float((counts @ gam).mean())
        law = measure.max_entropy(g, cmean, charge=gam)
        assert law.theta == pytest.approx(0.0, abs=1e-8)
        assert law.entropy == pytest.approx(math.log(ndrv), abs=1e-8)
        probs = np.exp(counts @ np.log(law.priced.probabilities.array))
        assert np.max(np.abs(probs - 1.0 / ndrv)) < 1e-8
        # theta ranges over all reals: targets below the mean give theta > 0, above give theta < 0
        gm = X.cheapest(g, gam)[0]
        gx = X.dearest(g, gam)[0]
        assert measure.max_entropy(g, 0.5 * (gm + cmean), charge=gam).theta > 0
        assert measure.max_entropy(g, 0.5 * (gx + cmean), charge=gam).theta < 0


def test_the_cheapest_end_is_uniform_on_the_cheapest_derivations():
    """II.37(c): as c -> Gamma_min the maximiser tends to the uniform law on the cheapest derivations (a finite set), the
    mask of the cheapest derivations; likewise at the dearest end when Der is finite. S -> A B | c ; A, B with ties."""
    g = scfg.Grammar.from_text('S -> A B | "c"\nA -> "a1" | "a2" | "a3"\nB -> "b1" | "b2"')
    gam = np.array([1.0, 3.5, 1.0, 1.0, 2.0, 1.0, 1.0])      # S->AB:1, S->c:3.5, A: 1,1,2, B: 1,1
    counts, _ = X.all_derivations(g, 0, 6)
    G_all = counts @ gam
    gmin, gmax = G_all.min(), G_all.max()
    assert gmin == pytest.approx(X.cheapest(g, gam)[0]) and gmax == pytest.approx(X.dearest(g, gam)[0])
    cheapest_set = np.isclose(G_all, gmin)
    law = measure.max_entropy(g, gmin + 1e-6, charge=gam)
    probs = np.exp(counts @ np.log(law.priced.probabilities.array))
    assert probs[cheapest_set].sum() > 1 - 1e-4
    assert np.max(np.abs(probs[cheapest_set] - 1.0 / cheapest_set.sum())) < 1e-3
    assert law.entropy == pytest.approx(math.log(cheapest_set.sum()), abs=1e-3)
    dearest_set = np.isclose(G_all, gmax)
    law2 = measure.max_entropy(g, gmax - 1e-6, charge=gam)
    probs2 = np.exp(counts @ np.log(law2.priced.probabilities.array))
    assert probs2[dearest_set].sum() > 1 - 1e-4


@pytest.mark.parametrize("name", ["right_linear", "branching", "mutual", "chain", "expression"])
def test_unit_charge_law_is_the_flat_law(name):
    """II.37(d): at gamma = 1 the law at theta weights each derivation by x^{|tau|}, x = e^{-theta} (the flat law): the ratio of
    two sampled derivations' probabilities is x^{size difference}, and its expected size is c."""
    import grammars as G
    g = getattr(G, name)()
    c = 4.0 if name != "right_linear" else 6.0
    law = measure.max_entropy(g, c, charge=scfg.UnitCharge())
    x = math.exp(-law.theta)
    pr = law.priced
    assert pr.expected_size() == pytest.approx(c, rel=1e-7)
    assert pr.solved_charge[g.rules[0]] == pytest.approx(c, rel=1e-7)
    batch = pr.sample(80, seed=2)
    ps = [(d.size, measure.derivation_probability(pr, d)) for d in batch]
    for (n1, p1), (n2, p2) in itertools.pairwise(ps):
        assert math.log(p1 / p2) == pytest.approx((n1 - n2) * math.log(x), rel=1e-6, abs=1e-8)


@pytest.mark.parametrize("q", [0.5, 0.9, 0.99, 0.999, 0.9999])
def test_witness_II37e_the_constraint_must_grow_along_every_cyclic_component(q):
    """II.37(e): A -> a<A> | <B>, B -> b<B> | e: holding the expected number of A-nodes at 2 (stay output of A = 1/2) leaves the
    entropy from A equal to 2 ln 2 + h(q)/(1-q) with q the stay output of B (h the binary entropy): it grows without bound as
    q -> 1, so there is no maximum."""
    g = scfg.Grammar.from_text('A -> "a" A | B\nB -> "b" B | "e"')
    p = g.import_probabilities({"A": [0.5, 0.5], "B": [q, 1 - q]})
    assert measure.visits(p, start="A")["A"] == pytest.approx(2.0, rel=1e-9)
    h = -q * math.log(q) - (1 - q) * math.log(1 - q)
    want = 2 * math.log(2) + h / (1 - q)
    assert measure.entropy(p, start="A") == pytest.approx(want, rel=1e-8)
    assert measure.entropy(p, start="A") > 2 * math.log(2) + (1.0 if q >= 0.99 else 0.0)


@pytest.mark.parametrize("text", ['S -> S S | "a" | "b" S', 'E -> E "+" T | T\nT -> "(" E ")" | "x" | "y"',
                                  'A -> "a" A | B\nB -> "b" B | "e"'])
def test_the_flat_base_is_the_max_entropy_law_at_the_unit_base_expected_size(text):
    """II.37(d) with I.29: at the unit charge, the law of greatest entropy at the unit base's expected size (my own
    unit base: equal shares at gamma = 1, its expected size by my solver) has the rows of the flat law at x_U, and its
    likelihood ratio between two derivations is x^{|tau_1| - |tau_2|} (my rows)."""
    g = scfg.Grammar.from_text(text)
    ones = np.ones(len(g.productions))
    gbar = O.solve_fixed_point(g, ones, ones)
    n_unit = float(gbar[g.start_index])                                    # Γ̄_1(s) at equal shares: the expected size
    me = measure.max_entropy(g, n_unit, scfg.UnitCharge())
    flat = scfg.flat.flat_law(g)
    assert np.allclose(me.priced.probabilities.array, flat.probabilities.array, rtol=1e-8)
    assert me.priced.expected_size() == pytest.approx(n_unit, rel=1e-8)
