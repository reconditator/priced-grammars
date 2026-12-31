"""Targets: expected-count targets (G50), solved-charge targets (G82), count conditions (G88).

Each answer is checked independently of the code that found it: a round trip through the measured
expected uses, the interval check against sampled share rows, the closest law against perturbed
feasible laws, the exponential form and a certificate recomputed from the grammar's arrays.
"""

import dataclasses
from fractions import Fraction

import numpy as np
import pytest
import scipy.sparse as sp
from scipy.linalg import null_space

import scfg
from grammars import BATTERY
from scfg import measure
from scfg.systems import log_least_solution
from scfg.target import (
    Certificate,
    Expect,
    RefusedConditions,
    count_conditions,
    duality_gap,
    from_expected_counts,
    solved_charge_targets,
)


def random_shares(g, seed):
    rng = np.random.default_rng(seed)
    m = rng.uniform(0.3, 1.7, len(g.productions))
    sums = np.bincount(g.prod_rule, m)
    return m * (g.n / sums)[g.prod_rule]


def uses(priced):
    return measure.production_visits(priced).array


def flow_matrix(g):
    """`L U = 𝟙_s` is flow conservation with root mass one at the start."""
    L = -g.C.T.astype(float)
    L[g.prod_rule, np.arange(len(g.productions))] += 1.0
    return L


# -- G50: expected counts ---------------------------------------------------------------------------


@pytest.mark.parametrize("make", BATTERY, ids=lambda f: f.__name__)
@pytest.mark.parametrize("charge", [None, scfg.UnitCharge()], ids=["step", "unit"])
def test_counts_round_trip(make, charge):
    g = make()
    p = g.price(charge=charge, shares=random_shares(g, 1))
    q = from_expected_counts(g, measure.production_visits(p), charge=charge)
    assert q.grammar == g
    np.testing.assert_allclose(q.shares.array, p.shares.array, rtol=1e-8)
    np.testing.assert_allclose(q.solved_charge.array, p.solved_charge.array, rtol=1e-9)
    np.testing.assert_allclose(uses(q), uses(p), rtol=1e-9)


def test_counts_closed_form_by_hand():
    """S → S S | a at counts N(SS) = 1, N(a) = 2: Γ̄^tgt solves 3E = 1·(1 + 2E) + 2·1, so Γ̄^tgt = 3."""
    g = scfg.Grammar.from_text('S -> S S | "a"')
    q = from_expected_counts(g, {"S": [1.0, 2.0]}, charge=scfg.UnitCharge())
    assert q.solved_charge["S"] == pytest.approx(3.0)
    # m_p = n_R N(p) γ_{Γ̄^tgt}(p) / (N(R) Γ̄^tgt(R)): 2·1·7/(3·3), 2·2·1/(3·3)
    np.testing.assert_allclose(q.shares.array, [14 / 9, 4 / 9])


@pytest.mark.parametrize("make", BATTERY, ids=lambda f: f.__name__)
def test_counts_flow_violation_names_the_rule(make):
    g = make()
    N = uses(g.price()).copy()
    k = len(N) - 1
    N[k] *= 1.1
    with pytest.raises(scfg.Refused, match="flow is not conserved at rule"):
        from_expected_counts(g, N)


def test_counts_refusals():
    g = scfg.Grammar.from_text('S -> A | "a"\nA -> "b" A | "c"')
    with pytest.raises(scfg.InvalidArgument, match="must be a finite number >= 0"):
        from_expected_counts(g, {"S": [-1.0, 2.0], "A": [0.0, 0.0]})
    with pytest.raises(scfg.Refused, match="circulate on rule"):
        from_expected_counts(g, {"S": [0.0, 1.0], "A": [1.0, 0.0]})  # VI.32(a)'s cyclic component


def test_counts_zero_masks():
    """VI.24(c): a zero count masks its production, a never-visited rule is pruned."""
    g = scfg.Grammar.from_text('S -> A | "a" | S S\nA -> "b" A | "c"')
    q = from_expected_counts(g, {"S": [0.0, 3.0, 2.0]})
    assert q.grammar.rules == ("S",)
    assert q.grammar.pruned == ("A",)
    np.testing.assert_allclose(uses(q), [3.0, 2.0])


# -- G82: solved-charge targets ------------------------------------------------------------------


def test_charge_target_witness():
    """VI.29's witness: R → a | b at charges 1, 3; Γ̄^tgt = 2 at m = (1/2, 3/2), Γ̄^tgt = 3 not attainable."""
    g = scfg.Grammar.from_text('R -> "a" | "b"')
    gamma = np.array([1.0, 3.0])
    t = solved_charge_targets(g, {"R": 2.0}, charge=gamma)
    assert t.attainable and (t["R"].low, t["R"].high) == (1.0, 3.0)
    np.testing.assert_allclose(t.member().shares.array, [0.5, 1.5])
    bad = solved_charge_targets(g, {"R": 3.0}, charge=gamma)
    assert bad.failing == ("R",)
    with pytest.raises(scfg.Refused, match="not strictly between 1 and 3"):
        bad.member()


def test_single_production_rule_forces_its_value():
    g = scfg.Grammar.from_text('S -> A "x" | "y"\nA -> "a" [cost=1]')
    assert solved_charge_targets(g, {"S": 2.5, "A": 2.0}).attainable  # w(A → a) = 2
    assert not solved_charge_targets(g, {"S": 2.5, "A": 2.1}).attainable


@pytest.mark.parametrize("make", BATTERY, ids=lambda f: f.__name__)
def test_charge_targets_against_brute_force(make):
    g = make()
    gamma = scfg.StepCharge().evaluate(g)
    p = g.price(shares=random_shares(g, 2))
    rng = np.random.default_rng(3)
    for trial in range(6):
        gbar_tgt = p.solved_charge.array * (1 if trial == 0 else rng.uniform(0.6, 1.6, len(g.rules)))
        t = solved_charge_targets(g, gbar_tgt)
        gamma_tgt = gamma + g.C @ gbar_tgt
        for k, s in enumerate(t.slices):
            row = gamma_tgt[g.prod_rule == k]
            n = len(row)
            samples = rng.dirichlet(np.full(n, 0.3), 20000) * n  # share rows, many near the faces
            values = samples @ (1 / row)
            hit = values.min() < n / gbar_tgt[k] < values.max()
            near = min(abs(gbar_tgt[k] - row.min()), abs(gbar_tgt[k] - row.max())) < 0.02 * gbar_tgt[k]
            if n == 1 or np.ptp(row) < 1e-12 * row.max():
                assert s.attainable == bool(abs(gbar_tgt[k] - row[0]) < 1e-9 * gbar_tgt[k])
            elif not near:
                assert s.attainable == hit, (s, values.min(), values.max())
        if t.attainable:
            member = t.member()
            np.testing.assert_allclose(member.solved_charge.array, gbar_tgt, rtol=1e-8)
            assert t.contains(member.shares.array)
        if trial == 0:
            assert t.attainable and t.contains(p.shares.array)


@pytest.mark.parametrize("make", BATTERY, ids=lambda f: f.__name__)
def test_charge_target_member_closest_to_base(make):
    """VI.31(f): the member nearest a base is the count conditions' answer; it beats the other member."""
    g = make()
    gbar_tgt = g.price(shares=random_shares(g, 4)).solved_charge.array
    base = g.price()
    t = solved_charge_targets(g, gbar_tgt)
    near = t.member(base)
    np.testing.assert_allclose(near.priced.solved_charge.array, gbar_tgt, rtol=1e-8)
    other = t.member()
    assert near.divergence <= measure.divergence(other, base) + 1e-9


def test_unattainable_target_is_refused_by_count_conditions_too():
    """VI.31(f): the per-rule equalities of a failing target admit a refusal certificate."""
    g = scfg.Grammar.from_text('R -> "a" | "b"')
    gamma = np.array([1.0, 3.0])
    t = solved_charge_targets(g, {"R": 4.0}, charge=gamma)
    coefficients = {("R", i): w - 4.0 for i, w in enumerate(t["R"].through)}
    with pytest.raises(RefusedConditions) as caught:
        count_conditions(g.price(charge=gamma), Expect(coefficients) == 0)
    assert caught.value.certificate.verify()


def test_a_forged_refusal_certificate_is_rejected():
    """What VI.31(d) asks of a refusal: multipliers of the right sign, no negative reduced cost, and a total below
    zero (or zero with a positive reduced cost, which forces a production to zero). On `S -> S S | "a"` with
    `N(S → a) ≤ b`, `r = (−π, ζ + π)` and the total is `ζ b + π`; and the numbers shown are those that are checked."""
    g = scfg.Grammar.from_text('S -> S S | "a"')

    def certificate(b, zeta, pi):
        costs = np.array([-pi, zeta + pi], dtype=float)
        condition = Expect(("S", 1)) <= b
        return Certificate((condition,), (float(zeta),), g.rule_map(np.array([float(pi)])), g.production_map(costs),
                           float(zeta * Fraction(b) + pi), (), skeleton=g,
                           coefficients=sp.csr_matrix(np.array([[0.0, 1.0]])),
                           exact=((Fraction(zeta),), (Fraction(pi),)))

    assert certificate(0.5, 1, -1).verify()  # every derivation uses S → a at least once
    assert certificate(1.0, 1, -1).verify()  # a total of zero, and S → S S forced to zero
    assert not certificate(2.0, 1, -1).verify()  # a total above zero
    assert not certificate(1.0, 0, 0).verify()  # zero, and nothing forced
    assert not certificate(0.5, -1, 0).verify()  # the sign of a multiplier
    assert not certificate(0.5, 1, 1).verify()  # a negative reduced cost, −1 at S → S S
    assert not certificate(0.5, 1, -2).verify()  # and at S → a

    with pytest.raises(RefusedConditions) as caught:
        count_conditions(g.price(), [Expect(("S", 1)) <= 0.5])
    cert = caught.value.certificate
    assert cert.verify() and cert.total < 0 and cert.multipliers[0] > 0
    for forged in ({"total": -7.0}, {"total": 0.0}, {"multipliers": (cert.multipliers[0] * 2,)},
                   {"reduced_costs": g.production_map(cert.reduced_costs.array + 1.0)},
                   {"potentials": g.rule_map(cert.potentials.array - 1.0)}):
        assert not dataclasses.replace(cert, **forged).verify(), forged


# -- G88: count conditions -----------------------------------------------------------------------------


def conditions_for(g, base):
    """A size equality and a bound on the first production, both met by another pricing (so feasible)."""
    other = g.price(charge=base.charge.array, shares=random_shares(g, 11))
    return [Expect.total_size() == measure.expected_size(other),
            Expect(g.productions[0].key) <= uses(other)[0]]


def recomputed_certificate_holds(g, conditions, cert, charge):
    """VI.D17 from the grammar's arrays, independently of the certificate's own fields."""
    zeta = np.array(cert.multipliers)
    pi = cert.potentials.array
    A = np.array([c.coefficients(g, charge) for c in conditions])
    b = np.array([c.bound for c in conditions])
    r = zeta @ A + pi[g.prod_rule] - g.C @ pi
    total = zeta @ b + pi[g.start_index]
    signs = all({"<=": z >= -1e-9, ">=": z <= 1e-9, "==": True}[c.sense]
                for c, z in zip(conditions, zeta))
    return signs and r.min() >= -1e-9 and (total < -1e-9 or (total <= 1e-9 and r.max() > 1e-9))


@pytest.mark.parametrize("make", BATTERY, ids=lambda f: f.__name__)
def test_count_conditions_closest(make):
    g = make()
    base = g.price(shares=random_shares(g, 5))
    conditions = conditions_for(g, base)
    gamma = base.charge.array
    answer = count_conditions(base, conditions)
    P = answer.priced
    U = uses(P)
    A = np.array([c.coefficients(g, gamma) for c in conditions])
    # the conditions are met
    assert A[0] @ U == pytest.approx(conditions[0].bound, rel=1e-7)
    assert A[1] @ U <= conditions[1].bound * (1 + 1e-7)
    # the divergence is 𝒟(U⋆) = KL_s(P⋆ ‖ P_b) (VI.31(a))
    assert answer.divergence == pytest.approx(measure.divergence(P, base), rel=1e-7, abs=1e-12)
    # the exponential form (VI.31(e)), recomputed: π = ln Z of the tilted weights, rows match
    zeta = np.array(answer.multipliers)
    log_weight = np.log(base.probabilities.array) - zeta @ A
    pi = log_least_solution(g, log_weight)
    np.testing.assert_allclose(pi, answer.potentials.array, atol=1e-9)
    rows = np.exp(log_weight + g.C @ pi - pi[g.prod_rule])
    np.testing.assert_allclose(P.probabilities.array, rows, rtol=1e-8, atol=1e-14)
    assert answer.stationarity_residual < 1e-9
    assert zeta[1] >= 0  # a <= condition's multiplier
    # complementary slackness: a strictly met bound has a zero multiplier, and the answer is the one without it
    alone = count_conditions(base, conditions[:1])
    loose = count_conditions(base, [conditions[0], Expect(g.productions[0].key) <= 2 * uses(alone.priced)[0]])
    assert abs(loose.multipliers[1]) < 1e-8 and loose.multipliers[0] == pytest.approx(alone.multipliers[0], abs=1e-8)
    np.testing.assert_allclose(uses(loose.priced), uses(alone.priced), rtol=1e-7)
    # minimal among feasible laws, and the Pythagorean identity (VI.31(c), (e))
    tried = 0
    for N in feasible_neighbours(g, U, A, conditions, np.random.default_rng(6)):
        mu = from_expected_counts(g, N, charge=gamma)
        kl = measure.divergence(mu, base)
        assert kl >= answer.divergence - 1e-9
        slack = sum(z * (c.bound - a @ N) for z, c, a in zip(zeta, conditions, A))
        assert kl == pytest.approx(measure.divergence(mu, P) + answer.divergence + slack,
                                   rel=1e-6, abs=1e-9)
        tried += 1
    assert tried > 0 or null_space(np.vstack([flow_matrix(g), A[:1]])).shape[1] <= 1


def feasible_neighbours(g, U, A, conditions, rng, count=8):
    """Strictly positive flow-conserving vectors meeting the conditions, scattered around `U`.

    Directions keep flow and the equalities; a step is kept when every inequality still holds.
    """
    equal = [i for i, c in enumerate(conditions) if c.sense == "=="]
    basis = null_space(np.vstack([flow_matrix(g), A[equal]]))
    if basis.shape[1] == 0:
        return
    for _ in range(4 * count):
        d = basis @ rng.normal(size=basis.shape[1])
        for direction in (d, -d):
            N = U + rng.uniform(0.05, 0.9) * np.min(U / (np.abs(direction) + 1e-300)) * direction
            ok = all(c.sense != "<=" or a @ N <= c.bound + 1e-9 * (1 + abs(c.bound))
                     for c, a in zip(conditions, A))
            if N.min() > 0 and ok:
                yield N
                count -= 1
                break
        if count == 0:
            return


@pytest.mark.parametrize("make", BATTERY, ids=lambda f: f.__name__)
def test_count_conditions_one_law_at_every_charge(make):
    """VI.31(b): the charge enters only when the law is read back as shares."""
    g = make()
    base = g.price(shares=random_shares(g, 7))
    conditions = conditions_for(g, base)
    step = count_conditions(base, conditions)
    unit = count_conditions(base, conditions, charge=scfg.UnitCharge())
    np.testing.assert_allclose(step.priced.probabilities.array, unit.priced.probabilities.array,
                               rtol=1e-7, atol=1e-13)


@pytest.mark.parametrize("make", BATTERY, ids=lambda f: f.__name__)
def test_infeasible_conditions_certificate(make):
    """Every derivation has at least one node: an expected size below 1 is refused with a certificate."""
    g = make()
    base = g.price()
    conditions = [Expect.total_size() <= 0.5]
    with pytest.raises(RefusedConditions) as caught:
        count_conditions(base, conditions)
    err = caught.value
    assert len(err.chain) == 1 and err.certificate.verify()
    assert recomputed_certificate_holds(g, conditions, err.certificate, base.charge.array)


def test_infeasible_flow_identity():
    """On S → S S | a every derivation has one more leaf than binary node: asking them equal fails."""
    g = scfg.Grammar.from_text('S -> S S | "a"')
    conditions = [Expect(("S", 0)) == Expect(("S", 1))]
    with pytest.raises(RefusedConditions) as caught:
        count_conditions(g.price(), conditions)
    assert recomputed_certificate_holds(g, conditions, caught.value.certificate, np.ones(2))


def reached_kept(g, keep):
    """The rules the start reaches through kept productions, and the kept productions of those rules."""
    reached, frontier = {g.start_index}, [g.start_index]
    while frontier:
        R = frontier.pop()
        for i in np.flatnonzero((g.prod_rule == R) & keep):
            for S in np.flatnonzero(g.C[i]):
                if S not in reached:
                    reached.add(S)
                    frontier.append(S)
    rows = np.zeros(len(g.rules), dtype=bool)
    rows[list(reached)] = True
    return rows, keep & rows[g.prod_rule]


def recomputed_chain_holds(g, conditions, chain, charge):
    """VI.31(j) from the grammar's arrays: each round's reduced costs, recomputed from its multipliers
    and its potentials (read by rule name), are `≥ 0` at the kept productions of the rules the masked
    skeleton reaches, with total `≤ 0`; its positive ones are exactly its `forced_zero`, masked for the
    next round. Returns the kept productions after the chain (of the rules still reached)."""
    A = np.array([c.coefficients(g, charge) for c in conditions])
    b = np.array([c.bound for c in conditions])
    keep = np.ones(len(g.productions), dtype=bool)
    for j, cert in enumerate(chain):
        rows, live = reached_kept(g, keep)
        pi = np.array([cert.potentials[name] if rows[i] else 0.0 for i, name in enumerate(g.rules)])
        zeta = np.array(cert.multipliers)
        r = zeta @ A + pi[g.prod_rule] - g.C @ pi
        total = zeta @ b + pi[g.start_index]
        assert all({"<=": z >= -1e-9, ">=": z <= 1e-9, "==": True}[c.sense] for c, z in zip(conditions, zeta))
        assert r[live].min() >= -1e-9 and total <= 1e-9
        forced = live & (r > 1e-9)
        assert set(cert.forced_zero) == {g.productions[i].key for i in np.flatnonzero(forced)}
        if j < len(chain) - 1:
            assert forced.any()
        keep &= ~forced
    return reached_kept(g, keep)[1], total


def test_trap_refusal_witness_is_refused_by_a_chain():
    """VI.32(a), VI.31(j)(1): a nonnegative flow vector meets the conditions, but no law does: the first
    round forces `S → A` to zero (A an orphan), the second has total < 0 on what is left."""
    g = scfg.Grammar.from_text('S -> A | "a"\nA -> "b" A | "c"')
    conditions = [Expect(("S", 0)) <= 0, Expect(("A", 0)) >= 1]
    with pytest.raises(RefusedConditions, match=r"chain of certificates") as caught:
        count_conditions(g.price(), conditions)
    chain = caught.value.chain
    assert len(chain) == 2 and all(c.verify() for c in chain)
    assert ("S", 0) in chain[0].forced_zero and chain[-1].total < 0
    assert recomputed_certificate_holds(g, conditions, chain[0], np.ones(4))
    _, total = recomputed_chain_holds(g, conditions, chain, np.ones(4))
    assert total < -1e-9


def test_trap_wrong_answer_witness_is_answered_on_the_face():
    """VI.32(b), (c), VI.31(j)(2): one round masks `S → A` (A an orphan, pruned); the closest law is the
    closed share vector with B row `(240/121, 2/121)`, expected uses `N⋆ = (S→B 1, B→dB 10, B→e 1)`."""
    g = scfg.Grammar.from_text('S -> A | B\nA -> "b" A | "c"\nB -> "d" B | "e"')
    base = g.import_probabilities({"S": [0.5, 0.5], "A": [0.9, 0.1], "B": [0.5, 0.5]})
    conditions = [Expect(("S", 0)) <= 0, Expect(("A", 0)) + Expect(("B", 0)) >= 10]
    answer = count_conditions(base, conditions)
    assert len(answer.chain) == 1 and answer.chain[0].verify()
    cert = answer.chain[0]
    assert ("S", 0) in cert.forced_zero
    assert recomputed_certificate_holds(g, conditions, cert, base.charge.array)
    assert answer.masked == (("S", 0),) and answer.pruned == ("A",)
    np.testing.assert_allclose(answer.uses.array, [0, 1, 0, 0, 10, 1], atol=1e-9)
    np.testing.assert_allclose(answer.shares.array, [0, 2, 1, 1, 240 / 121, 2 / 121], rtol=1e-9)
    assert answer.divergence == pytest.approx(np.log(2) + 10 * np.log(20 / 11) + np.log(2 / 11), rel=1e-10)
    np.testing.assert_allclose(answer.priced.probabilities.row("B"), [10 / 11, 1 / 11], rtol=1e-10)
    # the book's own certificate ζ = (1, 0), π = 0 is one of the certificates VI.D17 accepts
    printed = Certificate(
        tuple(conditions), (1.0, 0.0), g.rule_map(np.zeros(3)),
        g.production_map(np.array([1.0, 0, 0, 0, 0, 0])), 0.0, (("S", 0),))
    assert recomputed_certificate_holds(g, conditions, printed, base.charge.array)
    with pytest.raises(scfg.errors.InvalidArgument, match="peeled"):
        answer.duality_gap()


def test_a_face_peeled_in_two_rounds():
    """VI.31(j): the first round can only force `S → A` (the A component can carry any uses while no derivation
    enters it); once A is an orphan the second condition reads `−U(S → B) ≥ 0`, and the second round
    forces `S → B`. The answer is the law of `S → s` alone, at divergence `−ln P_b(S → s)`."""
    g = scfg.Grammar.from_text('S -> A | B | "s"\nA -> "a" A | "c"\nB -> "b" B | "d"')
    base = g.price(shares=random_shares(g, 3))
    conditions = [Expect(("S", 0)) <= 0, Expect(("A", 0)) - Expect(("S", 1)) >= 0]
    answer = count_conditions(base, conditions)
    assert len(answer.chain) == 2 and all(c.verify() for c in answer.chain)
    assert ("S", 0) in answer.chain[0].forced_zero and ("S", 1) not in answer.chain[0].forced_zero
    assert ("S", 1) in answer.chain[1].forced_zero
    live, total = recomputed_chain_holds(g, conditions, answer.chain, base.charge.array)
    assert total > -1e-9 and np.flatnonzero(live).tolist() == [2]
    assert answer.masked == (("S", 0), ("S", 1)) and set(answer.pruned) == {"A", "B"}
    np.testing.assert_allclose(answer.uses.array, [0, 0, 1, 0, 0, 0, 0], atol=1e-12)
    np.testing.assert_allclose(answer.shares.array, [0, 0, 3, 1, 1, 1, 1], rtol=1e-12)
    assert answer.divergence == pytest.approx(-np.log(base.probabilities.array[2]), rel=1e-10)


def test_grammar_as_base_means_the_flat_base():
    g = scfg.Grammar.from_text('S -> S S | "a"')
    answer = count_conditions(g, Expect.total_size() == 7)
    assert measure.expected_size(answer.priced) == pytest.approx(7, rel=1e-8)
    # the flat law tilted by size is again a flat law: within a size the law stays uniform
    assert answer.divergence == pytest.approx(measure.divergence(answer.priced, g.flat_base()), rel=1e-7)


# -- VI.31(h): the duality gap ------------------------------------------------------------------


def test_duality_gap_is_zero_at_the_exponential_form_by_hand():
    """S → a S | b with base continuation q and the condition `expected size == n`: the named law of the
    weights `P_b·e^{−ζ}` continues with `q e^{−ζ}`, so `ζ = ln(q n/(n − 1))`, `Z_ζ(S) = (1−q)e^{−ζ}/(1 − q e^{−ζ})`
    and `dual(ζ) = −ln Z_ζ(S) − ζ n` = the answer's divergence: the gap is zero (VI.31(h)(iii), (iv))."""
    g = scfg.Grammar.from_text('S -> "a" S | "b"')
    q, n = 0.6, 5.0
    base = g.import_probabilities({"S": [q, 1 - q]})
    conditions = [Expect.total_size() == n]
    zeta = np.log(q * n / (n - 1))
    answer = count_conditions(base, conditions)
    assert answer.multipliers[0] == pytest.approx(zeta, rel=1e-9)
    report = duality_gap(answer, base, conditions, [zeta])
    log_Z = np.log((1 - q) * np.exp(-zeta) / (1 - q * np.exp(-zeta)))
    assert report.log_total == pytest.approx(log_Z, rel=1e-12, abs=1e-14)
    assert report.dual_value == pytest.approx(-log_Z - zeta * n, rel=1e-12)
    assert report.dual_value == pytest.approx(answer.divergence, rel=1e-9)
    assert abs(report.gap) < 1e-12 and abs(report.slackness) < 1e-12
    assert report.meets and report.dual_bound <= report.dual_value
    assert report.gap <= report.gap_bound < 1e-11


@pytest.mark.parametrize("make", BATTERY, ids=lambda f: f.__name__)
def test_duality_gap_at_the_closest_law_and_at_perturbed_answers(make):
    """At the answer and its multipliers the gap is 0 and equals the slackness (VI.31(h)(iii), (iv)). At
    a perturbed answer meeting the conditions it is positive and bounds `KL(P_m̂ ‖ P⋆)` ((ii)), and equals
    `KL(P_m̂ ‖ P⋆) + Σ ζ (ā − a·t^{m̂}_s)` (the Pythagorean identity, VI.31(e)). At one missing them it still
    bounds the excess over `P⋆` ((ii)). The certified bounds bracket the float values ((i), I.33(d))."""
    g = make()
    base = g.price(shares=random_shares(g, 5))
    conditions = conditions_for(g, base)
    gamma = base.charge.array
    answer = count_conditions(base, conditions)
    at = answer.duality_gap()
    assert at.meets
    assert abs(at.gap) < 1e-9 and at.gap == pytest.approx(at.slackness, abs=1e-9)
    assert at.dual_value == pytest.approx(answer.divergence, rel=1e-7, abs=1e-12)
    assert at.dual_bound <= at.dual_value and at.gap <= at.gap_bound < 1e-9
    U = uses(answer.priced)
    A = np.array([c.coefficients(g, gamma) for c in conditions])
    tried = 0
    for N in feasible_neighbours(g, U, A, conditions, np.random.default_rng(9), count=4):
        mu = from_expected_counts(g, N, charge=gamma)
        report = duality_gap(mu, base, conditions, answer.multipliers)
        kl = measure.divergence(mu, answer.priced)
        assert report.meets and report.gap > 0
        assert kl <= report.gap + 1e-9 and report.gap <= report.gap_bound
        assert report.gap == pytest.approx(kl + report.slackness, rel=1e-6, abs=1e-9)
        assert report.divergence == pytest.approx(measure.divergence(mu, base), rel=1e-7, abs=1e-12)
        tried += 1
    assert tried > 0 or null_space(np.vstack([flow_matrix(g), A[:1]])).shape[1] <= 1
    off = g.price(charge=gamma, shares=random_shares(g, 13))
    report = duality_gap(off, base, conditions, answer.multipliers)
    assert report.divergence <= answer.divergence + report.gap + 1e-9


def test_duality_gap_at_zero_multipliers_and_past_the_abscissa():
    """`ζ = 0`: the tree total of the base is 1, so `d = 0` and `g = 𝒟(t^{m̂}_s)`. A `>=` multiplier that
    weighs size up past the abscissa of convergence makes `Z_ζ(s)` infinite: `d = −∞`, `g = +∞`, certified."""
    g = scfg.Grammar.from_text('S -> S S | "a"')
    base = g.import_probabilities({"S": [0.3, 0.7]})
    other = g.import_probabilities({"S": [0.4, 0.6]})
    conditions = [Expect.total_size() >= 3]
    zero = duality_gap(other, base, conditions, [0.0])
    assert abs(zero.dual_value) < 1e-14 and zero.dual_bound <= 0
    assert zero.gap == pytest.approx(measure.divergence(other, base), rel=1e-12)
    assert zero.meets == (measure.expected_size(other) >= 3)
    beyond = duality_gap(other, base, conditions, [-1.0])  # 4·0.3·0.7·e² > 1: supercritical weights
    assert beyond.log_total == np.inf and beyond.gap == np.inf and beyond.dual_value == -np.inf
    assert beyond.gap_bound == np.inf


def test_duality_gap_refuses_wrong_signs_and_reads_rounding_as_zero():
    g = scfg.Grammar.from_text('S -> S S | "a"')
    base = g.price()
    conditions = [Expect.total_size() <= 4, Expect(("S", 0)) >= 0.5]
    with pytest.raises(scfg.InvalidArgument, match="wrong sign"):
        duality_gap(base, base, conditions, [-0.1, 0.0])
    with pytest.raises(scfg.InvalidArgument, match="wrong sign"):
        duality_gap(base, base, conditions, [0.0, 0.1])
    with pytest.raises(scfg.InvalidArgument, match="one finite multiplier per condition"):
        duality_gap(base, base, conditions, [0.0])
    assert duality_gap(base, base, conditions, [-1e-13, 1e-13]).multipliers == (0.0, 0.0)
    other = scfg.Grammar.from_text('S -> S "b" | "a"').price()
    with pytest.raises(scfg.InvalidArgument, match="one skeleton"):
        duality_gap(other, base, conditions, [0.0, 0.0])


@pytest.mark.timing
def test_duality_gap_at_a_thousand_rules():
    """The harness's synthetic grammar at 1,000 rules (about 5,700 productions, sparse, many components):
    the check is one certified tree solve restricted to the start's reach and one expected-uses solve.
    Within the target family's scale budget (`test_scale.SECONDS["target"]`, 30 s)."""
    import importlib.util
    import pathlib
    import time

    path = pathlib.Path(__file__).resolve().parent.parent / "examples" / "scale_check.py"
    spec = importlib.util.spec_from_file_location("scale_check", path)
    harness = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(harness)
    g = harness.synthetic(1000, 0)
    assert len(g.rules) >= 1000
    base = g.price()
    size = measure.expected_size(base)
    answer = count_conditions(base, [Expect.total_size() == 1.01 * size])
    t = time.perf_counter()
    at = answer.duality_gap()
    other = g.price(shares=random_shares(g, 3))
    k = int(np.argmax(uses(base)))
    conditions = [Expect.total_size() <= size, Expect(g.productions[k].key) >= 0.5 * uses(base)[k]]
    zero = duality_gap(other, base, conditions, [0.0, 0.0])
    tilted = duality_gap(other, base, conditions, [1e-3, -1e-3])
    elapsed = time.perf_counter() - t
    assert elapsed < 30.0
    assert at.meets and abs(at.gap) < 1e-9 and at.gap <= at.gap_bound < 1e-9
    assert zero.gap == pytest.approx(measure.divergence(other, base), rel=1e-9)
    for report in (zero, tilted):
        assert np.isfinite(report.gap) and report.dual_bound <= report.dual_value
        assert report.gap <= report.gap_bound <= report.gap + 1e-8 * (1 + abs(report.gap))


# -- the condition-stating API ------------------------------------------------------------------


def test_expect_reads_well():
    g = scfg.Grammar.from_text('E -> E "+" T | T\nT -> "x" | "(" E ")" [cost=0.5]')
    gamma = scfg.StepCharge().evaluate(g)
    c = 2 * Expect(("E", 0)) - Expect("T") / 2 <= Expect.total_size()
    assert c.sense == "<=" and c.bound == 0
    np.testing.assert_allclose(c.coefficients(g, gamma), [1, -1, -1.5, -1.5])
    assert (Expect.total_charge() >= 3).coefficients(g, gamma).tolist() == gamma.tolist()
    assert (Expect({("E", 0): 1, ("T", 1): 2}) == 4).bound == 4
    assert repr(Expect(("E", 0)) - 2 * Expect("T") <= 3) == "U('E', 0) - 2·U(T) <= 3"
    with pytest.raises(scfg.InvalidArgument):
        _ = Expect("T") < 3
    with pytest.raises(scfg.WrongType):
        Expect("T") + 1
    with pytest.raises(scfg.UnknownName):
        (Expect(("Q", 0)) <= 1).coefficients(g, gamma)


def test_far_conditions_are_met_and_a_stalled_newton_refuses_with_numbers(monkeypatch):
    """A target far from the base (40 times its expected size, a production nearly shut) is met; when
    Newton's method on the count function cannot converge, the refusal states its residual."""
    from grammars import chain
    from scfg.target import newton

    g = chain()
    p = g.price()
    size = scfg.measure.expected_size(p)
    far = scfg.count_conditions(p, [scfg.Expect.total_size() == 40 * size,
                                    scfg.Expect(("S", 0)) <= 0.05])
    assert scfg.measure.expected_size(far.priced) == pytest.approx(40 * size, rel=1e-7)
    assert far.stationarity_residual < 1e-9
    monkeypatch.setattr(newton, "MAX_NEWTON_STEPS", 1)
    with pytest.raises(scfg.SolveFailed, match=r"did not converge .* residual of the optimality conditions is"):
        scfg.count_conditions(p, [scfg.Expect.total_size() == 3 * size])


def test_a_peel_at_a_diversity_cut_pricing_keeps_the_certified_band():
    """IV.20(d): "A closed face of the share simplex ... keeps `γ_D` (no skeleton change) on the restriction
    `(G_cut)_A` of the cut of `G`"; IV.21(a) "`γ_D(p) ∈ [γ̲(p), γ̄(p)]`". The peeled skeleton's pricing keeps the
    frozen charge AND its certified band restricted to the support, so its certificate is about the exact `γ_D`
    (`charge_certified == "band"`, as at the unpeeled base), one round and two rounds alike."""
    g = scfg.Grammar.from_text('S -> A | B | "s"\nA -> "a" A | "c"\nB -> "b" B | "d"')
    base = g.price(charge=scfg.families.DiversityCharge())
    assert base.cut and base.certificate().charge_certified == "band"
    for conditions, rounds in (([Expect(("S", 0)) <= 0, Expect(("A", 0)) + Expect(("B", 0)) >= 10], 1),
                               ([Expect(("S", 0)) <= 0, Expect(("A", 0)) - Expect(("S", 1)) >= 0], 2)):
        answer = count_conditions(base, conditions)
        assert len(answer.chain) == rounds and answer.priced.cut
        cert = answer.priced.certificate()
        assert cert.charge_certified == base.certificate().charge_certified
        assert cert.charge_error is not None and 0.0 <= cert.charge_error < 1e-12
        P = answer.priced.probabilities.array
        assert np.all(cert.output_lo.array <= P) and np.all(cert.output_hi.array >= P)
