"""G88 - count conditions: the closest pricing, or a certificate; the closed-face trap.

Guarantee G88 (quoted):

    "Count conditions: for every finite list of linear conditions on the expected production uses from the start, at
    every admissible grammar, base pricing and positive charge, either some share vector meets them and exactly one
    is closest to the base in derivation divergence — closest among all probability laws on derivations meeting
    them, context-free or not; its law is named by a formula — the named law of the base's rows times the
    exponential of the conditions' multipliers (I.D16, I.D21) — and read back as shares (I.35), a law on the same
    rules; its shares are the count-system shares of its expected uses, one law read at every charge — or none does,
    and a certificate of one number per condition and one per rule proves it; a positive answer admits a duality-gap
    check at any multipliers, zero at the multipliers of its exponential form (VI.31(h)). A solved-charge target
    (G82) is the case of one equality per rule, so this names its closest member (VI.31(f), at a whole-skeleton
    charge and at a cut charge alike). When only a closed share vector could meet the conditions (they force a
    production to zero), the flow equations alone do not decide the request — they can balance on a cyclic component
    no derivation enters (a stated witness) — and the program peels the forced zeros round by round: the closest
    derivation law is then a closed share vector on the peeled mask, or a chain of certificates refuses the request
    (VI.31(j)). …"

(VI.31-VI.32. Conditions: `Expect(("rule", i))` uses of a production, `Expect("rule")` visits, `Expect.total_size()`,
`Expect.total_charge()`, sums and multiples, compared with <=, >=, ==.)

Independent oracles written here (`l3oracle.py`): expected uses and the count function D(N) (VI.D17), my own solution of
the potentials pi(R) = ln sum_{tau in Der(R)} P_b(tau) e^{-zeta X(tau)} by iteration of the powered system, my linear
program for the existence of a strictly positive flow vector meeting the conditions (scipy HiGHS), SLSQP minimisation of
D over flow vectors, and exhaustive enumeration of the derivations of a finite grammar with SLSQP over ALL laws on them.

Checked, on every battery shape for random bases (thin tails) and random conditions (1-3 of: production uses, rule
visits, size, charge, signed combinations; senses <=, >=, ==; bounds taken from the uses of another random law, so the
list is feasible by construction):
  * the `Expect` algebra means what the book says: the library's coefficient vectors equal mine;
  * FEASIBLE: the answer meets every condition (1e-8), the multipliers have the sign of their sense and vanish at strictly
    met conditions (complementarity), the reported uses are my visits x output, the divergence equals my D(U) and my
    KL(P* || P_b) (II.28), and the exponential form holds: the potentials equal my pi, and the answer's rows are
    P_b(p|R) e^{-sum zeta_i a_i(p)} prod_S e^{pi(S)} / e^{pi(R)} (rtol 1e-6);
  * CLOSEST AMONG ALL LAWS (e): for random strictly positive flow-conserving vectors N meeting the conditions (an LP vertex
    mixed with the answer, so they are laws), the Pythagorean identity
    D_{P_b}(N) = D_{P*}(N) + D_{P_b}(U*) + sum_i zeta_i (abar_i - a_i . N) holds to 1e-7 and every term is nonnegative; an
    independent SLSQP minimisation of D over {flow, conditions} reaches the same optimum on the small shapes;
  * ALL LAWS, context-free or not: on finite grammars (exhaustive derivation lists, 7 and 13 derivations) SLSQP over
    every probability vector on the derivations meeting the conditions finds the same minimum KL and the same law;
  * one law at every charge: the answer read at three other charges (and from the base read at another charge) has the
    same output rows, shares equal to my chart read-off there, the same divergence;
  * G82 is the case of one equality per rule: the conditions sum_{p in R} (γ_{Γ̄^tgt}(p) - Γ̄^tgt(R)) U(p) = 0 reproduce
    `solved_charge_targets(...).member(base)`;
  * a bare `Grammar` as base is its flat base;
  * REFUSALS AND THE FACE (VI.31(d), (j)): where my LP finds a strictly positive flow vector meeting the conditions the
    library answers with a share vector (no peel); where it finds none the library either answers on a peeled skeleton
    (the answer, re-measured by my own visits on its grammar, meets the conditions; it is zero exactly at the masked
    productions) or refuses; every round of the peel is recomputed by me from `multipliers`, `potentials` and my own
    coefficients and reachability (reduced costs >= 0 at the kept productions of the rules the masked skeleton reaches,
    signs by sense, total <= 0, its positive reduced costs exactly its forced zeros), and a refusal's last round has
    total < 0. A verified chain proves that no law meets the conditions (VI.31(j), PricedGrammars.Book.ChapterVI.not_usesMeetCountConditions_iff_peel_refusal), a measured answer that one
    does, so the two outcomes are decided by evidence, not by the library's word;
  * THE FACE IS CLOSEST: on a face case with a non-trivial answer, my SLSQP minimisation of D (the base's own rows) over
    the flow vectors on my own peeled skeleton meeting the conditions reaches the library's divergence and expected uses;
  * WITNESSES (VI.32): (a) S -> (A) | a, A -> b(A) | c with N(S->A) <= 0 and N(A->bA) >= 1 is refused by a chain of two
    rounds: the first forces S->A to zero with the certificate zeta = (1, 0), pi = 0 shape (r(S->A) = 1), the second has
    total < 0 once A is an orphan; (b) S -> (A) | (B), A -> b(A) | c, B -> d(B) | e with base rows (1/2,1/2; 9/10; 1/2)
    and N(S->A) <= 0, N(A->bA) + N(B->dB) >= 10: the library answers on the face, and its answer is the closest LAW
    meeting the conditions, N* = (S->B 1, B->dB 10, B->e 1) with D(N*) = ln 2 + 10 ln(20/11) + ln(2/11) (checked by my
    own 1-D minimisation over the B component), its closed share vector (2; 240/121, 2/121; A pruned with equal shares) equal
    to `from_expected_counts`'s reading of N*; the flow equations alone have a vector with a smaller D on the cyclic component no
    derivation enters (11^11 < 18^10): the strictly positive version at N(S->A) <= eps, eps -> 0, converges to that
    smaller flow-only value, NOT to D(N*), which is why the library peels the face rather than approach it;
  * the strength of the statement is existence and characterisation; no algorithm is claimed (VI.31(g)), so no
    complexity is tested.
"""


import l3oracle as L
import moracle as MO
import numpy as np
import oracle as O
import pytest
from scipy.optimize import linprog, minimize

import scfg
from scfg import Expect, RefusedConditions, count_conditions


# ----------------------------------------------------------------------------------------------- condition builders
class Cond:
    """A condition with my own coefficient vector a (over productions), sense and bound."""

    def __init__(self, expr, a, sense, bound):
        self.expr, self.a, self.sense, self.bound = expr, np.asarray(a, dtype=float), sense, float(bound)

    @property
    def lib(self):
        return {"<=": self.expr <= self.bound, ">=": self.expr >= self.bound, "==": self.expr == self.bound}[self.sense]


def candidate_expressions(g, gamma, rng, n):
    """n random (Expect, my coefficient vector) pairs."""
    out = []
    nP = len(g.productions)
    for _ in range(n):
        kind = rng.choice(["prod", "rule", "size", "charge", "combo"])
        if kind == "prod":
            i = int(rng.integers(nP))
            a = np.zeros(nP)
            a[i] = 1.0
            pr = g.productions[i]
            out.append((Expect((pr.rule, pr.index)), a))
        elif kind == "rule":
            r = int(rng.integers(len(g.n)))
            a = (g.prod_rule == r).astype(float)
            out.append((Expect(g.rules[r]), a))
        elif kind == "size":
            out.append((Expect.total_size(), np.ones(nP)))
        elif kind == "charge":
            out.append((Expect.total_charge(), np.asarray(gamma, dtype=float)))
        else:
            k = int(rng.integers(2, min(4, nP) + 1))
            ix = rng.choice(nP, size=k, replace=False)
            cf = np.round(rng.normal(0, 1, k), 2)
            cf[cf == 0] = 1.0
            a = np.zeros(nP)
            a[ix] = cf
            out.append((Expect({(g.productions[i].rule, g.productions[i].index): float(c) for i, c in zip(ix, cf)}), a))
    return out


def feasible_conditions(g, base, other_P, rng, k):
    """k conditions met by the uses of the law `other_P` (feasible by construction), with random senses and slacks."""
    U = L.uses(g, other_P)
    gamma = base.charge.array
    for _ in range(200):
        cands = candidate_expressions(g, gamma, rng, k)
        A = np.array([a for _, a in cands])
        if np.linalg.matrix_rank(A) < k:
            continue
        conds = []
        for expr, a in cands:
            v = float(a @ U)
            sense = rng.choice(["<=", ">=", "=="])
            slack = float(rng.uniform(0.0, 0.4)) * max(abs(v), 0.5)
            bound = v if sense == "==" else (v + slack if sense == "<=" else v - slack)
            conds.append(Cond(expr, a, sense, bound))
        return conds
    pytest.skip("no independent conditions drawn")


def inequality_form(conds):
    """(A_ub, b_ub, A_eq, b_eq) of the conditions on N."""
    Aub, bub, Aeq, beq = [], [], [], []
    for c in conds:
        if c.sense == "<=":
            Aub.append(c.a)
            bub.append(c.bound)
        elif c.sense == ">=":
            Aub.append(-c.a)
            bub.append(-c.bound)
        else:
            Aeq.append(c.a)
            beq.append(c.bound)
    return Aub, bub, Aeq, beq


def flow_matrix(g):
    """F N = 𝟙_s: F[R, p] = [p in R] - c_p(R)."""
    F = np.zeros((len(g.n), len(g.productions)))
    for p in range(len(g.productions)):
        F[g.prod_rule[p], p] += 1.0
    F -= g.C.T
    e = np.zeros(len(g.n))
    e[g.start_index] = 1.0
    return F, e


def lp_positive(g, conds, objective=None, floor=None):
    """Maximise t with N >= t, flow, conditions: returns (t*, N). With `objective`, minimise it over the polytope
    N >= floor instead."""
    F, e = flow_matrix(g)
    Aub, bub, Aeq, beq = inequality_form(conds)
    nP = len(g.productions)
    if objective is None:
        # variables (N, t): maximise t
        c = np.zeros(nP + 1)
        c[-1] = -1.0
        A_ub = [np.append(a, 0.0) for a in Aub] + [np.append(-np.eye(nP)[i], 1.0) for i in range(nP)]
        b_ub = list(bub) + [0.0] * nP
        A_eq = [np.append(r, 0.0) for r in F] + [np.append(a, 0.0) for a in Aeq]
        b_eq = list(e) + list(beq)
        res = linprog(c, A_ub=np.array(A_ub), b_ub=np.array(b_ub), A_eq=np.array(A_eq), b_eq=np.array(b_eq),
                      bounds=[(0, None)] * nP + [(0, 1)], method="highs")
        if res.status != 0:
            return 0.0, None
        return float(res.x[-1]), res.x[:nP]
    A_ub = np.array(Aub) if Aub else None
    A_eq = np.vstack([F] + ([np.array(Aeq)] if Aeq else []))
    b_eq = np.concatenate([e, beq])
    res = linprog(objective, A_ub=A_ub, b_ub=np.array(bub) if Aub else None, A_eq=A_eq, b_eq=b_eq,
                  bounds=[(floor, None)] * nP, method="highs")
    return (res.status == 0), (res.x if res.status == 0 else None)


def potentials(g, Pb, zeta, A):
    """pi(R) = ln sum_tau P_b(tau) e^{-sum zeta_i X^{a_i}(tau)}: the least solution of
    e^pi(R) = sum_p P_b(p) e^{-zeta.a(p)} prod_S e^pi(S), by iteration from zero."""
    w = Pb * np.exp(-(np.asarray(zeta) @ A))
    Z = np.zeros(len(g.n))
    for _ in range(200000):
        new = np.bincount(g.prod_rule, w * np.exp(g.C @ np.log(np.maximum(Z, 1e-300))), minlength=len(g.n))
        if np.max(np.abs(new - Z) / np.maximum(new, 1e-300)) < 1e-15:
            Z = new
            break
        Z = new
    return np.log(Z)


# --------------------------------------------------------------------------------------------- the Expect algebra
def test_expect_algebra_means_what_the_design_says(grammar):
    g = grammar
    base = g.price()
    gamma = base.charge.array
    rng = np.random.default_rng(0)
    for expr, a in candidate_expressions(g, gamma, rng, 12):
        cond = expr <= 1.0
        assert np.allclose(cond.coefficients(g, gamma), a, rtol=1e-12)
        assert cond.sense == "<=" and cond.bound == 1.0
    e1, e2 = Expect.total_size(), Expect.total_charge()
    comb = 2.0 * e1 - 0.5 * e2 + e1
    assert np.allclose((comb == 3.0).coefficients(g, gamma), 3.0 * np.ones(len(gamma)) - 0.5 * gamma, rtol=1e-12)


# ------------------------------------------------------------------------------------------------------ feasible case
@pytest.mark.parametrize("seed", range(4))
@pytest.mark.parametrize("k", [1, 2, 3])
def test_closest_law_exponential_form_and_optimality(request, grammar, seed, k):
    g = grammar
    rng = np.random.default_rng([seed, k, 88])
    base_i = L.thin(g, seed=seed + 1, rho_max=0.8)
    other = L.thin(g, seed=seed + 60, spread=1.4, rho_max=0.8, lo=0.3, hi=3.0)
    base = base_i.priced()
    conds = feasible_conditions(g, base, other.P, rng, k)
    try:
        ans = count_conditions(base, [c.lib for c in conds])
    except RefusedConditions as e:
        pytest.fail(f"a feasible list was refused: {e}")
    A = np.array([c.a for c in conds])
    abar = np.array([c.bound for c in conds])
    P = ans.priced.probabilities.array
    U = L.uses(g, P)
    # the answer meets the conditions, the reported uses and values are mine
    assert np.allclose(np.array([ans.uses[(pr.rule, pr.index)] for pr in g.productions]), U, rtol=1e-6, atol=1e-9)
    vals = A @ U
    assert np.allclose(vals, ans.values, rtol=1e-6, atol=1e-9)
    zeta = np.array(ans.multipliers)
    for c, v, z in zip(conds, vals, zeta):
        tol = 1e-7 * max(1.0, abs(c.bound))
        if c.sense == "<=":
            assert v <= c.bound + tol and z >= -1e-9
        elif c.sense == ">=":
            assert v >= c.bound - tol and z <= 1e-9
        else:
            assert abs(v - c.bound) <= tol
        if c.sense != "==" and abs(v - c.bound) > 1e-5 * max(1.0, abs(c.bound)):
            assert abs(z) < 1e-6, "multiplier must vanish at a strictly met condition"
    # divergence: D(U) and KL(P* || P_b), mine
    assert ans.divergence == pytest.approx(L.count_function(g, U, base_i.P), rel=1e-6, abs=1e-9)
    assert ans.divergence == pytest.approx(L.kl(g, P, base_i.P), rel=1e-6, abs=1e-9)
    # the exponential form
    pi = potentials(g, base_i.P, zeta, A)
    pot = np.array([ans.potentials[r] for r in g.rules])
    assert np.allclose(pot, pi, rtol=1e-6, atol=1e-8)
    rows = base_i.P * np.exp(-(zeta @ A) + g.C @ pi - pi[g.prod_rule])
    assert np.allclose(rows, P, rtol=1e-6, atol=1e-12)
    assert ans.stationarity_residual < 1e-8
    assert np.allclose(ans.priced.charge.array, base.charge.array)
    assert L.own_rho_of_priced(ans.priced)[0] < 1.0
    # Pythagorean identity against random strictly positive flow-conserving laws meeting the conditions
    Aub, bub, Aeq, beq = inequality_form(conds)
    def D(N, Pb):
        return L.count_function(g, N, Pb)
    checked = 0
    for trial in range(4):
        # a positive objective keeps the LP bounded (the flow polytope of a cyclic grammar is unbounded above)
        obj = np.abs(rng.normal(size=len(P))) + 1e-3
        ok, Nlp = lp_positive(g, conds, objective=obj, floor=0.0)
        if not ok:
            continue
        for t in (0.3, 0.7, 0.95):
            N = (1 - t) * U + t * Nlp
            assert np.min(N) > 0 and np.max(np.abs(L.flow_residual(g, N))) < 1e-7
            lhs = D(N, base_i.P)
            slack = zeta @ (abar - A @ N)
            terms = [D(N, P), ans.divergence, slack]
            assert min(terms) >= -1e-7, terms  # every added term is nonnegative
            assert lhs == pytest.approx(sum(terms), rel=1e-7, abs=1e-7), (lhs, terms)
            assert lhs >= ans.divergence - 1e-9
            checked += 1
    assert checked > 0, "no flow-conserving vertex was found in 4 trials: the Pythagorean identity went unchecked"


@pytest.mark.parametrize("name", ["right_linear", "branching", "mutual_linear", "middle_linear", "mutual", "ternary", "epsilon"])
@pytest.mark.parametrize("seed", range(3))

def test_independent_minimisation_of_the_count_function(name, seed):
    import grammars as GR

    g = getattr(GR, name)()
    rng = np.random.default_rng([seed, 5])
    base_i = L.thin(g, seed=seed + 1, rho_max=0.75)
    other = L.thin(g, seed=seed + 60, spread=1.4, rho_max=0.75, lo=0.3, hi=3.0)
    base = base_i.priced()
    conds = feasible_conditions(g, base, other.P, rng, int(rng.integers(1, 3)))
    ans = count_conditions(base, [c.lib for c in conds])
    F, e = flow_matrix(g)
    Aub, bub, Aeq, beq = inequality_form(conds)
    nP = len(g.productions)
    cons = [{"type": "eq", "fun": lambda N: F @ N - e}]
    for a, b in zip(Aub, bub):
        cons.append({"type": "ineq", "fun": lambda N, a=a, b=b: b - a @ N})
    for a, b in zip(Aeq, beq):
        cons.append({"type": "eq", "fun": lambda N, a=a, b=b: a @ N - b})
    t, N0 = lp_positive(g, conds)
    assert t > 0
    def f(N):
        return L.count_function(g, np.maximum(N, 1e-12), base_i.P)
    res = minimize(f, 0.5 * N0 + 0.5 * L.uses(g, other.P), constraints=cons, bounds=[(1e-12, None)] * nP,
                   method="SLSQP", options={"maxiter": 500, "ftol": 1e-14})
    assert res.fun >= ans.divergence - 1e-7  # nobody beats the library
    assert res.fun <= ans.divergence + 2e-4  # and the library is not far above a good local solver


# --------------------------------------------------------------------------------------- all laws, context-free or not
FINITE = [
    ('S -> A B | "c"\nA -> "a1" | "a2"\nB -> "b1" | "b2" | "b3"'),
    ('S -> A B | A | "c"\nA -> "a1" | "a2" | "a3"\nB -> "b1" | "b2" | "b3"'),
]


@pytest.mark.parametrize("text", FINITE)
@pytest.mark.parametrize("seed", range(4))
def test_closest_among_all_laws_on_a_finite_grammar(text, seed):
    g = scfg.Grammar.from_text(text)
    rng = np.random.default_rng([seed, 17])
    base_i = L.thin(g, seed=seed + 1, spread=1.0)
    other = L.thin(g, seed=seed + 20, spread=1.5, lo=0.3, hi=3.0)
    base = base_i.priced()
    conds = feasible_conditions(g, base, other.P, rng, int(rng.integers(1, 3)))
    ans = count_conditions(base, [c.lib for c in conds])
    counts, sizes = MO.all_derivations(g, g.start_index, 6)  # every derivation (all have at most 3 nodes)
    nD = len(counts)
    Pb = np.exp(counts @ np.log(base_i.P))
    assert Pb.sum() == pytest.approx(1.0, abs=1e-12)
    # SLSQP over EVERY probability vector mu on the derivations, linear conditions on expected uses sum_tau mu(tau) a.cnt(tau)
    cons = [{"type": "eq", "fun": lambda mu: mu.sum() - 1.0}]
    for c in conds:
        stat = counts @ c.a
        if c.sense == "<=":
            cons.append({"type": "ineq", "fun": lambda mu, s=stat, b=c.bound: b - s @ mu})
        elif c.sense == ">=":
            cons.append({"type": "ineq", "fun": lambda mu, s=stat, b=c.bound: s @ mu - b})
        else:
            cons.append({"type": "eq", "fun": lambda mu, s=stat, b=c.bound: s @ mu - b})
    def klf(mu):
        return float(np.sum(mu * (np.log(np.maximum(mu, 1e-300)) - np.log(Pb))))
    mu0 = np.exp(counts @ np.log(other.P))
    res = minimize(klf, mu0, constraints=cons, bounds=[(1e-12, 1)] * nD, method="SLSQP", options={"maxiter": 1000, "ftol": 1e-15})
    assert res.success or abs(res.fun - ans.divergence) < 1e-6
    assert res.fun == pytest.approx(ans.divergence, abs=2e-6)  # the same minimum KL over ALL laws, context-free or not
    law = np.exp(counts @ np.log(ans.priced.probabilities.array))
    assert law.sum() == pytest.approx(1.0, abs=1e-9)
    assert np.max(np.abs(res.x - law)) < 5e-4  # and the same law
    # the exponential form on derivations: P*(tau) = P_b(tau) e^{-sum zeta X^a(tau)} / e^{pi(s)}
    zeta = np.array(ans.multipliers)
    A = np.array([c.a for c in conds])
    tilt = Pb * np.exp(-(counts @ A.T) @ zeta)
    assert np.allclose(law, tilt / tilt.sum(), rtol=1e-6, atol=1e-12)


# ---------------------------------------------------------------------------------------- one law at every charge
@pytest.mark.parametrize("seed", range(2))
def test_one_law_read_at_every_charge(grammar, seed):
    g = grammar
    rng = np.random.default_rng([seed, 23])
    base_i = L.thin(g, seed=seed + 1, rho_max=0.8)
    other = L.thin(g, seed=seed + 60, spread=1.4, rho_max=0.8, lo=0.3, hi=3.0)
    base = base_i.priced()
    # conditions that do not mention the charge: it enters only when the answer is read back as shares
    conds = None
    for _ in range(20):
        conds = feasible_conditions(g, base, other.P, rng, 2)
        if not any(c.a.tolist() == base.charge.array.tolist() for c in conds):
            break
    ans = count_conditions(base, [c.lib for c in conds])
    for k in range(3):
        gam = O.random_charge(g, rng, 0.05, 20)
        a2 = count_conditions(base, [c.lib for c in conds], charge=gam)
        assert np.allclose(a2.priced.probabilities.array, ans.priced.probabilities.array, rtol=1e-6, atol=1e-12)
        assert np.allclose(a2.priced.shares.array, O.read_off(g, gam, ans.priced.probabilities.array), rtol=1e-5)
        assert a2.divergence == pytest.approx(ans.divergence, rel=1e-6, abs=1e-9)
    base2 = g.import_probabilities(O.law_dict(g, base_i.P), charge=O.random_charge(g, rng, 0.05, 20))
    a3 = count_conditions(base2, [c.lib for c in conds])
    assert np.allclose(a3.priced.probabilities.array, ans.priced.probabilities.array, rtol=1e-6, atol=1e-12)


def test_a_bare_grammar_is_its_flat_base():
    g = scfg.Grammar.from_text('S -> S S | "a" | "b"')
    cond = [Expect.total_size() == 7.0]
    a = count_conditions(g, cond)
    b = count_conditions(g.flat_base(), cond)
    assert np.allclose(a.priced.probabilities.array, b.priced.probabilities.array, rtol=1e-9)
    assert a.priced.expected_size() == pytest.approx(7.0, rel=1e-7)


# ------------------------------------------------------------------------------------------ G82 as a special case
@pytest.mark.parametrize("seed", range(3))
def test_expected_charge_target_is_one_equality_per_rule(request, grammar, seed):
    g = grammar
    p, gamma, m = L.pricing(g, seed + 3, spread=1.0)
    gbar_tgt = p.solved_charge.array
    base, _, mb = L.pricing(g, seed + 40, spread=1.2)
    base = g.price(charge=gamma, shares=mb)
    gamma_tgt = O.through_of(g, gamma, gbar_tgt)
    conds = []
    for r, name in enumerate(g.rules):
        co = {(g.productions[i].rule, g.productions[i].index): float(gamma_tgt[i] - gbar_tgt[r]) for i in L.rows_of(g)[r]}
        if all(abs(v) < 1e-12 for v in co.values()):
            continue
        conds.append(Expect(co) == 0.0)
    t = scfg.solved_charge_targets(g, gbar_tgt, charge=gamma)
    mem = t.member(base)
    ans = count_conditions(base, conds)
    assert np.allclose(ans.priced.shares.array, mem.priced.shares.array, rtol=1e-5, atol=1e-9)
    assert np.allclose(ans.priced.solved_charge.array, gbar_tgt, rtol=1e-6)
    assert ans.divergence == pytest.approx(mem.divergence, rel=1e-5, abs=1e-8)


# ------------------------------------------------------------------------------------------------------ refusals
def infeasible_conditions(g, base, rng):
    """Random lists that may or may not be feasible (bounds from the base's own uses scaled by a wide factor)."""
    U = L.uses(g, base.probabilities.array)
    gamma = base.charge.array
    cands = candidate_expressions(g, gamma, rng, int(rng.integers(1, 4)))
    conds = []
    for expr, a in cands:
        v = float(a @ U)
        sense = rng.choice(["<=", ">=", "=="])
        bound = v * float(np.exp(rng.normal(0, 1.2))) + float(rng.normal(0, 0.5))
        conds.append(Cond(expr, a, sense, bound))
    return conds


def reached_kept(g, keep):
    """My reachability: the rules the start reaches through kept productions, and the kept productions of those rules."""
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


def check_chain(g, A, conds, chain):
    """VI.31(j) recomputed: each round's reduced costs from its multipliers and potentials (by rule name) and my
    coefficients are >= 0 at the kept productions of the rules the masked skeleton reaches, signs by sense, total <= 0,
    and its positive ones are exactly its forced zeros (masked for the next round). Returns (kept productions of the
    reached rules after the chain, the last total)."""
    abar = np.array([c.bound for c in conds])
    keep = np.ones(len(g.productions), dtype=bool)
    total = 0.0
    for j, cert in enumerate(chain):
        assert cert.verify()
        rows, live = reached_kept(g, keep)
        pi = np.array([cert.potentials[name] if rows[i] else 0.0 for i, name in enumerate(g.rules)])
        zeta = np.array(cert.multipliers)
        for c, z in zip(conds, zeta):  # signs by sense (equalities are free)
            assert (c.sense != "<=" or z >= -1e-9) and (c.sense != ">=" or z <= 1e-9)
        r = L.reduced_costs(g, A, zeta, pi)
        assert np.all(r[live] >= -1e-8 * max(1.0, np.abs(r[live]).max()))
        total = float(zeta @ abar + pi[g.start_index])
        assert total <= 1e-9 and total == pytest.approx(cert.total, abs=1e-7)
        forced = live & (r > 1e-9)
        assert set(cert.forced_zero) == {g.productions[i].key for i in np.flatnonzero(forced)}
        if j < len(chain) - 1 or total > -1e-9:
            assert forced.any()  # a round that does not end the chain forces something to zero
        keep &= ~forced
    return reached_kept(g, keep)[1], total


def check_face_answer(g, A, conds, ans):
    """A peeled answer: its chain holds (recomputed), it is priced on my peeled skeleton, its expected uses (my visits on
    its own grammar, lifted by `kept`) meet the conditions and are positive exactly there; its closed share vector is
    zero exactly at the forced zeros of the reached rules and sums to n_R on every rule."""
    live, total = check_chain(g, A, conds, ans.chain)
    assert total > -1e-9
    h = ans.priced.grammar
    kept = np.asarray(ans.kept)
    assert sorted(kept.tolist()) == np.flatnonzero(live).tolist()
    U = np.zeros(len(g.productions))
    U[kept] = L.uses(h, ans.priced.probabilities.array)
    assert np.allclose(U, ans.uses.array, rtol=1e-6, atol=1e-9)
    assert np.all(U[live] > 0)
    meets(conds, U)
    m = ans.shares.array
    assert np.allclose(np.bincount(g.prod_rule, m, minlength=len(g.rules)), g.n, rtol=1e-9)
    rows, _ = reached_kept(g, live)
    assert set(ans.masked) == {(pr.rule, pr.index) for i, pr in enumerate(g.productions)
                               if rows[g.prod_rule[i]] and not live[i]}
    assert set(ans.pruned) == {name for i, name in enumerate(g.rules) if not rows[i]}
    return U


def meets(conds, U):
    for c in conds:
        v = c.a @ U
        tol = 1e-6 * max(1.0, abs(c.bound))
        assert (c.sense == "<=" and v <= c.bound + tol) or (c.sense == ">=" and v >= c.bound - tol) or (
            c.sense == "==" and abs(v - c.bound) <= tol), (c.expr, c.sense, c.bound, v)


@pytest.mark.parametrize("seed", range(8))
def test_share_vector_face_or_refusal_each_proved(request, grammar, seed):
    g = grammar
    rng = np.random.default_rng([seed, 31])
    base_i = L.thin(g, seed=seed + 1, rho_max=0.8)
    base = base_i.priced()
    conds = infeasible_conditions(g, base, rng)
    t, _ = lp_positive(g, conds)
    if 1e-7 < t < 1e-3:
        pytest.skip("too close to the boundary for the LP to decide")
    feasible = t >= 1e-3
    A = np.array([c.a for c in conds])
    try:
        ans = count_conditions(base, [c.lib for c in conds])
    except RefusedConditions as e:
        assert not feasible, f"refused a feasible list (LP margin {t}): {e}"
        assert e.certificate is e.chain[-1]
        _, total = check_chain(g, A, conds, e.chain)
        assert total < -1e-9  # the chain ends in a round of negative total: no law meets the conditions
        return
    if ans.chain:
        assert not feasible, f"peeled a list that a share vector meets (LP margin {t})"
        check_face_answer(g, A, conds, ans)
        return
    assert feasible, f"answered with a share vector conditions no strictly positive flow vector meets (LP margin {t})"
    meets(conds, L.uses(g, ans.priced.probabilities.array))


def test_size_below_one_is_refused_with_a_certificate():
    g = scfg.Grammar.from_text('E -> E "+" T | T\nT -> "(" E ")" | "x"')
    base = g.price()
    with pytest.raises(RefusedConditions) as ei:
        count_conditions(base, [Expect.total_size() <= 0.5])
    cert = ei.value.certificate
    assert cert.verify() and len(ei.value.chain) == 1
    A = np.ones((1, len(g.productions)))
    pi = np.array([cert.potentials[r] for r in g.rules])
    assert np.all(L.reduced_costs(g, A, np.array(cert.multipliers), pi) >= -1e-9)
    assert cert.multipliers[0] * 0.5 + pi[0] < 0  # total < 0


# ---------------------------------------------------------------------------------------------- the closed-face trap
def test_witness_a_refusal_is_a_chain_of_two_rounds():
    g = scfg.Grammar.from_text('S -> A | "a"\nA -> "b" A | "c"')
    base = g.price()
    conds = [Expect(("S", 0)) <= 0.0, Expect(("A", 0)) >= 1.0]
    A = np.array([[1, 0, 0, 0], [0, 0, 1, 0]], dtype=float)
    mine = [Cond(Expect(("S", 0)), A[0], "<=", 0.0), Cond(Expect(("A", 0)), A[1], ">=", 1.0)]
    # the flow vector N(S->a) = 1, N(A->bA) = 1 meets them but leaves S->A, A->c unused: only a closed face could
    t, _ = lp_positive(g, mine)
    assert t < 1e-9  # no strictly positive flow vector: no share vector meets them
    with pytest.raises(RefusedConditions) as ei:
        count_conditions(base, conds)
    e = ei.value
    assert len(e.chain) == 2
    first = e.chain[0]
    assert tuple(sorted(first.forced_zero)) == (("A", 1), ("S", 0))
    zeta = np.array(first.multipliers)
    assert zeta[0] > 0 and abs(zeta[1]) < 1e-12  # zeta = (1, 0)-shape: only the first condition carries weight
    pi = np.array([first.potentials[r] for r in g.rules])
    r = L.reduced_costs(g, A, zeta, pi)
    assert np.all(r >= -1e-9) and r[0] > 1e-9  # r(S -> A) > 0
    assert zeta @ np.array([0.0, 1.0]) + pi[0] == pytest.approx(0.0, abs=1e-9)  # total 0 with a positive reduced cost
    live, total = check_chain(g, A, mine, e.chain)
    assert total < -1e-9 and live.tolist() == [False, True, False, False]  # S -> a alone is left; A is an orphan


WIT_B = 'S -> A | B\nA -> "b" A | "c"\nB -> "d" B | "e"'
D_STAR = np.log(2) + 10 * np.log(20 / 11) + np.log(2 / 11)


def _witness_b_base(g):
    return g.import_probabilities({"S": [0.5, 0.5], "A": [0.9, 0.1], "B": [0.5, 0.5]})


def test_witness_b_the_face_is_answered_and_the_formulas_hold():
    g = scfg.Grammar.from_text(WIT_B)
    base = _witness_b_base(g)
    conds = [Expect(("S", 0)) <= 0.0, Expect(("A", 0)) + Expect(("B", 0)) >= 10.0]
    A = np.array([[1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 1, 0]], dtype=float)
    mine = [Cond(Expect(("S", 0)), A[0], "<=", 0.0), Cond(Expect(("A", 0)) + Expect(("B", 0)), A[1], ">=", 10.0)]
    ans = count_conditions(base, conds)
    assert len(ans.chain) == 1 and ("S", 0) in ans.chain[0].forced_zero  # one round: S -> A forced to zero
    U = check_face_answer(g, A, mine, ans)
    # the numbers of the statement
    assert 11**11 < 18**10  # D(N0) < D(N*)
    Pb = np.array([0.5, 0.5, 0.9, 0.1, 0.5, 0.5])
    Nstar = np.array([0.0, 1.0, 0.0, 0.0, 10.0, 1.0])
    Ncirc = np.array([0.0, 1.0, 10.0, 0.0, 0.0, 1.0])
    assert np.max(np.abs(L.flow_residual(g, Nstar))) < 1e-12
    assert np.max(np.abs(L.flow_residual(g, Ncirc))) < 1e-12  # N0 conserves flow: its uses on A circulate unentered
    D0 = 2 * np.log(2) + 10 * np.log(10 / 9)
    assert pytest.approx(L.count_function(g, Nstar, Pb), rel=1e-12) == D_STAR
    assert D0 < D_STAR
    # N* is the closest LAW among those that never use S->A: the B stay probability q with N(B->dB) = q/(1-q) >= 10
    qs = np.linspace(10 / 11, 0.9999, 2000)
    dq = np.log(2) + (qs / (1 - qs)) * np.log(qs / 0.5) + (1 / (1 - qs)) * 0 + np.log((1 - qs) / 0.5)
    assert np.argmin(dq) == 0 and dq[0] == pytest.approx(D_STAR, rel=1e-12)
    # the library's answer is N*, at D(N*) (the face's value, not the cyclic component's), read as the closed share vector
    assert np.allclose(U, Nstar, rtol=1e-9, atol=1e-9)
    assert ans.divergence == pytest.approx(D_STAR, rel=1e-10)
    assert L.kl(ans.priced.grammar, ans.priced.probabilities.array, Pb[ans.kept]) == pytest.approx(D_STAR, rel=1e-9)
    assert ans.masked == (("S", 0),) and ans.pruned == ("A",)
    assert np.allclose(ans.shares.array, [0.0, 2.0, 1.0, 1.0, 240 / 121, 2 / 121], rtol=1e-9)  # A: equal shares
    # N* read as shares by `from_expected_counts`: B row (240/121, 2/121) at the unit charge
    q = scfg.from_expected_counts(g, Nstar)
    row = q.shares.array[[i for i, pr in enumerate(q.grammar.productions) if pr.rule == "B"]]
    assert row == pytest.approx([240 / 121, 2 / 121], rel=1e-9)
    assert list(q.grammar.rules) == ["S", "B"]  # A is an orphan, pruned
    assert np.allclose(ans.priced.shares.array, q.shares.array, rtol=1e-9)


FACE = 'S -> A | B | "s"\nA -> "a" A | "c"\nB -> "b" B | "d" | "e" B B'


@pytest.mark.parametrize("seed", range(4))
def test_the_face_answer_is_my_minimum_of_the_count_function_on_my_peeled_skeleton(seed):
    """VI.31(j)(2) by an independent minimisation: on my own peeled skeleton (S->A forced to zero, A pruned), SLSQP
    minimises D with the base's own rows over the flow vectors meeting the conditions; the library's answer reaches it."""
    g = scfg.Grammar.from_text(FACE)
    base = L.thin(g, seed=seed + 3, rho_max=0.7).priced()
    Pb = base.probabilities.array
    nP = len(g.productions)
    conds = [Cond(Expect(("S", 0)), np.eye(nP)[0], "<=", 0.0),
             Cond(Expect(("B", 0)) + Expect(("B", 2)), np.eye(nP)[5] + np.eye(nP)[7], ">=", 2.5),
             Cond(Expect(("S", 2)), np.eye(nP)[2], "<=", 0.3)]
    A = np.array([c.a for c in conds])
    ans = count_conditions(base, [c.lib for c in conds])
    U = check_face_answer(g, A, conds, ans)
    live = np.zeros(nP, dtype=bool)
    live[[1, 2, 5, 6, 7]] = True  # S->B, S->s, the B rule: S->A forced, A an orphan
    assert np.flatnonzero(U > 0).tolist() == np.flatnonzero(live).tolist()
    F, e = flow_matrix(g)
    idx = np.flatnonzero(live)
    def D(x):
        return L.count_function(g, _lift(x, idx, nP), Pb)
    rows = [g.rules.index("S"), g.rules.index("B")]  # A's flow row reads nothing on the face (0 = 0)
    cons = [{"type": "eq", "fun": lambda x: (F @ _lift(x, idx, nP) - e)[rows]}]
    def side(c):
        return 1.0 if c.sense == "<=" else -1.0
    cons += [{"type": "ineq", "fun": (lambda x, c=c: side(c) * (c.bound - c.a @ _lift(x, idx, nP)))} for c in conds[1:]]
    best = None
    for x0 in (U[idx] * np.exp(np.random.default_rng(seed).normal(0, 0.3, len(idx))), np.full(len(idx), 1.0)):
        res = minimize(D, x0, constraints=cons, bounds=[(1e-12, None)] * len(idx), method="SLSQP",
                       options={"ftol": 1e-14, "maxiter": 2000})
        ok = np.max(np.abs(cons[0]["fun"](res.x))) < 1e-7 and all(c["fun"](res.x) >= -1e-7 for c in cons[1:])
        if ok and (best is None or res.fun < best.fun):
            best = res
    assert best is not None, res.message
    assert ans.divergence == pytest.approx(best.fun, abs=1e-6)
    assert ans.divergence <= best.fun + 1e-9
    assert np.allclose(U[idx], best.x, rtol=1e-3, atol=1e-4)


def _lift(x, idx, n):
    N = np.zeros(n)
    N[idx] = x
    return N


@pytest.mark.parametrize("seed", range(6))
def test_forcing_a_production_to_zero_is_answered_on_the_face_or_refused_by_a_chain(request, grammar, seed):
    """`U(p) <= 0` at a random production with a random second condition: no share vector meets the list; the library
    answers on a peeled skeleton or refuses, and either outcome is proved (`check_face_answer`, `check_chain`)."""
    g = grammar
    rng = np.random.default_rng([seed, 88, 32])
    base = L.thin(g, seed=seed + 1, rho_max=0.8).priced()
    i = int(rng.integers(len(g.productions)))
    pr = g.productions[i]
    conds = [Cond(Expect((pr.rule, pr.index)), np.eye(len(g.productions))[i], "<=", 0.0)]
    conds += infeasible_conditions(g, base, rng)[:1]
    A = np.array([c.a for c in conds])
    try:
        ans = count_conditions(base, [c.lib for c in conds])
    except RefusedConditions as e:
        _, total = check_chain(g, A, conds, e.chain)
        assert total < -1e-9
        return
    assert ans.chain, "a share vector cannot leave a production unused"
    check_face_answer(g, A, conds, ans)


def test_witness_b_positive_version_converges_to_the_cyclic_answer_not_to_the_face():
    g = scfg.Grammar.from_text(WIT_B)
    base = _witness_b_base(g)
    Pb = np.array([0.5, 0.5, 0.9, 0.1, 0.5, 0.5])
    # the flow-only infimum: with N(S->A) = 0 the flow equations force N(A->c) = 0 and let N(A->bA) = y be anything
    # (a cyclic component no derivation enters), N(S->B) = 1, N(B->dB) = x, N(B->e) = 1, and the condition binds at y + x = 10:
    #   D(x) = ln 2 + (10 - x) ln(1/0.9) + x ln(x/(x+1)/0.5) + ln((1/(x+1))/0.5)
    from scipy.optimize import minimize_scalar

    def Dx(x):
        return (np.log(2) + (10 - x) * np.log(1 / 0.9) + x * np.log(x / (x + 1) / 0.5) + np.log((1 / (x + 1)) / 0.5))
    res = minimize_scalar(Dx, bounds=(1e-9, 10.0), method="bounded", options={"xatol": 1e-12})
    assert res.x == pytest.approx(1.25, abs=1e-3)  # the flow-only answer puts 8.75 uses on A and 1.25 on B
    # that flow vector is a flow-conserving, nonnegative vector meeting the conditions
    Nflow = np.array([0.0, 1.0, 10 - res.x, 0.0, res.x, 1.0])
    assert np.max(np.abs(L.flow_residual(g, Nflow))) < 1e-9 and Nflow[2] + Nflow[4] >= 10 - 1e-9
    assert L.count_function(g, Nflow, Pb) == pytest.approx(res.fun, rel=1e-9)
    flow_only = res.fun
    assert flow_only < D_STAR - 1.0  # the flow equations alone give a far smaller D (the cyclic component no derivation enters)
    ds = []
    for eps in (1e-2, 1e-3, 1e-4, 1e-5):
        ans = count_conditions(base, [Expect(("S", 0)) <= eps, Expect(("A", 0)) + Expect(("B", 0)) >= 10.0])
        ds.append(ans.divergence)
    assert all(ds[i + 1] >= ds[i] - 1e-9 for i in range(3))  # a tighter eps cannot lower the minimum
    assert ds[-1] == pytest.approx(flow_only, abs=2e-3)  # converges to the flow-only value ...
    assert ds[-1] < D_STAR - 1.0  # ... NOT to D(N*) (the face's value): the face is peeled, not approached
