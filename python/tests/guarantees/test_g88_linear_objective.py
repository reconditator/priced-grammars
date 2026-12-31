"""G88 -- a linear objective of the expected uses: the linear program's value, a vertex, and attainment only when anchored.

Guarantee G88 (quoted):

    "A linear objective of the expected uses under the conditions is not a request the program answers with a probability
    law: when a strictly positive flow meets the conditions its supremum over probability laws is a linear
    program's value, attained by one only when an optimal flow is anchored (VI.41)."

Chapter 11: VI.41(a) every law meeting the conditions has `Σ_p lin(p) t_s(p) ≤ val`; when a strictly
positive flow meets the conditions, with equality allowed, the supremum over
laws is `val`, finite or not, approached by share vectors at every charge; (b) when `val < ∞` it is attained on `𝒩` at a
vertex with at most `|V| + k` positive entries; (c) `val` is attained by a law iff some optimal `N ∈ 𝒩` is anchored, that
law the pricing of a closed share vector on its support mask; (d) the witness `S → ⟨A⟩ | a`, `A → b⟨A⟩ | c`
(`tests/witnesses/W_VI_41_d.py`); (e) the classical form (basic feasible solutions). Lean:
`PricedGrammars.Book.ChapterVI.sum_mul_expectedCountsUnder_le_iSup_flow`,
`PricedGrammars.Book.ChapterVI.iSup_expectedCountsUnder_eq_iSup_flow`,
`PricedGrammars.Book.ChapterVI.exists_mem_extremePoints_flow_eq_iSup`,
`PricedGrammars.Book.ChapterVI.exists_law_eq_iSup_flow_iff`,
`PricedGrammars.Book.ChapterVI.witness_linearObjectiveGrammar_optimum_not_law`,
`PricedGrammars.Book.ChapterVI.exists_mem_extremePoints_isMaxOn_card_pos_le`. Public entry:
`scfg.target.linear_objective(grammar, objective, conditions)` (a reading: value, vertex, Slater point, anchored optimum);
an anchored optimum or a strictly positive flow goes back in through `target.from_expected_counts` (G50).

Oracles (independent): my own flow equations and condition values, my own linear programs (HiGHS interior point, not the
module's dual simplex) for the value, my own rank test that the vertex is an extreme point, my own visits and expected
uses of every installed law, my own reach test of anchoring, and on the shapes with at most `SMALL` productions an
exhaustive search over the supports of `𝒩` (one linear program per anchored support) deciding whether an anchored
optimum exists. Checked on every battery shape, at four charges through `charge.resolve` (unit, step, the Diversity
family, a random fixed charge; the charge enters `Expect.total_charge()` conditions and the installed laws), with random
objectives and objectives that reward one cyclic production, under random feasible conditions (a size bound, a use
bound, a visit bound, a charge bound) and with no condition.
NOT CHECKED: (a)'s bound against laws that are not grammar laws (the laws tried are the pricings at random share vectors
and the laws `from_expected_counts` installs; the bound is linear in the expected uses, which every law with finite
expected uses conserves, VI.D3); (d)'s inequalities for laws outside the two-parameter grammar family of the witness.
"""

import itertools
import math

import numpy as np
import oracle as O
import pytest
from scipy.optimize import linprog
from witnesses import W_VI_41_d

import scfg
from scfg import Expect
from scfg import charge as charges
from scfg.target import from_expected_counts
from scfg.target.linear_objective import linear_objective

CHARGES = ("unit", "step", "diversity", "random")
SMALL = 10  # the exhaustive support search runs on shapes with at most this many productions


def charge_spec(name, g, rng):
    return {"unit": scfg.UnitCharge(), "step": None, "diversity": scfg.DiversityCharge(),
            "random": O.random_charge(g, rng, 1e-2, 1e2)}[name]


# ------------------------------------------------------------------------------------------------- my oracles
def flow_mine(g):
    F = np.zeros((len(g.n), len(g.productions)))
    for p in range(len(g.productions)):
        F[g.prod_rule[p], p] += 1.0
        F[:, p] -= g.C[p]
    e = np.zeros(len(g.n))
    e[g.start_index] = 1.0
    return F, e


def uses_mine(g, P):
    e = np.zeros(len(g.n))
    e[g.start_index] = 1.0
    v = np.linalg.solve(np.eye(len(g.n)) - O.mean_matrix(g, P).T, e)
    return v[g.prod_rule] * P


def rows_of(cond, g, gamma):
    """(a, b, sense) of a condition, my own reading of its coefficients."""
    a = np.zeros(len(g.productions))
    for c, sel in cond.expression.terms:
        if sel[0] == "production":
            a[g.production_positions[sel[1]]] += c
        elif sel[0] == "rule":
            a[g.prod_rule == g.rule_index(sel[1])] += c
        elif sel[0] == "size":
            a += c
        else:
            a += c * gamma
    return a, cond.bound, cond.sense


def meets(N, conds, tol=1e-7):
    for a, b, sense in conds:
        v, scale = a @ N, 1.0 + abs(b) + np.abs(a) @ np.abs(N)
        if (sense == "<=" and v > b + tol * scale) or (sense == ">=" and v < b - tol * scale) or (
                sense == "==" and abs(v - b) > tol * scale):
            return False
    return True


def in_polyhedron(g, N, conds, tol=1e-7):
    F, e = flow_mine(g)
    return bool(np.all(-tol <= N) and np.allclose(F @ N, e, atol=tol * (1 + np.abs(N).max())) and meets(N, conds, tol))


def lp_mine(g, lin, conds, zero=None, floor=None, margin_on=None):
    """My own HiGHS interior-point program: max lin·N over 𝒩 (optionally N = 0 on `zero`, lin·N ≥ floor, and the
    common margin τ ≤ 1 of the uses in `margin_on` maximised instead)."""
    F, e = flow_mine(g)
    P = len(g.productions)
    ub = [(a if s == "<=" else -a, b if s == "<=" else -b) for a, b, s in conds if s != "=="]
    eq = [(a, b) for a, b, s in conds if s == "=="]
    extra = 1 if margin_on is not None else 0
    A_ub = [np.append(a, [0.0] * extra) for a, _ in ub]
    b_ub = [b for _, b in ub]
    if floor is not None:
        A_ub.append(np.append(-lin, [0.0] * extra))
        b_ub.append(-floor)
    if margin_on is not None:
        for p in margin_on:
            row = np.zeros(P + 1)
            row[p], row[-1] = -1.0, 1.0
            A_ub.append(row)
            b_ub.append(0.0)
    A_eq = np.vstack([np.hstack([F, np.zeros((len(e), extra))])] + [np.append(a, [0.0] * extra)[None, :] for a, _ in eq])
    b_eq = np.concatenate([e, [b for _, b in eq]])
    cost = np.append(-lin, []) if margin_on is None else np.append(np.zeros(P), -1.0)
    bounds = [(0.0, 0.0) if zero is not None and zero[p] else (0.0, None) for p in range(P)] + [(None, 1.0)] * extra
    return linprog(cost, A_ub=np.array(A_ub) if A_ub else None, b_ub=np.array(b_ub) if b_ub else None,
                   A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs-ipm")


def anchored_mine(g, N, tol):
    used = tol < N
    reach = np.zeros(len(g.n), dtype=bool)
    reach[g.start_index] = True
    changed = True
    while changed:
        changed = False
        for p in np.flatnonzero(used & reach[g.prod_rule]):
            new = (g.C[p] > 0) & ~reach
            if new.any():
                reach |= new
                changed = True
    return bool(np.all(reach[g.prod_rule[used]]))


def exists_anchored_optimum_mine(g, lin, conds, val):
    """Exhaustive: some support S, closed (every referenced rule has a production in S) and reached from the start
    through S, carries a flow of 𝒩 positive exactly on S with value ≥ val − slack."""
    P = len(g.productions)
    floor = val - 1e-9 * (1 + abs(val))
    for size in range(1, P + 1):
        for S in itertools.combinations(range(P), size):
            inS = np.zeros(P, dtype=bool)
            inS[list(S)] = True
            has = np.bincount(g.prod_rule, inS, minlength=len(g.n)) > 0
            if not has[g.start_index] or np.any((g.C[inS] > 0) & ~has[None, :]):
                continue
            if not anchored_mine(g, inS.astype(float), 0.5):
                continue
            found = lp_mine(g, lin, conds, zero=~inS, floor=floor, margin_on=S)
            if found.status == 0 and found.x[-1] > 1e-7:
                return True
    return False


def is_vertex_mine(g, N, conds, tol=1e-7):
    """N is an extreme point of 𝒩 iff the columns of its support in [flow; equalities; tight inequalities] are
    linearly independent."""
    F, _ = flow_mine(g)
    rows = [F] + [a[None, :] for a, b, s in conds if s == "=="]
    rows += [a[None, :] for a, b, s in conds if s != "==" and abs(a @ N - b) <= tol * (1 + abs(b))]
    M = np.vstack(rows)[:, tol * max(1.0, N.max()) < N]
    return np.linalg.matrix_rank(M, tol=1e-9) == M.shape[1]


# ------------------------------------------------------------------------------------------------- cases
def random_law(g, rng, spec):
    return g.price(charge=spec, shares=O.random_shares(g, rng, 1.5))


def stays(g):
    comp = np.full(len(g.n), -1)
    for k, (c, kind) in enumerate(O.components(g)):
        if kind != "acyclic":
            comp[c] = k
    return [p for p in range(len(g.productions))
            if comp[g.prod_rule[p]] >= 0 and np.any(g.C[p][comp == comp[g.prod_rule[p]]] > 0)]


def cases(g, rng, spec, gamma):
    """(objective, conditions, my rows of the conditions): a random objective under random feasible conditions met
    strictly by a strictly positive law's uses; each cyclic production rewarded under a size bound."""
    U0 = uses_mine(g, random_law(g, rng, spec).probabilities.array)
    size0 = U0.sum()
    keys = [q.key for q in g.productions]
    p, R = int(rng.integers(len(keys))), g.rules[int(rng.integers(len(g.n)))]
    conds = [Expect.total_size() <= 1.5 * size0 + 1.0,
             Expect(keys[p]) >= 0.5 * U0[p],
             Expect(R) <= 2.0 * U0[g.prod_rule == g.rule_index(R)].sum() + 0.5,
             Expect.total_charge() <= 2.0 * float(gamma @ U0) + 0.5]
    lin = rng.normal(size=len(keys))
    out = [(Expect(dict(zip(keys, lin))), conds)]
    for q in stays(g)[:3]:
        out.append((Expect(keys[q]), [Expect.total_size() <= 1.5 * size0 + 2.0]))
    return [(obj, cs, [rows_of(c, g, gamma) for c in cs]) for obj, cs in out]


def lin_of(obj, g, gamma):
    return rows_of(scfg.target.Condition(obj, "<=", 0.0), g, gamma)[0]


# ------------------------------------------------------------------------------------------------- (a), (b), (c)
@pytest.mark.parametrize("family", CHARGES)
def test_value_vertex_and_attainment_on_the_battery(grammar, family):
    """VI.41(a): `val` is my own program's value, no law tried meeting the conditions exceeds it, and at the Slater point
    the laws `from_expected_counts((1 − ε)·vertex + ε·N°)` meet the conditions with value within `ε·|lin·(N° − vertex)|` of
    `val`, at two charges; (b): the vertex lies in `𝒩`, attains `val`, is an extreme point (my rank test), and has at most
    `|V| + k` positive entries; (c): when an anchored optimum is reported it lies in `𝒩`, attains `val`, is anchored (my
    reach), and the law it installs has exactly those expected uses; whether one exists agrees with my exhaustive search
    over supports (shapes with at most `SMALL` productions)."""
    g = grammar
    rng = np.random.default_rng([41, len(g.productions), CHARGES.index(family)])
    spec = charge_spec(family, g, rng)
    gamma = np.asarray(charges.resolve(spec, g).values, dtype=float)
    for obj, conds, mine in cases(g, rng, spec, gamma):
        lin = lin_of(obj, g, gamma)
        reading = linear_objective(g, obj, conds, charge=spec)
        own = lp_mine(g, lin, mine)
        assert own.status == 0
        val = -own.fun
        assert reading.value == pytest.approx(val, rel=1e-7, abs=1e-7)
        for _ in range(4):  # (a): the laws tried that meet the conditions never exceed val
            U = uses_mine(g, random_law(g, rng, spec).probabilities.array)
            if meets(U, mine, 0.0):
                assert lin @ U <= val + 1e-7 * (1 + abs(val))
        V = reading.vertex.array
        assert in_polyhedron(g, V, mine)
        assert lin @ V == pytest.approx(val, rel=1e-7, abs=1e-7)
        assert is_vertex_mine(g, V, mine)
        assert reading.positive == np.count_nonzero(1e-8 * max(1.0, V.max()) < V)
        assert reading.positive <= reading.bound == len(g.n) + len(conds)
        assert reading.slater  # the conditions are met strictly by a strictly positive law's uses
        N0 = reading.slater_point.array
        assert np.all(N0 > 0) and in_polyhedron(g, N0, mine)
        for eps in (1e-1, 1e-2, 1e-3):
            N = (1 - eps) * V + eps * N0
            for other in (spec, scfg.UnitCharge()):
                law = from_expected_counts(g, g.production_map(N), charge=other)
                U = uses_mine(g, law.probabilities.array)
                installed = U
                assert installed == pytest.approx(N, rel=1e-6, abs=1e-9)
                assert meets(U, mine)
                assert abs(lin @ U - val) <= eps * abs(lin @ (N0 - V)) + 1e-7 * (1 + abs(val))
        if reading.attained:
            N = reading.anchored.array
            assert in_polyhedron(g, N, mine) and lin @ N == pytest.approx(val, rel=1e-6, abs=1e-6)
            assert anchored_mine(g, N, 1e-8 * max(1.0, N.max()))
            law = from_expected_counts(g, g.production_map(N), charge=spec)
            P = np.zeros(len(g.productions))
            kept = g.restricted(N > 0)[1]  # the positions of the support's productions (the law's skeleton)
            assert len(kept) == len(law.grammar.productions)
            P[kept] = law.probabilities.array
            assert uses_mine(g, P) == pytest.approx(N, rel=1e-6, abs=1e-8)
        else:
            assert reading.circulating  # an optimum of largest support circulates on a rule nobody enters
        if len(g.productions) <= SMALL:
            assert reading.attained == exists_anchored_optimum_mine(g, lin, mine, val)


def test_an_unbounded_objective_and_an_empty_polyhedron(grammar):
    """VI.41(a) at `val = ∞`: with no condition the expected size is unbounded on every shape with a cyclic component
    (`value` is inf, no vertex, nothing attained) and the share vectors `with_expected_size(L)` reach every `L`; on the
    acyclic shape it is the largest derivation size, attained. An empty `𝒩` reads `-inf`."""
    g = grammar
    reading = linear_objective(g, Expect.total_size())
    cyclic = bool(stays(g))
    if cyclic:
        assert reading.value == math.inf and reading.vertex is None and not reading.attained and reading.slater
        base = g.price()
        for L in (10.0, 100.0, 1000.0):
            if base.expected_size() < L:
                law = base.with_expected_size(L).priced
                assert uses_mine(law.grammar, law.probabilities.array).sum() == pytest.approx(L, rel=1e-6)
    else:
        own = lp_mine(g, np.ones(len(g.productions)), [])
        largest = -own.fun
        assert reading.value == pytest.approx(largest) and reading.attained
    empty = linear_objective(g, Expect.total_size(), [Expect.total_size() <= 0.5])
    assert empty.value == -math.inf and empty.vertex is None and not empty.attained


# ------------------------------------------------------------------------------------------------- (d)
@pytest.mark.parametrize("L", [2.5, 4.0, 11.0])
def test_witness_an_optimum_no_law_attains(L):
    """VI.41(d): `val = L − 1`, attained only by the circulation on `A` (every coordinate's max and min over the optimal
    face are the circulation's), which is not anchored: nothing attains, `A` circulates; a Slater point exists. The law
    entering `A` with probability `ε` and leaving at rate `ε/(L − 1)` has value `L − 1 − ε` and expected size `L`; on the
    grammar laws (enter `q`, stay `r`) meeting the size bound, value `≥ L − 1 − ε` forces `q ≤ ε` and
    `t(A → b⟨A⟩) ≥ ((L − 1 − ε)/ε)·q`, and every law that always enters has value at most `L − 2`."""
    W = W_VI_41_d
    g = W.grammar()
    reading = linear_objective(g, W.objective(), W.conditions(L))
    circ = np.zeros(4)
    for k, v in W.circulation(L).items():
        circ[g.production_positions[k]] = v
    assert reading.value == pytest.approx(L - 1, rel=1e-9)
    assert reading.vertex.array == pytest.approx(circ, abs=1e-9)
    mine = [rows_of(c, g, np.ones(4)) for c in W.conditions(L)]
    lin = lin_of(W.objective(), g, np.ones(4))
    for p in range(4):  # the optimal face is the single circulation
        for sign in (1.0, -1.0):
            cost = np.zeros(4)
            cost[p] = sign
            F, e = flow_mine(g)
            found = linprog(cost, A_ub=np.vstack([mine[0][0], -lin]), b_ub=[L, -(L - 1)], A_eq=F, b_eq=e,
                            bounds=[(0, None)] * 4, method="highs-ipm")
            assert found.status == 0 and found.x[p] == pytest.approx(circ[p], abs=1e-7)
    assert reading.slater and not reading.attained and reading.circulating == ("A",)
    for eps in (0.5, 0.1, 0.01):
        law = g.import_probabilities(W.law(L, eps), charge=scfg.UnitCharge())
        U = uses_mine(g, law.probabilities.array)
        assert lin @ U == pytest.approx(L - 1 - eps, rel=1e-9) and U.sum() == pytest.approx(L, rel=1e-9)
    for q in np.linspace(0.02, 1.0, 50):
        for r in np.linspace(0.0, 0.999, 200):
            U = q * np.array([1.0, 0.0, 0.0, 0.0]) + (1 - q) * np.array([0.0, 1.0, 0.0, 0.0])
            U[2], U[3] = q * r / (1 - r), q
            assert uses_mine(g, np.array([q, 1 - q, r, 1 - r])) == pytest.approx(U, rel=1e-9, abs=1e-12)
            if U.sum() > L + 1e-12:
                continue
            assert lin @ U <= L - 1 + 1e-12
            if q == 1.0:
                assert lin @ U <= L - 2 + 1e-9
            for eps in (0.5, 0.1, 0.02):
                if lin @ U >= L - 1 - eps:
                    assert q <= eps + 1e-12 and U[2] >= (L - 1 - eps) / eps * q - 1e-9


@pytest.mark.parametrize("L", [3.0, 4.0, 11.0])
@pytest.mark.parametrize("as_equality", [True, False])
def test_conditions_met_only_with_equality_still_approach_the_value(L, as_equality):
    """VI.41(a) asks a strictly positive flow that MEETS the conditions, with equality allowed. On the witness of (d) at
    an expected size of exactly `L` (one `==`, or `<=` beside `>=`) no flow meets both strictly, so the reading has
    no Slater point; the laws entering `A` with probability `ε` meet the condition and have value `L − 1 − ε`, so the
    supremum is `val = L − 1`, and no law attains it."""
    W = W_VI_41_d
    g = W.grammar()
    size = Expect.total_size()
    reading = linear_objective(g, W.objective(), [size == L] if as_equality else [size <= L, size >= L])
    assert reading.value == pytest.approx(L - 1, rel=1e-9)
    assert not reading.slater and reading.slater_point is None and not reading.attained
    lin = lin_of(W.objective(), g, np.ones(4))
    rows = W.law(L, 0.5)
    inside = uses_mine(g, np.array([rows[rule][i] for rule, i in g.production_positions]))
    assert np.all(inside > 0) and inside.sum() == pytest.approx(L, rel=1e-9)
    for eps in (0.5, 0.1, 1e-2, 1e-4):
        N = (1 - eps) * reading.vertex.array + eps * inside
        law = from_expected_counts(g, g.production_map(N), charge=scfg.UnitCharge())
        U = uses_mine(g, law.probabilities.array)
        assert np.all(law.probabilities.array > 0) and U.sum() == pytest.approx(L, rel=1e-7)
        assert L - 1 - eps <= lin @ U < L - 1


@pytest.mark.parametrize("L", [3.0, 5.0])
def test_degenerate_optima_the_vertex_may_circulate_while_an_anchored_optimum_exists(L):
    """VI.41(c) reads SOME optimum: on the witness grammar the objectives `t(S → a)`, `0` and `t(A → b⟨A⟩) + t(S → ⟨A⟩)` at
    expected size at most `L` have optimal faces holding both the circulation on `A` (value `L − 1` for the last: `N(A → b⟨A⟩)
    = L − 1`) and anchored flows (`N(S → ⟨A⟩) = 1`, `N(A → b⟨A⟩) = L − 2`, `N(A → c) = 1`): an anchored optimum is found, as my
    exhaustive search says, whichever vertex the linear program lands on (for the last objective HiGHS's vertex is the
    circulation, which no law has)."""
    W = W_VI_41_d
    g = W.grammar()
    for obj in (Expect(("S", 1)), 0.0 * Expect(("S", 1)), Expect(("A", 0)) + Expect(("S", 0))):
        reading = linear_objective(g, obj, W.conditions(L))
        assert reading.attained
        N = reading.anchored.array
        assert anchored_mine(g, N, 1e-9) and lin_of(obj, g, np.ones(4)) @ N == pytest.approx(reading.value, abs=1e-9)
        assert exists_anchored_optimum_mine(g, lin_of(obj, g, np.ones(4)),
                                            [rows_of(c, g, np.ones(4)) for c in W.conditions(L)], reading.value)


# ------------------------------------------------------------------------------------------------- (e)
@pytest.mark.parametrize("seed", range(20))
def test_the_classical_form_basic_feasible_solutions(seed):
    """VI.41(e): a linear objective bounded above on a nonempty polyhedron `{x ≥ 0, A x = b, C x ≤ c}` (`e` equalities, `k`
    inequalities) attains its supremum at a vertex with at most `e + k` positive entries: HiGHS's dual simplex vertex has
    the interior-point value, is an extreme point (rank test) and has at most `e + k` positive entries (the statement on
    random polyhedra: no code of the package runs)."""
    rng = np.random.default_rng([seed, 4105])
    n, e, k = int(rng.integers(4, 12)), int(rng.integers(1, 4)), int(rng.integers(1, 4))
    x0 = rng.uniform(0, 1, n) * (rng.uniform(size=n) < 0.7)
    A = rng.normal(size=(e, n))
    C = np.vstack([rng.normal(size=(k - 1, n)), np.ones((1, n))])  # the last row bounds the polyhedron
    b, c = A @ x0, C @ x0 + rng.uniform(0, 1, k)
    w = rng.normal(size=n)
    vertex = linprog(-w, A_ub=C, b_ub=c, A_eq=A, b_eq=b, bounds=[(0, None)] * n, method="highs-ds")
    interior = linprog(-w, A_ub=C, b_ub=c, A_eq=A, b_eq=b, bounds=[(0, None)] * n, method="highs-ipm")
    assert vertex.status == 0 and -vertex.fun == pytest.approx(-interior.fun, rel=1e-7, abs=1e-8)
    x = vertex.x
    tight = np.abs(C @ x - c) <= 1e-9
    support = x > 1e-9
    M = np.vstack([A, C[tight]])[:, support]
    assert np.linalg.matrix_rank(M, tol=1e-9) == support.sum()
    assert support.sum() <= e + k
