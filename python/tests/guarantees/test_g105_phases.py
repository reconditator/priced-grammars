"""G105 -- the phase of a law: when a strictly positive law finishes, criticality by linear feasibility, and the
exact-size conditionals of every law.

Guarantee G105 (quoted):

    "Laws beyond the safe set are read and never installed (only a law of the safe set enters a
    grammar): a strictly positive proper law on a productive skeleton whose rules the start all reaches finishes almost surely exactly when its spectral radius is at
    most one, only branching components can be critical or supercritical, criticality is decided by linear feasibility,
    and the exact-size conditionals of every law are a safe law's (I.42, I.45, I.46). On a productive skeleton with a
    branching cyclic component reachable from the start, a probability law on row assignments that charges the proper
    strictly positive rows of every open set containing one charges such rows under which a derivation from the start may
    never finish (I.42(g))."

Chapter 3: I.42(a)–(g), I.45(a)–(b), I.46(a)–(b). Lean: `PricedGrammars.Book.ChapterI.extinctionVector_pos_of_productive`,
`PricedGrammars.Book.ChapterI.finishing_criterion`, `PricedGrammars.Book.ChapterI.componentRadius_lt_one_of_isLinearComponent`,
`PricedGrammars.Book.ChapterI.realRadius_lt_one_of_forall_not_isBranchingComponent`,
`PricedGrammars.Book.ChapterI.exists_critical_and_supercritical_of_isBranchingComponent`,
`PricedGrammars.Book.ChapterI.witness_unreachedRuleGrammar_extinctionVector_realRadius`,
`PricedGrammars.Book.ChapterI.leastSolution_eq_one_iff_realRadius_le_one`, `PricedGrammars.Book.ChapterI.treeSystem_at_law`,
`PricedGrammars.Book.ChapterI.finishing_criterion_support`,
`PricedGrammars.Book.ChapterI.componentRadius_le_one_iff_subinvariantFeasible`,
`PricedGrammars.Book.ChapterI.derivMoment_rowsLaw_eq_meanMatrix_pow`,
`PricedGrammars.Book.ChapterI.withinSize_conditional_sizeTiltRows_and_extinctionDualRows`,
`PricedGrammars.Book.ChapterI.sizeConditional_mul_pow`. Public entry: `scfg.phases.phase`, `scfg.phases.criticality`,
`scfg.phases.generation_means`.

Oracles (independent of the package's solvers): the spectral radius by `numpy.linalg.eigvals` of my own mean matrix
(`oracle.mean_matrix`, `oracle.rho`); the components and their kinds by my own closure (`oracle.components`); the
least solution by my own plain Kleene iteration of `q ↦ T_Q(q)` from zero; the generations by my own simulation of
the branching process (`simulate` below, multinomial draws per individual: a finite sample, so a Monte Carlo check is
within 5 standard errors); every derivation of each size by enumeration (`moracle.all_derivations`). Laws are drawn
on every battery shape (rows Dirichlet), and critical and supercritical ones are made from them by tilting each row
towards its productions with more references (`tilted`) and bisecting the tilt to `ρ = 1` (`critical_law`). The
phase reads no charge; I.42(b)'s safe side is checked against IMPORT at the step, unit and Diversity charges.
"""

from __future__ import annotations

import math
from fractions import Fraction

import moracle as X
import numpy as np
import oracle as O
import pytest

import scfg
from scfg import charge as charges
from scfg import finishing, phases, size_tilted
from scfg.errors import Refused

# ---------------------------------------------------------------------------------------------- the laws


def positive_law(g, rng, sharp=1.0) -> np.ndarray:
    """A strictly positive proper law: every row Dirichlet(sharp), floored away from zero."""
    P = np.empty(len(g.productions))
    for r in range(len(g.n)):
        idx = np.flatnonzero(g.prod_rule == r)
        P[idx] = rng.dirichlet(np.full(len(idx), sharp))
    P = np.maximum(P, 1e-3)
    return P / np.bincount(g.prod_rule, P)[g.prod_rule]


def tilted(g, Q0, t) -> np.ndarray:
    """`Q_t(p|R) ∝ Q0(p|R) e^{t·Σ_S c_p(S)}`: each row moved towards its productions with more references."""
    w = Q0 * np.exp(t * g.C.sum(axis=1))
    return w / np.bincount(g.prod_rule, w)[g.prod_rule]


def radius(g, Q) -> float:
    return O.rho(O.mean_matrix(g, Q))


def has_branching(g) -> bool:
    return any(kind == "branching" for _, kind in O.components(g))


def irreducible(g) -> bool:
    comps = O.components(g)
    return len(comps) == 1 and comps[0][1] != "acyclic"


def law_at_radius(g, seed, target) -> np.ndarray:
    """A strictly positive proper law with `ρ(M_Q) = target` (to rounding), by bisection of the tilt; skips a shape
    whose tilts do not reach the target (no branching cyclic component)."""
    Q0 = positive_law(g, np.random.default_rng([seed, len(g.productions)]))
    lo, hi = -40.0, 40.0
    if not radius(g, tilted(g, Q0, lo)) < target < radius(g, tilted(g, Q0, hi)):
        pytest.skip("the tilts of this shape do not reach the radius")
    for _ in range(200):
        mid = 0.5 * (lo + hi)
        lo, hi = (mid, hi) if radius(g, tilted(g, Q0, mid)) < target else (lo, mid)
    return tilted(g, Q0, 0.5 * (lo + hi))


def critical_law(g, seed=0) -> np.ndarray:
    return law_at_radius(g, seed, 1.0)


def supercritical_law(g, seed=0, target=1.3) -> np.ndarray:
    """A supercritical law at `ρ = target`, or halfway from one to the most the tilts reach when that is less."""
    top = radius(g, tilted(g, positive_law(g, np.random.default_rng([seed, len(g.productions)])), 40.0))
    return law_at_radius(g, seed, min(target, 0.5 * (1 + top)))


def oracle_phase(g, Q, tol=1e-9) -> str:
    r = radius(g, Q)
    return "subcritical" if r < 1 - tol else ("critical" if r <= 1 + tol else "supercritical")


def exact_phase(g, Q) -> str:
    """The phase of the doubles `Q`, each row over its own sum, in fractions, my own: on a cyclic component `ρ < 1` iff
    `(I − B) z = 𝟙` has a strictly positive solution, `ρ = 1` iff `B z = z` has one."""
    rows = [Fraction(float(q)) for q in Q]
    total = [sum(q for q, r in zip(rows, g.prod_rule) if r == R) for R in range(len(g.n))]
    worst = 0
    for comp, kind in O.components(g):
        if kind == "acyclic":
            continue
        comp = list(comp)
        A = [[Fraction(int(R == S)) - sum(q / total[R] * int(g.C[p, S]) for p, q in enumerate(rows) if g.prod_rule[p] == R)
              for S in comp] + [Fraction(1)] for R in comp]
        n, free = len(comp), None
        for k in range(n):
            at = next((i for i in range(k, n) if A[i][k] != 0), None)
            if at is None:
                free = k
                break
            A[k], A[at] = A[at], A[k]
            A[k] = [a / A[k][k] for a in A[k]]
            A = [row if i == k else [a - row[k] * b for a, b in zip(row, A[k])] for i, row in enumerate(A)]
        if free is None:
            worst = max(worst, 0 if all(row[n] > 0 for row in A) else 2)
        else:  # irreducible: a singular I − B loses its last column alone
            worst = max(worst, 1 if free == n - 1 and all(-row[free] > 0 for row in A[:free]) else 2)
    return ("subcritical", "critical", "supercritical")[worst]


def tree_step(g, Q, y):
    """`T_Q(y)_R = Σ_p Q(p|R) Π_S y_S^{c_p(S)}`, my own."""
    return np.bincount(g.prod_rule, Q * np.prod(y[None, :] ** g.C, axis=1), minlength=len(g.n))


def kleene(g, Q, steps=200_000, tol=1e-15):
    """The least solution of `q = T_Q(q)` by the plain iteration from zero (slow at a critical law: `1 − q_k ≈ 2/(Bk)`)."""
    y = np.zeros(len(g.n))
    for _ in range(steps):
        with np.errstate(over="ignore", invalid="ignore"):  # rows above a law's may diverge: the caller checks
            z = tree_step(g, Q, y)
            if np.max(np.abs(z - y)) < tol:
                return z
        y = z
    return y


def simulate(g, Q, rule, generations, rng, cap=None):
    """One run of the branching process of `Q` (I.D27) from one `rule`-individual: the generation vectors
    `Z_0, …, Z_generations` (stopped early, the rest zero, at extinction; with `cap`, stopped when a generation
    exceeds `cap` individuals, the rest marked -1)."""
    nR = len(g.n)
    rows = [np.flatnonzero(g.prod_rule == r) for r in range(nR)]
    Z = np.zeros(nR, dtype=np.int64)
    Z[rule] = 1
    out = [Z.copy()]
    for _ in range(generations):
        nxt = np.zeros(nR, dtype=np.int64)
        for S in np.flatnonzero(Z):
            counts = rng.multinomial(Z[S], Q[rows[S]])
            nxt += (counts[:, None] * g.C[rows[S]]).sum(axis=0).astype(np.int64)
        Z = nxt
        if cap is not None and Z.sum() > cap:
            out.extend([np.full(nR, -1)] * (generations + 1 - len(out)))
            break
        out.append(Z.copy())
    return np.array(out)


def laws_in_every_phase(g, seed=0):
    """A safe law on every shape; on a shape with a branching cyclic component also a critical and a supercritical one."""
    rng = np.random.default_rng([seed, 105])
    out = [("subcritical", O.random_subcritical_law(g, rng))]
    if has_branching(g):
        out += [("critical", critical_law(g, seed)), ("supercritical", supercritical_law(g, seed))]
    return [(name, Q) for name, Q in out if Q is not None]


# ---------------------------------------------------------------------------------------------- I.42


def test_I42_a_every_rule_can_finish(grammar):
    """I.42(a): `q_R > 0` at every rule, in every phase; `q` is my own Kleene iteration's limit (to 1e-9 where it
    converges geometrically, safe and supercritical)."""
    for name, Q in laws_in_every_phase(grammar):
        report = phases.phase(grammar, Q)
        assert report.productive and np.all(report.finishing > 0)
        assert np.all(report.finishing >= kleene(grammar, Q, steps=len(grammar.n) + 1) * (1 - 1e-12))
        if name != "critical":
            assert np.allclose(report.finishing, kleene(grammar, Q), atol=1e-9)


@pytest.mark.parametrize("family", ["step", "unit", "diversity"])
def test_I42_b_the_criterion(grammar, family):
    """I.42(b): `q_s = 1` iff `q ≡ 1` iff `ρ(M_Q) ≤ 1`; the expected size is finite iff `ρ(M_Q) < 1`; so `Q` is safe
    iff `ρ < 1` (IMPORT reads it at the charge, through `charge.resolve`), critical iff it finishes with probability
    one at infinite expected size (the partial sums of `Σ_k (M^k 𝟙)_s` grow at least linearly), supercritical iff
    `q_s < 1`. A law bisected to `ρ = 1` is, once stored, on either side of it by a rounding: the verdict is the one of
    its doubles."""
    spec = {"step": None, "unit": scfg.UnitCharge(), "diversity": scfg.DiversityCharge()}[family]
    gamma = charges.resolve(spec, grammar).values
    s = grammar.start_index
    for name, Q in laws_in_every_phase(grammar, seed=1):
        report = phases.phase(grammar, Q)
        exact = exact_phase(grammar, Q)
        assert name == oracle_phase(grammar, Q) and (exact == name or name == "critical")
        assert report.phase == exact and report.certified
        assert report.finishes_with_probability_one is (exact != "supercritical")
        assert report.expected_size_finite is (exact == "subcritical")
        q = report.finishing
        if name == "supercritical":
            assert q[s] < 1 - 1e-6  # so `q ≡ 1` fails too
        else:
            assert np.all(q > 1 - (1e-6 if name == "critical" else 1e-12))
        M = O.mean_matrix(grammar, Q)
        sums, term = [], np.ones(len(grammar.n))
        for _ in range(4000 if name != "supercritical" else 200):
            sums.append(term[s])
            term = M @ term
        partial = np.cumsum(sums)
        if name == "subcritical":
            assert partial[-1] == pytest.approx(np.linalg.solve(np.eye(len(grammar.n)) - M, np.ones(len(grammar.n)))[s])
            p = grammar.import_probabilities(Q, charge=gamma)
            assert np.allclose(p.probabilities.array, Q, atol=1e-10)
        else:
            assert partial[-1] >= 0.5 * len(sums) * min(1.0, partial[0])  # at least linear growth: no finite size
            with pytest.raises(Refused):
                grammar.import_probabilities(Q, charge=gamma)


def test_I42_c_by_shape(grammar):
    """I.42(c): every linear cyclic component has `ρ(M_Q|_C) < 1`, at laws loaded as far as the tilt goes towards its
    stays; with no branching cyclic component every strictly positive proper law is safe; with one reachable from the
    start some law is critical and some supercritical (made by bisection, read critical by I.45(a)'s linear programs, and
    supercritical)."""
    rng = np.random.default_rng(42)
    kinds = {tuple(c): k for c, k in O.components(grammar)}
    for t in (0.0, 5.0, 20.0):
        Q = tilted(grammar, positive_law(grammar, rng, 0.3), t)
        report = phases.phase(grammar, Q)
        for comp in report.components:
            rules = tuple(sorted(grammar.rule_index(r) for r in comp.rules))
            assert comp.kind == kinds[rules]
            if comp.kind == "linear":
                assert comp.spectral_radius < 1 and comp.phase == "subcritical"
        if not has_branching(grammar):
            assert report.phase == "subcritical" and radius(grammar, Q) < 1
    if has_branching(grammar):
        assert max(c.spectral_radius for c in phases.criticality(grammar, critical_law(grammar))) == pytest.approx(1.0)
        assert "critical" in {c.phase for c in phases.criticality(grammar, critical_law(grammar))}
        assert phases.phase(grammar, supercritical_law(grammar, 0, 1.05)).phase == "supercritical"
        assert all(c.kind == "branching" for c in phases.criticality(grammar, critical_law(grammar))
                   if c.phase != "subcritical")


def test_I42_d_every_rule_reached_is_needed():
    """I.42(d), W-I.42(d): `q_s = 1` while `ρ(M_Q) = 1.2` on every rule — the radius is carried by a rule the start does
    not reach, and the phase reads the preconditioned support (subcritical there)."""
    from witnesses import W_I_42_d as W

    g = W.grammar()
    report = phases.phase(g, W.LAW)
    assert report.whole_radius == pytest.approx(1.2) and radius(g, W.LAW) == pytest.approx(1.2)
    assert report.finishing[g.start_index] == 1.0 and report.finishing[g.rule_index("B")] == pytest.approx(2 / 3)
    assert report.phase == "subcritical" and report.unreached == ("B",) and report.finishes_with_probability_one


def test_I42_e_the_classical_form(grammar):
    """I.42(e): the tree system at `Q` is a probabilistic monotone polynomial system (`T_Q(𝟙) = 𝟙`) with least solution
    `q` (my Kleene iteration against the package's finishing) and mean matrix `M_Q` (my central finite difference of
    `T_Q` at `𝟙`); least solution `𝟙` iff spectral radius at most one. W-I.42(e): with a final component the least
    solution is `0` at `ρ = 1`."""
    for name, Q in laws_in_every_phase(grammar, seed=2):
        assert np.allclose(tree_step(grammar, Q, np.ones(len(grammar.n))), 1.0)
        h = 1e-6
        J = np.array([(tree_step(grammar, Q, 1 + h * e) - tree_step(grammar, Q, 1 - h * e)) / (2 * h)
                      for e in np.eye(len(grammar.n))]).T
        assert np.allclose(J, phases.generation_means(grammar, Q, 1) if name != "supercritical"
                           else O.mean_matrix(grammar, Q), atol=1e-6)
        least_one = bool(np.all(phases.phase(grammar, Q).finishing > 1 - 1e-6))
        assert least_one == (radius(grammar, Q) <= 1 + 1e-9)
    from witnesses import W_I_42_e as W

    g = W.grammar()
    report = phases.phase(g, W.LAW)
    assert radius(g, W.LAW) == 1.0 and report.finishing[0] == 0.0 and kleene(g, W.LAW)[0] == 0.0
    assert not report.productive and not report.finishes_with_probability_one


def test_I42_f_a_law_with_zeros(grammar):
    """I.42(f): a proper law with zero entries is read on its preconditioned support: the phase, `q`, the unreached
    rules and the spectral radius are those of the law restricted to the support (`Grammar.restricted`, an independent
    reading; random zeros, and for each rule a law that never references it)."""
    rng = np.random.default_rng(7)
    done = 0
    for _ in range(40):
        Q = positive_law(grammar, rng)
        drop = rng.random(len(Q)) < 0.3
        drop &= np.bincount(grammar.prod_rule, ~drop, minlength=len(grammar.n))[grammar.prod_rule] > 0
        Q = np.where(drop, 0.0, Q)
        Q = Q / np.bincount(grammar.prod_rule, Q)[grammar.prod_rule]
        try:
            G, kept = grammar.restricted(Q > 0)
        except scfg.errors.GrammarError:
            continue  # the support is not productive: (f) reads only a productive one
        report = phases.phase(grammar, Q)
        on_support = phases.phase(G, Q[kept])
        assert report.phase == on_support.phase
        for i, name in enumerate(G.rules):
            assert report.finishing[grammar.rule_index(name)] == pytest.approx(on_support.finishing[i], abs=1e-12)
        assert set(report.unreached) == set(grammar.rules) - set(G.rules)
        done += 1
    assert done > 0
    for R in range(len(grammar.n)):  # a law that never references `R`: `R` leaves the preconditioned support
        refs = grammar.C[:, R] > 0
        Q = np.where(refs, 0.0, positive_law(grammar, rng))
        if grammar.start_index == R or np.any(np.bincount(grammar.prod_rule, Q, minlength=len(grammar.n)) == 0):
            continue
        Q = Q / np.bincount(grammar.prod_rule, Q)[grammar.prod_rule]
        try:
            G, kept = grammar.restricted(Q > 0)
        except scfg.errors.GrammarError:
            continue
        report = phases.phase(grammar, Q)
        assert grammar.rules[R] in report.unreached and set(report.unreached) == set(grammar.rules) - set(G.rules)
        assert report.spectral_radius == pytest.approx(radius(G, Q[kept]), abs=1e-12)
        assert report.phase == phases.phase(G, Q[kept]).phase


def test_I42_g_a_law_on_rows(grammar):
    """I.42(g): with a branching cyclic component reachable from the start, a law on row assignments that charges every
    open set around a proper strictly positive row (here: uniform on the cube of half-width `ε` around a critical law,
    for `ε` down to 1e-3) charges rows with `q_s < 1`; the open-set clause is needed (the point mass at the critical law
    gives them mass zero: `q_s = 1`); and without a branching component no row has `q_s < 1`."""
    rng = np.random.default_rng(9)
    s = grammar.start_index
    if not has_branching(grammar):
        for _ in range(50):
            assert finishing.failure_probabilities(grammar, tilted(grammar, positive_law(grammar, rng, 0.3), 30.0))[s] == 0
        return
    Qc = critical_law(grammar)
    assert phases.phase(grammar, Qc).finishes_with_probability_one
    for eps in (1e-1, 1e-2, 1e-3):
        hits = 0
        for _ in range(25):
            Q = np.clip(Qc + rng.uniform(-eps, eps, len(Qc)) * Qc, 1e-12, None)
            Q = Q / np.bincount(grammar.prod_rule, Q)[grammar.prod_rule]
            hits += bool(finishing.failure_probabilities(grammar, Q)[s] > 0)
        assert hits > 0


# ---------------------------------------------------------------------------------------------- I.45


def test_I45_a_criticality_by_linear_programs(grammar):
    """I.45(a): at every cyclic component `ρ(M_Q|_C) ≤ 1` iff `{y ≥ 𝟙, M y ≤ y}` is feasible and `ρ < 1` iff
    `{y ≥ 0, y − M y ≥ 𝟙}` is feasible, critical iff the first and not the second (against my eigenvalues of the
    block); `ρ(M_Q)` is the largest block radius, `0` with no cyclic component."""
    for name, Q in laws_in_every_phase(grammar, seed=3):
        M = O.mean_matrix(grammar, Q)
        comps = phases.criticality(grammar, Q)
        cyclic = [c for c, k in O.components(grammar) if k != "acyclic"]
        assert len(comps) == len(cyclic)
        block = []
        for comp in comps:
            idx = [grammar.rule_index(r) for r in comp.rules]
            r = O.rho(M[np.ix_(idx, idx)])
            block.append(r)
            assert comp.subinvariant == (r <= 1 + 1e-9) and comp.gap == (r < 1 - 1e-9)
            assert comp.phase == ("critical" if comp.subinvariant and not comp.gap else
                                  "subcritical" if comp.gap else "supercritical")
        assert radius(grammar, Q) == pytest.approx(max(block, default=0.0), abs=1e-12)
        assert phases.phase(grammar, Q).phase == exact_phase(grammar, Q)
    if not any(k != "acyclic" for _, k in O.components(grammar)):
        assert phases.phase(grammar, positive_law(grammar, np.random.default_rng(1))).spectral_radius == 0.0


def test_I45_b_generation_sizes(grammar):
    """I.45(b): at `ρ ≤ 1` the expected number of `S`-nodes at depth `k` below an `R`-node is `(M_Q^k)(R, S)` (the mean of
    2000 simulated runs of the branching process within 5 SE, `k ≤ 3`, at a safe and a critical law); Gelfand's
    formula as a rate, `|ln‖M^k‖/k − ln ρ| ≤ 4 (1 + ln k)/k` (sum-of-entries norm); refused at a supercritical law."""
    rng = np.random.default_rng(45)
    for name, Q in laws_in_every_phase(grammar, seed=4):
        if name == "supercritical":
            with pytest.raises(Refused):
                phases.generation_means(grammar, Q, 2)
            continue
        R = grammar.start_index
        runs = np.array([simulate(grammar, Q, R, 3, rng) for _ in range(2000)])
        for k in range(4):
            Mk = phases.generation_means(grammar, Q, k)
            se = runs[:, k].std(axis=0, ddof=1) / math.sqrt(len(runs))
            assert np.all(np.abs(runs[:, k].mean(axis=0) - Mk[R]) <= 5 * np.maximum(se, np.sqrt(Mk[R] / len(runs))))
        r = radius(grammar, Q)
        if r == 0:
            assert not phases.generation_means(grammar, Q, len(grammar.n)).any()
            continue
        for k in (50, 400, 3000):
            total = phases.generation_means(grammar, Q, k).sum()
            if total > 0:  # a small radius underflows at a large k
                assert abs(math.log(total) / k - math.log(r)) <= 4 * (1 + math.log(k)) / k


# ---------------------------------------------------------------------------------------------- I.46


def test_I46_a_the_exact_size_conditionals_are_a_safe_laws(grammar):
    """I.46(a): at every phase, the law of a derivation given that it finishes with size `n` (every derivation of size
    `n ≤ 7` enumerated, weighted by `Q`) equals the conditional of the safe size tilt `ℙ^Q_x` at `x = x_Q/2` and
    `x = 0.95 x_Q`, and — at a supercritical law — of `Q_fin`."""
    for name, Q in laws_in_every_phase(grammar, seed=5):
        counts, sizes = X.all_derivations(grammar, grammar.start_index, 7, limit=60_000)
        support = size_tilted.live_support(grammar, Q)
        xq = size_tilted.radius_bracket(support).lo
        xs = (0.5 * xq, 0.95 * xq) if math.isfinite(xq) else (0.5, 3.0)  # finitely many derivations: every x > 0
        laws = [size_tilted.tilted_rows(support, x) for x in xs]
        laws = [np.zeros(len(Q)) + _onto(len(Q), support.kept, L) for L in laws]
        if name == "supercritical":
            laws.append(finishing.conditioned_law(grammar, Q, finishing.failure_probabilities(grammar, Q)))
        with np.errstate(divide="ignore"):
            logs = [counts @ np.log(L) for L in [Q, *laws]]
        for n in np.unique(sizes):
            at = sizes == n
            base = _normalised(logs[0][at])
            for other in logs[1:]:
                assert np.allclose(_normalised(other[at]), base, rtol=1e-9, atol=1e-14)


def _onto(size, kept, values):
    out = np.zeros(size)
    out[kept] = values
    return out


def _normalised(log_mass):
    w = np.exp(log_mass - np.max(log_mass))
    return w / w.sum()


def test_I46_b_the_classical_form():
    """I.46(b): every exponential tilt `c x^{a_i} w_i` of a weighted class has the conditional laws given the size of
    `w` (random classes, sizes, `x`, `c`; the Boltzmann case and a negative `x`). A check of the statement on classes
    that are not a grammar's: no code of the package runs."""
    rng = np.random.default_rng(46)
    for _ in range(20):
        w, a = rng.random(40), rng.integers(0, 6, 40)
        for x, c in ((rng.uniform(0.1, 3), rng.uniform(0.1, 9)), (-0.7, 2.0)):
            tilt = c * x**a * w
            for n in np.unique(a):
                at = a == n
                assert np.allclose(tilt[at] / tilt[at].sum(), w[at] / w[at].sum())
