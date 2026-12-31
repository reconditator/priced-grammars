"""G39 -- a supercritical environment seen through its finished derivations.

Guarantee G39 (quoted):

    "At a supercritical environment observed by complete parses — a strictly positive proper law under which a
    derivation from the start finishes with probability strictly between zero and one — the records are independent
    draws of its law conditioned on finishing, itself strictly positive (VI.39). Where that law is subcritical (always
    at an irreducible environment, I.50) it is the pricing at the conditioned import's share vector at every charge,
    and the plug-in's shares converge to that share vector almost surely. Where it keeps a critical component no share
    vector prices it, and almost surely the plug-in's output converges row by row to its rows; its shares converge at
    every rule that reaches no critical component, to the chart's read-off there, at the rules of a critical
    component, to the share vector of its size-biased production law, and at every rule with exactly one maximal
    critical component, to VI.38(b)(ii)'s limit read at that law; every limit point of the shares is a closed share
    vector. At a rule with two or more maximal critical components the limit along safe laws can depend on the
    path, and the plug-in's shares need not converge: on one grammar they almost surely come arbitrarily near both
    ends of their range, again and again (stated witnesses)."

Chapter 10: VI.39(a) the records are draws of `Q_fin`, strictly positive; (b) a subcritical `Q_fin` is the pricing at
`χ_γ^{-1}(Q_fin)` at every charge and the plug-in and the pooled estimator converge to it; (c) a `Q_fin` that keeps a
critical component is priced by no share vector, the plug-in's output tends to its rows, its shares to the read-off,
`m^sb_C` and the wall share by rule, every limit point closed; the path witness. Lean:
`PricedGrammars.Book.ChapterVI.finished_records`, `PricedGrammars.Book.ChapterVI.finished_records_import`,
`PricedGrammars.Book.ChapterVI.drawnChart_ne_of_componentRadius_eq_one`,
`PricedGrammars.Book.ChapterVI.plugIn_finished_records_limits`,
`PricedGrammars.Book.ChapterVI.witness_pathDependentWallGrammar_path_dependent_limits`. Public entries (no new
function: the readings ship): `finishing.failure_probabilities` and `finishing.conditioned_law` (the records' law,
read), IMPORT (`Grammar.import_probabilities`), the plug-in and the pooled estimator (`estimation.PlugIn`,
`estimation.Pooled`; the plug-in's arithmetic `estimation.count_system`, `estimation.share_map` on corpus counts), the
chart's read-off (`chart.read_off`), the size-biased and the wall shares (`dial.size_biased_shares`,
`dial.wall_shares`).

Oracles (independent): `q` by my own Kleene iteration of `T_Q` from zero; `Q_fin(p|R) = Q(p|R) Π_S q_S^{c_p(S)}/q_R`
from my `q`; my own mean matrices, eigenvectors, components (`oracle.components`) and reachability; every derivation
up to size 6 by enumeration (`moracle.all_derivations`); the records by my own sampler of the COMPLETE-PARSE PROTOCOL
(`simulate`: the environment `Q^env` run generation by generation, one multinomial per rule and generation across all
runs, a run kept when it finishes; a run passing `CAP` nodes is discarded as unfinished, which drops finished
derivations of more than `CAP` nodes: a protocol approximation, at most a few in a thousand at a critical component);
the limits of (c) by my own formulas (read-off by my own solve on the rules below, `m^sb_C` from my Perron vector, the
wall direction by my own solve of `y = M_Q y` above `C`). Laws: strictly positive rows (Dirichlet, floored), tilted
towards the productions with more references and bisected to the spectral radius wanted (as `test_g105_phases`), on
every battery shape with a branching cyclic component (a shape without one has no supercritical or critical law:
skipped, by I.42(c)), at four charges through `charge.resolve`: the step charge, the unit charge, the Diversity
family (the cut arm: reach and components are read on the cut skeleton) and a random fixed charge.

The book's case of (c) (`q_s < 1` with a critical component kept) needs a branching component above another, which no
battery shape has: it runs on the stacked grammar of `W_VI_39_c` (beside the battery). On the battery (c) runs at
CRITICAL laws, where `q_s = 1` and the records are draws of `Q` itself: the wider reading the Lean library
states. The almost-sure limits are checked by their finite form: at 4000 records the estimate is within a stated
distance of the limit and closer than at 250 records. NOT CHECKED: the shares at a rule with two maximal critical components
(the limit along safe laws can depend on the path, and the plug-in's shares almost surely have upper limit 3 and lower
limit 0 on a witness, VI.39(c), which a finite run does not show); that at another charge
the witness's limits move (not in the Lean statement); VI.6 and VI.7 at `m_true` (their own
files, G40 and G41, test them under the data model, which (b) establishes here); the pooled estimator under (c) (the
Lean statement is about the plug-in only).
"""

from __future__ import annotations

import itertools
import math

import moracle as X
import numpy as np
import oracle as O
import pytest
from witnesses import W_VI_39_c

import scfg
from scfg import charge, chart, dial, finishing
from scfg.errors import Refused
from scfg.estimation import Corpus, PlugIn, Pooled, count_system, counts, share_map

FAMILIES = ("step", "unit", "diversity", "fixed")
CAP = 10**7
SMALL, LARGE = 250, 4000


# ---------------------------------------------------------------------------------------------- the laws
def positive_law(g, rng):
    P = np.empty(len(g.productions))
    for r in range(len(g.n)):
        idx = np.flatnonzero(g.prod_rule == r)
        P[idx] = rng.dirichlet(np.ones(len(idx)))
    P = np.maximum(P, 1e-2)
    return P / np.bincount(g.prod_rule, P)[g.prod_rule]


def tilted(g, Q0, t):
    w = Q0 * np.exp(t * g.C.sum(axis=1))
    return w / np.bincount(g.prod_rule, w)[g.prod_rule]


def radius(g, Q):
    return O.rho(O.mean_matrix(g, Q))


def law_at(g, target, seed=0):
    """A strictly positive proper law with `ρ(M_Q) = target` (above one: at most halfway to the most the tilts reach); skips a shape with no branching cyclic component (the only
    shapes whose laws cannot reach the target: asserted)."""
    if not any(kind == "branching" for _, kind in O.components(g)):
        pytest.skip("no branching cyclic component: every strictly positive law is subcritical (I.42(c))")
    Q0 = positive_law(g, np.random.default_rng([seed, len(g.productions)]))
    lo, hi = -40.0, 40.0
    if target > 1:  # halfway from one to the most the tilts reach, when that is less than the target
        target = min(target, 0.5 * (1 + radius(g, tilted(g, Q0, hi))))
    assert radius(g, tilted(g, Q0, lo)) < target < radius(g, tilted(g, Q0, hi))
    for _ in range(200):
        mid = 0.5 * (lo + hi)
        lo, hi = (mid, hi) if radius(g, tilted(g, Q0, mid)) < target else (lo, mid)
    return tilted(g, Q0, 0.5 * (lo + hi))


def kleene(g, Q, steps=200_000):
    y = np.zeros(len(g.n))
    for _ in range(steps):
        z = np.bincount(g.prod_rule, Q * np.prod(y[None, :] ** g.C, axis=1), minlength=len(g.n))
        if np.max(np.abs(z - y)) < 1e-15:
            return z
        y = z
    return y


def conditioned(g, Q, q):
    return Q * np.prod(q[None, :] ** g.C, axis=1) / q[g.prod_rule]


def spec_of(g, family, seed=0):
    rng = np.random.default_rng([seed, 41, len(g.productions)])
    return {"step": scfg.StepCharge(), "unit": scfg.UnitCharge(), "diversity": scfg.DiversityCharge(),
            "fixed": O.random_charge(g, rng, 0.2, 5.0)}[family]


# ---------------------------------------------------------------------------------------------- the protocol
def simulate(g, Q, runs, rng, cap=CAP, max_generations=10**6):
    """`runs` independent runs of `Q` from the start, generation by generation. Returns the production counts of each
    run, the root production of each run and whether it finished (a run passing `cap` nodes is stopped, unfinished)."""
    nR = len(g.n)
    rows = [np.flatnonzero(g.prod_rule == R) for R in range(nR)]
    C = np.asarray(g.C, dtype=np.int64)
    Z = np.zeros((runs, nR), dtype=np.int64)
    Z[:, g.start_index] = 1
    cnt = np.zeros((runs, len(g.productions)), dtype=np.int64)
    nodes = np.zeros(runs, dtype=np.int64)
    alive, finished = np.ones(runs, dtype=bool), np.zeros(runs, dtype=bool)
    root = None
    for _ in range(max_generations):
        live = np.flatnonzero(alive)
        if live.size == 0:
            break
        nxt = np.zeros((live.size, nR), dtype=np.int64)
        for R in range(nR):
            z = Z[live, R]
            if z.any():
                k = rng.multinomial(z, Q[rows[R]])
                cnt[np.ix_(live, rows[R])] += k
                nxt += k @ C[rows[R]]
        if root is None:
            root = cnt.argmax(axis=1)
        nodes[live] += Z[live].sum(axis=1)
        Z[live] = nxt
        done = nxt.sum(axis=1) == 0
        finished[live[done]] = True
        alive[live[done]] = False
        alive[live[(nodes[live] > cap) & ~done]] = False
    assert not alive.any()
    return cnt, root, finished


def records(g, Q, n, seed):
    """`n` records of the complete-parse protocol at `Q`: the counts of the runs that finish."""
    rng = np.random.default_rng([seed, 7, len(g.productions)])
    out = []
    while sum(len(c) for c in out) < n:
        cnt, _, fin = simulate(g, Q, 2 * n, rng)
        out.append(cnt[fin])
    return np.concatenate(out)[:n]


def plug_in(g, spec, N):
    """The plug-in's shares at corpus counts `N` (the arithmetic of `PlugIn`, tied to it in `test_VI39_the_plug_in`)."""
    resolved = charge.resolve(spec, g)
    gamma, cut = np.asarray(resolved.values, dtype=float), bool(resolved.cut)
    N = np.asarray(N, dtype=float)
    return share_map(g, gamma, N, count_system(g, gamma, N, cut=cut), np.ones(len(N)), cut=cut)


# ---------------------------------------------------------------------------------------------- the limits of (c)
def limits(g, Q, spec):
    """My own limit of the plug-in's shares at every rule (NaN at a rule with two or more maximal critical components,
    where VI.39(c)'s witness has no limit), read on the arm of `spec`: (read-off) where no critical component is reachable, (m^sb) on a critical
    component, (wall) with exactly one maximal critical component; and the kind per rule."""
    resolved = charge.resolve(spec, g)
    gamma, cut = np.asarray(resolved.values, dtype=float), bool(resolved.cut)
    Cm = g.references(cut).toarray()
    r, nR = g.prod_rule, len(g.n)
    M = np.zeros((nR, nR))
    np.add.at(M, r, Q[:, None] * Cm)
    A = np.zeros((nR, nR), dtype=bool)
    np.logical_or.at(A, r, Cm > 0)
    reach = O.reach_closure(A)
    crit = [np.array(c) for c, kind in O.components(g) if kind != "acyclic"
            and (Cm[np.isin(r, c)][:, c].sum() > 0) and abs(O.rho(M[np.ix_(c, c)]) - 1) < 1e-9]
    out, kinds = np.full(len(Q), np.nan), [None] * nR
    for R in range(nR):
        rows = r == R
        below = np.flatnonzero(reach[R])
        mine = [c for c in crit if R in c]
        reached = [c for c in crit if reach[R, c].any()]
        maximal = [c for c in reached if not any(reach[np.ix_(d, c)].any() for d in reached if d is not c)]
        if mine:
            c = mine[0]
            w, V = np.linalg.eig(M[np.ix_(c, c)])
            v = np.zeros(nR)
            v[c] = np.abs(V[:, np.argmax(w.real)].real)
            out[rows] = g.n[R] * Q[rows] * (Cm[rows] @ v) / v[R]
            kinds[R] = "size-biased"
        elif not reached:
            G = np.linalg.solve(np.eye(len(below)) - M[np.ix_(below, below)], np.bincount(r, Q * gamma, minlength=nR)[below])
            Gfull = np.zeros(nR)
            Gfull[below] = G
            out[rows] = g.n[R] * Q[rows] * (gamma[rows] + Cm[rows] @ Gfull) / Gfull[R]
            kinds[R] = "read-off"
        elif len(maximal) == 1:
            c = maximal[0]
            w, V = np.linalg.eig(M[np.ix_(c, c)])
            y = np.zeros(nR)
            y[c] = np.abs(V[:, np.argmax(w.real)].real)
            up = np.array([T for T in below if reach[T, c].any() and T not in c], dtype=int)
            y[up] = np.linalg.solve(np.eye(len(up)) - M[np.ix_(up, up)], M[np.ix_(up, c)] @ y[c])
            out[rows] = g.n[R] * Q[rows] * (Cm[rows] @ y) / y[R]
            kinds[R] = "wall"
            if not cut:  # the public reading of the wall share at the same direction
                assert np.allclose(dial.wall_shares(g, Q, y)[rows], out[rows])
        else:
            kinds[R] = "open"
    return out, kinds


def closed(g, m):
    return np.all(m >= 0) and np.allclose(np.bincount(g.prod_rule, m), g.n, rtol=1e-10)


# ---------------------------------------------------------------------------------------------- (a)
def environment(g):
    Q = law_at(g, 1.3)
    q = kleene(g, Q)
    return Q, q, conditioned(g, Q, q)


def test_VI39_a_the_records_law(grammar):
    """VI.39(a): at a supercritical strictly positive law (`ρ = 1.3`, or halfway to the most the tilts reach), `0 < q_s < 1`; `Q_fin` (my `q`) is proper and
    strictly positive and is `finishing.conditioned_law` at `finishing.failure_probabilities`; the records' law gives
    every derivation from `s` up to size 6 its `Q_fin` mass: `Q(τ)/q_s = Q_fin(τ)`."""
    g = grammar
    Q, q, fin = environment(g)
    s = g.start_index
    assert 0 < q[s] < 1 - 1e-6
    assert np.allclose(np.bincount(g.prod_rule, fin), 1.0, atol=1e-12) and np.all(fin > 0)
    pkg = finishing.conditioned_law(g, Q, finishing.failure_probabilities(g, Q))
    assert np.allclose(pkg, fin, rtol=1e-9)
    cnt, _ = X.all_derivations(g, s, 6, limit=60_000)
    assert len(cnt) > 0
    assert np.allclose(cnt @ np.log(fin), cnt @ np.log(Q) - np.log(q[s]), atol=1e-10)


def test_VI39_a_the_records_are_draws_of_the_conditioned_law(grammar):
    """VI.39(a) through the protocol: of 6000 runs of `Q^env` the fraction that finishes is within 5 standard errors of
    `q_s`; the root production of the finished runs is distributed as `Q_fin(·|s)` (each frequency within 5 SE), and
    their mean production counts are `Q_fin`'s expected uses from `s` (my own visits; within 5 SE). The wrong claim
    "the records are draws of `Q^env`" is rejected by the root frequencies."""
    g = grammar
    Q, _, _ = environment(g)
    q = finishing.failure_probabilities(g, Q)  # the package's reading, against the runs
    fin, q = finishing.conditioned_law(g, Q, q), 1 - q
    s = g.start_index
    cnt, root, ok = simulate(g, Q, 6000, np.random.default_rng([3, len(g.productions)]))
    assert abs(ok.mean() - q[s]) <= 5 * math.sqrt(q[s] * (1 - q[s]) / len(ok))
    rs = np.flatnonzero(g.prod_rule == s)
    freq = np.array([(root[ok] == p).mean() for p in rs])
    assert np.all(np.abs(freq - fin[rs]) <= 5 * np.sqrt(fin[rs] * (1 - fin[rs]) / ok.sum()) + 1e-12)
    e = np.zeros(len(g.n))
    e[s] = 1.0
    uses = np.linalg.solve(np.eye(len(g.n)) - O.mean_matrix(g, fin).T, e)[g.prod_rule] * fin
    se = cnt[ok].std(axis=0, ddof=1) / math.sqrt(ok.sum())
    assert np.all(np.abs(cnt[ok].mean(axis=0) - uses) <= 5 * se + 1e-9)


# ---------------------------------------------------------------------------------------------- (b)
@pytest.mark.parametrize("family", FAMILIES)
def test_VI39_b_the_conditioned_import(grammar, family):
    """VI.39(b): `Q_fin` is subcritical on every battery shape (my eig); IMPORT at every charge installs a share vector
    `m_true` whose pricing output is `Q_fin` (at the full arm my own read-off `χ_γ^{-1}(Q_fin)`), and the law at
    `(γ, m_true)` is the records' law: every derivation up to size 6 has mass `Q(τ)/q_s` under the pricing output."""
    g = grammar
    Q, q, fin = environment(g)
    assert radius(g, fin) < 1
    p = g.import_probabilities(fin, charge=spec_of(g, family))
    P = p.probabilities.array
    assert np.allclose(P, fin, rtol=1e-9)
    assert closed(g, p.shares.array)
    if family != "diversity":
        gamma = np.asarray(charge.resolve(spec_of(g, family), g).values, dtype=float)
        assert np.allclose(p.shares.array, O.read_off(g, gamma, fin), rtol=1e-8)
    cnt, _ = X.all_derivations(g, g.start_index, 6, limit=60_000)
    assert np.allclose(cnt @ np.log(P), cnt @ np.log(Q) - np.log(q[g.start_index]), atol=1e-9)


def test_VI39_the_plug_in():
    """The plug-in of this file is `PlugIn`: on corpora drawn by the package (at each family, including a cut pricing),
    `PlugIn().shares` equals `share_map` at `count_system` of the corpus counts."""
    g = scfg.Grammar.from_text('S -> S S | A | "s"\nA -> A A | "a"')
    for family in FAMILIES:
        base = g.price(charge=spec_of(g, family), shares={"S": [0.5, 1.5, 1.0], "A": [0.6, 1.4]})
        corpus = Corpus(base.sample(300, seed=5))
        assert np.allclose(PlugIn().shares(base, corpus), plug_in(g, spec_of(g, family), counts(g, corpus).array),
                           rtol=1e-12)


@pytest.mark.parametrize("family", FAMILIES)
def test_VI39_b_the_plug_in_and_the_pooled_estimator_converge(grammar, family):
    """VI.39(b): the plug-in at the records (my protocol) tends to `m_true = χ_γ^{-1}(Q_fin)`: at 4000 records every share
    is within 0.06 of it (the largest error seen on the battery is 0.046) and the largest error is below that at 250
    records; the pooled estimator under (DM) at `m_true` (2000 derivations drawn by the package from the import) is
    within 0.1."""
    g = grammar
    Q, q, fin = environment(g)
    spec = spec_of(g, family)
    target = g.import_probabilities(fin, charge=spec)
    m_true = target.shares.array
    recs = records(g, Q, LARGE, seed=11)
    err = [np.max(np.abs(plug_in(g, spec, recs[:n].sum(axis=0)) - m_true)) for n in (SMALL, LARGE)]
    assert err[1] < 0.06 and err[1] < err[0]
    pooled = Pooled().shares(target, Corpus(target.sample(2000, seed=13)))
    assert np.max(np.abs(pooled - m_true)) < 0.1


# ---------------------------------------------------------------------------------------------- (c)
@pytest.mark.parametrize("family", FAMILIES)
def test_VI39_c_no_share_vector_prices_a_critical_law(grammar, family):
    """VI.39(c), first sentence: a law that keeps a critical component (here a critical law, `ρ = 1`) is refused by
    IMPORT at every charge, and the pricing output of 20 random share vectors (spread 1 and 3) has `ρ < 1` (my eig): it is
    not the law."""
    g = grammar
    Q = law_at(g, 1.0)
    spec = spec_of(g, family)
    with pytest.raises(Refused):
        g.import_probabilities(Q, charge=spec)
    rng = np.random.default_rng([17, len(g.productions)])
    for k in range(20):
        P = g.price(charge=spec, shares=O.shares_dict(g, O.random_shares(g, rng, 1.0 + 2 * (k % 2)))).probabilities.array
        assert radius(g, P) < 1 - 1e-12


@pytest.mark.parametrize("family", FAMILIES)
def test_VI39_c_the_plug_in_at_a_critical_law(grammar, family):
    """VI.39(c), the limits, on the battery at a critical law (`q_s = 1`, the records are draws of `Q`): at 4000 records
    the corpus frequencies are within 0.05 of `Q`'s rows; the plug-in's shares are a closed share vector (so is every
    limit point) and within 0.06 of my limit at every rule (the largest error seen is 0.040) — the read-off where no critical component is reachable,
    `m^sb_C` on a critical component, the wall share with one maximal critical component — and closer than at 250
    records; every kind of rule the shape has on the arm is visited."""
    g = grammar
    Q = law_at(g, 1.0)
    spec = spec_of(g, family)
    want, kinds = limits(g, Q, spec)
    assert "size-biased" in kinds and "open" not in kinds
    recs = records(g, Q, LARGE, seed=19)
    r = g.prod_rule
    N = recs.sum(axis=0).astype(float)
    assert np.max(np.abs(N / np.bincount(r, N)[r] - Q)) < 0.05
    m = [plug_in(g, spec, recs[:n].sum(axis=0)) for n in (SMALL, LARGE)]
    assert closed(g, m[0]) and closed(g, m[1])
    err = [np.max(np.abs(x - want)) for x in m]
    assert err[1] < 0.06 and err[1] < err[0]
    for R, kind in enumerate(kinds):
        if kind == "size-biased" and family != "diversity":
            sb = dial.size_biased_shares(g, Q, g.rules[R])
            assert np.allclose(sb[r == R], want[r == R], rtol=1e-8)


@pytest.mark.parametrize("family", FAMILIES)
def test_VI39_c_the_book_case_on_the_stacked_grammar(family):
    """VI.39(c) at `q_s < 1` (W-VI.39(c), the stacked grammar): my `q` is `(2/3, 1, 1)` and `Q_fin` is
    `S (0.4, 0.3, 0.3)`; IMPORT refuses `Q_fin`; the records' root frequencies are `Q_fin`'s (5 SE; `Q^env`'s `(0.6, 0.2,
    0.2)` are rejected); and the plug-in at 4000 records is within 0.06 of my limits (at the unit charge the hand values
    `T (1.44, 0.56)`, `A (2, 0)`, `S (2.4, 0.6, 0)`; on the cut arm every rule outside `{A}` reads off), closer than at 250."""
    g = W_VI_39_c.stacked_grammar()
    Q = W_VI_39_c.STACKED_LAW
    q = kleene(g, Q)
    assert np.allclose(q, W_VI_39_c.STACKED_FINISHING, atol=1e-4)  # q_A = 1 is reached at the critical rate 2/(Bk)
    assert pytest.approx(0, abs=1e-15) == 0.6 * (2 / 3) ** 2 - 2 / 3 + 0.4
    fin = conditioned(g, Q, W_VI_39_c.STACKED_FINISHING)
    assert np.allclose(fin, W_VI_39_c.STACKED_CONDITIONED, atol=1e-15)
    spec = spec_of(g, family)
    with pytest.raises(Refused):
        g.import_probabilities(fin, charge=spec)
    want, kinds = limits(g, fin, spec)
    if family == "unit":
        assert np.allclose(want, W_VI_39_c.STACKED_LIMITS, atol=1e-12)
        assert kinds == ["wall", "size-biased", "read-off"]
        assert np.allclose(dial.wall_shares(g, fin, W_VI_39_c.STACKED_DIRECTION)[:3], W_VI_39_c.STACKED_LIMITS[:3])
    cnt, root, ok = simulate(g, Q, 6000, np.random.default_rng([23, FAMILIES.index(family)]))
    freq = np.array([(root[ok] == p).mean() for p in range(3)])
    assert np.all(np.abs(freq - fin[:3]) <= 5 * np.sqrt(fin[:3] * (1 - fin[:3]) / ok.sum()))
    recs = records(g, Q, LARGE, seed=29)
    m = [plug_in(g, spec, recs[:n].sum(axis=0)) for n in (SMALL, LARGE)]
    err = [np.max(np.abs(x - want)) for x in m]
    assert closed(g, m[1]) and err[1] < 0.06 and err[1] < err[0]


def test_VI39_c_the_path_witness():
    """W-VI.39(c): at `r = 0.3` the critical point has `ρ = 1` (my eig); along `(ε, ε)`, `(ε, ε²)`, `(ε, 2ε)` the
    chart's read-off at `S` is the hand formula at every `ε`, and its distance to the path's limit falls at least
    fivefold as `ε` falls tenfold (`ε = 10⁻², …, 10⁻⁵`), to below 1e-4; `A` and `B` tend to `(2, 0)` on every path."""
    g = W_VI_39_c.path_grammar()
    r = 0.3
    assert radius(g, W_VI_39_c.path_law(r, 0.0, 0.0)) == pytest.approx(1.0, abs=1e-12)
    for path, limit in W_VI_39_c.PATHS.values():
        dist = []
        for k in range(2, 6):
            ea, eb = path(10.0**-k)
            m = chart.read_off(g, W_VI_39_c.path_law(r, ea, eb), np.ones(7))
            assert np.allclose(m[:3], W_VI_39_c.path_shares_at_S(r, ea, eb), rtol=1e-8)
            dist.append(np.max(np.abs(m[:3] - limit)))
            stays = np.max(np.abs(m[3:].reshape(2, 2) - W_VI_39_c.STAY_LIMIT))
            assert stays <= 10 * 10.0**-k
        assert all(b <= a / 5 for a, b in itertools.pairwise(dist)) and dist[-1] < 1e-4
