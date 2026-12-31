"""G105 -- the wall: a critical law sits on it at the size-biased shares, reached by its safe size tilts (VI.37, VI.38).

Guarantee G105 (quoted):

    "… a proper strictly positive critical law is on the wall at share scale one; at each of its critical components the share vectors of its safe size tilts tend
    to the share vector of its size-biased production law there; … Every limit table at a wall point has the wall
    point, at the rules where the direction its solved charges diverge in is positive, as the share vector of its
    size-biased production law in that direction (VI.37, VI.38)."

Clauses: VI.37(a)–(c); VI.38(a)–(f). Lean: `PricedGrammars.Book.ChapterVI.exists_mapClusterPt_drawnChart_direction`,
`PricedGrammars.Book.ChapterVI.isWallLimitPair_of_mapClusterPt`, `PricedGrammars.Book.ChapterVI.eq_sizeBiasedShares_of_mapClusterPt_wall`,
`PricedGrammars.Book.ChapterVI.eq_div_of_mapClusterPt_wall`, `PricedGrammars.Book.ChapterVI.witness_wallTwoTablesGrammar_isWallLimitPair`,
`PricedGrammars.Book.ChapterVI.not_productive_maskSub_supportMaskOn_sizeBiasedShares`,
`PricedGrammars.Book.ChapterVI.sizeTiltRows_safe_and_tendsto_nhdsLT_one`,
`PricedGrammars.Book.ChapterVI.cutIf_tendsto_chartInv_sizeTiltRows_of_not_reach_critical`,
`PricedGrammars.Book.ChapterVI.cutIf_wallDirection_limits`, `PricedGrammars.Book.ChapterVI.cutIf_critical_component_root_choice`,
`PricedGrammars.Book.ChapterVI.mem_closure_safe_iff_and_supercritical_nhds`, `PricedGrammars.Book.ChapterVI.cutIf_sizeTilt_wall_limit_points`,
`PricedGrammars.Book.ChapterVI.sizeTiltRows_sizeWall_critical_of_ne_top`,
`PricedGrammars.Book.ChapterVI.cutIf_linear_wall_limits_of_sizeTransform_eq_top`,
`PricedGrammars.Book.ChapterVI.witness_doubleStayExitGraph_sizeBiasedShares_half`,
`PricedGrammars.Book.ChapterVI.witness_wallTwoTablesGrammar_critical_pair_sizeBiased`,
`PricedGrammars.Book.ChapterVI.witness_chainTruncationGrammar_exitless_wall`. Public entry: `scfg.dial.size_biased_shares`,
`scfg.dial.wall_shares`, `scfg.dial.near_end_shares`; the size tilts `scfg.size_tilted.tilted_rows`, read off by
`scfg.chart.read_off` and installed (safe) by `Grammar.import_probabilities`.

A limit the floats only approach is checked by its finite form: the distance to the claimed limit at `x = 1 − 10^{-4}` and
`1 − 10^{-8}` (a critical law's tilts approach at the rate `√(1 − x)`, so the distance falls a hundredfold), or along share
vectors `ε = 10^{-2}, 10^{-6}` from a wall point. Coverage: every battery shape with a branching component (critical laws
exist only there, I.42(c)), at the step, unit and a random fixed charge (the full arm; the cut arm of clause (C) is not
run here), the caller's critical laws built as test input (`test_g105_dial.law_at_radius`).

Oracles (independent): my own mean matrix and spectral radius (`oracle.py`); the wall direction of VI.38(b)(ii) by my own
solve of its defining equations; the sub-skeleton read-off by the chart on a grammar started at the rule; the spine's
root choice of the imported tilt.
NOT CHECKED: VI.37(a) the existence of limit points (compactness) and its vanishing clause on its own; VI.38(b)(iii) (the convergence at a rule with two or more maximal critical components and its limit; no battery rule has two, asserted below); VI.38(e) the non-productive support of a limit point (read through the diverging expected charges only) and the third and fourth sentences of (e)(ii); VI.38(d)'s neighbourhood is read at `10^{-3}` around a law of radius 1.3, a check continuity alone passes.
"""

import numpy as np
import oracle as O
import pytest
from test_g105_dial import charge_spec, gamma_of, law_at_radius

import scfg
from scfg import chart, dial, graph, measure
from scfg import size_tilted as st

DATA_CHARGES = ("step", "unit", "fixed")
NEAR = (1e-4, 1e-8)


def critical_or_skip(g):
    Q = law_at_radius(g, 1.0)
    if Q is None:
        pytest.skip("no critical strictly positive law on this shape: no branching component (I.42(c))")
    return Q


def tilt_shares(g, Q, gamma, e):
    rows = st.tilted_rows(st.live_support(g, Q), 1 - e)
    return rows, chart.read_off(g, rows, gamma)


def reach(g):
    return O.reach_closure(O.rule_graph(g))


def wall_direction(g, Q, C, R):
    """VI.38(b)(ii)'s `y` at `R` (my own): `v_C` on `C`, zero on the rules reachable from `R` that do not reach `C`, and
    `y = M_Q y` on the other rules reachable from `R` (solved component by component upward)."""
    M, Rch = O.mean_matrix(g, Q), reach(g)
    y = np.zeros(len(g.rules))
    w, V = np.linalg.eig(M[np.ix_(C, C)])
    y[C] = np.abs(V[:, int(np.argmax(w.real))].real)
    for c in g.condensation:  # bottom-up
        A = np.array(c.rules)
        if np.isin(A, C).any() or not Rch[R, A[0]] or not Rch[A[0], C[0]]:
            continue
        rest = np.setdiff1d(np.arange(len(g.rules)), A)
        y[A] = np.linalg.solve(np.eye(len(A)) - M[np.ix_(A, A)], M[np.ix_(A, rest)] @ y[rest])
    return y


# --------------------------------------------------------------------------------------------------------- VI.38
def test_size_biased_shares_are_wall_points(grammar):
    """VI.38(a): at every critical component `C` of a critical law, `m^sb_C(Q)` is a closed share vector of the rules of `C`
    (rows sum to `n_R`), free of the charge (it takes none), whose support is not productive (my own productivity pass)."""
    g = grammar
    Q = critical_or_skip(g)
    M = O.mean_matrix(g, Q)
    critical = [np.array(c.rules) for c in g.condensation if c.cyclic and O.rho(M[np.ix_(c.rules, c.rules)]) > 1 - 1e-9]
    assert critical
    for C in critical:
        msb = dial.size_biased_shares(g, Q, int(C[0]))
        on = np.isin(g.prod_rule, C)
        assert np.allclose(np.bincount(g.prod_rule[on], msb[on], minlength=len(g.rules))[C], g.n[C])
        keep = np.flatnonzero(~on | (np.nan_to_num(msb) > 0))
        depth, _ = graph.productivity(g.C_sparse[keep], g.prod_rule[keep], len(g.rules))
        assert np.all(depth[C] < 0)


def test_safe_tilts_of_a_critical_law_converge_to_it(grammar):
    """VI.38(b) first clause: the size tilts `Q^{(x)}`, `0 < x < 1`, are proper, strictly positive and subcritical (my own
    radius), and `Q^{(x)} → Q` row by row as `x ↑ 1` (the distance falls by at least 50 from `1 − 10^{-4}` to `1 − 10^{-8}`)."""
    g = grammar
    Q = critical_or_skip(g)
    sup = st.live_support(g, Q)
    dist = []
    for e in (0.5, 0.1) + NEAR:
        rows = st.tilted_rows(sup, 1 - e)
        assert np.all(rows > 0) and np.allclose(np.bincount(g.prod_rule, rows), 1.0, atol=1e-12)
        assert O.rho(O.mean_matrix(g, rows)) < 1
        dist.append(np.max(np.abs(rows - Q)))
    assert dist[-1] < dist[-2] / 50


@pytest.mark.parametrize("kind", DATA_CHARGES)
def test_tilt_shares_end_on_the_wall_at_every_rule(grammar, kind):
    """VI.38(b)(i)–(ii), (c): at every charge and every rule the shares `m_x = χ_γ^{-1}(Q^{(x)})` converge (rate `√(1 − x)`):
    at a rule reaching no critical component, to the chart's read-off of `Q` on the sub-skeleton reachable from it; at a
    rule with one maximal critical component `C`, to the wall share in VI.38(b)(ii)'s direction `y` (my own solve), which
    is `m^sb_C(Q)` on `C`; and the read-off at share scale `𝔰 ↓ 1` tends to the same point (`near_end_shares`)."""
    g, spec = grammar, charge_spec(grammar, kind)
    Q = critical_or_skip(g)
    gamma = gamma_of(g, spec)
    M, Rch = O.mean_matrix(g, Q), reach(g)
    critical = [np.array(c.rules) for c in g.condensation if c.cyclic and O.rho(M[np.ix_(c.rules, c.rules)]) > 1 - 1e-9]
    limit = np.full(len(g.productions), np.nan)
    for R, name in enumerate(g.rules):
        here = np.flatnonzero(g.prod_rule == R)
        top = [C for C in critical if Rch[R, C[0]] and not any(Rch[D[0], C[0]] for D in critical if D is not C
                                                              and Rch[R, D[0]])]
        if not top:
            sub = scfg.Grammar({n: [(p.body, {"cost": p.cost}) for p in g.rule(n)] for n in g.rules}, start=name)
            keep = np.array([g.production_positions[p.key] for p in sub.productions])
            m_sub = chart.read_off(sub, Q[keep], gamma[keep])
            limit[here] = m_sub[np.flatnonzero(sub.prod_rule == sub.rule_index(name))]
        elif len(top) == 1:
            C = top[0]
            limit[here] = dial.wall_shares(g, Q, wall_direction(g, Q, C, R))[here]
            if R in C:
                assert np.allclose(limit[here], dial.size_biased_shares(g, Q, int(C[0]))[here], atol=1e-10)
    known = ~np.isnan(limit)
    assert known.all()  # every battery shape has at most one maximal critical component per rule
    err = [np.max(np.abs(tilt_shares(g, Q, gamma, e)[1] - limit)) for e in NEAR]
    assert err[1] < err[0] / 50 and err[1] < 1e-2
    assert np.allclose(dial.near_end_shares(g, Q, spec), limit, atol=1e-8)


@pytest.mark.parametrize("kind", DATA_CHARGES)
def test_the_spine_root_choice_of_the_tilts_tends_to_the_size_biased_law(grammar, kind):
    """VI.38(c): at the rules of a critical component `C`, the root choice of the spine of the (imported, safe) tilt,
    `(m_x)_p/n_R`, tends to `Q^sb_C(p|R)` as `x ↑ 1`."""
    g, spec = grammar, charge_spec(grammar, kind)
    Q = critical_or_skip(g)
    gamma = gamma_of(g, spec)
    M = O.mean_matrix(g, Q)
    C = next(np.array(c.rules) for c in g.condensation if c.cyclic and O.rho(M[np.ix_(c.rules, c.rules)]) > 1 - 1e-9)
    sb = dial.size_biased_law(g, Q, int(C[0]))
    err = []
    for e in NEAR:
        priced = g.import_probabilities(st.tilted_rows(st.live_support(g, Q), 1 - e), charge=gamma)
        worst = 0.0
        for R in C:
            choice = measure.root_choice(priced, rule=g.rules[R])
            here = np.flatnonzero(g.prod_rule == R)
            worst = max(worst, max(abs(choice[g.productions[p].key] - sb[p]) for p in here))
        err.append(worst)
    assert err[1] < err[0] / 50


def test_supercritical_laws_have_a_neighbourhood_of_supercritical_laws(grammar):
    """VI.38(d): the closure of the safe laws is the laws with `ρ ≤ 1` — a critical law is the limit of its safe tilts
    (above) — and a supercritical law has a neighbourhood of rows of radius above one: 200 random proper strictly positive
    rows within `10^{-3}` of it (my own radius) are all supercritical, none safe."""
    g = grammar
    Q = law_at_radius(g, 1.3)
    if Q is None:
        pytest.skip("no supercritical strictly positive law on this shape (I.42(c))")
    rng = np.random.default_rng(2)
    for k in range(200):
        x = Q * np.exp(rng.uniform(-1e-3, 1e-3, len(Q)))
        P = x / np.bincount(g.prod_rule, x)[g.prod_rule]
        assert np.max(np.abs(P - Q)) < 2e-3 and O.rho(O.mean_matrix(g, P)) > 1
        if k < 5:  # the package reads the same: IMPORT refuses the law
            with pytest.raises(scfg.ScfgError):
                g.import_probabilities(P)


def safe_law(g):
    Q = law_at_radius(g, 0.6)
    return Q if Q is not None else O.normalise_shares(g, np.ones(len(g.productions))) / g.n[g.prod_rule]


@pytest.mark.parametrize("kind", DATA_CHARGES)
def test_the_size_tilt_of_a_safe_law_ends_on_the_wall(grammar, kind):
    """VI.38(e): for a safe law `P` with infinitely many derivations, as `x ↑ x_P` the tilt's radius rises to one and its
    expected charges diverge (so a limit point of the shares has no productive support, VI.36(b)); (e)(i) on a branching
    shape the tilt is the tilt of the tilt (`P^{(x)} = (P^{(a)})^{(x/a)}`, at `a` within `10^{-6}` of `x_P`); (e)(ii) on a
    linear shape the exits' rows fall like `x_P − x`, the in-component row sums of the mean matrix rise to one, and the
    exits' shares vanish (the shares tend to `n_R` times the stochastic limit table)."""
    g, spec = grammar, charge_spec(grammar, kind)
    gamma = gamma_of(g, spec)
    P = safe_law(g)
    sup = st.live_support(g, P)
    if st.has_finite_derivations(sup):
        pytest.skip("finitely many derivations: x_P = ∞")
    xP = st.radius_bracket(sup).lo
    branching = any(c.kind == "branching" for c in g.condensation)
    gaps, peaks, exits = [], [], []
    for e in (1e-3, 1e-6):
        rows = st.tilted_rows(sup, xP * (1 - e))
        gaps.append(1 - O.rho(O.mean_matrix(g, rows)))
        peaks.append(O.expected_charge_of_law(g, gamma, rows).max())
        cyc_exit = ~g.stays & np.array([g.condensation[k].cyclic for k in g.component_of])[g.prod_rule]
        exits.append((rows[cyc_exit].max(), chart.read_off(g, rows, gamma)[cyc_exit].max()))
    assert 0 < gaps[1] < gaps[0] / 20 and peaks[1] > 20 * peaks[0]
    if branching:
        a = xP * (1 - 1e-6)
        inner = st.live_support(g, st.tilted_rows(sup, a))
        for x in (0.5 * xP, 0.9 * xP):
            assert np.allclose(st.tilted_rows(inner, x / a), st.tilted_rows(sup, x), atol=1e-9)
    else:
        assert exits[1][0] < exits[0][0] / 300 and exits[1][1] < exits[0][1] / 300
        rows = st.tilted_rows(sup, xP * (1 - 1e-6))
        M = O.mean_matrix(g, rows)
        for c in g.condensation:
            if c.cyclic:
                C = list(c.rules)
                if O.rho(M[np.ix_(C, C)]) > 1 - 1e-4:
                    assert np.allclose(M[np.ix_(C, C)].sum(axis=1), 1.0, atol=1e-4)


# ------------------------------------------------------------------------------------------------------- VI.37
@pytest.mark.parametrize("kind", DATA_CHARGES)
def test_limit_tables_at_a_wall_point(grammar, kind):
    """VI.37(a), (b) in finite form, along share vectors `m^{(ε)} = (1 − ε)m^cl + ε·𝟙 → m^cl`, the wall point `m^cl` being
    `m^sb_C(Q)` on a critical component `C` of a critical law (equal shares elsewhere): the solved charges diverge; with
    `y = Γ̄/|Γ̄|`, `|M_P y − y| ≤ max γ/|Γ̄|` (so every limit direction is fixed by the limit table); at the rules with
    `y(R) > 0` the shares differ from the wall share of `(P, y)` by `n_R P γ/Γ̄(R)`, so the wall share tends to `m^cl`; and
    the rows that reference a rule with `y > 0` are `m y(R)/(n_R Σ c y)` up to the same vanishing term."""
    g, spec = grammar, charge_spec(grammar, kind)
    Q = critical_or_skip(g)
    gamma = gamma_of(g, spec)
    M = O.mean_matrix(g, Q)
    C = next(np.array(c.rules) for c in g.condensation if c.cyclic and O.rho(M[np.ix_(c.rules, c.rules)]) > 1 - 1e-9)
    on = np.isin(g.prod_rule, C)
    mcl = np.where(on, np.nan_to_num(dial.size_biased_shares(g, Q, int(C[0]))), 1.0)
    peaks, residuals, misses, gaps = [], [], [], []
    for eps in (1e-2, 1e-6):
        m = (1 - eps) * mcl + eps
        p = g.price(charge=spec, shares=m)
        P, x = np.asarray(p.probabilities.array), np.asarray(p.solved_charge.array)
        y = x / x.sum()
        peaks.append(x.max())
        residuals.append(np.max(np.abs(O.mean_matrix(g, P) @ y - y)))
        assert residuals[-1] <= gamma.max() / x.sum() * (1 + 1e-6)  # M y − y = −d/|Γ̄| exactly; rounding
        pos = np.flatnonzero(y[g.prod_rule] > 1e-3)
        wall = dial.wall_shares(g, P, y)
        assert np.allclose((m - wall)[pos], (g.n[g.prod_rule] * P * gamma / x[g.prod_rule])[pos], rtol=1e-6, atol=1e-12)
        misses.append(np.max(np.abs(wall[on] - mcl[on])))
        cy = np.asarray(g.C_sparse @ y).ravel()
        refs = np.flatnonzero(on & (cy > 1e-2 * y.max()))  # rows referencing the direction, bounded away from zero
        exact = m[refs] * y[g.prod_rule[refs]] / (g.n[g.prod_rule[refs]] * (gamma[refs] / x.sum() + cy[refs]))
        assert np.allclose(exact, P[refs], rtol=1e-6)
        gaps.append(np.max(gamma[refs] / (x.sum() * cy[refs])))  # the relative distance to VI.37(b)'s formula
    assert peaks[1] > 100 * peaks[0] and residuals[1] < residuals[0] / 100 and misses[1] < misses[0] / 100
    assert gaps[1] < gaps[0] / 100


# --------------------------------------------------------------------------------------------------- witnesses
def test_witness_two_critical_tables_at_one_wall_point():
    """VI.37(c): `A → ⟨A⟩⟨B⟩ | ⟨B⟩ | a`, `B → ⟨A⟩ | b`, wall point `A (21/10, 9/10, 0)`, `B (2, 0)`; the critical tables
    `A (21/50, 9/20, 13/100)`, `B (2/3, 1/3)` (`y ∝ (1, 2/3)`) and `A (7/18, 3/8, 17/72)`, `B (4/5, 1/5)` (`y ∝ (1, 4/5)`) both
    meet (a) there with different exits; each is reached by its own size tilts, whose shares tend to the wall point and
    whose pairs `(table, direction)` tend to `(Q, y)`, at the unit and the step charge."""
    g = scfg.Grammar.from_text('A -> A B | B | "a"\nB -> A | "b"')
    wall = np.array([21 / 10, 9 / 10, 0, 2, 0])
    tables = {(3 / 5, 2 / 5): np.array([21 / 50, 9 / 20, 13 / 100, 2 / 3, 1 / 3]),
              (5 / 9, 4 / 9): np.array([7 / 18, 3 / 8, 17 / 72, 4 / 5, 1 / 5])}
    support = wall > 0
    depth, _ = graph.productivity(g.C_sparse[np.flatnonzero(support)], g.prod_rule[support], 2)
    assert np.all(depth < 0)
    for y, Q in tables.items():
        y = np.array(y)
        assert O.rho(O.mean_matrix(g, Q)) == pytest.approx(1.0)
        assert np.allclose(O.mean_matrix(g, Q) @ y, y) and y.sum() == pytest.approx(1)
        assert np.allclose(dial.wall_shares(g, Q, y), wall)
        assert np.allclose(dial.size_biased_shares(g, Q, "A"), wall)
        for spec in (scfg.UnitCharge(), None):
            gamma = gamma_of(g, spec)
            err = []
            for e in NEAR:
                rows, m = tilt_shares(g, Q, gamma, e)
                p = g.price(charge=spec, shares=m)
                x = np.asarray(p.solved_charge.array)
                err.append(max(np.max(np.abs(m - wall)), np.max(np.abs(p.probabilities.array - Q)),
                               np.max(np.abs(x / x.sum() - y))))
            assert err[1] < err[0] / 50
    assert tables[(3 / 5, 2 / 5)][2] != tables[(5 / 9, 4 / 9)][2]


def test_witnesses_of_the_wall():
    """VI.38(f): (i) `S → ⟨S⟩⟨S⟩ | ε` at `(1/2, 1/2)`: `m^sb = (2, 0)`; (ii) `A → ⟨A⟩⟨B⟩ | ⟨B⟩ | a` at `(0.4, 0.3, 0.3)`,
    `B → ⟨A⟩ | b` at `(6/7, 1/7)`: `m^sb = A (78/35, 27/35, 0)`, `B (2, 0)`; at `x = 0.9999`, `ρ(M_{Q^{(x)}}) ≈ 0.9904` and
    `m_x ≈ A (2.2041, 0.7876, 0.0083)`, `B (1.9970, 0.0030)` (unit charge, to the printed digits), tending to `m^sb`;
    (iii) `S → a⟨S⟩ | b` at `(1/2, 1/2)`: `x_P = 2`, `Z^x_S = (x/2)/(1 − x/2)`, rows `(x/2, 1 − x/2) → (1, 0)`, shares
    `(x(2 − x/2), 2(1 − x/2)²) → (2, 0)`."""
    g1 = scfg.Grammar.from_text("S -> S S | ε")
    assert np.allclose(dial.size_biased_shares(g1, [0.5, 0.5], "S"), [2, 0])
    g2 = scfg.Grammar.from_text('A -> A B | B | "a"\nB -> A | "b"')
    Q2 = np.array([0.4, 0.3, 0.3, 6 / 7, 1 / 7])
    assert np.allclose(dial.size_biased_shares(g2, Q2, "A"), [78 / 35, 27 / 35, 0, 2, 0])
    rows, m = tilt_shares(g2, Q2, np.ones(5), 1e-4)
    assert O.rho(O.mean_matrix(g2, rows)) == pytest.approx(0.9904, abs=5e-5)
    assert np.all(np.abs(m - [2.2041, 0.7876, 0.0083, 1.9970, 0.0030]) <= 5e-5)
    g3 = scfg.Grammar.from_text('S -> "a" S | "b"')
    sup = st.live_support(g3, [0.5, 0.5])
    assert st.radius_bracket(sup).lo == pytest.approx(2.0, rel=1e-6)  # a certified bracket below the pole
    for x in (0.5, 1.0, 1.9, 1.999):
        assert np.exp(st.solution(sup, x).log[0]) == pytest.approx((x / 2) / (1 - x / 2), rel=1e-9)
        rows = st.tilted_rows(sup, x)
        assert np.allclose(rows, [x / 2, 1 - x / 2])
        assert np.allclose(chart.read_off(g3, rows, np.ones(2)), [x * (2 - x / 2), 2 * (1 - x / 2) ** 2], rtol=1e-8)
    assert np.allclose(chart.read_off(g3, st.tilted_rows(sup, 2 * (1 - 1e-6)), np.ones(2)), [2, 0], atol=1e-5)
