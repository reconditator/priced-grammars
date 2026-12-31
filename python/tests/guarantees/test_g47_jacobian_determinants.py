"""G47 -- the Jacobian determinants of the chart, of the expected uses and of their composite, in witness-pivot coordinates.

Guarantee G47 (quoted):

    "In witness-pivot coordinates, with `M` the mean matrix, `J` the solver Jacobian and `v_s` the visitation of the
    pricing, the chart's Jacobian determinant is `Π_R Π_{p∈out(R)} (Γ̄(R)/Γ̄(p)) · det(I − M)/det(I − J)` in absolute
    value, the map from rows to expected uses at the pricing output has `Π_R v_s(R)^{n_R − 1}/det(I − M)`, and their
    composite has `Π_R Π_{p∈out(R)} (Γ̄(R)/Γ̄(p)) · Π_R v_s(R)^{n_R − 1}/det(I − J)`; every factor is positive; flow
    conservation returns the pivot values from the others, and the chart's determinant is the same at every choice of
    pivots (VI.44)."

Chapter 11, VI.44 (registry key), in the coordinates of VI.D19:
  (a) `|det Dχ_γ| = Π_R Π_{p∈out(R)} (Γ̄(R)/Γ̄(p)) · det(I − M)/det(I − J)`, and `Γ̄(R)/Γ̄(p) = n_R P(p|R)/m_p`
      -- `test_three_determinants_against_finite_differences`, `test_ratio_identity_and_positive_factors`,
      `test_one_rule_instance`;
  (b) `|det Dt| = Π_R v_s(R)^{n_R − 1}/det(I − M)` at `Q = P` -- `test_three_determinants_against_finite_differences`;
  (c) `|det D(t∘χ_γ)| = Π_R Π_{p∈out(R)} (Γ̄(R)/Γ̄(p)) · Π_R v_s(R)^{n_R − 1}/det(I − J)`
      -- `test_three_determinants_against_finite_differences`;
  (d) every factor positive -- `test_ratio_identity_and_positive_factors`;
  (e) flow conservation returns the pivot values from the others, the pivots' reference matrix is nilpotent
      -- `test_flow_conservation_returns_the_pivots`; the chart's determinant is the same at every choice of pivots
      -- `test_chart_determinant_at_every_pivot_choice`; its boundary (the other two are not pivot-free)
      -- `test_uses_determinant_is_not_pivot_free`;
  VI.D19 the pivots are witness productions -- `test_witness_pivots_lower_the_depth`.
Lean: `PricedGrammars.Book.ChapterVI.abs_witnessChartJacDet_eq_prod_div_det`,
`PricedGrammars.Book.ChapterVI.abs_witnessUsesJacDet`, `PricedGrammars.Book.ChapterVI.abs_witnessSharesUsesJacDet`,
`PricedGrammars.Book.ChapterVI.chargedLfp_div_prodChargeFun_pos_and_det_pos`,
`PricedGrammars.Book.ChapterVI.conservesFlow_eq_of_witnessCoords_eq`,
`PricedGrammars.Book.ChapterVI.abs_pivotChartJacDet_eq_abs_pivotChartJacDet`; the coordinates
`PricedGrammars.Skeleton.witnessCoords`, `PricedGrammars.Skeleton.witnessShareCoords`,
`PricedGrammars.Skeleton.witnessChartJacDet`.
Public entry: `scfg.moves.likelihood.jacobian_determinants(priced, start)` (the closed forms; the density factor a
caller reads to carry a density on shares to rows or expected uses) and `witness_pivots(grammar)`.

Coverage: every battery shape, at four charge families through `charge.resolve` (the step charge, the unit charge, a
random fixed charge, the Diversity charge — a component family; VI.44 states the chart of the full grammar, so it is
read on the full grammar at its frozen charge given as a fixed charge, and the cut pricing itself is refused), at random
shares; the expected uses from the start and from a second rule where the shape has one with every rule reachable.

Oracles (independent): my own productive depth and depth-lowering productions (`l3oracle`); my own maps in pivot
coordinates — shares of coordinates, my own harmonic fixed point and pricing output (`oracle.py`), my own visitation by
`numpy.linalg.solve` — and their Jacobians by central finite differences, whose determinants are compared with the
package's closed forms; my own `det(I − M)` and `det(I − J)` (`l3oracle.solver_jacobian`).
NOT CHECKED: nothing of (a)-(e) is left out; the finite differences carry the determinants to about `1e-7` relative.
"""

import itertools
import zlib

import l3oracle as L
import numpy as np
import oracle as O
import pytest

import grammars as G
import scfg
from scfg import charge
from scfg.errors import InvalidArgument
from scfg.families.diversity import DiversityCharge
from scfg.moves import likelihood as LK

KINDS = ("step", "unit", "fixed", "diversity")


def instance(g, kind, seed, spread=0.8):
    """(full-grammar pricing, gamma, m): the charge through `charge.resolve` (the Diversity charge frozen and given as a
    fixed charge on the full grammar), random shares."""
    rng = np.random.default_rng([seed, 4744, zlib.crc32(g.to_text().encode())])
    spec = {"step": None, "unit": scfg.UnitCharge(), "fixed": O.random_charge(g, rng, 0.2, 5.0),
            "diversity": DiversityCharge()}[kind]
    gamma = np.asarray(charge.resolve(spec, g).values, dtype=float)
    m = O.random_shares(g, rng, spread)
    p = g.price(charge=gamma, shares=m)
    assert not p.cut
    return p, gamma, m


def key_index(g):
    return {pr.key: i for i, pr in enumerate(g.productions)}


class Coordinates:
    """Pivot coordinates (VI.D19) at a pivot choice `piv` (one production per rule): the free productions, and the
    shares / rows of coordinates with the pivot entries restored."""

    def __init__(self, g, piv):
        self.g, self.piv = g, list(piv)
        self.free = np.array([p for p in range(len(g.productions)) if p not in set(self.piv)], dtype=int)
        self.at = {int(p): k for k, p in enumerate(self.free)}

    def rows(self, th):
        g = self.g
        Q = np.zeros(len(g.productions))
        Q[self.free] = th
        for R, p in enumerate(self.piv):
            Q[p] = 1.0 - sum(th[self.at[int(q)]] for q in self.free if g.prod_rule[q] == R)
        return Q

    def shares(self, th):
        return self.g.n[self.g.prod_rule] * self.rows(th)

    def share_coords(self, m):
        return m[self.free] / self.g.n[self.g.prod_rule[self.free]]


def own_rows(g, gamma, m):
    return O.output(g, gamma, m, O.solve_fixed_point(g, gamma, m))[0]


def own_uses(g, Q, s):
    e = np.zeros(len(g.n))
    e[s] = 1.0
    v = np.linalg.solve(np.eye(len(g.n)) - O.mean_matrix(g, Q).T, e)
    return v[g.prod_rule] * Q


def fd_det(f, x, h=1e-6):
    if len(x) == 0:
        return 1.0
    D = np.array([(f(x + h * e) - f(x - h * e)) / (2 * h) for e in np.eye(len(x))]).T
    return abs(float(np.linalg.det(D)))


def own_determinants(g, gamma, m, piv, s):
    """|det| of the chart, the expected uses (at Q = P) and the composite, by finite differences of my own maps."""
    c = Coordinates(g, piv)
    P = own_rows(g, gamma, m)
    chart = fd_det(lambda th: own_rows(g, gamma, c.shares(th))[c.free], c.share_coords(m))
    uses = fd_det(lambda th: own_uses(g, c.rows(th), s)[c.free], P[c.free])
    comp = fd_det(lambda th: own_uses(g, own_rows(g, gamma, c.shares(th)), s)[c.free], c.share_coords(m))
    return chart, uses, comp


def starts(g):
    """The start, and a second rule from which every rule is reachable (if the shape has one)."""
    A = O.reach_closure(O.rule_graph(g))
    others = [R for R in range(len(g.n)) if g.start_index != R and all(A[R, S] or R == S for S in range(len(g.n)))]
    return [g.start_index] + others[:1]


# --------------------------------------------------------------------------------------------- VI.D19
def test_witness_pivots_lower_the_depth(grammar):
    """VI.D19: `witness_pivots` names one production of every rule, each a depth-lowering production by my own productive
    depth (every reference of smaller depth than its rule)."""
    g = grammar
    lowering = L.depth_lowering_productions(g)
    piv = [key_index(g)[k] for k in LK.witness_pivots(g)]
    assert len(piv) == len(g.n)
    for R, p in enumerate(piv):
        assert g.prod_rule[p] == R and p in lowering[R]


# --------------------------------------------------------------------------------------------- VI.44(a)-(c)
@pytest.mark.parametrize("kind", KINDS)
def test_three_determinants_against_finite_differences(grammar, kind):
    """VI.44(a), (b), (c): the package's closed forms equal the determinants of my own finite-difference Jacobians of
    the chart, the expected uses (at `Q = P`) and their composite, in the package's witness-pivot coordinates, from
    the start and from a second rule."""
    g = grammar
    p, gamma, m = instance(g, kind, 0)
    piv = [key_index(g)[k] for k in LK.witness_pivots(g)]
    for s in starts(g):
        jd = LK.jacobian_determinants(p, start=g.rules[s])
        assert jd.dimension == int(np.sum(g.n - 1)) and jd.start == g.rules[s]
        chart, uses, comp = own_determinants(g, gamma, m, piv, s)
        assert jd.chart == pytest.approx(chart, rel=1e-6)
        assert jd.uses == pytest.approx(uses, rel=1e-6)
        assert jd.composite == pytest.approx(comp, rel=1e-6)
        assert jd.log_composite == pytest.approx(jd.log_chart + jd.log_uses, abs=1e-9)


def test_one_rule_instance():
    """VI.44's instance: on `S → ⟨S⟩ | a` at the unit charge, (a) reads
    `dP(⟨S⟩|S)/d(m_⟨S⟩/2) = (Γ̄/(1 + Γ̄))·Γ̄·(1 − P(⟨S⟩|S))/(1 − J)`, with `Γ̄` my own closed-form solve of
    `1/Γ̄ = (m/2)/(1 + Γ̄) + (1 − m/2)`, so `Γ̄ = 1/√(1 − m/2)`, and `J` its derivative, against the package and a finite difference."""
    g = scfg.Grammar.from_text('S -> "a" S | "b"')
    for w in (0.2, 0.5, 0.9):
        m = np.array([2 * w, 2 - 2 * w])
        # 1/x = w/(1 + x) + (1 − w), i.e. (1 − w)x² = 1
        x = 1.0 / np.sqrt(1.0 - w)
        P = w * x / (1 + x)
        J = (x**2) * w / (1 + x) ** 2
        want = (x / (1 + x)) * x * (1 - P) / (1 - J)
        p = g.price(charge=scfg.UnitCharge(), shares=m)
        assert p.probabilities.array[0] == pytest.approx(P, rel=1e-12)
        assert LK.jacobian_determinants(p).chart == pytest.approx(want, rel=1e-10)
        fd = (own_rows(g, np.ones(2), np.array([2 * (w + 1e-6), 2 - 2 * (w + 1e-6)]))[0]
              - own_rows(g, np.ones(2), np.array([2 * (w - 1e-6), 2 - 2 * (w - 1e-6)]))[0]) / 2e-6
        assert fd == pytest.approx(want, rel=1e-7)


# --------------------------------------------------------------------------------------------- VI.44(a) identity, (d)
@pytest.mark.parametrize("kind", KINDS)
def test_ratio_identity_and_positive_factors(grammar, kind):
    """VI.44(a)'s identity `Γ̄(R)/Γ̄(p) = n_R P(p|R)/m_p` and (d): every ratio, every `v_s(R)`, `det(I − M)` and
    `det(I − J)` is positive — the package's factors against my own solve, mean matrix, visitation and solver
    Jacobian."""
    g = grammar
    p, gamma, m = instance(g, kind, 1)
    gbar = O.solve_fixed_point(g, gamma, m)
    P, through = O.output(g, gamma, m, gbar)
    r = g.prod_rule
    ratio = gbar[r] / through
    assert np.allclose(ratio, g.n[r] * P / m, rtol=1e-12)
    assert np.all(ratio > 0)
    jd = LK.jacobian_determinants(p)
    assert jd.log_ratio_product == pytest.approx(float(np.sum(np.log(ratio))), abs=1e-9)
    M = O.mean_matrix(g, P)
    J = L.solver_jacobian(g, gamma, m, gbar)
    det_m, det_j = np.linalg.det(np.eye(len(g.n)) - M), np.linalg.det(np.eye(len(g.n)) - J)
    assert det_m > 0 and det_j > 0
    assert jd.det_mean > 0 and jd.det_solver > 0
    assert jd.det_mean == pytest.approx(det_m, rel=1e-9)
    assert jd.det_solver == pytest.approx(det_j, rel=1e-9)
    e = np.zeros(len(g.n))
    e[g.start_index] = 1.0
    v = np.linalg.solve(np.eye(len(g.n)) - M.T, e)
    assert np.all(v > 0)
    assert jd.log_visitation_product == pytest.approx(float(np.sum((g.n - 1) * np.log(v))), abs=1e-9)


def test_cut_pricing_is_refused():
    """VI.44 states the chart of the full grammar: a cut pricing (a component-supplied charge) is refused, and the same
    grammar priced at the frozen charge as a fixed charge is read."""
    g = G.chain()
    p = g.price(charge=DiversityCharge())
    assert p.cut
    with pytest.raises(InvalidArgument):
        LK.jacobian_determinants(p)
    q = g.price(charge=np.asarray(charge.resolve(DiversityCharge(), g).values, dtype=float), shares=p.shares.array)
    assert LK.jacobian_determinants(q).chart > 0


# --------------------------------------------------------------------------------------------- VI.44(e)
@pytest.mark.parametrize("kind", ("step", "fixed"))
def test_flow_conservation_returns_the_pivots(grammar, kind):
    """VI.44(e), first sentence: the pivots' reference matrix `C_piv(R, S) = c_{p_R}(S)` is nilpotent, and the expected
    uses `t` of the pricing (a vector conserving flow with root mass `𝟙_s`) are returned from their values off the
    pivots by the flow equations `Σ_{p∈R} t(p) = 𝟙_s(R) + Σ_q c_q(R) t(q)`, solved for the pivot values; so is a second
    flow-conserving vector (the uses of another law), and the two differ wherever their coordinates differ."""
    g = grammar
    p, gamma, m = instance(g, kind, 2)
    piv = [key_index(g)[k] for k in LK.witness_pivots(g)]
    nR = len(g.n)
    Cpiv = np.array([g.C[piv[R]] for R in range(nR)], dtype=float)
    assert np.allclose(np.linalg.matrix_power(Cpiv, nR), 0.0)
    free = np.array([q for q in range(len(g.productions)) if q not in set(piv)], dtype=int)
    e = np.zeros(nR)
    e[g.start_index] = 1.0

    def restore(t_free):
        # pivot values x: x_R − Σ_S c_{p_S}(R) x_S = 𝟙_s(R) + Σ_{q free} c_q(R) t(q) − Σ_{q free in R} t(q)
        t = np.zeros(len(g.productions))
        t[free] = t_free
        rhs = e + g.C[free].T @ t_free - np.bincount(g.prod_rule[free], t_free, minlength=nR)
        t[piv] = np.linalg.solve(np.eye(nR) - Cpiv.T, rhs)
        return t

    for P in (p.probabilities.array, own_rows(g, gamma, O.random_shares(g, np.random.default_rng(3), 1.2))):
        t = own_uses(g, P, g.start_index)
        assert np.allclose(np.bincount(g.prod_rule, t, minlength=nR), e + g.C.T @ t)  # it conserves flow
        assert np.allclose(restore(t[free]), t, rtol=1e-10, atol=1e-12)


@pytest.mark.parametrize("kind", ("unit", "diversity"))
def test_chart_determinant_at_every_pivot_choice(grammar, kind):
    """VI.44(e), second sentence: the chart's |det| by finite differences in the coordinates of every pivot choice (up to
    12 choices, the witness pivots and others, depth-lowering or not) equals the package's witness-pivot value."""
    g = grammar
    p, gamma, m = instance(g, kind, 4)
    jd = LK.jacobian_determinants(p)
    choices = list(itertools.islice(itertools.product(*L.rows_of(g)), 12))
    assert len(choices) >= 1
    for piv in choices:
        chart, _, _ = own_determinants(g, gamma, m, [int(q) for q in piv], g.start_index)
        assert chart == pytest.approx(jd.chart, rel=1e-6)


@pytest.mark.parametrize("kind", ("unit", "fixed"))
def test_uses_determinant_is_not_pivot_free(grammar, kind):
    """The boundary of VI.44(e): only the chart's determinant is claimed pivot-free. At a pivot choice whose reference
    matrix `C_piv` has no eigenvalue one, the expected-uses and composite determinants (finite differences of my own
    maps) are the witness-pivot values times `|det(I − C_piv)|` — so not pivot-free wherever that is not one (the pivot
    `⟨S⟩⟨S⟩⟨S⟩` of `ternary`: 2; a seven-fold pivot of `wide`: 6). The factor
    is `|det(I − C_piv)|` and not its inverse, as the printed proof of (b) derives it."""
    g = grammar
    p, gamma, m = instance(g, kind, 5)
    jd = LK.jacobian_determinants(p)
    nR = len(g.n)
    seen_other = False
    for piv in itertools.islice(itertools.product(*L.rows_of(g)), 8):
        piv = [int(q) for q in piv]
        factor = abs(np.linalg.det(np.eye(nR) - np.array([g.C[piv[R]] for R in range(nR)], dtype=float)))
        if factor < 1e-9:
            continue  # an eigenvalue one: flow conservation does not return these pivots
        _, uses, comp = own_determinants(g, gamma, m, piv, g.start_index)
        assert uses == pytest.approx(factor * jd.uses, rel=1e-6)
        assert comp == pytest.approx(factor * jd.composite, rel=1e-6)
        seen_other |= abs(factor - 1.0) > 0.5
    assert seen_other or g.to_text() not in (G.ternary().to_text(), G.wide().to_text())
