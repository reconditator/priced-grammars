"""G51 -- a supercritical law at its own expected size: its law conditioned on finishing, safe at every irreducible one.

Guarantee G51 (quoted):

    "At its own expected size a subcritical grammar is recast to itself (x = 1) and a supercritical one to its
    law conditioned on finishing (x = 1; safe at every irreducible one, I.50), with the finishing probability reported"

Chapter 3: I.50(a)–(e) (Harris's dual on the grammar). Lean:
`PricedGrammars.Book.ChapterI.extinctionVector_lt_one_of_isIrreducible`,
`PricedGrammars.Book.ChapterI.safe_extinctionDualRows_of_isIrreducible`,
`PricedGrammars.Book.ChapterI.existsUnique_chart_eq_extinctionDualRows`,
`PricedGrammars.Book.ChapterI.prob_and_derivationMeasure_extinctionDualRows`,
`PricedGrammars.Book.ChapterI.meanMatrix_extinctionDualRows_apply`. Public entry: `scfg.phases.supercritical_reading`
(the reading: `q` and the rows of `Q_fin`, nothing installed); `scfg.recast` (RECAST at the default target);
`Grammar.import_probabilities` (IMPORT, which installs the share vector the chart reads off `Q_fin`).

Oracles (independent): `q` by my own plain Kleene iteration of `T_Q` from zero; `Q_fin(p|R) = Q(p|R) Π_S q_S^{c_p(S)}/q_R`
from my `q`; the spectral radius of its mean matrix by my own eig; the read-off at a charge by the formula of I.21
(`oracle.read_off`); every derivation up to size 7 by enumeration (`moracle.all_derivations`); the Jacobian of the
tree system at `q` by my own central differences. Supercritical laws on the irreducible battery shapes (`branching`,
`ternary`, `mutual`, `epsilon`) and the two added grammars of `test_g105_limit_laws` (`EXTRA`), at the step, unit and
Diversity charges; (e) at random non-negative rows on every battery shape.
"""

from __future__ import annotations

import moracle as X
import numpy as np
import oracle as O
import pytest
from test_g105_limit_laws import EXTRA, IRREDUCIBLE
from test_g105_phases import kleene, supercritical_law, tree_step

import scfg
from scfg import charge as charges
from scfg import finishing, linear, phases


@pytest.fixture(params=[*IRREDUCIBLE, *EXTRA])
def shape(request):
    name = request.param
    return IRREDUCIBLE[name]() if name in IRREDUCIBLE else scfg.Grammar.from_text(EXTRA[name])


def conditioned(g, Q, q):
    return Q * np.prod(q[None, :] ** g.C, axis=1) / q[g.prod_rule]


def test_I50_a_no_rule_finishes_with_probability_one(shape):
    """I.50(a): `q_R < 1` at every rule, and `q` is my Kleene iteration's limit (to 1e-10)."""
    Q = supercritical_law(shape)
    r = phases.supercritical_reading(shape, Q)
    assert np.all(r.finishing < 1 - 1e-6) and np.all(r.finishing > 0)
    assert np.allclose(r.finishing, kleene(shape, Q), atol=1e-10)


def test_I50_b_the_conditioned_law_is_safe(shape):
    """I.50(b): `Q_fin` is proper, strictly positive and subcritical (a certified Collatz–Wielandt verdict; my eig's radius
    below one), equal to my rows from my `q`."""
    Q = supercritical_law(shape)
    r = phases.supercritical_reading(shape, Q)
    fin = r.conditioned_law
    assert np.allclose(fin, conditioned(shape, Q, kleene(shape, Q)), atol=1e-10)
    assert np.allclose(np.bincount(shape.prod_rule, fin), 1.0) and np.all(fin > 0)
    M = O.mean_matrix(shape, fin)
    assert O.rho(M) < 1 and r.conditioned_radius == pytest.approx(O.rho(M))
    assert linear.below_one(linear.mean_matrix(shape, fin, sparse=True))
    assert phases.phase(shape, fin).phase == "subcritical"


@pytest.mark.parametrize("family", ["step", "unit", "diversity"])
def test_I50_c_priced_by_exactly_one_share_vector(shape, family):
    """I.50(c): at every positive charge `Q_fin` is the pricing output of exactly one share vector: IMPORT installs it
    (the pricing output reproduces `Q_fin`), and its shares are the chart's read-off (I.21) of `Q_fin` at the charge (the one
    share vector the chart's inverse names)."""
    spec = {"step": None, "unit": scfg.UnitCharge(), "diversity": scfg.DiversityCharge()}[family]
    gamma = charges.resolve(spec, shape).values
    fin = phases.supercritical_reading(shape, supercritical_law(shape)).conditioned_law
    p = shape.import_probabilities(fin, charge=gamma)
    assert np.allclose(p.probabilities.array, fin, atol=1e-10)
    assert np.allclose(p.shares.array, O.read_off(shape, gamma, fin), rtol=1e-8)


def test_I50_d_the_reading(shape):
    """I.50(d): `Q_fin(τ) = Q(τ)/q_R` on every derivation from each rule up to size 7."""
    Q = supercritical_law(shape)
    r = phases.supercritical_reading(shape, Q)
    for R in range(len(shape.n)):
        counts, _ = X.all_derivations(shape, R, 7, limit=60_000)
        assert np.allclose(counts @ np.log(r.conditioned_law), counts @ np.log(Q) - np.log(r.finishing[R]), atol=1e-10)


def test_I50_e_the_mean_matrix_is_the_conjugate_jacobian(grammar):
    """I.50(e): for non-negative rows `w` (not proper: random scales per production) with `q` the least solution of the tree
    system at `w` (my Kleene iteration, where it converges to a finite solution), the mean matrix of the conditioned rows is
    `(q_S/q_R) ∂_S F_{w,R}(q)` (my central differences at `q`); the conditioned rows through the package's
    `finishing.conditioned_law` at `e = 1 − q`."""
    from test_g105_phases import positive_law

    rng = np.random.default_rng(50)
    checked = 0
    for top in (0.9, 1.0, 1.2, 1.2, 2.0, 2.0):  # rows below a law's, and rows above it (the least solution may be > 1)
        w = positive_law(grammar, rng, 0.5) * rng.uniform(0.5, top, len(grammar.productions))
        q = kleene(grammar, w, steps=20_000, tol=1e-15)
        if not np.all(np.isfinite(q)) or np.max(np.abs(tree_step(grammar, w, q) - q)) > 1e-12 or np.any(q > 1e6):
            continue
        q = np.maximum(q, 1e-300)
        rows = finishing.conditioned_law(grammar, w, 1.0 - q) if np.all(q <= 1) else conditioned(grammar, w, q)
        assert np.allclose(rows, conditioned(grammar, w, q), rtol=1e-10)
        h = 1e-7 * np.maximum(q, 1e-3)
        J = np.array([(tree_step(grammar, w, q + h[S] * e) - tree_step(grammar, w, q - h[S] * e)) / (2 * h[S])
                      for S, e in enumerate(np.eye(len(grammar.n)))]).T
        assert np.allclose(linear.mean_matrix(grammar, rows), q[None, :] / q[:, None] * J, rtol=1e-5, atol=1e-9)
        checked += 1
    assert checked > 0


def test_recast_takes_a_supercritical_law_to_its_conditioned_law(shape):
    """G51 at I.50: RECAST at the default target reads a supercritical irreducible law at `x = 1` as `Q_fin`, reports
    the finishing probability `q_s`, and IMPORT reads the rows exactly; a subcritical law is recast to itself."""
    Q = supercritical_law(shape)
    r = phases.supercritical_reading(shape, Q)
    rows, report = scfg.recast(shape, Q)
    assert report.x == 1.0 and report.finishing_probability == pytest.approx(r.finishing[shape.start_index], abs=1e-12)
    assert np.allclose(np.asarray(rows.array if hasattr(rows, "array") else list(rows.values())), r.conditioned_law, atol=1e-12)
    safe = shape.import_probabilities(r.conditioned_law)
    assert np.allclose(safe.probabilities.array, r.conditioned_law, atol=1e-10)
    rows2, report2 = scfg.recast(shape, r.conditioned_law)
    assert report2.x == 1.0 and report2.exact and report2.finishing_probability == 1.0
