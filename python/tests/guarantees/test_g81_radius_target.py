"""G81 -- maximum entropy under a whole-grammar radius target (II.37(f)).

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

Guarantee G81 is quoted in `test_g81_max_entropy.py`; II.37(f): "under a whole-grammar radius target `ρ(M) = r < 1`
that some proper law meets, a law of greatest entropy exists; it need not be strictly positive — at `r = 0` every
reachable cycle loses a production". Lean: `PricedGrammars.Book.ChapterII.exists_maxEntropy_of_realRadius_eq`, `PricedGrammars.Book.ChapterII.exists_eq_zero_of_realRadius_eq_zero`. Public entry:
`scfg.measure.max_entropy_at_radius`.

Oracles (independent): my own mean matrix, radius (dense eigenvalues) and entropy `𝟙_sᵀ(I − M)^{-1}h` of the law the
search returns (read from its pricing output, which must BE the law); my own nilpotency check at `r = 0`; random
competitors of the same radius (named laws of random log-weight tables on the target, in the module's own test). NARROWER
than the clause at `r > 0`: "greatest" is certified locally only (stationarity, negative reduced Hessian, nonnegative
multipliers, no gain from reopening; its docstring says so); at `r = 0` the exhaustive search over acyclic supports
certifies it globally; existence is the Lean's.
"""

import numpy as np
import oracle as O
import pytest

from scfg import measure

CYCLIC = ["right_linear", "branching", "mutual", "mutual_linear", "chain", "unit_chain", "epsilon"]


def _grammar(name):
    import grammars as G

    return getattr(G, name)()


def _entropy(g, P_full, s):
    M = O.mean_matrix(g, P_full)
    with np.errstate(divide="ignore", invalid="ignore"):
        h = np.bincount(g.prod_rule, np.where(P_full > 0, -P_full * np.log(P_full), 0.0), minlength=len(g.rules))
    return float(np.linalg.solve(np.eye(len(g.rules)) - M, h)[s]), O.rho(M)


def _full_law(g, res):
    """The law on the full grammar: the support's pricing output, zero at the dropped productions."""
    P = np.zeros(len(g.productions))
    for q, key in zip(res.priced.grammar.productions, res.kept):
        P[g.production_positions[key]] = res.priced.probabilities[q.key]
    return P


@pytest.mark.parametrize("name", CYCLIC)
def test_radius_zero_is_nilpotent_and_not_positive(name):
    """II.37(f)-not-positive: the law found at `r = 0` has a nilpotent mean matrix and a zero at a reachable rule."""
    g = _grammar(name)
    res = measure.max_entropy_at_radius(g, 0.0)
    P = _full_law(g, res)
    M = O.mean_matrix(g, P)
    assert np.allclose(np.linalg.matrix_power(M, len(M)), 0.0, atol=1e-14)
    assert res.dropped and np.any(P == 0)
    assert res.certificate.kind == "global"
    H, _ = _entropy(g, P, g.start_index)
    assert pytest.approx(res.entropy, abs=1e-10) == H


@pytest.mark.parametrize("name", CYCLIC)
def test_radius_target_met_and_the_law_is_the_pricing_output(name):
    """II.37(f): at `r = 1/2` the law returned is proper, meets the target, and its pricing output is the law."""
    g = _grammar(name)
    res = measure.max_entropy_at_radius(g, 0.5, starts=4)
    P = _full_law(g, res)
    assert np.allclose(np.bincount(g.prod_rule, P), 1.0, atol=1e-12)
    H, rho = _entropy(g, P, g.start_index)
    assert rho == pytest.approx(0.5, abs=1e-9)
    assert pytest.approx(res.entropy, rel=1e-9) == H
    assert res.certificate.kind == "local", res.certificate
