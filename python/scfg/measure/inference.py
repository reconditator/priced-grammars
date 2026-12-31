"""Charge inference: the charges at which a law is the equal-share pricing.

Let `Q` be the law of a priced grammar, `Q(p|R) = m_p Γ̄_{γ,m}(R)/(n_R Γ̄_{γ,m}(p))`, so `n_R Q(p|R) = m_p Γ̄_{γ,m}(R)/Γ̄_{γ,m}(p)`.
For a positive vector `Γ̄` per rule the *candidate charge* is (II.D17)

    γ^cand_{Γ̄}(p) = Γ̄(R) / (n_R Q(p|R)) − Σ_S c_p(S) Γ̄(S) = Γ̄(R) Γ̄_{γ,m}(p) / (m_p Γ̄_{γ,m}(R)) − Σ_S c_p(S) Γ̄(S),

and `γ` makes `Q` the equal-share pricing exactly when `γ = γ^cand_{Γ̄}` for an `Γ̄` of the *inference region*
`{Γ̄ > 0 : γ^cand_{Γ̄} > 0}`, and then `Γ̄_γ = Γ̄` (II.31(a)): the region is a convex cone with one dimension per
rule, parametrised by the solved charges one wants the grammar to have.

The region is nonempty exactly when every *choice* (one production per rule) has a transient
*choice matrix* `E_ch(R, S) = n_R Q(ch(R)|R) c_{ch(R)}(S)` (II.31(c)). Then `Γ̄* = 𝟙 + T(Γ̄*)`, with
`T(Γ̄)(R) = max_p n_R Q(p|R) Σ_S c_p(S) Γ̄(S)`, has exactly one positive solution, `Γ̄*` lies in the region
and `γ_{Γ̄*}(p) ≥ 1/(n_R Q(p|R))` with equality at a maximising production of every rule.

**How it is computed.** Policy iteration on the transient choice problem: start from the
productivity witnesses (whose choice matrix is nilpotent), solve `Γ̄_ch = (I − E_ch)^{-1} 𝟙`, and switch
each rule to a production with a strictly larger `n_R Q(p|R) Σ_S c_p(S) Γ̄_ch(S)`. Each switch raises
`Γ̄_ch`, so no selection repeats and the iteration ends: either at a choice that no switch improves
(its `Γ̄_ch` solves `Γ̄ = 𝟙 + T(Γ̄)`; every choice is then transient, since `A_τ Γ̄* < Γ̄*` for each),
or at a choice with `ρ(E_ch) ≥ 1`, which is the finite certificate that no positive charge prices
`Q` at equal shares (II.31(d)).

## Implements
G70: II.31(a) (the candidate charge; the cone), (c) (nonemptiness by choice, `Γ̄*` by policy
iteration), (d) (the certificate of emptiness); II.D17.

## Scope
The law is the pricing output of a priced grammar; an external law enters as the share vector the chart reads off it
(`Grammar.import_probabilities`) and is inferred from there. A law with zeros (proper and subcritical,
not strictly positive) is read on its support (II.36(c)): IMPORT masks the zero productions and
preconditions (I.23(b)), so the priced grammar it returns is `G_A`, `A = supp(Q̂)`, the law strictly
positive there, and the cone found is `𝒢_{G_A}(Q̂)`, where the description-length excess
`KL_s(Q̂ ‖ χ^{G_A}_γ(𝟙))` is zero; against the full skeleton's equal-share pricing such a law has positive
excess at every charge (that pricing is strictly positive, I.13), so inference reads the support. Switches are taken only on a relative
gain above `1e-12`, so ties are kept. Whether a choice's radius is below one is certified by a Collatz–Wielandt
vector (`certify.certify_radius`, checked under outward rounding); `selection_radius` reports the floats' eigenvalue (on an
empty region at least the certified lower bound), and a choice within rounding of one is `Undecided`. A cut pricing's cut law is not built
here.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Any

import numpy as np
import scipy.sparse as sp

from .. import graph
from ..certify import certify_radius, exact_at_least_one
from ..chart import per_rule
from ..errors import Undecided, Unrepresentable
from ..grammar import NamedArray, ProductionMap
from ..systems import blocks, resolvent_solve, spectral_radius
from . import common

GAIN = 1e-12


@dataclass(frozen=True, eq=False)
class ChargeInference:
    """What charge inference found for the law of a priced grammar (II.31).

    - `nonempty`: some positive charge makes the law the equal-share pricing;
    - `solved_charge`: `Γ̄*`, the solution of `Γ̄ = 𝟙 + T(Γ̄)` (None when empty);
    - `charge`: `γ_{Γ̄*}`, an inferred charge; the equal-share pricing at it reproduces the law and
      has solved charges `Γ̄*` (None when empty);
    - `selection`: one production per rule (II.31's choice, G70's selection) — the maximising one, or,
      when empty, one whose matrix has `selection_radius = ρ(E_ch) ≥ 1`: the certificate.
    """

    nonempty: bool
    solved_charge: NamedArray | None
    charge: ProductionMap | None
    selection: tuple[tuple[str, int], ...]
    selection_radius: float


def candidate_charge(priced: Any, expected: Any) -> ProductionMap:
    """`γ^cand_{Γ̄}(p) = Γ̄(R) Γ̄_{γ,m}(p)/(m_p Γ̄_{γ,m}(R)) − Σ_S c_p(S) Γ̄(S)` (II.D17), for `Γ̄` per rule.

    The charge at which the law would be the equal-share pricing with solved charges `Γ̄`; `Γ̄` is
    in the inference region exactly when every value is positive.
    """
    g = priced.grammar
    expected_charge = per_rule(g, expected, "the values Γ̄")
    return g.production_map(expected_charge[g.prod_rule] / _scaled_output(priced) - g.C_sparse @ expected_charge)


def infer_charge(priced: Any) -> ChargeInference:
    """Charge inference (G70): `Γ̄*` and `γ_{Γ̄*}` when the region is nonempty, else a certificate.

    Policy iteration on `Γ̄ = 𝟙 + T(Γ̄)` from the productivity witnesses (see the module docstring).
    Hand-back: the inferred charge re-enters only by CHARGE (`price(charge=…)`), read as a fixed positive charge
    (ARCHITECTURE.md, "What the program hands back").
    """
    g = priced.grammar
    a = _scaled_output(priced)  # n_R Q(p|R)
    _, sigma = graph.productivity(g.C_sparse, g.prod_rule, len(g.rules))
    parts = blocks(g)
    first = np.concatenate([[0], np.cumsum(g.n)[:-1]])  # each rule's first place in the sorted order
    while True:
        A = sp.csr_matrix(sp.diags(a[sigma]) @ g.C_sparse[sigma])  # one selected production per rule
        cert = certify_radius(A, parts=parts)  # ρ(E_ch) < 1 or > 1, by a Collatz–Wielandt vector, checked under outward rounding
        selection = tuple(g.productions[p].key for p in sigma)
        if cert.undecided and _exactly_at_least_one(priced, sigma):
            # on the boundary itself (the region is empty exactly when ρ ≥ 1): certified in exact
            # rational arithmetic on the law as held, `n_R P(p|R)` (II.31(e)'s witness at q = 1/2)
            radius = max(spectral_radius(A, parts), 1.0)
            return ChargeInference(False, None, None, selection, radius)
        if cert.undecided:
            raise Undecided("charge inference: the floats cannot tell whether the choice's radius is "
                            f"below one ({cert.describe()})", cert, cert.float_estimate)
        radius = spectral_radius(A, parts)  # a maximum over the components (A is block triangular)
        if cert.infinite:
            return ChargeInference(False, None, None, selection, max(radius, cert.bound))
        solved_charge = resolvent_solve(A, np.ones(len(g.rules)), parts=parts)
        gain = a * (g.C_sparse @ solved_charge)
        best = np.lexsort((-gain, g.prod_rule))[first]  # per rule, the first production of largest gain
        improved = np.where(gain[best] > gain[sigma] * (1 + GAIN), best, sigma)
        if np.array_equal(improved, sigma):
            # `Γ̄* = 1 + gain(σ)` at every rule: the charge without the difference of two large numbers
            gamma = (1.0 + gain[sigma][g.prod_rule] - gain) / a
            if not np.all(gamma > 0):
                raise Undecided("charge inference: the inferred charge is lost in rounding, the choice's radius "
                                f"lies too near one ({cert.describe()})", cert, cert.float_estimate)
            return ChargeInference(
                True, g.rule_map(solved_charge), g.production_map(gamma), selection, radius
            )
        sigma = improved


def _exactly_at_least_one(priced: Any, sigma: np.ndarray) -> bool:
    """`ρ(E_ch) ≥ 1` in exact rationals, `E_ch(R, S) = n_R P(σ_R|R) c_{σ_R}(S)` from the stored law."""
    g = priced.grammar
    C = sp.csr_matrix(g.C_sparse[sigma])
    P = priced.probabilities.array[sigma]
    rows = np.repeat(np.arange(len(sigma)), np.diff(C.indptr))
    values = [Fraction(int(g.n[r])) * Fraction(float(P[r])) * Fraction(int(c)) for r, c in zip(rows, C.data)]
    return exact_at_least_one(rows, C.indices, values, len(g.rules))


def _scaled_output(priced: Any) -> np.ndarray:
    """`n_R Q(p|R) = m_p Γ̄_{γ,m}(R) / Γ̄_{γ,m}(p)`, the pricing output times the production count; refused
    (`Unrepresentable`) where it is so small that its reciprocal, the charge it asks for, is past the largest double."""
    g = priced.grammar
    log_scaled = common.log_output(priced) + np.log(g.n[g.prod_rule].astype(float))
    least = int(np.argmin(log_scaled))
    if log_scaled[least] < -common.LOG_MAX:
        raise Unrepresentable(
            f"charge inference: production {g.productions[least].key} has probability e^{log_scaled[least]:.6g} (times "
            "the production count), and the charge that would give it at equal shares is past the largest double",
            target=float(-log_scaled[least]), reached=common.LOG_MAX, parameter=common.LOG_MAX,
            refused_at=float(-log_scaled[least]))
    return np.exp(log_scaled)
