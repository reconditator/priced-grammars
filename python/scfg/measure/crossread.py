"""The cross-reading: one law priced in a second accounting; exchange rates and code lengths.

Let `Q` be the law of a priced grammar at its charge `A` and `B` a second positive charge on the same
skeleton. The *cross expected charges* are the expected `B`-charge under `Q`, one linear
solve (II.D15, II.30(a)):

    Γ̄_{γ→γ′} = (I − M_Q)^{-1} d^{γ′},      d^{γ′}(R) = Σ_p Q(p|R) γ′(p),
    Γ̄_{γ→γ′}(p) = γ′(p) + Σ_S c_p(S) Γ̄_{γ→γ′}(S),

with `Q(p|R) = m_p Γ̄(R)/(n_R Γ̄(p))`. The *cross shares* are the law's share vector at `B` (read off
by the chart): `m_{γ→γ′}(p) = n_R Q(p|R) Γ̄_{γ→γ′}(p) / Γ̄_{γ→γ′}(R)`. The *work distribution* is
`θ_R = m_{γ→γ′}/n_R` and the *agreement residual* `res_R = ln n_R − H(θ_R)`, with
`res_s = Σ_R v^Q_s(R) res_R` (II.30(d)): zero exactly when the cross shares are all equal, that is
when the law is the equal-share pricing at `B` (II.30(b)).

From one cross-reading per charge (II.D19, II.35(d), II.36):
- the *exchange rate* `xr_{γ→γ′} = 𝔼_P[Γ_{γ′}]/𝔼_P[Γ_γ]`;
- the *entropy rate per unit charge* `h_{γ′} = H(s)/𝔼_P[Γ_{γ′}]`;
- the *code-length charge* of a second law `Q′` on a positive charge `γ`, `γ + γ^code_{Q′}` with
  `γ^code_{Q′}(p) = −ln Q′(p|R)`, whose cross expected charge is `𝔼_P[Γ_γ] + H(s) + KL_s(P ‖ Q′)` at every
  positive `γ` (II.36(b)′); the *cross-entropy* is that minus `𝔼_P[Γ_γ]`, the same number at every `γ`. The unit
  charge `γ ≡ 1` is the instance `1 + γ^code_{Q′}` (expected size `𝔼_P|τ|`), the default.

`accumulated_bracket` encloses `𝔼_P[Γ_{γ′}]` of the EXACT pricing output from the solve's checked bracket
(II.44(e)): the row ends `Σ_p (P_lo B⁺ − P_hi B⁻)`, `Σ_p (P_hi B⁺ − P_lo B⁻)` weighted by the visitation
enclosure. The exchange rate and the code length have enclosures of their own, built from the
same ends (II.44(e)); this module does not compute them.

## Implements
G62 (II.30(a)–(d): cross expected charges, cross shares, agreement residual), G73 (II.35(d): the entropy rate per unit
charge), G74 (II.36(a), (b): the exchange rate, multiplicative across accountings; code length as
cross-entropy at the code-length charge on any positive charge); II.44(e) (the cross expected charges under a bracket; Lean `doorExpectedCharge_bracket_enclosure`). The
visit-weighted readings are additive instances of Lean
`PricedGrammars.LawVisitation.statMean_eq_sum_visits`:
`PricedGrammars.LawVisitation.expectedCharge_eq_sum_visits` (the cross expected charge),
`PricedGrammars.LawVisitation.exchangeRate_eq_div_sum_visits` (the exchange rate),
`PricedGrammars.LawVisitation.treeDivergence_eq_sum_visits_codeLength` (the code-length charge); the
visit-weighted agreement residual is `PricedGrammars.Skeleton.agreementResidualFrom_eq` read
through `PricedGrammars.LawVisitation.toReal_visits_eq_treeLawVisitation`.

## Scope
The second charge is a data charge (a family or a fixed positive charge); a component-supplied
charge is read only as the frozen values it supplied (pass them as a fixed charge). Every reading is
of a priced grammar on its own skeleton; II.30(a)'s reading at the cut law of a cut pricing is the
re-chart (II.27(b)): `cross_read` of the cut law, exposed as `scfg.cut.rechart`.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any

import numpy as np
from scipy.special import xlogy

from .. import bracket, systems
from .. import charge as charges
from ..errors import InvalidArgument, Refused
from ..grammar import Grammar, NamedArray, ProductionMap
from . import common
from .entropy import entropy
from .moments import charge_mean

AGREEMENT_TOLERANCE = 1e-9


@dataclass(frozen=True, eq=False)
class CrossReading:
    """The law of a priced grammar read in the accounting of a second charge `B` (II.D15).

    - `charge`: `B` per production;
    - `expected_charge`: `Γ̄_{γ→γ′}(R)`, the expected `B`-charge under the law;
    - `expected_charge_through`: `Γ̄_{γ→γ′}(p) = γ′(p) + Σ_S c_p(S) Γ̄_{γ→γ′}(S)`;
    - `shares`: `m_{γ→γ′}`, the law's share vector at `B` (its pricing at `B` reproduces the law);
    - `work`: `θ_R(p) = m_{γ→γ′}(p)/n_R`, the fraction of the rule's expected `B`-work through `p`;
    - `residual`: `res_R = ln n_R − H(θ_R) ≥ 0` per rule;
    - `start`, `total_residual`: `res_s = Σ_R v_s(R) res_R` from the start.
    `agrees` says whether every rule's cross shares are equal (to `1e-9`): the law is the
    equal-share pricing at `B`.
    """

    charge: ProductionMap
    expected_charge: NamedArray
    expected_charge_through: ProductionMap
    shares: ProductionMap
    work: ProductionMap
    residual: NamedArray
    start: str
    total_residual: float

    @property
    def agrees(self) -> bool:
        """Whether every cross share is one, to `1e-9`: the law is then the equal-share pricing at the second charge."""
        return bool(np.max(np.abs(self.shares.array - 1.0)) <= AGREEMENT_TOLERANCE)


def cross_read(priced: Any, charge: Any, start: str | None = None) -> CrossReading:
    """The cross-reading of the law at the charge `charge` (II.D15, II.30).

    One linear solve gives the expected `B`-charge; the chart at `B` reads off the
    shares that would price the same law in that accounting.
    """
    g = priced.grammar
    B = _data_charge(g, charge)
    s = common.start_index(g, start)
    expected_charge = common.solved(priced, common.row_mean(priced, B))
    prod_expected_charge = B + g.C_sparse @ expected_charge
    r = g.prod_rule
    # in logarithms: a chance below the smallest double times a charge that outweighs it is a share like any other
    with np.errstate(under="ignore"):
        theta = np.exp(common.log_output(priced) + np.log(prod_expected_charge) - np.log(expected_charge[r]))
    m = g.n[r] * theta
    # `ln n_R − H(θ_R) = Σ_p (m ln m − m + 1)/n_R`, the shares of a row summing to `n_R`: no term is negative
    residual = common.row_sum(g, np.maximum(xlogy(m, m) - (m - 1.0), 0.0)) / g.n
    v = systems.visitation(g, common.output(priced), s)
    return CrossReading(
        charge=g.production_map(B),
        expected_charge=g.rule_map(expected_charge),
        expected_charge_through=g.production_map(prod_expected_charge),
        shares=g.production_map(m),
        work=g.production_map(theta),
        residual=g.rule_map(residual),
        start=g.rules[s],
        total_residual=float(v @ residual),
    )


def accumulated(priced: Any, charge: Any, start: str | None = None) -> float:
    """`𝔼_P[Γ_{γ′}]` from `start`: the expected `B`-charge under the law (II.30(a)).

    Lean: `PricedGrammars.LawVisitation.expectedCharge_eq_sum_visits` (the visit-weighted row means of `B`;
    the instance of `PricedGrammars.LawVisitation.statMean_eq_sum_visits` at the statistic `B`)."""
    g = priced.grammar
    B = _data_charge(g, charge)
    return float(common.solved(priced, common.row_mean(priced, B))[common.start_index(g, start)])


def accumulated_bracket(priced: Any, charge: Any, start: str | None = None) -> tuple[float, float]:
    """`(lower, upper)` around `𝔼_P[Γ_{γ′}]` for the exact pricing output (II.30(a), II.44(e)): the row
    ends of `B` under the row bounds, weighted by the visitation enclosure."""
    g = priced.grammar
    B = _data_charge(g, charge)
    return bracket.visit_weighted(priced, bracket.SignedRowMean(B), common.start_index(g, start))


def exchange_rate(priced: Any, first: Any, second: Any, start: str | None = None) -> float:
    """`xr_{γ→γ′} = 𝔼_P[Γ_{γ′}] / 𝔼_P[Γ_γ]` (II.D19, II.36(a)): units of `B` per unit of `A` under the law.

    Multiplicative across three accountings: `e_{A→C} = xr_{γ→γ′} e_{B→C}`. Lean:
    `PricedGrammars.LawVisitation.exchangeRate_eq_div_sum_visits` (the ratio of the two visit-weighted
    sums).
    """
    return accumulated(priced, second, start) / accumulated(priced, first, start)


def entropy_rate(priced: Any, charge: Any = None, start: str | None = None) -> float:
    """`h_{γ′} = H(s) / 𝔼_P[Γ_{γ′}]` (II.D19, II.35(d)): nats of surprisal per unit of `B`-charge.

    `charge=None` is the priced grammar's own charge, whose mean `𝔼_P[Γ_γ]` is `charge_mean`: the solved charge
    `Γ̄(s)`, except at a cut pricing (the Diversity charge), where `Γ̄(s)` is the mean over the piece in the root's
    component and `𝔼_P[Γ_γ]` that over the whole derivation (II.27(a)).
    """
    mean = charge_mean(priced).array[common.start_index(priced.grammar, start)] if charge is None \
        else accumulated(priced, charge, start)
    return float(entropy(priced, start) / mean)


def code_length_charge(other: Any, charge: Any = None) -> ProductionMap:
    """`γ(p) + γ^code_{Q′}(p)`, `γ^code_{Q′}(p) = −ln Q′(p|R) = ln(n_R Γ̄′(p)/(m′_p Γ̄′(R)))`: the code-length
    charge of the second law `Q′` on the positive charge `γ` (II.D19; Lean `Skeleton.codeLengthChargeOn`).

    `charge=None` is the unit charge `γ ≡ 1`: `1 + γ^code_{Q′}`, the step charge whose cost is the code length
    of each production in the second law's code. Otherwise a data family or a fixed positive charge.
    Hand-back: the charge (at least `γ`, so positive) re-enters only by CHARGE (`price(charge=…)`), read as a
    fixed positive charge (ARCHITECTURE.md, "What the program hands back").
    """
    g = other.grammar
    gamma = np.ones(len(g.productions)) if charge is None else _data_charge(g, charge)
    return g.production_map(gamma - common.log_output(other))


def cross_entropy(priced: Any, other: Any, start: str | None = None, charge: Any = None) -> float:
    """`𝔼_P[s_{Q′}] = 𝔼_P[Γ_{γ+γ^code_{Q′}}] − 𝔼_P[Γ_γ] = H(s) + KL_s(P ‖ Q′)` (II.36(b)′), in nats.

    The expected code length of a derivation of `P` in the code of the second law `Q′`, read as the cross
    expected charge of the code-length charge on `γ` less that of `γ`; the same number at every positive
    `γ` (II.36(b)′ holds at every positive charge; `charge=None` is the unit charge, where `𝔼_P[Γ_γ] = 𝔼_P|τ|`).
    Lean: `PricedGrammars.LawVisitation.treeDivergence_eq_sum_visits_codeLength` (the cross expected
    charge of `1 + γ^code_{Q′}` as visit-weighted row means, and the divergence as that minus the expected size
    and the entropy); at a general charge the book's II.36(b)′ and II.43(c), `PricedGrammars.Book.ChapterII.expectedCharge_add_codeStat_eq_add_treeDivergence`, `PricedGrammars.Book.ChapterII.treeDivergence_eq_sum_visits_codeLengthChargeOn`.
    """
    common.same_skeleton(priced, other)
    g = priced.grammar
    gamma = np.ones(len(g.productions)) if charge is None else _data_charge(g, charge)
    # the difference of the two expected charges is linear in the charge: read at once, it keeps its digits at a large γ
    code = code_length_charge(other, gamma).array - gamma if charge is None else -common.log_output(other)
    v = systems.visitation(g, common.output(priced), common.start_index(g, start))
    return float(v @ common.row_average(g, common.output(priced), code))


FROZEN_REMEDY = "a component-supplied charge is read as the frozen values it supplied: pass them as a fixed charge"


def own_charge(priced: Any) -> np.ndarray:
    """The pricing's own charge per production, to be read on the whole grammar; `Refused` where a value lies
    below the smallest double (a component family's charge, which the pricing holds in logarithms)."""
    gamma = priced.charge.array
    if not np.all(gamma > 0):
        raise Refused(f"the pricing's charge at production {priced.grammar.productions[int(np.argmin(gamma))].key} "
                              "lies below the smallest double and cannot be read on the whole grammar: give a charge")
    return gamma


def _data_charge(grammar: Grammar, charge: Any) -> np.ndarray:
    """A positive charge per production from a data family or fixed values."""
    if charge is None:
        raise InvalidArgument("give the second charge (a charge family or a fixed positive charge)")
    return charges.require_data(charge, grammar, "a cross-reading", remedy=FROZEN_REMEDY).values
