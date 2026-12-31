"""Share softmax coordinates and temperature (G46, G52).

Share logits `η` (one real per production) map onto the open share simplex by

    σ(η)_p = n_R e^{η_p} / Σ_{q∈R} e^{η_q}.

The only flat directions are per-rule constant shifts (the gauge): `σ(η) = σ(η')` iff `η' − η` is
constant on each rule. `to_logits` returns the representative with `Σ_{q∈R} e^{η_q} = 1`.

The temperature family of a share vector `m` about a base `m⁰` (default equal shares), `T > 0`, is

    m^T_p = n_R m⁰_p (m_p/m⁰_p)^{1/T} / Σ_{q∈R} m⁰_q (m_q/m⁰_q)^{1/T},

that is, logits `η = ln m⁰ + (ln m − ln m⁰)/T` (VI.D8). It is a strictly positive share vector at
every `T > 0`, equals `m` at `T = 1`, and tends to `m⁰` as `T → ∞`. It acts on shares, not on the
output rows of the law; on the whole derivation law the analogue is the escort at order `β`
(`laws.escort`).

## Implements
G46 (VI.18), G52 (VI.25(a),(b)).

## Scope
Computed in logs. As `T → 0` the shares tend to a face of the simplex, which is not a share vector
(VI.25(c)); a share that underflows to zero in double precision is refused, never floored. The
chart dependence of VI.25(e) is not touched: shares are read at the charge of the pricing given.
"""

from __future__ import annotations

from typing import Any

import numpy as np

from .. import chart
from ..errors import InvalidArgument
from ..grammar import Grammar, ProductionMap
from ..priced import PricedGrammar, priced_of
from ..systems import log_row_sum
from .frame import read_positive, read_pricing, require_one_charge
from .inputs import read_grammar, real_number


def softmax_shares(grammar: Grammar, logits: Any) -> np.ndarray:
    """`σ(η)`: the share vector of the logits (an array, `{rule: [η…]}` or `{(rule, i): η}`)."""
    grammar = read_grammar(grammar)
    eta = chart.per_production(grammar, logits, "logits")
    _require_finite(eta)
    r = grammar.prod_rule
    shares = np.exp(eta - log_row_sum(eta, r, len(grammar.rules))[r]) * grammar.n[r]
    _require_positive(grammar, shares, "the logits")
    return shares


def center_logits(grammar: Grammar, logits: Any) -> np.ndarray:
    """The gauge representative of the logits: shifted per rule so that `Σ_{q∈R} e^{η_q} = 1`."""
    grammar = read_grammar(grammar)
    eta = chart.per_production(grammar, logits, "logits")
    _require_finite(eta)
    return eta - log_row_sum(eta, grammar.prod_rule, len(grammar.rules))[grammar.prod_rule]


def to_logits(priced: PricedGrammar) -> ProductionMap:
    """The logits `η_p = ln(m_p/n_R)` of a pricing's shares, in the gauge `Σ_{q∈R} e^{η_q} = 1`."""
    priced = read_pricing(priced)
    g = priced.grammar
    return g.production_map(priced.shares.log - np.log(g.n[g.prod_rule]))


def from_logits(priced: PricedGrammar, logits: Any) -> PricedGrammar:
    """The pricing at the shares `σ(η)`, on the skeleton and at the charge of `priced`, re-solved."""
    priced = read_pricing(priced)
    return priced.with_shares(softmax_shares(priced.grammar, logits))


def temper(priced: PricedGrammar, T: float, toward: Any = None) -> PricedGrammar:
    """The share softmax at temperature `T > 0` about `toward` (None: equal shares; or a pricing or shares).

    `T = 1` returns the shares; `T → ∞` the base (`math.inf` is accepted and returns it). `priced` and `toward`
    may be records: a masked `Estimate` is tempered on its support, and is refused as `toward` (the base's shares
    are strictly positive).
    """
    priced = read_pricing(priced)
    T = real_number(T, "the temperature", finite=False)
    if not T > 0:
        raise InvalidArgument(f"the temperature must be positive, got {T}")
    g = priced.grammar
    log_m = np.array(priced.shares.log)
    log_base = np.log(_base(priced, toward))
    eta = log_base + (log_m - log_base) / T
    shares = softmax_shares(g, eta)
    _require_positive(g, shares, f"T = {T:g}")
    return priced.with_shares(shares)


def _base(priced: PricedGrammar, toward: Any) -> np.ndarray:
    if toward is None:
        return np.ones(len(priced.grammar.productions))
    if not isinstance(priced_of(toward), PricedGrammar):
        return chart.shares_array(priced.grammar, toward)
    base = read_positive(toward, "the base of a temperature family (VI.D8)")
    require_one_charge(priced, base)
    return base.shares.array


def _require_finite(eta: np.ndarray) -> None:
    if not np.all(np.isfinite(eta)):
        raise InvalidArgument("logits must be finite and given for every production")


def _require_positive(grammar: Grammar, shares: np.ndarray, what: str) -> None:
    bad = np.flatnonzero(~(np.isfinite(shares) & (shares > 0)))
    if bad.size:
        key = grammar.productions[int(bad[0])].key
        raise InvalidArgument(
            f"{what}: the share of production {key} underflows to zero in double precision; "
            "a face of the simplex is a limit, not a share vector (G52)"
        )
