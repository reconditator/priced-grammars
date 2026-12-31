"""Shared readings of a priced grammar for the measurement modules.

Every measurement reads the law through the pricing coordinates `(m, Γ̄, Γ̄(·))`:

    P(p|R) = m_p Γ̄(R) / (n_R Γ̄(p)),        M(R, S) = Σ_p P(p|R) c_p(S),

and the expectations of a statistic are linear solves in `I − M` (II.1(e), II.2; `systems.neumann`,
`systems.visitation`). The helpers here read the pricing output from `(m, Γ̄, Γ̄(·))` and the caller's
arguments (a start rule, a statistic, a second pricing on the same skeleton).

Two pricings are read on one skeleton by `two_pricings` (II.D14): the same skeleton, or the first the
pricing of an admissible mask of the second's skeleton (the mask case), recognised from the two grammars
(`mask_positions`) and computed on the mask's restriction, where the first law is positive.

## Implements
II.1(e), II.2 (the pricing output and its mean matrix as measurement inputs); II.D1 (priced
averages `⟨g⟩_R`); II.D3, II.5 (the row covariance `Cov_R(y, z)` of two values per production); II.D14 (a second pricing on one skeleton, the mask case included).

## Scope
Internal: no public names. A statistic is a real value per production, given whole.
"""

from __future__ import annotations

import math
from collections.abc import Mapping
from dataclasses import dataclass
from typing import Any

import numpy as np

from .. import graph, systems
from ..certify import up
from ..derivation import Derivation, of_another_grammar
from ..errors import InvalidArgument, ScfgError, Undecided, UnknownName, Unrepresentable, WrongType
from ..grammar import Grammar

LOG_MAX = math.log(np.finfo(float).max)  # ln of the largest double
TINY = float(np.finfo(float).tiny)  # the smallest normal double: a value below it has lost digits, or is zero
NEAR = 0.5  # exponents at most this large are read through `expm1` and `log1p`
SERIES = 1e-2  # log-ratios at most this large are read through the series of `e^z − 1 − z`
TILT_STEPS = 50  # Newton steps of `tilted_mean` (it settles in a few)


def output(priced: Any) -> np.ndarray:
    """`P(p|R) = m_p Γ̄(R) / (n_R Γ̄(p))`, from the pricing coordinates: a pricing's own `probabilities`
    when it has them (formed in logs, so a cut pricing whose `Γ̄` lies below the smallest double reads
    right), else the formula."""
    own = getattr(priced, "probabilities", None)
    if own is not None:
        return np.array(own.array)
    g = priced.grammar
    r = g.prod_rule
    m = priced.shares.array
    solved_charge = priced.solved_charge.array
    prod_solved_charge = priced.solved_charge_through.array
    return m * solved_charge[r] / (g.n[r] * prod_solved_charge)


def log_output(priced: Any) -> np.ndarray:
    """`ln P(p|R) = ln m_p + ln Γ̄(R) − ln n_R − ln Γ̄(p)`, summed in logs (no underflow): the pricing's
    own `probabilities.log`, which keeps the digits of a probability below the smallest double."""
    log_P = getattr(priced.probabilities, "log", None)
    if log_P is not None:
        return np.array(log_P)
    g = priced.grammar
    r = g.prod_rule
    return logs(priced.shares) + logs(priced.solved_charge)[r] - np.log(g.n[r]) - logs(priced.solved_charge_through)


def logs(values: Any) -> np.ndarray:
    """The logarithms of a map of positive values: its own `.log` where it holds one (a share, or a cut pricing's
    solved charge, below the smallest double keeps its digits there), else those of its floats."""
    held = getattr(values, "log", None)
    return np.log(values.array) if held is None else np.array(held)


def log_row_bounds(priced: Any) -> tuple[np.ndarray, np.ndarray]:
    """`ln P_lo ≤ ln P ≤ ln P_hi` at every production for the EXACT pricing output (II.34(c)): `bracket.row_bounds`.
    `Undecided` when the solve found no checked supersolution."""
    from ..bracket import row_bounds  # at this module's rank in the import order

    rows = row_bounds(priced)
    return rows.log_lo, rows.log_hi


def powered_sum_upper(priced: Any, beta: float, s: int) -> float:
    """A certified upper end of `Y_β(s) = Σ_τ P(τ)^β`, `β ≥ 0`, for the exact pricing output: the powered system at
    the upper row bounds, rounded up. `inf` where the sum diverges or is not certified finite; at `β = 0` it is the
    number of derivations from `s`, read off the skeleton."""
    g = priced.grammar
    if beta == 0 and cyclic_components(g, reach(g, s)):
        return math.inf
    try:
        log_coef = up(beta * log_row_bounds(priced)[1]) if beta > 0 else np.zeros(len(g.productions))
        log_sum = float(systems.certified_least_solution(g, log_coef, targets=[s]).upper[s])
    except Undecided:
        return math.inf
    with np.errstate(over="ignore"):
        return float(up(up(np.exp(log_sum))))


def row_sum(grammar: Grammar, values: np.ndarray) -> np.ndarray:
    """`Σ_{p∈R} values(p)` at every rule."""
    return np.bincount(grammar.prod_rule, values, minlength=len(grammar.rules))


def row_average(grammar: Grammar, P: np.ndarray, values: np.ndarray) -> np.ndarray:
    """The priced average `⟨g⟩_R = Σ_{p∈R} P(p|R) g(p)` (II.D1)."""
    return row_sum(grammar, P * values)


def divergence_terms(P: np.ndarray, log_ratio: np.ndarray, Q: np.ndarray) -> np.ndarray:
    """`P ln(P/Q) − P + Q ≥ 0`, term by term, from `log_ratio = ln(P/Q)`: over two rows of one total the sum is
    `Σ P ln(P/Q)`, and no term cancels another. Where the two are near, the term is `P (d + e^{−d} − 1)` at
    `d = ln(P/Q)`, read by its series `P (d²/2 − d³/6 + …)`: it keeps its digits however near they are."""
    near = np.abs(log_ratio) <= SERIES
    with np.errstate(under="ignore"):
        far = P * np.where(near | (P == 0), 0.0, log_ratio) - P + Q
        return np.where(near, P * _past_the_tangent(np.where(near, -log_ratio, 0.0)), np.maximum(far, 0.0))


def _past_the_tangent(z: np.ndarray) -> np.ndarray:
    """`e^z − 1 − z`, by its series where `|z|` is small."""
    near = np.abs(z) <= SERIES
    x = np.where(near, z, 0.0)
    series = x * x * (1 / 2 + x * (1 / 6 + x * (1 / 24 + x * (1 / 120 + x * (1 / 720 + x / 5040)))))
    return np.where(near, series, np.expm1(z) - z)


def row_divergence(grammar: Grammar, log_P: np.ndarray, log_Q: np.ndarray, dropped: np.ndarray | None = None) -> np.ndarray:
    """`KL_R(P ‖ Q) = Σ_{p∈R} P(p|R) ln(P(p|R)/Q(p|R))` at every rule, as a sum of nonnegative terms
    (`divergence_terms`). `P`'s rows sum to one; `dropped` is the mass `Q` gives in each rule to productions that are
    not listed (none by default)."""
    with np.errstate(under="ignore"):
        rows = row_sum(grammar, divergence_terms(np.exp(log_P), log_P - log_Q, np.exp(log_Q)))
    return rows if dropped is None else rows + dropped


def row_mean(priced: Any, values: np.ndarray) -> np.ndarray:
    """`⟨g⟩_R` at every rule under the pricing's own rows: `row_average`, with the product `P(p|R) g(p)` formed in
    logarithms where the probability lies below the smallest normal double (a dear production's charge can outweigh
    a chance of `1e-400`)."""
    P, log_P = output(priced), log_output(priced)
    terms = P * values
    low = P < TINY
    if low.any():
        with np.errstate(divide="ignore", under="ignore"):
            terms[low] = np.sign(values[low]) * np.exp(log_P[low] + np.log(np.abs(values[low])))
    return row_sum(priced.grammar, terms)


def solved(priced: Any, source: np.ndarray) -> np.ndarray:
    """`(I − M)^{-1} source` at every rule: the expectation of an additive statistic whose row values are `source`
    (II.5). Where a probability lies below the smallest normal double the mean matrix has lost it, and the system is
    solved in logarithms (`systems.log_resolvent`), the positive and the negative part of the source apart."""
    g = priced.grammar
    if not np.any(output(priced) < TINY):
        return systems.neumann(g, output(priced), source)
    log_P = log_output(priced)
    with np.errstate(divide="ignore", over="ignore", under="ignore"):
        above, below = (np.exp(systems.log_resolvent(g, log_P, np.log(np.maximum(side * source, 0.0))))
                        for side in (1.0, -1.0))
    return above - below


def visited(priced: Any, s: int, values: np.ndarray) -> np.ndarray:
    """`v_s(R) · values(R)` at every rule, for `values` in `[0, ∞]`; `0` at a rule `s` does not reach, whatever its
    value. The visits of a rule reached with a chance below the smallest normal double are read in logarithms."""
    g = priced.grammar
    v = systems.visitation(g, output(priced), s)
    reached = reach(g, s)
    with np.errstate(invalid="ignore"):
        out = np.where(reached, v * values, 0.0)
    for R in np.flatnonzero(reached & (v < TINY) & (values > 0)):
        unit = np.full(len(g.rules), -np.inf)
        unit[R] = 0.0
        with np.errstate(over="ignore", under="ignore"):
            out[R] = np.exp(systems.log_resolvent(g, log_output(priced), unit)[s] + np.log(values[R]))
    return out


def centred(grammar: Grammar, P: np.ndarray, values: np.ndarray) -> np.ndarray:
    """`g(p) − ⟨g⟩_R` at every production. The mean is taken of the distances to the row's most probable
    production, not of the values: where the values of a row are large and close together their
    differences keep their digits, and equal values give exactly zero."""
    rule_of = grammar.prod_rule
    order = np.argsort(P, kind="stable")
    reference = np.empty(len(grammar.rules))
    reference[rule_of[order]] = values[order]  # the last written stays: the most probable production
    apart = values - reference[rule_of]
    return apart - (row_average(grammar, P, apart) / row_sum(grammar, P))[rule_of]


def row_covariance(priced: Any, first: np.ndarray, second: np.ndarray) -> np.ndarray:
    """`Cov_R(y, z) = Σ_p P(p|R) (y_p − ⟨y⟩_R)(z_p − ⟨z⟩_R)` at every rule, from the centred values, each
    weighted by `√P` before the product: a square past the largest double is met only where the
    covariance itself is."""
    g = priced.grammar
    P = output(priced)
    root = np.exp(0.5 * log_output(priced))
    with np.errstate(over="ignore", invalid="ignore", under="ignore"):
        a = root * centred(g, P, first)
        b = a if second is first else root * centred(g, P, second)
        return row_sum(g, a * b)


def log_mean_exp(grammar: Grammar, log_weights: np.ndarray, exponents: np.ndarray,
                 means: np.ndarray | None = None) -> np.ndarray:
    """`ln Σ_{p∈R} w_p e^{z_p}` at every rule, for weights `w` summing to one over each row (`w = e^{log_weights}`).

    Where every `|z_p|` of a row is at most `NEAR`, as `log1p(⟨z⟩_R + Σ_p w_p (e^{z_p} − 1 − z_p))`: the sum
    is then within rounding of one, and this form keeps the digits of its logarithm, which a caller divides by the
    small number the `z_p` carry. `means` is `⟨z⟩_R` where the caller holds it with more digits than the average of
    the `z_p` has (a divergence, whose terms cancel). Elsewhere with the largest term factored out."""
    rule_of, size = grammar.prod_rule, len(grammar.rules)
    widest = np.zeros(size)
    np.maximum.at(widest, rule_of, np.abs(exponents))
    near = widest <= NEAR
    terms = log_weights + exponents
    top = np.full(size, -np.inf)
    np.maximum.at(top, rule_of, terms)
    with np.errstate(under="ignore"):
        far = top + np.log(row_sum(grammar, np.exp(terms - top[rule_of])))
        small = np.where(near[rule_of], exponents, 0.0)
        weights = np.exp(log_weights)
        first = np.where(near, row_average(grammar, weights, small) if means is None else means, 0.0)
        return np.where(near, np.log1p(first + row_average(grammar, weights, _past_the_tangent(small))), far)


def tilted_mean(grammar: Grammar, log_P: np.ndarray, statistic: np.ndarray, tilt: float, log_total: np.ndarray,
                s: int, row_means: np.ndarray | None = None) -> float:
    """`ln 𝔼[e^{δ X^t_s}]/δ` for a small `δ = tilt ≠ 0` and the statistic `t`: the cumulant generating function of
    `X^t` over its argument, `𝔼[X^t_s]` as `δ → 0`. `log_total` is `ln 𝔼[e^{δ X^t_R}]` at every rule, the certified
    least solution of its polynomial system, finite at `s`. `row_means` is `⟨t⟩_R` where the caller holds it with
    more digits than the average of `t` has (a divergence, whose terms cancel).

    `log_total[s]/δ` divides the rounding of a number near zero by `δ`. With `u(R) = ln 𝔼[e^{δ X^t_R}]/δ` the same
    system reads `u(R) = ln(Σ_p P(p|R) e^{δ (t_p + Σ_S c_p(S) u(S))})/δ`, whose terms are of the size of `u`: it is
    solved by Newton's method from the mean, and read where every exponent is at most `NEAR`; elsewhere
    `|log_total|` is of the order of one and the quotient has its digits."""
    P = np.exp(log_P)
    quotient = float(log_total[s] / tilt)
    C = grammar.C_sparse
    if row_means is None:
        row_means = row_average(grammar, P, statistic)
    u = systems.neumann(grammar, P, row_means)
    for _ in range(TILT_STEPS):
        below = C @ u
        z = tilt * (statistic + below)
        if not np.max(np.abs(z)) <= NEAR:
            return quotient
        log_row = log_mean_exp(grammar, log_P, z, tilt * (row_means + row_average(grammar, P, below)))
        step = systems.neumann(grammar, np.exp(log_P + z - log_row[grammar.prod_rule]), log_row / tilt - u)
        u = u + step
        if np.max(np.abs(step)) <= 1e-15 * float(np.max(np.abs(u))):
            break
    # the certified solve decides which fixed point is the least one: the two agree within its rounding
    agrees = abs(tilt * u[s] - log_total[s]) <= 1e-9 * max(1.0, abs(float(log_total[s])))
    return float(u[s]) if agrees else quotient


def representable(values: np.ndarray, what: str) -> np.ndarray:
    """`values`, refused (`Unrepresentable`) when one of them lies past the largest double."""
    if not np.all(np.isfinite(values)):
        raise Unrepresentable(
            f"{what} lies past the largest double (1.8e308) at some rule: give the statistic, or the charge, in a "
            "larger unit (divide every value by one constant)",
            target=math.inf, reached=float(np.finfo(float).max), parameter=math.nan, refused_at=math.nan)
    return values


def exponential(log_value: float, what: str, instead: str) -> float:
    """`e^{log_value}`, refused (`Unrepresentable`) past the largest double; `instead` names the call that
    returns the logarithm. The error's numbers are logarithms: `target` that of the value, `reached` that of
    the largest double."""
    if log_value > LOG_MAX:
        raise Unrepresentable(
            f"{what} is e^{log_value:.6g}, past the largest double (e^{LOG_MAX:.6g}): read its logarithm, {instead}",
            target=log_value, reached=LOG_MAX, parameter=LOG_MAX, refused_at=log_value)
    return math.exp(log_value)


def start_index(grammar: Grammar, start: str | None) -> int:
    """The index of `start` (the grammar's start when None)."""
    if start is None:
        return grammar.start_index
    if not isinstance(start, str):
        raise WrongType(f"start: a rule name, or None for the grammar's own start, got {start!r}")
    return grammar.rule_index(start)


def number(value: Any, what: str) -> float:
    """`value` as a float (an infinity allowed); refused unless it is a real number, `nan` included."""
    try:
        out = math.nan if isinstance(value, (str, bytes)) else float(value)
    except (TypeError, ValueError, OverflowError):
        out = math.nan
    if math.isnan(out):
        refusal = InvalidArgument if isinstance(value, (float, np.floating)) else WrongType
        raise refusal(f"{what}: a real number, got {value!r}")
    return out


def real(value: Any, what: str) -> float:
    """`value` as a finite float."""
    out = number(value, what)
    if math.isinf(out):
        raise InvalidArgument(f"{what}: a finite real number, got {value!r}")
    return out


def whole(value: Any, what: str, least: int = 0) -> int:
    """`value` as an int of at least `least`; a float is read when it is whole (`3.0`), `nan` is refused."""
    if isinstance(value, (bool, np.bool_)):
        raise WrongType(f"{what}: an integer at least {least}, got {value!r}")
    if not isinstance(value, (int, np.integer)):
        value = number(value, what)
    if value < least or value == math.inf or value != math.floor(value):
        raise InvalidArgument(f"{what}: an integer at least {least}, got {value!r}")
    return int(value)


def reals(values: Any, what: str) -> np.ndarray:
    """A new float array of the caller's `values`; refused unless all are real numbers, `nan` included."""
    try:
        array = np.array(values, dtype=float)
    except (TypeError, ValueError):
        raise WrongType(f"{what}: real numbers, got {values!r}") from None
    if np.isnan(array).any():
        raise InvalidArgument(f"{what}: nan is not a value")
    return array


def given_law(grammar: Grammar, law: Any) -> np.ndarray:
    """A caller's law as one value per production, `nan` at the rules it gives no row for (`chart.per_production`)."""
    from ..chart import per_production  # the chart sits above this module in the import order

    return per_production(grammar, law, "law")


def reach(grammar: Grammar, start: int) -> np.ndarray:
    """Boolean mask of the rules reachable from `start` (the start included)."""
    return graph.reachable(grammar.C_sparse, grammar.prod_rule, len(grammar.rules), start)


def cyclic_components(grammar: Grammar, reachable: np.ndarray) -> list[tuple[int, ...]]:
    """The cyclic components of the condensation whose rules are reachable (bottom-up order)."""
    return [c.rules for c in grammar.condensation if c.cyclic and reachable[c.rules[0]]]


def component_key(grammar: Grammar, rules) -> tuple[str, ...]:
    """A component's key: its rule names in the order the condensation lists them (`rules[0]` any of its rules)."""
    return tuple(grammar.rules[r] for r in grammar.condensation[int(grammar.component_of[int(rules[0])])].rules)


def cyclic_pieces(grammar: Grammar, reachable: np.ndarray) -> list:
    """The same components as `systems.Piece`s: their rules, productions and inside references, sliced."""
    return [piece for piece in systems.pieces(grammar) if piece.cyclic and reachable[piece.rules[0]]]


def statistic(priced: Any, values: Any, what: str = "statistic") -> np.ndarray:
    """One real value per production (II.D3).

    `None` is the priced grammar's own charge `γ` (accumulated charge); `"size"` is `f ≡ 1`; else a
    `{(rule, i): f}` mapping naming every production, or an array over productions.
    """
    g = priced.grammar
    if values is None:
        return priced.charge.array.copy()
    if isinstance(values, str):
        if values == "size":
            return np.ones(len(g.productions))
        raise InvalidArgument(f"{what}: unknown name {values!r} (use None, 'size' or values)")
    if isinstance(values, Mapping):
        missing = [p.key for p in g.productions if p.key not in values]
        if missing:
            raise InvalidArgument(f"{what}: give a value for every production; missing {missing}")
        extra = [k for k in values if k not in g.production_positions]
        if extra:
            raise UnknownName(extra[0], g.production_positions, f"production in {what}")
        array = reals([values[p.key] for p in g.productions], what)
    elif isinstance(values, (np.ndarray, list, tuple)):
        array = reals(values, what)
        if array.shape != (len(g.productions),):
            raise InvalidArgument(f"{what}: expected {len(g.productions)} values, one per production")
    else:
        raise WrongType(f"{what}: expected None, 'size', a mapping or an array, got {values!r}")
    if not np.all(np.isfinite(array)):
        raise InvalidArgument(f"{what}: every value must be finite")
    return array


def skeleton(grammar: Grammar) -> tuple:
    """The skeleton of a grammar: rule names, start, and per production its rule and referenced rules.

    The skeleton forgets tokens, costs and labels (II.D14 allows any charges on one skeleton): what
    remains of a production is the rule it belongs to and the rules its body references, in order.
    """
    return (
        tuple(grammar.rules),
        grammar.start,
        tuple((p.rule, p.index, p.refs) for p in grammar.productions),
    )


def same_skeleton(p: Any, q: Any) -> None:
    """Raise unless the two priced grammars are on one skeleton (rules, start, productions' references)."""
    if skeleton(p.grammar) != skeleton(q.grammar):
        raise InvalidArgument("the two pricings must be on one skeleton (the same rules and references)")


def a_derivation(value: Any) -> Derivation:
    """`value`, refused unless it is a `Derivation`."""
    if not isinstance(value, Derivation):
        raise WrongType(f"a derivation is a Derivation, as sample() draws and parse() returns, got {value!r}")
    return value


def log_output_at(priced: Any, derivation: Any) -> list[float]:
    """`ln P(p_u|R_u)` at every node of a derivation of this grammar."""
    g = priced.grammar
    log_P = log_output(priced)
    out = []
    for node in a_derivation(derivation).nodes():
        key = node.production.key
        if key not in g.production_positions or g.production(*key) != node.production:
            raise InvalidArgument(of_another_grammar(g, node.production))
        out.append(float(log_P[g.production_positions[key]]))
    return out


# -- two pricings on one skeleton, the mask case included (II.D14) ------------------------------------


@dataclass(frozen=True, eq=False)
class TwoPricings:
    """Two pricings `P`, `Q` read on one skeleton (II.D14), the mask case included.

    `frame` is the pricing `P` itself and every computation runs on its grammar: in the mask case that
    grammar is the mask's restriction (the preconditioned support of `P`, I.23(b)), so the systems are
    solved through the productions `P` uses, exactly where `P` is positive, and nothing is divided by a
    zero probability. `log_P` and `log_Q` are `ln P(p|R)` and `ln Q(p|R)` at the frame's productions
    (`Q`'s values read at the positions they correspond to on the full skeleton). `full` is the full
    skeleton (`Q`'s grammar); `positions[k]` is the full position of frame production `k` and
    `rule_positions[j]` the full index of frame rule `j`; `dropped[j]` is the mass `Q` gives to the productions of
    that rule the mask removed (all three None when both pricings are on one grammar).
    """

    frame: Any
    log_P: np.ndarray
    log_Q: np.ndarray
    full: Grammar
    positions: np.ndarray | None = None
    rule_positions: np.ndarray | None = None
    dropped: np.ndarray | None = None

    @property
    def masked(self) -> bool:
        """True in the mask case: `P` is the pricing of a mask of `Q`'s skeleton."""
        return self.positions is not None

    @property
    def grammar(self) -> Grammar:
        """The grammar both laws are read on: the frame's."""
        return self.frame.grammar

    def start(self, start: str | None) -> int:
        """The frame index of the start rule named on the full skeleton; refused where `P` reaches no
        derivation (a rule the mask pruned)."""
        s = start_index(self.full, start)
        if not self.masked:
            return s
        name = self.full.rules[s]
        if name not in self.grammar.rule_positions:
            raise InvalidArgument(f"the first pricing is a mask that pruned rule {name!r}: it has no derivation "
                                  "from there (II.D14: its visitation vanishes on the rules the mask cuts off)")
        return self.grammar.rule_index(name)

    def lift(self, values: np.ndarray, fill: float) -> np.ndarray:
        """Per-rule frame values placed on the full skeleton's rules, `fill` at the rules the mask pruned."""
        if not self.masked:
            return values
        out = np.full(len(self.full.rules), fill, dtype=float)
        out[self.rule_positions] = values
        return out

    def node_positions(self, derivation: Any) -> np.ndarray:
        """The frame position of every node's production. A derivation of the full skeleton is read
        through the correspondence; one using a masked production is refused (`P(τ) = 0` there)."""
        g = self.grammar
        back = None
        if self.masked:
            back = np.full(len(self.full.productions), -1)
            back[self.positions] = np.arange(len(self.positions))
        out = []
        for node in a_derivation(derivation).nodes():
            prod = node.production
            key = prod.key
            if key in g.production_positions and g.production(*key) == prod:
                out.append(g.production_positions[key])
                continue
            full = self.full
            if back is not None and key in full.production_positions and full.production(*key) == prod:
                k = int(back[self.full.production_positions[key]])
                if k < 0:
                    raise InvalidArgument(f"the derivation uses {key}, a production the mask removed: it has "
                                          "probability zero under the first pricing (II.D14)")
                out.append(k)
                continue
            raise InvalidArgument(of_another_grammar(g, prod))
        return np.asarray(out, dtype=int)


def two_pricings(p: Any, q: Any) -> TwoPricings:
    """Read `P = p` and `Q = q` on one skeleton (II.D14): the same skeleton, or `p` the pricing of an
    admissible mask of `q`'s skeleton (`mask_positions`); refused otherwise. In the mask case `Q` must be
    strictly positive (its logarithms finite)."""
    if skeleton(p.grammar) == skeleton(q.grammar):
        return TwoPricings(p, log_output(p), log_output(q), q.grammar)
    positions = mask_positions(p.grammar, q.grammar)
    if positions is None and mask_positions(q.grammar, p.grammar) is not None:
        raise InvalidArgument("the second pricing is the pricing of a mask of the first's skeleton: a mask pricing "
                              "enters only as the first law, the second being strictly positive (II.D14)")
    if positions is None:
        raise InvalidArgument("the two pricings must be on one skeleton (the same rules and references), or the "
                              "first be the pricing of a mask of the second's skeleton (II.D14; a mask is "
                              "recognised by its rules and production bodies, kept in order, and two equal "
                              "bodies in one rule leave it ambiguous)")
    log_Q = log_output(q)
    if not np.all(np.isfinite(log_Q)):
        raise InvalidArgument("the second pricing must be strictly positive (II.D14)")
    rule_positions = np.array([q.grammar.rule_index(r) for r in p.grammar.rules], dtype=int)
    removed = np.ones(len(log_Q), dtype=bool)
    removed[positions] = False
    dropped = row_sum(q.grammar, np.where(removed, output(q), 0.0))[rule_positions]
    return TwoPricings(p, log_output(p), log_Q[positions], q.grammar, positions, rule_positions, dropped)


def mask_positions(restricted: Grammar, full: Grammar) -> np.ndarray | None:
    """The full position of every production of `restricted` when `restricted` is a mask of `full`, else None.

    A mask (VII.D8) keeps the surviving productions with their rule and body (tokens and references) in
    their relative order within each rule, renumbered, and prunes the rules the start no longer reaches
    (`Grammar.restricted`). So the correspondence is read off the two grammars: within each rule the
    restriction's bodies are embedded in the full rule's bodies, in order. The embedding must be unique
    (two equal bodies in one rule make the reading ambiguous: refused, as None), and masking the
    productions it leaves out of `full` must give exactly `restricted`'s rules and bodies. Charges, costs
    and labels are not compared (II.D14: any charges on one skeleton). The mask's change record carries
    the same correspondence; it is not needed, since the bodies determine it.
    """
    if restricted.start != full.start or len(restricted.productions) >= len(full.productions):
        return None
    if any(r not in full.rule_positions for r in restricted.rules):
        return None
    positions = np.empty(len(restricted.productions), dtype=int)
    for rule in restricted.rules:
        small = restricted.rule(rule)
        large = full.rule(rule)
        bodies = [p.body for p in large]
        left = _embed([p.body for p in small], bodies)
        right = _embed([p.body for p in reversed(small)], bodies[::-1])
        if left is None or right is None:
            return None
        right = [len(bodies) - 1 - k for k in reversed(right)]
        if left != right:
            return None
        for p, k in zip(small, left):
            positions[restricted.production_positions[p.key]] = full.production_positions[large[k].key]
    keep = np.zeros(len(full.productions), dtype=bool)
    keep[positions] = True
    try:
        again, _ = full.restricted(keep)
    except ScfgError:
        return None
    same = again.rules == restricted.rules and all(
        a.body == b.body for a, b in zip(again.productions, restricted.productions)
    )
    return positions if same and len(again.productions) == len(restricted.productions) else None


def _embed(small: list, large: list) -> list[int] | None:
    """The leftmost order-preserving embedding of `small` in `large` (by equality), else None."""
    out, k = [], 0
    for item in small:
        while k < len(large) and large[k] != item:
            k += 1
        if k == len(large):
            return None
        out.append(k)
        k += 1
    return out
