"""The counting function `ν(x)` and the discovery bounds (II.D8's `ν`; II.17(a), II.18(a), II.19).

`counting_function` counts the derivations of probability at least `1/x` by enumerating their
log-probabilities rule by rule, bottom-up over the condensation, pruned at the threshold; `discovery_bounds`
reads II.18(a)'s bounds on `𝔼 U(N)` and encloses II.17(a)'s exact sum by the same enumeration. A piece of
`measure.counting_sequence`, which re-exports every name here: the mathematics, the Lean names and the scope
are in that module's docstring.
"""

from __future__ import annotations

import math
import sys
from dataclasses import dataclass
from typing import Any

import numpy as np

from ..certify import U, down, up
from ..errors import InvalidArgument, Refused
from ..grammar import Grammar
from ..systems import pieces
from . import common

COUNT_LIMIT = 10_000_000  # the most derivations the enumeration of `ν(x)` lists from one rule
WORK_LIMIT = 100 * COUNT_LIMIT  # and the most entries it forms over all its passes
TIE = 1e-12  # relative: a derivation whose `ln P(τ)` is within `TIE · max(1, ln x)` of `−ln x` counts as on the line
EXPECTED_HORIZON = 64  # `discovery_bounds` encloses `𝔼 U(N)` from the derivations of probability `≥ 1/(64 N)`


def _masses_above(g: Grammar, log_P: np.ndarray, s: int, log_x: float,
                  slack: np.ndarray | None = None) -> tuple[np.ndarray, np.ndarray]:
    """`(ln P(τ), e(τ))` for the derivations from `s` with `ln P(τ) ≥ −ln x` (to within `TIE`), the likeliest first:
    one pair of arrays per rule, bottom-up over the condensation, a cyclic component iterated until no array grows. A
    sub-derivation is at least as likely as the whole, so pruning every partial product at the threshold loses
    nothing; every array has at most `x(1 + TIE)` entries, and most have far fewer. `Refused` past `COUNT_LIMIT`
    derivations of one rule, or, at a horizon past it, `WORK_LIMIT` entries in all.

    `slack` bounds, per production, how far `log_P` is from the logarithm of the exact row (zero by default); `e(τ)`
    then bounds how far `ln P(τ)` is from the exact one: the slack of every node, and the rounding of every sum."""
    bound = -(log_x + TIE * max(1.0, abs(log_x)))
    reachable = common.reach(g, s)
    C = g.C_sparse.tocsr()
    slack = np.zeros(len(log_P)) if slack is None else slack
    empty = (np.zeros(0), np.zeros(0))
    found: dict[int, tuple[np.ndarray, np.ndarray]] = {}
    formed, most = 0, WORK_LIMIT if log_x > math.log(COUNT_LIMIT) else math.inf  # at most `x` per rule and pass below

    def count(entries: int) -> None:
        nonlocal formed
        formed += entries
        if entries > COUNT_LIMIT or formed > most:
            raise Refused(f"the enumeration of the derivations of probability at least e^-{log_x:.6g} passes its limit "
                          f"({COUNT_LIMIT} derivations of one rule, {WORK_LIMIT} entries in all): give a smaller horizon")

    def sort(logs: np.ndarray, errors: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
        order = np.argsort(-logs, kind="stable")
        return logs[order], errors[order]

    def join(first: tuple, second: tuple) -> tuple[np.ndarray, np.ndarray]:
        (a, a_error), (b, b_error) = first, second
        if not len(a) or not len(b):
            return empty
        n = np.searchsorted(-b, a - bound, side="right")  # b_j ≥ bound − a_i, b decreasing
        total = int(n.sum())
        count(total)
        idx = np.arange(total) - np.repeat(np.cumsum(n) - n, n)
        logs = np.repeat(a, n) + b[idx]
        return logs, (np.repeat(a_error, n) + b_error[idx] + 2 * U * np.abs(logs)) * (1 + 4 * U)

    def production(p: int) -> tuple[np.ndarray, np.ndarray]:
        if log_P[p] < bound:
            return empty
        out = (log_P[p:p + 1], slack[p:p + 1])
        row = slice(C.indptr[p], C.indptr[p + 1])
        for S, c in zip(C.indices[row], C.data[row]):
            for _ in range(int(c)):
                out = join(out, found.get(int(S), empty))
                if not len(out[0]):
                    return empty
        return sort(*out)

    for piece in pieces(g):
        if not reachable[piece.rules[0]]:
            continue
        rules = [int(R) for R in piece.rules]
        prods = {R: np.flatnonzero(g.prod_rule == R) for R in rules}
        while True:
            fresh = {R: sort(*map(np.concatenate, zip(*[production(int(p)) for p in prods[R]]))) for R in rules}
            for logs, _ in fresh.values():
                count(len(logs))
            grown = any(len(fresh[R][0]) != len(found.get(R, empty)[0]) for R in rules)
            found.update(fresh)
            if not (piece.cyclic and grown):
                break
    return found.get(s, empty)


def counting_function(priced: Any, x: float, start: str | None = None) -> int:
    """`ν(x) = #{τ ∈ Der(s) : P(τ) ≥ 1/x}`, the counting function of the derivation law (II.D8; II.19).

    Karlin's counting function at the horizon `x`: how many derivations are at least `1/x` likely. Counted
    exactly by enumerating their probabilities rule by rule (the module doc); a derivation within `TIE` of the
    line (relative, in logs) counts, so a probability that is exactly `1/x` in the reals is not lost to rounding.
    `ν(x) = 0` for `x < 1`; refused where the enumeration lists more than `COUNT_LIMIT` derivations of a rule (never
    for `x ≤ COUNT_LIMIT`, as `ν(x) ≤ x`), whatever the horizon. II.18(a)'s ceiling `ν(x) ≤ x^β Y_β(s)` at
    `β ∈ (β*, 1)` and II.19's limit `ln ν(x)/ln x → β*` are statements about this function (`PricedGrammars.Book.ChapterII.ae_tendsto_log_distinctCountUpto_discoveryExponent`, `PricedGrammars.Book.ChapterII.limsup_log_countingFunction_eq_discoveryExponent`).
    Hands back nothing (a measurement).
    """
    x = common.real(x, "x")
    if not x > 0:
        raise InvalidArgument(f"the horizon x must be a positive finite real, got {x!r}")
    if x < 1:
        return 0
    g = priced.grammar
    return int(len(_masses_above(g, common.log_output(priced), common.start_index(g, start), math.log(x))[0]))


@dataclass(frozen=True)
class DiscoveryBounds:
    """II.18(a) at `N` draws and an order `β ∈ (β*, 1)`, with II.17(a)'s exact sum enclosed (II.18(a)).

    - `counting`: `ν(N)`; `counting_ceiling`: `N^β Y_β(s) ≥ ν(N)` (rounded up);
    - `lower = (1 − e^{−1}) ν(N) ≤ 𝔼 U(N) ≤ upper = N^β Y_β(s)`; `upper` is `counting_ceiling`, `lower` is a
      float reading: `ν(N)` counts the derivations within `TIE · max(1, ln N)` of the line (in logs), so at
      rounding level it may count one the reals put just below `1/N`;
    - `expected = (lo, hi)`: an enclosure of `𝔼 U(N) = Σ_τ (1 − (1 − P(τ))^N)` (II.17(a)): the sum over the
      derivations of probability at least `1/horizon`, and that sum plus `N` times the mass left out, for the EXACT
      pricing output: every row between its row bounds (II.34(c)), every step rounded outward;
    - `powered_sum`: the certified upper end of `Y_β(s)`; `horizon`: where the enumeration stopped.
    """

    draws: int
    order: float
    counting: int
    counting_ceiling: float
    lower: float
    upper: float
    expected: tuple[float, float]
    powered_sum: float
    horizon: float


def _drawn(masses: np.ndarray, N: int) -> np.ndarray:
    """`1 − (1 − P)^N`, the chance that a derivation of probability `P` is among `N` draws, within `8u` of its size:
    the errors of `N` as a double, of `log1p`, of the product and of `expm1` are each a unit or two, and none is
    enlarged."""
    with np.errstate(divide="ignore"):  # a derivation of probability one is among the draws for sure
        return -np.expm1(float(N) * np.log1p(-masses))


def discovery_bounds(priced: Any, draws: int, beta: float, start: str | None = None,
                     horizon: float | None = None) -> DiscoveryBounds:
    """II.18(a): `(1 − e^{−1}) ν(N) ≤ 𝔼 U(N) ≤ N^β Y_β(s)` at `β ∈ (β*, 1)`, with `𝔼 U(N)` enclosed (II.18(a)).

    `U(N)` is the number of distinct derivations among `N` independent draws from `start`. The lower end is the
    counting function at `N` (`counting_function`, which counts a derivation within `TIE` of the line, so the
    lower end is a float reading, not a bound safe at rounding level), the upper reads the powered sum `Y_β(s) = Σ_τ P(τ)^β` at its
    certified upper bracket; both are II.17(b)'s occupancy bounds read at one law. `expected`
    encloses the exact mean `Σ_τ (1 − (1 − P(τ))^N)` (II.17(a)) by enumerating the derivations of probability
    at least `1/horizon` (default `EXPECTED_HORIZON · N`, or `COUNT_LIMIT` where that is less, and never below `N`):
    every other derivation adds at
    most `N P(τ)`, so at most `N` times the mass left out. The two ends are certified: a probability is read between
    the products of its nodes' row bounds (II.34(c)), with the rounding of every sum. Refused when `β ∉ (0, 1)` or `Y_β(s)` is infinite
    there (at or below the discovery exponent), and where the enumeration lists more than `COUNT_LIMIT` derivations of a
    rule. Hands back nothing (a measurement).
    """
    N = common.whole(draws, "draws", 1)
    if sys.float_info.max < N:
        raise InvalidArgument("the number of draws lies past the largest double (1.8e308)")
    beta = common.real(beta, "beta")
    x = max(float(N), min(float(COUNT_LIMIT), EXPECTED_HORIZON * float(N))) if horizon is None \
        else common.real(horizon, "horizon")
    if x < N:
        raise InvalidArgument(f"the horizon must be at least the number of draws {N}, got {horizon!r}")
    if not 0 < beta < 1:
        raise InvalidArgument(f"II.18(a) reads an order beta in (beta*, 1), got {beta!r}")
    g = priced.grammar
    s = common.start_index(g, start)
    Y = common.powered_sum_upper(priced, beta, s)
    if not math.isfinite(Y):
        from .counting_sequence import (
            discovery_exponent,  # a module-level import would be a cycle: the facade imports this module
        )

        raise Refused(f"the powered sum Y_beta(s) at beta = {beta!r} is not certified finite: the order is at or "
                      f"below the discovery exponent ({discovery_exponent(priced, start)!r}), or too near it for the "
                      "floats; II.18(a) reads beta in (beta*, 1)")
    log_P = common.log_output(priced)
    ceiling = float(up(up(float(N) ** beta) * Y))
    nu = int(len(_masses_above(g, log_P, s, math.log(N))[0]))
    log_lo, log_hi = common.log_row_bounds(priced)
    logs, errors = _masses_above(g, log_P, s, math.log(x), up(np.maximum(log_hi - log_P, log_P - log_lo)))
    with np.errstate(under="ignore"):
        least = np.maximum(down(down(np.exp(down(logs - errors)))), 0.0)
        most = np.minimum(up(up(np.exp(up(logs + errors)))), 1.0)
    e_lo = max(0.0, float(down(math.fsum(_drawn(least, N) * (1 - 8 * U)))))
    rest = max(0.0, float(up(1.0 - float(down(math.fsum(least))))))  # the mass left out is at most this
    e_hi = min(float(N), float(up(float(up(math.fsum(_drawn(most, N) * (1 + 8 * U)))) + float(up(up(float(N) * rest))))))
    return DiscoveryBounds(draws=N, order=beta, counting=nu, counting_ceiling=ceiling,
                           lower=float(down((1 - math.exp(-1)) * nu)), upper=ceiling,
                           expected=(e_lo, e_hi), powered_sum=Y, horizon=x)
