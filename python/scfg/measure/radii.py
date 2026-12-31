"""The component radii, the stay-bound floor and the pressure enclosure, certified from the bracket's row bounds
(II.D23, II.46; V.15; III.22(c)).

The exact pricing output lies between the bracket's row bounds, so the powered matrices of the two bounds
raised to an order `β` hold the powered matrix between them entrywise, and every spectral radius read here is
a Collatz–Wielandt bracket of one of them under outward rounding: `component_radii` per reachable cyclic
component, `stay_exponent_bound` (V.15's floor on the discovery exponent from them), and `pressure_bounds`
(III.22(c): the pressure enclosed on the linear grammars, bounded below at order one off them). A piece of
`measure.counting_sequence`, which re-exports every name here: the mathematics, the Lean names and the scope
are in that module's docstring.
"""

from __future__ import annotations

import math
from collections.abc import Mapping
from dataclasses import dataclass
from typing import Any

import numpy as np
import scipy.sparse as sp

from ..bracket import entry_error, row_bounds
from ..certify import down, mulvec_bounds, perron, ratio_down, ratio_up, rescaled_perron, strong_components, up
from ..errors import InvalidArgument, Refused
from ..linear import by_rule
from . import common


def _cw_bracket(B: sp.csr_matrix, entry_error: float, lower: bool) -> float:
    """A certified bound on `ρ(B)` for a nonnegative `B`, by Collatz–Wielandt vectors on the strongly connected
    pieces of its support: the largest lower ratio `min (B v)/v` (`lower`) or the largest upper ratio
    `max (B v)/v` over the pieces (`ρ(B)` is the largest of the pieces' radii)."""
    B = sp.csr_matrix(B, dtype=float)
    B.eliminate_zeros()
    best = 0.0
    for block in strong_components(B):
        sub = B[block][:, block].tocsr()
        if sub.nnz == 0:
            continue
        _, v = perron(sub)
        candidates = [v] + list(rescaled_perron(sub, v)) if np.all(v > 0) else [np.ones(len(block))]
        value = 0.0 if lower else math.inf
        for cand in candidates:
            if not (np.all(np.isfinite(cand)) and np.all(cand > 0)):
                continue
            lo, hi = mulvec_bounds(sub, cand, entry_error)
            if lower:
                value = max(value, float(np.min(ratio_down(lo, cand))))
            else:
                value = min(value, float(np.max(ratio_up(hi, cand))))
        if not lower and not math.isfinite(value):  # no positive candidate: the largest row sum bounds it
            value = float(up(np.max(np.asarray(sub.sum(axis=1)).ravel()) * (1 + 2 * entry_error)))
        best = max(best, value)
    return best


def _powered_rows(priced: Any, beta: float) -> tuple[np.ndarray, np.ndarray]:
    """`(lo, hi)` around the exact pricing output raised to `β ≥ 0`, from the bracket's row bounds (III.7(vi),
    II.34(c)), each power rounded outward."""
    if not (math.isfinite(beta) and beta >= 0):
        raise InvalidArgument(f"the order must be a finite real >= 0, got {beta!r}")
    if beta == 0.0:
        ones = np.ones(len(priced.grammar.productions))
        return ones, ones
    b = row_bounds(priced)
    with np.errstate(under="ignore", over="ignore", invalid="ignore"):
        lo = np.where(np.isfinite(b.log_lo), np.maximum(down(down(np.exp(down(beta * b.log_lo)))), 0.0), 0.0)
        hi = np.minimum(1.0, up(up(np.exp(up(beta * b.log_hi)))))
    return lo, hi


def component_radii(priced: Any, beta: float = 1.0, start: str | None = None) -> dict[tuple[str, ...], tuple[float, float]]:
    """`ρ_C`, the spectral radius of `M_β|C`, per cyclic component reachable from `start`, as a certified bracket
    `(lo, hi)` (II.D23 at `β = 1`; II.D7's powered matrix at other orders `β ≥ 0`).

    The exact pricing output lies between the bracket's row bounds (II.34(c)), so `M̲_β|C ≤ M_β|C ≤ M̄_β|C`
    entrywise, and the radius is monotone in the entries: `lo` is a Collatz–Wielandt lower ratio of `M̲_β|C`, `hi`
    an upper ratio of `M̄_β|C`, each under outward rounding. `ρ_C < 1` at `β = 1` (the law is subcritical);
    II.46 bounds the size decay rate by every one of them, `r ≤ −ln ρ_C` (`PricedGrammars.Book.ChapterII.sizeDecayRate_le_neg_log_componentRadius_of_isPricedRows`), and the criterion of II.23
    reads them below order one (`divergence_criterion`). Keys are the components' rule names in condensation
    order (the keys of `DivergenceCriterion.orders`). Hands back nothing (a measurement).
    """
    g = priced.grammar
    s = common.start_index(g, start)
    lo_rows, hi_rows = _powered_rows(priced, common.real(beta, "the order beta"))
    refs = g.C_sparse.astype(float)
    err = entry_error(g)
    out = {}
    for comp in common.cyclic_components(g, common.reach(g, s)):
        rules = np.array(sorted(comp))
        M_lo = by_rule(g, lo_rows, refs)[rules][:, rules]
        M_hi = by_rule(g, hi_rows, refs)[rules][:, rules]
        out[common.component_key(g, comp)] = (_cw_bracket(M_lo, err, True), _cw_bracket(M_hi, err, False))
    return out


# ------------------------------------------------------------------------------- the stay-bound floor (V.15)


@dataclass(frozen=True)
class StayBound:
    """V.15 per reachable cyclic component: `stay_bound[C]` is the `C`-stay bound `P_st` (the largest
    stay output, certified from above), `radius[C]` the bracket of `ρ_C`, `floors[C] = 1 − ln(1/ρ_C)/ln(1/P_st)`
    read at the safe ends; `bound = max(0, max_C floors[C]) ≤ β*`."""

    stay_bound: Mapping[tuple[str, ...], float]
    radius: Mapping[tuple[str, ...], tuple[float, float]]
    floors: Mapping[tuple[str, ...], float]
    bound: float


def stay_exponent_bound(priced: Any, start: str | None = None) -> StayBound:
    """`β* ≥ 1 − ln(1/ρ_C)/ln(1/P_st)` at every cyclic component `C` reachable from `start` (V.15).

    A stay of `C` is a production of a rule of `C` that references a rule of `C`; the `C`-stay bound `P_st` is
    the largest stay output (V.D10), read at the bracket's upper rows, and `ρ_C` at its lower Collatz–Wielandt
    end (`component_radii`): the floor increases with `ρ_C` and decreases with `P_st`, so both are taken at
    the side that keeps it a lower bound. A component whose `P_st` the floats cannot place below one gives no
    floor (`-inf`). Hands back nothing (a measurement).
    """
    g = priced.grammar
    s = common.start_index(g, start)
    hi = row_bounds(priced).hi
    radii = component_radii(priced, 1.0, start)
    stays, floors = {}, {}
    for piece in common.cyclic_pieces(g, common.reach(g, s)):
        key = common.component_key(g, piece.rules)
        stay = piece.prods[np.asarray(piece.inside.sum(axis=1)).ravel() > 0]
        p_st = float(np.max(hi[stay]))
        stays[key] = p_st
        rho = radii[key][0]
        if not (p_st < 1 and rho > 0):
            floors[key] = -math.inf
            continue
        ratio = float(up(float(up(-math.log(rho))) / float(down(-math.log(p_st)))))
        floors[key] = float(down(1.0 - ratio))
    return StayBound(stays, radii, floors, max([0.0] + [f for f in floors.values() if math.isfinite(f)]))


# ------------------------------------------------------------------------- the pressure enclosure (III.22(c))


@dataclass(frozen=True)
class PressureEnclosure:
    """III.22(c) at an order `β` from a start.

    - `lower = ln ρ(M̲_β)`, `upper = ln ρ(M̄_β)` on the rules reachable from the start, `M̲_β ≤ M_β ≤ M̄_β` built
      from the bracket's row bounds raised to `β`, each radius certified by Collatz–Wielandt vectors (`−inf` at
      radius zero);
    - `linear_grammar`: the reach is a linear grammar (`Σ_S c_p(S) ≤ 1` at every reachable production): then
      `lower ≤ 𝒫(β) ≤ upper`, an enclosure that shrinks with the bracket;
    - off the linear grammars only order one is read: `lower ≤ 𝒫(1)` (II.46, every component radius), strictly when
      the reach is irreducible and branching (`strict`, II.26(b)), and `upper` is None;
    - `decay_rate`: at `β = 1`, `(−upper, −lower)` around `r = −𝒫(1)` (the first end None off the linear grammars).
    """

    order: float
    lower: float
    upper: float | None
    linear_grammar: bool
    strict: bool

    @property
    def decay_rate(self) -> tuple[float | None, float] | None:
        """At order one `(−upper, −lower)`, the first None where `upper` is; None at any other order."""
        if self.order != 1.0:
            return None
        return (None if self.upper is None else -self.upper, -self.lower)


def pressure_bounds(priced: Any, beta: float = 1.0, start: str | None = None) -> PressureEnclosure:
    """The pressure enclosed from the bracket's rows: `ln ρ(M̲_β) ≤ 𝒫(β) ≤ ln ρ(M̄_β)` on the linear grammars
    (III.22(c)).

    `M̲_β`, `M̄_β` are the powered matrices of the row bounds `P_lo ≤ P ≤ P_hi` (II.34(c)) raised to `β ≥ 0`, on
    the rules reachable from `start`; on the linear grammars `𝒫(β) = ln ρ(M_β)` (II.26(a)), so the two radii enclose
    it, each end certified by a Collatz–Wielandt vector under outward rounding, and the size decay rate `r` is
    enclosed at `β = 1`. Off the linear grammars the gap `𝒫(β) − ln ρ(M_β)` takes both signs (III.22(b),
    W-III.22(b)), so only order one is read there: `ln ρ(M̲_1) ≤ 𝒫(1)` (II.46), strict on an irreducible branching
    reach (II.26(b)) — a certified strict upper bound `−ln ρ(M̲_1)` on `r`, not an enclosure. Refused off the linear
    grammars at any other order. Hands back nothing (a measurement).
    """
    beta = common.real(beta, "the order beta")
    g = priced.grammar
    s = common.start_index(g, start)
    reach = common.reach(g, s)
    rules = np.flatnonzero(reach)
    prods = np.flatnonzero(reach[g.prod_rule])
    arity = np.asarray(g.C_sparse.sum(axis=1)).ravel()
    path = bool(np.all(arity[prods] <= 1))
    if not path and beta != 1.0:
        raise Refused(f"the reach of {g.rules[s]!r} is not a linear grammar (a production carries two references): "
                      "off it the gap between the pressure and ln rho(M_beta) takes both signs (III.22(b)), and "
                      "the bracket rows bound the pressure only at order one (II.46, II.26(b))")
    lo_rows, hi_rows = _powered_rows(priced, beta)
    refs = g.C_sparse.astype(float)
    err = entry_error(g)
    M_lo = by_rule(g, lo_rows, refs)[rules][:, rules]
    lower_rho = _cw_bracket(M_lo, err, True)
    lower = -math.inf if lower_rho <= 0 else float(down(math.log(lower_rho)))
    upper = None
    if path:
        M_hi = by_rule(g, hi_rows, refs)[rules][:, rules]
        upper_rho = _cw_bracket(M_hi, err, False)
        upper = -math.inf if upper_rho <= 0 else float(up(math.log(upper_rho)))
    strict = False
    if not path:
        M = by_rule(g, np.ones(len(g.productions)), refs)[rules][:, rules]
        strict = len(strong_components(sp.csr_matrix(M))) == 1 and M.nnz > 0
    return PressureEnclosure(beta, lower, upper, path, strict)
