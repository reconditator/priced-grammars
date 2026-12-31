"""BRACKET: what a checked bracket of the solved charges encloses (II.34(c), II.44).

Every solve returns a checked subsolution and supersolution `Γ̄^lo ≤ Γ̄ ≤ Γ̄^hi` (`solve.SolveResult`,
I.11; computed on its first read, here or by the certificate). From the charge, the shares and that
bracket, never from an installed row, the pricing output is enclosed production by production (II.34(c)):

    P_lo(p|R) = m_p Γ̄^lo(R) / (n_R γ_{Γ̄^hi}(p)),      P_hi(p|R) = min(1, m_p Γ̄^hi(R) / (n_R γ_{Γ̄^lo}(p))),

with `γ_{Γ̄^lo}`, `γ_{Γ̄^hi}` the production charges at `Γ̄^lo`, `Γ̄^hi` (`row_bounds`;
at a cut pricing the bracket of the cut solve, read in its anchored logs, and the rows are the cut law's
rows, II.44(f); where the supplied charge carries a certified band, the production charges
are read at the band's two ends, so the rows bound the law at the EXACT supplied charge,
III.18(d), IV.21, `cut.band_row_bounds`). These are bounds on the output, not rows of any law: neither
sums to one.

From the row bounds, every visit-weighted functional `Σ_R v_s(R) φ_R` is enclosed (II.44), by ONE
operator, `visit_weighted`, written against the interface `RowEnclosure` (II.44(b)'s contract: numbers
`φ_lo ≤ φ_R ≤ φ_hi` at every rule, read from the row bounds alone); the instances of II.44(e) implement
it (`SignedRowMean`, `RowEntropy`, `DrawingDivergence`, `ReferenceDivergence`, `RowSpread`,
`RowCoSpread`, `UnitRow`):
- **visits** (II.44(a)): with `M_lo`, `M_hi` the mean matrices of the row bounds (every reference of
  the skeleton), a vector `y ≥ 0` with `y ≤ 𝟙_s + M_loᵀ y` lies below `v_s` and a vector `x ≥ 0` with
  `𝟙_s + M_hiᵀ x ≤ x` lies above it (`visits_bounds`). Both are float solves of the two transposed
  systems, moved slightly inward (outward) and then CHECKED under outward rounding (`affine_lower`,
  `affine_upper`); the true visitation needs no Collatz–Wielandt vector (the pricing output is subcritical).
- **the ends** (II.44(b)): for numbers `φ_lo ≤ φ_R ≤ φ_hi` of either sign and `0 ≤ v_lo ≤ v ≤ v_hi`,
  `Σ_R min(v_lo φ_lo, v_hi φ_lo) ≤ Σ_R v(R) φ_R ≤ Σ_R max(v_lo φ_hi, v_hi φ_hi)` (`enclose`).
- **row readings** (II.44(e)): a signed statistic's row mean between `Σ_p (P_lo f⁺ − P_hi f⁻)` and
  `Σ_p (P_hi f⁺ − P_lo f⁻)` (`signed_row_ends`); `−t ln t` between the smaller end value and the value
  at the point of `[P_lo, P_hi]` nearest `1/e` (`neg_mul_log_lo`, `neg_mul_log_hi`); the row spread
  and co-spread of the conditional means between the interval ends `row_spread_ends`,
  `row_cospread_ends`, from bounds on the means at every rule (`mean_bounds`).

Every float operation is bounded a priori and moved outward with `nextafter` (`certify`), so each
returned end bounds the exact value for the shares and for the charge `Certificate.charge_certified`
names (the stored charge, or every charge of a certified band). The mean matrices are formed in
floats; their aggregation error is absorbed by the entry box of the checks (`entry_error`: at least
`γ_{n+1}` of every entry, `n` the largest production count).

## Implements
II.34(c) (the row bounds of a bracket; at a cut pricing its drawn arm), II.44(a), (b), (e), (f) (the
visitation enclosure and its affine checks, the visit-weighted ends, the row enclosures of the
instances). Lean: `PricedGrammar.rowLo`, `rowHi`, `encloseLo`, `encloseHi`, `negMulLogLo`, `negMulLogHi`
(`BracketVisitation`); `rowSpreadLo`, `rowSpreadHi`, `rowCoSpreadLo`, `rowCoSpreadHi`
(`BracketRowSpread`); `visits_affine_checks_of_row_bounds`, `encloseLo_le_sum_mul_le_encloseHi`
(`BracketVisitationEnclosure`).

## Scope
Implementation choices, each a composition of the Lean pieces named above: the visitation ends are
CHECKED affine vectors, not the exact Neumann solves `v_lo`, `v_hi` of II.44(a) (clause (b) holds for
any `0 ≤ v_lo ≤ v ≤ v_hi`); the means at every rule that the spread ends need are enclosed by checked
affine vectors of the mean system split at `f = f⁺ − f⁻` (any valid bounds serve the Lean statements),
not by clause (b) at every start, which would cost one solve per rule. A-priori error bounds in
float64, IEEE-754 round-to-nearest assumed, as in `certify`. A check that fails raises `Undecided`.
The law that is not bracketed in `ReferenceDivergence` (and the coding law of `DrawingDivergence`) is
read as its stored rows (`exp` of its log rows, within one ulp), not as an enclosed law.
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from typing import Any, Protocol, runtime_checkable

import numpy as np
import scipy.sparse as sp
from scipy.sparse import csgraph

from .certify import ENTRY_ERROR, SUBNORMAL, U, down, mulvec_bounds, up
from .certify import gamma as dot_error
from .errors import Undecided
from .grammar import Grammar
from .linear import blocks, mean_matrix, resolvent_solve
from .logsolve import LogSystem
from .systems import pieces

PUSHES = (*((k * 1e-15, 0.0) for k in (1, 2, 4, 8, 16, 32, 64, 128, 256)), (1e-12, 0.0), (1e-12, 1e-300), (1e-12, 1e-14), (1e-9, 1e-12), (1e-6, 1e-9),
          (1e-3, 1e-6))  # (relative push, floor relative to the largest value) tried by `affine_upper`
INV_E = math.exp(-1.0)
TINY = float(np.finfo(float).tiny)


@dataclass(frozen=True, eq=False)
class RowBounds:
    """The row bounds of a checked bracket (II.34(c)): `lo ≤ P ≤ hi` per production, with their logs
    (formed from the logarithms of the shares and the bracket where a row lies below the smallest double, `log_hi ≤ 0`), each rounded
    outward. `Γ̄^lo`, `Γ̄^hi` are the bracket itself (at a cut pricing, the floats outside its logarithms)."""

    lo: np.ndarray
    hi: np.ndarray
    log_lo: np.ndarray
    log_hi: np.ndarray
    solved_charge_lo: np.ndarray
    solved_charge_hi: np.ndarray


def row_bounds(priced: Any) -> RowBounds:
    """`P_lo`, `P_hi` of II.34(c) from the pricing's charge, shares and checked bracket; `Undecided`
    when the solve found no checked supersolution.

    At a cut pricing whose supplied charge carries a certified band (the Diversity family's IV.21
    interval; `Certificate.charge_certified == "band"`), the rows are the band's
    (`cut.band_row_bounds`, III.18(d)): they bound the law at the EXACT supplied charge, and so does
    every II.44 enclosure read from them (`visit_weighted` and its instances). Without a band (a data
    family, a fixed charge, or `charge_certified == "stored"`) they bound the law at the stored charge."""
    from .priced import pricing_of  # upward, inside the function (ARCHITECTURE §3)

    priced = pricing_of(priced, "row_bounds")
    sol = priced.solution
    if sol.solved_charge_hi is None or sol.solved_charge_lo is None:
        raise Undecided("the solve found no checked supersolution of the solved charges: no row bounds")
    g = priced.grammar
    if priced.cut and sol.log_solved_charge_lo is not None:
        from .cut import band_row_bounds

        banded = band_row_bounds(priced)  # None when the supplied charge carries no certified band
        if banded is not None:
            return banded
        log_lo, log_hi = _cut_log_rows(priced)
        with np.errstate(under="ignore", over="ignore"):
            lo = np.maximum(down(down(np.exp(log_lo))), 0.0)
            hi = np.minimum(1.0, up(up(np.exp(log_hi))))
        return RowBounds(lo, hi, log_lo, log_hi, sol.solved_charge_lo, sol.solved_charge_hi)
    r = g.prod_rule
    refs = g.references(False)
    gamma = priced.charge.array
    m = priced.shares.array
    n = g.n[r].astype(float)
    with np.errstate(under="ignore", over="ignore", divide="ignore", invalid="ignore"):
        prod_solved_charge_lo = np.maximum(down(gamma + mulvec_bounds(refs, sol.solved_charge_lo, 0.0)[0]), 0.0)
        prod_solved_charge_hi = up(gamma + mulvec_bounds(refs, sol.solved_charge_hi, 0.0)[1])
        lo = np.maximum(down(down(m * sol.solved_charge_lo[r]) / up(n * prod_solved_charge_hi)), 0.0)
        hi = np.minimum(1.0, up(up(m * sol.solved_charge_hi[r]) / down(n * prod_solved_charge_lo)))
        hi = np.where(np.isnan(hi), 1.0, hi)
        log_lo = np.where(lo > 0, down(down(np.log(lo))), -np.inf)
        log_hi = np.minimum(0.0, up(up(np.log(hi))))
        low = np.flatnonzero(~(lo >= TINY))  # below the smallest normal double the rows show nothing: their logarithms do
        if len(low):
            log_m, log_n = priced.shares.log[low], np.log(n[low])
            for ends, x, through, side in ((log_lo, sol.solved_charge_lo, prod_solved_charge_hi, -1.0),
                                           (log_hi, sol.solved_charge_hi, prod_solved_charge_lo, 1.0)):
                parts = np.stack([log_m, np.log(x[r[low]]), -log_n, -np.log(through[low])])  # each off by a unit of rounding
                end = parts.sum(axis=0) + side * 8 * U * np.abs(parts).sum(axis=0)
                ends[low] = np.fmax(down(end), ends[low]) if side < 0 else np.fmin(up(end), ends[low])
    return RowBounds(lo, hi, log_lo, log_hi, sol.solved_charge_lo, sol.solved_charge_hi)


def _cut_log_rows(priced: Any) -> tuple[np.ndarray, np.ndarray]:
    """`ln P_lo`, `ln P_hi` at a cut pricing, in its anchored logs:
    `ln m_p + v(R) − ln n_R − (ln Γ̄(p) − σ(R))` with `v` the bracket end and the production
    charge of `p` read at the other end (`through_bounds`), each sum of four logs bounded by `4u` of the sizes of its parts,
    doubled."""
    g, sol = priced.grammar, priced.solution
    log_m = priced.shares.log
    log_lo = np.empty(len(g.productions))
    log_hi = np.empty(len(g.productions))
    for piece in pieces(g):
        prods, rules = piece.prods, piece.rules
        sys = LogSystem(sol.log_charge[prods], piece.inside, log_m[prods], g.n[rules], piece.rule_of)
        r = piece.rule_of
        log_n = np.log(g.n[rules].astype(float))[r]
        _, anchored_through_lo, _ = sys.through_bounds(sol.log_solved_charge_lo[rules])
        _, _, anchored_through_hi = sys.through_bounds(sol.log_solved_charge_hi[rules])
        lm = log_m[prods]
        top = lm + sol.log_solved_charge_hi[rules][r] - log_n - anchored_through_lo
        bot = lm + sol.log_solved_charge_lo[rules][r] - log_n - anchored_through_hi
        e_top = 8 * U * (np.abs(lm) + np.abs(sol.log_solved_charge_hi[rules][r]) + np.abs(log_n)
                         + np.abs(anchored_through_lo))
        e_bot = 8 * U * (np.abs(lm) + np.abs(sol.log_solved_charge_lo[rules][r]) + np.abs(log_n)
                         + np.abs(anchored_through_hi))
        log_hi[prods] = np.minimum(0.0, up(top + e_top))
        log_lo[prods] = down(bot - e_bot)
    return log_lo, log_hi


# -- outward-rounded arithmetic ---------------------------------------------------------------------


def mul_up(a, b) -> np.ndarray:
    """`a·b` rounded up; exactly `0` when a factor is zero (no rounding to move)."""
    with np.errstate(over="ignore", invalid="ignore", under="ignore"):
        return np.where((np.asarray(a) == 0) | (np.asarray(b) == 0), 0.0, up(np.multiply(a, b)))


def mul_down(a, b) -> np.ndarray:
    """`a·b` rounded down; exactly `0` when a factor is zero."""
    with np.errstate(over="ignore", invalid="ignore", under="ignore"):
        return np.where((np.asarray(a) == 0) | (np.asarray(b) == 0), 0.0, down(np.multiply(a, b)))


def entry_error(grammar: Grammar) -> float:
    """The relative box around every entry of a mean matrix formed in floats from rounded rows:
    `Σ_{p∈R} rows(p) c_p(S)` has at most `n_R` terms, so `2γ_{n+1}` (`n` the largest production count),
    and never less than `certify.ENTRY_ERROR`."""
    return float(max(ENTRY_ERROR, 2.0 * dot_error(int(grammar.n.max()) + 1)))


def sum_bounds(terms: np.ndarray) -> tuple[float, float]:
    """`(lo, hi)` around the exact sum of float `terms` of either sign: `|fl − Σ| ≤ γ_k Σ|t|`."""
    terms = np.asarray(terms, dtype=float)
    k = len(terms)
    if k == 0:
        return 0.0, 0.0
    with np.errstate(over="ignore", invalid="ignore"):
        s = float(np.sum(terms))
        size = float(np.sum(np.abs(terms)))
        if size == 0:  # a sum of exact zeros is exact
            return 0.0, 0.0
        err = float(up(up(2.0 * dot_error(k + 1) * size) + k * SUBNORMAL))
        return float(down(s - err)), float(up(s + err))


def row_sum_bounds(grammar: Grammar, terms: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """`sum_bounds` per rule: `Σ_{p∈R} terms(p)` enclosed at every rule."""
    r = grammar.prod_rule
    size = len(grammar.rules)
    k = grammar.n.astype(float)
    with np.errstate(over="ignore", invalid="ignore"):
        s = np.bincount(r, terms, minlength=size)
        mass = np.bincount(r, np.abs(terms), minlength=size)
        err = np.where(mass > 0, up(up(2.0 * dot_error(k + 1) * mass) + k * SUBNORMAL), 0.0)
        return np.where(mass > 0, down(s - err), 0.0), np.where(mass > 0, up(s + err), 0.0)


def signed_mulvec_bounds(C: sp.csr_matrix, x: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """`(lo, hi)` around `C x` for exact nonnegative `C` (reference counts) and `x` of either sign."""
    C = sp.csr_matrix(C, dtype=float)
    k = np.diff(C.indptr).astype(float)
    with np.errstate(over="ignore", invalid="ignore"):
        val = np.asarray(C @ x, dtype=float).ravel()
        mass = np.asarray(C @ np.abs(x), dtype=float).ravel()
        err = np.where(mass > 0, up(up(2.0 * dot_error(k + 1) * mass) + k * SUBNORMAL), 0.0)
        return np.where(mass > 0, down(val - err), 0.0), np.where(mass > 0, up(val + err), 0.0)


def enclose(v_lo: np.ndarray, v_hi: np.ndarray, phi_lo: np.ndarray, phi_hi: np.ndarray) -> tuple[float, float]:
    """II.44(b): `(Σ_R min(v_lo φ_lo, v_hi φ_lo), Σ_R max(v_lo φ_hi, v_hi φ_hi))`, rounded outward
    (Lean `encloseLo`, `encloseHi`)."""
    with np.errstate(over="ignore", invalid="ignore"):
        low = np.minimum(mul_down(v_lo, phi_lo), mul_down(v_hi, phi_lo))
        high = np.maximum(mul_up(v_lo, phi_hi), mul_up(v_hi, phi_hi))
    return sum_bounds(low)[0], sum_bounds(high)[1]


# -- the affine checks -------------------------------------------------------------------------------


def affine_upper(grammar: Grammar, rows: np.ndarray, b: np.ndarray, transpose: bool) -> np.ndarray:
    """A CHECKED `x ≥ 0` with `b + Bx ≤ x`, `B = M` (or `Mᵀ` with `transpose`), `M` the mean matrix of
    `rows` on every reference of the skeleton, `b ≥ 0` (II.44(a), III.7(v)'s form). Then `x` lies above
    the Neumann solve `Σ_k B^k b` of every matrix below `M` (Lean `neumannSolve_le_of_affine_le`).

    `x` is zero exactly off the support (the rows from which `B` reaches a row with `b > 0`; there
    `b + Bx = 0` with no rounding). On the support, the float solve `x̂` of `(I − B) x = b` (component by
    component) is pushed up by solving again at `b + δ x̂ + F 1` for each pair `(δ, F)` of `PUSHES`
    (`F` relative to `max x̂`: a floor for the rows whose true value lies below the solve's absolute
    rounding, a value below the smallest double among them), and checked: `x > 0` and `b + Bx`, rounded
    up with the entry box `entry_error`, at most `x`. `Undecided` when no pair checks."""
    M = mean_matrix(grammar, rows, sparse=True)
    parts = blocks(grammar)
    B = (M.T if transpose else M).tocsr()
    box = entry_error(grammar)
    b = np.asarray(b, dtype=float)
    keep = _support(B, b)
    try:
        with np.errstate(all="ignore"):
            base = resolvent_solve(M, b, transpose=transpose, parts=parts)
    except np.linalg.LinAlgError as err:
        raise Undecided(f"the upper affine system is singular: {err}") from err
    if np.all(np.isfinite(base)):
        base = np.where(keep, np.maximum(base, 0.0), 0.0)
        top_base = float(np.max(base, initial=0.0))
        for delta, floor in PUSHES:
            push = b + delta * base + np.where(keep, floor * top_base, 0.0)
            with np.errstate(all="ignore"):
                x = np.where(keep, resolvent_solve(M, push, transpose=transpose, parts=parts), 0.0)
            if np.all(np.isfinite(x)) and np.all(x[keep] > 0):
                _, hi = mulvec_bounds(B, x, box)
                with np.errstate(over="ignore"):
                    top = np.where(b + hi > 0, up(b + hi), 0.0)
                if np.all(top[keep] <= x[keep]):
                    return x
    raise Undecided("no vector x >= 0 with b + B x <= x checks under outward rounding (the upper row "
                    "bounds are too close to critical for the floats)")


def _support(B: sp.csr_matrix, b: np.ndarray) -> np.ndarray:
    """The rows from which `B` (an edge `R → S` where `B[R, S] > 0`) reaches a row with `b > 0`: a
    breadth-first search on the reversed graph from a virtual source joined to those rows."""
    n = B.shape[0]
    seeds = np.flatnonzero(b > 0)
    if len(seeds) == 0:
        return np.zeros(n, dtype=bool)
    R = B.T.tocoo()  # an edge S → R wherever B[R, S] > 0
    live = R.data > 0
    rows = np.concatenate([R.row[live], np.full(len(seeds), n)])
    cols = np.concatenate([R.col[live], seeds])
    G = sp.csr_matrix((np.ones(len(rows)), (rows, cols)), shape=(n + 1, n + 1))
    order = csgraph.breadth_first_order(G, n, directed=True, return_predecessors=False)
    keep = np.zeros(n + 1, dtype=bool)
    keep[order] = True
    return keep[:n]


def affine_lower(grammar: Grammar, rows: np.ndarray, b: np.ndarray, transpose: bool) -> np.ndarray:
    """A CHECKED `y ≥ 0` with `y ≤ b + B y` (`B` as in `affine_upper`, `b ≥ 0`): then `y` lies below the
    Neumann solve of every subcritical matrix above `M` (Lean `le_neumannSolve_of_le_affine`).

    The float solve `ŷ` is pushed down by solving at `b − δ ŷ − F` for the pairs `(δ, F)` of `PUSHES`
    (`F` relative to `max ŷ`), clipped at zero (the clipped vector is still one if the unclipped one is),
    and checked: `b + By` rounded down is at least `y`. Failing every
    `δ`, `y = b` (`b ≤ b + Bb` with no check)."""
    M = mean_matrix(grammar, rows, sparse=True)
    parts = blocks(grammar)
    B = (M.T if transpose else M).tocsr()
    box = entry_error(grammar)
    b = np.asarray(b, dtype=float)
    try:
        with np.errstate(all="ignore"):
            base = resolvent_solve(M, b, transpose=transpose, parts=parts)
    except np.linalg.LinAlgError:
        base = None
    if base is not None and np.all(np.isfinite(base)):
        top_base = float(np.max(np.abs(base), initial=0.0))
        for delta, floor in PUSHES:
            pull = b - delta * np.abs(base) - floor * top_base
            with np.errstate(all="ignore"):
                y = np.maximum(resolvent_solve(M, pull, transpose=transpose, parts=parts), 0.0)
            if not np.all(np.isfinite(y)):
                continue
            lo, _ = mulvec_bounds(B, y, box)
            total = b + lo  # two nonnegative doubles: zero only when both are exactly zero
            if np.all(np.where(total > 0, down(total), 0.0) >= y):
                return y
    return b.copy()


def visits_bounds(grammar: Grammar, bounds: RowBounds, start: int) -> tuple[np.ndarray, np.ndarray]:
    """II.44(a): checked `0 ≤ y ≤ v_s ≤ x`, `y ≤ 𝟙_s + M_loᵀ y` and `𝟙_s + M_hiᵀ x ≤ x`
    (Lean `PricedGrammar.visits_bracket_affine_checks`; at a cut pricing the drawn-row form)."""
    e = np.zeros(len(grammar.rules))
    e[start] = 1.0
    return affine_lower(grammar, bounds.lo, e, True), affine_upper(grammar, bounds.hi, e, True)


def mean_bounds(grammar: Grammar, bounds: RowBounds, f: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """`μ_lo ≤ φ^f ≤ μ_hi` at every rule, `φ^f = (I − M)^{-1}⟨f⟩` the mean of a statistic of either
    sign: `φ^f = φ^{f⁺} − φ^{f⁻}`, each part between a checked lower affine vector at `M_lo` with source
    `Σ_p P_lo f^±` and a checked upper one at `M_hi` with source `Σ_p P_hi f^±`."""
    pos, neg = np.maximum(f, 0.0), np.maximum(-f, 0.0)
    with np.errstate(over="ignore"):
        lo_p = row_sum_bounds(grammar, mul_down(bounds.lo, pos))[0]
        hi_p = row_sum_bounds(grammar, mul_up(bounds.hi, pos))[1]
        lo_n = row_sum_bounds(grammar, mul_down(bounds.lo, neg))[0]
        hi_n = row_sum_bounds(grammar, mul_up(bounds.hi, neg))[1]
    lo_p, lo_n = np.maximum(lo_p, 0.0), np.maximum(lo_n, 0.0)
    y_p = affine_lower(grammar, bounds.lo, lo_p, False)
    x_p = affine_upper(grammar, bounds.hi, hi_p, False)
    y_n = affine_lower(grammar, bounds.lo, lo_n, False)
    x_n = affine_upper(grammar, bounds.hi, hi_n, False)
    with np.errstate(over="ignore", invalid="ignore"):
        return down(y_p - x_n), up(x_p - y_n)


# -- the row readings --------------------------------------------------------------------------------


def signed_row_ends(grammar: Grammar, bounds: RowBounds, f: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """II.44(e): `Σ_p (P_lo f⁺ − P_hi f⁻) ≤ ⟨f⟩_R ≤ Σ_p (P_hi f⁺ − P_lo f⁻)` at every rule
    (Lean `sum_signed_row_enclosure`), rounded outward."""
    pos, neg = np.maximum(f, 0.0), np.maximum(-f, 0.0)
    with np.errstate(over="ignore", invalid="ignore"):
        low = down(mul_down(bounds.lo, pos) - mul_up(bounds.hi, neg))
        high = up(mul_up(bounds.hi, pos) - mul_down(bounds.lo, neg))
    return row_sum_bounds(grammar, low)[0], row_sum_bounds(grammar, high)[1]


def _neg_mul_log(t: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """`(lo, hi)` around `−t ln t` for `t ∈ [0, 1]` (`0` at `0`): the logarithm within one ulp, the
    product within half an ulp, so `4u` of the value covers both."""
    t = np.asarray(t, dtype=float)
    with np.errstate(divide="ignore", invalid="ignore", under="ignore"):
        val = np.where(t > 0, -t * np.log(np.where(t > 0, t, 1.0)), 0.0)
    err = 4 * U * np.abs(val) + SUBNORMAL * (t > 0)
    return np.maximum(down(val - err), 0.0), up(val + err)


def neg_mul_log_lo(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    """The least value of `−t ln t` on `[a, b] ⊆ [0, 1]`: the smaller end value (concave; Lean
    `negMulLogLo`), rounded down."""
    return np.minimum(_neg_mul_log(a)[0], _neg_mul_log(b)[0])


def neg_mul_log_hi(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    """The greatest value of `−t ln t` on `[a, b] ⊆ [0, 1]`: its value at the point nearest `1/e`
    (Lean `negMulLogHi`), rounded up. The float `1/e` is not exact, so an interval meeting a double
    either side of it is given `1/e` itself, the function's maximum, rounded up."""
    a, b = np.asarray(a, dtype=float), np.asarray(b, dtype=float)
    c_lo, c_hi = float(down(down(INV_E))), float(up(up(INV_E)))
    peak = float(up(up(INV_E)))
    return np.where(b < c_lo, _neg_mul_log(b)[1], np.where(a > c_hi, _neg_mul_log(a)[1], peak))


def row_spread_ends(grammar: Grammar, bounds: RowBounds, y_lo: np.ndarray, y_hi: np.ndarray,
                    mu_lo: np.ndarray, mu_hi: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """II.44(e) for the variance source `Var_R(y)` (Lean `rowSpreadLo`, `rowSpreadHi`):
    `Σ_p P_lo·gap([y_lo, y_hi], [μ_lo(R), μ_hi(R)])²` and `Σ_p P_hi·max((y_lo − c)², (y_hi − c)²)`,
    `c` the midpoint of the rule's mean interval (any `c` serves: `Σ_p P (y − c)² = Var + (μ − c)²`)."""
    r = grammar.prod_rule
    ml, mh = mu_lo[r], mu_hi[r]
    with np.errstate(over="ignore", invalid="ignore"):
        gap = np.maximum(0.0, np.maximum(down(ml - y_hi), down(y_lo - mh)))
        low = mul_down(bounds.lo, mul_down(gap, gap))
        c = (ml + mh) / 2
        far = np.maximum(up(np.abs(y_lo - c)), up(np.abs(y_hi - c)))
        high = mul_up(bounds.hi, mul_up(far, far))
    return np.maximum(row_sum_bounds(grammar, low)[0], 0.0), row_sum_bounds(grammar, high)[1]


def _interval_mul(a, b, c, d) -> tuple[np.ndarray, np.ndarray]:
    """The least and greatest products of `[a, b]` and `[c, d]` (Lean `intervalMulLo`, `intervalMulHi`),
    rounded outward."""
    with np.errstate(over="ignore", invalid="ignore"):
        pairs = [(a, c), (a, d), (b, c), (b, d)]
        return (np.minimum.reduce([mul_down(x, y) for x, y in pairs]),
                np.maximum.reduce([mul_up(x, y) for x, y in pairs]))


def row_cospread_ends(grammar: Grammar, bounds: RowBounds, y_lo, y_hi, mu_lo, mu_hi, z_lo, z_hi, nu_lo, nu_hi
                      ) -> tuple[np.ndarray, np.ndarray]:
    """II.44(e) for the covariance source `Cov_R(y, z)` (Lean `rowCoSpreadLo`, `rowCoSpreadHi`): at
    every production the least (greatest) product `t` of `[y_lo − μ_hi, y_hi − μ_lo]` with
    `[z_lo − c′, z_hi − c′]` (`c′` the midpoint of the rule's second mean interval), weighted by the
    smaller (larger) of `P_lo t` and `P_hi t`."""
    r = grammar.prod_rule
    c2 = (nu_lo[r] + nu_hi[r]) / 2
    with np.errstate(over="ignore", invalid="ignore"):
        t_lo, t_hi = _interval_mul(down(y_lo - mu_hi[r]), up(y_hi - mu_lo[r]), down(z_lo - c2), up(z_hi - c2))
        low = np.minimum(mul_down(bounds.lo, t_lo), mul_down(bounds.hi, t_lo))
        high = np.maximum(mul_up(bounds.lo, t_hi), mul_up(bounds.hi, t_hi))
    return row_sum_bounds(grammar, low)[0], row_sum_bounds(grammar, high)[1]


def cond_mean_bounds(grammar: Grammar, f: np.ndarray, mu_lo: np.ndarray, mu_hi: np.ndarray
                     ) -> tuple[np.ndarray, np.ndarray]:
    """The conditional means `y_p = f_p + Σ_S c_p(S) μ(S)` at the two mean bounds: every reference count
    is nonnegative, so they bound `y^f` (monotone in `μ`: an elementary step, no Lean name of its own),
    rounded outward."""
    refs = grammar.references(False)
    a_lo, _ = signed_mulvec_bounds(refs, mu_lo)
    _, a_hi = signed_mulvec_bounds(refs, mu_hi)
    with np.errstate(over="ignore", invalid="ignore"):
        return down(f + a_lo), up(f + a_hi)


# -- the contract of II.44(b) and its instances ------------------------------------------------------


@runtime_checkable
class RowEnclosure(Protocol):
    """II.44(b)'s contract: a row reading `φ_R` known only within `φ_lo(R) ≤ φ_R ≤ φ_hi(R)`, both read
    from the row bounds (and the skeleton) alone, of either sign. `visit_weighted` encloses
    `Σ_R v_s(R) φ_R` for any implementation; a caller may bring their own."""

    def ends(self, grammar: Grammar, bounds: RowBounds) -> tuple[np.ndarray, np.ndarray]:
        """`(φ_lo, φ_hi)` per rule, rounded outward."""
        ...


@dataclass(frozen=True, eq=False)
class SignedRowMean:
    """The row mean `⟨f⟩_R` of a statistic of either sign (II.43(b)): `signed_row_ends`."""

    f: np.ndarray

    def ends(self, grammar: Grammar, bounds: RowBounds) -> tuple[np.ndarray, np.ndarray]:
        """The two ends of the row value at every rule."""
        return signed_row_ends(grammar, bounds, self.f)


@dataclass(frozen=True)
class UnitRow:
    """The row value `1` (II.41(a): the pointed derivations' mass is the expected size), exact."""

    def ends(self, grammar: Grammar, bounds: RowBounds) -> tuple[np.ndarray, np.ndarray]:
        """One and one at every rule."""
        one = np.ones(len(grammar.rules))
        return one, one


@dataclass(frozen=True)
class RowEntropy:
    """The row entropy `H_R = Σ_p −P ln P` (II.9(b)): `Σ_p negMulLogLo(P_lo, P_hi)` and
    `Σ_p negMulLogHi(P_lo, P_hi)`."""

    def ends(self, grammar: Grammar, bounds: RowBounds) -> tuple[np.ndarray, np.ndarray]:
        """The two ends of the row entropy at every rule."""
        return (row_sum_bounds(grammar, neg_mul_log_lo(bounds.lo, bounds.hi))[0],
                row_sum_bounds(grammar, neg_mul_log_hi(bounds.lo, bounds.hi))[1])


@dataclass(frozen=True, eq=False)
class DrawingDivergence:
    """The row divergence `KL_R(P ‖ Q) = Σ_p (P ln P − P ln Q)` with the bracketed law drawing and `Q`
    strictly positive, given by `log_q` (II.28(a)): `Σ_p (−negMulLogHi(P_lo, P_hi) − P_lo ln Q)` and
    `Σ_p (−negMulLogLo(P_lo, P_hi) − P_hi ln Q)` (`t ln t` convex; `−P ln Q ≥ 0`)."""

    log_q: np.ndarray

    def ends(self, grammar: Grammar, bounds: RowBounds) -> tuple[np.ndarray, np.ndarray]:
        """The two ends of `KL_R(P ‖ Q)` at every rule."""
        nlq = -np.asarray(self.log_q, dtype=float)
        with np.errstate(over="ignore", invalid="ignore"):
            low = down(-neg_mul_log_hi(bounds.lo, bounds.hi) + mul_down(bounds.lo, nlq))
            high = up(-neg_mul_log_lo(bounds.lo, bounds.hi) + mul_up(bounds.hi, nlq))
        return row_sum_bounds(grammar, low)[0], row_sum_bounds(grammar, high)[1]


@dataclass(frozen=True, eq=False)
class RowSpread:
    """The variance source `Var_R(y^f)` of a statistic (II.5): the means at every rule enclosed
    (`mean_bounds`), the conditional means between those at the two mean bounds, then
    `row_spread_ends`."""

    f: np.ndarray

    def ends(self, grammar: Grammar, bounds: RowBounds) -> tuple[np.ndarray, np.ndarray]:
        """The two ends of the variance source at every rule."""
        mu_lo, mu_hi = mean_bounds(grammar, bounds, self.f)
        y_lo, y_hi = cond_mean_bounds(grammar, self.f, mu_lo, mu_hi)
        return row_spread_ends(grammar, bounds, y_lo, y_hi, mu_lo, mu_hi)


@dataclass(frozen=True, eq=False)
class RowCoSpread:
    """The covariance source `Cov_R(y^f, y^g)` of two statistics (II.5): as `RowSpread`, then
    `row_cospread_ends`."""

    f: np.ndarray
    g: np.ndarray

    def ends(self, grammar: Grammar, bounds: RowBounds) -> tuple[np.ndarray, np.ndarray]:
        """The two ends of the covariance source at every rule."""
        mu_lo, mu_hi = mean_bounds(grammar, bounds, self.f)
        nu_lo, nu_hi = mean_bounds(grammar, bounds, self.g)
        y_lo, y_hi = cond_mean_bounds(grammar, self.f, mu_lo, mu_hi)
        z_lo, z_hi = cond_mean_bounds(grammar, self.g, nu_lo, nu_hi)
        return row_cospread_ends(grammar, bounds, y_lo, y_hi, mu_lo, mu_hi, z_lo, z_hi, nu_lo, nu_hi)


@dataclass(frozen=True, eq=False)
class ReferenceDivergence:
    """The row divergence `KL_R(Q ‖ P) = Σ_p (Q ln Q − Q ln P)` with the bracketed law `P` as the
    reference and the drawing law `Q` given by its log rows `log_q` (`−inf` where `Q` is zero), read
    as `Q = exp(log_q)` within one ulp (II.28(a)): `Σ_p (Q ln Q − Q ln P_hi)` and `Σ_p (Q ln Q − Q ln P_lo)`;
    `ln P_lo` must be finite wherever `Q > 0`."""

    log_q: np.ndarray

    def ends(self, grammar: Grammar, bounds: RowBounds) -> tuple[np.ndarray, np.ndarray]:
        """The two ends of `KL_R(Q ‖ P)` at every rule."""
        lq = np.asarray(self.log_q, dtype=float)
        used = np.isfinite(lq)
        q_lo, q_hi = law_rows(lq)
        lqz = np.where(used, lq, 0.0)
        with np.errstate(over="ignore", invalid="ignore"):
            qlnq_lo = np.minimum(mul_down(q_lo, lqz), mul_down(q_hi, lqz))
            qlnq_hi = np.maximum(mul_up(q_lo, lqz), mul_up(q_hi, lqz))
            low = np.where(used, down(qlnq_lo + mul_down(q_lo, np.where(used, -bounds.log_hi, 0.0))), 0.0)
            high = np.where(used, up(qlnq_hi + mul_up(q_hi, np.where(used, -bounds.log_lo, 0.0))), 0.0)
        return row_sum_bounds(grammar, low)[0], row_sum_bounds(grammar, high)[1]


def law_rows(log_q: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """`(lo, hi)` around the rows `exp(log_q)` of a law held in logs (`exp` within one ulp)."""
    with np.errstate(under="ignore", over="ignore"):
        Q = np.exp(np.asarray(log_q, dtype=float))
        return np.maximum(down(down(Q)), 0.0), np.minimum(up(up(Q)), 1.0)


def law_visits_bounds(grammar: Grammar, log_q: np.ndarray, start: int) -> tuple[np.ndarray, np.ndarray]:
    """II.44(a)'s affine checks at a law's own rows (held in logs), rounded outward: its visitation
    enclosed with no bracket (the rows exact up to one ulp)."""
    lo, hi = law_rows(log_q)
    with np.errstate(divide="ignore"):
        rows = RowBounds(lo, hi, np.log(lo), np.minimum(np.log(hi), 0.0), np.zeros(0), np.zeros(0))
    return visits_bounds(grammar, rows, start)


def visit_weighted(priced: Any, reading: RowEnclosure, start: int,
                   visits: tuple[np.ndarray, np.ndarray] | None = None) -> tuple[float, float]:
    """II.44(b) at a pricing: `(Σ_R min(v_lo φ_lo, v_hi φ_lo), Σ_R max(v_lo φ_hi, v_hi φ_hi))` around
    `Σ_R v_s(R) φ_R`, the row ends read by `reading` from the pricing's row bounds and `v_lo ≤ v_s ≤ v_hi`
    from `visits_bounds` (or `visits`, any enclosure of the visitation that weights the sum)."""
    from .priced import pricing_of  # upward, inside the function (ARCHITECTURE §3)

    priced = pricing_of(priced, "visit_weighted")
    g = priced.grammar
    rows = row_bounds(priced)
    v_lo, v_hi = visits_bounds(g, rows, start) if visits is None else visits
    phi_lo, phi_hi = reading.ends(g, rows)
    return enclose(v_lo, v_hi, phi_lo, phi_hi)
