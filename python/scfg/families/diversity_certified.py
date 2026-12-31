"""The Diversity charge's certified intervals (IV.21): the exports, the charge and the solved charges.

A piece of `families.diversity` (its module docstring is the mathematics of the family and says how wide
these intervals are measured; `families.diversity` re-exports every public name here). `certified_exports`
reads them bottom-up over the condensation from the base's own component solves, or, to a tolerance, from
the tightening iterations of IV.21(d) (`tightening_iterations`); `DiversityCharge.supply_band` reads its charge's
band from `_certified_supply`. Every interval is certified under outward rounding.

## Implements
IV.21(a)–(c) (`certified_exports`, `_certified_supply`), IV.21(d), (d)′ (`tightening_iterations`,
`certified_exports(grammar, tolerance)`).

## Scope
Outward-rounded double precision: certified, not tight (the widths compound up the condensation; see
`families.diversity`). A component within rounding of critical is `Undecided`.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any

import numpy as np
import scipy.sparse as sp

from ..certify import SUBNORMAL, U, certify_radius, down, mulvec_bounds, up
from ..certify import gamma as dot_error
from ..charge import resolve
from ..errors import InvalidArgument, Undecided
from ..grammar import Grammar, NamedArray
from ..linear import resolvent_solve
from ..logsolve import LN2, LogSystem, anchors, log_sum_exp, lse_error
from ..solve_bracket import band_bracket
from ..systems import Piece, pieces


@dataclass(frozen=True, eq=False)
class CertifiedExports:
    """IV.21's intervals, certified under outward rounding: per rule `log_lo ≤ ln eff_D ≤ log_hi`
    (the exports), per production `log_charge_lo ≤ ln γ_D ≤ log_charge_hi` (absolute logarithms), and
    per rule `log_solved_charge_lo ≤ ln Γ̄ ≤ log_solved_charge_hi` (the component brackets of
    IV.21(b)). `width` is the largest `log_hi − log_lo` over the rules (a relative width of the
    exports, read in logs). `iterations` is the step `k` of the tightening that produced them (`k` iterations
    per component, `tightening_iterations`), None when read from the solver's own component solves."""

    log_lo: NamedArray
    log_hi: NamedArray
    log_charge_lo: Any
    log_charge_hi: Any
    log_solved_charge_lo: NamedArray
    log_solved_charge_hi: NamedArray
    iterations: int | None = None

    @property
    def width(self) -> float:
        """The largest `log_hi − log_lo` over the rules."""
        return float(np.max(np.asarray(self.log_hi.array) - np.asarray(self.log_lo.array), initial=0.0))


def certified_exports(grammar: Grammar, tolerance: float | None = None,
                      max_iterations: int = 1 << 16) -> CertifiedExports:
    """IV.21: the Diversity base's exports, its charge and its solved charges in certified intervals,
    bottom-up over the condensation at equal shares, from the base's own (inexact) component solves.

    With a `tolerance`, the intervals come from IV.21(d)'s tightening instead (IV.21(d)′): the
    step `k` (`tightening_iterations`) is doubled from one until the widest export interval is at most
    `tolerance` in `ln eff`, and that step's intervals are returned, every one certified; a step whose
    upper mean matrix has no certificate yet (IV.21(d): one exists from some step on) is passed over.
    `Undecided` when the widths stop shrinking above the tolerance (the float floor, module docstring)
    or `max_iterations` is passed.

    Per component `C`, with the intervals strictly below already certified: (a) the charge interval
    `[1/Π eff̄^c, 1/Π eff̲^c]` (the charge is antitone in the export vector); (b) a checked subsolution at the
    lower charge and a checked supersolution at the upper one bracket the solved charge `Γ̄` on `C` (`Φ` nondecreasing in the
    charge, I.9(e); `solve.log_lower_bracket`, `log_upper_bracket`); (c) the rows, the stay gains, the
    walk counts and the in-component mean matrix in intervals read from (a), (b), a Collatz–Wielandt vector for
    the upper mean matrix (`certify_radius`), and the ledger IV.5(a) by the sign-split interval inverse
    `(I − M̲_C)^{-1} ≤ (I − M_C)^{-1} ≤ (I − M̄_C)^{-1}` applied to the positive and negative parts of the
    source, each product a CHECKED affine vector. `Undecided` when a check fails (a component within
    rounding of critical). IV.21(d) (the intervals shrink to points as the solves tighten) is what the
    widths show: at the solver's own tolerance they are a few thousand roundings wide.
    """
    if tolerance is not None:
        from ..measure.common import number, whole  # upward, inside the function (ARCHITECTURE §3)

        return _tightened(grammar, number(tolerance, "tolerance"), whole(max_iterations, "max_iterations", 1))
    from .diversity import DiversityCharge  # the family imports this module (its charge's band)

    resolved = resolve(DiversityCharge(), grammar)
    return _certified_supply(grammar, resolved.solution, np.zeros(len(grammar.productions)))


def tightening_iterations(grammar: Grammar, k: int) -> CertifiedExports:
    """Step `k` of IV.21(d)'s tightening, the procedure of IV.21(d)′: bottom-up over the
    condensation at equal shares, each component's bracket is `k` synchronous iterations of its cut operator
    — from below at the lower interval charge `γ̲_k = γ_{eff̄_k}`, from the structural bound at the upper
    one `γ̄_k = γ_{eff̲_k}` — and the component's export interval is read from that bracket by IV.21(c)
    (the sign-split interval inverse of the ledger), feeding the charge intervals of the components
    above. Every interval returned is certified under outward rounding (the iterations are read one-sidedly,
    so the lower one stays a checked subsolution and the upper one a checked supersolution; the lower
    iterations start at the component's least charge, IV.21(b)′). As `k` grows the brackets tighten
    at every component and every interval shrinks to its point (IV.21(e)), down to the float floor.
    `Undecided` at a step whose upper mean matrix has no checked certificate yet (IV.21(c) needs one;
    IV.21(d) gives one from some step on)."""
    from ..measure.common import whole  # upward, inside the function (ARCHITECTURE §3)

    return _certified_supply(grammar, None, np.zeros(len(grammar.productions)),
                             iterations=whole(k, "the step of the tightening"))


def _tightened(grammar: Grammar, tolerance: float, max_iterations: int) -> CertifiedExports:
    """`certified_exports(grammar, tolerance)`: the first doubled step whose widest interval meets it."""
    if not tolerance > 0:
        raise InvalidArgument("the tolerance of the certified exports is positive")
    k, previous, reason = 1, None, None
    while k <= max_iterations:
        try:
            found = tightening_iterations(grammar, k)
        except Undecided as e:  # no certificate yet at this step
            found, reason = None, e
        if found is not None:
            if found.width <= tolerance:
                return found
            if previous is not None and found.width >= previous.width * (1 - 1e-3):
                raise Undecided(f"IV.21(d): the export intervals stopped shrinking at width {found.width:.3g} "
                                f"(step {k}), above the tolerance {tolerance:.3g}: the float floor")
            previous = found
        k *= 2
    raise Undecided(f"IV.21(d): no step up to {max_iterations} iterations met the tolerance {tolerance:.3g}"
                    + ("" if previous is None else f" (width {previous.width:.3g})")
                    + ("" if reason is None or previous is not None else f": {reason}"))


def _certified_supply(grammar: Grammar, solution: Any, log_m: np.ndarray,
                      iterations: int | None = None) -> CertifiedExports:
    """IV.21(a)–(c) bottom-up from a cut solve of the Diversity family at shares `e^{log_m}` (its base at
    `log_m = 0`); the solve's own values are the guesses the checks start from. With `iterations = k`
    (`solution` then None) the component brackets are instead `k` synchronous iterations of the component's
    operator at the step's own interval charges (`_iteration_bracket`, IV.21(d)′), read in a frame
    of the component's own (scale: its largest upper log-charge; anchors: those of its lower charge)."""
    n_rules, n_prods = len(grammar.rules), len(grammar.productions)
    ell_lo, ell_hi = np.full(n_rules, np.nan), np.full(n_rules, np.nan)
    lg_lo, lg_hi = np.full(n_prods, np.nan), np.full(n_prods, np.nan)
    w_lo_all, w_hi_all = np.full(n_rules, np.nan), np.full(n_rules, np.nan)
    if iterations is None:
        scale, anchor, state = solution.log_scale, solution.log_anchor, solution.log_solved_charge
    else:
        scale, anchor = np.zeros(n_rules), np.zeros(n_rules)
    for piece in pieces(grammar):
        rules, prods, r = piece.rules, piece.prods, piece.rule_of
        # (a) the charge interval, from the export intervals strictly below (ln eff ≥ 0, IV.2)
        if piece.outside.nnz:
            lo_below = np.maximum(np.nan_to_num(ell_lo, nan=0.0), 0.0)
            hi_below = np.nan_to_num(ell_hi, nan=0.0)
            lg_lo[prods] = -mulvec_bounds(piece.outside, hi_below, entry_error=0.0)[1]
            lg_hi[prods] = -mulvec_bounds(piece.outside, lo_below, entry_error=0.0)[0]
        else:
            lg_lo[prods] = lg_hi[prods] = 0.0  # γ_D = 1: nothing below
        if iterations is not None:  # the component's own frame
            scale[rules] = float(np.max(lg_hi[prods]))
        s_C = float(scale[rules[0]])
        rel_lo, rel_hi = down(lg_lo[prods] - s_C), up(lg_hi[prods] - s_C)
        # (b) the component's solved charges: a checked subsolution at γ̲, a supersolution at γ̄
        n = grammar.n[rules].astype(float)
        lm = log_m[prods]
        if iterations is None:
            sigma, v = anchor[rules], state[rules]
        else:
            sigma = anchor[rules] = anchors(rel_lo, piece.inside, r, len(rules))
        sys_lo = LogSystem(rel_lo, piece.inside, lm, n, r, sigma=sigma)
        sys_hi = LogSystem(rel_hi, piece.inside, lm, n, r, sigma=sigma)
        if iterations is None:
            stored = LogSystem(solution.log_charge[prods], piece.inside, lm, n, r, sigma=sigma)
            w_lo, w_hi = band_bracket(stored, np.arange(len(prods)), (rel_lo, rel_hi), v, bool(piece.inside.nnz))
        else:
            w_lo, w_hi = _iteration_bracket(sys_lo, sys_hi, iterations)
        if w_hi is None:
            raise Undecided(f"IV.21(b): no checked supersolution of the component of rule "
                            f"{grammar.rules[rules[0]]!r}")
        w_lo_all[rules], w_hi_all[rules] = w_lo, w_hi
        # (c) the rows, the stay gains and the walk counts in intervals
        _, th_lo, _ = sys_lo.through_bounds(w_lo)
        _, _, th_hi = sys_hi.through_bounds(w_hi)
        log_n = np.log(n)
        top = lm + w_hi[r] - log_n[r] - th_lo
        bot = lm + w_lo[r] - log_n[r] - th_hi
        e_top = 8 * U * (np.abs(lm) + np.abs(w_hi[r]) + np.abs(log_n[r]) + np.abs(th_lo))
        e_bot = 8 * U * (np.abs(lm) + np.abs(w_lo[r]) + np.abs(log_n[r]) + np.abs(th_hi))
        with np.errstate(under="ignore"):
            P_hi = np.minimum(1.0, up(up(np.exp(np.minimum(0.0, up(top + e_top))))))
            P_lo = np.maximum(down(down(np.exp(down(bot - e_bot)))), 0.0)
        stay = np.diff(piece.inside.indptr) > 0
        e_g_lo = 8 * U * (np.abs(th_lo) + np.abs(sigma[r]) + np.abs(rel_hi))
        e_g_hi = 8 * U * (np.abs(th_hi) + np.abs(sigma[r]) + np.abs(rel_lo))
        g_lo = np.where(stay, np.maximum(down(th_lo + sigma[r] - rel_hi - e_g_lo), 0.0), 0.0)  # exits: g = 0
        g_hi = np.where(stay, up(th_hi + sigma[r] - rel_lo + e_g_hi), 0.0)
        f_lo, f_hi = down(g_lo - lm), up(g_hi - lm)  # g − ln m
        S_lo, S_hi = _weighted_row_sums(P_lo, P_hi, f_lo, f_hi, r, len(rules))
        e_N_lo = 8 * U * (np.abs(log_n) + abs(s_C) + np.abs(sigma) + np.abs(w_hi))
        e_N_hi = 8 * U * (np.abs(log_n) + abs(s_C) + np.abs(sigma) + np.abs(w_lo))
        lnN_lo = down(log_n - (s_C + sigma + w_hi) - e_N_lo)  # ln N_walk = ln n − ln W
        lnN_hi = up(log_n - (s_C + sigma + w_lo) + e_N_hi)
        src_lo, src_hi = down(lnN_lo + S_lo), up(lnN_hi + S_hi)
        if not piece.inside.nnz:  # all exits: ln eff = the source, read monotonically in the charge
            ell_lo[rules], ell_hi[rules] = _all_exit_exports(lm, lg_lo[prods], lg_hi[prods], r, len(rules),
                                                             P_lo, P_hi, src_lo, src_hi)
            continue
        M_lo, M_hi = _mean_bounds(piece, P_lo, P_hi)
        cert = certify_radius(M_hi)
        if not cert.finite:
            raise Undecided("IV.21(c): no Collatz–Wielandt vector x > 0 with M̄_C x < x on the component of rule "
                            f"{grammar.rules[rules[0]]!r}: {cert.describe()}", cert)
        ell_lo[rules], ell_hi[rules] = _centred_ledger(M_lo, M_hi, src_lo, src_hi)
    return CertifiedExports(grammar.rule_map(ell_lo), grammar.rule_map(ell_hi),
                            grammar.production_map(lg_lo), grammar.production_map(lg_hi),
                            grammar.rule_map(down(scale + anchor + w_lo_all)),
                            grammar.rule_map(up(scale + anchor + w_hi_all)), iterations)


def _iteration_bracket(sys_lo: LogSystem, sys_hi: LogSystem, k: int) -> tuple[np.ndarray, np.ndarray | None]:
    """One component's bracket at step `k` of IV.21(d)'s tightening (IV.21(d)′, IV.21(b)′), in
    anchored logs: `k` synchronous iterations of the cut operator at the lower charge `γ̲` from below and at
    the upper charge `γ̄` from the structural bound, each read under outward rounding so the results stay
    CHECKED.

    From below: the start is the least charge on the component (a state at most every `γ̲(p)` is a
    subsolution, I.11; positive, so the walk counts are finite from step `0`), and each iteration keeps
    `max(v, lo Φ(v))` — at most `Φ^k` of the start and, the maximum of two subsolutions being one, a
    subsolution throughout (IV.21(b)′). From above: the structural bound (I.D9), raised by `ln 2`
    until the check passes (`Φ(cy) ≤ cΦ(y)` for `c ≥ 1`), then `min(w, hi Φ(w))` — a supersolution
    throughout. None for the upper end when no checked supersolution is found."""
    least = float(np.min(sys_lo.log_gamma))
    v = down(least - sys_lo.sigma)
    for _ in range(k):
        v = np.maximum(v, sys_lo.phi_bounds(v)[0])
    w = sys_hi.bound()
    for _ in range(64):
        if sys_hi.is_checked_supersolution(w):
            break
        w = up(w + LN2)
    else:
        return v, None
    for _ in range(k):
        w = np.minimum(w, sys_hi.phi_bounds(w)[1])
    return v, w


def _all_exit_exports(lm, lg_lo, lg_hi, r, size, P_lo, P_hi, src_lo, src_hi):
    """`ln eff(R)` at an all-exit rule (no reference into its component, g = 0): the source itself,
    `ln Σ_p m_p/γ(p) − Σ_p P(p|R) ln m_p`; at equal shares `ln Σ_p below(p)` (IV.5(b)). Its first term is
    a log-sum-exp, nondecreasing in every `−ln γ(p)`, so it is enclosed from the charge interval alone
    (no row interval enters: the export does not amplify the widths below); the second term is enclosed
    from the row intervals. Intersected with the generic enclosure `[src_lo, src_hi]`."""
    k = np.bincount(r, minlength=size).astype(float)
    t_lo, t_hi = down(lm - lg_hi), up(lm - lg_lo)
    a_lo, a_hi = log_sum_exp(t_lo, r, size), log_sum_exp(t_hi, r, size)
    lo = down(a_lo - lse_error(k, a_lo))
    hi = up(a_hi + lse_error(k, a_hi))
    if np.any(lm != 0.0):
        q_lo, q_hi = _weighted_row_sums(P_lo, P_hi, -lm, -lm, r, size)
        lo = down(lo + q_lo)
        hi = up(hi + q_hi)
    return np.maximum(lo, src_lo), np.minimum(hi, src_hi)


def _weighted_row_sums(P_lo, P_hi, f_lo, f_hi, r, size) -> tuple[np.ndarray, np.ndarray]:
    """`Σ_{p∈R} P(p) f(p)` per rule, enclosed for every `P ∈ [P_lo, P_hi]` (`P ≥ 0`) and `f ∈ [f_lo, f_hi]`:
    each product taken at the end of `P` its sign calls for and rounded outward, then the float row sums
    moved outward by their a-priori error `γ_{k+1} Σ|t| + k·2^-1074` (`k` the terms of the row; `certify`)."""
    with np.errstate(under="ignore"):
        t_lo = down(np.where(f_lo >= 0, P_lo * f_lo, P_hi * f_lo))
        t_hi = up(np.where(f_hi >= 0, P_hi * f_hi, P_lo * f_hi))
    k = np.bincount(r, minlength=size).astype(float)
    def pad(t):
        return dot_error(k + 1) * np.bincount(r, np.abs(t), minlength=size) + k * SUBNORMAL
    return (down(np.bincount(r, t_lo, minlength=size) - pad(t_lo)),
            up(np.bincount(r, t_hi, minlength=size) + pad(t_hi)))


def _centred_ledger(M_lo, M_hi, src_lo, src_hi) -> tuple[np.ndarray, np.ndarray]:
    """`ℓ̲ ≤ (I − M)^{-1} s ≤ ℓ̄` for every `M ∈ [M̲, M̄]` and `s ∈ [s̲, s̄]` (IV.21(c)), in centred form.

    With a float `ℓ̂ ≈ (I − M̂)^{-1} ŝ` at the midpoints, `ℓ − ℓ̂ = (I − M)^{-1} ρ` exactly, `ρ = s − ℓ̂ + M ℓ̂`;
    `ρ` is enclosed from the intervals (`M ℓ̂` split at the sign of `ℓ̂`), and `(I − M)^{-1} ρ` by the
    sign-split interval inverse `(I − M̲)^{-1} ≤ (I − M)^{-1} ≤ (I − M̄)^{-1}` on the positive and negative
    parts of `ρ`, each a CHECKED affine vector. The inverse then multiplies only the residual's width, not
    the source's size (the plain sign split of IV.21(c) applied to `s` itself is the same statement with
    `ℓ̂ = 0`)."""
    mid = sp.csr_matrix(M_lo + (M_hi - M_lo) * 0.5)
    ell = _float_solve(mid, 0.5 * (src_lo + src_hi))
    if not np.all(np.isfinite(ell)):
        ell = np.zeros(len(src_lo))
    pos, neg = np.maximum(ell, 0.0), np.maximum(-ell, 0.0)
    m_lo = down(mulvec_bounds(M_lo, pos, entry_error=0.0)[0] - mulvec_bounds(M_hi, neg, entry_error=0.0)[1])
    m_hi = up(mulvec_bounds(M_hi, pos, entry_error=0.0)[1] - mulvec_bounds(M_lo, neg, entry_error=0.0)[0])
    res_lo = down(down(src_lo - ell) + m_lo)
    res_hi = up(up(src_hi - ell) + m_hi)
    hi = up(_affine_upper(M_hi, np.maximum(res_hi, 0.0)) - _affine_lower(M_lo, np.maximum(-res_hi, 0.0)))
    lo = down(_affine_lower(M_lo, np.maximum(res_lo, 0.0)) - _affine_upper(M_hi, np.maximum(-res_lo, 0.0)))
    return down(ell + lo), up(ell + hi)


def _mean_bounds(piece: Piece, P_lo: np.ndarray, P_hi: np.ndarray) -> tuple[sp.csr_matrix, sp.csr_matrix]:
    """`M̲_C ≤ M_C ≤ M̄_C` entrywise from the row bounds: `M(R, S) = Σ_{p∈R} P(p|R) c_p(S)` in the component,
    each entry a sum of at most `n_R` nonnegative products, bounded a priori and moved outward."""
    size, r = len(piece.rules), piece.rule_of
    k = float(np.max(np.bincount(r, minlength=size)))
    rel = 2.0 * float(dot_error(k + 1))
    out = []
    for P, sign in ((P_lo, -1.0), (P_hi, 1.0)):
        agg = sp.csr_matrix((P, (r, np.arange(len(P)))), shape=(size, len(P)))
        M = (agg @ piece.inside).tocsr()
        if sign > 0:
            M.data = up(up(M.data * (1.0 + rel)) + k * SUBNORMAL)
        else:
            M.data = np.maximum(down(down(M.data * (1.0 - rel)) - k * SUBNORMAL), 0.0)
        out.append(M)
    return out[0], out[1]


PUSHES = (1e-15, 1e-13, 1e-11, 1e-9, 1e-6, 1e-3)  # the slack tried, relative to the largest value


def _float_solve(M: sp.csr_matrix, y: np.ndarray) -> np.ndarray:
    try:
        with np.errstate(all="ignore"):
            x = resolvent_solve(M, y)
    except np.linalg.LinAlgError:
        return np.full(len(y), np.nan)
    return np.where(np.isfinite(x), x, np.nan)


def _directions(M: sp.csr_matrix, y: np.ndarray):
    """The float solution of `(I − M) x = y` and the growth direction `z = (I − M)^{-1} 𝟙 ≥ 𝟙`, scaled so
    that `max z = max x`: moving `x` by `ε z` moves `(I − M) x` by `ε` at every row, the slack a check needs."""
    x = np.maximum(_float_solve(M, y), 0.0)
    z = _float_solve(M, np.ones(len(y)))
    if not (np.all(np.isfinite(x)) and np.all(np.isfinite(z)) and np.all(z > 0)):
        return None
    return x, z * (float(np.max(x)) / float(np.max(z)))


def _affine_upper(M: sp.csr_matrix, y: np.ndarray) -> np.ndarray:
    """A CHECKED `x ≥ (I − M)^{-1} y` for `y ≥ 0` (`ρ(M) < 1` certified by the caller): `x ≥ y + M x` under
    outward rounding, then `(I − M)^{-1} ≥ 0` gives it. Candidates `x + ε z` along the growth direction."""
    if not np.any(y > 0):
        return np.zeros(len(y))
    found = _directions(M, y)
    if found is not None:
        x, z = found
        for push in PUSHES:
            cand = up(x + push * z)
            if np.all(up(y + mulvec_bounds(M, cand, entry_error=0.0)[1]) <= cand):
                return cand
    raise Undecided("IV.21(c): no checked upper solution of the component ledger (I − M̄_C) x = source")


def _affine_lower(M: sp.csr_matrix, y: np.ndarray) -> np.ndarray:
    """A CHECKED `0 ≤ x ≤ (I − M)^{-1} y` for `y ≥ 0`: `x ≤ y + M x` under outward rounding (iterate it:
    `x ≤ Σ_{j<J} M^j y + M^J x → (I − M)^{-1} y`); candidates `x − ε z` clipped at zero; zero always
    qualifies."""
    if not np.any(y > 0):
        return np.zeros(len(y))
    found = _directions(M, y)
    if found is not None:
        x, z = found
        for push in PUSHES:
            cand = np.maximum(down(x - push * z), 0.0)
            if np.all(down(y + mulvec_bounds(M, cand, entry_error=0.0)[0]) >= cand):
                return cand
    return np.zeros(len(y))


__all__ = ["CertifiedExports", "certified_exports", "tightening_iterations"]
