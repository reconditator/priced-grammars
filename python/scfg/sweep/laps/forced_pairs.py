"""The pair skeleton of the forced law (II.D22/V.D22, V.48): the cross collision mass `⟨μ, μ′⟩` of two forced laws
of one base, per component bottom-up on the pair tower `(R, r, r′)`, a no-choice component in closed form
(`forced.py` is the facade; its docstring holds the mathematics, "**The law on derivations**", `collision`).
"""

from __future__ import annotations

import math
from typing import TYPE_CHECKING

import numpy as np

from ...errors import SolveFailed
from ...systems import solve_component
from . import forced_skeleton
from .forced_skeleton import (
    GRID_STATES,
    Skeleton,
    _geom,
    _lse_at,
    _out_sums,
    _outward,
    _pad,
    _Part,
    _prefix,
    _residue_bounds,
    _scatter_lse,
    _segments,
    _solve_sum,
    logsumexp,
)

if TYPE_CHECKING:  # annotations only: the law reads this module
    from .forced_law import ForcedLaw

CHUNK = 1 << 15  # the differences of counts summed at once in a no-choice component's closed form
LN2 = math.log(2.0)


def _pair_values(sk: Skeleton, A: ForcedLaw, B: ForcedLaw) -> dict:
    """Per component (bottom-up), the pair values its parents read: an acyclic rule's `(3, 2, 2)` (lower / value /
    upper × bit under A × bit under B), a cyclic component's entry values `(3, rules)`; `ln`."""
    out: dict[int, np.ndarray] = {}
    for k in range(len(sk.comps)):
        key = ("pair", k, int(A.sig[k]), int(B.sig[k]))
        got = sk.pair_cache.get(key)
        if got is None:
            pos = sk.cyc_pos[k]
            got = _pair_acyclic(sk, k, out) if pos < 0 else _pair_cyclic(sk, k, int(pos), A, B, out)
            sk.pair_cache[key] = got
        out[k] = got
    sk.trim()
    return out


def _pair_child(sk: Skeleton, S: int, out: dict) -> np.ndarray:
    """A child's pair values as `(3, 2, 2)`: an acyclic rule's own, a cyclic rule's entry value at every bit pair."""
    v = out[sk.comp_of[S]]
    if sk.cyc[S] >= 0:
        e = v[:, sk.local[S]]
        return np.broadcast_to(e[:, None, None], (3, 2, 2))
    return v


def _pair_acyclic(sk: Skeleton, k: int, out: dict) -> np.ndarray:
    R = sk.comps[k].rules[0]
    terms = {(a, b): [] for a in (0, 1) for b in (0, 1)}
    for p in sk.rule_prods[R]:
        ch = [_pair_child(sk, S, out) for S in sk.children[p]]
        s00 = sum((c[:, 0, 0] for c in ch), np.zeros(3))
        terms[0, 0].append(2 * sk.logP[p] + s00)
        if not sk.lr[p]:
            continue
        J = sk.reaching_kids[p]
        # one side labelled: the labelled child c* in J
        t10 = [s00 - ch[c][:, 0, 0] + ch[c][:, 1, 0] for c in J]
        t01 = [s00 - ch[c][:, 0, 0] + ch[c][:, 0, 1] for c in J]
        t11 = []
        for c in J:
            for d in J:
                if c == d:
                    t11.append(s00 - ch[c][:, 0, 0] + ch[c][:, 1, 1])
                else:
                    t11.append(s00 - ch[c][:, 0, 0] - ch[d][:, 0, 0] + ch[c][:, 1, 0] + ch[d][:, 0, 1])
        nJ = math.log(len(J))
        terms[1, 0].append(sk.logPlr[p] + sk.logP[p] + logsumexp(np.array(t10), axis=0) - nJ)
        terms[0, 1].append(sk.logP[p] + sk.logPlr[p] + logsumexp(np.array(t01), axis=0) - nJ)
        terms[1, 1].append(2 * sk.logPlr[p] + logsumexp(np.array(t11), axis=0) - 2 * nJ)
    res = np.full((3, 2, 2), -np.inf)
    width = len(sk.rule_prods[R]) * (4 + max(sk.ref_count[p] for p in sk.rule_prods[R]) ** 2)
    for (a, b), ts in terms.items():
        if ts:
            res[:, a, b] = _outward(logsumexp(np.array(ts), axis=0), width)
    if not np.isfinite(res[1, 1, 0]):  # never labelled: the labelled values are the unlabelled ones (never read)
        res[:, 1, :] = res[:, 0, :]
        res[:, :, 1] = res[:, :, 0]
    return res


def _pair_cyclic(sk: Skeleton, k: int, pos: int, A: ForcedLaw, B: ForcedLaw, out: dict) -> np.ndarray:
    part = sk.parts[pos]
    o = _out_sums(sk, part, lambda S: _pair_child(sk, S, out)[:, 0, 0], np.zeros(3)).T  # (3, prods)
    log_a = 2 * sk.logP[part.prods] + o[1]
    verdict = solve_component(log_a, part.inside_csr, part.rule_of, part.n, 0.0,
                              np.maximum(o[2] - o[1], 0.0) + _pad(o[1], 4), np.maximum(o[1] - o[0], 0.0) + _pad(o[1], 4))
    if not np.all(np.isfinite(verdict.log)):
        raise SolveFailed("the caller's own cross system on a component is not finite")
    y0 = np.stack([verdict.log - verdict.width_down, verdict.log, verdict.log + verdict.width_up])
    (L1, w1), (L2, w2) = A.range_of(pos), B.range_of(pos)
    if (L1, w1) == (0, 1) and (L2, w2) == (0, 1):
        return y0
    out_by_prod = dict(zip(part.prods.tolist(), o.T))
    if part.no_choice and forced_skeleton.CLOSED_FORMS:
        return _pair_cycle_entries(sk, part, y0, out_by_prod, (L1, w1, L2, w2))
    return _pair_grid(sk, part, y0, out_by_prod, (L1, w1, L2, w2))


def _pair_grid(sk: Skeleton, part: _Part, y0: np.ndarray, outp: dict, rng: tuple[int, int, int, int]) -> np.ndarray:
    """The pair tower of one component: `Y[·, R, r, r′]` above the level `(0, 0)`, row by row (the exit rules of a row read
    lower rows only), the exit-free rules of a row pair by pair (their system at the pair); the entries averaged."""
    L1, w1, L2, w2 = rng
    R1, R2 = L1 + w1 - 1, L2 + w2 - 1
    n = part.n
    if n * (R1 + 1) * (R2 + 1) > GRID_STATES:
        raise SolveFailed(f"the pair tower of a component of {n} rules at counts {R1} x {R2} passes "
                          f"{GRID_STATES} states")
    NEG = -np.inf
    Y = np.full((3, n, R1 + 1, R2 + 1), NEG)
    ROW = np.full((3, n, R1 + 1, R2 + 2), NEG)  # ROW[.., a, b] = ln Σ_{u′<b} Y[.., a, u′]
    COL = np.full((3, n, R1 + 2, R2 + 1), NEG)  # COL[.., a, b] = ln Σ_{u<a} Y[.., u, b]
    PS = np.full((3, n, R1 + 2, R2 + 2), NEG)  # PS[.., a, b] = ln Σ_{u<a, u′<b} Y
    Y[:, :, 0, 0] = y0
    stays = part.stays
    logP, logPf = sk.logP[stays], sk.logPf[stays]
    o = np.array([outp[int(p)] for p in stays]).T  # (3, stays)
    kmax = int(part.stay_k.max())
    terms = kmax * kmax + part.max_rule_prods + 4
    exit_rules = np.flatnonzero(part.is_exit_rule)
    ef = part.ef

    def cells(r: int, rp: np.ndarray) -> np.ndarray:
        """`Y[·, exit rules, r, rp]` for a vector of counts `rp` under B (every child state read is already filled)."""
        V = len(rp)
        aC, aF = (r - 1, r) if r > 0 else (0, 1)
        bC = np.where(rp > 0, rp - 1, 0)
        bF = np.where(rp > 0, rp, 1)
        coef = (logPf if r > 0 else logP)[None, :, None] + np.where(rp > 0, logPf[:, None], logP[:, None])[None] \
            + o[:, :, None]  # (3, stays, V)
        acc = np.full((3, n, V), NEG)
        for kk, (idx, kids) in part.exit_groups.items():
            cc = Y[:, kids, aC, :][..., bC]  # (3, G, kk, V)
            cf = ROW[:, kids, aC, :][..., bF] - np.log(bF)
            fc = COL[:, kids, aF, :][..., bC] - math.log(aF)
            ff = PS[:, kids, aF, :][..., bF] - np.log(bF) - math.log(aF)
            fsum = ff.sum(axis=2)  # (3, G, V)
            if kk == 1:
                T = cc[:, :, 0, :]
            else:
                parts = []
                for c in range(kk):
                    for d in range(kk):
                        if c == d:
                            parts.append(fsum + cc[:, :, c] - ff[:, :, c])
                        else:
                            parts.append(fsum + cf[:, :, c] - ff[:, :, c] + fc[:, :, d] - ff[:, :, d])
                with np.errstate(invalid="ignore"):
                    T = logsumexp(np.stack(parts), axis=0) - 2 * math.log(kk)
            val = coef[:, idx] + T  # (3, G, V)
            acc = _scatter_lse(acc, val, part.stay_rule[idx])
        return _outward(acc[:, exit_rules], terms)

    def exit_free(r: int, b: int) -> np.ndarray:
        """`Y[·, exit-free, r, b]`: the linear system at the pair, every state it reads but its own already filled."""
        coefs, const = [], np.full((3, part.m), NEG)
        for kk, (idx, kids) in part.ef_groups.items():
            mask = part.ef_mask[kk]
            cp = 2 * logP[idx] + o[:, idx]  # (3, G): both sides the caller's row (all productions are stays)
            if r > 0 and b > 0:
                ff = PS[:, kids, r, b] - math.log(r) - math.log(b)  # (3, G, kk)
                cf = ROW[:, kids, r, b] - math.log(b)
                fc = COL[:, kids, r, b] - math.log(r)
                fsum = ff.sum(axis=2)
                unk = cp[..., None] - 2 * math.log(kk) + fsum[..., None] - ff
                parts = [np.where(mask[None, :, c], NEG, unk[:, :, c] + Y[:, kids[:, c], r, b]) for c in range(kk)]
                for c in range(kk):
                    for d in range(kk):
                        if c != d:
                            parts.append(cp - 2 * math.log(kk) + fsum - ff[:, :, c] - ff[:, :, d]
                                         + cf[:, :, c] + fc[:, :, d])
            else:
                fr = (COL[:, kids, r, 0] - math.log(r)) if r > 0 else (ROW[:, kids, 0, b] - math.log(b))
                fsum = fr.sum(axis=2)
                unk = cp[..., None] - math.log(kk) + fsum[..., None] - fr
                parts = [np.where(mask[None, :, c], NEG, unk[:, :, c] + Y[:, kids[:, c], r, b]) for c in range(kk)]
            with np.errstate(invalid="ignore"):
                cst = logsumexp(np.stack(parts), axis=0)  # (3, G)
            _lse_at(const, part.ef_pos[part.stay_rule[idx]], cst)
            coefs.append(unk[:, mask])
        coef = np.concatenate(coefs, axis=1) if coefs else np.zeros((3, 0))
        return _solve_sum(part, coef, _outward(const, terms), terms)

    def advance_row(r: int, b: int) -> None:
        """The prefixes of row `r` through column `b` (its exit-free states just filled)."""
        ROW[:, :, r, b + 1] = np.logaddexp(ROW[:, :, r, b], Y[:, :, r, b])

    # row 0: the B side takes forced stays, sequential in its count (the prefixes of row 0 kept up to date as it fills)
    for b in range(1, R2 + 1):
        ROW[:, :, 0, 1:b + 1] = np.logaddexp.accumulate(Y[:, :, 0, :b], axis=-1)
        COL[:, :, 1, :b] = Y[:, :, 0, :b]
        PS[:, :, 1, :b + 1] = ROW[:, :, 0, :b + 1]
        Y[:, exit_rules, 0, b] = cells(0, np.array([b]))[:, :, 0]
        if part.m:
            Y[:, ef, 0, b] = exit_free(0, b)
    _fill_row_prefix(Y, ROW, COL, PS, 0)
    for r in range(1, R1 + 1):
        Y[:, exit_rules, r, 0] = cells(r, np.array([0]))[:, :, 0]
        if R2 >= 1:
            Y[:, exit_rules, r, 1:] = cells(r, np.arange(1, R2 + 1))
        if part.m:
            for b in range(R2 + 1):
                Y[:, ef, r, b] = exit_free(r, b)
                advance_row(r, b)
        _fill_row_prefix(Y, ROW, COL, PS, r)
    block = Y[:, :, L1:L1 + w1, L2:L2 + w2].reshape(3, n, -1)
    return _outward(logsumexp(block, axis=-1) - math.log(w1) - math.log(w2), w1 * w2)


def _fill_row_prefix(Y, ROW, COL, PS, r: int) -> None:
    ROW[:, :, r, 1:] = np.logaddexp.accumulate(Y[:, :, r, :], axis=-1)
    COL[:, :, r + 1, :] = np.logaddexp(COL[:, :, r, :], Y[:, :, r, :])
    PS[:, :, r + 1, :] = np.logaddexp(PS[:, :, r, :], ROW[:, :, r, :])


def _cycle_pair_sum(lk: np.ndarray, la: np.ndarray, ly: np.ndarray, i: int, L1: int, w1: int, L2: int,
                    w2: int, origin: bool = True) -> tuple[float, float]:
    """`ln Σ_{r ∈ [L1, L1+w1), r′ ∈ [L2, L2+w2)} Y(i, r, r′)` on a cycle of segments, where
    `Y(i, r, r′) = K(i, k) A(i + k, m) y0(i + k + m)`, `k = min(r, r′)`, `m = |r − r′|`, `K` the product of the
    both-forced coefficients `κ` along the segments and `A` of the one-sided `α`. Without `origin` the pair `(0, 0)`
    is left out. Returns `(ln sum, ln tail)`: the sum over the differences read, and a bound on those left unread
    (the differences decay geometrically as `α` round the cycle is below one)."""
    lo, hi = _cycle_half(lk, la, ly, i, L1, w1, L2, w2, 0, origin)
    lo2, hi2 = _cycle_half(lk, la, ly, i, L2, w2, L1, w1, 1, origin)
    return float(np.logaddexp(lo, lo2)), float(np.logaddexp(hi, hi2))


def _cycle_half(lk, la, ly, i, La, wa, Lb, wb, m_min, origin=True) -> tuple[float, float]:
    """The pairs with the A-side count `k + m ∈ [La, La+wa)` and the B-side `k ∈ [Lb, Lb+wb)`, `m ≥ m_min`."""
    n = len(lk)
    LK = _prefix(lk)
    LA = _prefix(la)
    LKc, LAc = float(LK[0, n]), float(LA[0, n])
    LKp = LK[i]
    m_lo = max(m_min, La - (Lb + wb - 1))
    m_hi = La + wa - 1 - Lb
    if m_lo > m_hi:
        return -np.inf, -np.inf
    s = np.arange(n)
    j = (i + s) % n
    # the total of K over the B-side counts: the tail's scale
    qa, qb = _residue_bounds(Lb, Lb + wb - 1, s, n)
    k_tot = float(logsumexp(_geom(LKc, qa, qb) + LKp[s]))
    ymax = float(np.max(ly))
    acc = -np.inf
    m = m_lo
    step = max(64, CHUNK // n)
    while m <= m_hi:
        M = min(step, m_hi - m + 1)
        ms = m + np.arange(M, dtype=np.int64)
        ka = np.maximum(Lb, La - ms)
        if not origin:
            ka = np.where(ms == 0, np.maximum(ka, 1), ka)
        kb = np.minimum(Lb + wb - 1, La + wa - 1 - ms)
        qm, sm = np.divmod(ms, n)
        a_, b_ = _residue_bounds(ka[:, None], kb[:, None], s[None, :], n)
        g = _geom(LKc, a_, b_)  # (M, n)
        term = g + LKp[s][None, :] + qm[:, None].astype(float) * LAc + LA[j[None, :], sm[:, None]] \
            + ly[(j[None, :] + sm[:, None]) % n]
        acc = float(np.logaddexp(acc, logsumexp(term)))
        m += M
        if m > m_hi:
            return acc, acc
        if LAc >= 0:  # no decay to bound the unread differences by: read them all
            continue
        tail = k_tot + ymax + math.log(n) + (m // n) * LAc - math.log(-math.expm1(LAc))
        if tail < acc - 60 * LN2:
            return acc, float(np.logaddexp(acc, tail))
    return acc, acc


def _pair_cycle_entries(sk: Skeleton, part: _Part, y0: np.ndarray, outp: dict, rng) -> np.ndarray:
    L1, w1, L2, w2 = rng
    n = part.n
    stays = part.stays[part.cycle_stay]  # the stay at each cycle position
    is_exit_rule = part.is_exit_rule[part.cycle]
    lk = np.array([outp[int(p)] for p in stays]).T  # (3, n): the out-of-component pair values
    lp = sk.logP[stays]
    kap = lk + np.where(is_exit_rule, 0.0, 2 * lp)[None, :]  # both sides positive: Pf² = 1 at an exit rule, P² where it passes
    alp = lk + np.where(is_exit_rule, lp, 2 * lp)[None, :]  # one side spent: Pf·P at an exit rule, P² where it passes
    ly = y0[:, part.cycle]
    lk_s, la_s, ly_s, shift = [], [], [], []
    for ch in range(3):
        seg_k, before = _segments(part, kap[ch])
        seg_a, _ = _segments(part, alp[ch])
        lk_s.append(seg_k)
        la_s.append(seg_a)
        ly_s.append(ly[ch][part.seg_start])
        shift.append(before)
    origin = L1 == 0 and L2 == 0
    res = np.empty((3, n))
    for i in range(n):
        s = int(part.seg_of[i])
        got = []
        for ch, pick in ((0, 0), (1, 0), (2, 1)):
            v = _cycle_pair_sum(lk_s[ch], la_s[ch], ly_s[ch], s, L1, w1, L2, w2, origin=False)[pick] - shift[ch][i]
            if origin:
                v = float(np.logaddexp(v, ly[ch][i]))
            got.append(v)
        res[:, part.cycle[i]] = got
    norm = math.log(w1) + math.log(w2)
    return _outward(res - norm, 8 * n + 64)
