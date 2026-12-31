"""The decorated law's powered sum `Ỹ_β` of V.43(d) on the count tower (`forced.py` is the facade; its docstring
holds the mathematics, `ForcedLaw.powered_sum`).
"""

from __future__ import annotations

import math
from typing import TYPE_CHECKING

import numpy as np

from ...errors import SolveFailed
from ...systems import solve_component
from .forced_skeleton import GRID_STATES, Skeleton, _lse_at, _outward, _pad, _scatter_lse, _solve_sum, logsumexp

if TYPE_CHECKING:  # annotations only: the law reads this module
    from .forced_law import ForcedLaw


class _Diverges(Exception):
    """A level of the decorated powered system is not subcritical at the order read."""


def _powered_values(sk: Skeleton, A: ForcedLaw, beta: float) -> dict:
    """Per component (bottom-up), `ln Y_β` as `(3, ·)` (lower / value / upper): an acyclic rule's `(3, 2)`
    (unlabelled, labelled), a cyclic component's entry values `(3, rules)`."""
    out: dict[int, np.ndarray] = {}
    for k in range(len(sk.comps)):
        pos = sk.cyc_pos[k]
        out[k] = _powered_acyclic(sk, k, out, beta) if pos < 0 else _powered_cyclic(sk, k, int(pos), A, out, beta)
    return out


def _powered_child(sk: Skeleton, S: int, out: dict, labelled: bool = False) -> np.ndarray:
    v = out[sk.comp_of[S]]
    if sk.cyc[S] >= 0:
        return v[:, sk.local[S]]
    return v[:, 1] if labelled else v[:, 0]


def _powered_acyclic(sk: Skeleton, k: int, out: dict, beta: float) -> np.ndarray:
    R = sk.comps[k].rules[0]
    unl, lab = [], []
    for p in sk.rule_prods[R]:
        ch = [_powered_child(sk, S, out) for S in sk.children[p]]
        tot = sum(ch, np.zeros(3))
        unl.append(beta * sk.logP[p] + tot)
        if sk.lr[p]:
            J = sk.reaching_kids[p]
            t = [tot - ch[j] + _powered_child(sk, sk.children[p][j], out, True) for j in J]
            lab.append(beta * (sk.logPlr[p] - math.log(len(J))) + logsumexp(np.array(t), axis=0))
    terms = len(sk.rule_prods[R]) * (4 + max(sk.ref_count[p] for p in sk.rule_prods[R]))
    res = np.empty((3, 2))
    res[:, 0] = _outward(logsumexp(np.array(unl), axis=0), terms)
    res[:, 1] = _outward(logsumexp(np.array(lab), axis=0), terms) if lab else res[:, 0]
    return res


def _powered_cyclic(sk: Skeleton, k: int, pos: int, A: ForcedLaw, out: dict, beta: float) -> np.ndarray:
    part = sk.parts[pos]
    o = np.zeros((3, len(part.prods)))  # per production, its out-of-component children's values
    for j, p in enumerate(part.prods):
        for c, S in enumerate(sk.children[p]):
            if c not in sk.inside[p]:
                o[:, j] += _powered_child(sk, S, out)
    log_a = beta * sk.logP[part.prods] + o[1]
    verdict = solve_component(log_a, part.inside_csr, part.rule_of, part.n, 0.0,
                              np.maximum(o[2] - o[1], 0.0) + _pad(o[1], 4), np.maximum(o[1] - o[0], 0.0) + _pad(o[1], 4))
    if not np.all(np.isfinite(verdict.log)):
        raise _Diverges()
    y0 = np.stack([verdict.log - verdict.width_down, verdict.log, verdict.log + verdict.width_up])
    L, w = A.range_of(pos)
    if (L, w) == (0, 1):
        return y0
    top = L + w - 1
    n = part.n
    if n * (top + 1) > GRID_STATES:
        raise SolveFailed(f"the powered tower of a component of {n} rules at count {top} passes {GRID_STATES} states")
    out_of = dict(zip(part.prods.tolist(), o.T))
    stays = part.stays
    os_ = np.array([out_of[int(p)] for p in stays]).T  # (3, stays)
    Y = np.full((3, n, top + 1), -np.inf)
    Y[:, :, 0] = y0
    PS = np.full((3, n, top + 2), -np.inf)  # PS[.., r] = ln Σ_{u<r} Y[.., u]
    PS[:, :, 1] = y0
    kmax = int(part.stay_k.max())
    terms = kmax + part.max_rule_prods + 8
    exit_rules = np.flatnonzero(part.is_exit_rule)
    for r in range(1, top + 1):
        lr = beta * math.log(r)
        acc = np.full((3, n), -np.inf)
        for kk, (idx, kids) in part.exit_groups.items():
            F = PS[:, kids, r] - lr  # (3, G, kk): a fresh child's powered sum over its draw
            C = Y[:, kids, r - 1]  # the continuation at r − 1
            fs = F.sum(axis=2)
            with np.errstate(invalid="ignore"):
                T = logsumexp(np.stack([fs - F[:, :, c] + C[:, :, c] for c in range(kk)]), axis=0)
            val = beta * (sk.logPf[stays[idx]] - math.log(kk)) + os_[:, idx] + T
            acc = _scatter_lse(acc, val, part.stay_rule[idx])
        Y[:, exit_rules, r] = _outward(acc[:, exit_rules], terms)
        if part.m:
            coefs, const = [], np.full((3, part.m), -np.inf)
            for kk, (idx, kids) in part.ef_groups.items():
                mask = part.ef_mask[kk]
                F = PS[:, kids, r] - lr
                fs = F.sum(axis=2)
                base = beta * (sk.logP[stays[idx]] - math.log(kk)) + os_[:, idx]  # (3, G)
                with np.errstate(invalid="ignore"):
                    unk = base[..., None] + fs[..., None] - F  # (3, G, kk): the coefficient of continuation c
                known = np.where(mask[None], -np.inf, unk + Y[:, kids, r])
                with np.errstate(invalid="ignore"):
                    cst = logsumexp(known, axis=2)
                _lse_at(const, part.ef_pos[part.stay_rule[idx]], cst)
                coefs.append(unk[:, mask])
            coef = np.concatenate(coefs, axis=1) if coefs else np.zeros((3, 0))
            if len(coef[0]):  # subcritical at this count? the float radius of the value channel's linear system
                Am = np.zeros((part.m, part.m))
                np.add.at(Am, (part.term_owner, part.term_kid), np.exp(np.minimum(coef[2], 700.0)))
                if float(np.max(np.abs(np.linalg.eigvals(Am)))) >= 1.0:
                    raise _Diverges()
            Y[:, part.ef, r] = _solve_sum(part, coef, _outward(const, terms), terms)
        PS[:, :, r + 1] = np.logaddexp(PS[:, :, r], Y[:, :, r])
    block = Y[:, :, L:L + w]
    return _outward(logsumexp(block, axis=-1) - beta * math.log(w), w + 8)
