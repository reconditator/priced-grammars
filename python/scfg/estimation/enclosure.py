"""The share enclosure of a sampled environment (VI.12, last clause).

`share_enclosure` bounds the share vector `χ_γ⁻¹(Q^env)` of every law in the visit box whose expected charges lie
in a bracket: per production a linear-fractional program over the box row, solved by Dinkelbach's iteration in
floats and certified by the LP dual of a fractional knapsack under outward rounding. The mathematics is in the
docstring of `estimation.decision`, which re-exports `share_enclosure`.

## Implements
VI.12's last clause (the share enclosure; G43).

## Scope
As `estimation.decision`'s.
"""

from __future__ import annotations

import numpy as np
import scipy.sparse as sp

from ..certify import U, down, up
from ..certify import gamma as rounding_gamma
from ..errors import InvalidArgument, WrongType
from ..grammar import Grammar
from ..moves.inputs import kind_of, number_array, read_grammar
from .corners import Box, require_box

ENCLOSURE_WIDENING = (0.0, 1e-15, 1e-13, 1e-11, 1e-9, 1e-7, 1e-5, 1e-3)  # outward widenings tried
DINKELBACH_STEPS = 50


def _knapsack_argmax(w: np.ndarray, lo: np.ndarray, hi: np.ndarray) -> tuple[np.ndarray, float]:
    """A maximiser of `Σ_j w_j q_j` over `{lo ≤ q ≤ hi, Σ q = 1}` (float greedy) and the threshold `μ` of
    its fill (the weight where the spare runs out), the LP dual's near-optimal multiplier."""
    order = np.argsort(-w, kind="stable")
    q = lo.copy()
    spare = 1.0 - lo.sum()
    mu = float(w[order[0]])
    for j in order:
        take = min(hi[j] - lo[j], max(spare, 0.0))
        q[j] += take
        spare -= take
        mu = float(w[j])
        if spare <= 0.0:
            break
    return q, mu


def _knapsack_upper(w: np.ndarray, lo: np.ndarray, hi: np.ndarray) -> float:
    """A certified upper bound on `max {Σ_j w_j q_j : lo ≤ q ≤ hi, Σ q = 1}`: the LP dual at the greedy
    threshold `μ`, `μ + Σ_{w_j ≥ μ} (w_j − μ) hi_j + Σ_{w_j < μ} (w_j − μ) lo_j` (weak duality: at every `μ`), each
    product rounded up and the sum padded by its rounding."""
    _, mu = _knapsack_argmax(w, lo, hi)
    d = up(w - mu)
    t = up(d * np.where(w >= mu, hi, lo))
    total = float(mu + t.sum())
    pad = float(rounding_gamma(len(t) + 2)) * (abs(mu) + float(np.abs(t).sum()))
    return float(up(up(total) + up(pad)))


def _share_bounds_row(j: int, a_lo: np.ndarray, a_hi: np.ndarray, lo: np.ndarray, hi: np.ndarray) -> tuple[float, float]:
    """Certified `(lower, upper)` on `n q_j a_j / Σ q a` over the box row and `a_lo ≤ a ≤ a_hi` (see the module)."""
    n = float(len(a_lo))
    others = np.arange(len(a_lo)) != j

    def ratio(q: np.ndarray, aj: float, rest: np.ndarray) -> float:
        den = q[j] * aj + float(q[others] @ rest[others])
        return n * q[j] * aj / den if den > 0 else 0.0

    def is_upper(lam: float) -> bool:  # max_q [(n − λ) a_hi_j q_j − λ Σ_{others} a_lo q] ≤ 0
        w = up(-down(lam * a_lo))
        w[j] = float(up(up(n - lam) * a_hi[j]))
        return _knapsack_upper(w, lo, hi) <= 0.0

    def is_lower(lam: float) -> bool:  # max_q [λ Σ_{others} a_hi q − (n − λ) a_lo_j q_j] ≤ 0
        w = up(lam * a_hi)
        w[j] = float(up(-down(down(n - lam) * a_lo[j])))
        return _knapsack_upper(w, lo, hi) <= 0.0

    lam = 0.0  # Dinkelbach for the maximum of N/D: q = argmax N − λD, λ ← N(q)/D(q)
    for _ in range(DINKELBACH_STEPS):
        w = -lam * a_lo
        w[j] = (n - lam) * a_hi[j]
        q, _ = _knapsack_argmax(w, lo, hi)
        new = ratio(q, a_hi[j], a_lo)
        if new <= lam * (1 + 4 * U):
            break
        lam = new
    upper = n
    for eps in ENCLOSURE_WIDENING:
        cand = min(n, float(up(lam * (1 + eps))))
        if is_upper(cand):
            upper = cand
            break
    lam = n  # Dinkelbach for the minimum of N′/D′
    for _ in range(DINKELBACH_STEPS):
        w = lam * a_hi
        w[j] = -(n - lam) * a_lo[j]
        q, _ = _knapsack_argmax(w, lo, hi)
        new = ratio(q, a_lo[j], a_hi)
        if new >= lam * (1 - 4 * U):
            break
        lam = new
    lower = 0.0
    for eps in ENCLOSURE_WIDENING:
        cand = max(0.0, float(down(lam * (1 - eps))))
        if is_lower(cand):
            lower = cand
            break
    return lower, upper


def share_enclosure(grammar: Grammar, gamma: np.ndarray, box: Box, lower: np.ndarray, upper: np.ndarray,
                    cut: bool = False) -> tuple[np.ndarray, np.ndarray]:
    """`(share_lower, share_upper)` per production: certified bounds containing the interval propagation of
    `𝔪_x[q]` over `q ∈ 𝔹_R` and `lower ≤ x ≤ upper` (VI.12's last clause; `PricedGrammars.Book.ChapterVI.expectedChargeCorner_transfer_of_rowsInBox`'s `shareEnclosureDn`,
    `shareEnclosureUp`). `gamma` is the charge (relative to each component's scale at a cut pricing, where
    `γ_x` reads the in-component references only); `lower ≤ upper` a bracket on the expected charges."""
    grammar = read_grammar(grammar)
    if not isinstance(box, Box):
        raise WrongType(f"share_enclosure reads a Box (visit_box), got {kind_of(box)}")
    require_box(grammar, box)
    gamma = number_array(gamma, "the charge")
    lower, upper = number_array(lower, "the lower bracket"), number_array(upper, "the upper bracket")
    if gamma.shape != grammar.prod_rule.shape or not (np.all(gamma > 0) and np.all(np.isfinite(gamma))):
        raise InvalidArgument("the charge is an array with one positive finite value per production")
    if lower.shape != (len(grammar.rules),) or upper.shape != lower.shape or not np.all((lower >= 0) & (lower <= upper)):
        raise InvalidArgument("the brackets have one value per rule, 0 <= lower <= upper")
    refs = grammar.references(cut)
    k = np.diff(sp.csr_matrix(refs).indptr).astype(float)
    pad = rounding_gamma(k + 2)
    a_lo = np.maximum(down(down(gamma + refs @ lower) * down(1.0 - pad)), 0.0)
    a_hi = up(up(gamma + refs @ upper) * up(1.0 + pad))
    share_lo = np.zeros(len(gamma))
    share_hi = np.zeros(len(gamma))
    for ix in _rows(grammar):
        if len(ix) == 1:
            share_lo[ix], share_hi[ix] = 1.0, 1.0  # one production: its share is one at every row and charge
            continue
        for j in range(len(ix)):
            share_lo[ix[j]], share_hi[ix[j]] = _share_bounds_row(j, a_lo[ix], a_hi[ix], box.low[ix], box.high[ix])
    return share_lo, share_hi


def _rows(grammar: Grammar) -> list[np.ndarray]:
    r = grammar.prod_rule
    return [np.flatnonzero(r == k) for k in range(len(grammar.rules))]
