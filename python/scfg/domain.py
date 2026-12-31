"""THE NATURAL DOMAIN (II.53, G101): log-weight tables, their tree totals, the gauge and the lines.

A weight table `ω > 0` on the productions (I.D21) is written in log coordinates, `θ(p) = ln ω(p)`, one real
number per production. Its tree total from the start `s` is

    Z_s(θ) = Σ_{τ ∈ Der(s)} exp⟨θ, N(τ)⟩,        N(τ) the production-count vector of τ,

the least solution of the tree system at the weights `e^θ` (I.33; `named.log_tree_total`), and where it is finite
`θ` names the law `exp⟨θ, N(τ)⟩/Z_s(θ)`, the law of the named rows
`ln Q_θ(p|R) = θ(p) + Σ_S c_p(S) ln Z(S) − ln Z(R)` (I.35; `named.log_named_rows`). The NATURAL DOMAIN is
`D_s = {θ : Z_s(θ) < ∞}`: a convex set on which `ln Z_s` is convex (II.53(a)).

This module MEASURES: it reads a log-weight table through the named-law entry points and says where it lies.
Nothing here moves in `θ` or edits a row. The one law it returns, the slice tilt, enters by the chart through
`named.install_named_law` (probabilities are output only; no operation edits a probability row), as every
named law does.

- `log_tree_total`, `classify`: `ln Z_s(θ)` and where `θ` lies — OUTSIDE (`Z_s = ∞`), in the INTERIOR (the
  named rows are a safe law), on the BOUNDARY inside `D_s` (the named rows are critical, `ρ = 1`), with the
  named rows; for a table that is the logarithm of a proper law `P`, whether `P` is supercritical and the
  table names `P` conditioned on finishing, not `P` (II.53(c)). A table with `−∞` entries is a point of the
  face at `θ = −∞` (II.53(c), the face clause): it is read on its support skeleton.
- `gauge_potential`, `normal_form`, `quotient_dimension`: two tables name one law iff they differ by a rule
  potential `θ′(p) = θ(p) + c(R_p) − Σ_{references of p} c(S)`; the log of the named rows is the representative of
  the orbit with `Z ≡ 1`; the quotient has dimension `Σ_R (n_R − 1)` (II.53(b)).
- `line_exit`: the line `θ_0 + t·v` through an interior table, the open interval of `t` on which it stays
  interior as a certified bracket at each end, and what happens at each end — the total diverges, or the
  named law is critical inside `D_s` (II.53(d), the line theorem). `slice_tilt`: the tilt
  `exp⟨λ, f(τ)⟩·P(τ)` of a pricing's law by a tree-additive statistic, the named law of
  `ln P + Σ_i λ_i f_i`, installed by the chart (II.53(d), the slice form).
- `as_line`: the four instances as lines — the escort `β·ln P` (its end the discovery exponent `β*`), the
  size tilt `ln P + (ln x)·𝟙` (its end the radius of convergence `x_P`), the geometric mixture
  `ln Q + α(ln P − ln Q)` (`[0, 1]` inside), the maximum-entropy line `−θ·γ` (its end the abscissa `θ_γ`).

**How each verdict is certified.** The tree total is the certified least solution (`systems`; checked under outward
rounding).
INTERIOR: the named rows are subcritical — exactly when `Z_{xω}` is finite for some `x > 1` (I.35(c)) — read
off the certified Jacobian radius of the tree system at the solution (similar to the named rows' mean
matrix), else by the named-law install's size verdict (`named.size_verdict`, a checked post-fixed point at
`xω`). OUTSIDE: a certified divergence. The BOUNDARY is a set of measure zero that no float supersolution
reaches (at a critical point the tree system has a double root), so in floating point it is `undecided`;
`classify(..., rows=Q)` decides it EXACTLY for the logarithm of a proper rational row table `Q`: `Q` is
critical when every irreducible block of its mean matrix has a rational positive eigenvector at one (Gaussian
elimination in fractions) or a certified radius below one, some block at one; a strictly positive critical
law finishes with probability one, so `Z ≡ 1` and the table names `Q` (II.53(c), the boundary clause). The interval of a
line is located by bisection on certified interior verdicts (`certify.bisect_convergence`): every probe at
or inside the returned brackets' near ends is certified interior. That the line does NOT end on a side is
certified by a rule potential above the direction (`v ≤ potential shift of c`, a linear program checked in
exact rationals): the line then stays below a gauge orbit of an interior table. The KIND of an end is
certified on a grammar with no branching component (there `D_s` is open, II.53(c): the total diverges);
on a branching grammar it is READ from which components' radii reach one at the end (a linear one is a pole
of the total, a branching one keeps it finite: `LineEnd.certified` says which).

## Implements
II.53 (G101): II.53(a) (the tree total and the domain, `log_tree_total`, `classify`), (b) (the gauge,
its normal form and the quotient's dimension), (c) (interior, boundary, a supercritical table, the face at
`−∞`), (d) (the line theorem, the slice form, the four instances), and the witnesses (e), W2–W5 in the tests.

## Scope
Floating point with certified verdicts; the boundary is decided only on the exact route (a proper rational
row table). The gauge test is a linear solve checked within rounding, not exact. Convexity (a), the openness
of the interval and the slice set (d), and the gauge's "only if" are theorems the tests sample, not
computations. The kind of an end on a branching grammar is a reading, flagged.

The module is a facade over its two pieces, every public name re-exported here: `domain_point` (the
tree total, where a table lies, the exact boundary route and the gauge: II.53(a)–(c)) and
`domain_line` (the line theorem, the slice form and the instances: II.53(d)).
"""

from __future__ import annotations

from .domain_line import (  # noqa: F401  (the lines, II.53(d))
    BISECTION,
    DOUBLINGS,
    END_KINDS,
    FAR,
    Line,
    LineEnd,
    LineExit,
    as_line,
    line_exit,
    slice_line,
    slice_table,
    slice_tilt,
)
from .domain_point import (  # noqa: F401  (the points and the gauge, II.53(a)–(c))
    EXACT_BLOCK,
    GAUGE_ROUNDING,
    KINDS,
    PROPER,
    DomainPoint,
    classify,
    gauge_potential,
    log_tree_total,
    normal_form,
    potential_shift,
    quotient_dimension,
)

__all__ = [
    "DomainPoint", "Line", "LineEnd", "LineExit", "as_line", "classify", "gauge_potential", "line_exit",
    "log_tree_total", "normal_form", "potential_shift", "quotient_dimension", "slice_line", "slice_table",
    "slice_tilt",
]
