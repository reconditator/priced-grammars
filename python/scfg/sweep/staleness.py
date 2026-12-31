"""Staleness and the run's repeat fraction: exact at a uniform or block-uniform base, bounded elsewhere.

At stage `j` ending at count `N`, with history laws `μ_i` (`n_i` draws each, `i < j`) and a candidate
`Q ∈ F_𝒥(P)` with `n_j` draws, the staleness of a size `n` is (V.D14)

    ς_n(Q) = Σ_{|τ|=n} P(τ | n) · [1 − Π_{i<j} (1 − μ_i(τ))^{n_i} · (1 − Q(τ))^{n_j − 1}],

the chance that a fresh draw of size `n` from the base's within-size law repeats one of the
other `N − 1` draws, and the expected repeat fraction is `rep(N; Q) = 1 − 𝔼 U(N)/N` (V.D13, II.17(a)).
Both sum over the derivations of a size. Three routes compute them:

- **Uniform (exact).** When every derivation of a size is equally likely (the flat law at any
  parameter, I.29(c)), every `τ` of size `n` has `P(τ) = p_n/d_n` and `μ(τ) = q_n/d_n`, so each
  size is one atom class: `ς_n = 1 − A_n (1 − q_n/d_n)^{n_j−1}` with the history survival
  `A_n = Π_i (1 − q^{(i)}_n/d_n)^{n_i}`, and `𝔼 U(N) = Σ_n d_n [1 − A_n (1 − q_n/d_n)^{n_j}]`, finite
  computations from the counting sequence and the size laws. Sizes beyond the tabulated horizon `H` are
  bracketed: their expected distinct count lies between the expected draws there less their
  collision mass and the expected draws, so `rep` is reported as an interval of explicit width.
- **Blocks (exact).** When the size strata split into few blocks of equal mass (`counting.BlockTables`:
  within a size, the derivations with the same uses of each production value), the same sums run
  block by block: `ς_n = 1 − Σ_b w_b A_b (1 − π_b q_n/p_n)^{n_j−1}` with `w_b = d_b π_b/p_n` and
  `𝔼 U(N) = Σ_n Σ_b d_b [1 − A_b (1 − π_b q_n/p_n)^{n_j}]` (`BlockStaleness`); the uniform route is its
  one-block case. V.22's grammar at every base of V.22's form (`(a, 1 − a)` at `A`; `b/2, b/2` at the two stays of
  `B` and `(1 − b)/3` at each of its exits) has two blocks per size, so V.36's tie is read exactly; at a base
  with unequal stays at `B` a size splits by the number of uses of each stay (blocks group by production value).
- **Collision (bound).** At a general base the within-size law is not uniform. The route of G67
  (V.31) replaces the chance of a repeat by the expected number of collisions of a fresh draw of
  size `n` with the other draws, `ς̄_n = (S_n(2)/p_n²) [(n_j − 1) q_n + Σ_i n_i q^{(i)}_n] ≥ ς_n`
  (`1 − Π(1 − μ) ≤ Σ μ`, II.17), and `rep` by the collision bound `𝔼[coll_N]/N` with
  `⟨Q, Q′⟩ = Σ_n q_n q′_n S_n(2)/p_n²` (V.31(b)); the order-two mass beyond the tabulated horizon
  enters through its tilt-remainder upper bound (`counting.Tail`), which keeps the bound a bound. The
  collision bound is itself a repeat measure (V.D13(c)) and the ramp over it is V.D14's ramp at that
  measure, at which V.27–V.29 hold; a strength meeting it meets the exact measure's budget too (V.31(c)).

Each route reads one of the two repeat measures of V.D13(c), convex in the class masses and never
below the exact repeat fraction, as a bracket `ρ̲ ≤ ℛ ≤ ρ̄` (V.D13(d); `RepeatReport.lower`, `.value`). The ends are
float readings moved outward by the relative margin `counting.ROUNDING = 1e-13`, a judgement of the sums' rounding and not
an a-priori bound on it: on the exact route the tabulated value and the bracket beyond the
horizon, each end padded outward by `counting.ROUNDING` and a final `nextafter`; on the collision
route the tabulated sum rounded inward and, above, the sum plus the order-two remainder beyond the
horizon, rounded outward (`counting.ROUNDING`). "Meets the budget" is `ρ̄ ≤ δ`. The exact routes' brackets take
the base's uniformity within each size (or block) as given: `flat.is_flat`, the gate of the uniform route,
decides it in floats (a least-squares residual at `1e-9` of the largest log row), and blocks group by float
production value. Each route also reports the *occupancy bound* of V.31(c), a lower end of the exact `rep` itself
(`RepeatReport.occupancy_lower`): `1 − N^{-1} Σ_τ min(1, Σ_j n_j μ_j(τ))`, which at every base is at
least `1 − N^{-1} [Σ_{n ≤ H} min(d_n, F_n p_n) + F_{>H} P(|τ| > H)]` with `F_n = Σ_j n_j q^{(j)}_n/p_n`
(the run's laws carry one density ratio per size, so within a size the sum `Σ_τ min(1, F_n P(τ))` is
at most `d_n` and at most `F_n p_n`) — computed so, equal to V.31(c)'s expression at a base uniform
within every size. Each route also states the
*staleness cap* `B` bounding every class's staleness under its measure — `1` for a probability,
`N − 1` for an expected collision count — which the truncation certificate's density-ratio arm
`e^{λB}` reads (`kappa.py`).

The saturated class `≥ 𝒥` carries the `P`-average of its sizes' staleness (V.D16). Every mass is
handled as a logarithm: the saturated class's mass can lie far below the float range, as on `S → a S | b`.
Each route also reads a *level coordinate* `φ`, a strictly increasing function of the staleness, the
same for every class, in which the least repeat's water level is solved: the hit rate `−ln(1 − ς)` on
the exact route (read from the hit rates themselves, so it stays resolved where `ς` is within a
rounding of one), `ς̄` itself on the collision route.

## Implements
V.D13 (the two measures of (c), the bracketed readings of (d)), V.D14 (every route; the exact measure
at a block-uniform base, which V.36′'s two arms read), V.31(a)–(c) (the
collision bound and its cross terms; the occupancy lower bound), V.27(b)'s remark (the saturated
class bracketed from the size tables).

## Scope
The uniform route is exact up to floating point and the stated bracket beyond the horizon; the
collision route is an upper bound on every staleness and on `rep`. The occupancy bound reads only
the counting sequence and the size laws: at a base not uniform within its sizes it is below V.31(c)'s own
expression (which needs every derivation's mass), never above `rep`. The block route is exact where the
size strata have few blocks of equal mass and refused past the block tables' cap (`counting.BlockTables`);
at a base with many masses per size the exact measure has no route. A
saturated class whose mass reads `-inf` even in logs is refused.
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from functools import cached_property
from typing import Protocol

import numpy as np

from .._frozen import set_frozen
from ..counting import ROUNDING, SizeTables
from ..errors import Refused
from .family import Classes, Member

TINY = 1e-8


class StalenessRoute(Protocol):
    """What the ramp needs of a route: staleness per class with its slope in the class mass, the
    budget's reading of `rep`, and the saturated class's bracket width."""

    exact: bool
    ctx: "Context"
    staleness_cap: float  # B: no class's staleness under this measure exceeds it (1 exact; N − 1 collision)

    def staleness(self, log_q: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
        """`(ς_c, dς_c/dq_c)` per class at class masses `e^{log_q}` (`-inf` is an empty class)."""

    def repeat(self, log_q: np.ndarray) -> "RepeatReport":
        """The route's reading of `rep(N; Q)` as a bracket; `value` (= `ρ̄`) is held against the budget."""

    def staleness_bracket(self, log_q: np.ndarray) -> float:
        """The width of the saturated class's staleness bracket beyond the horizon (`0` if none)."""

    def level(self, log_q: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
        """`(φ_c, dφ_c/dq_c)` per class, `φ` a strictly increasing function of the staleness, the same
        for every class, read without cancellation where the staleness saturates: the coordinate in
        which the least repeat's water level is solved (`ramp.least_repeat`)."""

    def history_staleness(self) -> np.ndarray:
        """`h_n` at sizes `1..H`: the staleness of a size from the history alone (V.D14's `ς_n`
        without stage `j`'s own draws), or an upper bracket of it (the certificate allows one)."""


@dataclass(frozen=True, eq=False)
class Context:
    """One stage's fixed data: the base's tables, the classes of `F_𝒥(P)`, `N`, `n_j`, the history."""

    tables: SizeTables
    classes: Classes
    N: int
    draws: int  # n_j
    history: tuple[tuple[Member, int], ...]  # (μ_i, n_i) for i < j
    horizon: int  # H ≥ max(𝒥, 𝒥_i): every member's ratio is constant beyond H

    def __post_init__(self) -> None:
        # the class of each size 1..H (-1 where unattainable)
        set_frozen(self, _class_index=self.classes.index_of(self.sizes))

    @property
    def start(self) -> str:
        """The start rule."""
        return self.tables.grammar.start

    @property
    def sizes(self) -> np.ndarray:
        """The tabulated sizes `1, …, H`."""
        return np.arange(1, self.horizon + 1)

    def log_mass(self) -> np.ndarray:
        """`ln p_n` at sizes `1..H`."""
        return self.tables.log_mass(self.start)[1 : self.horizon + 1]

    def log_mass2(self) -> np.ndarray:
        """`ln S_n(2)` at sizes `1..H`."""
        return self.tables.log_mass2(self.start)[1 : self.horizon + 1]

    def log_mass_beyond(self) -> float:
        """`ln P(|τ| > H)` (an upper bound)."""
        return self.tables.log_mass_tail(self.start, self.horizon + 1)

    def log_mass2_beyond(self) -> float:
        """`ln Σ_{n > H} S_n(2)` (an upper bound)."""
        return self.tables.log_mass2_tail(self.start, self.horizon + 1)

    def candidate_log_ratio(self, log_q: np.ndarray) -> np.ndarray:
        """`ln(q_n/p_n)` at sizes `1..H` for class masses `q` of a candidate (classes of `𝒥`)."""
        c = self._class_index
        log_f = log_q - self.classes.log_mass
        with np.errstate(invalid="ignore"):
            return np.where(c >= 0, log_f[np.maximum(c, 0)], -np.inf)

    def candidate_log_ratio_beyond(self, log_q: np.ndarray) -> float:
        """The log ratio of the candidate's law to the base's in the saturated class, `-inf` without one."""
        if not self.classes.saturated:
            return -np.inf
        return float(log_q[-1] - self.classes.log_mass[-1])

    def saturated_weights(self) -> tuple[np.ndarray, float]:
        """`(p_n / P(|τ| ≥ 𝒥))` for `𝒥 ≤ n ≤ H`, and `ln P(|τ| ≥ 𝒥)`; refused when that mass is `-inf`."""
        return self.ledger.weights, self.ledger.log_total

    @cached_property
    def ledger(self) -> "ClassLedger":
        """Where the classes sit among the tabulated sizes (built once; refused as `saturated_weights`)."""
        return ClassLedger.of(self)


@dataclass(frozen=True, eq=False)
class ClassLedger:
    """How the classes of `F_𝒥(P)` sit on the tabulated sizes `1..H`, and the one place a route's
    per-size values become per-class values.

    A class below `𝒥` is one size: `positions` holds its index `n − 1` in a per-size array, class
    by class. The saturated class (when `saturated`) is the sizes `𝒥..H` (and beyond): its staleness
    is the `P`-average of theirs with `weights` `w_n = p_n / P(|τ| ≥ 𝒥)`, and, since each of its
    sizes holds the fraction `w_n` of the class mass, its slope in that mass is `Σ_n w_n² ς′_n`.
    `log_total` is `ln P(|τ| ≥ 𝒥)` (`0` with no saturated class).
    """

    positions: np.ndarray
    frontier: int
    saturated: bool
    weights: np.ndarray
    log_total: float

    @classmethod
    def of(cls, ctx: Context) -> "ClassLedger":
        """The ledger of a stage's classes."""
        classes = ctx.classes
        frontier = classes.frontier
        below = len(classes.sizes) - (1 if classes.saturated else 0)
        log_total = float(classes.log_mass[-1]) if classes.saturated else 0.0
        if log_total == -math.inf:
            raise Refused(f"the saturated class beyond size {frontier} has no representable mass")
        logp = ctx.tables.log_mass(ctx.start)[frontier : ctx.horizon + 1]
        return cls(classes.sizes[:below] - 1, frontier, classes.saturated, np.exp(logp - log_total), log_total)

    def average(self, per_size: np.ndarray) -> float:
        """The saturated class's `P`-average of a per-size value over its tabulated sizes."""
        return float(np.sum(self.weights * per_size[self.frontier - 1 :]))

    def collect(self, stale: np.ndarray, slope: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
        """Per-size staleness and slope (sizes `1..H`) read per class."""
        s, ds = stale[self.positions], slope[self.positions]
        if not self.saturated:
            return s, ds
        w, tail = self.weights, slice(self.frontier - 1, None)
        return np.append(s, np.sum(w * stale[tail])), np.append(ds, np.sum(w * w * slope[tail]))


@dataclass(frozen=True)
class RepeatReport:
    """What a route says about `rep(N; Q)`: a bracket `lower ≤ ρ ≤ value` and its standing. Float readings, each end
    moved outward by a margin for the rounding (module docstring).

    `value` (`ρ̄`, the upper end) is compared with `δ`; `exact` says the measure is the exact repeat
    fraction (the uniform and the block route) rather than the collision bound; `collision_bound` is `𝔼[coll_N]/N` as
    an upper bound in both routes (G67); `lower` is `ρ̲`, the lower end of the route's
    measure (the tabulated value without the mass beyond the horizon, rounded inward, and at least 0); `bracket =
    value − lower`; `occupancy_lower` is the lower bound of the exact `rep` from V.31(c)'s
    occupancy bound (module docstring; 0 where that says nothing), so `occupancy_lower ≤ rep ≤ collision_bound` at every base.
    """

    value: float
    exact: bool
    collision_bound: float
    lower: float
    bracket: float
    occupancy_lower: float = 0.0

    @property
    def upper(self) -> float:
        """`ρ̄`, the same number as `value`."""
        return self.value


def _exp(x: float) -> float:
    """`e^x`, `inf` past the largest double."""
    return math.exp(x) if x < 709.0 else math.inf


def _logsumexp(a: np.ndarray) -> float:
    return float(np.logaddexp.reduce(a)) if len(a) else -math.inf


# -- collisions (both routes) ---------------------------------------------------------------------


class Collisions:
    """`⟨Q, Q′⟩ = Σ_n q_n q′_n S_n(2)/p_n² = Σ_n e^{ln(q_n/p_n) + ln(q′_n/p_n) + ln S_n(2)}`, in logs,
    on the tabulated sizes plus the (bounded) order-two mass beyond `H`."""

    def __init__(self, ctx: Context):
        self.ctx = ctx
        self.log_S2 = ctx.log_mass2()
        self.log_S2_beyond = ctx.log_mass2_beyond()
        self.history_ratio = [m.log_ratio(ctx.sizes) for m, _ in ctx.history]
        self.history_ratio_beyond = [m.log_ratio_beyond for m, _ in ctx.history]
        n = [n_i for _, n_i in ctx.history]
        # the history's own collisions: Σ_i C(n_i,2)⟨μ_i,μ_i⟩ + Σ_{i<i'} n_i n_i' ⟨μ_i,μ_i'⟩
        self.history_self = sum(
            ((n[i] * (n[i] - 1) / 2) * self.cross_parts(self.history_ratio[i], self.history_ratio_beyond[i],
                                                        self.history_ratio[i], self.history_ratio_beyond[i])
             for i in range(len(n))),
            np.zeros(2),
        ) + sum(
            (n[i] * n[k] * self.cross_parts(self.history_ratio[i], self.history_ratio_beyond[i],
                                            self.history_ratio[k], self.history_ratio_beyond[k])
             for i in range(len(n)) for k in range(i + 1, len(n))),
            np.zeros(2),
        )  # (tabulated, beyond)

    def cross_parts(self, lr: np.ndarray, lrb: float, lr2: np.ndarray, lrb2: float) -> np.ndarray:
        """`⟨Q, Q′⟩` from the two laws' log density ratios against the base, as `(tabulated, beyond)`:
        the sum over the sizes `1..H` and the order-two remainder's part beyond `H` (an upper bound)."""
        with np.errstate(over="ignore"):
            return np.array([np.exp(_logsumexp(lr + lr2 + self.log_S2)), np.exp(lrb + lrb2 + self.log_S2_beyond)])

    def cross(self, lr: np.ndarray, lrb: float, lr2: np.ndarray, lrb2: float) -> float:
        """`⟨Q, Q′⟩`, tabulated part plus the part beyond `H`."""
        return float(np.sum(self.cross_parts(lr, lrb, lr2, lrb2)))

    def expected_collisions_parts(self, log_q: np.ndarray) -> np.ndarray:
        """`𝔼[coll_N]` of the run with `Q` as stage `j`'s law (V.31(a),(b)), as `(tabulated, beyond)`."""
        ctx = self.ctx
        lr, lrb = ctx.candidate_log_ratio(log_q), ctx.candidate_log_ratio_beyond(log_q)
        own = self.cross_parts(lr, lrb, lr, lrb)
        with_history = sum(
            (n_i * self.cross_parts(lr, lrb, lr_i, lrb_i)
             for (_, n_i), lr_i, lrb_i in zip(ctx.history, self.history_ratio, self.history_ratio_beyond)),
            np.zeros(2),
        )
        n_j = ctx.draws
        return n_j * (n_j - 1) / 2 * own + n_j * with_history + self.history_self

    def expected_collisions(self, log_q: np.ndarray) -> float:
        """`𝔼[coll_N]`, the tabulated part plus the part beyond `H` (an upper bound)."""
        return float(np.sum(self.expected_collisions_parts(log_q)))

    def collision_bracket(self, log_q: np.ndarray) -> tuple[float, float]:
        """`(ρ̲, ρ̄)` for `𝔼[coll_N]/N`: the tabulated sum rounded inward, and the whole rounded outward."""
        tabulated, beyond = self.expected_collisions_parts(log_q)
        N = self.ctx.N
        return float(tabulated * (1 - ROUNDING) / N), float((tabulated + beyond) * (1 + ROUNDING) / N)

    def occupancy_lower(self, log_q: np.ndarray) -> float:
        """V.31(c)'s occupancy bound, at most `rep(N)`: `1 − N^{-1} [Σ_{n≤H} min(d_n, F_n p_n) + F_{>H}
        P(|τ| > H)]`, `F_n = Σ_j n_j q^{(j)}_n/p_n` over the run's laws (the candidate with `n_j` draws); the
        sum rounded up by `ROUNDING`, the difference down by one `nextafter`, and 0 where that is negative."""
        ctx = self.ctx
        lr = ctx.candidate_log_ratio(log_q)
        log_F = math.log(ctx.draws) + lr
        for (_, n_i), lr_i in zip(ctx.history, self.history_ratio):
            log_F = np.logaddexp(log_F, math.log(n_i) + lr_i)
        logp = ctx.log_mass()
        logd = ctx.tables.log_count(ctx.start)[1 : ctx.horizon + 1]
        with np.errstate(invalid="ignore"):
            log_terms = np.minimum(logd, logp + log_F)
        log_terms = log_terms[np.isfinite(log_terms)]
        log_hits, _ = self.log_hits_beyond(log_q, ctx.draws)
        occupied = float(np.sum(np.exp(log_terms))) + _exp(log_hits + ctx.log_mass_beyond())
        return max(float(np.nextafter(1 - occupied * (1 + ROUNDING) / ctx.N, -math.inf)), 0.0)

    def log_hits_beyond(self, log_q: np.ndarray, own_draws: int) -> tuple[float, float]:
        """`ln Σ n ρ` and `ln Σ n ρ²` over the run's laws beyond `H` (`ρ` their density ratios there),
        the candidate counted `own_draws` times; in logs, since `ρ` can be `e^{1000}`."""
        ctx = self.ctx
        lrbs = list(self.history_ratio_beyond) + [ctx.candidate_log_ratio_beyond(log_q)]
        counts = [n_i for _, n_i in ctx.history] + [own_draws]
        with np.errstate(divide="ignore"):
            logn = np.log(np.asarray(counts, dtype=float))
        lrbs = np.asarray(lrbs)
        return _logsumexp(logn + lrbs), _logsumexp(logn + 2 * lrbs)

    def staleness_beyond(self, log_q: np.ndarray) -> float:
        """An exact route's `staleness_bracket`: the saturated class's staleness beyond `H`, a chance, bounded by its
        collision mass and by one (zero without a saturated class)."""
        ctx = self.ctx
        if not ctx.classes.saturated:
            return 0.0
        log_hits, _ = self.log_hits_beyond(log_q, ctx.draws - 1)  # the other N − 1 draws
        return min(_exp(log_hits + self.log_S2_beyond - ctx.ledger.log_total), 1.0)

    def exact_repeat(self, log_q: np.ndarray, distinct: float) -> RepeatReport:
        """An exact route's `rep(N; Q) = 1 − 𝔼 U(N)/N` from `distinct`, the expected distinct draws on the
        tabulated sizes, bracketed beyond `H` by the collision mass there."""
        ctx = self.ctx
        log_hits, log_hits_sq = self.log_hits_beyond(log_q, ctx.draws)
        log_S2b = self.log_S2_beyond
        draws_beyond = _exp(log_hits + ctx.log_mass_beyond())  # infinite where the bounds beyond `H` say nothing
        pairs = -math.expm1(min(log_hits_sq - 2 * log_hits, 0.0)) if log_hits > -math.inf else 0.0
        coll_beyond = 0.5 * _exp(2 * log_hits + log_S2b) * pairs if pairs > 0 else 0.0
        # 𝔼 U(N) lies in [distinct + max(draws_beyond − coll_beyond, 0), distinct + draws_beyond]; each end rounded
        # outward (V.D13(d)): the sums by `ROUNDING`, each difference from one by a `nextafter`
        most = (distinct + draws_beyond) * (1 + ROUNDING)
        least = distinct * (1 - ROUNDING)
        if coll_beyond < draws_beyond < math.inf:
            least += max(draws_beyond * (1 - ROUNDING) - coll_beyond * (1 + ROUNDING), 0.0)
        lower = max(float(np.nextafter(1 - most / ctx.N, -math.inf)), 0.0)
        upper = float(np.nextafter(1 - least / ctx.N, math.inf))
        return RepeatReport(value=upper, exact=True, collision_bound=self.collision_bracket(log_q)[1],
                            lower=lower, bracket=upper - lower, occupancy_lower=lower)


# -- the uniform route (exact) --------------------------------------------------------------------


def _log_neg_log1m(log_a: np.ndarray) -> np.ndarray:
    """`ln(−ln(1 − a))` from `ln a`, accurate for tiny `a` (`≈ ln a + a/2`)."""
    a = np.exp(log_a)
    out = log_a + a / 2
    big = a > TINY
    with np.errstate(divide="ignore"):
        out[big] = np.log(-np.log1p(-np.minimum(a[big], 1.0)))
    return out


class UniformStaleness:
    """Exact staleness and repeat fraction at a base uniform within every size (one atom per size)."""

    exact = True
    staleness_cap = 1.0  # a probability

    def __init__(self, ctx: Context):
        self.ctx = ctx
        self.logd = ctx.tables.log_count(ctx.start)[1 : ctx.horizon + 1]
        self.logp = ctx.log_mass()
        self.live = np.isfinite(self.logp)
        self.collisions = Collisions(ctx)
        # ln(−ln A_n): the history's hits on an atom of size n, log-summed over the history
        acc = np.full(ctx.horizon, -np.inf)
        for m, n_i in ctx.history:
            term = math.log(n_i) + _log_neg_log1m(self._log_atom(self.logp + m.log_ratio(ctx.sizes)))
            acc = np.logaddexp(acc, term)
        self.log_history = acc

    def _log_atom(self, log_q_n: np.ndarray) -> np.ndarray:
        """`ln(q_n/d_n)`, the mass of one atom of size `n`, capped at one and `-inf` where unattainable."""
        with np.errstate(invalid="ignore"):
            return np.where(self.live, np.minimum(log_q_n - self.logd, 0.0), -np.inf)

    def _log_hits(self, log_atom: np.ndarray, m: int) -> np.ndarray:
        """`ln(−ln[A_n (1 − q_n/d_n)^m])` from `ln(q_n/d_n)`: the log of the fresh atom's total hit rate."""
        if m == 0:
            return self.log_history
        own = math.log(m) + _log_neg_log1m(log_atom)
        return np.logaddexp(self.log_history, own)

    def _log_q_sizes(self, log_q: np.ndarray) -> np.ndarray:
        return self.logp + self.ctx.candidate_log_ratio(log_q)

    def staleness(self, log_q: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
        """`ς_c` and `dς_c/dq_c` per class at class masses `q` (saturated class: the `P`-average)."""
        ctx = self.ctx
        log_atom = self._log_atom(self._log_q_sizes(log_q))
        B = np.exp(self._log_hits(log_atom, ctx.draws - 1))
        stale = -np.expm1(-B)
        # dς_n/dq_n = (1 − ς_n)(n_j − 1)/(d_n − q_n); zero once the atom's mass is one
        a = np.exp(log_atom)
        usable = self.live & (a < 1) & (ctx.draws > 1)
        with np.errstate(divide="ignore", invalid="ignore"):  # in logs: d_n may exceed the float range
            log_remaining = self.logd + np.log1p(-np.where(usable, a, 0.0))  # ln(d_n − q_n)
            slope = np.where(usable, np.exp(-B + math.log(max(ctx.draws - 1, 1)) - log_remaining), 0.0)
        return ctx.ledger.collect(stale, slope)

    def level(self, log_q: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
        """`φ_c = −ln(1 − ς_c)` and `dφ_c/dq_c` per class, read from the hit rates, never from `ς`.

        A class below `𝒥` is one size, where `φ` is the fresh atom's hit rate `b_n = −ln[A_n (1 −
        q_n/d_n)^{n_j−1}]`, with `db_n/dq_n = (n_j − 1)/(d_n − q_n)`. The saturated class's `ς` is the
        `P`-average of its sizes', so `φ = −ln Σ_n w_n e^{−b_n}` and, each size holding `w_n` of the
        class mass, `dφ/dq = Σ_n w_n² e^{−b_n} b′_n / Σ_n w_n e^{−b_n}`, both in logs. Once the
        staleness is within a rounding of one, `ς` itself no longer resolves the class mass (`1 − ς ≈
        1e-13` reads `b` to a relative `1e-3`); `b` does."""
        ctx = self.ctx
        log_atom = self._log_atom(self._log_q_sizes(log_q))
        log_b = self._log_hits(log_atom, ctx.draws - 1)
        a = np.exp(log_atom)
        usable = self.live & (a < 1) & (ctx.draws > 1)
        with np.errstate(divide="ignore", invalid="ignore", over="ignore"):
            log_remaining = self.logd + np.log1p(-np.where(usable, a, 0.0))  # ln(d_n − q_n)
            log_db = np.where(usable, math.log(max(ctx.draws - 1, 1)) - log_remaining, -np.inf)
            b = np.exp(log_b)
        ledger = ctx.ledger
        idx = ledger.positions
        phi, dphi = b[idx], np.exp(log_db[idx])
        if not ledger.saturated:
            return phi, dphi
        tail = slice(ledger.frontier - 1, None)
        with np.errstate(divide="ignore", invalid="ignore"):
            log_w = np.log(ledger.weights)
            log_fresh = _logsumexp(log_w - b[tail])  # ln(1 − ς_sat)
            log_rise = _logsumexp(2 * log_w - b[tail] + log_db[tail])
        phi_sat = -log_fresh
        dphi_sat = math.exp(log_rise - log_fresh) if np.isfinite(log_fresh) else math.inf
        return np.append(phi, phi_sat), np.append(dphi, dphi_sat)

    def history_staleness(self) -> np.ndarray:
        """`h_n = 1 − A_n`, exact: the chance a fresh atom of size `n` was drawn by the history."""
        return -np.expm1(-np.exp(self.log_history))

    def staleness_bracket(self, log_q: np.ndarray) -> float:
        """The saturated class's staleness beyond `H`, bounded by its collision mass (width reported)."""
        return self.collisions.staleness_beyond(log_q)

    def repeat(self, log_q: np.ndarray) -> RepeatReport:
        """`rep(N; Q) = 1 − 𝔼 U(N)/N`, exact on the tabulated sizes, bracketed beyond `H`."""
        ctx = self.ctx
        log_q_n = self._log_q_sizes(log_q)
        lb = self._log_hits(self._log_atom(log_q_n), ctx.draws)
        with np.errstate(invalid="ignore", divide="ignore"):
            log_distinct = np.where(
                lb < -30, self.logd + lb, self.logd + np.log(-np.expm1(-np.exp(lb)))
            )
        distinct = float(np.sum(np.exp(log_distinct[self.live])))
        return self.collisions.exact_repeat(log_q, distinct)


# -- the block route (exact at a block-uniform base) ------------------------------------------------


class _Groups:
    """The blocks' sizes as contiguous runs (the blocks are listed size by size): a sum, or `ln Σ e^{values}`,
    per size by one `reduceat` over the runs (zero, or `-inf`, at a size without blocks)."""

    def __init__(self, groups: np.ndarray, size: int):
        self.size = size
        self.present = np.unique(groups)
        self.starts = np.searchsorted(groups, self.present)

    def sum(self, values: np.ndarray) -> np.ndarray:
        out = np.zeros(self.size)
        if len(values):
            out[self.present] = np.add.reduceat(values, self.starts)
        return out

    def lse(self, values: np.ndarray) -> np.ndarray:
        out = np.full(self.size, -np.inf)
        if len(values):
            with np.errstate(invalid="ignore"):
                out[self.present] = np.logaddexp.reduceat(values, self.starts)
        return out


class BlockStaleness:
    """Exact staleness and repeat fraction at a base whose size strata split into few blocks of equal mass
    (`counting.BlockTables`): within a size `n` the derivations fall into blocks `b` of `d_b` derivations,
    each of mass `π_b`, so a member `Q` of the family (one density ratio `q_n/p_n` per size) gives every
    derivation of block `b` the mass `π_b q_n/p_n`, and V.D14's sum over the derivations of a size is a
    sum over its blocks:

        ς_n = 1 − Σ_b w_b Π_i (1 − π_b q^{(i)}_n/p_n)^{n_i} (1 − π_b q_n/p_n)^{n_j−1},   w_b = d_b π_b/p_n,
        𝔼 U(N) = Σ_n Σ_b d_b [1 − Π_i (1 − π_b q^{(i)}_n/p_n)^{n_i} (1 − π_b q_n/p_n)^{n_j}].

    The uniform route is its one-block case. Every product is read as a hit rate in logs (as there),
    the sizes beyond the tabulated horizon are bracketed as there (`UniformStaleness.repeat`), and the
    level coordinate is `φ = −ln(1 − ς)`, read from the hit rates. It is the exact measure `rep(N; Q)`
    of V.D13(c) at such a base: V.36's tie (V.22's grammar at `a = b`, at a base of V.22's form: two blocks per
    size) is read by it.
    """

    exact = True
    staleness_cap = 1.0  # a probability

    def __init__(self, ctx: Context, blocks):
        self.ctx = ctx
        start, H = ctx.start, ctx.horizon
        blocks.extend(H)
        self.logp = ctx.log_mass()
        self.live = np.isfinite(self.logp)
        size_of, log_d, log_pi = [], [], []
        for n in range(1, H + 1):
            lc, lm = blocks.blocks(start, n)
            size_of.extend([n - 1] * len(lc))
            log_d.extend(lc.tolist())
            log_pi.extend(lm.tolist())
        self.size_of = np.asarray(size_of, dtype=np.int64)
        self.log_d = np.asarray(log_d, dtype=float)
        lp = self.logp[self.size_of]
        self.log_u = np.asarray(log_pi, dtype=float) - lp     # ln(π_b/p_n): one derivation's share of its size
        self.log_w = self.log_d + self.log_u                   # ln w_b: the block's share of its size
        self.collisions = Collisions(ctx)
        self._groups = _Groups(self.size_of, H)
        acc = np.full(len(self.size_of), -np.inf)               # ln Σ_i n_i (−ln(1 − π_b q^{(i)}_n/p_n))
        for m, n_i in ctx.history:
            ratio = m.log_ratio(ctx.sizes)[self.size_of]
            acc = np.logaddexp(acc, math.log(n_i) + _log_neg_log1m(self._log_atom(lp + ratio)))
        self.log_history = acc

    def _log_atom(self, log_q_sizes_at_blocks: np.ndarray) -> np.ndarray:
        """`ln(π_b q_n/p_n)` per block from `ln q_n` read at each block's size, capped at one."""
        with np.errstate(invalid="ignore"):
            return np.where(np.isfinite(self.log_u), np.minimum(self.log_u + log_q_sizes_at_blocks, 0.0), -np.inf)

    def _log_q_blocks(self, log_q: np.ndarray) -> np.ndarray:
        return (self.logp + self.ctx.candidate_log_ratio(log_q))[self.size_of]

    def _log_hits(self, log_atom: np.ndarray, m: int) -> np.ndarray:
        if m == 0:
            return self.log_history
        return np.logaddexp(self.log_history, math.log(m) + _log_neg_log1m(log_atom))

    def _per_size(self, log_q: np.ndarray) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
        """`(ς_n, ln(1 − ς_n), ln dς_n/dq_n)` at sizes `1..H`. The staleness is the sum of positive terms
        `Σ_b w_b (1 − e^{−B_b})` (no cancellation where it is tiny); the fresh share `1 − ς_n` is read from it
        below one half and as `Σ_b w_b e^{−B_b}` in logs above (where `ς` nears one); the fall is
        `Σ_b w_b e^{−B_b} B′_b`, `B′_b = (n_j − 1)(π_b/p_n)/(1 − π_b q_n/p_n)`."""
        ctx = self.ctx
        log_atom = self._log_atom(self._log_q_blocks(log_q))
        B = np.exp(self._log_hits(log_atom, ctx.draws - 1))
        a = np.exp(log_atom)
        usable = np.isfinite(self.log_u) & (a < 1) & (ctx.draws > 1)
        with np.errstate(divide="ignore", invalid="ignore"):
            log_dB = np.where(usable, math.log(max(ctx.draws - 1, 1)) + self.log_u - np.log1p(-np.where(usable, a, 0.0)),
                              -np.inf)
        stale = self._groups.sum(np.exp(self.log_w) * -np.expm1(-B))
        log_fresh = np.where(stale < 0.5, np.log1p(-np.minimum(stale, 0.5)), self._groups.lse(self.log_w - B))
        log_fall = self._groups.lse(self.log_w - B + log_dB)
        live = self.live
        return np.where(live, stale, 0.0), np.where(live, log_fresh, 0.0), np.where(live, log_fall, -np.inf)

    def staleness(self, log_q: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
        """`ς_c` and `dς_c/dq_c` per class (saturated class: the `P`-average)."""
        stale, _, log_fall = self._per_size(log_q)
        return self.ctx.ledger.collect(stale, np.exp(log_fall))

    def level(self, log_q: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
        """`φ_c = −ln(1 − ς_c)` and `dφ_c/dq_c` per class: `−ln Σ_b w_b e^{−B_b}` and its slope, from the
        hit rates; the saturated class `−ln Σ_n W_n Σ_b w_b e^{−B_b}` with slope `Σ_n W_n² fall_n /
        Σ_n W_n fresh_n` (each size holds the fraction `W_n` of the class mass)."""
        _, log_fresh, log_fall = self._per_size(log_q)
        ledger = self.ctx.ledger
        idx = ledger.positions
        with np.errstate(invalid="ignore", over="ignore"):
            phi, dphi = -log_fresh[idx], np.exp(log_fall[idx] - log_fresh[idx])
        if not ledger.saturated:
            return phi, dphi
        tail = slice(ledger.frontier - 1, None)
        with np.errstate(divide="ignore", invalid="ignore"):
            log_W = np.log(ledger.weights)
            lf = _logsumexp(log_W + log_fresh[tail])
            lr = _logsumexp(2 * log_W + log_fall[tail])
        dphi_sat = math.exp(lr - lf) if np.isfinite(lf) else math.inf
        return np.append(phi, -lf), np.append(dphi, dphi_sat)

    def history_staleness(self) -> np.ndarray:
        """`h_n = Σ_b w_b [1 − Π_i (1 − π_b q^{(i)}_n/p_n)^{n_i}]`, exact (a sum of positive terms)."""
        h = self._groups.sum(np.exp(self.log_w) * -np.expm1(-np.exp(self.log_history)))
        return np.where(self.live, h, 0.0)

    def staleness_bracket(self, log_q: np.ndarray) -> float:
        """The saturated class's staleness beyond `H`, bounded by its collision mass (as the uniform route)."""
        return self.collisions.staleness_beyond(log_q)

    def repeat(self, log_q: np.ndarray) -> RepeatReport:
        """`rep(N; Q) = 1 − 𝔼 U(N)/N`, exact on the tabulated sizes block by block, bracketed beyond `H`."""
        ctx = self.ctx
        lb = self._log_hits(self._log_atom(self._log_q_blocks(log_q)), ctx.draws)
        with np.errstate(invalid="ignore", divide="ignore"):
            log_distinct = np.where(lb < -30, self.log_d + lb, self.log_d + np.log(-np.expm1(-np.exp(lb))))
        keep = self.live[self.size_of] & np.isfinite(log_distinct)
        distinct = float(np.sum(np.exp(log_distinct[keep])))
        return self.collisions.exact_repeat(log_q, distinct)


# -- the collision route (bound) ------------------------------------------------------------------


class CollisionStaleness:
    """Staleness as the expected collision count of a fresh draw; `rep` as `𝔼[coll_N]/N` (V.31)."""

    exact = False

    def __init__(self, ctx: Context):
        self.ctx = ctx
        # each of the other N − 1 draws collides with a fresh draw of a size with chance at most one
        self.staleness_cap = float(max(ctx.N - 1, 0))
        self.collisions = Collisions(ctx)
        c = self.collisions
        self.logp = ctx.log_mass()
        self.log_T2 = ctx.tables.log_mass2_tail(ctx.start, ctx.classes.frontier)  # Σ_{n≥𝒥} S_n(2), once
        with np.errstate(invalid="ignore"):
            self.log_coef = np.where(np.isfinite(self.logp), c.log_S2 - 2 * self.logp, -np.inf)  # ln S_n(2)/p_n²
        # ln Σ_i n_i q^{(i)}_n on the tabulated sizes, and ln Σ_i n_i ρ_i beyond H
        self.log_history_hits = np.full(ctx.horizon, -np.inf)
        self.log_history_hits_beyond = -math.inf
        for (_, n_i), lr, lrb in zip(ctx.history, c.history_ratio, c.history_ratio_beyond):
            self.log_history_hits = np.logaddexp(self.log_history_hits, math.log(n_i) + self.logp + lr)
            self.log_history_hits_beyond = np.logaddexp(self.log_history_hits_beyond, math.log(n_i) + lrb)

    def staleness(self, log_q: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
        """`ς̄_c = (S_c(2)/p_c²)[(n_j−1) q_c + hist_c]` per class; the saturated class averaged.

        The saturated class's average is in closed form: its sizes' ratios `q_n/p_n` are one
        constant, so the candidate's part is `(n_j−1) q_𝒥 Σ_{n≥𝒥} S_n(2) / P(|τ| ≥ 𝒥)²` (the order-two
        tail beyond `H` included), and the history's part does not move with `q` (`_saturated_history`).
        """
        ledger = self.ctx.ledger
        log_m = self._log_m
        idx = ledger.positions
        with np.errstate(over="ignore", invalid="ignore"):
            s = np.exp(self.log_coef[idx] + np.logaddexp(log_m + log_q[: len(idx)], self.log_history_hits[idx]))
            ds = np.exp(self.log_coef[idx] + log_m)
        if not ledger.saturated:
            return s, ds
        # `P(|τ| ≥ 𝒥)` can be tiny: every division by it is done in logs; `inf` reads "stale beyond use"
        log_T2, log_total = self.log_T2, ledger.log_total
        with np.errstate(over="ignore", invalid="ignore"):
            own = float(np.exp(log_m + log_q[-1] + log_T2 - 2 * log_total))
            slope = float(np.exp(log_m + log_T2 - 2 * log_total))
        return np.append(s, own + self._saturated_history), np.append(ds, slope)

    def level(self, log_q: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
        """`φ = ς̄` itself: an expected collision count, linear in the class mass, never saturating."""
        return self.staleness(log_q)

    @cached_property
    def _log_m(self) -> float:
        """`ln(n_j − 1)`, the candidate's other draws (`-inf` with none)."""
        m = self.ctx.draws - 1
        return math.log(m) if m > 0 else -math.inf

    @cached_property
    def _saturated_history(self) -> float:
        """The history's part of the saturated class's staleness: the `P`-average of `h̄_n` over the
        tabulated sizes, plus its collision mass beyond `H`."""
        ledger = self.ctx.ledger
        with np.errstate(over="ignore", invalid="ignore"):
            tabulated = ledger.average(np.exp(self.log_coef + self.log_history_hits))
            beyond = float(np.exp(self.log_history_hits_beyond + self.collisions.log_S2_beyond - ledger.log_total))
        return tabulated + beyond

    def history_staleness(self) -> np.ndarray:
        """`h̄_n = (S_n(2)/p_n²) Σ_i n_i q^{(i)}_n ≥ h_n`: the history's expected collisions with a fresh
        draw of size `n`, an upper bracket of its staleness (zero at an unattainable size)."""
        with np.errstate(over="ignore", invalid="ignore"):
            h = np.exp(self.log_coef + self.log_history_hits)
        return np.where(np.isfinite(h), h, 0.0)

    def staleness_bracket(self, log_q: np.ndarray) -> float:
        """The width of the staleness reading: zero, since this route bounds nothing beyond its closed form."""
        return 0.0

    def repeat(self, log_q: np.ndarray) -> RepeatReport:
        """`𝔼[coll_N]/N` as a bracket: the tabulated sum rounded inward below, the sum plus the order-two
        remainder beyond the horizon rounded outward above (held against the budget)."""
        lower, upper = self.collisions.collision_bracket(log_q)
        return RepeatReport(value=upper, exact=False, collision_bound=upper, lower=lower, bracket=upper - lower,
                            occupancy_lower=self.collisions.occupancy_lower(log_q))
