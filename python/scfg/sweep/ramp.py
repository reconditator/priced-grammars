"""The ramp at a strength, the least repeat over the family, the strength search, the certificate.

The ramp at strength `λ ≥ 0` is the member `Q_λ` of `F_𝒥(P)` minimising `KL(Q ‖ P) + λ ℛ_d(N; Q)`
(V.D14); it exists, is unique, and is identified by its *stationarity form* (V.27(a),(b))

    q_c = p_c · exp(−λ ς_c(q)) / Z        for every class c,   Σ_c q_c = 1,

a fixed-point identity in the size law. The program obtains it by solving that identity, not by
optimising: the staleness of a class depends on its own mass alone (the history is fixed), so at a
given `Z` each class's equation is a scalar monotone equation in `ln q_c` (safeguarded Newton), and
`Z` is the one value at which the masses sum to one (safeguarded Newton on `ln Z`, decreasing in
it). Every bracketed root is found by one routine, `monotone_root`; inside a strength search the solve starts from the
ramp at the nearest strength already read and follows the law from there, by Newton's method on all the equations
together. The identity is then re-evaluated
at the solution as a check (V.27(a)), and its residual reported.

The *least repeat* over `F_𝒥(P)` is the `λ → ∞` limit of the ramp (V.28(c)): `rep` is convex in the
class masses with `∂rep/∂q_c = −(n_j/N)(1 − ς_c(q_c))`, so at its minimiser every class carrying
mass has the same staleness `s*` and every empty class has `ς_c(0) ≥ s*` — a water level, found by
safeguarded Newton on the level with `q_c = ς_c^{-1}(s*)` (itself by safeguarded Newton in `ln q_c`),
both read in the route's level coordinate (`−ln(1 − ς)`, the hit rate, on the exact route, where `ς`
saturates within a rounding of one; `ς̄` on the collision route). With `n_j ≥ 2` draws (every stage of the geometric
clock) each `ς_c` is strictly increasing in its mass, so the minimiser is unique and is also the
member of least relative entropy among the minimisers: it is the *fallback* of V.D15, strength `∞`.
The budget is *attainable* in `F_𝒥(P)` when the least repeat is below it (V.D15, V.27(d)).

The *strength* `λ_j(𝒥)` is the least `λ ≥ 0` with `rep(N; Q_{λ,𝒥}) ≤ δ` (V.D15): `rep` is
nonincreasing in `λ` (V.27(c)) and tends to the least repeat, so when the budget is attainable a
doubling bracket terminates and a bisection finds it (the least repeat is computed only when the
bracket's first strength misses the budget); `λ = 0` exactly when the base meets the budget
(V.27(d)); no cap is placed on `λ` (V.28(b): along a cyclic reach the budget is always attainable).
The route's reading of `rep` is a bracket `ρ̲ ≤ ρ ≤ ρ̄` (`staleness.RepeatReport`): a
strength *meets* the budget when `ρ̄ ≤ δ` and *misses* it when `ρ̲ > δ`; the search returns
`Q_{λ_hi}` with the bracket `[λ_lo, λ_hi]`, `λ_lo` the largest strength read that misses, so that
`ρ̲(Q_{λ_lo}) > δ ≥ ρ̄(Q_{λ_hi})`. Since `Q_{λ_hi}` minimises `L_{λ_hi}` over the family,
`KL(Q_{λ_hi} ‖ P) − KL(Q ‖ P) ≤ λ_hi (N/n_j)(δ − ρ̲(Q_{λ_hi}))` for every member `Q` meeting the budget:
a bound on the *KL excess* of drawing from `Q_{λ_hi}` (`Stage.kl_excess_bound`).

The *stationarity residual* `ε` of a solved ramp `Q̃` is the largest per-class error of the identity
in logarithms plus `|ln Σ_c q̃_c|`; it bounds the law's error: `KL(Q̃ ‖ Q_λ) ≤ 2ε` (with `ũ_c − u*_c =
−λ(ς_c(q̃) − ς_c(q*)) + e_c` after renormalising, `KL(Q̃‖Q_λ) + KL(Q_λ‖Q̃) = Σ_c (q̃_c − q*_c)(ũ_c −
u*_c) ≤ Σ_c |q̃_c − q*_c| ε ≤ 2ε`, each `ς_c` nondecreasing in its own class mass). A residual above
`RESIDUAL_LIMIT` times the size of the identity's terms (`1 + |ln Z| + max_c(|ln p_c| + λ ς_c)`) fails
the solve (`SolveFailed`): the check rejects, it never passes a law on.

The *truncation certificate* of a stage read off a ramp (V.D16) lives beside it: the ramp's own
density-ratio bound `κ^cap_𝒥(λ)` in `sweep/kappa.py` (`log_kappa`, `log_kappa_size`, `log_kappa_hat`)
and `κ^run_j`, `ς^c_𝒥` and the gap `gap_𝒥` in `sweep/certificate.py` (`Truncation`, `truncation`); every root
is found by `sweep/root.py` (`monotone_root`). Their names are re-exported here
(`ramp.truncation`, `ramp.log_kappa`, `ramp.monotone_root`, ...).

## Implements
V.D14, V.D15 (the strength; the fallback), V.27(b) (the stationarity certificate as a check, with
the law-error bound), V.27(d), V.28(c).

## Scope
Floating point: the stationarity identity is solved to a residual near the roundoff of its terms
(`1e-13` to `1e-11`: on `S → a S | b` `ln Z` and `λ ς_c` run to thousands), the strength to a
relative `1e-7`, the water level to a relative `1e-14` in `ln Σ q` (each class mass to a relative
`1e-13` in its level coordinate). A class whose mass falls below `e^{-700}` is read as empty. On the
collision route the ramp is V.D14's ramp over the collision measure (V.D13(c)), at which V.27–V.29
hold as at every repeat measure. The strength bracket's lower end is `0` when no
strength read below `λ_hi` misses by its lower reading (the base's own bracket straddles `δ`).
"""

from __future__ import annotations

import math
from dataclasses import dataclass, field, replace
from typing import Any

import numpy as np

from ..errors import InvalidArgument, SolveFailed
from .certificate import (  # noqa: F401  (the truncation certificate, re-exported: `ramp.truncation`, ...)
    Truncation,
    log_density_ratio_bound,
    truncation,
    truncation_gap,
)
from .family import Member, base_member
from .kappa import (  # noqa: F401  (the density-ratio readings, re-exported: `ramp.log_kappa`, ...)
    EPS,
    UPWARD,
    lambert_w_exp,
    lambert_w_exp_upper,
    log_kappa,
    log_kappa_hat,
    log_kappa_size,
    staleness_cap,
)
from .root import Root, monotone_root
from .staleness import RepeatReport, StalenessRoute

STRENGTH_RTOL = 1e-7
RESIDUAL_LIMIT = 1e-9  # the stationarity check's limit, relative to the size of the identity's terms
LOG_FLOOR = -700.0
JOINT_STEPS = 12  # of one Newton solve started from a nearby ramp
CONTINUATION_STEPS = 24  # of the way from one strength to another, before the bracketed solve takes over


@dataclass(frozen=True, eq=False)
class Ramp:
    """The ramp at a strength (`inf`: the least-repeat law), its staleness per class, the identity's
    residual (the check; `0` for the base, NaN for the least-repeat law), `rep`, the bracket."""

    strength: float
    member: Member
    staleness: np.ndarray
    residual: float
    repeat: RepeatReport
    staleness_bracket: float
    route: Any = field(default=None, repr=False, compare=False)  # the StalenessRoute it was solved on
    strength_bracket: tuple[float, float] | None = field(default=None, compare=False)  # [λ_lo, λ_hi] searched

    @property
    def law_error_bound(self) -> float:
        """`2ε`: a bound on `KL(Q̃ ‖ Q_λ)` between the solved law and the exact ramp (NaN for the fallback)."""
        return 2 * self.residual


def _empty_below_floor(u: np.ndarray) -> np.ndarray:
    return np.where(u <= LOG_FLOOR, -np.inf, u)


# -- the ramp, the least repeat, the strength -----------------------------------------------------


def solve_ramp(stal: StalenessRoute, lam: float, near: Ramp | None = None) -> Ramp:
    """`Q_{λ,𝒥}` from its stationarity form; `stal` is a route (`staleness.StalenessRoute`).

    `near`, a ramp solved on the same route at another strength, is where the solve starts when given (`_continued`);
    the law does not depend on it: the bracketed solve takes over where that start does not lead to the root."""
    classes = stal.ctx.classes
    logp = classes.log_mass
    if lam == 0:
        s, _ = stal.staleness(logp)
        return Ramp(0.0, base_member(classes), s, 0.0, stal.repeat(logp), stal.staleness_bracket(logp), stal)

    joint = _continued(stal, lam, near) if near is not None and near.strength > 0 else None
    z, u = _bracketed_solve(stal, lam) if joint is None else joint
    u = _empty_below_floor(u)
    s_check, _ = stal.staleness(u)  # the CHECK: the identity re-read at the solution
    live = np.isfinite(u)
    # ε: the per-class error of the identity plus the normalisation's; KL(Q̃ ‖ Q_λ) ≤ 2ε
    residual = float(
        np.max(np.abs(u[live] - (logp[live] - lam * s_check[live] - z))) + abs(np.logaddexp.reduce(u))
    )
    # the check fails the solve, never passes it on: the identity's terms are read to a rounding of
    # their own size, so a residual far above that size's roundoff is a solve that stopped short
    scale = 1 + abs(z) + float(np.max(np.abs(logp[live]) + lam * np.abs(s_check[live])))
    if not residual <= RESIDUAL_LIMIT * scale:
        raise SolveFailed(f"the ramp at strength {lam!r} (frontier {classes.frontier}) misses its "
                          f"stationarity identity by {residual!r}", residual)
    member = Member(classes, np.where(live, -lam * s_check, -np.inf), z)
    return Ramp(lam, member, s_check, residual, stal.repeat(u), stal.staleness_bracket(u), stal)


def _continued(stal: StalenessRoute, lam: float, near: Ramp) -> tuple[float, np.ndarray] | None:
    """`(ln Z, ln q)` at `lam` followed from `near`'s strength, in one step where Newton's method takes it and in shorter
    ones where it does not: some tens of reads of the staleness where the bracketed solve takes hundreds. None after
    `CONTINUATION_STEPS` steps, taken or not."""
    at, step = near.strength, lam - near.strength
    here = near.member.log_Z, np.maximum(near.member.log_class_law, LOG_FLOOR)
    for _ in range(CONTINUATION_STEPS):
        target = lam if abs(step) >= abs(lam - at) else at + step
        there = _joint_newton(stal, target, *here)
        if there is None:
            step /= 2
        elif target == lam:
            return there
        else:
            at, here = target, there
    return None


def _joint_newton(stal: StalenessRoute, lam: float, z: float, u: np.ndarray) -> tuple[float, np.ndarray] | None:
    """`(ln Z, ln q)` by Newton's method on the class equations and the normalisation together, from `(z, u)`. None
    unless the identity is met to the floats' rounding within `JOINT_STEPS` steps."""
    logp = stal.ctx.classes.log_mass
    last = math.inf
    for _ in range(JOINT_STEPS):
        s, ds = stal.staleness(u)
        with np.errstate(over="ignore", invalid="ignore"):
            error, slope = u - logp + lam * s + z, 1 + lam * ds * np.exp(u)
        empty = (u <= LOG_FLOOR) & (error >= 0)  # the root lies at or below the floor: the class stays there
        error = np.where(empty, 0.0, error)
        total = float(np.logaddexp.reduce(u))
        if not (np.all(np.isfinite(error)) and np.all(np.isfinite(slope))):
            return None
        # what the floats leave of the error: a rounding of its terms, and of the logarithms the staleness is read at
        rounding = EPS * (slope * (np.abs(u) + np.abs(logp)) + lam * np.abs(s) + abs(z))
        size = float(np.max(np.abs(error)))
        if abs(total) <= 1e-12 and np.all(np.abs(error) <= np.maximum(1e-12, 8 * rounding)) and size > last / 2:
            return z, u  # as close as the floats tell: a step no longer halves the error
        last = size
        give = np.where(empty, 0.0, np.exp(u - total) / slope)  # d(ln Σ q)/d(ln Z), class by class
        if not np.sum(give) > 0:
            return None
        dz = (total - float(give @ error)) / float(np.sum(give))
        z += dz
        # each class stays where its root can lie: `ln q ≤ ln p − ln Z` (the staleness is nonnegative) and `q ≤ 1`
        u = np.where(empty, u, np.clip(u - (error + dz) / slope, LOG_FLOOR, np.maximum(np.minimum(logp - z, 0.0), LOG_FLOOR)))
    return None


def _bracketed_solve(stal: StalenessRoute, lam: float) -> tuple[float, np.ndarray]:
    """`(ln Z, ln q)` from no start: each class's root at a given `ln Z`, and `ln Z` in a bracket found by doubling."""
    logp = stal.ctx.classes.log_mass
    last_u: list[np.ndarray] = []  # the masses at the last ln Z read: the next solve starts there

    def class_masses(log_Z: float) -> Root:
        """Per class, `u = ln q` solving `u = ln p − λ ς(e^u) − ln Z`, increasing in `u`: the root lies
        at or below `ln p − ln Z` (`ς ≥ 0`) and at or above `λ ς` less (`ς` nondecreasing)."""
        hi = logp - log_Z
        with np.errstate(over="ignore"):  # `-inf` past the double range, which the floor replaces
            lo = np.maximum(hi - lam * stal.staleness(hi)[0], LOG_FLOOR)
        start = np.clip(last_u[-1], lo, hi) if last_u else lo

        def identity(u: np.ndarray):
            s, ds = stal.staleness(u)
            with np.errstate(over="ignore", invalid="ignore"):
                return u - logp + lam * s + log_Z, 1 + lam * ds * np.exp(u), (u, s, ds)

        # each class to its own resolution: a class's identity has slope `1 + λ ς′ q`, which reaches
        # thousands on a steep class, so a bracket width read against the largest `|u|` (an empty
        # class's `−700`) leaves its error far above rounding
        root = monotone_root(identity, lo, hi, start=start, ftol=1e-12,
                             narrow=lambda lo, hi, u: bool(np.all(hi - lo <= 1e-15 * (1 + np.abs(u)))))
        last_u[:] = [root.x]
        return root

    def missing_mass(log_Z: float):
        """`−ln Σ_c q_c` at `ln Z`, increasing in `ln Z`, with its slope (`Σ q/(1 + λ ς′ q) / Σ q`)."""
        u, s, ds = class_masses(log_Z).aux
        total = float(np.logaddexp.reduce(u))
        with np.errstate(over="ignore", invalid="ignore"):  # below the root's `ln Z` a class's mass can pass every double
            steep = np.where(ds > 0, lam * ds * np.exp(u), 0.0)
        return -total, float(np.sum(np.exp(u - total) / (1 + steep))), (u, s, ds)

    # the bracket's lower end: `−k max(λ, 1)` for the least `k ≥ 1` at which the masses sum to at least
    # one (at ln Z = 0 they sum to at most one, factors ≤ 1); `k` found by doubling then bisection, since
    # `ln Z` can lie near `−λ max ς`, up to `−λ(N − 1)` on the collision route
    unit = max(lam, 1.0)
    k_hi = 1
    while missing_mass(-k_hi * unit)[0] > 0:
        k_hi *= 2
    k_lo = k_hi // 2  # missing mass positive at −k_lo·unit (k_lo = 0: never read)
    while k_hi - k_lo > 1:
        k_mid = (k_lo + k_hi) // 2
        if missing_mass(-k_mid * unit)[0] > 0:
            k_lo = k_mid
        else:
            k_hi = k_mid
    lo_Z = -k_hi * unit
    root = monotone_root(missing_mass, lo_Z, 0.0, ftol=1e-12, steps=100, narrow=lambda lo, hi, _: hi - lo < 1e-14)
    return root.x, root.aux[0]


def least_repeat(stal: StalenessRoute) -> Ramp:
    """The member of `F_𝒥(P)` of least `rep` (the `λ → ∞` limit, V.28(c)): the water level in staleness.

    `q_c(s) = ς_c^{-1}(s)` where `ς_c(0) < s`, else `0`; `Σ_c q_c(s)` increases in `s`; the level `s*`
    with `Σ q_c(s*) = 1` gives the minimiser (unique with `n_j ≥ 2`: each `ς_c` strictly increasing).
    The level is solved in the route's level coordinate `φ = φ(ς)` (`StalenessRoute.level`), strictly
    increasing in `ς` and the same for every class, so equal `φ` is equal staleness: on the exact
    route the hit rate `−ln(1 − ς)`, which stays resolved where `ς` is within a rounding of one (a
    level matched on `ς` there fixes the class masses only to about `1e-3`); on the collision route
    `ς̄` itself.
    """
    ctx = stal.ctx
    if ctx.draws < 2:
        raise InvalidArgument("the least repeat is defined for stages of at least two draws")
    classes = ctx.classes
    k = len(classes.sizes)
    if k == 1:  # one class: the family's one member
        u = np.zeros(1)
        s, _ = stal.staleness(u)
        return Ramp(math.inf, Member(classes, u - classes.log_mass, 0.0), s, math.nan, stal.repeat(u),
                    stal.staleness_bracket(u), stal)
    s_empty, _ = stal.level(np.full(k, -np.inf))  # the history's level alone
    s_full, _ = stal.level(np.zeros(k))  # each class at mass one (`inf` where an atom then has mass one)

    def masses(level: float) -> tuple[np.ndarray, np.ndarray]:
        """`ln q_c` with `φ_c(q_c) = level` where `φ_c(0) < level`, else `-inf` (Newton in `ln q`, on
        the level coordinate relative to the level), and the slopes `dφ_c/d ln q_c` there. A class
        still below the level at mass one takes mass one."""
        active, full = s_empty < level, s_full < level
        solve = active & ~full

        def over_level(u: np.ndarray):
            s, ds = stal.level(np.where(active, u, -np.inf))
            with np.errstate(over="ignore", invalid="ignore"):
                rises = ds * np.exp(u)
                return np.where(solve, s / level - 1, 0.0), rises / level, rises

        lo, hi = np.full(k, LOG_FLOOR), np.zeros(k)
        root = monotone_root(over_level, lo, hi, start=np.where(full, 0.0, 0.5 * (lo + hi)), steps=100,
                             ftol=1e-13, narrow=lambda lo, hi, _: np.max(hi - lo) < 1e-13)
        return _empty_below_floor(np.where(active, root.x, -np.inf)), root.aux

    def log_total(level: float):
        """`ln Σ_c q_c(level)` with its slope `Σ_c (q_c/Σq) / (dφ_c/d ln q_c)`, and the masses."""
        u, rises = masses(level)
        total = float(np.logaddexp.reduce(u))
        live = np.isfinite(u)
        with np.errstate(divide="ignore", over="ignore", invalid="ignore"):
            slope = float(np.sum(np.exp(u[live] - total) / rises[live]))
        return total, slope, u

    # the level's bracket: the least empty level, and a level at which the masses sum to at least one
    # (the largest finite full level, doubled while short: `φ_c(1)` is `inf` where a class is one atom)
    lo = float(np.min(s_empty))
    finite = np.concatenate([s_full[np.isfinite(s_full)], s_empty[np.isfinite(s_empty)]])
    hi = max(float(np.max(finite)) if finite.size else 0.0, lo, 1e-300)
    for _ in range(2100):  # two classes near mass one sum past one: a finite level does
        if log_total(hi)[0] >= 0:
            break
        hi = 2 * hi + 1
    else:
        raise SolveFailed(f"the least repeat's water level is not bracketed below {hi!r}", math.nan)
    root = monotone_root(log_total, lo, hi, ftol=1e-14,
                         narrow=lambda lo, hi, _: hi - lo < 1e-13 * max(1.0, hi))
    u = root.aux - np.logaddexp.reduce(root.aux)  # the solve's last rounding, renormalised
    s, _ = stal.staleness(u)
    member = Member(classes, u - classes.log_mass, 0.0)
    return Ramp(math.inf, member, s, math.nan, stal.repeat(u), stal.staleness_bracket(u), stal)


def strength(stal: StalenessRoute, budget: float, guess: float | None = None) -> Ramp | None:
    """The least `λ ≥ 0` with `rep(N; Q_{λ,𝒥}) ≤ δ` (V.D15), or None when `F_𝒥(P)` cannot reach it.

    `λ = 0` when the base meets the budget; None when the least repeat over `F_𝒥(P)` is not below the
    budget (then no finite strength meets it); else a doubling bracket from `guess` and a bisection
    on the upper reading `ρ̄`. The ramp returned carries `strength_bracket = (λ_lo, λ_hi)`: `λ_hi` its
    own strength (`ρ̄ ≤ δ`), `λ_lo` the largest strength read whose lower reading misses (`ρ̲ > δ`;
    `0` when none did).
    """
    at_zero = solve_ramp(stal, 0.0)
    if at_zero.repeat.value <= budget:
        return replace(at_zero, strength_bracket=(0.0, 0.0))
    ramps: dict[float, Ramp] = {0.0: at_zero}

    def ramp(lam: float) -> Ramp:
        if lam not in ramps:
            near = min(ramps, key=lambda known: abs(known - lam))
            ramps[lam] = solve_ramp(stal, lam, near=ramps[near])
        return ramps[lam]

    def meets(lam: float) -> bool:
        return ramp(lam).repeat.value <= budget

    hi = 1.0 if guess is None or guess <= 0 else guess * 1.2
    if not meets(hi) and least_repeat(stal).repeat.value >= budget:
        return None  # rep falls to the least repeat as λ grows: a strength meeting the budget exists iff it is below
    while not meets(hi):
        hi *= 2
    lo = hi / 2 if guess is None else hi / 1.2
    while lo > 0 and meets(lo):
        hi, lo = lo, lo / 2
    root = monotone_root(lambda lam: (budget - ramp(lam).repeat.value, None, None), lo, hi,
                         narrow=lambda lo, hi, _: hi - lo <= STRENGTH_RTOL * hi)
    found = ramp(root.hi)
    misses = [lam for lam, r in ramps.items() if lam < root.hi and r.repeat.lower > budget]
    return replace(found, strength_bracket=(max(misses, default=0.0), root.hi))

