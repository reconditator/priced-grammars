"""SWEEP: the ramp drawn top-down under the run-level repeat budget, stateless in the count.

At every count the stage law is the member of the base's `𝒥`-truncated size-invariant family
closest to the base in relative entropy whose reading under the run's repeat measure through the
stage's end is at most the budget `δ` (V.D15): the truncated ramp at the least strength meeting the
budget, at the frontier `𝒥_j`. The repeat measure is fixed with the run (V.D13(b)), one of the two instances of V.D13(c), each read by its route (`staleness.py`): the
**exact** measure `rep(N; Q)` itself, read at a base uniform within every size — a law `flat.is_flat`
accepts: one whose rows telescope along every derivation (the flat law at any parameter), and every law of
a grammar with at most one derivation of each size (`flat.one_derivation_per_size`); and the **collision** measure
`𝔼[coll_N]/N ≥ rep` (G67), read at every base. The ramp over either is V.D14's ramp, and V.27–V.29
hold at it; a law meeting the collision measure meets the exact one (V.31(c)). `Sweep(...,
measure=None)` takes the exact measure at a uniform base and the collision measure elsewhere;
`measure="exact"` or `"collision"` names it (the exact measure at a base not uniform within its sizes is
read block by block where the size strata split into few blocks of equal mass, `staleness.BlockStaleness`,
and refused where they do not: no route reads it there). The choice matters (V.36′): on V.22's grammar at the tie `a = b`, the exact
measure gives linear cost below the budget `π_A` and logarithmic cost from it on, the collision
measure linear cost at every budget. Both are read in floats as brackets whose ends are moved outward by a margin
for the rounding (`staleness.py`; the exact one given the base's uniformity as `flat.is_flat` decides it); the budget
is met by the upper end. The
frontier `𝒥_j` is the least `𝒥` at which the budget is attainable in `F_𝒥(P)` and the truncation
gap is within the tolerance `ε_tr` (V.D16, with its truncation certificate over the measure). The
stage law is a draw law of the drawing layer (VII.46(a)): the base's rows given the
subtree's size class, below the start law (the member's class law), on the counter skeleton `G^𝒥`
(V.D17), a rooted labelled copy that is never built. A draw takes the root's class from the start law
and walks the classes it visits, choosing each copy from the base's conditional rows given the class
(read off per-rule size tables built once per frontier); the result is a derivation of the caller's
grammar (V.30(b)). The share vector whose pricing output on `G^𝒥` is those rows is the door share
vector, a theorem (V.30(c), the book's theorem `PricedGrammars.Book.ChapterV.counterLaw_safe_existsUnique_chart`; `PricedGrammars.LabeledCopy.door_liveRows`),
never formed to draw: a recorded draw forms it on the copies it takes (`topdown.py`).

The history of stage `j` is the stage laws before it, each a function of the count alone, so a
stage is recomputed from `(base, δ, ε_tr, clock)` and cached by index; `draw(count, seed)` with an
integer seed is a function of `(seed, count)`: the count is the whole state (V.D15), a pause and a
resume are the same sweep, and workers sharing a count draw in parallel.

## Implements
V.D9, V.D13(b),(c) (the repeat measure fixed with the run), V.D15, V.D16 (the truncation certificate),
V.D17 (the stage law drawn top-down); V.20(a) (the deterministic schedule); V.24(l) (`Stage.size_floor`); V.28(c) (the
finite case: nothing truncated above the largest size, the fallback as the least-repeat law).

## Scope
The frontier search doubles `𝒥` until a frontier qualifies and bisects for the least one; that is
the least `𝒥` of V.D16 when qualification is monotone in `𝒥` (it is for the certificate's tail
clause; the strength clause is not claimed monotone, V.20(c)); `verify_least_frontier=True` checks
every smaller `𝒥` exhaustively and records the outcome on the stage. The search stops at
`max_frontier` (default 4096) with a `Refused` carrying the numbers rather than growing without
end. A stage can take minutes: its work grows with the sizes tabulated and the frontiers tried, and a base whose stays are
very rare needs thousands of sizes. Where the expected size grows linearly in the count (G79) the frontier can reach the
count's order. A grammar with finitely many derivations is tabulated to its largest size, work that grows as the square of that size: one whose
largest derivation has more than `max_frontier` nodes is refused when the sweep is built. The tabulated horizon is
otherwise grown until the collision mass beyond it is negligible at the count (the order-one tail is read
exactly as a difference from one and needs no depth). The fallback law (finite `Der(s)`, budget
unattainable) is the least-repeat member of the closure (V.D15), reported with strength `inf`; its
empty classes carry no mass and are never visited. The materialised counter skeleton survives
only for checking (`Stage.oracle`, `counter.py`). Memory: the class tables are `O((rules +
references) · 𝒥)` floats per frontier, refused past `max_memory`.

**This sweep and the Lean's.** The book's statements ALONG the sweep are about the Lean's exact sweep
(`PricedGrammars.CappedRamp.stageLaws` at the least strength `λ_j(𝒥)`, its frontier qualified at that strength).
This package's stage law differs in three ways: it is solved at the bracket's upper end `λ_hi ≥ λ_j(𝒥)`, its
frontier is qualified at `λ_hi` (`frontier.py`) and is the least only when qualification is monotone, and it is
solved to a stationarity residual (`Stage.law_error_bound`). Law-generic, so they hold of this sweep as run: V.18
(any deterministic sequence of stage laws), V.24's cost statement (`PricedGrammars.Book.ChapterV.ae_tendsto_log_nodeCount`, the run
of V.18), and the truncation certificate read at the law drawn (V.29(c) holds at every strength).
V.24(l)'s bound on the mass beyond the short derivations and its floor on the frontier range (Theorem 12.19's (l3) and
(l7); `Stage.size_floor`, `bases.stall_guard`) transfer by the book's argument — the stage meets the
budget, and beyond its frontier it is one lumped class — which no Lean statement makes about this sweep. The
statements about the exact sweep's own stage laws (V.17(b), V.24(b), (e), (f), G25 and G79 read as statements
about `Sweep`) are the Lean's sweep's; this one is read against them in tests, not proved to be it.
"""

from __future__ import annotations

import math
from collections.abc import Callable, Iterator
from dataclasses import dataclass, field
from functools import partial
from typing import Any

import numpy as np

from .. import bases, flat, sample
from ..bases import Base
from ..counting import BlockTables, SizeTables
from ..derivation import Derivation
from ..draw import Drawer, count_generator
from ..errors import InvalidArgument, Refused
from ..moves.inputs import real_number, true_or_false
from ..priced import PricedGrammar
from ..structure import Product
from .clock import Clock
from .counter import SkeletonCache
from .family import Classes, Member
from .finite import largest_size, shown
from .frontier import EXHAUSTIVE, FrontierSearch
from .inputs import base_pricing, draw_count, repeat_budget, run_seed, stage_clock
from .ramp import Ramp, Truncation, least_repeat, strength, truncation
from .staleness import BlockStaleness, CollisionStaleness, Context, RepeatReport, StalenessRoute, UniformStaleness
from .topdown import ClassTables

TAIL_TOLERANCE = 1e-10
MEASURES = ("exact", "collision")
TAIL_RELATIVE = 1e-6
HORIZON_MAX_EXTRA = 20_000


@dataclass(frozen=True, eq=False)
class Stage:
    """A readable record of one stage (V.D15–V.D17): its law, its certificates, its drawer.

    `first..last` are its counts and `draws` is `n_j`; `strength` is `λ_j` (`inf` for the fallback
    law), `frontier` is `𝒥_j`; `member` is the stage law as a member of `F_𝒥(P)` (its size law per
    class in `member.class_law`, classes in `member.classes.sizes`); `tables` are the per-rule
    class tables of its frontier (`topdown.ClassTables`), from which `draw` draws the stage law
    (the root's class from the start law, the rows below from the base's conditional rows; `drawer` is
    the same draw through the drawing layer's facade, `draw.Drawer`); `repeat` is the route's bracket of `rep(N_{j+1})` (`.lower ≤ ρ ≤
    .value`); `strength_bracket` is `[λ_lo, λ_hi]` of the strength search (`ρ̲(Q_{λ_lo}) > δ ≥
    ρ̄(Q_{λ_hi})`, `λ_hi` the stage's strength; `(inf, inf)` for the fallback); `kl_excess_bound`
    bounds the excess `λ_hi (N/n_j)(δ − ρ̲(Q_{λ_hi}))` of the stage law's relative entropy
    over every member meeting the budget (NaN for the fallback); `stationarity_residual` is `ε`, the
    identity's residual at the solution (the check; `KL(Q̃ ‖ Q_λ) ≤ 2ε = law_error_bound`; NaN for the
    fallback); `truncation` the certificate of V.D16 (over the route's measure); `route` is
    the repeat measure, "exact" or "collision"; `fallback` says the budget was unattainable (finite `Der(s)`) and the
    least-repeat law is in force; `frontier_search` says how `𝒥` was found (by doubling and bisection, exhaustively, or
    the cap of a finite `Der(s)` whose budget is out of reach) and `least_frontier_verified` whether every smaller `𝒥`
    was checked. `size_floor(...)` is V.24(l)'s
    floor on `expected_size` (`SizeFloor`).

    `oracle()`, `priced` and `product` are for checking only: the materialised counter skeleton priced
    at the door share vector (`counter.py`), built on demand within the sweep's `max_memory` and never
    used to draw, whatever the base.
    """

    index: int
    first: int
    last: int
    draws: int
    strength: float
    frontier: int
    member: Member
    tables: ClassTables
    repeat: RepeatReport
    strength_bracket: tuple[float, float]
    kl_excess_bound: float
    stationarity_residual: float
    staleness: np.ndarray
    staleness_bracket: float
    truncation: Truncation
    route: str
    fallback: bool
    frontier_search: str
    least_frontier_verified: bool
    _oracle: Callable[[], tuple[PricedGrammar, Product]] = field(repr=False, compare=False, default=None)
    _floor: Callable[..., "SizeFloor"] = field(repr=False, compare=False, default=None)

    def draw(self, rng: np.random.Generator, record: bool = False):
        """One derivation of the caller's grammar under this stage's law (top-down); with
        `record`, also the `Visit`s of its nodes: the door share vector and its pricing output at each
        copy taken (formed for the record, never read by the draw)."""
        return self.tables.draw(self.member, rng, record=record)

    @property
    def drawer(self) -> Drawer:
        """This stage's draw through the drawing layer's facade (`draw.Drawer`): the same draws,
        `law` the member and the materialised skeleton on request (the door share vector is not offered: it is a theorem's object, V.30(c))."""
        return Drawer(self.tables.base, self.member, tables=self.tables, _oracle=self._oracle)

    def oracle(self) -> tuple[PricedGrammar, Product]:
        """The counter skeleton `G^𝒥` materialised and priced at the door share vector, with its maps back
        (`product.forget`): for checking a stage law, never used to draw."""
        return self._oracle()

    @property
    def priced(self) -> PricedGrammar:
        """The materialised skeleton's pricing (`oracle`), for checking only; its output is the stage law."""
        return self.oracle()[0]

    @property
    def product(self) -> Product:
        """The materialised skeleton's maps back (`oracle`), for checking only."""
        return self.oracle()[1]

    @property
    def relative_entropy(self) -> float:
        """`KL(μ_j ‖ P)`."""
        return self.member.relative_entropy

    @property
    def law_error_bound(self) -> float:
        """`2ε`: `KL(Q̃ ‖ Q_λ)` between the solved law and the exact ramp is at most this."""
        return 2 * self.stationarity_residual

    @property
    def size_law(self) -> dict[int, float]:
        """`{n: q_n}` for `n < 𝒥` and `{𝒥: Σ_{n≥𝒥} q_n}` (the saturated class under the key `𝒥`)."""
        return dict(zip(self.member.classes.sizes.tolist(), self.member.class_law.tolist()))

    def size_floor(self, size: int | None = None, c: float | None = None) -> "SizeFloor":
        """V.24(l)'s floor on this stage law's expected size: `(1 − (δ + c)/(1 − 1/e)) · m_P(L)` at a
        size `L` with `D_{<L} ≤ c·N_{j+1}` and `δ + c < 1 − 1/e` (`c` default `(1 − 1/e − δ)/2`; `L`
        default the largest such size). Theorem 12.19 states it in (l7) for every `L ≥ 𝒥_j` at every base and repeat
        measure (`PricedGrammars.Book.ChapterV.ratioCap_stageLaws_frontier_floor`), and in (l6) below the frontier when the stage's size factor
        `q_n/p_n` is nondecreasing on the sizes `≥ L` (`PricedGrammars.Book.ChapterV.stageLaws_lawMeanSize_ge_of_monotone`; checked here on the stage's class
        factors, in floats); refused (`Refused`) when neither applies, on a finite `Der(s)` and for the
        fallback law. The Lean states both of its exact sweep's stage law; they reach this stage law by the book's
        argument (it meets the budget and is one class beyond its frontier; see the module's Scope). A float
        reading (`SizeFloor`)."""
        return self._floor(self, size, c)

    @property
    def expected_size(self) -> float:
        """`E_{μ_j}|τ| = Σ_{k<𝒥} k q_k + q_𝒥 𝔼[|τ| | |τ| ≥ 𝒥]`, the saturated class's mean size from the
        size tables (the counter's fresh root excluded)."""
        ks, q = self.member.classes.sizes, self.member.class_law
        frontier = self.frontier
        total = float(np.sum(q[ks < frontier] * ks[ks < frontier]))
        if self.member.classes.saturated and q[-1] > 0:
            total += float(q[-1]) * self.tables.mean_size_saturated()
        return total

    def __repr__(self) -> str:
        return (
            f"<Stage {self.index}: counts {self.first}..{self.last}, strength {self.strength:.4g}, "
            f"frontier {self.frontier}, rep {self.repeat.value:.4g} ({self.route}), "
            f"KL {self.relative_entropy:.4g}{' (budget not attainable)' if self.fallback else ''}>"
        )


class Sweep:
    """`Sweep(source, budget=0.01, base=None, eta=1e-3, clock=Clock(), ...)`: the generator (V.D15).

    `source` is a `Grammar` (priced at `base`, default the unit base `UnitBase()`, at `charge` if
    given; see `scfg.bases` for choosing one) or a
    `PricedGrammar` (its law and charge are the base; `charge` is then refused). `budget` is `δ`,
    `eta` the truncation tolerance `ε_tr`, `max_frontier` the largest frontier tried (and the largest derivation
    tabulated of a grammar with finitely many), `max_memory`
    (bytes) the limit on a frontier's class tables and on the materialised skeleton, at which a
    stage is refused with its numbers; `verify_least_frontier` the exhaustive check. `measure` is
    the repeat measure fixed with the run (V.D13(b),(c)): `"exact"` (at a base not uniform within
    every size, read block by block, refused when a size stratum splits into more than `max_blocks` blocks
    of equal mass), `"collision"` (every base), or None — exact at a uniform base, collision
    elsewhere. Which one is run changes the cost the book proves (V.36′: on V.22's grammar at the tie,
    exact gives linear cost below the budget `π_A` and logarithmic from it on, collision linear at every
    budget). Stages already computed stay in memory (each draw count can be revisited).
    """

    def __init__(
        self,
        source: Any,
        budget: float = 0.01,
        base: Base | None = None,
        eta: float = 1e-3,
        clock: Clock | None = None,
        charge: Any = None,
        max_frontier: int = 4096,
        max_productions: int = 1_000_000,
        max_memory: float = 4 * 2**30,
        verify_least_frontier: bool = False,
        measure: str | None = None,
        max_blocks: int = 32,
    ):
        self.budget = repeat_budget(budget)
        self.eta = real_number(eta, "the truncation tolerance eta")
        if not self.eta > 0:
            raise InvalidArgument(f"the truncation tolerance eta is positive, got {self.eta}")
        self.base = base_pricing(source, base, charge)
        self.grammar = self.base.grammar
        self.clock = stage_clock(clock)
        self.max_frontier = sample.whole_number(max_frontier, "max_frontier", least=1)
        self.max_productions = sample.whole_number(max_productions, "max_productions", least=1)
        self.max_memory = real_number(max_memory, "max_memory", finite=False)
        if not self.max_memory > 0:
            raise InvalidArgument(f"max_memory is a positive number of bytes, got {self.max_memory:g}")
        max_blocks = sample.whole_number(max_blocks, "max_blocks", least=1)
        self.verify_least_frontier = true_or_false(verify_least_frontier, "verify_least_frontier")
        self.largest_size = largest_size(self.grammar)  # None along a cyclic reach
        if self.finite and self.largest_size > self.max_frontier:
            raise Refused(f"the grammar's largest derivation has {shown(self.largest_size)} nodes, and this sweep "
                          f"tabulates every size of a grammar with finitely many derivations: more than "
                          f"max_frontier={self.max_frontier}. Raise max_frontier (the work grows as the square of the "
                          "size), or use EnumerationSweep, which yields each derivation once. Where the grammar is finite "
                          "through a limit of yours on the depth, Drawer(pricing).window('height', 1, limit) on the "
                          "grammar without it draws under the limit and reads no size")
        self.tables = SizeTables.of(self.base, horizon=2)
        uniform = flat.is_flat(self.grammar, self.base.probabilities)
        self.route = _measure(measure, uniform)
        # the exact measure at a base not uniform within its sizes: read block by block (`BlockStaleness`),
        # probed here to twice the cap so a base whose blocks grow with the size is refused at once
        self.blocks = None
        if self.route == "exact" and not uniform:
            self.blocks = _block_tables(self.base, self.tables, max_blocks)
        self._stages: list[Stage] = []
        self._class_tables: dict[int, ClassTables] = {}
        self._skeletons = SkeletonCache(self.base, self.tables, max_productions, max_memory)  # for `Stage.oracle`

    @property
    def finite(self) -> bool:
        """Whether the grammar has finitely many derivations (`largest_size` is then a number)."""
        return self.largest_size is not None

    # -- the caller's surface -------------------------------------------------------------------

    def stage(self, count: int) -> Stage:
        """The stage containing draw `count`, with its law and certificates (computed once per stage)."""
        j = self.clock.stage_of(draw_count(count))
        while len(self._stages) <= j:
            self._stages.append(self._compute(len(self._stages)))
        return self._stages[j]

    def draw(self, count: int, seed: Any = None) -> Derivation:
        """Draw `count` of the run. With an int seed a function of `(seed, count)` alone; `None`
        draws fresh entropy; a `numpy.random.Generator` is drawn from directly (statelessness then
        rests with the caller, who holds the generator's state)."""
        count = draw_count(count)
        return self.stage(count).draw(count_generator(run_seed(seed), count))

    def draws(self, seed: Any = None, start: int = 1) -> Iterator[tuple[int, Derivation]]:
        """Endless `(count, derivation)` pairs from `start`; the caller evaluates, stores and stops."""
        if seed is None:
            seed = int(np.random.default_rng().integers(2**62))
        count = draw_count(start)
        while True:
            yield count, self.draw(count, seed)
            count += 1

    # -- one stage ------------------------------------------------------------------------------

    def _compute(self, j: int) -> Stage:
        N, n_j = self.clock.end(j), self.clock.draws(j)
        history = tuple((s.member, s.draws) for s in self._stages)
        frontier, ramp, search = self._frontier(N, n_j, history)
        fallback = ramp is None
        if fallback:  # finite Der(s): nothing truncated at 𝒥, the budget out of reach (V.D15)
            ramp = least_repeat(self._staleness(frontier, N, n_j, history))
        cert = truncation(ramp, history, N, self.eta)
        member = ramp.member
        tables = self.class_tables(frontier)
        if fallback:
            bracket, excess = (math.inf, math.inf), math.nan
        else:
            bracket = ramp.strength_bracket if ramp.strength_bracket is not None else (ramp.strength, ramp.strength)
            excess = ramp.strength * (N / n_j) * max(self.budget - ramp.repeat.lower, 0.0)

        return Stage(
            index=j,
            first=self.clock.first(j),
            last=N,
            draws=n_j,
            strength=ramp.strength,
            frontier=frontier,
            member=member,
            tables=tables,
            repeat=ramp.repeat,
            strength_bracket=bracket,
            kl_excess_bound=excess,
            stationarity_residual=ramp.residual,
            staleness=ramp.staleness,
            staleness_bracket=ramp.staleness_bracket,
            truncation=cert,
            route=self.route,
            fallback=fallback,
            frontier_search=search,
            least_frontier_verified=search == EXHAUSTIVE,
            _oracle=partial(self._skeleton, j, frontier, member),
            _floor=self._size_floor,
        )

    def _skeleton(self, j: int, frontier: int, member: Member) -> tuple[PricedGrammar, Product]:
        """The counter skeleton of stage `j`, written out and priced, with its maps back (`Stage.oracle`)."""
        priced = self._skeletons.pricing(j, frontier, member.positive_classes, member)
        return priced, self._skeletons.skeleton(frontier, member.positive_classes).product

    def _size_floor(self, st: Stage, size: int | None, c: float | None) -> "SizeFloor":
        """V.24(l)'s floor at a stage (`Stage.size_floor`)."""
        if self.finite:
            raise Refused("V.24(l) is stated along a cyclic reach; this grammar has finitely many derivations")
        if st.fallback:
            raise Refused("V.24(l) reads a stage law meeting the budget; this stage carries the fallback law")
        c = bases.checked_short_share(self.budget, c)
        N = st.last
        found = bases.short_size(self.grammar, c * N)
        if found is None:
            raise Refused(f"every tabulated derivation fits under c·N = {c * N:.6g}: no size bounds the short ones")
        largest, _ = found
        if size is None:
            size = largest
        size = sample.whole_number(size, "a size", least=1)
        if size > largest:
            raise Refused(f"D_{{<L}} ≤ c·N fails at L = {size}: the largest size it holds at is {largest} "
                          f"(c = {c:.6g}, N = {N})")
        if size >= st.frontier:
            clause = "(l7)"
        else:
            classes = st.member.classes
            above = classes.sizes >= size
            if classes.saturated:
                above[-1] = True
            if not np.all(np.diff(st.member.log_factor[above]) >= 0):
                raise Refused(f"L = {size} is below the frontier {st.frontier} and the stage's size factor is "
                              f"not nondecreasing on the sizes ≥ L: neither (l7) nor (l6) of Theorem 12.19 "
                              "(V.24(l)) applies")
            clause = "(l6)"
        tail, beyond, _ = bases.tail_mean(self.base, size)
        coefficient = bases.floor_coefficient(self.budget, c)
        return SizeFloor(size, c, coefficient, tail, beyond, coefficient * beyond, clause)

    def class_tables(self, frontier: int) -> ClassTables:
        """The per-rule class tables at frontier `𝒥` (built once per frontier, V.30(d))."""
        if frontier not in self._class_tables:
            self._class_tables[frontier] = ClassTables(self.base, self.tables, frontier, max_memory=self.max_memory)
        return self._class_tables[frontier]

    def _frontier(self, N: int, n_j: int, history: tuple) -> tuple[int, Ramp | None, str]:
        """The least qualifying frontier of the stage ending at count `N` (`FrontierSearch`)."""
        return FrontierSearch(self, N, n_j, history).run()

    def strength_at(self, frontier: int, N: int, n_j: int, history: tuple, guess: float | None = None) -> Ramp | None:
        """The strength at frontier `𝒥` of the stage ending at count `N` (`ramp.strength` on its staleness
        route; `guess` starts the bracket), None when the budget is out of reach; the frontier search reads it."""
        return strength(self._staleness(frontier, N, n_j, history), self.budget, guess)

    def _staleness(self, frontier: int, N: int, n_j: int, history: tuple) -> StalenessRoute:
        H = self._horizon(N, max([frontier] + [m.classes.frontier for m, _ in history]))
        ctx = Context(self.tables, self.classes(frontier), N, n_j, history, H)
        if self.route == "collision":
            return CollisionStaleness(ctx)
        return UniformStaleness(ctx) if self.blocks is None else BlockStaleness(ctx, self.blocks)

    def classes(self, frontier: int) -> Classes:
        """The classes of `F_𝒥(P)` at frontier `𝒥` (V.D15): the sizes below `𝒥` the base attains, each with its
        mass `p_n` in logs, and the saturated class `|τ| ≥ 𝒥` with its tail mass when the base reaches it. A
        reading of the base's size tables; the stage search and the staleness routes read these classes, and a
        caller may build a `staleness.Context` on them."""
        self.tables.resolve_tails(frontier)
        logp = self.tables.log_mass(self.grammar.start)
        sizes = [n for n in range(1, frontier) if logp[n] > -np.inf]
        log_mass = [float(logp[n]) for n in sizes]
        log_tail = self.tables.log_mass_tail(self.grammar.start, frontier, outward=False)
        saturated = log_tail > -np.inf and not (self.finite and frontier > self.largest_size)
        if saturated:
            sizes.append(frontier)
            log_mass.append(log_tail)
        return Classes(frontier, np.array(sizes), np.array(log_mass), saturated)

    def _horizon(self, N: int, at_least: int) -> int:
        """Grow the tables until the order-two remainder beyond `H` is negligible, in logs: against the
        count (the collision mass beyond `H` brackets the saturated class and the repeat fraction) and
        against the square of the tail from `at_least` (so the certificate's `Σ_{n≥𝒥} S_n(2)` is tight).
        The order-one tail needs no depth: it is read exactly as the difference from one."""
        if self.finite:  # the tables end where the derivations end: no remainder
            H = max(at_least, self.largest_size)
            self.tables.extend(H)
            return H
        H = max(at_least, self.tables.horizon)
        start = self.grammar.start
        log_rel, log_abs = math.log(TAIL_RELATIVE), math.log(TAIL_TOLERANCE) - math.log(N)
        while True:
            self.tables.extend(H)
            _, r2 = self.tables.log_remainders()
            tail = self.tables.masses.log_sum(start, at_least, H + 1)
            if r2 <= min(log_abs, log_rel + 2 * tail):
                return H
            if at_least + HORIZON_MAX_EXTRA <= H or self.tables.mass2_remainder.log_Z is None:
                return H
            H = max(H + 8, int(H * 1.5))

    def __repr__(self) -> str:
        return (
            f"<Sweep on {self.grammar!r}: budget {self.budget}, eta {self.eta}, route {self.route}, "
            f"{len(self._stages)} stage(s) computed>"
        )


@dataclass(frozen=True)
class SizeFloor:
    """V.24(l)'s floor at one stage (`Stage.size_floor`): `size` is `L`, `c` the share of the count
    the short derivations may take (`D_{<L} ≤ c·N_{j+1}`), `coefficient` is `1 − (δ + c)/(1 − 1/e)`,
    `tail_mass` the base's `P(|τ| ≥ L)`, `mean_beyond` its `m_P(L)` (Theorem 12.19(l4)), `floor` is
    `coefficient · m_P(L)` and `clause` names the item of Theorem 12.19 that states it: "(l7)" (`L` at or beyond the
    frontier, every base and repeat measure) or "(l6)" (the rising size factor, read in floats). Float readings."""

    size: int
    c: float
    coefficient: float
    tail_mass: float
    mean_beyond: float
    floor: float
    clause: str


def _measure(measure: str | None, uniform: bool) -> str:
    """The run's repeat measure (V.D13(b),(c)): named, or exact at a uniform base and collision elsewhere."""
    if measure is None:
        return "exact" if uniform else "collision"
    if measure not in MEASURES:
        raise InvalidArgument(f"the repeat measure is one of {MEASURES} (or None), not {measure!r}")
    return measure


def _block_tables(base: Any, tables: SizeTables, max_blocks: int):
    """The base's size strata in blocks of equal mass (`counting.BlockTables`), filled to `2 · max_blocks` sizes;
    `Refused` (with the advice to run the collision measure) when an entry passes the cap there — or,
    later, at a horizon the stage needs."""
    try:
        return BlockTables(base.grammar, log_P=tables.log_probabilities, horizon=2 * max_blocks,
                           max_blocks=max_blocks)
    except Refused as e:
        raise Refused(f"the exact repeat measure is read at a base uniform within every size, or block by block "
                      f"where the size strata have few masses (V.D13(c)); this base has too many: {e.reason}; "
                      "run it at measure='collision'") from None
