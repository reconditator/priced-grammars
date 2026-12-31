"""LAPS: the caller's grammar and law as given, each entry into a cyclic component taking a drawn minimum of
forced stays at its exit rules.

Every stage `j ≥ 0`, ending at `N = N_{j+1}` of the stage clock (V.D9), with the history `(μ_i, n_i)_{i<j}` fixed (empty
at `j = 0`), draws a forced law `μ_j = P^{L,W,sw}` (`forced.py`): per cyclic component a range `(L_C, W_C)` from which
every entry draws its minimum number of forced stays, and the reach-a-component switch. The setting is found by the
search of V.D24, from stage `j − 1`'s setting (the base's at `j = 0`). Two readings serve: the head-exact measure
CERTIFIES, the collision measure (the pair skeleton alone, no head) STEERS. The search repeats:
1. the STOP TEST: walk the heavy head `H_{1/N}` of the current setting (`head_cap`, `walk_cap`), unite it into the
   stage's cumulative head (once in, a derivation stays), read the head-exact `ℛ̄` at that head; at `ℛ̄ ≤ δ` install the
   current setting (`met`);
2. after `step_cap` steps, HOLD; otherwise read every candidate step — for each cyclic component reachable from the
   start `L_C + d` for `d = 1, 2, 4, …` up to `max(W_C, 2)` (a minimum can clear an earlier stage's window in one step,
   and a cyclic component whose exit rules alternate is not stuck on a parity) and `W_C` up one step (`+1` below 8,
   doubled from 8), and the switch while it is off and the start is outside every cyclic component — by its FALL in the
   collision reading's certified upper end and its COST in expected nodes per draw (V.D23);
3. a candidate is ELIGIBLE when its fall is positive and keeps pace, `fall ≥ gap / (steps left)`, the GAP being the
   part of `ℛ̄_c` a step can move — less the history-only pairs `fixed` (constant at this stage) and less
   `max(δ − fixed, 0)` — and its expected nodes are within `node_cap`; among the eligible take the greatest fall of
   those with cost at most zero, else the greatest fall per node; ties by the fixed order (components in condensation
   order, `L` before `w`, smaller `d` first, the switch last); none eligible: HOLD.
The stage HOLDS by installing, among the settings its stop test read (the start included), the one of least head-exact
`ℛ̄` as read, re-read at the stage's final head for the report — `met = False`, `held = True`, no certificate. The
fixed setting is the first the search finds under the
budget: certified feasible, not least-cost (V.41).

THE HEAD A READING IS TAKEN AT. Every stop test reads its law at the stage's running union — `ℋ_{j−1}` united with
every walk the stage's stop test has made so far, the law's own walk last. It contains V.D22's
`ℋ_{j−1} ∪ ℋ_{1/N}(Q)`; a reading is valid at any fixed finite head (V.38) and antitone in the head, so the larger
head is a valid certificate, and a reading depends on the order of the stage's visits (a function of the stage's
inputs), never on a draw.

THE COST MODE (`budget=None`, `node_cap` required): no budget; the stage takes the eligible step of greatest fall per node
(eligible: a positive fall and the node cap; no gap to pace) until none is eligible or the step cap, fixes the setting
of least head-exact `ℛ̄` read and reports that setting's reading RE-READ at the stage's final head (the head only grows,
so the re-read is at most the reading that chose it) as the stage's certified repeat fraction — a certified upper end at
a finite head, which every head allows (V.41, the book's theorem `PricedGrammars.Book.ChapterV.search_cost_repeatFraction_le_read`); `met` is `None`, nothing is held.

THE BASE. No base is special to the lap sweep: the caller chooses one of the named bases. The package's rule: a bare `Grammar` given to Laps with no `base` is priced at
`DiversityBase()`; the ramp sweep's bare-grammar default is the unit base; every named base is
available by name to both.

A grammar with no cyclic component reachable from the start (V.D25) has finitely many derivations: every stage draws
the base law (V.49, `PricedGrammars.Book.ChapterV.forcedStageLaws_eq_derivationMeasure_of_isAcyclicBelow`: every stage law of Laps is then the base's law), its reading (at its walked head) is reported with `met` by the reading, and `Stage.note` names the
derivation count and the Enumeration Sweep. Nothing is refused.

Statelessness (V.D26): a stage is a function of the base, the budget, the clock and the caps (node, head, walk, step)
alone — every cap counts work, never time — computed once and kept; `draw(count, seed)` with an int seed is a function
of `(seed, count)` alone; the number of draws a caller asks for in one call never enters.

## Implements
V.D21 (the stage law, from stage 0), V.D22 (the cumulative head, refreshed at every stop test),
V.D24 (the search: steer by the collision reading, certify by the head-exact reading, the pace rule, the caps, the hold
keeping the best setting read), V.D25 and V.49 (a grammar without a reachable cyclic component), V.D26 (statelessness). `Stage`'s records
carry what V.41 (the book's theorems `PricedGrammars.Book.ChapterV.search_met_headExactReading_le`, `PricedGrammars.Book.ChapterV.search_read_installed_le_of_met_ne`, `PricedGrammars.Book.ChapterV.search_cost_repeatFraction_le_read`, `PricedGrammars.Book.ChapterV.length_readList_search_le`: `met` certified, the hold
uncertified, at most `step_cap + 1` settings read) and V.44 (the book's theorem `PricedGrammars.Book.ChapterV.forcedStageLaws_congr_clock`) state of a stage.

## Scope
The search is feasible, not least-cost (V.41); its fall is read on the certified upper ends (outward-rounded). Not claimed for Laps in Chapter 12: any size statement, any bound on nodes per new derivation, optimality of
the search. A candidate whose
tower is past `forced.GRID_STATES` states, or whose range would pass `2⁵²`, is not read (`Stage.skipped`); one past the
node cap is not eligible (`Stage.capped`). The held setting's reading is re-read at the stage's final cumulative head.
"""

from __future__ import annotations

import time
from collections.abc import Iterator
from dataclasses import dataclass, field
from typing import Any

import numpy as np

from ...bases import Base, DiversityBase
from ...derivation import Derivation
from ...draw import Drawer, count_generator
from ...errors import InvalidArgument, SolveFailed
from ...moves.inputs import real_number
from ...sample import whole_number
from ..clock import Clock
from ..finite import Total
from ..inputs import base_pricing, draw_count, repeat_budget, run_seed, stage_clock
from .collision import Reading
from .forced_law import ForcedLaw
from .head import WALK_WORK, Head, HeadExactMeasure, heavy_head_forced, unite

HEAD_CAP = 4096  # the most heavy derivations one head walk lists
STEP_CAP = 64  # the most steps one stage's search takes


@dataclass(frozen=True)
class Stage:
    """One stage of Laps (V.D24): its counts, its law, its certificate and its records.

    `ranges` maps each cyclic component reachable from the start (by its rules' names) to its `(L, w)`; `switch`
    is the reach-a-component label; `law` the stage law (`ForcedLaw`). `reading` is the certified head-exact `ℛ(N; μ_j)`
    at the stage's cumulative head and `collision_reading` the collision reading at the same law (both `Reading`s,
    brackets); `met` is `reading.upper ≤ δ` (`None` in the cost mode: no budget, `reading` is the certified repeat
    fraction reached under the node cap); `held` says the search found no setting under the budget and installed the
    best it read (no certificate). `expected_nodes` is the stage law's expected nodes per draw; `steps` the steps the
    search took (`path` names them: `L+<d>:<rule>`, `w:<rule>`, `switch`); `readings` the stop test's head-exact readings,
    one per setting it read in order (the start first; each carries its collision bracket); `walks` the head walks;
    `candidates` the candidate readings, `skipped` the candidates not read (the tower's limit), `capped` those past the
    node cap. `head_size`, `head_complete` (every walk of the stage complete), `head_mass` (under `μ_j`) describe the
    cumulative head, `head_seconds` its walks and scoring; `seconds` the stage's computation; `note` names the
    Enumeration Sweep on a grammar without a reachable cyclic component.
    """

    index: int
    first: int
    last: int
    draws: int
    law: ForcedLaw = field(repr=False)
    ranges: dict
    switch: bool
    reading: Reading
    collision_reading: Reading
    expected_nodes: float
    met: bool | None
    held: bool
    seconds: float
    steps: int
    path: tuple[str, ...] = ()
    readings: tuple[Reading, ...] = ()
    walks: int = 0
    candidates: int = 0
    skipped: int = 0
    capped: int = 0
    head_size: int = 0
    head_complete: bool = True
    head_mass: float = 0.0
    head_seconds: float = 0.0
    note: str = ""
    head: Head | None = field(default=None, repr=False)

    def draw(self, rng: np.random.Generator) -> Derivation:
        """One derivation of the caller's grammar under the stage law (the forced law's generator)."""
        return self.law.draw(rng)

    @property
    def drawer(self) -> Drawer:
        """This stage's draw through the drawing layer's facade (`draw.Drawer`): the same draws, `law`
        the forced law."""
        return Drawer(self.law.base, self.law)

    def __repr__(self) -> str:
        rng = ", ".join(f"{'|'.join(k) if len(k) < 4 else k[0] + '|…'}: {L}+{w}" for k, (L, w) in self.ranges.items()
                        if (L, w) != (0, 1))
        return (f"<LapsStage {self.index}: counts {self.first}..{self.last}, ranges {{{rng}}}"
                f"{', switch on' if self.switch else ''}, rep ≤ {self.reading.upper:.4g}, "
                f"coll ≤ {self.collision_reading.upper:.4g}, {self.expected_nodes:.4g} nodes/draw"
                f"{' (cost mode)' if self.met is None else '' if self.met else ' (budget not met)'}"
                f"{', held' if self.held else ''}>")


class Laps:
    """`Laps(source, budget=0.01, base=None, clock=None, charge=None, node_cap=None, step_cap=64,
    head_cap=4096, walk_cap=2**24)` (V.D24).

    `source` is a `Grammar` (priced at `base`, at `charge` if given) or a `PricedGrammar` (its law is the base). A
    bare `Grammar` with no `base` is priced at `DiversityBase()` (the package's rule for Laps);
    `UnitBase()` and the others are available by name. `budget` is `δ`; `budget=None` is the COST MODE, which needs `node_cap`: each
    stage takes the eligible step (a positive fall within the node cap, no pace rule) of greatest fall per node until
    none is eligible or the step cap, fixes the setting of least head-exact reading read, and reports that reading as
    its certified repeat fraction, re-read at the stage's final head (`Stage.met` is `None`). `node_cap` bounds the expected
    nodes per draw of every stage (default none): a step past it is not taken, and since the search starts from the base
    law, a cap below that law's own expected size is refused; `step_cap` the steps of one stage's search; `head_cap` the derivations of one head walk and
    `walk_cap` its work (count-vector entries recomputed). Stages are computed once and kept.
    """

    def __init__(self, source: Any, budget: float | None = 0.01, base: Base | None = None, clock: Clock | None = None,
                 charge: Any = None, node_cap: float | None = None, step_cap: int = STEP_CAP,
                 head_cap: int = HEAD_CAP, walk_cap: int = WALK_WORK):
        if budget is None and node_cap is None:
            raise InvalidArgument("give a repeat budget or a node cap: budget=None selects the cost mode, which needs "
                                  "node_cap (the expected nodes per draw it may pay)")
        self.budget = None if budget is None else repeat_budget(budget)
        self.node_cap = None if node_cap is None else real_number(node_cap, "node_cap", finite=False)
        if node_cap is not None and not self.node_cap > 0:
            raise InvalidArgument(f"node_cap is a positive number of expected nodes per draw, got {self.node_cap}")
        self.step_cap = whole_number(step_cap, "step_cap")
        self.head_cap = whole_number(head_cap, "head_cap", least=1)
        self.walk_cap = whole_number(walk_cap, "walk_cap", least=1)
        self.base = base_pricing(source, base, charge, default=DiversityBase())
        self.grammar = self.base.grammar
        self.clock = stage_clock(clock)
        self.law0 = ForcedLaw.base_law(self.base)
        if self.node_cap is not None and (nodes := self.law0.expected_size()) > self.node_cap:
            raise InvalidArgument(f"node_cap={self.node_cap:.6g} is below the {nodes:.6g} expected nodes per draw of the law "
                                  "the search starts from, so its stages could not keep to it: raise node_cap, or start "
                                  "from a law of smaller derivations (with_expected_size on a pricing gives one)")
        sk = self.law0.sk
        self._sk = sk
        names = self.grammar.rules
        self.components = tuple(i for i in range(len(sk.cyclic)) if sk.reachable[i])  # reachable, condensation order
        self.component_names = {i: tuple(names[R] for R in sk.comps[sk.cyclic[i]].rules) for i in range(len(sk.cyclic))}
        self._stages: list[Stage] = []
        self._note: str | None = None

    @property
    def reaches_a_cyclic_component(self) -> bool:
        """Whether a cyclic component is reachable from the start (else every stage is the base, V.D25)."""
        return bool(self.components)

    @property
    def note(self) -> str:
        """On a grammar without a reachable cyclic component: the derivation count and the Enumeration Sweep (V.D25)."""
        if self._note is None:
            if self.reaches_a_cyclic_component:
                self._note = ""
            else:
                self._note = (f"no cyclic component is reachable from the start: the grammar has "
                              f"{Total(self.grammar)} derivations; "
                              f"every stage draws the base law; the Enumeration Sweep lists them without repeats")
        return self._note

    # -- the caller's surface -------------------------------------------------------------------

    def stage(self, count: int) -> Stage:
        """The stage containing draw `count` (computed once per stage)."""
        j = self.clock.stage_of(draw_count(count))
        while len(self._stages) <= j:
            self._stages.append(self._compute(len(self._stages)))
        return self._stages[j]

    def draw(self, count: int, seed: Any = None) -> Derivation:
        """Draw `count` of the run; with an int seed a function of `(seed, count)` alone (V.D26)."""
        count = draw_count(count)
        return self.stage(count).draw(count_generator(run_seed(seed), count))

    def draws(self, seed: Any = None, start: int = 1) -> Iterator[tuple[int, Derivation]]:
        """Endless `(count, derivation)` pairs from `start`."""
        if seed is None:
            seed = int(np.random.default_rng().integers(2**62))
        count = draw_count(start)
        while True:
            yield count, self.draw(count, seed)
            count += 1

    # -- one stage ------------------------------------------------------------------------------

    def _compute(self, j: int) -> Stage:
        t0 = time.perf_counter()
        clock = self.clock
        N, own = clock.end(j), clock.draws(j)
        history = tuple((st.law, st.draws) for st in self._stages[:j])
        previous = self._stages[j - 1] if j else None
        measure = HeadExactMeasure(N, own, history)
        fixed = measure.fixed_upper  # the history-only pairs: no step at this stage moves them
        state = dict(head=previous.head if previous else None, walks=0, complete=True, seconds=0.0)

        def stop_test(law: ForcedLaw) -> Reading:
            """Walk `H_{1/N}(law)`, unite it into the cumulative head, read the head-exact measure there."""
            t1 = time.perf_counter()
            walk = heavy_head_forced(law, 1.0 / N, self.head_cap, self.walk_cap)
            state["head"] = unite(state["head"], walk, law)
            state["walks"] += 1
            state["complete"] = state["complete"] and walk.complete
            got = measure.reading(law, state["head"])
            state["seconds"] += time.perf_counter() - t1
            return got

        current = previous.law if previous else self.law0
        nodes = current.expected_size()
        read: list[tuple[ForcedLaw, Reading, float]] = []
        steps = candidates = skipped = capped = 0
        path: list[str] = []
        met = held = False
        cost_mode = self.budget is None
        while True:
            reading = stop_test(current)
            read.append((current, reading, nodes))
            if not cost_mode and reading.upper <= self.budget:
                met = True
                break
            if not self.reaches_a_cyclic_component:
                break  # V.D25: nothing to force; the reading is reported
            if steps >= self.step_cap:
                held = not cost_mode
                break
            here = reading.collision_upper
            if cost_mode:
                need = 0.0  # no gap to pace: the node cap and a positive fall alone
            else:
                gap = here - fixed - max(self.budget - fixed, 0.0)  # the part of ℛ̄_c a step can move, over the budget
                need = gap / (self.step_cap - steps) if gap > 0 else 0.0
            best = None
            for order, (name, cand) in enumerate(self._candidates(current)):
                try:
                    c_nodes = cand.expected_size()
                    if self.node_cap is not None and c_nodes > self.node_cap:
                        capped += 1
                        continue
                    c_read = measure.collision(cand)
                except SolveFailed:
                    skipped += 1
                    continue
                candidates += 1
                fall, cost = here - c_read.upper, c_nodes - nodes
                if not (fall > 0 and fall >= need):
                    continue
                key = (1, fall, -order) if cost <= 0 else (0, fall / cost, -order)
                if best is None or key > best[0]:
                    best = (key, name, cand, c_nodes)
            if best is None:
                held = not cost_mode
                break
            _, name, current, nodes = best
            path.append(name)
            steps += 1
        law, reading, nodes = read[-1]
        if held or (cost_mode and len(read) > 1):
            law, _, nodes = min(read, key=lambda x: x[1].upper)  # the first of least ℛ̄ among those read
            reading = measure.reading(law, state["head"])  # re-read at the stage's final head
        head = state["head"]
        ranges = {self.component_names[i]: law.range_of(i) for i in self.components}
        return Stage(index=j, first=clock.first(j), last=N, draws=own, law=law, ranges=ranges,
                     switch=law.labelled_start, reading=reading, collision_reading=measure.collision(law),
                     expected_nodes=float(nodes),
                     met=None if cost_mode else bool(met and reading.upper <= self.budget), held=held,
                     seconds=time.perf_counter() - t0, steps=steps, path=tuple(path),
                     readings=tuple(r for _, r, _ in read), walks=state["walks"], candidates=candidates,
                     skipped=skipped, capped=capped, head_size=len(head), head_complete=state["complete"],
                     head_mass=reading.head_mass, head_seconds=state["seconds"], note=self.note, head=head)

    def _candidates(self, law: ForcedLaw) -> Iterator[tuple[str, ForcedLaw]]:
        """The candidate steps in the fixed order: per reachable component `L + d` (`d = 1, 2, 4, …`, at most
        `max(w, 2)`, smaller first) then `w`, the switch last."""
        rg = law.ranges
        for i in self.components:
            name = self.component_names[i][0]
            d = 1
            while d <= max(rg.w[i], 2) and rg.can_deepen(i, d):  # 1, 2, 4, … up to the width (1 and 2 always)
                yield f"L+{d}:{name}", law.with_setting(rg.deeper(i, d), law.switch)
                d *= 2
            if rg.can_widen(i):
                yield f"w:{name}", law.with_setting(rg.wider(i), law.switch)
        if not law.switch and not self._sk.start_cyclic:
            yield "switch", law.with_setting(rg, True)

    def __repr__(self) -> str:
        mode = f"δ={self.budget}" if self.budget is not None else f"cost mode, node cap {self.node_cap}"
        return (f"<Laps {mode} on {len(self.grammar.rules)} rules, "
                f"{len(self.components)} reachable cyclic component{'' if len(self.components) == 1 else 's'}>")
