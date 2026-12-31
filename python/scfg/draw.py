"""DRAW: the drawing layer's one facade, and its one read of a pricing output.

The *drawing layer* produces derivations of the caller's grammar from a pricing output:
it builds no grammar, installs no shares and edits no law. A `Drawer` takes one pricing and, optionally,
one conditioning, and offers
- `draw(rng)` and `draws(n, seed)`: derivations of the caller's grammar;
- `law`: the object the measures read (formulas over the law, never over draws); the reach label's has no
  closed-form measure and is read through `density`;
- `oracle()`: the skeleton written out and priced, for checking only and on request, never used to draw. The door share vector
  is not offered: a theorem's object, never formed for the caller and never taken back in.

**The four drawers.**
- *Plain* (`on=None`): the pricing output itself, node by node (`sample.py`). The draw law is the
  pricing's own law; its share vector is the pricing's shares.
- *The ramp's stage draw* (`on=` a `sweep.family.Member`, the stage's size-class law): the base's rows
  given the subtree's class below a start row equal to the member's class law, walked top-down over the
  per-rule class tables (`sweep/topdown.py`); the counter skeleton is never built.
- *Laps* (`on=` a `sweep.laps.Ranges`, a pair `(Ranges, switch)` or a `ForcedLaw`): the forced law,
  each exit rule with a positive count drawn from its stay row (the caller's row restricted to the stays and
  renormalised), the labels by their uniform transitions (`sweep/laps/forced.py`). It is not a
  conditional of the base.
- *Rejection* (`on=` a `structure.Automaton`): the base drawn until the automaton accepts (VII.29), the
  conditional law given acceptance without a product skeleton.
- *Conditions on the words* (`on=` a `structure.YieldAutomaton`, VII.D29, VII.53): the caller's law given that
  the token automaton accepts the ordered yield — for a sentence, the posterior over its parses — drawn
  top-down over the yield tables (`structure/yield_automaton.py`: the state masses over the live effects
  and the suffix tables of each body), exactly, no product built; its cost `−ln P(accepted)` (for a
  sentence the surprisal `−ln P_m(𝐰)`) is `law.divergence()`, its door share vector CONSTRAIN's `Law()`
  shares on the product (VII.46(c)); a condition on the words composed with another automaton is their
  `ProductAutomaton`, drawn by rejection.

**Three more drawers (VII.D27, VII.48).**
- *The reach label* (`on=Reach(target, budget)`, or `Drawer(p).reach(target, budget)`): labels `pending k`
  and `done`, the start `pending K` (`done` at `K = 0` or when the start is the target). At a pending
  node whose rule is not the target, the caller's row restricted to the productions with a child from
  which the target is reachable (I.D2), renormalised; one such child, uniform among them, carries
  `pending (k − 1)` (`done` at `k = 1`), the others `done`; at the target and at `done`, the caller's row.
  `K = 0` is the plain draw. It is not a conditional of the caller's law (W-VII.48). Its door share vector
  is VII.48(a)'s, not formed here (`NotFormed`).
- *The windows* (`on=Window(kind, a, b, …)`, or `Drawer(p).window(kind, a, b, …)`): the caller's law
  given the production counter of a chosen production, capped, in `[a, b]`, or given the height in
  `[a, b]` (`structure.ProductionCounter`, `structure.HeightWindow`): drawn top-down over the fold
  tables (`structure/automaton_draw.py`, the default) or by rejection (`method="rejection"`); or given the size
  in `[a, b]`, drawn top-down over the class tables as the quota law at the base's masses of those sizes; its door
  share vector is CONSTRAIN's `Law()` shares on the product, as for rejection (VII.48(b), VII.46(c)); its
  cost `−ln P(window)` is `law.divergence()` (VII.47).
- *The quota law* (`on=Quota(q)`, or `Drawer(p).quota(q)`): the ramp's stage draw over the class tables
  (`sweep/topdown.py`) at the start law `q` on the size classes `1, …, 𝒥` (`𝒥 = len(q)`, the last class
  saturated): size law `q` exactly, the base's odds within each class (VII.48(c), VII.46(a) at the class
  factor `q_k / P_𝒜(s, k)`); its door share vector the stage draw's, copy by copy.
  `stratified(N, q)` is `N` independent draws from it (VII.D27).

**More operations (VII.D28, VII.49–VII.51) and the package's readings.**
- *Coverage* (`on=Cover(rules)`, or `Drawer(p).coverage(rules)`): the caller's law given that the rule
  occurs (every rule of a set): the coverage automaton (`structure.Coverage`, two states per rule, the
  product for a set) through the automaton drawers, top-down over the fold tables or by rejection; its
  cost `−ln P(occurs)` is `law.divergence()` (VII.49(b)). It is not the reach-label law (VII.49(c)).
- *The regular mixture* (`on=Mixture(automaton, factor)`, or `Drawer(p).mixture(automaton, factor)`):
  the start law `π(q) ∝ w(q) P_𝒜(s, q)` over the automaton's accepting states, the conditional rows
  below: for a fold automaton the fold tables' draw at a weighted start (the default), or by rejection
  for any automaton (`method="rejection"`: a base draw evaluating to `q` kept with probability
  `w(q)/max w`; the state masses of a non-fold automaton read on CONSTRAIN's product,
  `structure.automaton_draw.StateMasses`); the stage law, the quota law and the conditional law are its
  instances (VII.50(c)).
  Weights may be zero on some accepting states (the quota law at `q_k = 0`).
- *The window at the caller's own odds* (`Drawer.window_own_odds(grammar, probs, a, b, cap=None)`, VII.52): a
  draw given the caller's table (recast then import is the path that asks for a grammar): the
  caller's own table restricted to the node sizes `[a, b]`, draws and their densities against the table —
  nothing installed, the drawer's pricing not offered, no other drawer derived from it. Internally `size_tilted.recast`, the exact import of its rows, and the regular mixture
  by the node counter at the factor `w(k) = x^{−k}` on the window's classes, `x` the recast's size tilt
  (`own_odds_window`): the same draw law at every `x` below the radius of convergence; at `a = b` the
  conditional law given the size.
- *The density reading* `density(τ)` / `log_density(τ)` on every drawer: `Q(τ)/P(τ)` (VII.51(a)) — the fibre
  sum over the labellings for the reach label, `ForcedLaw.log_mass` for Laps, the class ratio for the stage
  and quota laws, `1/P(A)` on `A` for a conditional, `w(q)/Σ w P_𝒜` for a mixture; `importance(f, draws)` the
  mean of `f(τ) P(τ)/Q(τ)` (VII.51(b)).
- *Readings only*: `complement()` (rejection keeping the rejected; `structure.Complement`), `draw(...,
  labelled=True)` (a `Labelled(derivation, labels)`), `paired(other)` (common random numbers: two drawers
  on one random stream per pair) and `antithetic()` (the second reads `1 − u`; `Antithetic`). Each draw
  of a pair reads one pricing output; only the coupling is new.

**The finite-machine weighting (VII.D31, VII.56).** *The machine* (`on=` a `structure.Weighting` built by one of
its instances, or `Drawer(p).machine(weighting)`): the forgotten image `P·W/Z` of a finite-machine weighting,
drawn top-down over the trim part of its product table (`structure/weighting.py`: the start state by the start
law `α(q)·Z_q(s)/Z`, then each copy's transition by the named law's row) — nothing installed, the door share
vector never formed. Refused at `Z = 0` (VII.56(b)'s refusal), at `Z = ∞`, and when the size-weighted total is
not certified finite (witness C). Only the weightings the program offers are drawn (the instances: CONSTRAIN,
coverage, the counter at a class factor, the quota law, the regular mixture, the window at the caller's odds,
the reach label, the decorated skeleton, the annotation, the size tilt; VII.56(c)); a caller's own weighting is
a reading and is refused here (VII.56(d)). `log_density(τ) = ln W(τ) − ln Z` (VII.56(c)).
`own_odds_window(..., event=automaton)` is the window at the caller's odds given any constraint automaton's
event (VII.52(c)): the machine of the event's product with the node counter.

**The labelled-copy door.** Each conditioned law is a *draw law* (VII.D26): the caller's law lifted to a rooted
labelled copy of the grammar (labels: size classes, counts and bits, automaton states), a weight table
on the labelled copy and a start law, drawn and then forgotten
(`PricedGrammars.LabeledCopy.drawLaw`). The labelled-copy door (VII.45, the book's theorem `PricedGrammars.Book.ChapterVII.door_liveRows`;
`PricedGrammars.LabeledCopy.door_liveRows`, module
`PricedGrammars.StructureChange.LabeledCopyDoor`) states that the table's named law on the live
part is a proper, strictly positive, subcritical pricing of the labelled copy at exactly one share
vector, its *door share vector*: a theorem's object, never formed to draw. The stage law, the forced
law and the conditional given acceptance are its instances (VII.46, the book's theorems `PricedGrammars.Book.ChapterVII.stage_drawLaw_theory`, `PricedGrammars.Book.ChapterVII.forced_drawLaw_theory`,
`PricedGrammars.Book.ChapterVII.treeAutomaton_conditional_drawLaw_theory`; `PricedGrammars.Skeleton.stage_drawLaw_theory`,
`PricedGrammars.Laps.DecoratedSkeleton.forced_drawLaw_theory`,
`PricedGrammars.Skeleton.TreeAutomaton.conditional_drawLaw_theory`).
No public method returns it: nothing could take it back in. A private reader, `_door_share_vector()`, serves
to check the theorem's object against the oracle where the package can form it: the plain pricing's
shares; the stage draw's per copy, lazily (`_StageDoorShares`: the start row's, and a visited copy's through
`ClassTables.visit`; V.30(c), the book's theorem `PricedGrammars.Book.ChapterV.counterLaw_safe_existsUnique_chart`); the conditional share vector `m_𝒜` of VII.25(d) for
rejection (CONSTRAIN's `Law()` on the product). For Laps no shipped function forms it (V.37(a), the book's theorem
`PricedGrammars.Book.ChapterV.chart_installedShares_eq_maskedRows_unique`): the reader raises `NotFormed` naming the theorem.

**The one read.** `pricing_rows(pricing)` is how every drawer, and every reader that takes logarithms
of a pricing output, reads it: `.log` (the logarithms the pricing keeps, digits below the smallest double
included), `.array` (the float view) and `.cumulative()` (each rule's productions and cumulative row,
checked to sum to one within `ROW_TOLERANCE`), cached per pricing. `count_generator(seed, count)` is the
one seed rule of the two run-level generators (the sweep and Laps: a draw is a function of `(seed,
count)`).

## Implements
VII.D26 (the draw law), VII.45, VII.46 (the labelled-copy door and
its three instances) as the documentation of what each drawer's law is; VII.29 (rejection); VII.D27 and VII.48
(the reach label, the windows, the quota law and the quota draw); VII.D28, VII.49 (coverage), VII.50
(the regular mixture), VII.51 (the density reading and the importance estimate); VII.52(a), (b) (the window
at the caller's own odds), VII.52(c), (d) (a window given an automaton's event); VII.53(b) (the conditional law
given a condition on the words, drawn top-down); VII.56(b), (c) (the machine: the image of a finite-machine
weighting, its density, its instances).

## Scope
The facade wraps; it changes no drawer. `Sweep`, `Laps`, `PricedGrammar.sample`, `Stage.draw` and
`rejection_sampler` keep their signatures and their draws. A stage drawer built from a `Member` alone
builds its class tables and, on request, its own skeleton to check by; one taken from a `Stage` (`Stage.drawer`)
shares the stage's. `oracle()` is for checking only: the skeleton written out, priced at the door share vector
(the plain pricing itself; the counter skeleton; CONSTRAIN's product at `Law()`); Laps' decorated
skeleton is never written out here.
"""

from __future__ import annotations

import math
import weakref
from typing import Any

import numpy as np

from .chart import ROW_TOLERANCE
from .derivation import Derivation, assemble, positions_in
from .draw_conditioning import (
    MAX_MEMORY,
    WINDOW_KINDS,
    WINDOW_METHODS,
    ConditionalLaw,
    Cover,
    Mixture,
    MixtureLaw,
    OwnOddsLaw,
    Quota,
    Reach,
    ReachLaw,
    Window,
    memory_limit,
    quota_member,
    require_fold_room,
    size_window_member,
)
from .draw_readings import Antithetic, Labelled, Pairs
from .errors import InvalidArgument, NotFormed, Refused, SolveFailed, WrongType
from .maps import float_array, refuse_nan
from .size_tilted import recast

__all__ = [
    # the one read (this module)
    "PricingRows", "count_generator", "log_probability", "pricing_rows",
    # the drawer and its tables (this module)
    "Drawer", "ReachTables", "own_odds_window",
    # the conditionings (`draw_conditioning`)
    "ConditionalLaw", "Cover", "Mixture", "MixtureLaw", "OwnOddsLaw", "Quota", "Reach", "ReachLaw",
    "WINDOW_KINDS", "WINDOW_METHODS", "Window", "quota_member",
    # the readings (`draw_readings`)
    "Antithetic", "Labelled", "Pairs",
]

LAPS_DOOR = (
    "the door share vector of Laps' forced law is V.37(a)'s: a theorem's object; no shipped function forms it "
    "(it would need the decorated skeleton's solved charges at every label of the setting)"
)
REACH_DOOR = (
    "the door share vector of the reach-label law is VII.48(a)'s (the reach rows meet the hypotheses of the "
    "labelled-copy door, VII.45): a theorem's object; no shipped function forms it"
)
REACH_ORACLE = "the reach label's labelled copy is never written out: read `density` and `log_density`"
LAPS_ORACLE = (
    "the decorated skeleton of Laps is never written out: read `density` "
    "and `log_density`"
)


class _NotHandedBack(Refused, AttributeError):
    """A property a drawer does not offer: a `Refused`, and an `AttributeError` so that `hasattr` answers False."""


# -- the one read of a pricing output ----------------------------------------------------------------


class PricingRows:
    """A pricing output as the drawing layer reads it: `.log`, `.array`, `.cumulative()`."""

    def __init__(self, pricing: Any):
        P = pricing.probabilities
        log = getattr(P, "log", None)
        array = np.asarray(getattr(P, "array", P), dtype=float)
        if log is None:
            with np.errstate(divide="ignore"):
                log = np.log(array)
        self.grammar = pricing.grammar
        self.log = np.asarray(log, dtype=float)
        self.array = array
        self._cumulative: list[tuple[np.ndarray, np.ndarray]] | None = None

    def cumulative(self) -> list[tuple[np.ndarray, np.ndarray]]:
        """Per rule, in rule order: its production positions (ascending) and the cumulative row of the
        float view, checked to sum to one within `ROW_TOLERANCE` (`SolveFailed` otherwise)."""
        if self._cumulative is None:
            g = self.grammar
            rows = []
            order = np.argsort(g.prod_rule, kind="stable")  # each rule's productions, ascending, in one pass
            for name, prods in zip(g.rules, np.split(order, np.cumsum(g.n)[:-1])):
                cumulative = np.cumsum(self.array[prods])
                if abs(cumulative[-1] - 1) > ROW_TOLERANCE:
                    raise SolveFailed(f"the row of rule {name!r} sums to {cumulative[-1]!r}, not one")
                rows.append((prods, cumulative))
            self._cumulative = rows
        return self._cumulative


_ROWS: "weakref.WeakKeyDictionary[Any, PricingRows]" = weakref.WeakKeyDictionary()


def pricing_rows(pricing: Any) -> PricingRows:
    """The one read of `pricing`'s output (a `PricedGrammar`), cached while the pricing lives."""
    try:
        return _ROWS[pricing]
    except (KeyError, TypeError):
        pass
    rows = PricingRows(pricing)
    try:
        _ROWS[pricing] = rows
    except TypeError:  # not weak-referenceable: no cache
        pass
    return rows


def count_generator(seed: Any, count: int) -> np.random.Generator:
    """The generator of draw `count` of a run: a Generator is used as is (statelessness then rests
    with its holder), None draws fresh entropy, an int seed gives `default_rng([seed, count])`, so a
    draw is a function of `(seed, count)` alone."""
    if isinstance(seed, np.random.Generator):
        return seed
    if seed is None:
        return np.random.default_rng()
    if isinstance(seed, (int, np.integer)) and not isinstance(seed, (bool, np.bool_)):
        if seed < 0:
            raise InvalidArgument(f"seed must be an int of at least 0, got {seed}")
        return np.random.default_rng([int(seed), int(count)])
    raise WrongType(f"seed must be an int, None or a numpy Generator, not {type(seed).__name__}")


# -- the drawers' tables and the facade ------------------------------------------------------------


class ReachTables:
    """The reach label's rows (VII.D27), read once: the caller's rows, and at each rule from which the
    target is reachable (not the target) the reach row with each production's eligible references."""

    def __init__(self, pricing: Any, target: str, budget: int):
        from .sample import whole_number

        g = pricing.grammar
        if not isinstance(target, str):
            raise WrongType(f"the reach label's target is a rule name, not {type(target).__name__}")
        self.grammar, self.budget = g, whole_number(budget, "budget")
        self.target = g.rule_index(target)
        self.children = [[g.rule_positions[s] for s in p.refs] for p in g.productions]
        parents: list[list[int]] = [[] for _ in g.rules]
        for p, kids in enumerate(self.children):
            for S in kids:
                parents[S].append(int(g.prod_rule[p]))
        reaches = np.zeros(len(g.rules), dtype=bool)  # the target ∈ Reach(R) (I.D2: R itself included)
        reaches[self.target] = True
        stack = [self.target]
        while stack:
            for R in parents[stack.pop()]:
                if not reaches[R]:
                    reaches[R] = True
                    stack.append(R)
        if not reaches[g.start_index]:
            raise InvalidArgument(f"the reach label's target {target!r} is not reachable from the start")
        self.eligible = [[j for j, S in enumerate(kids) if reaches[S]] for kids in self.children]
        rows = pricing_rows(pricing)  # the drawing layer's one read of the pricing output
        self.plain = rows.cumulative()
        self.reach: list[tuple[np.ndarray, np.ndarray] | None] = []
        self.log_row = np.full(len(g.rules), np.nan)  # ln Σ_{p kept} P(p|R): the reach row's mass under P
        for R, (prods, _) in enumerate(self.plain):
            if not reaches[R] or self.target == R:
                self.reach.append(None)
                continue
            kept = np.array([p for p in prods if self.eligible[p]], dtype=np.int64)
            top = np.max(rows.log[kept])
            w = np.exp(rows.log[kept] - top)  # P's row restricted, renormalised
            self.log_row[R] = top + np.log(w.sum())
            self.reach.append((kept, np.cumsum(w) / w.sum()))

    def draw(self, rng: np.random.Generator, labels: list | None = None) -> Derivation:
        """One draw of the reach-label law; with a list `labels`, each node's label is appended in preorder
        (`k ≥ 1`: pending `k`; `0`: done)."""
        s = self.grammar.start_index
        sequence: list[int] = []
        stack = [(s, self.budget if s != self.target else 0)]  # (rule, k): k ≥ 1 pending k, 0 done
        while stack:
            R, k = stack.pop()
            if labels is not None:
                labels.append(k)
            pending = k >= 1 and self.target != R
            prods, cumulative = self.reach[R] if pending else self.plain[R]
            i = int(np.searchsorted(cumulative, rng.random(), side="right"))
            p = int(prods[min(i, len(prods) - 1)])
            sequence.append(p)
            labels_ = [0] * len(self.children[p])
            if pending:
                E = self.eligible[p]
                labels_[E[int(rng.integers(len(E)))]] = k - 1  # pending (k − 1); done (0) at k = 1
            stack.extend(reversed(list(zip(self.children[p], labels_))))
        return assemble(self.grammar.productions, sequence)

    def ratio(self, derivation: Derivation) -> float:
        """`P^{R₀,K}(τ) / P(τ)` (`exp` of `log_ratio`)."""
        return float(np.exp(self.log_ratio(derivation)))

    def log_ratio(self, derivation: Derivation) -> float:
        """`ln (P^{R₀,K}(τ) / P(τ))` (VII.51(a)), `-inf` where the reach-label law has no such derivation:
        the fibre sum over the labellings of `τ`, node by node. At a node
        labelled done, or at the target, the ratio of its subtree is one; at a node pending `k` of a rule
        `R` other than the target, expanded by `p`, it is `0` when `p` is off the reach row and otherwise
        `(1 / (P(reach row of R) |E_p|)) Σ_{j ∈ E_p} ratio(child j at pending k − 1)` (the other children done)."""
        g, K = self.grammar, self.budget
        nodes = list(derivation.nodes())
        value: dict[int, np.ndarray] = {}
        for node in reversed(nodes):  # children first
            R = g.rule_positions[node.rule]
            p = g.production_positions[node.production.key]
            r = np.zeros(K + 1)  # the logarithms, by the pending count
            if self.target != R:
                E = self.eligible[p]
                r[1:] = (np.logaddexp.reduce([value[id(node.children[j])][:-1] for j in E])
                         - math.log(len(E)) - self.log_row[R]) if E else -np.inf
            value[id(node)] = r
        s = g.start_index
        return float(value[id(derivation)][self.budget if s != self.target else 0])


class _StageDoorShares:
    """For checking V.30(c) only: the stage draw's door share vector, read lazily copy by copy
    (the book's theorem `PricedGrammars.Book.ChapterV.counterLaw_safe_existsUnique_chart`). Not on the public surface: nothing takes it back
    in.

    The vector lives on the counter skeleton, whose rows have up to `𝒥^r` copies; it is never formed
    whole. `start()` reads the fresh start's row (`ClassTables.start_row`); `at(rule, k, production,
    kvec)` the share of one copy and `visit(...)` its whole record (`ClassTables.visit`)."""

    def __init__(self, tables: Any, member: Any):
        self.tables, self.member = tables, member

    def start(self) -> tuple[np.ndarray, np.ndarray]:
        """`(classes, shares)` of the fresh start's row."""
        ks, _, _, shares = self.tables.start_row(self.member)
        return ks, shares

    def visit(self, rule: Any, k: int, production: int, kvec: tuple[int, ...]) -> Any:
        R = self.tables.grammar.rule_index(rule) if isinstance(rule, str) else int(rule)
        return self.tables.visit(R, k, production, tuple(kvec))

    def at(self, rule: Any, k: int, production: int, kvec: tuple[int, ...]) -> float:
        return self.visit(rule, k, production, kvec).m


class Drawer:
    """`Drawer(pricing, on=None, tables=None, max_draws=10**7, max_memory=4 GiB)`: draws of `pricing`'s grammar (see
    the module).

    `on` is the conditioning: None (the pricing output), a sweep `Member` (the ramp's stage draw; `tables`
    may hand over the frontier's `ClassTables`), a Laps setting (`Ranges`, `(Ranges, switch)` or a
    `ForcedLaw` of this pricing), an `Automaton` (rejection, at most `max_draws` base draws each), a
    `Reach`, a `Window` or a `Quota` (VII.D27; `tables` may hand over the quota's `ClassTables`), a `Cover`
    or a `Mixture` (VII.D28), a `YieldAutomaton` (a condition on the words, VII.53: drawn top-down, exactly), or
    a `structure.Weighting` the program offers (VII.56: the machine's image, drawn top-down over its trim part).
    A drawer has one condition: a method that would add another to it is refused, with the ways to state both.
    `max_memory` (bytes; None: no limit) is what the tables of a condition may take by their estimate: past it the
    drawer is refused with the numbers before they are built.
    `kind` names which: "plain", "stage", "laps", "rejection", "reach", "window", "quota", "coverage", "mixture",
    "words" or "machine"."""

    def __init__(self, pricing: Any, on: Any = None, tables: Any = None, max_draws: int = 10**7,
                 _oracle: Any = None, max_memory: float | None = MAX_MEMORY):
        from .priced import PricedGrammar, priced_of
        from .structure.automaton import Automaton
        from .structure.automaton_draw import FoldTables
        from .structure.weighting import Weighting
        from .structure.yield_automaton import YieldAutomaton, YieldTables
        from .sweep.family import Member
        from .sweep.laps.forced import ForcedLaw, Ranges

        pricing = priced_of(pricing)  # a record that carries a pricing draws from it
        if not isinstance(pricing, PricedGrammar):
            raise WrongType(f"a Drawer draws from a PricedGrammar, not {type(pricing).__name__}")
        max_memory = memory_limit(max_memory)
        self._pricing, self.on, self.max_draws, self.max_memory = pricing, on, max_draws, max_memory
        self._oracle_fn = _oracle
        self._door: Any = None
        if on is None:
            self.kind = "plain"
        elif isinstance(on, Member):
            self.kind = "stage"
            self.tables = tables if tables is not None else _class_tables(pricing, on.classes.frontier, max_memory)
            self.member = on
        elif isinstance(on, Quota):
            self.kind = "quota"
            frontier = len(on.vector())
            self.tables = tables if tables is not None else _class_tables(pricing, frontier, max_memory)
            self.member = quota_member(self.tables, on)
        elif isinstance(on, Reach):
            self.kind = "reach"
            self.reach_tables = ReachTables(pricing, on.target, on.budget)
        elif isinstance(on, Window) and on.kind == "size":
            self.kind = "window"
            self.automaton = on.automaton()
            self.tables = _class_tables(pricing, self.automaton.hi + 1, max_memory)
            self.member = size_window_member(self.tables, self.automaton.lo, self.automaton.hi)
        elif isinstance(on, (Window, Cover)):
            self.kind = "window" if isinstance(on, Window) else "coverage"
            self.automaton = on.automaton()
            if isinstance(on, Cover):
                for name in self.automaton.rules:
                    pricing.grammar.rule_index(name)  # UnknownName for a rule the grammar lacks
            require_fold_room(pricing.grammar, self.automaton, max_memory)
            self.fold = FoldTables(pricing, self.automaton)  # the state masses: read by both methods' refusal
            if self.fold.log_acceptance() == -np.inf:
                what = "meets the window (VII.48(b))" if self.kind == "window" else "uses the rule(s) (VII.49(a))"
                raise Refused(f"{self.automaton!r}: no derivation of the grammar {what}")
        elif isinstance(on, Mixture):
            from .structure.automaton import FoldAutomaton
            from .structure.automaton_draw import StateMasses

            self.kind = "mixture"
            self.automaton = on.automaton
            # the state masses: the fold tables (both methods), or CONSTRAIN's product for any other automaton
            # (by rejection only; `Mixture` refuses a non-fold automaton top-down)
            if isinstance(self.automaton, FoldAutomaton):
                require_fold_room(pricing.grammar, self.automaton, max_memory)
            self.fold = (FoldTables(pricing, self.automaton) if isinstance(self.automaton, FoldAutomaton)
                         else StateMasses(pricing, self.automaton))
            self.factor, self.log_factor = on.vector(), on.log_vector()
            if not np.any(self.log_factor + self.fold.log_beta[pricing.grammar.start_index] > -np.inf):
                raise Refused(f"{self.automaton!r}: no derivation is accepted at a positive weight")
        elif isinstance(on, (Ranges, ForcedLaw, tuple)):
            self.kind = "laps"
            if isinstance(on, ForcedLaw):
                if on.base is not pricing:
                    raise InvalidArgument("the forced law is of another pricing than the drawer's")
                self.forced = on
            elif isinstance(on, Ranges):
                self.forced = ForcedLaw(pricing, on)
            else:
                ranges, switch = on
                self.forced = ForcedLaw(pricing, ranges, switch)
        elif isinstance(on, YieldAutomaton):
            self.kind = "words"
            self.automaton = on
            self.yield_tables = YieldTables(pricing, on)
            self.yield_tables.start_law()  # Refused when no derivation has an accepted yield (VII.53(b))
        elif isinstance(on, Automaton):
            self.kind = "rejection"
            self.automaton = on
        elif isinstance(on, Weighting):
            self.kind = "machine"
            if not on.offered:
                raise Refused(f"{on.name}: a weighting the program does not offer is a reading, not a draw law "
                              "(VII.56(d): the program offers its draw laws one by one; a weighting such as the "
                              "ratio of two pricings would splice one into the other): build it by one of "
                              "Weighting's instances, or read its product")
            self.weighting = on
            self.machine = on.product(pricing, max_memory=max_memory)
            self.machine.require_image()  # Z = 0 the refusal; Z = ∞; the size-weighted total certified finite
        else:
            raise WrongType(f"a conditioning is None, a Member, a Laps setting, an Automaton, a Reach, a Window, "
                            f"a Quota, a Cover, a Mixture or a Weighting, not {type(on).__name__}")

    @property
    def pricing(self) -> Any:
        """The pricing whose output this drawer reads. Not offered by the window at the caller's own odds
        (`window_own_odds`): its pricing is formed internally and never handed back."""
        return self._pricing

    def __repr__(self) -> str:
        return f"<Drawer {self.kind} on {self._pricing.grammar!r}>"

    # -- drawing --------------------------------------------------------------------------------------

    @property
    def _of_sizes(self) -> bool:
        """Whether this is a size window, read off the class tables."""
        return self.kind == "window" and self.on.kind == "size"

    @property
    def _by_rejection(self) -> bool:
        return self.kind == "rejection" or (self.kind in ("window", "coverage", "mixture")
                                            and self.on.method == "rejection")

    def draw(self, rng: np.random.Generator, labelled: bool = False) -> Any:
        """One derivation of the caller's grammar under the drawer's law. With `labelled=True`, a
        `Labelled(derivation, labels)`: the labels of its nodes on the rooted labelled copy, in preorder
        (the reach label's `k` / `0` for done, the size class, the automaton state, Laps' labels), from the
        same random numbers as the unlabelled draw. The plain drawer has no labels (`InvalidArgument`).
        `rng` is a numpy Generator, or a seed for a fresh one."""
        from .sample import generator

        rng = generator(rng)
        if labelled and self.kind == "plain":
            raise InvalidArgument("the plain drawer draws the pricing output itself: it has no labelled copy")
        labels: list | None = [] if labelled else None
        if self.kind == "plain":
            from .sample import sample

            return sample(self._pricing, seed=rng)
        if self.kind in ("stage", "quota") or (self._of_sizes and self.on.method == "topdown"):
            d = self.tables.draw(self.member, rng)
            if labelled:  # the size classes, a function of the derivation (the counter's states)
                from .structure.automaton import NodeCounter

                labels = list(_states(NodeCounter(self.tables.frontier), d))
        elif self.kind == "laps":
            d = self.forced.draw(rng, labels)
        elif self.kind == "reach":
            d = self.reach_tables.draw(rng, labels)
        elif self.kind == "mixture" and self.on.method == "topdown" and self.on.log_factor is not None:
            from .structure.state_masses import choose

            # the state by the start law, read in logarithms, then a derivation that evaluates to that state
            q = choose(self.log_factor + self.fold.log_beta[self._pricing.grammar.start_index], rng)
            d = self.fold.draw(rng, np.arange(len(self.log_factor)) == q, labels)
        elif self.kind in ("window", "coverage", "mixture") and self.on.method == "topdown":
            d = self.fold.draw(rng, self.factor if self.kind == "mixture" else None, labels)
        elif self.kind == "words":
            d = self.yield_tables.draw(rng, labels)
        elif self.kind == "machine":
            d = self.machine.draw(rng, labels)
        else:
            d = self._rejection(rng)()
            if labelled:
                labels = list(_states(self.automaton, d))
        d = self._hand_back(d)
        return Labelled(d, labels) if labelled else d

    def _hand_back(self, derivation: Derivation) -> Derivation:
        """A derivation of the pricing's grammar as one of the caller's: the same one, but for `_OwnOddsWindow`."""
        return derivation

    def _on(self, conditioning: Any) -> "Drawer":
        """Another drawer of this drawer's pricing, under `conditioning` alone: so only of a plain drawer."""
        if self.on is not None:
            raise Refused(
                f"this drawer already draws under a condition ({self.kind}), and a drawer has one: a second would replace "
                "it. Given two events, draw from Drawer(pricing, ProductAutomaton(first, second)), by rejection, or from "
                "pricing.constrain(first, shares=Law()).priced.constrain(second, shares=Law()) (names of scfg.structure). "
                "For any other condition on top of an event, c = pricing.constrain(first, shares=Law()) and Drawer(c): its "
                "draws are of the constrained grammar, and c.record.product.forget(draw) reads one as a derivation of yours")
        return Drawer(self._pricing, conditioning, max_draws=self.max_draws, max_memory=self.max_memory)

    def draws(self, n: int, seed: Any = None, labelled: bool = False) -> tuple[Any, ...]:
        """`n` draws from one generator (`seed`: a non-negative int, None or a Generator; `sample.generator`);
        `labelled` as for `draw`."""
        from .sample import generator, sample, whole_number

        count = whole_number(n, "n")
        if self.kind == "plain" and not labelled:
            return sample(self._pricing, count, seed=seed)
        rng = generator(seed)
        if self._by_rejection:
            one = self._rejection(rng)
            out = tuple(one() for _ in range(count))
            if labelled:
                return tuple(Labelled(self._hand_back(d), _states(self.automaton, d)) for d in out)
            return tuple(self._hand_back(d) for d in out)
        return tuple(self.draw(rng, labelled) for _ in range(count))

    def _rejection(self, rng: np.random.Generator):
        from .structure.constrain import rejection_sampler

        if self.kind == "mixture":
            return self._mixture_rejection(rng)
        one = rejection_sampler(self._pricing, self.automaton, seed=rng, max_draws=self.max_draws)
        return lambda: one().derivation

    def _mixture_rejection(self, rng: np.random.Generator):
        """The regular mixture by rejection: a base draw `τ` evaluating to `q` is kept with probability
        `w(q) / max w`, so the kept law is `∝ w(q) P(τ)` (VII.50(b))."""
        from .sample import sample
        from .structure.automaton import run

        index = {q: i for i, q in enumerate(self.fold.states)}
        with np.errstate(under="ignore"):
            keep = np.exp(self.log_factor - self.log_factor.max())

        def one() -> Derivation:
            for _ in range(self.max_draws):
                d = sample(self._pricing, seed=rng)
                if rng.random() < keep[index[run(self.automaton, d)]]:
                    return d
            raise Refused(f"the regular mixture by rejection: nothing kept in {self.max_draws} draws")

        return one

    def stratified(self, N: int, q: Any, seed: Any = None) -> tuple[Derivation, ...]:
        """A quota draw (VII.D27): `N` independent draws from the quota law at the quotas `q` (a
        sequence over the size classes `1, …, 𝒥`, or a `Quota`) of this drawer's pricing."""
        return self.quota(q).draws(N, seed)

    # -- the three drawers of VII.D27, on this drawer's pricing ---------------------------------------

    def reach(self, target: str, budget: int) -> "Drawer":
        """The reach-label drawer of this pricing at `target` and `budget` (`Reach`)."""
        return self._on(Reach(target, budget))

    def window(self, kind: str, a: int, b: int, production: Any = None, cap: int | None = None,
               method: str = "topdown") -> "Drawer":
        """The window drawer of this pricing: `kind` "count" (of `production`, capped at `cap`), "height" or
        "size" (nodes, not tokens; a number of tokens is a condition on the words, `TokenAutomaton.token_window`), the
        window `[a, b]` (`Window`)."""
        return self._on(Window(kind, a, b, production, cap, method))

    def quota(self, q: Any) -> "Drawer":
        """The quota drawer of this pricing at the quotas `q` (`Quota`, or its sequence)."""
        return self._on(q if isinstance(q, Quota) else Quota(q))

    # -- the operations of VII.D28 and the package's readings -----------------------------------------

    def machine(self, weighting: Any) -> "Drawer":
        """The machine drawer of this pricing (VII.56(b)): the image `P·W/Z` of the finite-machine weighting
        `weighting` (a `structure.Weighting` built by one of its instances), drawn top-down over the trim part."""
        return self._on(weighting)

    def coverage(self, rules: Any, method: str = "topdown") -> "Drawer":
        """The coverage drawer of this pricing (VII.49): the caller's law given that the rule `rules` (a
        name) occurs, or every rule of `rules` (a sequence of names); cost `law.divergence()` =
        `−ln P(occurs)`. Refused when no derivation uses the rule(s) (`Cover`)."""
        return self._on(Cover(rules, method))

    def mixture(self, automaton: Any, factor: Any, method: str = "topdown") -> "Drawer":
        """The regular mixture of this pricing by `automaton` at `factor` (VII.50; `Mixture`): the start law
        `∝ w(q) P_𝒜(s, q)` over the accepting states, the conditional rows below; top-down for a fold
        automaton, by rejection (`method="rejection"`) for any automaton."""
        return self._on(Mixture(automaton, factor, method))

    @staticmethod
    def window_own_odds(grammar: Any, probs: Any, a: int, b: int, cap: int | None = None, reading: str = "law",
                        target: float | None = None, method: str = "topdown", event: Any = None,
                        max_memory: float | None = MAX_MEMORY) -> "Drawer":
        """The window at the caller's own odds (VII.52): a Drawer of the law proportional to the caller's table
        `probs` (read as `reading` says, I.D16) on the derivations of `grammar` of node size in `[a, b]`, zero
        elsewhere. Sizes count derivation nodes (production applications), not tokens. The interface selects
        the path: a draw given the caller's table asks for the window, hands back draws and installs
        nothing; recast then import asks for a grammar.

        Draws are derivations of `grammar`, whatever the table masks. `density`, `importance` and `law` read the
        law against the caller's table, never against the tilted pricing: `density(τ) = 1/P(window)` on the
        window, `P` the table's law (a table read as "weights" is no law: the densities are refused).

        Internally: `recast` (the rows of the table's size-tilted reading at `target`, by default I.38(d)'s),
        the exact import of those rows, then the regular mixture by the node counter `NodeCounter(cap)` (`cap`
        defaults to `b + 1`, so the window's classes are exact sizes; `1 ≤ a ≤ b < cap`) at the factor
        `w(k) = x^{−k}` on the window's classes (`own_odds_window`): the factor undoes the tilt class by class,
        so the law is the same at every `x` below the radius of convergence, whatever `target` (VII.52(a)); at
        `a = b` it is the conditional law given the size (VII.52(b)). A draw law through the labelled-copy door.
        The drawer does not offer its pricing (`pricing` raises), and no other drawer of it (`window`, `reach`,
        … are refused: name an event here, or recast and import). Refused when the window holds no derivation of
        positive weight, or when nothing finishes. With `event` (any constraint automaton of `grammar`), the law
        proportional to the caller's table on the derivations of size in `[a, b]` that the automaton accepts
        (VII.52(c)): the machine of the event's product with the node counter (`own_odds_window`). Given an event the
        drawer offers no `law` (nor its pricing): asking for it raises a `Refused` that is also an
        `AttributeError`, and `log_density` of any draw is `−ln P(window and event)` (not for weights, which are no law).

        The cost: building the window convolves size classes, about `b²` a production, and a draw of `n` nodes
        reads up to `b` pairs of sizes at each of its nodes, so a draw as long as a wide window costs about `b²`: a
        window of some hundreds of nodes is comfortable, one of many thousands is not. With an event the tables list
        every choice of a size and an attained state of the event for each reference of a production: some tens of nodes
        with an event of a dozen states. Past `max_memory` bytes by their estimate (None: no limit) they are refused,
        with the numbers, before they are built."""
        return _OwnOddsWindow(grammar, probs, a, b, cap, reading, target, method, event, max_memory)

    def complement(self) -> "Drawer":
        """The complement reading (a Python reading): the caller's law given that this drawer's automaton REJECTS,
        drawn by rejection keeping the rejected (`structure.Complement`); for a rejection, window or
        coverage drawer."""
        if self.kind not in ("rejection", "window", "coverage", "words"):
            raise InvalidArgument(f"the complement reads a conditional law given acceptance, not a {self.kind} drawer")
        from .structure.automaton import Complement

        return Drawer(self._pricing, Complement(self.automaton), max_draws=self.max_draws, max_memory=self.max_memory)

    def paired(self, other: Any) -> Pairs:
        """Common-random-number pairs (a Python reading): this drawer and `other` (a `Drawer`, or a pricing drawn under
        this drawer's conditioning when that conditioning reads no tables of this pricing: plain, rejection,
        a reach label, a window, coverage, a quota, a mixture) read one random stream per pair. Each draw
        reads one pricing output; the marginals are the two draw laws."""
        if not isinstance(other, Drawer):
            if self.kind in ("stage", "laps"):
                raise InvalidArgument(f"a {self.kind} drawer's conditioning is tied to its pricing: pair with a Drawer")
            other = Drawer(other, self.on, max_draws=self.max_draws, max_memory=self.max_memory)
        return Pairs(self, other)

    def antithetic(self) -> Pairs:
        """Antithetic pairs (a Python reading): this drawer twice, the second reading the antithetic reflection of the
        first's random numbers (`Antithetic`); both marginals are this drawer's law."""
        return Pairs(self, self, antithetic=True)

    # -- the density reading (VII.D28, VII.51) --------------------------------------------------------

    def log_density(self, derivation: Derivation) -> float:
        """`ln(Q(τ) / P(τ))`, `Q` the drawer's law and `P` the pricing's (VII.D28's density reading;
        VII.51(a)); `-inf` off `Q`'s support. Per kind: plain `0`; the stage and the quota law
        `ln(q_c / p_c)` at the size class `c` (the member's `log_ratio`); Laps `ForcedLaw.log_mass(τ) − ln P(τ)`
        (the sum over the decorations); the reach label the fibre sum over its labellings
        (`ReachTables.ratio`); a conditional given acceptance (rejection, a window, coverage, a complement)
        `−ln P(A)` on `A`; a regular mixture `ln w(q) − ln Σ_{q′} w(q′) P_𝒜(s, q′)` at the state `q` of `τ`; the
        machine `ln W(τ) − ln Z`, the run weight summed over the runs (VII.56(c),
        `PricedGrammars.Book.ChapterVII.weightingDrawLaw_drawDensity_eq`). Refused (`InvalidArgument`) for a
        derivation of another grammar, or not from the start."""
        g = self._pricing.grammar
        positions_in(g, derivation)
        _from_start(g, derivation)
        if self.kind == "plain":
            return 0.0
        if self.kind == "machine":
            return self.weighting.log_run_weight(derivation) - self.machine.log_normaliser()
        if self.kind in ("stage", "quota"):
            return float(self.member.log_ratio(np.array([derivation.size]))[0])
        if self.kind == "laps":
            return float(self.forced.log_mass(derivation)) - log_probability(self._pricing, derivation)
        if self.kind == "reach":
            return self.reach_tables.log_ratio(derivation)
        from .structure.automaton import run

        q = run(self.automaton, derivation)
        if self.kind == "mixture":
            return float(self.log_factor[self.fold.states.index(q)]) - self.law.log_normaliser()
        if not self.automaton.accepts(q):
            return -np.inf
        return -self._log_acceptance()

    def density(self, derivation: Derivation) -> float:
        """`Q(τ) / P(τ)` (`exp` of `log_density`)."""
        return float(np.exp(self.log_density(derivation)))

    def _log_acceptance(self) -> float:
        if getattr(self, "_log_p_accept", None) is None:
            self._log_p_accept = (min(self.member.log_Z, 0.0) if self._of_sizes
                                  else self.fold.log_acceptance() if self.kind in ("window", "coverage")
                                  else self.yield_tables.log_acceptance() if self.kind == "words"
                                  else self.law.log_acceptance_probability())
        return self._log_p_accept

    def importance_weights(self, draws: Any) -> np.ndarray:
        """`P(τ_i) / Q(τ_i)` per draw (the inverse density)."""
        return np.exp(-np.array([self.log_density(d) for d in draws], dtype=float))

    def importance(self, f: Any, draws: Any) -> float:
        """The importance estimate of `𝔼_P f` from draws of this drawer's law: the mean of
        `f(τ_i) P(τ_i) / Q(τ_i)` (VII.D28). Unbiased for every `f ≥ 0` (or bounded) with `Q > 0` wherever
        `P f ≠ 0` (VII.51(b)); at a conditional law given `A`, `P/Q = P(A)` on `A` (VII.51(c))."""
        draws = tuple(draws)
        if not draws:
            raise InvalidArgument("the importance estimate reads at least one draw")
        values = np.array([float(f(d)) for d in draws])
        refuse_nan(values, "the statistic of the importance estimate, by draw")
        return float(np.mean(values * self.importance_weights(draws)))

    # -- what the measures read -----------------------------------------------------------------------

    @property
    def law(self) -> Any:
        """The law the measures read: the pricing (plain), the stage's or the quota's `Member` (with
        `tables`, the frontier's class tables; the quota's divergence from the base is its
        `relative_entropy`, VII.48(c)), the `ForcedLaw` (Laps), a `ConditionalLaw` (rejection, a window), a
        `ReachLaw` (the reach label: no closed-form divergence from the base; it is read through `density`), a
        `MixtureLaw` (a regular mixture), the `WeightingProduct` (the machine:
        its total, start law, trim part and size-weighted total); coverage and a complement read a
        `ConditionalLaw`."""
        if self.kind == "plain":
            return self._pricing
        if self.kind in ("stage", "quota"):
            return self.member
        if self.kind == "laps":
            return self.forced
        if self.kind == "reach":
            return ReachLaw(self._pricing, self.on.target, self.on.budget)
        if self.kind == "machine":
            return self.machine
        if self.kind == "mixture":
            return MixtureLaw(self._pricing, self.automaton, self.fold, self.factor, log_factor=self.log_factor)
        read = self.kind in ("window", "coverage", "words")  # off tables the drawer holds; no product is formed
        return ConditionalLaw(self._pricing, self.automaton, _log_accept=self._log_acceptance() if read else None)

    # -- on request only ------------------------------------------------------------------------------

    def _door_share_vector(self) -> Any:
        """For checking against `oracle()` only: the door share vector of the drawer's law (VII.45),
        a theorem's object; nothing draws through it and no entry takes it back in.

        Plain: the pricing's shares. Stage and quota: a `_StageDoorShares`, read copy by copy. Rejection
        and a window: the conditional share vector `m_𝒜` on CONSTRAIN's product (VII.25(d);
        `oracle()[0].shares`). Laps: `NotFormed` (V.37(a), the book's theorem
        `PricedGrammars.Book.ChapterV.chart_installedShares_eq_maskedRows_unique`). The reach
        label: `NotFormed` (VII.48(a)). The machine: the trim part's (VII.56(b), the book's
        theorem `PricedGrammars.Book.ChapterVII.finiteMachineWeighting_door_theory`), read off the named law's rows by the chart in `oracle()`."""
        if self.kind == "plain":
            return self._pricing.shares
        if self.kind in ("stage", "quota"):
            return _StageDoorShares(self.tables, self.member)
        if self.kind == "laps":
            raise NotFormed(LAPS_DOOR)
        if self.kind == "reach":
            raise NotFormed(REACH_DOOR)
        return self.oracle()[0].shares

    def oracle(self) -> tuple[Any, Any]:
        """For checking only: `(priced, product)`, the skeleton written out and priced at the door share vector
        and its maps back (`product.forget`; None for the plain pricing, which is its own). Never used to
        draw. Laps and the reach label: `NotFormed`. The machine: its trim part priced at the door
        share vector (`product.oracle`) and the `WeightingProduct`."""
        if self._door is not None:
            return self._door
        if self.kind == "plain":
            self._door = (self._pricing, None)
        elif self.kind == "laps":
            raise NotFormed(LAPS_ORACLE)
        elif self.kind == "reach":
            raise NotFormed(REACH_ORACLE)
        elif self.kind == "machine":
            self._door = (self.machine.oracle(), self.machine)
        elif self.kind in ("rejection", "window", "coverage", "mixture", "words"):
            from .structure import Law
            from .structure.constrain import Constrain

            change = Constrain(self.automaton).apply(self._pricing, Law())
            self._door = (change.priced, change.record.product)
            if self.kind == "mixture":
                self._door = (_mixture_start(change.priced, change.record.product, self.law.start_law()),
                              change.record.product)
        elif self._oracle_fn is not None:
            self._door = self._oracle_fn()
        else:
            from .sweep.counter import SkeletonCache

            member, frontier = self.member, self.member.classes.frontier
            cache = SkeletonCache(self._pricing, self.tables.size_tables, 1_000_000, 4 * 2**30)
            priced = cache.pricing(0, frontier, member.positive_classes, member)
            self._door = (priced, cache.skeleton(frontier, member.positive_classes).product)
        return self._door


class _OwnOddsWindow(Drawer):
    """The drawer of `Drawer.window_own_odds` (VII.52): the caller's `grammar` and table `ω` outside, the exact
    import of the table's size-tilted reading inside. What it hands back is in the caller's terms: the draws
    apply the caller's productions (the pricing is on the table's support, whose productions are renumbered), an
    `event` reads the caller's productions, and the densities and `law` are read against `ω`. The pricing, and
    every drawer built on it, are refused."""

    def __init__(self, grammar: Any, probs: Any, a: Any, b: Any, cap: Any, reading: str, target: Any, method: str,
                 event: Any, max_memory: float | None):
        from .chart import _table
        from .priced import import_probabilities
        from .size_tilted import live_support

        a, b, _ = _window_sizes(a, b, cap)  # read before the solve
        rows, report = recast(grammar, probs, target=target, reading=reading)
        pricing = import_probabilities(grammar, rows)
        self.grammar, self._sizes, self._event, self._reading = grammar, range(a, b + 1), event, reading
        self._x, self._omega = report.x, _table(grammar, probs, reading)
        self._kept = live_support(grammar, rows.array).kept
        self._whole = len(self._kept) == len(grammar.productions)
        from .structure.automaton import Automaton
        from .structure.weighting_machine import OnSupport

        if isinstance(event, Automaton):
            event._check_names(grammar)
            if not self._whole:
                event = OnSupport(event, [grammar.productions[k] for k in self._kept], pricing.grammar)
        super().__init__(pricing, _own_odds(a, b, cap, method, report.x, event), max_memory=max_memory)

    @property
    def pricing(self) -> Any:
        raise _NotHandedBack("the window at the caller's own odds hands back draws only: its pricing is formed "
                             "internally and not handed back (to install a grammar: recast, then import)")

    def __repr__(self) -> str:
        return f"<Drawer window at the caller's own odds on {self.grammar!r}>"

    def _on(self, conditioning: Any) -> Drawer:
        raise Refused("the window at the caller's own odds derives no other drawer: it would draw from the tilted "
                      "pricing formed inside, not from the caller's table. Name an event= in window_own_odds, or recast "
                      "and import the table and draw from that pricing")

    def paired(self, other: Any) -> Pairs:
        if not isinstance(other, Drawer):
            raise Refused("the window at the caller's own odds is tied to its table: pair it with a Drawer")
        return super().paired(other)

    def _hand_back(self, derivation: Derivation) -> Derivation:
        if self._whole:
            return derivation
        return assemble(self.grammar.productions,
                        [int(self._kept[k]) for k in positions_in(self._pricing.grammar, derivation)])

    def _log_total(self) -> float:
        """`ln Z^x`: the total weight of the derivations under the table tilted at `x` (I.38(a))."""
        from .size_tilted import live_support, solution

        support = live_support(self.grammar, self._omega)
        return float(solution(support, self._x).log[support.grammar.start_index])

    def _log_window_mass(self) -> float:
        """`ln Σ ω(τ)` over the window (and the event): `ln Σ_k x^{−k} P^x(k)`, with `ω(τ) = P^x(τ) Z^x x^{−|τ|}`."""
        if getattr(self, "_log_mass", None) is None:
            normaliser = (self.machine.log_normaliser() if self.kind == "machine"
                          else MixtureLaw(None, self.automaton, self.fold, self.factor,
                                          log_factor=self.log_factor).log_normaliser())
            self._log_mass = normaliser + self._log_total()
        return self._log_mass

    def log_density(self, derivation: Derivation) -> float:
        """`ln(Q(τ)/P(τ)) = −ln P(window)` on the window (and the event), `P` the law of the caller's table;
        `-inf` elsewhere (VII.51(a)). Refused for a table read as "weights", which is no law."""
        if self._reading == "weights":
            raise Refused("a table read as 'weights' is no probability law, so the window has no density against it: "
                          "recast and import the table, and read the density on that pricing")
        from .structure.automaton import run

        positions = positions_in(self.grammar, derivation)
        _from_start(self.grammar, derivation)
        inside = (len(positions) in self._sizes and np.isin(positions, self._kept).all()
                  and (self._event is None or self._event.accepts(run(self._event, derivation))))
        return -self._log_window_mass() if inside else -np.inf

    @property
    def law(self) -> Any:
        """The window's `OwnOddsLaw`: its size law and the masses of the caller's table. Not offered given an event,
        whose law is the machine's product and carries the pricing."""
        if self.kind == "machine":
            raise _NotHandedBack("the window at the caller's own odds offers no `law` given an event: its product reads "
                                 "a pricing formed internally, not handed back" + (
                                     "" if self._reading == "weights" else ". `log_density` of any draw is "
                                     "-ln P(window and event) under your table, the divergence from it"))
        return OwnOddsLaw(None, self.automaton, self.fold, self.factor, math.log(self._x), self._log_total(),
                          self._log_window_mass(), self._reading != "weights", log_factor=self.log_factor)

    def oracle(self) -> tuple[Any, Any]:
        """Not offered: the materialised skeleton carries the pricing formed inside."""
        return self.pricing, None


def own_odds_window(pricing: Any, a: int, b: int, cap: int | None = None, method: str = "topdown",
                    x: float = 1.0, event: Any = None, max_memory: float | None = MAX_MEMORY) -> Drawer:
    """The regular mixture of `pricing` by `NodeCounter(cap)` (default `b + 1`) at the factor `w(k) = x^{−k}` on
    the classes `a..b` (VII.52(a)): with `pricing` the exact import of a table's size-tilted reading at `x`
    (`size_tilted.recast`), the table's own odds on the window. `Drawer.window_own_odds` is the caller's entry
    from a table.

    With `event` (any `structure.Automaton`, not only a fold automaton) the window given the event
    (VII.52(c), (d); `PricedGrammars.Book.ChapterVII.regularMixture_prod_windowedNodeCounter_theory`,
    `PricedGrammars.Book.ChapterVII.regularMixture_prod_windowedNodeCounter_run`): the machine of the event's product with the node counter,
    accepting where the event accepts, at the same factor (`structure.Weighting.of_window`), drawn top-down over
    the per-state tables of its trim part, within `max_memory` bytes; `method` must then be "topdown"."""
    return Drawer(pricing, _own_odds(a, b, cap, method, x, event), max_memory=max_memory)


def _window_sizes(a: Any, b: Any, cap: Any) -> tuple[int, int, int]:
    """`(a, b, 𝒥)`, whole numbers with `1 ≤ a ≤ b < 𝒥` (`cap`; `b + 1` when None)."""
    from .sample import whole_number

    a, b = whole_number(a, "a"), whole_number(b, "b")
    frontier = b + 1 if cap is None else whole_number(cap, "cap")
    if not 1 <= a <= b < frontier:
        raise InvalidArgument(f"a window of node sizes is 1 <= a <= b < cap, got a = {a}, b = {b}, cap = {frontier}")
    return a, b, frontier


def _own_odds(a: Any, b: Any, cap: Any, method: str, x: float, event: Any) -> Any:
    """The conditioning of `own_odds_window`: the regular mixture, or the machine given an `event`."""
    from .structure.automaton import NodeCounter

    a, b, frontier = _window_sizes(a, b, cap)
    tilt = float_array(x, "the window's tilt")
    if tilt.ndim or not (np.isfinite(tilt) and tilt > 0):
        raise InvalidArgument(f"the window's tilt is a number x > 0, got {x!r}")
    x = float(tilt)
    if event is not None:
        from .structure.weighting import Weighting

        if method != "topdown":
            raise InvalidArgument("a window given an event is drawn top-down by the machine (method='topdown')")
        return Weighting.of_window(frontier, a, b, x=x, event=event)
    return Mixture(NodeCounter(frontier), method=method, log_factor={k: -k * math.log(x) for k in range(a, b + 1)})


def _class_tables(pricing: Any, frontier: int, max_memory: float | None) -> Any:
    """The class tables of `pricing` at `frontier` (`sweep/topdown.py`), size tables from horizon two."""
    from .counting import SizeTables
    from .sweep.topdown import ClassTables

    return ClassTables(pricing, SizeTables.of(pricing, horizon=2), frontier, max_memory=max_memory)


def log_probability(pricing: Any, derivation: Derivation) -> float:
    """`ln P(τ)`: the sum of the pricing output's logarithms over the nodes (read through `pricing_rows`).
    Refused (`InvalidArgument`) when `derivation` is of another grammar."""
    from .priced import pricing_of

    pricing = pricing_of(pricing, "log_probability")
    log = pricing_rows(pricing).log
    return float(sum(log[k] for k in positions_in(pricing.grammar, derivation)))


def _from_start(grammar: Any, derivation: Derivation) -> None:
    if derivation.rule != grammar.start:
        raise InvalidArgument(f"a draw is a derivation from the start {grammar.start!r}; this one is from "
                              f"{derivation.rule!r}")


def _states(automaton: Any, derivation: Derivation) -> tuple:
    """The automaton's state at every node of `derivation`, in preorder (its labels on the state copies)."""
    nodes = list(derivation.nodes())
    state: dict[int, Any] = {}
    for node in reversed(nodes):  # children before parents
        state[id(node)] = automaton.step(node.production, tuple(state[id(c)] for c in node.children))
    return tuple(state[id(n)] for n in nodes)


def _mixture_start(priced: Any, product: Any, start_law: dict) -> Any:
    """The oracle of a regular mixture: CONSTRAIN's product at `Law()` with its fresh start row read as the
    start law `π` and the pricing re-read off by the chart (IMPORT on the product grammar): its
    shares are the mixture's door share vector (VII.50(a)). Refused (`NotFormed`) when a state of
    the product's start row has weight zero (the chart reads strictly positive rows)."""
    g = priced.grammar
    probs = np.array(pricing_rows(priced).array, dtype=float)
    for r in g.rule(g.start):
        pi = float(start_law[product.start_state[r.key]])
        if not pi > 0:
            raise NotFormed("the mixture's oracle reads a start law positive on every accepting state")
        probs[g.production_positions[r.key]] = pi
    return g.import_probabilities(probs, charge=priced.charge)
