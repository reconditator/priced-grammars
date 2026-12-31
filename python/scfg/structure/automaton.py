"""The `Automaton` interface: a deterministic bottom-up automaton over productions; the node counter.

An automaton reads a derivation bottom-up: at a node expanded by production `p` whose children
carry states `(k_1, …, k_r)` (one per reference, in body order), it moves to `step(p, (k_1, …, k_r))`;
a leaf production (no references) reads the empty tuple. A derivation is accepted when its root's
state is accepting. CONSTRAIN (`constrain.py`) takes any automaton; `automaton_product.py` builds the product skeleton.

The sweep's automaton is the *node counter* `𝒜_𝒥` (V.D16): states `{1, …, 𝒥}`, transition
`min(1 + Σ_i k_i, 𝒥)`, every state accepting — a node's state is its derivation's size, saturated
at the frontier `𝒥`; the state `𝒥` is the *saturated class* (size `≥ 𝒥`).

Two more for the structure changes: `HeightAutomaton(K)` (VII.39's `𝒜_K`: the bottom-up height,
one saturated state above, accepting heights `≤ K`) and `SizeWindow(lo, hi)` (the size saturated at `hi + 1`,
accepting `lo ≤ |τ| ≤ hi`). `run(automaton, derivation)` reads a derivation's root state.

The two windows of VII.D27 (the drawing layer's window drawer, `draw.Window`): `ProductionCounter(p₀, 𝒥,
a, b)`, the number of occurrences of the production `p₀` in the subtree capped at `𝒥` (`δ(p, c) :=
min(𝒥, [p = p₀] + Σ_i c_i)`, states `0, …, 𝒥`, accepting `{a, …, b}`), and `HeightWindow(a, b)`, the
height automaton of VII.26 at the bound `b` accepting the heights `a, …, b`. Both are *fold automata*
(`FoldAutomaton`): the transition reads the child states through an associative fold with a unit
(the capped sum; the capped maximum) and then the production, which is what the top-down window
drawer's split tables read (`automaton_draw.py`). The node counter is a fold automaton too (the capped sum
of the children's sizes, then one), and so is VII.D28's coverage automaton `Coverage(rules)`: per rule a
yes/no bit "the rule occurs in the subtree" (the fold is the OR; a set of rules is the product of the
one-rule automata, the bits side by side), accepting when every bit is yes. `Complement(a)` is `a` with
its accepting set complemented (the drawing layer's complement reading, drawn by rejection).

Constraints compose (VII.D25, VII.44, G49). `ProductAutomaton(a, b)` is the product automaton `𝒜 × ℬ`:
states the pairs, the transition the pair of transitions (a tuple of pairs on the references read as
a pair of tuples), accepting `F_𝒜 × F_ℬ` (Lean `PricedGrammars.Skeleton.TreeAutomaton.prod`;
`PricedGrammars.Skeleton.TreeAutomaton.evalState_prod`,
`PricedGrammars.Skeleton.TreeAutomaton.isAcceptedBy_prod_iff`). `read_on(b, constrained)` is
`ℬ^𝒜`, the automaton `ℬ` of `G` read on the constrained grammar `G_𝒜` of a CONSTRAIN result: at a copy
`(p, c)` it takes `ℬ`'s transition at the source production `p` on the states carried from the copy's
references (the references of a copy are those of `p`, in body order), and at a fresh start production
`s_𝒜 → ⟨(s, q)⟩` it returns its child's state (Lean
`PricedGrammars.Skeleton.TreeAutomaton.readOn`;
`PricedGrammars.Skeleton.TreeAutomaton.evalState_readOn`,
`PricedGrammars.Skeleton.TreeAutomaton.isAcceptedBy_readOn_iff`). CONSTRAIN by `read_on(b, c)`
on `G_𝒜` is the iterated constraint; VII.44(c) states that it is CONSTRAIN by `ProductAutomaton(a, b)` on `G`
up to the renaming `((R, q), q′) ↦ (R, (q, q′))` below the fresh roots, with one more fresh layer
(`Constrain` reads `ℬ` this way by itself when it is applied to the `Change` of a constraint).

*Determinisation* (VII.D10, VII.59, VII.53, determinisation). `subset_automaton(states, transitions, accepting)`
is the subset construction of a nondeterministic bottom-up automaton over productions — `transitions(p,
(q_1, …, q_r))` the set of states a node of `p` may take when its children take `q_1, …, q_r` — as a
constraint automaton: its states are the sets of states, a node's the set of states from which the
nondeterministic automaton has a run on its subtree, accepting the sets meeting `accepting`. It accepts
exactly the derivations on which some accepting state carries a run, so every regular set of derivations
is checked by a deterministic automaton. Its declared states are every subset of `states` (`2^|Q|`), or,
given `grammar=`, the subsets the grammar's derivations attain (the least fixed point from the leaves).

## Implements
V.D16 (the node counter), VII.D10 / VII.39 (the height automaton), VII.D27 (the production counter and the
height window), VII.D28 (the coverage automaton), VII.D10 (the size window), VII.D25 (the product automaton, an automaton read on a
constrained grammar), VII.44(a) (acceptance under both), ARCHITECTURE §4a `Automaton`.

## Scope
States are any hashable values; `label(state)` names them in the product's rule names. The height
automaton's saturated state is the string `"saturated"`. Every automaton DECLARES its finite state set `𝒬`
(`states`, abstract: VII.D10's `𝒜 = (𝒬, δ_𝒜, F_𝒜)`); CONSTRAIN's keep rule reads `|𝒬|` and refuses an
automaton whose declared set is missing or misses a state `step` returns.
"""

from __future__ import annotations

import abc
import itertools
import math
from collections.abc import Callable, Collection, Hashable, Iterator, Sequence
from dataclasses import dataclass
from typing import Any, NamedTuple

import numpy as np

from .._frozen import set_frozen
from ..errors import InvalidArgument, UnknownName
from ..grammar import Production


class Automaton(abc.ABC):
    """A deterministic bottom-up automaton over productions (ARCHITECTURE §4a): `states`, `step`,
    `accepts` (and optionally `label`).

    `states` is the declared finite state set `𝒬` (VII.D10), required: CONSTRAIN's keep rule hands
    each replica of a production with `r` references `1/|𝒬|^r` of its share (VII.D5, VII.D20).
    """

    @property
    @abc.abstractmethod
    def states(self) -> Collection[Hashable]:
        """`𝒬`: every state `step` can return, a finite collection (a tuple, a range, a frozenset)."""

    @abc.abstractmethod
    def step(self, production: Production, child_states: Sequence[Hashable]) -> Hashable:
        """The state at a node expanded by `production` whose children carry `child_states`."""

    @abc.abstractmethod
    def accepts(self, state: Hashable) -> bool:
        """Whether a derivation whose root carries `state` is accepted."""

    def label(self, state: Hashable) -> str:
        """How the state is written in the product's rule names (`R#label`). Two states may share a label: the
        second copy's name is then primed, and `Product.rule_state` tells which state a rule carries."""
        return str(state)

    # -- what the package's own automata say besides (a caller's automaton needs neither) ---------------

    def _check_names(self, grammar: Any) -> None:
        """Refuse a grammar that lacks a rule or a production the automaton names; by default it names none."""
        return None

    def _fold(self, production: Production) -> "Fold | None":
        """`step` at `production` read one child at a time, where it can be; None: only from the whole tuple."""
        return None

    def _accepts_nothing(self) -> str:
        """Why a grammar is refused none of whose derivations the automaton accepts."""
        return "no derivation is accepted (no accepting state is attainable from the start)"


class Fold(NamedTuple):
    """`step` at one production as a fold: from `unit`, `joins[i] = (j, join)` takes in the state of the child at
    reference `j` by `join(value, state)`, and `finish(value)` is the state at the node."""

    unit: Hashable
    joins: Sequence[tuple[int, Callable[[Hashable, Hashable], Hashable]]]
    finish: Callable[[Hashable], Hashable]


def _in_order(production: Production, join: Callable[[Hashable, Hashable], Hashable]) -> list:
    """`joins` that take every child in by the same `join`, in the order of the references."""
    return [(j, join) for j in range(len(production.refs))]


def attained_states(grammar: Any, automaton: Automaton,
                    room: Callable[[int, int], None] | None = None) -> dict[str, list[Hashable]]:
    """Per rule of `grammar`, the states its derivations evaluate to, in the order they are found.

    A state is searched for once per tuple of child states, or, for an automaton that folds its children, once per
    child state and value of the children before it, which stays small where the tuples are many. `room(productions,
    rules)` is asked, after the first `SEARCH_AHEAD` transitions, whether a product with the states found so far may
    still be built; it raises to end the search."""
    automaton._check_names(grammar)
    known: dict[str, list[Hashable]] = {R: [] for R in grammar.rules}
    close_under([(p, p.rule, p.refs) for p in grammar.productions], automaton, known, room)
    return known


SEARCH_AHEAD = 100_000  # transitions read before a search compares the size so far with the limits


def close_under(moves: Sequence[tuple[Production, Hashable, Sequence[Hashable]]], automaton: Automaton,
                known: dict[Any, list[Hashable]], room: Callable[[int, int], None] | None = None) -> None:
    """Add to the lists of `known` the states `automaton` reaches from them. A move `(p, R, sources)` takes `p` at child
    states drawn from the lists `known[source]`, one per reference, to a state of the list `known[R]`. Only what is new
    is read again: a tuple, or a value of a fold with a child state, is never taken twice."""
    seen = {key: set(states) for key, states in known.items()}
    folds = [automaton._fold(p) for p, _, _ in moves]
    read: list[list[int] | None] = [None] * len(moves)  # per move, how much of each list it has read
    values: list[list[dict[Hashable, None]]] = [[{} for _ in range(len(sources) + 1)] for _, _, sources in moves]
    work, changed = 0, True
    while changed:
        changed = False
        for m, (p, target, sources) in enumerate(moves):
            lens = [len(known[S]) for S in sources]
            old = read[m]
            if old == lens:
                continue
            read[m] = lens
            fold = folds[m]
            if fold is None:
                before = 0 if old is None else math.prod(old)
                work += math.prod(lens) - before
            else:
                work += sum(max(len(v), 1) * n for v, n in zip(values[m], lens))
            if room is not None and work > SEARCH_AHEAD:
                room(sum(math.prod(len(known[S]) for S in refs) for _, _, refs in moves), sum(map(len, known.values())))
            if fold is None:
                pools = [known[S][:n] for S, n in zip(sources, lens)]
                states = (automaton.step(p, kids) for kids in new_tuples(pools, old))
            else:
                states = map(fold.finish, _new_values(fold, [known[S] for S in sources], old, lens, values[m]))
            for state in states:
                if state not in seen[target]:
                    seen[target].add(state)
                    known[target].append(state)
                    changed = True


def _new_values(fold: Fold, lists: Sequence[Sequence[Hashable]], old: Sequence[int] | None, new: Sequence[int],
                values: list[dict[Hashable, None]]) -> list[Hashable]:
    """The values of `fold` over the whole of `lists[j][:new[j]]` that it did not take over `lists[j][:old[j]]` (None:
    it has taken none). `values[i]` holds the values after `i` joins, and is brought up to date."""
    fresh = [fold.unit] if old is None else []
    values[0].update(dict.fromkeys(fresh))
    for i, (j, join) in enumerate(fold.joins):
        first = 0 if old is None else old[j]
        found = [join(v, k) for v in fresh for k in lists[j][:new[j]]]
        if new[j] > first:
            late = set(fresh)
            found += [join(v, k) for v in values[i] if v not in late for k in lists[j][first:new[j]]]
        fresh = [v for v in dict.fromkeys(found) if v not in values[i + 1]]
        values[i + 1].update(dict.fromkeys(fresh))
    return fresh


def new_tuples(lists: Sequence[Sequence[Any]], old: Sequence[int] | None) -> Iterator[tuple[Any, ...]]:
    """The tuples over `lists` with at least one position `j` beyond the first `old[j]` entries; all when `old` is None."""
    if old is None:
        yield from itertools.product(*lists)
        return
    for j, pool in enumerate(lists):
        yield from itertools.product(*(lists[i][:old[i]] for i in range(j)), pool[old[j]:], *lists[j + 1:])


def _whole(value: Any, what: str, least: int) -> int:
    from ..sample import whole_number  # read when an automaton is built: `sample` stands above this module

    return whole_number(value, what, least)


def _window(automaton: Any, least: int) -> None:
    """The window `[lo, hi]` of `automaton` as ints, refused unless `least <= lo <= hi`."""
    lo, hi = (_whole(v, f"the window's {end}", least) for v, end in ((automaton.lo, "lo"), (automaton.hi, "hi")))
    if lo > hi:
        raise InvalidArgument(f"the window is {least} <= lo <= hi, got [{lo}, {hi}]")
    set_frozen(automaton, lo=lo, hi=hi)


SATURATED = "saturated"


@dataclass(frozen=True)
class HeightAutomaton(Automaton):
    """`𝒜_K` of VII.39: the state is the derivation's height, `1 + max` of the children's (a leaf
    production has height one), one saturated state above `K`; heights `≤ K` are accepted."""

    bound: int

    def __post_init__(self) -> None:
        set_frozen(self, bound=_whole(self.bound, "the height bound", 1))

    def step(self, production: Production, child_states: Sequence[Hashable]) -> Hashable:
        if SATURATED in child_states:
            return SATURATED
        h = 1 + max((int(k) for k in child_states), default=0)
        return h if h <= self.bound else SATURATED

    def _fold(self, production: Production) -> Fold:
        def join(value: Any, state: Any) -> Hashable:
            return SATURATED if SATURATED in (value, state) else max(value, int(state))

        return Fold(0, _in_order(production, join), lambda value: self.step(production, (value,)))

    def accepts(self, state: Hashable) -> bool:
        return state != SATURATED

    @property
    def states(self) -> tuple[Hashable, ...]:
        return tuple(range(1, self.bound + 1)) + (SATURATED,)


@dataclass(frozen=True)
class SizeWindow(Automaton):
    """The derivation's size (node count), saturated at `hi + 1`; sizes in `[lo, hi]` are accepted."""

    lo: int
    hi: int

    def __post_init__(self) -> None:
        _window(self, 1)

    def step(self, production: Production, child_states: Sequence[Hashable]) -> int:
        return min(1 + sum(int(k) for k in child_states), self.hi + 1)

    def _fold(self, production: Production) -> Fold:
        return Fold(0, _in_order(production, lambda value, state: min(value + int(state), self.hi + 1)),
                    lambda value: min(1 + value, self.hi + 1))

    def accepts(self, state: Hashable) -> bool:
        return self.lo <= int(state) <= self.hi

    @property
    def states(self) -> range:
        return range(1, self.hi + 2)


class FoldAutomaton(Automaton):
    """An automaton whose transition folds the child states: `step(p, c) = finish(p, fold(c))` with
    `fold(c) = combine(…combine(combine(unit, c_1), c_2)…, c_r)`, `combine` associative with `unit` its
    unit on the fold values `folds` (a finite collection; every state is a fold value through
    `embed`). The top-down window drawer splits a node's fold value over its references with it."""

    @property
    @abc.abstractmethod
    def folds(self) -> Collection[Hashable]:
        """The finite set of fold values."""

    @property
    @abc.abstractmethod
    def unit(self) -> Hashable:
        """The fold of no child."""

    @abc.abstractmethod
    def combine(self, a: Hashable, b: Hashable) -> Hashable:
        """The fold of two fold values (associative, `unit` its unit)."""

    def embed(self, state: Hashable) -> Hashable:
        """A child state as a fold value (the identity by default)."""
        return state

    @abc.abstractmethod
    def finish(self, production: Production, folded: Hashable) -> Hashable:
        """The state at a node of `production` whose children fold to `folded`."""

    def step(self, production: Production, child_states: Sequence[Hashable]) -> Hashable:
        folded = self.unit
        for k in child_states:
            folded = self.combine(folded, self.embed(k))
        return self.finish(production, folded)

    def _fold(self, production: Production) -> Fold:
        return Fold(self.unit, _in_order(production, lambda value, state: self.combine(value, self.embed(state))),
                    lambda value: self.finish(production, value))


@dataclass(frozen=True)
class NodeCounter(FoldAutomaton):
    """`𝒜_𝒥` (V.D16): the state is the derivation's size, saturated at the frontier `𝒥 ≥ 1`. A fold
    automaton (the children's sizes summed, capped at `𝒥`, then one for the node), so the top-down
    automaton drawer reads it (the regular mixture by the node counter, VII.D28)."""

    frontier: int

    def __post_init__(self) -> None:
        set_frozen(self, frontier=_whole(self.frontier, "the frontier", 1))

    def step(self, production: Production, child_states: Sequence[Hashable]) -> int:
        """`min(1 + Σ_i k_i, 𝒥)`."""
        return min(1 + sum(int(k) for k in child_states), self.frontier)

    def accepts(self, state: Hashable) -> bool:
        return True

    @property
    def states(self) -> range:
        return range(1, self.frontier + 1)

    @property
    def folds(self) -> range:
        return range(self.frontier + 1)

    @property
    def unit(self) -> int:
        return 0

    def combine(self, a: Hashable, b: Hashable) -> int:
        return min(self.frontier, int(a) + int(b))

    def finish(self, production: Production, folded: Hashable) -> int:
        return min(self.frontier, 1 + int(folded))


@dataclass(frozen=True)
class Coverage(FoldAutomaton):
    """VII.D28's coverage automaton of a rule (`rules` a rule name) or the product of the coverage
    automata of a set of rules (`rules` a sequence of names): the state is the tuple of yes/no bits, one
    per rule in the order given, "the rule occurs in the subtree" (`δ(p, c)` sets the bit of `p`'s rule
    and ORs the children's bits); accepting when every bit is yes. A fold automaton (the fold is the
    OR), so the coverage drawer draws it top-down."""

    rules: Any

    def __post_init__(self) -> None:
        try:
            names = (self.rules,) if isinstance(self.rules, str) else tuple(self.rules)
        except TypeError:
            names = ()
        if not names or not all(isinstance(r, str) for r in names) or len(set(names)) != len(names):
            raise InvalidArgument(f"coverage reads one rule name or a set of distinct rule names, not {self.rules!r}")
        set_frozen(self, rules=names)

    @property
    def states(self) -> tuple[tuple[bool, ...], ...]:
        m = len(self.rules)
        return tuple(tuple(bool(i >> j & 1) for j in range(m)) for i in range(2 ** m))

    folds = states

    @property
    def unit(self) -> tuple[bool, ...]:
        return (False,) * len(self.rules)

    def combine(self, a: Hashable, b: Hashable) -> tuple[bool, ...]:
        return tuple(x or y for x, y in zip(a, b))

    def finish(self, production: Production, folded: Hashable) -> tuple[bool, ...]:
        return tuple(x or production.rule == r for x, r in zip(folded, self.rules))

    def accepts(self, state: Hashable) -> bool:
        return all(state)

    def label(self, state: Hashable) -> str:
        return "".join("y" if x else "n" for x in state)

    def _check_names(self, grammar: Any) -> None:
        for name in self.rules:
            grammar.rule_index(name)


@dataclass(frozen=True, eq=False)
class Complement(Automaton):
    """`automaton` with its accepting set complemented: the drawing layer's complement reading
    (rejection keeping the derivations the automaton rejects)."""

    automaton: Automaton

    def step(self, production: Production, child_states: Sequence[Hashable]) -> Hashable:
        return self.automaton.step(production, child_states)

    def accepts(self, state: Hashable) -> bool:
        return not self.automaton.accepts(state)

    def _check_names(self, grammar: Any) -> None:
        self.automaton._check_names(grammar)

    def _fold(self, production: Production) -> Fold | None:
        return self.automaton._fold(production)

    @property
    def states(self) -> Collection[Hashable]:
        return self.automaton.states

    def label(self, state: Hashable) -> str:
        return self.automaton.label(state)


def production_key(production: Any) -> tuple[str, int]:
    """A production named by its key `(rule, index)` or as a `Production`."""
    key = getattr(production, "key", production)
    if not (isinstance(key, tuple) and len(key) == 2 and isinstance(key[0], str)
            and isinstance(key[1], (int, np.integer)) and not isinstance(key[1], bool)):
        raise InvalidArgument(f"a production is a Production or its key (rule, index), not {production!r}")
    return (key[0], int(key[1]))


@dataclass(frozen=True)
class ProductionCounter(FoldAutomaton):
    """VII.D27's production counter of `production` (a key `(rule, index)` or a `Production`) capped at
    `cap ≥ 1`, with the window `[lo, hi]` (`0 ≤ lo ≤ hi ≤ cap`) as its accepting set: the state is the
    number of occurrences of `production` in the subtree, capped (`δ(p, c) = min(𝒥, [p = p₀] + Σ c_i)`)."""

    production: Any
    cap: int
    lo: int
    hi: int

    def __post_init__(self) -> None:
        set_frozen(self, production=production_key(self.production))
        set_frozen(self, cap=_whole(self.cap, "the cap of a production counter", 1))
        _window(self, 0)
        if self.hi > self.cap:
            raise InvalidArgument(f"the window is 0 <= lo <= hi <= cap, got [{self.lo}, {self.hi}] at cap {self.cap}")

    @property
    def states(self) -> range:
        return range(self.cap + 1)

    folds = states

    @property
    def unit(self) -> int:
        return 0

    def combine(self, a: Hashable, b: Hashable) -> int:
        return min(self.cap, int(a) + int(b))

    def finish(self, production: Production, folded: Hashable) -> int:
        return min(self.cap, int(production.key == self.production) + int(folded))

    def _check_names(self, grammar: Any) -> None:
        grammar.production(*self.production)

    def accepts(self, state: Hashable) -> bool:
        return self.lo <= int(state) <= self.hi


@dataclass(frozen=True)
class HeightWindow(FoldAutomaton):
    """VII.D27's height window `[lo, hi]` (`1 ≤ lo ≤ hi`): the height automaton of VII.26 at the bound
    `hi` (`HeightAutomaton(hi)`'s states and transition: heights `1, …, hi`, a saturated state above) accepting the
    heights `lo, …, hi`."""

    lo: int
    hi: int

    def __post_init__(self) -> None:
        _window(self, 1)

    @property
    def states(self) -> tuple[Hashable, ...]:
        return tuple(range(1, self.hi + 1)) + (SATURATED,)

    @property
    def folds(self) -> tuple[Hashable, ...]:
        return tuple(range(self.hi + 1)) + (SATURATED,)

    @property
    def unit(self) -> int:
        return 0

    def combine(self, a: Hashable, b: Hashable) -> Hashable:
        return SATURATED if SATURATED in (a, b) else max(int(a), int(b))

    def finish(self, production: Production, folded: Hashable) -> Hashable:
        if folded == SATURATED or int(folded) + 1 > self.hi:
            return SATURATED
        return int(folded) + 1

    def accepts(self, state: Hashable) -> bool:
        return state != SATURATED and self.lo <= int(state) <= self.hi


@dataclass(frozen=True)
class ProductAutomaton(Automaton):
    """`𝒜 × ℬ` (VII.D25): states `𝒬_𝒜 × 𝒬_ℬ`, transition `(δ_𝒜(p, c_𝒜), δ_ℬ(p, c_ℬ))` at a production
    `p` whose references carry the pairs `((a_1, b_1), …, (a_r, b_r))` (read as `c_𝒜 = (a_i)`,
    `c_ℬ = (b_i)`), accepting `F_𝒜 × F_ℬ`. A derivation evaluates to the pair of its two states and is
    accepted iff both accept it (VII.44(a)).

    Lean: `PricedGrammars.Skeleton.TreeAutomaton.evalState_prod`,
    `PricedGrammars.Skeleton.TreeAutomaton.isAcceptedBy_prod_iff`."""

    first: Automaton
    second: Automaton

    def step(self, production: Production, child_states: Sequence[Hashable]) -> tuple[Hashable, Hashable]:
        return (self.first.step(production, tuple(k[0] for k in child_states)),
                self.second.step(production, tuple(k[1] for k in child_states)))

    def accepts(self, state: Hashable) -> bool:
        return bool(self.first.accepts(state[0]) and self.second.accepts(state[1]))

    @property
    def states(self) -> tuple[tuple[Hashable, Hashable], ...]:
        return tuple((a, b) for a in self.first.states for b in self.second.states)

    def label(self, state: Hashable) -> str:
        return f"({self.first.label(state[0])},{self.second.label(state[1])})"

    def _check_names(self, grammar: Any) -> None:
        self.first._check_names(grammar)
        self.second._check_names(grammar)

    def _fold(self, production: Production) -> Fold | None:
        a, b = self.first._fold(production), self.second._fold(production)
        if a is None or b is None or [j for j, _ in a.joins] != [j for j, _ in b.joins]:
            return None

        def both(first: Callable, second: Callable) -> Callable[[Any, Any], Hashable]:
            return lambda value, state: (first(value[0], state[0]), second(value[1], state[1]))

        return Fold((a.unit, b.unit), [(j, both(f, g)) for (j, f), (_, g) in zip(a.joins, b.joins)],
                    lambda value: (a.finish(value[0]), b.finish(value[1])))


@dataclass(frozen=True, eq=False)
class ReadOn(Automaton):
    """`ℬ^𝒜` (VII.D25): the automaton `automaton` of the source grammar read on a constrained grammar
    `G_𝒜` (`product`, the `automaton_product.Product` of the constraint): at a copy of a source
    production `p` it moves by `automaton.step(p, child_states)`, at a fresh start production it returns
    its one child's state; `automaton`'s states and accepting set. Built by `read_on`."""

    automaton: Automaton
    product: object  # automaton_product.Product (not imported: that module imports this one)

    def step(self, production: Production, child_states: Sequence[Hashable]) -> Hashable:
        origin = self.product.origin
        if production.key not in origin:
            raise InvalidArgument(f"read_on: production {production.key} is not one of the constrained grammar's")
        o = origin[production.key]
        if o is None:  # the fresh start s_𝒜 → ⟨(s, q)⟩ returns its child's state
            return child_states[0]
        return self.automaton.step(self.product.source.productions[o], child_states)

    def _check_names(self, grammar: Any) -> None:
        self.automaton._check_names(self.product.source)

    def _fold(self, production: Production) -> Fold | None:
        o = self.product.origin.get(production.key)
        return None if o is None else self.automaton._fold(self.product.source.productions[o])

    def accepts(self, state: Hashable) -> bool:
        return self.automaton.accepts(state)

    @property
    def states(self) -> Collection[Hashable]:
        return self.automaton.states

    def label(self, state: Hashable) -> str:
        return self.automaton.label(state)


def read_on(automaton: Automaton, constrained) -> ReadOn:
    """`ℬ^𝒜`: `automaton` (an automaton of `G`) read on the constrained grammar `G_𝒜` of `constrained`
    (VII.D25) — the `Change` a CONSTRAIN returned, its record, or its `Product`. A derivation of `G_𝒜`
    from the fresh start or from a copy `(R, q)` evaluates under it to the state its forgotten
    derivation takes under `automaton`, and is accepted iff that derivation is accepted (VII.44(a)).
    CONSTRAIN by it on `G_𝒜` is the iterated constraint of VII.44."""
    product = getattr(getattr(constrained, "record", constrained), "product", constrained)
    if not (hasattr(product, "origin") and hasattr(product, "source") and hasattr(product, "grammar")):
        raise InvalidArgument("read_on reads an automaton on a constrained grammar: pass the Change a "
                              f"CONSTRAIN returned (or its record or Product), got {type(constrained).__name__}")
    if isinstance(automaton, ReadOn):
        raise InvalidArgument("read_on expects an automaton of the source grammar, not one already read on "
                              "a constrained grammar")
    return ReadOn(automaton, product)


def run(automaton: Automaton, derivation) -> Hashable:
    """The state the automaton reaches at the root of `derivation` (read bottom-up)."""
    state: dict[int, Hashable] = {}
    for node in reversed(list(derivation.nodes())):  # children before parents
        state[id(node)] = automaton.step(node.production, tuple(state[id(c)] for c in node.children))
    return state[id(derivation)]


# -- determinisation by the subset construction (VII.D10, VII.59, VII.53) ---------------------------------------

MAX_SUBSET_STATES = 1 << 16  # implementation choice: the subsets declared without a grammar


@dataclass(frozen=True, eq=False)
class SubsetAutomaton(Automaton):
    """The subset construction of a nondeterministic bottom-up automaton (VII.D10, VII.59; VII.53,
    determinisation): states the frozensets of states; `step(p, (C_1, …, C_r))` the states `q` with a
    choice `c_i ∈ C_i` such that `q ∈ transitions(p, (c_1, …, c_r))`; accepting the sets that meet
    `accepting`. Build it with `subset_automaton`."""

    base_states: tuple[Hashable, ...]
    transitions: Any
    accepting: frozenset
    declared: tuple[frozenset, ...]

    @property
    def states(self) -> tuple[frozenset, ...]:
        return self.declared

    def step(self, production: Production, child_states: Sequence[Hashable]) -> frozenset:
        out: set[Hashable] = set()
        for choice in itertools.product(*child_states):
            out.update(self.transitions(production, choice))
        unknown = out - set(self.base_states)
        if unknown:
            raise InvalidArgument(f"subset automaton: transitions return {sorted(map(repr, unknown))[:3]}, "
                                  "not among the declared states")
        return frozenset(out)

    def accepts(self, state: Hashable) -> bool:
        return bool(set(state) & self.accepting)

    def label(self, state: Hashable) -> str:
        return "{" + ",".join(sorted(str(q) for q in state)) + "}"


def subset_automaton(states: Collection[Hashable], transitions: Any, accepting: Collection[Hashable],
                     grammar: Any = None) -> SubsetAutomaton:
    """The deterministic checker of a nondeterministic bottom-up tree automaton by the subset
    construction (VII.D10, VII.59; VII.53, determinisation).

    `states` is the finite state set `Q`; `transitions(production, child_states)` returns the states a
    node of `production` may take when its children take `child_states` (a collection, possibly
    empty); `accepting ⊆ Q`. The result evaluates every derivation to the set of states from which the
    nondeterministic automaton has a run on it, and accepts exactly the derivations on which some
    accepting state carries a run. Declared states: every subset of `Q` (at most `2^16`), or, when
    `grammar` is given, the subsets its derivations attain (read from the leaves up to a fixed point),
    so CONSTRAIN builds only the attained copies."""
    base = tuple(dict.fromkeys(states))
    accept = frozenset(accepting)
    if not accept <= set(base):
        raise InvalidArgument("subset_automaton: the accepting states are not among the states")
    if grammar is None:
        if 2 ** len(base) > MAX_SUBSET_STATES:
            raise InvalidArgument(f"subset_automaton: 2^{len(base)} subsets; give grammar= to declare only "
                                  "the attained ones")
        declared = tuple(frozenset(c) for r in range(len(base) + 1) for c in itertools.combinations(base, r))
        return SubsetAutomaton(base, transitions, accept, declared)
    probe = SubsetAutomaton(base, transitions, accept, ())
    attained = attained_states(grammar, probe)
    declared = tuple(dict.fromkeys(q for R in grammar.rules for q in sorted(attained[R], key=repr)))
    return SubsetAutomaton(base, transitions, accept, declared)


# -- productions forbidden at given references (VII.D10's instance, VII.25(g)) -----------------------------------

DEAD = "dead"  # the dead state of `ForbiddenChildren`


class ForbiddenChildren(Automaton):
    """VII.D10's automaton forbidding given productions at given references (the use: declared precedence and
    associativity of operators). `pairs` holds
    triples `(parent, position, child)`: the production `child` (a key `(rule, index)` or a `Production`) is
    forbidden at the reference `position` (0-based, among the parent's references in body order) of the
    production `parent`. The state at a node is the key of the production applied there, or `DEAD` once a
    forbidden pair sits at or below the node; the accepting states are the live ones. Every rule has a
    production, so it accepts exactly the derivations in which no forbidden
    production sits at a forbidden reference, and CONSTRAIN by it is refused iff no derivation from the
    start avoids every pair, else admissible and safe at every share vector (VII.25(g)). Each pair is checked against
    `grammar`: the productions exist, the position is a reference of the parent, and the child is a production
    of the rule referenced there (`InvalidArgument` otherwise).

    Lean: `PricedGrammars.Skeleton.TreeAutomaton.forbidChild`, `PricedGrammars.Skeleton.Derivation.AvoidsChild`,
    `PricedGrammars.Book.ChapterVII.forbidChild_evalState_isAcceptedBy_iff`,
    `PricedGrammars.Book.ChapterVII.forbidChild_isConstrainRefused_iff_admissible`."""

    def __init__(self, grammar: Any, pairs: Any):
        checked = set()
        for pair in pairs:
            try:
                parent, position, child = pair
            except (TypeError, ValueError):
                raise InvalidArgument(f"a forbidden pair is (parent, position, child), not {pair!r}") from None
            parent, child = production_key(parent), production_key(child)
            if isinstance(position, bool) or not isinstance(position, (int, np.integer)):
                raise InvalidArgument(f"the position of a forbidden pair is a reference index, not {position!r}")
            try:
                p, q = grammar.production(*parent), grammar.production(*child)
            except UnknownName as error:  # the grammar's own error names the missing rule or index
                raise InvalidArgument(f"a forbidden pair names a production the grammar lacks: {pair!r}") from error
            if not 0 <= int(position) < len(p.refs):
                raise InvalidArgument(f"{parent} has {len(p.refs)} reference(s); position {position} is not one")
            if q.rule != p.refs[int(position)]:
                raise InvalidArgument(f"{child} is a production of {q.rule}, not of {p.refs[int(position)]}, "
                                      f"the rule at reference {position} of {parent}")
            checked.add((parent, int(position), child))
        self.pairs: frozenset = frozenset(checked)
        self._states: tuple[Hashable, ...] = tuple(p.key for p in grammar.productions) + (DEAD,)

    @property
    def states(self) -> tuple[Hashable, ...]:
        return self._states

    def step(self, production: Production, child_states: Sequence[Hashable]) -> Hashable:
        if DEAD in child_states or any((production.key, i, c) in self.pairs for i, c in enumerate(child_states)):
            return DEAD
        return production.key

    def _check_names(self, grammar: Any) -> None:
        for parent, _, child in self.pairs:
            grammar.production(*parent)
            grammar.production(*child)

    def _fold(self, production: Production) -> Fold:
        def taking(j: int) -> Callable[[Any, Any], Hashable]:
            return lambda value, state: DEAD if DEAD in (value, state) or (production.key, j, state) in self.pairs else value

        return Fold(production.key, [(j, taking(j)) for j in range(len(production.refs))], lambda value: value)

    def accepts(self, state: Hashable) -> bool:
        return state != DEAD

    def label(self, state: Hashable) -> str:
        return DEAD if state == DEAD else f"{state[0]}{state[1]}"

    def __repr__(self) -> str:
        return f"ForbiddenChildren({len(self.pairs)} pair(s))"
