"""The product of a grammar with a bottom-up automaton, restricted to its productive part (CONSTRAIN's skeleton).

The product skeleton has a rule `(R, k)` for every source rule `R` and every state `k` some
derivation from `R` reaches, and a production `(p, k_1, …, k_r)` of `(R, k)` for every production
`p` of `R` and every tuple of attainable child states with `step(p, (k_1, …, k_r)) = k`: the body of
`p` with its `i`-th reference renamed to `(S_i, k_i)`, its tokens, cost and label copied. A fresh
start `s* → ⟨(s, k)⟩`, one production per accepting attainable `k` (the indicator start), carries one
reference, no tokens and zero cost. Attainable states are found by a bottom-up fixpoint, so every
product rule is productive; `Grammar`'s gate prunes what the fresh start does not reach.

Forgetting the automaton — dropping the fresh root and reading each node's source production — is
a bijection from the product's derivations onto the accepted derivations of the source, node for
node (V.30(b)); `lift` is its inverse.

The product is one instance of the ONE synchronised construction, `synchronised_skeleton` (VII.D24;
`PricedGrammars.Skeleton.Synchronizer`): copies `(R, q)`, at each production a set of
labels naming a state at every reference, a kept set, a start copy, restricted to the productive part.
CONSTRAIN is the state synchroniser at its transition mask (`_build`), the depth limits the same
synchroniser at the depth masks (`depth.py`; `PricedGrammars.Skeleton.growGrammar_eq_atStart`,
`PricedGrammars.Skeleton.fullGrammar_eq_atStart`), and PRODUCT the product synchroniser
(`product.py`; `PricedGrammars.Skeleton.Synchronization.synchronizer`, its skeleton the
product's up to renaming by `PricedGrammars.Skeleton.Synchronization.product_skeletonIso_atStart`).

## Implements
The product construction of CONSTRAIN (VII.D10) as a function, `product_skeleton` (the
bare skeleton, no pricing; the CONSTRAIN a caller uses is `PricedGrammar.constrain`, which wraps it as
a `StructureChange`); V.D16 and V.30(a),(b) with `NodeCounter`; VII.D24 and VII.43(a),(b) (the
synchronised grammar, its refusal) as `synchronised_skeleton`.

## Scope
The product has one production per tuple of child states: `|states|^r` over a production with `r`
references (V.30(a)). With the node counter at frontier `𝒥` that is up to `𝒥^r` productions: 90 000 over a
binary production at `𝒥 = 300`, 27 million over a ternary one, and 22 billion over a production with seven
references at `𝒥 = 30`. Before anything is built, the product's size and its memory are estimated (`memory_estimate`: about
`BYTES_PER_PRODUCTION` per production, the references and every system on them being sparse, plus
the dense views a grammar within `grammar.DENSE_LIMIT` may build when asked); past `max_productions`
(default one million) or `max_memory` (default `DEFAULT_MAX_MEMORY`, 4 GiB) the build is refused with the count, the number of
rules and the estimate rather than attempted (the search for the attained states ends as soon as the states found
so far are too many), and a `MemoryError` met while building is turned into
the same refusal. States must be
hashable; the fresh start's name is the source start's with `#*` appended, product rules are
`R#label` (primed where two states share a label). No shares or charges here: the product is a skeleton.
"""

from __future__ import annotations

import builtins
import itertools
from collections.abc import Callable, Hashable, Iterable, Mapping, Sequence
from dataclasses import dataclass
from typing import Any

import numpy as np

from ..derivation import Derivation, assemble
from ..errors import InvalidArgument, Refused
from ..grammar import DENSE_LIMIT, Grammar, Production, ProductionKey, Ref
from .automaton import Automaton, attained_states


@dataclass(frozen=True)
class Product:
    """The product skeleton with its maps back to the source.

    `rule_state[(R, k)-name] = (R, k)`; `origin[key]` is the source production's position for a
    product production, None for a fresh start production; `start_state[key]` is the accepting
    state a fresh start production selects.
    """

    grammar: Grammar
    source: Grammar
    automaton: Automaton
    rule_state: Mapping[str, tuple[str, Hashable]]
    origin: Mapping[ProductionKey, int | None]
    start_state: Mapping[ProductionKey, Hashable]

    def forget(self, derivation: Derivation) -> Derivation:
        """The source derivation under the fresh root: each node's production read back, node for node.

        Lean: `PricedGrammars.Skeleton.TreeAutomaton.constrainedForget`, which
        `PricedGrammars.Skeleton.TreeAutomaton.constrainedForget_eq_some_iff` unfolds as
        splitting off the fresh root and reading each copy back through the replicating duplication
        masked to the transition kept set. At an admissible grammar the automaton does not refuse, it
        is a bijection onto the accepted derivations that adds one node, the fresh root
        (`PricedGrammars.Skeleton.TreeAutomaton.constrainedForget_isSome`,
        `PricedGrammars.Skeleton.TreeAutomaton.constrainedForget_injective`,
        `PricedGrammars.Skeleton.TreeAutomaton.exists_constrainedForget_eq`,
        `PricedGrammars.Skeleton.TreeAutomaton.exists_evalState_derivCharge_constrainedForget`). It is the
        forgetting half of `PricedGrammars.Skeleton.Synchronizer.runEquiv` (the
        synchronised grammar's derivations ≃ pairs of a source derivation and a run on it;
        `PricedGrammars.Skeleton.Synchronizer.forget_eq_runEquiv`) below the fresh root. For an
        automaton the run is unique and exists iff the derivation is accepted
        (`PricedGrammars.Skeleton.run_transitionMask_theory`)."""
        if derivation.rule != self.grammar.start or len(derivation.children) != 1:
            raise InvalidArgument("forget expects a derivation from the product's fresh start")
        sequence: list[int] = []
        stack = [derivation.children[0]]
        while stack:
            node = stack.pop()
            sequence.append(self.origin[node.production.key])
            stack.extend(reversed(node.children))
        return assemble(self.source.productions, sequence)

    def restricted(self, keep: np.ndarray) -> tuple["Product", np.ndarray]:
        """The product on the kept productions (a mask, I.D13), preconditioned, maps realigned.

        Returns the product and, for each of its productions, its position in this one.
        """
        grammar, positions = self.grammar.restricted(keep)
        old = [self.grammar.productions[k].key for k in positions]
        origin = {q.key: self.origin[o] for q, o in zip(grammar.productions, old)}
        start_state = {
            q.key: self.start_state[o] for q, o in zip(grammar.productions, old) if o in self.start_state
        }
        kept = set(grammar.rules)
        product = Product(
            grammar=grammar,
            source=self.source,
            automaton=self.automaton,
            rule_state={n: v for n, v in self.rule_state.items() if n in kept},
            origin=origin,
            start_state=start_state,
        )
        return product, positions

    def lift(self, derivation: Derivation) -> Derivation:
        """The product derivation whose forgetting image is `derivation`: each node at the state the automaton
        reaches there, under the fresh root. Refused when the product has none: the
        automaton rejects `derivation`, or its state is not among those offered at the start.

        Lean: the inverse of `PricedGrammars.Skeleton.Synchronizer.runEquiv` at the one run
        (`PricedGrammars.Skeleton.run_transitionMask_theory`)."""
        order = list(derivation.nodes())
        rule_of = {copy: name for name, copy in self.rule_state.items()}
        state: dict[int, Hashable] = {}
        lifted: dict[int, Derivation] = {}
        for node in reversed(order):  # children before parents
            kids = tuple(state[id(c)] for c in node.children)
            k = self.automaton.step(node.production, kids)
            state[id(node)] = k
            lifted[id(node)] = Derivation(self._copy(rule_of, node.production, k, kids),
                                          tuple(lifted[id(c)] for c in node.children))
        root_state = state[id(derivation)]
        for p in self.grammar.rule(self.grammar.start):
            if self.start_state[p.key] == root_state:
                return Derivation(p, (lifted[id(derivation)],))
        raise Refused(f"the derivation is not in the constrained set: its state {root_state!r} is not offered at "
                      "the start")

    def _copy(self, rule_of: Mapping[tuple[str, Hashable], str], p: Production, state: Hashable,
              kids: tuple[Hashable, ...]) -> Production:
        """The copy of `p` at `state` with child states `kids` (`rule_of`: the product's rule per copy)."""
        name = rule_of.get((p.rule, state))
        refs = tuple(rule_of.get((s, k)) for s, k in zip(p.refs, kids))
        pos = self.source.production_positions.get(p.key)
        for q in self.grammar.rule(name) if name is not None else ():
            if self.origin[q.key] == pos and q.refs == refs:
                return q
        raise Refused(f"the derivation is not in the constrained set: no copy of {p.key} at the state {state!r} "
                      f"with child states {kids}")


def product_size(grammar: Grammar, attainable: Mapping[str, list]) -> int:
    """`Σ_p Π_i |states(S_i)|`: the number of product productions before the gate prunes any."""
    total = 0
    for p in grammar.productions:
        count = 1
        for s in p.refs:
            count *= len(attainable[s])
        total += count
    return total


BYTES_PER_PRODUCTION = 2048  # measured peak while a product is built and priced (sparse references)
DENSE_VIEWS = 2  # dense productions × rules views a grammar within DENSE_LIMIT may build when asked (C, C_cut)


DEFAULT_MAX_MEMORY = 4 * 2**30  # bytes: what a product construction may take by `memory_estimate` (a laptop)


def require_room(what: str, productions: int, rules: int, max_productions: int | None,
                 max_memory: float | None, count: str = "up to") -> None:
    """Refuse, before anything is allocated, a construction of `productions` over `rules` past the
    limits, with the count, the rules and the memory estimate (the one guard of every product). `count` says what the
    number is: "up to", or "at least" when the count is not finished."""
    estimate = memory_estimate(productions, rules)
    over = [f"limit {max_productions} productions"] if max_productions is not None and productions > max_productions else []
    if max_memory is not None and estimate > max_memory:
        over.append(f"limit {max_memory / 2**30:.3g} GiB")
    if over:
        raise Refused(f"{what} would have {count} {productions} productions over {rules} rules, about "
                      f"{estimate / 2**30:.3g} GiB to build and price ({' and '.join(over)})")


def memory_estimate(productions: int, rules: int) -> int:
    """The bytes a product of this size takes to build and price, roughly (`BYTES_PER_PRODUCTION`)."""
    dense = productions * rules <= DENSE_LIMIT
    # every system on the product is sparse and solved component by component: no rules × rules term
    return productions * BYTES_PER_PRODUCTION + (DENSE_VIEWS * 8 * productions * rules if dense else 0)


def product_skeleton(
    grammar: Grammar,
    automaton: Automaton,
    start_states: Iterable[Hashable] | None = None,
    max_productions: int | None = 1_000_000,
    max_memory: float | None = DEFAULT_MAX_MEMORY,
) -> Product:
    """The product of `grammar` with `automaton` on its productive part, with an indicator start.

    `start_states` restricts the fresh start to the given accepting states (a mask at the start,
    I.D13); by default every accepting attainable state of the source start is offered. The product
    has `Π_i |states(S_i)|` productions over each source production; past `max_productions` in all,
    or past `max_memory` bytes by `memory_estimate`, it is refused with the count, the rules and the
    estimate (None: no limit). A `MemoryError` while building is refused the same way.
    """
    attainable = _attainable(grammar, automaton, max_productions, max_memory)
    return product_on(grammar, automaton, attainable, start_states, max_productions, max_memory)


def product_on(grammar: Grammar, automaton: Automaton, attainable: Mapping[str, list],
               start_states: Iterable[Hashable] | None, max_productions: int | None,
               max_memory: float | None) -> Product:
    """`product_skeleton` at the attained states, already found."""
    size = product_size(grammar, attainable)
    n_rules = 1 + sum(len(v) for v in attainable.values())
    require_room(_described(grammar, attainable), size, n_rules, max_productions, max_memory)
    estimate = memory_estimate(size, n_rules)
    try:
        return _build(grammar, automaton, attainable, start_states)
    except MemoryError as err:
        raise Refused(_too_large(grammar, attainable, size, n_rules, estimate, "out of memory while building")) from err


def _described(grammar: Grammar, attainable: Mapping[str, list] | None = None) -> str:
    widest = max((len(p.refs) for p in grammar.productions), default=0)
    states = "" if attainable is None else f", over {max(len(v) for v in attainable.values())} states"
    return f"the product ({len(grammar.productions)} source productions, up to {widest} references each{states})"


def _too_large(grammar: Grammar, attainable: Mapping[str, list], size: int, n_rules: int, estimate: int,
               limit: str) -> str:
    widest = max((len(p.refs) for p in grammar.productions), default=0)
    return (
        f"the product would have {size} productions over {n_rules} rules, about "
        f"{estimate / 2**30:.3g} GiB to build and price ({limit}): {len(grammar.productions)} source "
        f"productions, up to {widest} references each, over {max(len(v) for v in attainable.values())} states"
    )


def _build(grammar: Grammar, automaton: Automaton, attainable: Mapping[str, list],
           start_states: Iterable[Hashable] | None) -> Product:
    """The CONSTRAIN product as an instance of `synchronised_skeleton`: the state synchroniser
    (`PricedGrammars.Skeleton.stateSynchronizer`) at its transition mask
    (`PricedGrammars.Skeleton.stateGraph_eq_masked`), the fresh start added on top.

    The copies are the attainable `(R, k)` (rule order, then state order); the labels of `(R, k)` are
    the tuples of attainable child states whose transition lands on `k` (production order, then
    `itertools.product` order), so no label outside the productive part is ever enumerated."""
    by_copy: dict[tuple[str, Hashable], list] = {(name, k): [] for name in grammar.rules for k in attainable[name]}
    seq = itertools.count()  # each label's place in the enumeration: `origin` lists the productions in it
    for p in grammar.productions:
        for kids in itertools.product(*(attainable[s] for s in p.refs)):
            by_copy[(p.rule, automaton.step(p, kids))].append((p, (kids, builtins.next(seq))))
    offered = [k for k in attainable[grammar.start] if automaton.accepts(k)]
    if start_states is not None:
        wanted = set(start_states)
        offered = [k for k in offered if k in wanted]
    if not offered:
        raise Refused(automaton._accepts_nothing())
    fresh = _name(grammar.start, "*")
    built = synchronised_skeleton(
        grammar,
        labels=by_copy.__getitem__,
        next=lambda copy, p, label: label[0],
        kept=None,
        start=[(grammar.start, k) for k in offered],
        copies=by_copy,
        name=lambda copy: _name(copy[0], automaton.label(copy[1])),
        fresh=fresh,
    )
    return Product(
        grammar=built.grammar,
        source=grammar,
        automaton=automaton,
        rule_state=built.copy_of,
        origin={key: built.origin[key] for key in sorted(
            built.origin, key=lambda k: (k[0] == fresh, -1 if k[0] == fresh else built.label[k][1]))},
        start_state={key: copy[1] for key, copy in built.start_copy.items()},
    )


# -- the one synchronised construction -----------------------------------------------------------------


@dataclass(frozen=True)
class Synchronised:
    """A synchronised grammar with its maps back to the source (`synchronised_skeleton`).

    For every rule of `grammar` other than a fresh start, `copy_of[rule]` is its copy `(R, q)`; for
    every production, `origin[key]` is the position of the source production it copies (None at a
    fresh start production) and `label[key]` its label; `start_copy[key]` is the copy a fresh start
    production offers."""

    grammar: Grammar
    copy_of: Mapping[str, tuple[str, Hashable]]
    origin: Mapping[ProductionKey, int | None]
    label: Mapping[ProductionKey, Any]
    start_copy: Mapping[ProductionKey, tuple[str, Hashable]]


def synchronised_skeleton(
    grammar: Grammar,
    labels: Callable[[tuple[str, Hashable]], Iterable[tuple[Production, Any]]],
    next: Callable[[tuple[str, Hashable], Production, Any], Sequence[Hashable]],
    kept: Callable[[tuple[str, Hashable], Production, Any], bool] | None,
    start: Any,
    *,
    copies: Iterable[tuple[str, Hashable]],
    name: Callable[[tuple[str, Hashable]], str],
    data: Callable[[tuple[str, Hashable], Production, Any], Mapping[str, Any]] | None = None,
    fresh: str | None = None,
    room: Callable[[int, int], None] | None = None,
    refused: str = "the start copy is not productive",
) -> Synchronised:
    """The synchronised grammar of a synchroniser of `grammar` at a kept set and a start copy (VII.D24).

    The synchroniser: at every copy
    `(R, q)` of `copies` (in output order), `labels((R, q))` enumerates the pairs `(p, l)` of a
    production `p` of `R` and a label `l` of `p` there (in output order); `next((R, q), p, l)` names the state at each reference of `p`, so that reference's
    child is the copy `(S_i, next[i])`; `data((R, q), p, l)` is the production's data (its surcharge
    `cost` and its `label`; by default `p`'s own). `kept((R, q), p, l)` is the kept set `κ` (None: every
    label). The skeleton is restricted along `κ` to its productive part from `start`: a copy is productive
    when some kept label has every child productive (a worklist, linear in the labels), and only
    productive copies and labels whose children are all productive are emitted, named `name(copy)`
    (called once per productive copy, in order; a name already taken is primed). `Grammar`'s gate then
    prunes the copies the start
    does not reach (listed in `grammar.pruned`). Refused with `refused` exactly when the start copy is
    not productive.

    `start` is one copy; with `fresh` it is a list of copies, and a fresh start rule `fresh` offers each
    productive one (one reference, no tokens, zero cost) — the fresh start CONSTRAIN adds on top of the
    synchronised grammar. `room(productions, rules)` is called once the productive copies are known,
    with the labels at them and their number, before anything is emitted (a size guard).

    Sparse throughout: the copies and labels are enumerated once, each label's children are indexed
    once, and nothing is indexed by copies × copies. A copy outside `copies` is not productive (it
    has no labels). The callers' own pruning (CONSTRAIN's attainable states, which enumerate only
    labels whose children are productive) is what keeps the label count near the output's size.

    Lean: `PricedGrammars.Skeleton.Synchronizer` (`labels` is its `Label x p` for every `p` at once),
    `PricedGrammars.Skeleton.Synchronizer.graph`, `PricedGrammars.Skeleton.Synchronizer.atStart`,
    `PricedGrammars.Skeleton.Synchronizer.atStart_refusal`.
    """
    copy_list = list(dict.fromkeys(copies))
    index = {c: i for i, c in enumerate(copy_list)}
    n = len(copy_list)
    edge_copy: list[int] = []
    edge_prod: list[Production] = []
    edge_label: list[Any] = []
    edge_kids: list[tuple[int, ...] | None] = []
    for i, copy in enumerate(copy_list):
        for p, l in labels(copy):
            if kept is not None and not kept(copy, p, l):
                continue
            states = next(copy, p, l)
            kids = tuple(index.get((s, k), -1) for s, k in zip(p.refs, states))
            edge_copy.append(i)
            edge_prod.append(p)
            edge_label.append(l)
            edge_kids.append(None if -1 in kids else kids)  # a child with no copy: never productive
    # productivity: a worklist over the labels, each waiting on its distinct unproductive children
    productive = [False] * n
    missing = [0] * len(edge_copy)
    waiting: list[list[int]] = [[] for _ in range(n)]
    ready: list[int] = []
    for e, kids in enumerate(edge_kids):
        if kids is None:
            missing[e] = -1
            continue
        distinct = set(kids)
        missing[e] = len(distinct)
        for c in distinct:
            waiting[c].append(e)
        if not distinct:
            ready.append(e)
    while ready:
        c = edge_copy[ready.pop()]
        if productive[c]:
            continue
        productive[c] = True
        for e in waiting[c]:
            missing[e] -= 1
            if missing[e] == 0:
                ready.append(e)
    if room is not None:
        room(sum(1 for c in edge_copy if productive[c]), sum(productive))
    starts = list(start) if fresh is not None else [start]
    offered = [c for c in starts if c in index and productive[index[c]]]
    if not offered:
        raise Refused(refused)
    names: dict[int, str] = {}
    taken = {fresh}
    for i in range(n):
        if productive[i]:
            own = name(copy_list[i])
            while own in taken:
                own += "'"
            names[i] = own
            taken.add(own)
    rules: dict[str, list[Any]] = {}
    info: dict[ProductionKey, tuple[int, int | None, Any]] = {}
    start_copy: dict[ProductionKey, tuple[str, Hashable]] = {}
    if fresh is not None:
        rules[fresh] = []
        for c in offered:
            start_copy[(fresh, len(rules[fresh]))] = c
            info[(fresh, len(rules[fresh]))] = (-1, None, None)
            rules[fresh].append(([Ref(names[index[c]])], {"cost": 0.0}))
    for i in range(n):
        if productive[i]:
            rules[names[i]] = []
    positions = grammar.production_positions
    for e, i in enumerate(edge_copy):
        kids = edge_kids[e]
        if not productive[i] or kids is None or not all(productive[c] for c in kids):
            continue
        p, l, row = edge_prod[e], edge_label[e], rules[names[i]]
        body, ref = [], 0
        for s in p.body:  # the body of `p`, its i-th reference renamed to the copy at the i-th reference
            if isinstance(s, Ref):
                s, ref = Ref(names[kids[ref]]), ref + 1
            body.append(s)
        info[(names[i], len(row))] = (i, positions[p.key], l)
        row.append((body, dict(data(copy_list[i], p, l)) if data is not None
                    else {"cost": p.cost, "label": p.label}))
    built = Grammar(rules, start=fresh if fresh is not None else names[index[offered[0]]])
    kept_rules = set(built.rules)
    return Synchronised(
        grammar=built,
        copy_of={names[i]: copy_list[i] for i in names if names[i] in kept_rules},
        origin={key: v[1] for key, v in info.items() if key[0] in kept_rules},
        label={key: v[2] for key, v in info.items() if key[0] in kept_rules},
        start_copy={key: c for key, c in start_copy.items() if key[0] in kept_rules},
    )


def _attainable(grammar: Grammar, automaton: Automaton, max_productions: int | None = None,
                max_memory: float | None = None) -> dict[str, list[Hashable]]:
    """The states some derivation from each rule evaluates to, sorted where they can be. The search is refused, as the
    product would be, once the states found so far make a product past the limits."""
    def room(productions: int, rules: int) -> None:
        require_room(_described(grammar), productions, rules, max_productions, max_memory, "at least")

    return {R: _sorted(states) for R, states in attained_states(grammar, automaton, room).items()}


def _sorted(states: Iterable[Hashable]) -> list[Hashable]:
    states = list(states)
    try:
        return sorted(states)
    except TypeError:
        return states


def _name(rule: str, label: str) -> str:
    return f"{rule}#{label}"
