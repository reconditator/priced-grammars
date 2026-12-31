"""THE DERIVATION MAPS of a structure change (VII.D2(iii)): the relabellings its production correspondence reads.

`relabel_forward` / `relabel_back` (the default `forward_map` / `back_map` of `StructureChange`, and the frame
the changes whose map is not a relabelling extend through `special`), `forward_table`, `node_of` (a node,
refused when its children do not fit) and `carry_corpus` (`𝒟′ := 𝒳(𝒟)`). `structure/change.py` re-exports
every name here; its module docstring ("What a change presents") holds the mathematics.

A map is written as a step at one node, `step(node, …, go)`, that asks for a child's image by `go(child, …)` and
returns `node_of(production, images)`. `mapped` runs the step from the root down with its own stack, so a derivation
of any height is carried: `go` only notes the child, and the nodes are built once every step is done.
"""

from __future__ import annotations

from collections.abc import Callable
from typing import TYPE_CHECKING, Any, NamedTuple

from ..derivation import Derivation, of_another_grammar
from ..errors import GrammarError, InvalidArgument, Refused, WrongType
from ..grammar import Grammar, ProductionKey

if TYPE_CHECKING:
    from .change import Change

__all__ = ["carry_corpus", "forward_table", "mapped", "node_of", "own_derivation", "relabel_back", "relabel_forward"]


class _Noted(NamedTuple):
    """A child still to be mapped: the arguments of the step at it."""

    arguments: tuple[Any, ...]


class _Open(NamedTuple):
    """A node some of whose descendants are still to be mapped."""

    production: Any
    children: tuple[Any, ...]
    what: str


def node_of(production: Any, children: Any, what: str) -> Any:
    """A node, refused (not a bare `GrammarError`) when its children do not fit the production. Inside a step of
    `mapped`, whose children are still to be mapped, the node `mapped` builds later."""
    children = tuple(children)
    if any(isinstance(c, (_Noted, _Open)) for c in children):
        return _Open(production, children, what)
    try:
        return Derivation(production, children)
    except GrammarError as err:
        raise Refused(f"{what}: {err}") from err


def mapped(step: Callable[..., Any], *root: Any) -> Derivation:
    """The derivation `step(*root, go)` stands for, `go(*arguments)` standing for `step(*arguments, go)`: the
    recursion of a derivation map, run on a stack."""
    def go(*arguments: Any) -> _Noted:
        return _Noted(arguments)

    order: list[Any] = []  # the nodes in preorder
    stack: list[Any] = [_Noted(root)]
    while stack:
        item = stack.pop()
        while isinstance(item, _Noted):
            item = step(*item.arguments, go)
        order.append(item)
        if isinstance(item, _Open):
            stack.extend(reversed(item.children))
    built: list[Derivation] = []  # finished subtrees; the top is the leftmost pending child
    for item in reversed(order):
        if isinstance(item, _Open):
            item = node_of(item.production, [built.pop() for _ in item.children], item.what)
        built.append(item)
    return built[0]


def own_derivation(derivation: Any, grammar: Grammar, what: str) -> Derivation:
    """`derivation`, checked to be one of `grammar`: every node applies a production `grammar` has."""
    if not isinstance(derivation, Derivation):
        raise WrongType(f"{what}: takes a Derivation, got {type(derivation).__name__}")
    for node in derivation.nodes():
        p = node.production
        k = grammar.production_positions.get(p.key)
        if k is None or not (grammar.productions[k] is p or grammar.productions[k] == p):
            raise InvalidArgument(f"{what}: {of_another_grammar(grammar, p)}")
    return derivation


def forward_table(result: Change) -> dict[tuple[str, ProductionKey], Any]:
    """`(new rule, old key) → the production of that new rule coming from that old production`; None
    where two do (the map is not a relabelling there)."""
    table: dict[tuple[str, ProductionKey], Any] = {}
    new = result.priced.grammar
    for key, origins in result.correspondence.items():
        for o in origins:
            entry = (key[0], o)
            table[entry] = None if entry in table else new.production(*key)
    return table


def relabel_forward(result: Change, derivation: Derivation, start: str | None = None,
                    special: Callable[..., Derivation | None] | None = None) -> Derivation:
    """The forward relabelling: from the new start (or `start`) down, each node of `derivation` to the one
    production of the new rule it sits at that comes from its production; children at the new
    production's references. `special(node, rule, go)` may map a node itself (a change's own nodes)."""
    table = forward_table(result)
    what = f"{result.change.describe()}: forward"
    own_derivation(derivation, result.applied_to().grammar, what)

    def step(node: Derivation, rule: str, go: Any) -> Any:
        if special is not None:
            out = special(node, rule, go)
            if out is not None:
                return out
        entry = (rule, node.production.key)
        if entry not in table:
            raise Refused(f"{what}: {node.production.key} has no image at {rule!r} (the derivation is not "
                          "in the change's image)")
        q = table[entry]
        if q is None:
            raise Refused(f"{what}: {node.production.key} has several images at {rule!r}; the change's "
                          "map runs the other way")
        if len(q.refs) != len(node.children):
            raise Refused(f"{what}: {q.key} and {node.production.key} differ in their references")
        return node_of(q, (go(c, r) for c, r in zip(node.children, q.refs)), what)

    return mapped(step, derivation, result.priced.grammar.start if start is None else start)


def relabel_back(result: Change, derivation: Derivation,
                 special: Callable[..., Derivation | None] | None = None) -> Derivation:
    """The backward relabelling: each node to the one old production its production comes from, children
    in order. `special(node, go)` may map a node itself."""
    old = result.applied_to().grammar
    what = f"{result.change.describe()}: back"
    own_derivation(derivation, result.priced.grammar, what)

    def step(node: Derivation, go: Any) -> Any:
        if special is not None:
            out = special(node, go)
            if out is not None:
                return out
        origins = result.correspondence[node.production.key]
        if len(origins) != 1:
            raise Refused(f"{what}: {node.production.key} comes from {len(origins)} old productions "
                          "(none: the change added it; several: the map is not a relabelling)")
        return node_of(old.production(*origins[0]), (go(c) for c in node.children), what)

    return mapped(step, derivation)


def carry_corpus(change: Change, corpus: Any, **options: Any) -> Any:
    """A corpus of `G` carried to `G′` along the change's derivation map, `𝒟′ := 𝒳(𝒟)` (VII.D2(iii)):
    each derivation by `change.forward`, the tree weights kept; along a fit's `.change`, the corpus it was fitted on
    becomes one of the grammar it is priced on. Returns a `Corpus` when given one, else
    a tuple of derivations; refused when a derivation has no image."""
    from ..estimation.corpus import Corpus

    if isinstance(corpus, Corpus):
        return Corpus([change.forward(d, **options) for d in corpus.derivations], corpus.omega)
    return tuple(change.forward(d, **options) for d in corpus)
