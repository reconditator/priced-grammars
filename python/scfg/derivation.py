"""Derivation: a production together with one child derivation per reference in its body.

A derivation from `R` is a finite ordered tree whose root is expanded by a production of `R` and whose
children are derivations of the referenced rules, in body order (I.D1). Its `size` is
the number of production applications (its nodes).

Every traversal here is iterative: derivations can be far deeper than Python's recursion limit.

## Implements
I.D1 (derivations); the accumulated charge (the sum of the charges at the nodes, whose
mean is `Γ̄`, I.13(e); at a cut pricing `Γ̄` is the mean over the piece, II.27(a)); the
derivation-side objects of SAMPLE.

## Scope
No string-level objects: `tokens` and `text` read the yield of one derivation, and nothing here asks
which other derivations share it. Two derivations are equal when they apply the same
productions (rule, index, body, cost and label) in the same tree shape, whatever grammar each was read from.
"""

from __future__ import annotations

import math
from collections.abc import Iterable, Iterator, Mapping, Sequence
from dataclasses import dataclass
from typing import Any

from .errors import GrammarError, InvalidArgument
from .grammar import Grammar, Production, Ref


@dataclass(frozen=True, eq=False)
class Derivation:
    """A node expanded by `production`, with `children` in body order (one per reference)."""

    production: Production
    children: tuple["Derivation", ...] = ()

    def __post_init__(self) -> None:
        refs = self.production.refs
        got = tuple(c.production.rule for c in self.children)
        if got != refs:
            raise GrammarError(f"{self.production.key} needs children {refs}, got {got}")

    @property
    def rule(self) -> str:
        """The rule expanded at the root."""
        return self.production.rule

    def nodes(self) -> Iterator["Derivation"]:
        """Every node, in preorder (a node before its children, children left to right)."""
        stack = [self]
        while stack:
            node = stack.pop()
            yield node
            stack.extend(reversed(node.children))

    @property
    def size(self) -> int:
        """The number of production applications (nodes)."""
        return sum(1 for _ in self.nodes())

    @property
    def height(self) -> int:
        """The number of nodes on the longest path from the root to a leaf: a production without references has
        height one. The height that depth limits, height windows and `HeightAutomaton` read."""
        deepest, stack = 0, [(self, 1)]
        while stack:
            node, h = stack.pop()
            deepest = max(deepest, h)
            stack.extend((c, h + 1) for c in node.children)
        return deepest

    @property
    def tokens(self) -> tuple[str, ...]:
        """The yield: the tokens of the leaves of the expansion, left to right."""
        out: list[str] = []
        stack: list[str | Derivation] = [self]
        while stack:
            item = stack.pop()
            if isinstance(item, str):
                out.append(item)
                continue
            children = iter(item.children)
            expanded = [next(children) if isinstance(s, Ref) else s for s in item.production.body]
            stack.extend(reversed(expanded))
        return tuple(out)

    @property
    def text(self) -> str:
        """The tokens joined with no separator (write spacing into the tokens to get it, or join `tokens`)."""
        return "".join(self.tokens)

    def accumulated_charge(self, charge: Mapping[tuple[str, int], float]) -> float:
        """`Σ_nodes γ(p)`: the sum of the charges of the productions applied (`charge[(rule, i)]`)."""
        total = float(sum(charge[node.production.key] for node in self.nodes()))
        if math.isnan(total):
            key = next(k for k in self._key() if math.isnan(charge[k]))
            raise InvalidArgument(f"the charge of production {key} is NaN, not a number")
        return total

    def tree(self, max_lines: int | None = None) -> str:
        """An indented picture, one node per line: `rule -> production`. The indentation grows with the depth, so the
        picture of a deep derivation grows with the SQUARE of its size (400 million characters for a chain of 20 000
        nodes): `max_lines` keeps the first so many nodes, and a last line says how many are left out."""
        from .parse import production_text

        if max_lines is not None and not max_lines >= 1:
            raise InvalidArgument(f"max_lines is at least 1, or None for every node, got {max_lines!r}")
        lines = []
        stack: list[tuple[Derivation, int]] = [(self, 0)]
        while stack:
            if len(lines) == max_lines:
                lines.append(f"… ({self.size - max_lines} more nodes)")
                break
            node, depth = stack.pop()
            lines.append("  " * depth + f"{node.rule} -> {production_text(node.production)}")
            stack.extend((c, depth + 1) for c in reversed(node.children))
        return "\n".join(lines)

    def bracketed(self) -> str:
        """The tree on one line, `(rule child child …)`: `(s (np she) (vp saw (np stars)))`. A token or a rule name
        that is empty or holds a space, a bracket or a quote is written as a quoted string."""
        out: list[str] = []
        stack: list[Any] = [self]
        while stack:
            item = stack.pop()
            if not isinstance(item, Derivation):
                out.append(item)
                continue
            children = iter(item.children)
            body = [next(children) if isinstance(s, Ref) else " " + _word(s) for s in item.production.body]
            out.append(" (" + _word(item.rule))
            stack.append(")")
            stack.extend(reversed(body))
        return "".join(out)[1:]

    def __reduce__(self) -> tuple[Any, ...]:
        """Pickled and copied as the preorder sequence of its productions, at any depth."""
        at: dict[int, int] = {}
        productions, preorder = [], []
        for node in self.nodes():
            p = node.production
            if id(p) not in at:
                at[id(p)] = len(productions)
                productions.append(p)
            preorder.append(at[id(p)])
        return assemble, (tuple(productions), tuple(preorder))

    def _key(self) -> tuple[tuple[str, int], ...]:
        return tuple(node.production.key for node in self.nodes())

    def __eq__(self, other: object) -> bool:
        if self is other:
            return True
        if not isinstance(other, Derivation) or self._key() != other._key():
            return False
        # the same keys: in one grammar the same productions, in two grammars perhaps not
        return all(a.production is b.production or a.production == b.production
                   for a, b in zip(self.nodes(), other.nodes()))

    def __hash__(self) -> int:
        return hash(self._key())

    def __repr__(self) -> str:
        return f"<Derivation from {self.rule!r}: size {self.size}, text {self.text[:40]!r}>"


def _word(name: str) -> str:
    return repr(name) if not name or any(c.isspace() or c in "()'\"" for c in name) else name


def positions_in(grammar: Grammar, derivation: Derivation) -> list[int]:
    """The position in `grammar` of the production of every node, in preorder. Refused (`InvalidArgument`) when a
    node applies a production the grammar does not have: a derivation of another grammar may carry the same
    `(rule, i)` keys with other bodies."""
    at, productions = grammar.production_positions, grammar.productions
    out = []
    for node in derivation.nodes():
        p = node.production
        k = at.get(p.key)
        if k is None or not (productions[k] is p or productions[k].body == p.body):
            raise InvalidArgument(of_another_grammar(grammar, p))
        out.append(k)
    return out


def of_another_grammar(grammar: Grammar, production: Production) -> str:
    """Why a derivation that applies `production` is not one of `grammar`, and what carries it there: a mask, or a fit
    that masked, renumbers the productions left in a row, so the keys of an earlier derivation name other bodies."""
    row = grammar.rule(production.rule) if production.rule in grammar.rule_positions else ()
    same = [q.key for q in row if q.body == production.body]
    here = f" (that body is {same[0]!r} here)" if same else ""
    return (f"the derivation is of another grammar: {grammar!r} has no production {production}{here}. A derivation made "
            "before a structure change, or before a fit that masked, is carried over by `change.forward(derivation)`, "
            "`change` the Change or the Estimate's `.change`")


def assemble(productions: Sequence[Production], preorder: Iterable[int],
             ref_count: Sequence[int] | None = None) -> Derivation:
    """A derivation from its preorder sequence of production positions (into `productions`).

    Built from the end of the sequence: each production takes its children off a stack of finished
    subtrees, so nothing recurses. `ref_count[p]`, the number of references of production `p`, may be
    passed precomputed (the sampler's hot path); by default it is read off the production.
    """
    built: list[Derivation] = []  # finished subtrees; the top is the leftmost pending child
    for pos in reversed(list(preorder)):
        p = productions[pos]
        k = len(p.refs) if ref_count is None else ref_count[pos]
        built.append(Derivation(p, tuple(built.pop() for _ in range(k))))
    return built[0]
