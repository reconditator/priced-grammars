"""What the sweeps read of a grammar's sizes and counts without a table of sizes.

A grammar with finitely many derivations (no cyclic component reachable from the start) has their number by the closed
recursion `n(R) = Σ_p Π_S n(S)` over the productions `p` of `R` and the references `S` of `p`, a rule after the rules it
uses: one pass over the productions, whatever the sizes. The number can have more digits than anyone will print, so it is
read first by its logarithm, and as an integer where one is asked for (`Total`). The largest size of a derivation is the
like recursion with `1 + Σ` for `Π` and a maximum for `Σ` (`largest_size`), and the least size of a derivation of any
grammar is found from the leaves up, the smallest first (`least_size`).

## Implements
Internal helpers of `EnumerationSweep`, `Sweep` and `Laps` (II.D24, V.D25); no public names.

## Scope
`Total.log10` is a float reading; the comparisons of `Total` fall back on the integer where the logarithms are close.
The sizes are integers.
"""

from __future__ import annotations

import heapq
import math
from functools import cached_property

from ..errors import Refused
from ..grammar import Grammar

SHOWN_DIGITS = 20  # a longer number is printed as a power of ten
MOST_DIGITS = 100_000  # the longest number `Total.exact` returns


def shown(n: int) -> str:
    """`n ≥ 0` for a message: in full up to `SHOWN_DIGITS` digits, else as `about 10^k`."""
    return str(n) if n < 10**SHOWN_DIGITS else _power(math.log10(n))


def _power(log10: float) -> str:
    return "a number past 10^(10^308)" if math.isinf(log10) else f"about 10^{round(log10)}"


def _by_rule(grammar: Grammar) -> list[list[tuple[int, ...]]]:
    """Per rule, the rules its productions refer to, a repeated reference repeated."""
    out: list[list[tuple[int, ...]]] = [[] for _ in grammar.rules]
    for R, p in zip(grammar.prod_rule.tolist(), grammar.productions):
        out[R].append(tuple(grammar.rule_positions[s] for s in p.refs))
    return out


def is_finite(grammar: Grammar) -> bool:
    """Whether the start has finitely many derivations: no component is cyclic (every rule is reachable, I.D2)."""
    return not any(comp.cyclic for comp in grammar.condensation)


def _bottom_up(grammar: Grammar, value) -> object:
    """`value(children)` at the start of a grammar with finitely many derivations, `children` the values already found
    at the references of each production of the rule at hand."""
    by_rule = _by_rule(grammar)
    found: list = [None] * len(by_rule)
    for comp in grammar.condensation:  # bottom-up, every component a single rule
        R = comp.rules[0]
        found[R] = value([[found[S] for S in refs] for refs in by_rule[R]])
    return found[grammar.start_index]


def largest_size(grammar: Grammar) -> int | None:
    """The largest size of a derivation from the start, None when there is no largest."""
    if not is_finite(grammar):
        return None
    return _bottom_up(grammar, lambda rows: 1 + max(sum(row) for row in rows))


def least_size(grammar: Grammar) -> int:
    """The least size of a derivation from the start: rules are settled in the order of their least sizes, a
    production being ready once every rule it refers to is settled."""
    refs = [tuple(grammar.rule_positions[s] for s in p.refs) for p in grammar.productions]
    rule = grammar.prod_rule.tolist()
    users: list[list[int]] = [[] for _ in grammar.rules]
    for p, row in enumerate(refs):
        for S in row:
            users[S].append(p)
    waits = [len(row) for row in refs]
    size = [1] * len(refs)
    ready = [(1, rule[p]) for p, n in enumerate(waits) if n == 0]
    heapq.heapify(ready)
    settled: set[int] = set()
    while ready:
        n, R = heapq.heappop(ready)
        if R in settled:
            continue
        if grammar.start_index == R:
            return n
        settled.add(R)
        for p in users[R]:
            waits[p] -= 1
            size[p] += n
            if waits[p] == 0:
                heapq.heappush(ready, (size[p], rule[p]))
    raise Refused(f"no derivation starts at {grammar.start!r}")  # a productive grammar never comes here


class Total:
    """The number of derivations from the start of a grammar with finitely many (`is_finite`)."""

    def __init__(self, grammar: Grammar):
        self.grammar = grammar

    @cached_property
    def log10(self) -> float:
        """The number's logarithm to base ten, in floats (`inf` past the largest double)."""

        def add(rows: list[list[float]]) -> float:
            terms = [sum(row) for row in rows]
            top = max(terms)
            return top if math.isinf(top) else top + math.log10(math.fsum(10.0 ** (t - top) for t in terms))

        return _bottom_up(self.grammar, add)

    @cached_property
    def _exact(self) -> int:
        return _bottom_up(self.grammar, lambda rows: sum(math.prod(row) for row in rows))

    def exact(self) -> int:
        """The number itself; `Refused` past `MOST_DIGITS` digits."""
        if self.log10 > MOST_DIGITS:
            raise Refused(f"the grammar has {self} derivations, a number of more than {MOST_DIGITS} digits: it is "
                          "not written out")
        return self._exact

    def reaches(self, n: int) -> bool:
        """Whether there are at least `n` derivations. The logarithms tell where they are apart; else the integer is
        read, about as long as `n`."""
        if n <= 1:
            return True
        asked, margin = math.log10(n), 1e-9 * max(1.0, self.log10)
        if math.isinf(self.log10) or asked < self.log10 - margin:
            return True
        return asked <= self.log10 + margin and n <= self._exact

    def __str__(self) -> str:
        return shown(self._exact) if self.log10 <= SHOWN_DIGITS else _power(self.log10)
