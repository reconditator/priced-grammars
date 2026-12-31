"""Production coverage: avoiding a set of productions, using one, and the time to use them all.

For a finite set `A` of productions the mass of the derivations from `s` that use no production of
`A` is the least solution at `s` of the finishing system read off the law with the terms of `A`'s
productions left out (II.50(a)):

    q_A(R) = Σ_{p∈R, p∉A} P(p|R) Π_S q_A(S)^{c_p(S)},

the kept system of `A`'s complement, unrenormalised; below one at every rule from which some
production of `A` is reachable. The chance that a draw uses `p` is `1 − q_{{p}}(s)`. Under
independent draws the expected number of draws until every production of `A` has been used is the
inclusion–exclusion (II.50(b))

    𝔼 T_A = Σ_{∅ ≠ B ⊆ A} (−1)^{|B|+1} / (1 − q_B(s)),

finite when every production of `A` is used with positive chance from `s`, infinite otherwise; for
one production it is `1/(1 − q_{{p}}(s))`.

## Implements
G100: II.50(a) (the mass, the least solution, below one where `A` is reachable,
the chance of use, positive for every active production) and II.50(b) (the covering
time by inclusion–exclusion; one production). Each is a measurement of the law the pricing
produces (II.50(c)): the solves read the pricing output (at a cut pricing, its cut law's rows on the
full skeleton), nothing is installed and no row is edited.

## Scope
The masses are one certified least solution each (`systems.log_least_solution` at the masked
coefficients). The chance of a use is solved for itself, not as `1 − q`: with `u = 1 − q`,

    u_A(R) = Σ_{p∈R, p∈A} P(p|R) + Σ_{p∈R, p∉A} P(p|R) (1 − Π_S (1 − u_A(S))^{c_p(S)}),

a system whose terms are of the size of `u`, so a production used once in `1e18` draws has a chance, and a
covering time, with its relative digits. On a subcritical law the system has one solution in `[0, 1]`; it is
solved by Newton's method (floating point, not certified). The covering time solves `2^|A| − 1` such
systems, a few seconds in all at the limit `MAX_COVER` on a grammar of a few rules and about an hour on one
of a few thousand productions; it is refused past that limit.
"""

from __future__ import annotations

import math
from collections.abc import Iterable
from itertools import combinations
from typing import Any

import numpy as np
import scipy.sparse as sp

from ..errors import InvalidArgument, SolveFailed, UnknownName, Unrepresentable, WrongType
from ..grammar import Grammar, NamedArray
from ..linear import blocks, resolvent_solve
from ..systems import log_least_solution
from . import common

MAX_COVER = 14  # the largest set whose covering time is computed (2^14 − 1 solves)
USE_STEPS = 100  # Newton steps of the chances of a use (a few are used)
SMALL = 64  # a grammar of at most this many rules is solved as one dense system


def _positions(grammar: Grammar, productions: Any) -> tuple[int, ...]:
    """The positions of the productions named by `productions`: one key `(rule, i)` or an iterable of
    keys; duplicates are read once."""
    if isinstance(productions, tuple) and len(productions) == 2 and isinstance(productions[0], str):
        productions = [productions]
    if isinstance(productions, (str, bytes)) or not isinstance(productions, Iterable):
        raise WrongType(f"productions are a key (rule, i) or an iterable of keys, got {productions!r}")
    found: list[int] = []
    for key in productions:
        if not (isinstance(key, tuple) and len(key) == 2):
            raise WrongType(f"a production is a key (rule, i), got {key!r}")
        key = (key[0], key[1])
        if key not in grammar.production_positions:
            grammar.production(*key)  # raises UnknownName with the available keys
            raise UnknownName(key, grammar.production_positions, "production")
        pos = grammar.production_positions[key]
        if pos not in found:
            found.append(pos)
    return tuple(found)


def _avoidance(priced: Any, avoided: tuple[int, ...]) -> np.ndarray:
    """`q_A(R)` at every rule: the least solution of the finishing system with `A`'s terms left out, read in
    logs; where it is above one half, `1 − u_A(R)` from the chance of a use, which has its last digits."""
    log_coef = np.array(common.log_output(priced), dtype=float)
    log_coef[list(avoided)] = -np.inf
    with np.errstate(under="ignore"):
        q = np.exp(np.minimum(log_least_solution(priced.grammar, log_coef), 0.0))
    u = _Uses(priced)(avoided)
    return np.where(u < 0.5, 1.0 - u, q)


class _Uses:
    """The chances `u_A(R) = 1 − q_A(R)` that a derivation from each rule uses a production of `A`, solved for
    themselves (module doc). One object per pricing: it keeps what every set `A` shares, the references as
    triples (production, rule referenced, how often) and the solver of one Newton step."""

    def __init__(self, priced: Any):
        g = priced.grammar
        self.grammar, self.P, self.rule_of, self.size = g, common.output(priced), g.prod_rule, len(g.rules)
        refs = g.references().tocoo()
        self.p, self.child, self.count = refs.row, refs.col, refs.data.astype(float)
        self.parts = blocks(g) if self.size > SMALL else None

    def _over_children(self, values: np.ndarray) -> np.ndarray:
        """`Σ_S c_p(S) values(S)` at every production."""
        return np.bincount(self.p, self.count * values[self.child], minlength=len(self.P))

    def _newton_step(self, weights: np.ndarray, gap: np.ndarray) -> np.ndarray:
        """`x` with `x = gap + J x`, `J(R, S) = Σ weights` over the references of `S` in productions of `R`."""
        n, rows = self.size, self.rule_of[self.p]
        if self.parts is not None:
            return resolvent_solve(sp.csr_matrix((weights, (rows, self.child)), shape=(n, n)), gap, parts=self.parts)
        return np.linalg.solve(np.eye(n) - np.bincount(rows * n + self.child, weights, n * n).reshape(n, n), gap)

    def _grown(self, rules: np.ndarray, holds) -> np.ndarray:
        """The least set of rules that holds `rules` and every rule with a production where `holds(set)`."""
        while True:
            more = rules | (np.bincount(self.rule_of, holds(rules), minlength=self.size) > 0)
            if np.array_equal(more, rules):
                return rules
            rules = more

    def __call__(self, avoided: Iterable[int]) -> np.ndarray:
        kept = np.ones(len(self.P), dtype=bool)
        kept[list(avoided)] = False
        none = np.zeros(self.size, dtype=bool)
        # the rules with a derivation that avoids A; at the others u = 1, and at a production that references one
        avoiding = self._grown(none, lambda found: kept & (self._over_children(~found) == 0))
        kept &= self._over_children(~avoiding) == 0
        hit = common.row_sum(self.grammar, np.where(kept, 0.0, self.P))
        reaching = self._grown(hit > 0, lambda found: (self.P > 0) & (self._over_children(found) > 0))
        P = np.where(kept, self.P, 0.0)
        u = np.zeros(self.size)
        for _ in range(USE_STEPS):
            log_q = np.log1p(-u)
            log_miss = self._over_children(log_q)
            image = hit + common.row_sum(self.grammar, P * -np.expm1(log_miss))
            weights = (P * np.exp(log_miss))[self.p] * self.count * np.exp(-log_q)[self.child]
            step = self._newton_step(weights, np.where(avoiding, image - u, 0.0))
            new = np.clip(u + step, 0.0, 1.0 - 2.0**-53)
            settled = np.all(np.abs(new - u) <= 1e-9 * new)  # the convergence is quadratic
            u = new
            if settled:
                return np.where(avoiding, np.where(reaching, u, 0.0), 1.0)
        raise SolveFailed("the chances of using the productions did not settle (a law close to critical)")


def avoidance_masses(priced: Any, productions: Any) -> NamedArray:
    """`q_A(R)` at every rule `R`: the mass of the derivations from `R` that use no production of `A`
    (II.50(a), the mass and the least solution).

    The least solution of the finishing system read off the pricing output with the terms of `A`'s
    productions left out, unrenormalised; below one at every rule from which some production of `A`
    is reachable (II.50(a), below one).
    """
    g = priced.grammar
    return g.rule_map(_avoidance(priced, _positions(g, productions)))


def avoidance_mass(priced: Any, productions: Any, start: str | None = None) -> float:
    """`q_A(s)`: the mass of the derivations from `start` that use no production of `A`
    (II.50(a), the mass). `productions` is one key `(rule, i)` or an iterable of keys."""
    g = priced.grammar
    s = common.start_index(g, start)
    return float(_avoidance(priced, _positions(g, productions))[s])


def use_probability(priced: Any, production: Any, start: str | None = None) -> float:
    """`1 − q_{{p}}(s)`: the chance that a draw from `start` applies the production `p` at least once
    (II.50(a), the chance a draw uses a production).

    Positive for every production whose rule `start` reaches through productions of positive
    output; at the grammar's start, every production of an admissible grammar at a share vector
    with no zero share (II.50(a), positive).
    """
    g = priced.grammar
    s = common.start_index(g, start)
    positions = _positions(g, production)
    if len(positions) != 1:
        raise InvalidArgument(f"use_probability reads one production, got {len(positions)}")
    return float(_Uses(priced)(positions)[s])


def _used(priced: Any, s: int) -> np.ndarray:
    """Which productions a draw from `s` applies with positive chance: those of positive output at a
    rule reached from `s` through productions of positive output."""
    g = priced.grammar
    positive = np.isfinite(common.log_output(priced))
    reached = np.zeros(len(g.rules), dtype=bool)
    reached[s] = True
    C = g.references().tocsr()
    frontier = [s]
    while frontier:
        R = frontier.pop()
        for p in np.flatnonzero((g.prod_rule == R) & positive):
            for S in C.indices[C.indptr[p]:C.indptr[p + 1]]:
                if not reached[S]:
                    reached[S] = True
                    frontier.append(int(S))
    return positive & reached[g.prod_rule]


def covering_time(priced: Any, productions: Any, start: str | None = None) -> float:
    """`𝔼 T_A`: the expected number of independent draws from `start` until every production of `A`
    has been used (II.50(b)).

    `Σ_{∅ ≠ B ⊆ A} (−1)^{|B|+1} / (1 − q_B(s))`, the inclusion–exclusion over the nonempty subsets of
    `A`, `q_B` the avoidance mass; `1/(1 − q_{{p}}(s))` for one production (II.50(b), one
    production); `0` for the empty set; `inf` when some production of `A` is never used from `start`.
    One solve per subset, so the time doubles with every production of `A` (module doc); refused past
    `MAX_COVER` productions, and (`Unrepresentable`) when the expected number is past the largest double.
    """
    g = priced.grammar
    s = common.start_index(g, start)
    positions = _positions(g, productions)
    if not positions:
        return 0.0
    used = _used(priced, s)
    if not all(used[p] for p in positions):
        return math.inf
    if len(positions) > MAX_COVER:
        raise InvalidArgument(
            f"covering_time solves one system per subset: {len(positions)} productions is past "
            f"MAX_COVER = {MAX_COVER}")
    uses = _Uses(priced)
    terms = []
    for k in range(1, len(positions) + 1):
        sign = 1.0 if k % 2 else -1.0
        for subset in combinations(positions, k):
            use = float(uses(subset)[s])
            if use < 1 / np.finfo(float).max:
                raise Unrepresentable("the covering time lies past the largest double (1.8e308): a production of the "
                                      "set is used with a smaller chance than its reciprocal can show",
                                      target=math.inf, reached=float(np.finfo(float).max), parameter=math.nan,
                                      refused_at=math.nan)
            terms.append(sign / use)
    return math.fsum(terms)
