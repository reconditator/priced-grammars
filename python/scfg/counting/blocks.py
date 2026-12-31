"""The size strata split into blocks of equal mass: per rule and size, how many derivations carry each mass.

A derivation's mass `P(τ) = Π_{p∈τ} P(p|R_p)` is fixed by how many times it uses each production
value: group the productions by their value of `P` (equal floats, one *value class* each) and the
mass of `τ` is `Π_v v^{e_v(τ)}`, `e(τ)` the vector of its uses per class. Within a size the
derivations with one exponent vector form a *block*: every derivation of the block has the same
mass, so within the block the size law `P(· | n)` is uniform. The block table holds, per rule `R` and
size `n`, the exact number of derivations of each block, by the same recursion as the size strata (II.24),

    T^R_n = Σ_{p∈R} x^{e(p)} · Σ_{n_1+…+n_k = n−1} Π_i T^{S_i}_{n_i},

in the semiring of polynomials in one variable per value class (a block is a monomial, its count the
coefficient). A base whose size strata have few blocks is *block-uniform*: the flat law at any parameter
(one block per size), and a law whose rows put one value on the productions that matter — V.22's
grammar at any base has two blocks per size (`A`'s one derivation and `B`'s). Such a base is read
exactly by the sweep's exact repeat measure (`sweep.staleness.BlockStaleness`) and its heavy mass in
closed form (`SizeTables.heavy_mass`, which also runs without blocks).

## Implements
II.24 (the recursion) in the monomial semiring; the within-size law per block that V.D14's staleness
and V.D19's heavy mass read.

## Scope
Exact integer counts; masses are formed in logs from the exponent vectors (`math.fsum`, so a block's
log mass is correct to a few roundings of its size). Two blocks whose masses are equal as reals but
whose exponent vectors differ are kept apart (still exact: each block is uniform). The number of
blocks per entry is capped (`max_blocks`): past it the table is refused (`Refused`), the base is not
block-uniform enough to be read this way, and the exact repeat measure has no route there. The fill is
pure Python, `O(pairs · H² · B²)` for `B` blocks per entry: a tool for small grammars and witnesses.
"""

from __future__ import annotations

import math
from collections import defaultdict

import numpy as np

from ..errors import OutOfRange, Refused
from ..grammar import Grammar
from ..maps import refuse_nan

Block = tuple[int, ...]  # uses per value class


class BlockTables:
    """`T^R_n` as `{block: count}` per rule and size to a growing horizon (module docstring).

    `grammar`, the law `P` (or its logs `log_P`, which carry entries below the smallest double),
    `max_blocks` the cap on the blocks of one entry. `blocks(rule, n)` gives `(log_count, log_mass)`
    arrays over the blocks of size `n`, `log_mass` the mass `P(τ)` of ONE derivation of the block.
    """

    def __init__(self, grammar: Grammar, P: np.ndarray | None = None, horizon: int = 0,
                 log_P: np.ndarray | None = None, max_blocks: int = 256):
        if log_P is None:
            with np.errstate(divide="ignore"):
                log_P = np.log(np.asarray(P, dtype=float))
        self.grammar = grammar
        refuse_nan(log_P, "the block tables' law")
        self.log_P = np.array(log_P, dtype=float)
        self.max_blocks = int(max_blocks)
        values, cls = np.unique(self.log_P, return_inverse=True)
        self.log_values = values  # one per value class
        V = len(values)
        self._unit = [tuple(1 if i == c else 0 for i in range(V)) for c in cls.reshape(-1)]
        self._kids = [[grammar.rule_positions[s] for s in p.refs] for p in grammar.productions]
        self._by_rule = [[] for _ in grammar.rules]
        for i, r in enumerate(grammar.prod_rule):
            self._by_rule[int(r)].append(i)
        self._T: list[list[dict[Block, int]]] = [[{}] for _ in grammar.rules]  # size 0: none
        # suffix tables: (production, child j) -> per total size m, the children j.. as {block: count}
        self._S: dict[tuple[int, int], list[dict[Block, int]]] = {
            (p, j): [] for p, kids in enumerate(self._kids) for j in range(len(kids) + 1)
        }
        self.horizon = 0
        from ..sample import whole_number

        self.extend(whole_number(horizon, "the horizon"))

    # -- the fill -------------------------------------------------------------------------------

    def extend(self, horizon: int) -> None:
        """Fill sizes `horizon_old + 1, …, horizon` (each reads sizes below it only)."""
        for n in range(self.horizon + 1, int(horizon) + 1):
            try:
                self._step(n)
            except BaseException:  # a refused size leaves no entry behind: a later call fills it afresh
                for suffix in self._S.values():
                    del suffix[n - 1:]
                for table in self._T:
                    del table[n:]
                raise
            self.horizon = n

    def _step(self, n: int) -> None:
        m = n - 1
        V = len(self.log_values)
        zero = tuple([0] * V)
        # the suffix tables at total size m (they read sizes ≤ m of the rules, all filled)
        for p, kids in enumerate(self._kids):
            k = len(kids)
            self._S[(p, k)].append({zero: 1} if m == 0 else {})
            for j in range(k - 1, -1, -1):
                out: dict[Block, int] = defaultdict(int)
                child, after = self._T[kids[j]], self._S[(p, j + 1)]
                for a in range(1, m + 1):
                    left, right = child[a], after[m - a]
                    if not left or not right:
                        continue
                    for b1, c1 in left.items():
                        for b2, c2 in right.items():
                            out[_add(b1, b2)] += c1 * c2
                self._S[(p, j)].append(self._capped(dict(out), p, n))
        for R, prods in enumerate(self._by_rule):
            out = defaultdict(int)
            for p in prods:
                for b, c in self._S[(p, 0)][m].items():
                    out[_add(b, self._unit[p])] += c
            self._T[R].append(self._capped(dict(out), R, n, rule=True))

    def _capped(self, table: dict[Block, int], where: int, n: int, rule: bool = False) -> dict[Block, int]:
        if len(table) > self.max_blocks:
            what = self.grammar.rules[where] if rule else f"production {self.grammar.productions[where].key}"
            raise Refused(f"the size strata of {what} at size {n} split into {len(table)} blocks of equal mass, past "
                          f"the cap {self.max_blocks}: the base is not read block by block")
        return table

    # -- readings -------------------------------------------------------------------------------

    def table(self, rule: str, n: int) -> dict[Block, int]:
        """`{block: count}` of the derivations of `rule` of size `n` (exact)."""
        if n < 0:
            raise OutOfRange(f"a size is at least 0, got {n}")
        if n > self.horizon:
            raise OutOfRange(f"the block tables reach size {self.horizon}, not {n}")
        return self._T[self.grammar.rule_index(rule)][n]

    def log_block_mass(self, block: Block) -> float:
        """`ln P(τ)` of one derivation of the block, `Σ_v e_v ln v`."""
        return math.fsum(e * float(v) for e, v in zip(block, self.log_values) if e)

    def blocks(self, rule: str, n: int) -> tuple[np.ndarray, np.ndarray]:
        """`(ln count, ln mass of one derivation)` per block of `rule` at size `n` (empty if none)."""
        t = self.table(rule, n)
        if not t:
            return np.zeros(0), np.zeros(0)
        keys = list(t)
        return (np.array([_log_int(t[b]) for b in keys]), np.array([self.log_block_mass(b) for b in keys]))

    def most_blocks(self, rule: str) -> int:
        """The largest number of blocks of `rule` at one size up to the horizon."""
        return max((len(t) for t in self._T[self.grammar.rule_index(rule)]), default=0)


def _add(a: Block, b: Block) -> Block:
    return tuple(x + y for x, y in zip(a, b))


def _log_int(c: int) -> float:
    """`ln c` for a positive Python integer of any size."""
    if c < 1 << 1000:
        return math.log(c)
    shift = c.bit_length() - 900
    return math.log(c >> shift) + shift * math.log(2)
