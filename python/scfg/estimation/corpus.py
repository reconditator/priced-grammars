"""A corpus of complete derivations and its counts (VI.D1, VI.D2).

A *corpus* is a finite family of complete derivations from the start with tree weights `ω_i > 0`
(unweighted: `ω ≡ 1`; the field is named `omega`). The weights are data-provenance weights (source multiplicity, reliability,
collection time): fixed before any score and never computed from a pricing of the program. From it:

    cnt(p) = Σ_i ω_i · #{nodes of τ_i applying p},        cnt(R) = Σ_{p∈R} cnt(p),
    Γ^Σ(S)   = Σ_i ω_i Σ_{S-nodes u of τ_i} (accumulated charge of the subtree at u),

and `R` is *visited* when `cnt(R) > 0`. `Γ^Σ(S)` is the numerator of the pooled subtree charge
`Γ̂(S) = Γ^Σ(S)/cnt(S)` (VI.D2); it is computed only when a charge is given.

## Implements
VI.D1, VI.D2 (the corpus, its counts, the pooled subtree charge); the cut arm, IV.20(d) (at a component-supplied
charge, charge pooled over pieces, `T^cut`).

## Scope
Complete derivations of the grammar given (every node's production must be one of its productions; a corpus of
the grammar before a structure change, or before a fit that masked, is carried over by `structure.carry_corpus`).
Weights are not checked for provenance: that is the caller's contract (VI.D1). Partial observations
and strings enter through `em.py`, not here.
"""

from __future__ import annotations

from collections.abc import Iterable, Iterator
from dataclasses import dataclass
from typing import Any

import numpy as np

from .._frozen import set_frozen
from ..charge import resolve
from ..derivation import Derivation, of_another_grammar
from ..errors import InvalidArgument, WrongType
from ..grammar import Grammar, NamedArray, ProductionMap
from ..moves.inputs import kind_of, read_grammar, real_number


@dataclass(frozen=True)
class Corpus:
    """Complete derivations `τ_1..τ_n` with tree weights `ω_i > 0` (default all one)."""

    derivations: tuple[Derivation, ...]
    omega: tuple[float, ...]

    def __init__(self, derivations: Iterable[Derivation], omega: Iterable[float] | None = None):
        if not isinstance(derivations, Iterable) or isinstance(derivations, str):
            raise WrongType(f"a corpus is an iterable of derivations (p.sample(n), say), got {kind_of(derivations)}")
        if omega is not None and not isinstance(omega, Iterable):
            raise WrongType(f"tree weights are given one per derivation, got {kind_of(omega)}")
        ds = tuple(derivations)
        ws = tuple(1.0 for _ in ds) if omega is None else tuple(real_number(w, "a tree weight") for w in omega)
        if len(ws) != len(ds):
            raise InvalidArgument(f"{len(ds)} derivations but {len(ws)} weights")
        if not all(np.isfinite(w) and w > 0 for w in ws):
            raise InvalidArgument("tree weights must be positive and finite")
        for d in ds:
            if not isinstance(d, Derivation):
                raise InvalidArgument(f"a corpus holds Derivation values, got {d!r}")
        set_frozen(self, derivations=ds, omega=ws)

    @classmethod
    def of(cls, data: "Corpus | Iterable[Derivation]") -> "Corpus":
        """A `Corpus` as given, or an unweighted one from an iterable of derivations."""
        return data if isinstance(data, Corpus) else cls(data)

    def __len__(self) -> int:
        return len(self.derivations)


@dataclass(frozen=True, eq=False)
class Counts:
    """`cnt(p)` per production (array in the grammar's order), the total weight `Σ ω_i`, and `Γ^Σ(S)` per rule.

    `subtree_charge` is None unless the counts were taken at a charge.
    """

    grammar: Grammar
    array: np.ndarray
    total_weight: float
    subtree_charge: np.ndarray | None = None

    @property
    def production(self) -> ProductionMap:
        """The counts by name: `production[rule, i]`."""
        return self.grammar.production_map(self.array)

    @property
    def rule(self) -> NamedArray:
        """`cnt(R) = Σ_{p∈R} cnt(p)`."""
        return self.grammar.rule_map(np.bincount(self.grammar.prod_rule, self.array, minlength=len(self.grammar.rules)))

    def visited(self) -> np.ndarray:
        """Boolean per rule: `cnt(R) > 0`."""
        return self.rule.array > 0


def counts(grammar: Grammar, corpus: "Corpus | Iterable[Derivation]", charge: Any = None) -> Counts:
    """The production counts of a corpus on `grammar`; with `charge`, also the pooled subtree charge
    `Γ^Σ(S)`. `charge` is read like every charge argument (`charge.resolve`): a family (`StepCharge()`,
    `UnitCharge()`, ...), a fixed positive charge (an array or `{(rule, i): value}`); None counts only.
    At a component-supplied charge (a cut pricing, II.D13) `Γ^Σ(S)` is the PIECE charge `Γ^{Σ,cut}(S)`: the
    charge summed over the nodes of each subtree reached without crossing a component boundary (the
    cut arm, IV.20(d)); its float view is 0 where the charge lies below the smallest double."""
    if charge is None:
        return tally(grammar, corpus, None)
    resolved = resolve(charge, grammar)
    return tally(grammar, corpus, np.asarray(resolved.values, dtype=float), pieces=resolved.cut)


def tally(grammar: Grammar, corpus: "Corpus | Iterable[Derivation]", gamma: np.ndarray | None,
          pieces: bool = False) -> Counts:
    """`counts` at a charge given as an array (or None): `Γ^Σ(S)` over whole subtrees, or over pieces
    when `pieces` (the cut reading, IV.20(d))."""
    grammar = read_grammar(grammar)
    corpus = Corpus.of(corpus)
    positions = grammar.production_positions
    cnt = np.zeros(len(grammar.productions))
    pooled = None if gamma is None else np.zeros(len(grammar.rules))
    for d, weight in zip(corpus.derivations, corpus.omega):
        if d.rule != grammar.start:
            raise InvalidArgument(f"a corpus derivation starts at {d.rule!r}, not at the start {grammar.start!r}")
        for node, acc in _subtree_charges(d, grammar, gamma, pieces):
            k = positions[node.production.key]
            cnt[k] += weight
            if pooled is not None:
                pooled[grammar.prod_rule[k]] += weight * acc
    return Counts(grammar, cnt, float(sum(corpus.omega)), pooled)


def _subtree_charges(
    root: Derivation, grammar: Grammar, gamma: np.ndarray | None, pieces: bool = False
) -> Iterator[tuple[Derivation, float]]:
    """Each node of `root` (children before parents) with the accumulated charge of its subtree (of
    its piece when `pieces`: a child in another component adds nothing to its parent, II.D13).

    The charge is 0 when no charge is given. Iterative: derivations can be deeper than the recursion limit.
    """
    home = dict(zip(grammar.rules, grammar.component_of)) if pieces else {}  # rule -> its component
    stack: list[list] = [[root, 0, 0.0]]  # node, next child, charge of the children so far
    while stack:
        top = stack[-1]
        node, k, below = top
        if k < len(node.children):
            top[1] += 1
            stack.append([node.children[k], 0, 0.0])
            continue
        stack.pop()
        key = node.production.key
        if key not in grammar.production_positions or grammar.production(*key) != node.production:
            raise InvalidArgument(of_another_grammar(grammar, node.production))
        total = below + (0.0 if gamma is None else float(gamma[grammar.production_positions[key]]))
        if stack and not (pieces and home[stack[-1][0].production.rule] != home[node.production.rule]):
            stack[-1][2] += total
        yield node, total
