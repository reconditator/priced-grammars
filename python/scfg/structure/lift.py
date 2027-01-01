"""LIFT (VII.D7): one new production per block, rewriting the block's root rule directly
to the block's frontier.

A `Block` is a fragment of a derivation: a production and, for some of its references, sub-blocks;
the references not given are the frontier's references. `Block.from_derivation(d, depth)` takes the top of
a derivation. Lifting a set of blocks adds to each root rule one production per block (in the order
given; one fragment given twice is one block, VII.7(d)), whose body is the frontier (tokens kept,
the remaining children as references) and whose data is the block's: its costs summed, no label.
The family charges it on its own content like every production (VII.D3(a)); it is admitted at an
equal share — share one, every row rescaled to its new count (VII.D20). No lift is ever refused
(VII.7(a)). The record is the lifted productions' keys; the inverse masks them (UNMASK restores
them), and at KEEP the round trip returns the original shares (VII.35(b)).

*Chain lifts* (VII.D7, VII.7(d)). On a lifted grammar, `Lift(blocks, through=earlier)` (the earlier
lift's `Change` or record) reads every block through the earlier lift: each lifted production in a
block is expanded into its base fragment, so a block is compared as the base fragment it stands for.
Two blocks with the same expansion are ONE production, and a block whose expansion was already lifted
adds nothing (it is that production). The record maps every lifted production of the result to its
base fragment, so a later chain lift reads through this one. Without `through` a block is lifted as
given (a lifted production in it is read as an ordinary production).

`equal_share_radius(priced)` is the spectral radius `ρ(M)` of the mean matrix at equal shares on `priced`'s skeleton
and charge (the reading at another share vector is `priced.with_shares(m).spectral_radius()`), and
`selection_radius(priced, shares)` is the selection bound `ρ_sel(G[ℬ], m) = max_sel ρ(E_{sel,m})` (I.D15; the
library's `PricedGrammars.Skeleton.selectionBound`) at any share vector `m` (KEEP's vector by default, the shares
`priced` carries): it reads the skeleton and the shares only, not the charge. VII.40′ holds at every share vector:
(a) `ρ(M) ≤ κ(G[ℬ], m) ≤ ρ_sel(G[ℬ], m) < 1` at every positive charge (`PricedGrammars.Book.ChapterVII.liftGraph_chargeCeiling_of_isShareVector`;
at equal shares `PricedGrammars.Book.ChapterVII.liftGraph_chargeCeiling`, G6's), (b) one ceiling serves every lift within a finite
budget of blocks, whatever their orders, at every fixed `m` and at KEEP (`PricedGrammars.Book.ChapterVII.budget_chargeCeiling_liftKeepShares`), and, on a grammar
with a cyclic component, no ceiling below one is uniform over share vectors. The ceilings `κ` themselves are not computed: `ρ(M)` is read below
them and `ρ_sel` above.

*The base law read through a lift* (VII.30, G72). `lift_divergence_bounds(base, lifted, mu)` reads, from
the lift record (each lifted production expanded to its base fragment) and the measure modules: (a)/(b)
the visit-weighted row divergence `KL(ι_* P ‖ μ)` on `G[ℬ]`, the pricing-form bound on `KL(P ‖ (ex_ℬ)_* μ)`;
(e) the other direction, sandwiched: the cross-reading `C(μ ‖ P) = 𝔼_μ[−ln P(ex_ℬ τ)]` (linear in `μ`'s
expected uses with each lifted production expanded to its block), the entropy `H(μ)`, the bracket
`Δ = C − H`, the expected base size `𝔼_μ|ex_ℬ τ|`, and the two computable outer bounds
`max(Δ, 0) ≤ KL((ex_ℬ)_* μ ‖ P) ≤ Δ + ln(1 + |ℬ|)·𝔼_μ|ex_ℬ τ|` (the book's theorems `PricedGrammars.Book.ChapterVII.lift_expandedDivergence_lower`,
`PricedGrammars.Book.ChapterVII.lift_expandedDivergence_crude`; Lean `PricedGrammars.BlockLift.lift_expandedDivergence_lower`,
`PricedGrammars.BlockLift.lift_expandedDivergence_crude`). The middle bound
`Δ + 𝔼_μ[ln #seg(ex_ℬ τ)]` (`PricedGrammars.Book.ChapterVII.lift_expandedDivergence_upper`, `PricedGrammars.BlockLift.lift_expandedDivergence_upper`)
has no pricing form; `segmentation_count(lifted, σ)` counts `#seg(σ)`, the derivations of `G[ℬ]` that expand
to the base derivation `σ`, at most `(1 + |ℬ|)^{|σ|}` (`PricedGrammars.Book.ChapterVII.fiber_finite_ncard_le`,
`PricedGrammars.BlockLift.fiber_finite_ncard_le`). The exact `KL((ex_ℬ)_* μ ‖ P)` is
`Δ + H(μ | ex_ℬ)`, `H(μ | ex_ℬ)` the conditional entropy of the segmentation, for `μ` of finite
entropy and finite expected base size
(`PricedGrammars.Book.ChapterVII.lift_expandedDivergence_identity`); the outer bounds are for a
caller who does not compute that entropy. All values are float readings.

## Implements
VII.D7 (block, lift, frontier, data), VII.6(c), VII.7(a) (G32: never refused), VII.13(a),
VII.7(d) (chains reduce to base blocks), VII.35(b),(c) (KEEP: shortcuts at one; no LAW), VII.37(a),
VII.30(a),(b),(e) (G72: the two directions of the base law read through a lift), VII.40, VII.40′ (G84: the selection
bound above the ceilings, at every share vector).

*The maps and the emphasis* (VII.7(e), VII.D3(c)). `expand(change, τ′)` is `ex_ℬ` (`Change.back` of a
lift): every lifted node replaced by its base fragment, the frontier children at the fragment's frontier
references (VII.7(e)); `embed(change, τ)` is the block-free embedding `ι` (`Change.forward`). The
expansion-neutral emphasis `expansion_neutral_emphasis(change)` is `ln(Σ_{u∈𝔟} γ′(p_u)/γ′(p_𝔟))` at each
lifted production and zero elsewhere, `γ′` the charge of `G[ℬ]` (VII.7(e), the expansion-neutral
emphasis; VII.28(c), the lift): re-charged by it, the accumulated charge of a derivation of `G[ℬ]` is
that of its expansion. A lift's altered rules are the root rules of its blocks.

*The budget's ceiling* (VII.40(b), VII.40′(b)). `budget_ceiling(priced, blocks=B, max_order=K)` reads `ρ_sel(G[ℬ], m)`
over every set `ℬ` of at most `B` blocks of order at most `K` (every fragment of a derivation from the
start, VII.D7), at equal shares on `G[ℬ]` or at KEEP's vector from the shares `priced` carries (old rows
`m`, each lifted production at one): `ρ_sel` reads only production counts, shares and referenced rule sets,
so it takes finitely many values and the largest, `κ_B(G)` (resp. `κ_B(G, m)`), is one ceiling below one for
the whole budget (VII.40(b), at KEEP). The search over block orders is bounded by
`max_order`: `budget_ceiling` is `κ_B` restricted to block orders at most `max_order`, a lower bound on the `κ_B` of
VII.40(b), which reads every order.

## Scope
No law-keeping vector (VII.35(c)): a lift adds derivations the old law gives probability zero.
Under a fixed positive charge a lifted production takes its value from `new_charge` (else refused).
The ceiling `κ(G[ℬ], m)` of VII.40′(a) itself is not computed here (`moves.charge_ceiling`); `ρ_sel`, which bounds it
above, is, by policy iteration (`moves.selection_bound`).
`lift_divergence_bounds` takes `μ` a pricing output on the lifted skeleton (finite entropy and expected
size, as VII.30(e) asks), and a chain lift read through its earlier lifts (`through`), so that the
record's fragments are base fragments of `base`.
"""

from __future__ import annotations

import math
from collections.abc import Callable, Iterable, Iterator, Mapping, Sequence
from dataclasses import dataclass, field
from typing import Any

import numpy as np

from .._frozen import set_frozen
from ..chart import shares_array
from ..derivation import Derivation
from ..errors import InvalidArgument, Refused, WrongType
from ..grammar import Grammar, Production, ProductionKey, Ref
from ..measure.common import divergence_terms, row_divergence, row_sum
from ..measure.entropy import entropy
from ..measure.visitation import production_visits, visits
from ..priced import PricedGrammar, priced_of
from ..sample import whole_number
from .change import Change, Skeleton, StructureChange, node_of, one_production, production_entry, relabel_back
from .mask import Mask
from .policy import pricing


@dataclass(frozen=True, eq=False)
class Block:
    """A fragment: production `production` and sub-blocks at some of its references (VII.D7).

    `children` maps a reference (its position among the references, from 0) to the block below it, one block at a
    reference; give it as a dict, it is stored as sorted pairs. Two blocks are equal when they have the same
    productions at the same places.
    """

    production: ProductionKey
    children: tuple[tuple[int, "Block"], ...] = ()

    def __init__(self, production: ProductionKey, children: Mapping[int, "Block"] | Iterable = ()):
        production = one_production(production, "Block")
        pairs = list(children.items() if isinstance(children, Mapping) else children)
        for k, b in pairs:
            if isinstance(k, bool) or not isinstance(k, (int, np.integer)) or k < 0:
                raise InvalidArgument(f"block: a child sits at a reference 0, 1, ... of {production!r}, not at {k!r}")
            if not isinstance(b, Block):
                raise WrongType(f"block: the child at reference {k} of {production!r} is a Block, got {type(b).__name__}")
        at = [int(k) for k, _ in pairs]
        if len(set(at)) < len(at):
            twice = next(k for k in at if at.count(k) > 1)
            raise InvalidArgument(f"block: two blocks at reference {twice} of {production!r}; a reference holds one")
        set_frozen(self,
                   production=production,
                   children=tuple(sorted(((int(k), b) for k, b in pairs), key=lambda pair: pair[0])))

    def nodes(self) -> Iterator["Block"]:
        """The block and every block below it, in preorder."""
        stack = [self]
        while stack:
            b = stack.pop()
            yield b
            stack.extend(c for _, c in reversed(b.children))

    def _key(self) -> tuple:
        return tuple((b.production, tuple(k for k, _ in b.children)) for b in self.nodes())

    def __eq__(self, other: object) -> bool:
        return isinstance(other, Block) and self._key() == other._key()

    def __hash__(self) -> int:
        return hash(self._key())

    @property
    def order(self) -> int:
        """`|𝔟|`: the number of nodes."""
        return sum(1 for _ in self.nodes())

    @property
    def rule(self) -> str:
        """The root rule."""
        return self.production[0]

    @classmethod
    def from_derivation(cls, derivation: Derivation, depth: int | None = None) -> "Block":
        """The nodes of `derivation` down to `depth` levels below the root (all when None)."""
        if depth is not None:
            depth = whole_number(depth, "Block: the depth (None for the whole derivation)")
        order, stack = [], [(derivation, 0)]
        while stack:
            node, level = stack.pop()
            below = node.children if depth is None or level < depth else ()
            order.append((node, len(below)))
            stack.extend((c, level + 1) for c in reversed(below))
        built: list[Block] = []  # finished sub-blocks; the top is the leftmost pending child
        for node, count in reversed(order):
            built.append(cls(node.production.key, {k: built.pop() for k in range(count)}))
        return built[0]

    def frontier(self, grammar: Grammar) -> tuple[list[Any], float]:
        """The frontier body (tokens and references, in order) and the summed cost; checked on `grammar`."""
        body: list[Any] = []
        costs: list[float] = []
        stack: list[Any] = [self]  # what is still to be read: tokens, frontier references and blocks
        while stack:
            s = stack.pop()
            if not isinstance(s, Block):
                body.append(s)
                continue
            p, inner, ref = _production(s, grammar), dict(s.children), 0
            costs.append(p.cost)
            below: list[Any] = []
            for x in p.body:
                below.append(inner.get(ref, x) if isinstance(x, Ref) else x)
                ref += isinstance(x, Ref)
            stack.extend(reversed(below))
        return body, math.fsum(costs)


def _production(block: Block, grammar: Grammar) -> Production:
    """The production at the root of `block`, its sub-blocks checked to sit at references that hold their rules."""
    p = grammar.production(*block.production)
    for k, b in block.children:
        if k >= len(p.refs) or b.rule != p.refs[k]:
            raise InvalidArgument(f"block: reference {k} of {p.key} does not hold rule {b.rule!r}")
    return p


def _folded(block: Block, grammar: Grammar, node: Callable[[Block, list], Any], frontier: Callable[[int], Any]) -> Any:
    """`block` read from its leaves up: `node(b, values)` at each node, one value per reference of its production,
    and `frontier(j)` at the `j`-th reference on the frontier (numbered from the left)."""
    order: list[tuple[Block, list, list, int]] = []
    result: list[Any] = [None]
    count = 0
    stack: list[tuple[Block | None, list, int]] = [(block, result, 0)]
    while stack:
        b, above, place = stack.pop()
        if b is None:
            above[place] = frontier(count)
            count += 1
            continue
        inner = dict(b.children)
        values: list[Any] = [None] * len(_production(b, grammar).refs)
        order.append((b, values, above, place))
        stack.extend((inner.get(k), values, k) for k in reversed(range(len(values))))
    for b, values, above, place in reversed(order):
        above[place] = node(b, values)
    return result[0]


@dataclass(frozen=True)
class LiftRecord:
    """The productions this lift added (what the inverse masks: VII.D2's data, "they are
    tagged") and, beyond it, every lifted production of the result with its base fragment — kept so
    that a later chain lift can read blocks through this one (VII.7(d))."""

    lifted: tuple[ProductionKey, ...]
    blocks: tuple[Block, ...]
    fragments: Mapping[ProductionKey, Block] = field(default_factory=dict)


def expanded(block: Block, fragments: Mapping[ProductionKey, Block], grammar: Grammar) -> Block:
    """`ex_ℬ(𝔟)`: every lifted production in `block` replaced by its base fragment (VII.7(d))."""
    def node(b: Block, below: list) -> Block:
        children = {k: c for k, c in enumerate(below) if c is not None}
        fragment = fragments.get(b.production)
        if fragment is None:
            return Block(b.production, children)
        return _folded(fragment, grammar, _placed, children.get)

    return _folded(block, grammar, node, lambda j: None)


def _placed(b: Block, below: list) -> Block:
    """`b` with the blocks `below` at its references (None: the reference stays on the frontier)."""
    return Block(b.production, {k: c for k, c in enumerate(below) if c is not None})


@dataclass(frozen=True)
class Lift(StructureChange):
    """Lift the blocks: one new production per distinct block at its root rule (VII.D7); `through`
    is an earlier lift (its `Change` or `LiftRecord`) that chain blocks are read through."""

    # VII.D23: the block lift
    recorded = (
        "PricedGrammars.BlockLift.liftRecorded",
    )

    blocks: tuple[Block, ...]
    through: LiftRecord | None = None

    def __init__(self, blocks: Block | Iterable[Block], through: Any = None):
        if isinstance(blocks, (str, bytes)) or not isinstance(blocks, (Block, Iterable)):
            raise WrongType(f"Lift: the blocks are a Block or a list of Blocks, got {blocks!r}")
        blocks = (blocks,) if isinstance(blocks, Block) else tuple(blocks)
        for b in blocks:
            if not isinstance(b, Block):
                raise WrongType(f"Lift: every block is a Block, e.g. Block(('expr', 0), {{1: Block(('term', 0))}}), got {b!r}")
        record = getattr(through, "record", through)
        if record is not None and not isinstance(record, LiftRecord):
            raise InvalidArgument("Lift: `through` is an earlier lift's Change or LiftRecord")
        set_frozen(self, blocks=tuple(dict.fromkeys(blocks)), through=record)

    def skeleton(self, grammar: Grammar) -> Skeleton:
        fragments = dict(self.through.fragments) if self.through is not None else {}
        for key in fragments:
            grammar.production(*key)  # the earlier lift's productions must be here
        blocks = []
        for b in self.blocks:
            base = expanded(b, fragments, grammar)
            if base not in blocks and base not in fragments.values():
                blocks.append(base)
        rules = {R: [production_entry(p.body, p) for p in grammar.rule(R)] for R in grammar.rules}
        added: dict[str, int] = {}
        for b in blocks:
            if b.order < 2:
                raise InvalidArgument(f"{self.describe()}: a block has at least two nodes, got {b}")
            body, cost = b.frontier(grammar)
            rules[b.rule].append((body, {"cost": cost, "label": None}))
            added[b.rule] = added.get(b.rule, 0) + 1
        new = Grammar(rules, start=grammar.start)
        lifted, correspondence = [], []
        for R in grammar.rules:
            n = len(grammar.rule(R))
            correspondence += [(grammar.production_positions[(R, i)],) for i in range(n)]
            correspondence += [()] * added.get(R, 0)
        position = {R: len(grammar.rule(R)) for R in grammar.rules}
        for b in blocks:
            lifted.append((b.rule, position[b.rule]))
            fragments[lifted[-1]] = b
            position[b.rule] += 1
        record = LiftRecord(tuple(lifted), tuple(blocks), fragments)
        return Skeleton(new, record, tuple(correspondence))

    def inverse(self, record: LiftRecord) -> Mask:
        return Mask(record.lifted)

    def altered(self, record: LiftRecord) -> frozenset[str]:
        """The root rules of the lifted blocks: the rows a lift alters."""
        return frozenset(b.rule for b in record.blocks)

    def back_map(self, result: Change, derivation: Derivation) -> Derivation:
        """`ex_ℬ`: every lifted node replaced by its base fragment (VII.7(e))."""
        fragments = result.record.fragments
        old = result.applied_to().grammar
        what = f"{self.describe()}: expand"

        def special(node: Derivation, go: Any) -> Derivation | None:
            block = fragments.get(node.production.key)
            if block is None:
                return None
            children = [go(c) for c in node.children]
            return _folded(block, old, lambda b, below: node_of(old.production(*b.production), below, what),
                           children.__getitem__)

        return relabel_back(result, derivation, special)


def equal_share_radius(priced: PricedGrammar) -> float:
    """`ρ(M)` at equal shares on `priced`'s skeleton and charge (VII.40(a) bounds it below one; at
    equal shares the ceiling is G6's)."""
    return pricing(priced, "equal_share_radius").with_shares(None).spectral_radius()


def selection_radius(priced: PricedGrammar, shares: Any = None) -> float:
    """`ρ_sel(G[ℬ], m)`, the selection bound (I.D15) on `priced`'s skeleton at the share vector `shares` (None: the
    shares `priced` carries, e.g. KEEP's vector on a lift's result): the largest radius when every production selects
    one of the rules it references. It reads the skeleton and the shares, not the charge, and bounds the radius at
    every positive charge: `ρ(M) ≤ κ(G[ℬ], m) ≤ ρ_sel(G[ℬ], m) < 1` (VII.40′(a)). The radius it bounds is
    `priced.spectral_radius()`; the ceiling `κ` between them is `scfg.moves.charge_ceiling`. A float reading, by policy
    iteration (`scfg.moves.selection_bound`, which also returns a selection that attains it and an upper end).

    Lean: `PricedGrammars.Skeleton.selectionBound`;
    `PricedGrammars.Book.ChapterVII.liftGraph_chargeCeiling_of_isShareVector`. VII.40′(b) bounds it over a finite budget
    of lifts by one ceiling (`budget_ceiling`), at every fixed `m` and at KEEP
    (`PricedGrammars.Book.ChapterVII.budget_chargeCeiling_liftKeepShares`)."""
    priced = pricing(priced, "selection_radius")
    m = priced.shares.array if shares is None else shares_array(priced.grammar, shares)
    return _selection_bound(priced.grammar, m)


@dataclass(frozen=True)
class LiftDivergence:
    """The two directions of the base law read through a lift (VII.30), float readings, in nats.

    - `forward`: `KL(ι_* P ‖ μ)`, the visit-weighted row divergence on `G[ℬ]` of the base rows from `μ`'s
      (VII.30(b)), an upper bound on `KL(P ‖ (ex_ℬ)_* μ)` (VII.30(a));
    - `cross`: `C(μ ‖ P) = 𝔼_μ[−ln P(ex_ℬ τ)]`; `entropy`: `H(μ)`; `bracket`: `Δ = C − H`;
    - `expected_base_size`: `𝔼_μ|ex_ℬ τ|`; `blocks`: `|ℬ|`, the lifted productions read against the base;
    - `lower = max(Δ, 0)` and `crude_upper = Δ + ln(1 + |ℬ|)·𝔼_μ|ex_ℬ τ|`, the two computable outer bounds
      of VII.30(e) on `KL((ex_ℬ)_* μ ‖ P)`.
    """

    forward: float
    cross: float
    entropy: float
    bracket: float
    expected_base_size: float
    blocks: int
    lower: float
    crude_upper: float


def _block_nodes(block: Block) -> list[ProductionKey]:
    return [b.production for b in block.nodes()]


def _fragments_against(base: Grammar, lifted_grammar: Grammar, record: Any) -> dict[ProductionKey, Block]:
    fragments = dict(getattr(record, "fragments", {}) or {})
    base_keys = {p.key for p in base.productions}
    for p in lifted_grammar.productions:
        if p.key in fragments:
            if not all(k in base_keys for k in _block_nodes(fragments[p.key])):
                raise InvalidArgument("lift_divergence_bounds: a lifted production's fragment is not a base "
                                      "fragment of `base`; read a chain lift through its earlier lifts (through=)")
        elif p.key not in base_keys or base.production(*p.key).body != p.body:
            raise InvalidArgument(f"lift_divergence_bounds: production {p.key} of the lifted skeleton is neither "
                                  "a base production of `base` nor one the lift record expands")
    return fragments


def lift_divergence_bounds(base: PricedGrammar, lifted: Any, mu: PricedGrammar | None = None) -> LiftDivergence:
    """VII.30(a),(b),(e) read from the lift record: see `LiftDivergence`.

    `base` is the priced grammar `P` lifted; `lifted` the `Change` the lift returned (its record expands
    each lifted production to its base fragment); `mu` a pricing on the lifted skeleton (default:
    `lifted.priced`). `C(μ ‖ P) = Σ_k t_μ(k) Σ_{p ∈ ex(k)} (−ln P(p))` and `𝔼_μ|ex_ℬ τ| = Σ_k t_μ(k)|ex(k)|`,
    `t_μ` the expected uses (`measure.production_visits`); `H(μ)` is `measure.entropy`; `KL(ι_* P ‖ μ)` is
    `Σ_R v^P(R) Σ_{p ∈ R} P(p|R) ln(P(p|R)/μ(p|R))` with `v^P` the base visits (`measure.visits`). It and
    `Δ = Σ_R v^μ(R) Σ_{k ∈ R} μ(k|R) ln(μ(k|R)/Π_{p ∈ ex(k)} P(p))` are summed row by row without the cancelling of near
    terms, so they keep their digits where `μ` is near the base law. The two outer bounds hold at every block set, `μ` not necessarily strictly positive.

    Lean: `PricedGrammars.Book.ChapterVII.lift_expandedDivergence_lower` (`max(Δ, 0) ≤ KL`),
    `PricedGrammars.Book.ChapterVII.lift_expandedDivergence_crude` (`KL ≤ Δ + ln(1 + |ℬ|)·𝔼_μ|ex_ℬ τ|`), on
    `PricedGrammars.BlockLift.lift_expandedDivergence_lower` and
    `PricedGrammars.BlockLift.lift_expandedDivergence_crude`."""
    base = pricing(base, "lift_divergence_bounds")
    record = getattr(lifted, "record", None)
    mu = priced_of(lifted if mu is None else mu)
    if not isinstance(record, LiftRecord) or not isinstance(mu, PricedGrammar):
        raise InvalidArgument("lift_divergence_bounds: pass the Change a lift returned (and a pricing mu on its skeleton)")
    if mu.grammar != lifted.priced.grammar:
        raise InvalidArgument("lift_divergence_bounds: mu is not a pricing on the lifted skeleton")
    g, gl = base.grammar, mu.grammar
    fragments = _fragments_against(g, gl, record)
    log_P = dict(zip((p.key for p in g.productions), base.probabilities.log))
    log_expanded = np.empty(len(gl.productions))  # ln Π_{p ∈ ex(k)} P(p)
    uses = production_visits(mu).array
    cross = size = 0.0
    for k, (t, p) in enumerate(zip(uses, gl.productions)):
        nodes = _block_nodes(fragments[p.key]) if p.key in fragments else [p.key]
        log_expanded[k] = sum(log_P[node] for node in nodes)
        cross += t * -log_expanded[k]
        size += t * len(nodes)
    H = entropy(mu)
    at, log_mu = gl.production_positions, mu.probabilities.log
    new = np.array([p.key in fragments for p in gl.productions])
    with np.errstate(under="ignore"):
        rows_mu, expanded = np.exp(log_mu), np.exp(log_expanded)
    # the base productions' rows sum to one on both sides; the lifted ones are what each row has beside them
    bracket = float(visits(mu).array @ (row_sum(gl, divergence_terms(rows_mu, log_mu - log_expanded, expanded))
                                        - row_sum(gl, np.where(new, expanded, 0.0))))
    lifted_mass = row_sum(gl, np.where(new, rows_mu, 0.0))
    forward = float(visits(base).array @ row_divergence(
        g, base.probabilities.log, log_mu[[at[p.key] for p in g.productions]],
        lifted_mass[[gl.rule_positions[R] for R in g.rules]]))
    blocks = len(fragments)
    return LiftDivergence(forward=max(forward, 0.0), cross=float(cross), entropy=float(H), bracket=float(bracket),
                          expected_base_size=float(size), blocks=blocks, lower=max(float(bracket), 0.0),
                          crude_upper=float(bracket + np.log1p(blocks) * size))


def segmentation_count(lifted: Any, derivation: Derivation) -> int:
    """`#seg(σ)`: the number of derivations of the lifted skeleton that expand to the base derivation `σ`
    (VII.30(e)); at most `(1 + |ℬ|)^{|σ|}`. At each node of `σ` either no block is rooted
    (the node stays a base node) or a block whose fragment matches the subtree there is (its frontier
    subtrees then segmented on their own): a count from the leaves up. `lifted` is the lift's
    `Change` or `LiftRecord`.

    Lean: `PricedGrammars.Book.ChapterVII.fiber_finite_ncard_le`, `PricedGrammars.BlockLift.fiber_finite_ncard_le`."""
    record = getattr(lifted, "record", lifted)
    if not isinstance(record, LiftRecord):
        raise InvalidArgument("segmentation_count: pass the Change a lift returned, or its LiftRecord")
    by_root: dict[ProductionKey, list[Block]] = {}
    for b in dict.fromkeys(record.fragments.values()):
        by_root.setdefault(b.production, []).append(b)

    def frontier(block: Block, node: Derivation) -> list[Derivation] | None:
        """The subtrees below `block` placed at `node`, or None where it does not match."""
        out, stack = [], [(block, node)]
        while stack:
            b, at = stack.pop()
            if b is None:
                out.append(at)
                continue
            if at.production.key != b.production:
                return None
            inner = dict(b.children)
            stack.extend(reversed([(inner.get(k), child) for k, child in enumerate(at.children)]))
        return out

    count: dict[int, int] = {}  # by node; children before parents
    for node in reversed(list(derivation.nodes())):
        below = [node.children]
        below += [f for b in by_root.get(node.production.key, ()) if (f := frontier(b, node)) is not None]
        count[id(node)] = sum(math.prod(count[id(c)] for c in subtrees) for subtrees in below)
    return count[id(derivation)]


# -- the maps and the expansion-neutral emphasis (VII.7(e), VII.D3(c)) ------------------------------------


def _lift_change(change: Any, what: str) -> Change:
    if not isinstance(change, Change) or not isinstance(change.record, LiftRecord):
        raise InvalidArgument(f"{what}: pass the Change a lift returned")
    return change


def expand(change: Any, derivation: Derivation) -> Derivation:
    """`ex_ℬ(τ′)`: the derivation of `G` a derivation of the lifted grammar stands for, every lifted node
    replaced by its base fragment (VII.7(e)): onto, a bijection on block-free derivations, many-to-one
    once a lifted production is used."""
    return _lift_change(change, "expand").back(derivation)


def embed(change: Any, derivation: Derivation) -> Derivation:
    """`ι(τ)`: a derivation of `G` read on the lifted grammar, block-free (VII.30); `expand ∘ embed` is the
    identity (VII.7(e))."""
    return _lift_change(change, "embed").forward(derivation)


def expansion_neutral_emphasis(change: Any) -> dict[ProductionKey, float]:
    """VII.D3(c)'s emphasis on a lift's result: `ln(Σ_{u∈𝔟} γ′(p_u) / γ′(p_𝔟))` at each lifted production,
    `0` at every inherited one, `γ′` the charge of `G[ℬ]` (VII.7(e), the expansion-neutral emphasis;
    VII.28(c), the lift). The re-charge `γ′·e^h` puts the block's node sum on `p_𝔟`, so the accumulated
    charge of every derivation of `G[ℬ]` equals that of its expansion; it is the one emphasis vanishing on
    the inherited productions that does. A measurement: nothing is installed."""
    change = _lift_change(change, "expansion_neutral_emphasis")
    gamma = change.priced.charge
    out: dict[ProductionKey, float] = {}
    for p in change.priced.grammar.productions:
        block = change.record.fragments.get(p.key)
        if block is None:
            out[p.key] = 0.0
        else:
            node_sum = sum(float(gamma[k]) for k in _block_nodes(block))
            out[p.key] = float(np.log(node_sum / float(gamma[p.key])))
    return out


# -- the budget's ceiling (VII.40(b), VII.40′(b)) ---------------------------------------------------------------------

MAX_FRAGMENTS = 200_000  # implementation choice: the fragments a budget may list


def _selection_bound(grammar: Grammar, shares: np.ndarray) -> float:
    """`ρ_sel(G, m)` (I.D15; `moves.ceiling.selection_bound`)."""
    from ..moves.ceiling import selection_bound  # read here: importing `moves` loads the estimation modules

    return selection_bound(grammar, np.asarray(shares, dtype=float)).value


def _fragment_count(grammar: Grammar, max_order: int) -> int:
    """How many fragments with at most `max_order` nodes the rules of `grammar` root, from their counts by order."""
    count: dict[str, list[int]] = {R: [0] for R in grammar.rules}  # count[R][n]: rooted at R, with n nodes
    below = [[[] for _ in range(len(p.refs) + 1)] for p in grammar.productions]  # [j][k]: k nodes below the first j references
    total = 0
    for k in range(max_order):  # the fragments with k nodes below the root
        row = dict.fromkeys(grammar.rules, 0)
        for p, ways in zip(grammar.productions, below):
            ways[0].append(int(k == 0))
            for j, S in enumerate(p.refs):
                ways[j + 1].append(ways[j][k] + sum(ways[j][k - i] * count[S][i] for i in range(1, k + 1)))
            row[p.rule] += ways[-1][k]
        for R, found in row.items():
            count[R].append(found)
            total += found
        if total > MAX_FRAGMENTS:
            break
    return total


def _fragments(grammar: Grammar, max_order: int) -> dict[str, list[Block]]:
    """Per rule, every fragment it roots with at most `max_order` nodes (VII.D7), one node included, the small ones
    first."""
    by_order: list[dict[str, list[Block]]] = [{R: [] for R in grammar.rules}]
    for n in range(1, max_order + 1):
        row: dict[str, list[Block]] = {}
        for R in grammar.rules:
            row[R] = []
            for p in grammar.rule(R):
                partial: list[tuple[dict[int, Block], int]] = [({}, n - 1)]  # sub-blocks so far, nodes left to place
                for ref, S in enumerate(p.refs):
                    partial += [({**children, ref: sub}, left - i) for children, left in partial
                                for i in range(1, left + 1) for sub in by_order[i][S]]
                row[R] += [Block(p.key, children) for children, left in partial if left == 0]
        by_order.append(row)
    return {R: [b for row in by_order for b in row[R]] for R in grammar.rules}


@dataclass(frozen=True)
class BudgetCeiling:
    """VII.40(b)'s and VII.40′(b)'s ceiling over a budget of lifts, float readings.

    - `ceiling`: `κ_B = max_ℬ ρ_sel(G[ℬ], ·)` over the lifts examined, below one;
    - `blocks`: a block set attaining it; `values`: the distinct values `ρ_sel` takes (finitely many);
    - `lifts`: the number of lifts examined (block sets up to the lifted rows they produce);
    - `shares`: "equal" (equal shares on `G[ℬ]`) or "keep" (KEEP's vector from the given shares).
    """

    ceiling: float
    blocks: tuple[Block, ...]
    values: tuple[float, ...]
    lifts: int
    shares: str


def budget_ceiling(priced: Any, blocks: int, max_order: int, shares: str = "equal",
                   max_lifts: int = 100_000) -> BudgetCeiling:
    """One ceiling below one for every lift of a budget: `κ_B(G) = max_ℬ ρ_sel(G[ℬ])` over every set `ℬ` of at most
    `blocks` blocks of order at most `max_order` (VII.40(b)). At every positive charge, and under every family holding
    the positivity condition, `ρ(M) ≤ κ_B` on each of those lifts.

    `shares` says at which shares: "equal", equal shares on `G[ℬ]`; "keep", KEEP's vector from the shares `priced`
    carries, old rows as they are and each lifted production at one (VII.40(b), at KEEP).

    Lifts are compared by what `ρ_sel` reads, the root rule and the referenced rules of each lifted production, so lifts
    adding the same rows are examined once. They are counted first, and past `max_lifts` of them the call is refused
    with the number. Each one examined costs a grammar and a `selection_radius`: a hundredth to a tenth of a second on a
    grammar of a few hundred productions, so a budget of thousands of lifts takes minutes there."""
    priced = pricing(priced, "budget_ceiling")
    if shares not in ("equal", "keep"):
        raise InvalidArgument("budget_ceiling: shares is 'equal' or 'keep'")
    blocks = whole_number(blocks, "budget_ceiling: blocks")
    max_order = whole_number(max_order, "budget_ceiling: max_order", 2)
    max_lifts = whole_number(max_lifts, "budget_ceiling: max_lifts", 1)
    g = priced.grammar
    if _fragment_count(g, max_order) > MAX_FRAGMENTS:
        raise Refused(f"budget_ceiling: the grammar has more than {MAX_FRAGMENTS} fragments of order at most {max_order}; "
                      "lower max_order")
    by_signature: dict[tuple[str, frozenset[str]], list[Block]] = {}
    for R, fragments in _fragments(g, max_order).items():
        for b in fragments:
            if b.order >= 2:
                body, _ = b.frontier(g)
                sig = (R, frozenset(x.name for x in body if isinstance(x, Ref)))
                by_signature.setdefault(sig, []).append(b)
    signatures = sorted(by_signature, key=lambda k: (g.rule_index(k[0]), sorted(k[1])))
    count = _multiset_count([len(by_signature[k]) for k in signatures], blocks)
    if count > max_lifts:
        raise Refused(f"budget_ceiling: {count} lifts to examine, past max_lifts = {max_lifts}; lower the budget or the "
                      "order, or raise max_lifts")

    values: dict[float, float] = {}  # the largest radius met among those equal to twelve digits
    best, best_blocks = -1.0, ()
    for picked in _multisets([len(by_signature[k]) for k in signatures], blocks):
        chosen = tuple(b for i, k in picked for b in by_signature[signatures[i]][:k])
        sk = Lift(chosen).skeleton(g) if chosen else None
        new = g if sk is None else sk.grammar
        if shares == "equal":
            m = np.ones(len(new.productions))
        else:
            old = priced.shares.array
            m = old.copy() if sk is None else np.array([old[o[0]] if o else 1.0 for o in sk.correspondence])
        rho = _selection_bound(new, m)
        same = round(rho, 12)
        if same > round(best, 12):  # another value, not the same one with another rounding error
            best_blocks = chosen
        best = max(best, rho)
        values[same] = max(rho, values.get(same, rho))
    return BudgetCeiling(float(best), best_blocks, tuple(sorted(values.values())), count, shares)


def _multiset_count(caps: Sequence[int], room: int) -> int:
    """How many ways to take at most `room` things in all, at most `caps[i]` of kind `i`."""
    ways = [1] + [0] * room  # ways[k]: of the kinds read so far, k things
    for cap in caps:
        ways = [sum(ways[k - i] for i in range(min(k, cap) + 1)) for k in range(room + 1)]
    return sum(ways)


def _multisets(caps: Sequence[int], room: int) -> Iterator[tuple[tuple[int, int], ...]]:
    """Those ways, each as the pairs `(i, how many)` of the kinds taken, the empty one first."""
    stack: list[tuple[tuple[tuple[int, int], ...], int, int]] = [((), 0, room)]
    while stack:
        picked, first, left = stack.pop()
        yield picked
        stack.extend((picked + ((i, k),), i + 1, left - k)
                     for i in reversed(range(first, len(caps))) for k in range(min(caps[i], left), 0, -1))
