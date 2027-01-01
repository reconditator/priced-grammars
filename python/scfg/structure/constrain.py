"""CONSTRAIN as a structure change (VII.D10): the grammar given a bottom-up automaton accepts.

`Constrain(automaton)` wraps L1's product construction (`automaton_product.py`, shared with the sweep's
counter skeleton): the rules `R#q` per attainable state, the productions whose transition lands
there, a fresh start `s#* → ⟨s#q⟩` per accepting state, restricted to the productive part. Refused,
with the reason, exactly when no derivation is accepted (VII.25(a)). Forgetting the states below the
fresh root is a bijection onto the accepted derivations, node for node (VII.25(b)).

Shares (VII.D20). KEEP: the annotation's refined shares — each replica of `p` takes `m_p / q(p)`, `q(p)`
its number of replicas in the annotation — then the mask's keep rule (each row rescaled); the fresh
start's row equal. The annotation is by the automaton's declared state set `𝒬` (`automaton.states`,
required by the `Automaton` interface, VII.D10) and `q(p) = |𝒬|^r` exactly, `r` the number of references of
`p` (VII.D5 / VII.D20). An automaton whose `states` is missing, not finite, or misses a state its
`step` reaches on the grammar is refused with the reason. LAW: the *conditional share vector* `m_𝒜` (VII.25(d)): the
law of `G` given acceptance, read on the product — rows `P(p|R) Π_i P_𝒜(S_i, c_i) / P_𝒜(R, q)`, start
row `∝ P_𝒜(s, q)`, with `P_𝒜(R, q)` the probability that a derivation from `R` evaluates to `q` (the least
fixed point, read from zero) — read off by the chart. It is a conditioning on a structural
constraint, a chart-defined share vector: `Law()` installs it, and the pricing then
draws exactly the base given acceptance. `acceptance_probability(priced, automaton)` reports
`P(accepted) = Σ_{q ∈ F} P_𝒜(s, q)`. Lean: `β` is the least fixed point and the probability that a
derivation evaluates to `q`, and every constrained derivation has its base probability over
`P(accepted)` under the conditional rows (`PricedGrammars.Skeleton.TreeAutomaton.conditional_law_theory`); the
law vector is the unique share vector whose pricing output is those rows
(`PricedGrammars.Skeleton.TreeAutomaton.law_keeps_conditionalRows`).

`rejection_sampler(priced, automaton, seed)` draws the same conditional law without a product
skeleton (VII.29): draw from the base, keep the draw iff it is accepted; the number of base draws is
geometric with mean `1/P(accepted)`, and the expected number of generated nodes `𝔼|τ| / P(accepted)`.
Lean: the first accepted draw has the law the conditional share vector prices, the expected number of
draws is `1/P(accepted)` and the expected nodes generated until acceptance are as stated
(`PricedGrammars.Skeleton.TreeAutomaton.rejection_law_theory`).

The record (VII.D22) is the source priced grammar, the product, the replica counts `q(p)` and each
rule's copies. Beyond VII.D2's data (the mask's and the restriction's share records) it holds the
whole source, which those records are read from (every masked replica's recorded share is its matched
share `m_p / q(p)`), and the product, for the forgetting bijection. The inverse
(`ReinstateConstraint`) forgets the states, unmasks and deletes the fresh start. At KEEP it reads the
CURRENT shares through VII.D20's composite: in each copy the surviving replicas keep their current
proportions, rescaled to their recorded total, the masked replicas and the pruned copies take their
recorded shares, and each production then takes the sum of its replicas' shares when every copy of
its rule agrees (equal shares otherwise). With the shares the constraint handed on, this returns the
original priced grammar (VII.38(e)).

Constraints compose (VII.D25, VII.44). Applied
to the `Change` of a constraint by `𝒜`, `Constrain(ℬ)` reads `ℬ` on `G_𝒜` (`automaton.read_on`: each copy
read back to its source production, the fresh start passing its child's state), so CONSTRAIN twice is
the iterated constraint `(G_𝒜)_{ℬ^𝒜}`; VII.44 states it is CONSTRAIN by `ProductAutomaton(𝒜, ℬ)` on `G`:
(a) a derivation is accepted by the product iff by both, and by `ℬ^𝒜` iff its forgotten derivation is
by `ℬ`; (b) the iterated constraint is refused iff the product's is, iff no derivation is accepted by
both; (c) below the fresh roots the two state grammars are isomorphic along the renaming
`((R, q), q′) ↦ (R, (q, q′))`, and forgetting twice is a bijection onto the derivations accepted by
both with two more nodes (two fresh layers, where the product has one); (d) one conditional law: the
iterated conditional rows and share vector (LAW at each step) agree along the renaming with
`m_{𝒜×ℬ}` below the fresh roots under every local family, the two fresh layers carrying the product's
start mass. Lean: the book's theorems `PricedGrammars.Book.ChapterVII.evalState_prod_isAcceptedBy_iff`, `PricedGrammars.Book.ChapterVII.evalState_readOn_isAcceptedBy_iff`, `PricedGrammars.Book.ChapterVII.isConstrainRefused_readOn_iff_prod`, `PricedGrammars.Book.ChapterVII.exists_iterStateIso`,
`PricedGrammars.Book.ChapterVII.iterConstrainedForget_bijOn_isAcceptedBy`, `PricedGrammars.Book.ChapterVII.readOn_conditionalRows_eq_prod`, `PricedGrammars.Book.ChapterVII.iterated_chartInv_theory`, `PricedGrammars.Book.ChapterVII.readOn_prod_conditionalRows_prob_eq`, proved from
`PricedGrammars.Skeleton.TreeAutomaton.isAcceptedBy_prod_iff`,
`PricedGrammars.Skeleton.TreeAutomaton.isAcceptedBy_readOn_iff`,
`PricedGrammars.Skeleton.TreeAutomaton.isConstrainRefused_prod_iff`,
`PricedGrammars.Skeleton.TreeAutomaton.isConstrainRefused_readOn_iff`,
`PricedGrammars.Skeleton.TreeAutomaton.exists_iterStateIso`,
`PricedGrammars.Skeleton.TreeAutomaton.iterConstrainedForget_injective`,
`PricedGrammars.Skeleton.TreeAutomaton.nodeCount_iterConstrainedForget`,
`PricedGrammars.Skeleton.TreeAutomaton.iterated_chartInv_theory`,
`PricedGrammars.Skeleton.TreeAutomaton.prob_readOn_conditionalRows_chart`,
`PricedGrammars.Skeleton.TreeAutomaton.prob_prod_conditionalRows_chart`.
`PricedGrammar.constrain` on the bare priced grammar of a constraint reads `ℬ` the same way (the change
notes its product with the priced grammar; `literal=True` reads `ℬ` on `G_𝒜`'s productions as an ordinary
automaton, a size window then counting the fresh root).

`expected_rejection_cost(priced, automaton, cost)` is VII.29(c),(d): the expected cost of rejection up to
the first accepted draw, `𝔼_P[c]/P(A)` for a cost additive over nodes (`"nodes"`, `"draws"`, `"charge"` or
a cost per production). `Change.forward` / `Change.back` are VII.25(b)'s bijection (the run of states
under the fresh root; forgetting the states).

## Implements
VII.D10, VII.25 (G49: (a) refused iff nothing is accepted; (b) the bijection; (c) the output at equal
or kept shares; (d) the conditional share vector, reported and installable), VII.29 (G49, the
rejection form), VII.44 (constraints compose), the constrain row of VII.D20, VII.38(e).

## Scope
LAW is read through the chart at the result's charge under every family: under a component-supplied
family through the chart of the new cut at its frozen charge (`policy.Law`). Under a fixed charge the
fresh start productions take `new_charge` (else refused); every replica carries its original's value.
The product's size is that of `product_skeleton` (refused past `max_productions`).
"""

from __future__ import annotations

import math
from collections.abc import Hashable, Mapping
from dataclasses import dataclass, field, replace
from typing import Any

import numpy as np

from .. import named
from .._frozen import set_frozen
from ..derivation import Derivation
from ..draw import pricing_rows
from ..errors import InvalidArgument, Refused, Undecided, WrongType
from ..grammar import Grammar
from ..measure.visitation import production_visits
from ..priced import PricedGrammar, _note_constrained
from ..sample import generator, whole_number
from ..systems import productions_by_rule
from .automaton import Automaton, ReadOn, read_on, run
from .automaton_product import DEFAULT_MAX_MEMORY, Product, _attainable, product_on
from .change import AGREE_RTOL, Change, Skeleton, StructureChange, own_derivation
from .mask import conditioned_rows, log_conditioned_rows
from .policy import Keep, pricing
from .reinstate import Reinstate, SourceRecord


def conditional_rows(grammar: Grammar, Q: np.ndarray) -> np.ndarray:
    """`Q(p) Π β^{c_p} / β(R)`: the law `Q` given the derivation set of `grammar`, as rows.

    `Q` gives each production of a replicating grammar the probability of the production it copies
    (one at a fresh start production); `β(R)` is the mass of the derivations from `R` (`kept_probabilities`).
    """
    return conditioned_rows(grammar, Q)


def declared_states(automaton: Automaton, attained: Mapping[str, Any], what: str) -> tuple[Hashable, ...]:
    """`𝒬` as a tuple: the automaton's declared finite state set (VII.D10), checked against the states
    `step` reaches on the grammar; refused with the reason when it is missing, not finite, or short."""
    declared = getattr(automaton, "states", None)
    if declared is None:
        raise Refused(f"{what}: the automaton declares no state set; an Automaton lists its finite states "
                      "𝒬 as `states` (VII.D10), which CONSTRAIN's keep rule reads (q(p) = |𝒬|^r)")
    try:
        declared = tuple(declared)
    except TypeError:
        raise Refused(f"{what}: the automaton's `states` is not a finite collection: "
                      f"{type(automaton.states).__name__}") from None
    known = set(declared)
    missing = [k for states in attained.values() for k in states if k not in known]
    if missing:
        raise Refused(f"{what}: the automaton reaches state {missing[0]!r}, which its declared `states` "
                      "does not list; 𝒬 must hold every state `step` returns (VII.D10)")
    return declared


@dataclass(frozen=True, eq=False)
class ConstrainRecord(SourceRecord):
    """The source priced grammar, the product with its maps back, `q(p)` per source production and
    the states each source rule is annotated by (see the module doc for why beyond VII.D2)."""

    product: Product | None = None
    replicas: tuple[int, ...] = ()
    copies: Mapping[str, tuple[Hashable, ...]] = field(default_factory=dict)


@dataclass(frozen=True, eq=False)
class Constrain(StructureChange):
    """CONSTRAIN by `automaton` (VII.D10); `start_states` restricts the accepting states offered."""

    # VII.D23: ONE recorded change (the exact depth limit is this at the height automaton)
    recorded = (
        "PricedGrammars.Skeleton.TreeAutomaton.constrainRecorded",
    )

    automaton: Automaton
    start_states: tuple[Hashable, ...] | None = None
    max_productions: int | None = 1_000_000

    def __post_init__(self) -> None:
        if not isinstance(self.automaton, Automaton):
            raise WrongType(f"CONSTRAIN takes an Automaton, got {type(self.automaton).__name__}")
        if self.start_states is not None:
            set_frozen(self, start_states=tuple(self.start_states))

    def skeleton(self, grammar: Grammar) -> Skeleton:
        attained = _attainable(grammar, self.automaton, self.max_productions, DEFAULT_MAX_MEMORY)
        offered = [k for k in attained[grammar.start] if self.automaton.accepts(k)]
        if not offered:
            raise Refused(f"{self.describe()}: {self.automaton._accepts_nothing()}")
        declared = declared_states(self.automaton, attained, self.describe())
        if self.start_states is not None:
            unknown = [k for k in self.start_states if k not in declared]
            if unknown:
                raise InvalidArgument(f"{self.describe()}: start_states names {unknown[0]!r}, which is not a state of the "
                                      "automaton")
            if not any(k in self.start_states for k in offered):
                raise Refused(f"{self.describe()}: no derivation is accepted at the start states asked for "
                              f"{self.start_states!r}; the accepting states the start attains are {offered!r}")
        product = product_on(grammar, self.automaton, attained, self.start_states, self.max_productions,
                             DEFAULT_MAX_MEMORY)
        copies = dict.fromkeys(grammar.rules, declared)
        replicas = tuple(len(declared) ** len(p.refs) for p in grammar.productions)  # q(p) = |𝒬|^r
        g = product.grammar
        origin = tuple(product.origin[q.key] for q in g.productions)
        record = ConstrainRecord(None, g.rules, origin, g, product=product, replicas=replicas, copies=copies)
        return Skeleton(g, record, tuple(() if o is None else (o,) for o in origin))

    def apply(self, priced: Any, shares: Any = None, new_charge: Any = None):
        """The shared act (`StructureChange.apply`); applied to the `Change` of a constraint, the
        automaton is first read on that constrained grammar (`read_on`, VII.D25), so CONSTRAIN twice is
        the iterated constraint of VII.44 (CONSTRAIN by the product automaton up to the renaming, VII.44(c))."""
        record = getattr(priced, "record", None)
        if isinstance(record, ConstrainRecord) and record.product is not None \
                and not isinstance(self.automaton, ReadOn):
            return replace(self, automaton=read_on(self.automaton, record)).apply(priced, shares, new_charge)
        change = super().apply(priced, shares if shares is not None else Keep(), new_charge)
        product = getattr(getattr(change, "record", None), "product", None)
        if product is not None:  # so that `change.priced.constrain(ℬ)` composes too (VII.44)
            _note_constrained(change.priced.grammar, product)
        return change

    def onto(self, result: Change, start: str | None = None) -> bool:
        """Whether every derivation of `G` has an image (VII.25(b)): every state its start attains is offered. From a
        copy `R#q` the images are the derivations from `R` that evaluate to `q`: all of them when `q` is the one state
        `R` attains."""
        source, product = result.applied_to().grammar, result.record.product
        attained = _attainable(source, self.automaton)
        if start is None or start == product.grammar.start:
            return set(product.start_state.values()) >= set(attained[source.start])
        rule, state = product.rule_state[start]
        return set(attained[rule]) == {state}

    def priced_record(self, record: ConstrainRecord, old: PricedGrammar) -> ConstrainRecord:
        return replace(record, source=old, change=self)

    def log_keep(self, old: PricedGrammar, skeleton: Skeleton) -> np.ndarray:
        """Each replica of `p` takes `m_p / q(p)`; a fresh start production one (rows rescaled after). In logarithms:
        `q(p) = |𝒬|^r` passes the largest double at a hundred references."""
        log_m = old.shares.log - np.array([math.log(q) for q in skeleton.record.replicas])
        return np.array([log_m[o[0]] if o else 0.0 for o in skeleton.correspondence])

    def carried_law(self, old: PricedGrammar, skeleton: Skeleton) -> np.ndarray:
        """The conditional law given acceptance, as rows on the product (VII.25(d)); `Law()` installs the one share
        vector whose pricing output they are.

        Lean: `PricedGrammars.Skeleton.TreeAutomaton.conditional_law_theory`,
        `PricedGrammars.Skeleton.TreeAutomaton.law_keeps_conditionalRows`."""
        return conditional_rows(skeleton.grammar, base_rows(old, skeleton))

    def carried_log_law(self, old: PricedGrammar, skeleton: Skeleton) -> np.ndarray:
        """`carried_law` in logarithms (no underflow)."""
        return log_conditioned_rows(skeleton.grammar, log_base_rows(old, skeleton))

    def forward_map(self, result: Change, derivation: Derivation, **options: Any) -> Derivation:
        """The bijection of VII.25(b), read forward: an accepted derivation of `G` with its one run of
        states, under the fresh root; refused when the automaton rejects it."""
        product = result.record.product
        if product is None:
            raise Refused(f"{self.describe()}: the record holds no product to read the map from")
        own_derivation(derivation, product.source, f"{self.describe()}: forward")
        if not self.automaton.accepts(run(self.automaton, derivation)):
            raise Refused(f"{self.describe()}: forward: the automaton rejects the derivation")
        return product.lift(derivation)

    def back_map(self, result: Change, derivation: Derivation) -> Derivation:
        """Forgetting the states below the fresh root (VII.25(b))."""
        own_derivation(derivation, result.priced.grammar, f"{self.describe()}: back")
        return result.record.product.forget(derivation)

    def inverse(self, record: ConstrainRecord) -> "ReinstateConstraint":
        return ReinstateConstraint(record)


@dataclass(frozen=True, eq=False)
class ReinstateConstraint(Reinstate):
    """The inverse of a constraint: forget the states, unmask, delete the fresh start (VII.13(a)); at
    KEEP the current shares are read through VII.D20's composite (see the module doc)."""

    # VII.D23: the constraint's inverse, a chain of steps at the constraint's own output
    recorded = (
        "PricedGrammars.Skeleton.TreeAutomaton.constrainRecorded",
        "PricedGrammars.Skeleton.RecordedChange.inverse",
        "PricedGrammars.Skeleton.TreeAutomaton.constrainRecorded_synchronized",
    )

    def keep(self, old: PricedGrammar, skeleton: Skeleton) -> np.ndarray:
        """KEEP through VII.D20's composite. Per copy `c = (R, state)` of a source rule `R` and source
        production `o` of `R`, with `m` the current shares on the product, `m_src` the recorded ones,
        `q(o)` the replicas of `o` and `n_c(o)` those surviving in `c`:

            m̂_c(o) = s_c Σ_{k ∈ c, origin(k) = o} m_k + (q(o) − n_c(o)) m_src(o) / q(o),
            s_c = Σ_{k ∈ c} m_src(origin k) / q(origin k)  /  Σ_{k ∈ c} m_k

        (the survivors keep their current proportions, rescaled to their recorded total; the masked
        replicas and pruned copies take their recorded shares). `o` takes `m̂_c(o)` when every copy
        of `R` agrees (to `change.AGREE_RTOL`, an implementation choice), and equal shares are given to
        `R` otherwise. The Lean's inverse KEEP vector is the chain of the steps' keep vectors
        (`PricedGrammars.Skeleton.TreeAutomaton.constrainRecorded_synchronized`); at the
        shares the constraint handed on it returns them
        (`PricedGrammars.Skeleton.TreeAutomaton.constrainRecorded_roundTrip_keep`).
        """
        rec = self.record
        src, g = rec.source.grammar, old.grammar
        m_src, m_now = rec.source.shares.array, old.shares.array
        inverse = np.array([1 / q for q in rec.replicas])  # 1/q(o), zero where |𝒬|^r is past the floats
        by_rule = productions_by_rule(src)
        local = np.empty(len(src.productions), dtype=np.int64)  # each source production's place in its row
        for positions in by_rule:
            local[positions] = np.arange(len(positions))
        # the copies, source rule by source rule; a copy's row is a run of `pairs` (copy, o)
        copy_of = {(R, state): None for R in src.rules for state in rec.copies[R]}
        copy_of = {key: i for i, key in enumerate(copy_of)}
        copy_rule = np.array([src.rule_positions[R] for R, _ in copy_of], dtype=np.int64)
        width = np.array([len(by_rule[r]) for r in copy_rule], dtype=np.int64)
        offset = np.concatenate([[0], np.cumsum(width)[:-1]]).astype(np.int64)
        pair_prod = np.concatenate([by_rule[r] for r in copy_rule]).astype(np.int64)
        pair_rule = np.repeat(copy_rule, width)
        first_copy = np.full(len(src.rules), -1, dtype=np.int64)
        first_copy[copy_rule[::-1]] = np.arange(len(copy_rule))[::-1]  # each rule's first copy
        # the product's productions in their copies (the fresh start, deleted, in none)
        rule_copy = np.array([copy_of[rec.product.rule_state[R]] if R in rec.product.rule_state else -1
                              for R in g.rules], dtype=np.int64)
        c = rule_copy[g.prod_rule]
        live = c >= 0
        c, o, m_k = c[live], np.array(rec.origin, dtype=object)[live].astype(np.int64), m_now[live]
        n = len(copy_rule)
        with np.errstate(invalid="ignore"):  # 0/0 at a copy the product pruned: it reads no scale
            scale = np.bincount(c, m_src[o] * inverse[o], minlength=n) / np.bincount(c, m_k, minlength=n)
        pair = offset[c] + local[o]
        summed = np.bincount(pair, m_k * scale[c], minlength=len(pair_prod))
        survivors = np.bincount(pair, minlength=len(pair_prod))
        value = summed + (1.0 - survivors * inverse[pair_prod]) * m_src[pair_prod]
        reference = value[offset[first_copy[pair_rule]] + local[pair_prod]]  # the rule's first copy
        disagree = np.bincount(pair_rule, ~np.isclose(value, reference, rtol=AGREE_RTOL, atol=0),
                               minlength=len(src.rules)) > 0
        m = np.empty(len(src.productions))
        m[pair_prod] = reference
        m[disagree[src.prod_rule]] = 1.0
        return m


def log_base_rows(old: PricedGrammar, skeleton: Skeleton) -> np.ndarray:
    """`base_rows` in logarithms, from the old law's logs."""
    log = pricing_rows(old).log
    return np.array([log[o[0]] if o else 0.0 for o in skeleton.correspondence])


def base_rows(old: PricedGrammar, skeleton: Skeleton) -> np.ndarray:
    """Each production of a replicating grammar at its original's probability; a new one at one."""
    array = pricing_rows(old).array
    return np.array([array[o[0]] if o else 1.0 for o in skeleton.correspondence])


def acceptance_probability(priced: PricedGrammar, automaton: Automaton, **kwargs: Any) -> float:
    """The probability that `automaton` accepts a derivation drawn from `priced`,
    `P(accepted) = Σ_{q ∈ F} P_𝒜(s, q)` (VII.29(d)). The keywords are those of `Constrain`: `start_states`, some of the
    accepting states, and `max_productions`.

    Lean: `PricedGrammars.Skeleton.TreeAutomaton.rejection_law_theory`,
    `PricedGrammars.Skeleton.TreeAutomaton.conditional_law_theory`."""
    return float(np.exp(log_acceptance_probability(priced, automaton, **kwargs)))


def log_acceptance_probability(priced: Any, automaton: Automaton, **kwargs: Any) -> float:
    """`ln P(accepted)`, finite where `acceptance_probability` is below the smallest double: the cost of the
    condition is its negative (VII.47). A condition on the words, a size window and a fold automaton (a count, a
    height, coverage) are read off their state masses; for any other automaton, for fold tables past their memory limit,
    for a law too near critical for them and where a keyword is given, CONSTRAIN's product is formed, within its own limit."""
    priced = pricing(priced, "acceptance_probability")
    if all(value is None for value in kwargs.values()):
        log_accept = log_acceptance_by_masses(priced, automaton)
        if log_accept == -math.inf:
            raise Refused(f"{automaton!r}: no derivation is accepted")
        if log_accept is not None:
            return min(log_accept, 0.0)
    skeleton = Constrain(automaton, **kwargs).skeleton(priced.grammar)
    log_Q = log_base_rows(priced, skeleton)
    beta = named.log_tree_total(skeleton.grammar, log_Q, "the accepted derivations", zero="allow")
    return min(float(beta.log[skeleton.grammar.start_index]), 0.0)  # a probability: rounding capped at one


def log_acceptance_by_masses(priced: PricedGrammar, automaton: Automaton) -> float | None:
    """`ln P(accepted)` with no product of the grammar formed (`−∞` where nothing is accepted); None where only the
    product has it."""
    from ..draw_conditioning import log_size_window
    from .automaton import FoldAutomaton, SizeWindow
    from .automaton_draw import FoldTables
    from .yield_automaton import YieldAutomaton, YieldTables

    if isinstance(automaton, YieldAutomaton):
        return YieldTables(priced, automaton).log_acceptance()
    if isinstance(automaton, SizeWindow):
        return log_size_window(priced, automaton.lo, automaton.hi)
    if not isinstance(automaton, FoldAutomaton):
        return None
    automaton._check_names(priced.grammar)
    try:
        return FoldTables(priced, automaton).log_acceptance()
    except (Refused, Undecided):  # too large, or too near critical for the tables: the product may still answer
        return None


@dataclass
class Rejection:
    """A draw by rejection: the accepted derivation and the number of base draws it took."""

    derivation: Derivation
    draws: int


def rejection_sampler(priced: PricedGrammar, automaton: Automaton, seed: Any = None, max_draws: int = 10**7):
    """A function drawing one `Rejection` per call: base draws until one is accepted (VII.29).

    The draws to acceptance are geometric with mean `1 / acceptance_probability(priced, automaton)`;
    the accepted derivation has exactly the law the conditional share vector installs.

    Lean: `PricedGrammars.Skeleton.TreeAutomaton.rejection_law_theory`.
    """
    priced = pricing(priced, "rejection_sampler")
    if not isinstance(automaton, Automaton):
        raise WrongType(f"rejection_sampler takes an Automaton, got {type(automaton).__name__}")
    automaton._check_names(priced.grammar)
    max_draws = whole_number(max_draws, "max_draws", 1)
    rng = generator(seed)

    def draw() -> Rejection:
        for k in range(1, max_draws + 1):
            d = priced.sample(seed=rng)
            if automaton.accepts(run(automaton, d)):
                return Rejection(d, k)
        raise Refused(f"rejection_sampler: nothing accepted in {max_draws} draws")

    return draw


def expected_rejection_cost(priced: Any, automaton: Automaton, cost: Any = "nodes") -> float:
    """The expected total cost of the base draws up to and including the first accepted one,
    `𝔼_P[c] / P(A)` (Wald; VII.29(c), VII.29(d)), for a cost additive over the nodes of a draw:
    `"nodes"` (the derivation's size: `𝔼_P|τ|/P(A)` generated nodes, VII.29(d)), `"draws"` (one per
    draw: `1/P(A)` base draws), `"charge"` (the accumulated charge), or a cost per production
    (`{(rule, i): c ≥ 0}`, missing productions at zero). `𝔼_P[c]` is read from the expected uses of the
    productions (`measure.production_visits`). A measurement: nothing is installed."""
    priced = pricing(priced, "expected_rejection_cost")
    log_accept = log_acceptance_probability(priced, automaton)
    if -log_accept > np.log(np.finfo(float).max):
        raise Refused(f"expected_rejection_cost: a draw is accepted with probability e^{log_accept:.6g}, so the mean "
                      "number of draws is past the largest double; draw from the constrained grammar instead "
                      "(`constrain(automaton, shares=Law())`)")
    draws = float(np.exp(-log_accept))
    g = priced.grammar
    if isinstance(cost, str) and cost == "draws":
        return draws
    if isinstance(cost, str) and cost == "nodes":
        c = np.ones(len(g.productions))
    elif isinstance(cost, str) and cost == "charge":
        c = np.asarray(priced.charge.array, dtype=float)
    elif isinstance(cost, Mapping):
        c = np.zeros(len(g.productions))
        for key, value in cost.items():
            if not 0 <= float(value) < np.inf:
                raise InvalidArgument(f"expected_rejection_cost: the cost at {key} is a finite number >= 0, got {value!r}")
            c[g.production_positions[g.production(*key).key]] = float(value)
    else:
        raise InvalidArgument("expected_rejection_cost: cost is 'nodes', 'draws', 'charge' or {(rule, i): c}")
    mean = float(production_visits(priced).array @ c)
    return mean * draws
