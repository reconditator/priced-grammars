"""The span form: the pair-label kept set of the sentence automaton (VII.D30, VII.55(b),(c)).

A token automaton (`TokenAutomaton`) read on pairs of its states asks of a subtree not only whether its yield is
accepted but where it takes the token automaton: the copy `(R, (k, q))` is "a subtree of `R` taking the token automaton from
`k` to `q`". At such a copy a production `p` with body `b` carries a label — a pair `(k_x, q_x)` at every
reference occurrence — and the label is *kept* when the pairs chain along the body: reading `b` left to right
from `k`, a token steps the token automaton, a reference occurrence starts where the reading stands and leaves it at its
`q_x`, and the reading ends at `q`. That is the *pair-label kept set* of the state synchroniser over `K × K`
(`PricedGrammars.TokenChecker.pairLabelMask`); for the sentence automaton of `𝐰 = t_1 … t_n` it is the
*span form* (`PricedGrammars.TokenChecker.spanForm`): the copies are the CKY items `(R, i, j)`, "`R`
spells words `i+1..j`", the kept labels the splits of `i..j` along a body, and the start copy is `(s, 0, n)`.

`span_form(priced, sentence, marks=(), bodies=None)` builds it through the one synchronised construction
(`synchronised_skeleton`, VII.D24): only the pairs of positions `i ≤ j` are listed (the pairs with the dead
state are unreachable from the start copy), the chaining is enumerated left to right over the body
(`yield_automaton.body_plan`, the same reading the yield automaton composes as effects), and the result is
restricted to its productive part from `(s, 0, n)` — the CKY items of `𝐰`; the parts a rule cannot spell are left out
before the splits are listed. A run from `(s, 0, n)` exists exactly when the yield is `𝐰`, runs are unique
(`PricedGrammars.TokenChecker.run_spanForm_start_nonempty_iff`,
`PricedGrammars.TokenChecker.run_spanForm_subsingleton`), and every rule has at most `(n + 1)²` copies
(`PricedGrammars.TokenChecker.card_copies_le_sq_of_subset_spanForm`). A sentence the grammar cannot
spell leaves the start copy unproductive and is refused (`Refused`), never priced as a zero law.

*Marked constituents* (the field's "partially bracketed" sentence): a mark `(a, b)` brackets words `a+1..b`; a
span `(i, j)` crosses it when `i < a < j < b` or `a < i < b < j`; every crossing copy keeps no label. A parse
respects the marks when no node of it crosses one; a mark does not force a constituent, and a parse with no node
on exactly the words marked is kept
(`PricedGrammars.TokenChecker.markedSpanForm`, `PricedGrammars.TokenChecker.mem_markedSpanForm`).
Runs stay unique (`PricedGrammars.TokenChecker.run_markedSpanForm_subsingleton`) and exist from
`(s, 0, n)` exactly at the parses of `𝐰` respecting the marks
(`PricedGrammars.TokenChecker.run_markedSpanForm_nonempty_iff`); refused when no parse respects them.

THE PRICING. The span grammar is priced as every constrained grammar is (CONSTRAIN's route, VII.25(d)): the
rows `P(p|R)` carried to the kept copies are conditioned on the span grammar's derivation set
(`constrain.conditional_rows`: `Q(p) Π β^{c_p} / β(R)`, `β` the probability that a derivation from the copy
is kept, here the inside probability of the item) and the share vector installed is the one the chart reads off
those rows (`Law()`, the chart at the charge the family gives the new skeleton). With unique runs that
named law is the law of the base given the yield `𝐰` read through forgetting (VII.55(a), the book's theorem): the
posterior over the parses of `𝐰`. Nothing edits a probability: the kept set selects an event and the pricing does
the rest. The span grammar and CONSTRAIN by the sentence's yield automaton have one derivation set through
forgetting (VII.55(b), the book's theorem): the span-indexed forest and the effect-indexed one are one forest at two
resolutions, so `acceptance` is `P_m(𝐰)` and the posterior masses agree with `Drawer(pricing, yield_automaton)`.

WHERE A CONSTITUENT SITS (VII.55(c), the book's theorem). `constituent_table()` maps each CKY item `(R, i, j)` to the
expected visits of its copy at the span grammar's pricing (II.D4's visitation, `measure.visits`): the expected
number of `R`-nodes of a parse whose span is words `i+1..j`, integrated under the posterior — the field's
inside–outside marginal, read off the pricing. It is the PROBABILITY that an `R`-constituent sits there only
when no parse puts two `R`-nodes on one span; a cycle through `R` whose other items spell no token can
(`S → ⟨S⟩` the simplest), and then the copy counts the repeats (its value exceeds one on `S → ⟨S⟩ | a`).

THE COUNTING BRIDGE (VII.54(d), the book's theorem; the inside–outside identity). `expected_counts()` is the expected uses
of each production of the caller's grammar under the base given the observation: the sum over its copies of
their expected uses at the span grammar's pricing (visits times the row, one linear solve). This is the
program's own E-step on string observations (`parse_by_theorem.sentence_counts`).

## Implements
VII.D30 (the pair-label kept set of the sentence automaton; the span form; marked constituents), VII.55(b) (copies
and CKY items, the posterior, one forest with CONSTRAIN by the yield automaton) and (c) (marked constituents,
the constituent table), VII.54(d) (the counting bridge on the span form); G98.

## Scope
The sentence automaton only (the span form); the pair-label kept set of another token automaton is not built here (its
conditions on the yield are the yield automaton's). Labels are enumerated over the chaining splits into parts that
the rules spell (`_spelled`) and pruned by productivity (`synchronised_skeleton`); per rule the copies are the pairs `i ≤ j`, at most
`(n + 1)(n + 2)/2 ≤ (n + 1)²`. The span grammar's productions carry their source production's own body (its
`i`-th reference renamed to the copy at its `i`-th reference); `bodies` changes only how the chaining reads the words. The
constituent table, the posterior masses and the expected counts are floats at the pricing's precision.
"""

from __future__ import annotations

from collections.abc import Iterable, Mapping, Sequence
from dataclasses import dataclass, field
from typing import Any

import numpy as np

from .. import named
from ..charge import resolve
from ..derivation import Derivation, assemble
from ..draw import log_probability
from ..errors import InvalidArgument, Refused, WrongType
from ..grammar import Grammar, Production, ProductionKey
from ..measure.visitation import production_visits, visits
from ..priced import PricedGrammar, price
from .automaton_product import synchronised_skeleton
from .change import Skeleton, own_derivation
from .constrain import log_base_rows
from .mask import log_conditioned_rows
from .policy import Law, pricing
from .yield_automaton import _body, _check_bodies, _tokens, body_plan, lacks_tokens

Span = tuple[int, int]
Item = tuple[str, int, int]


def crosses(mark: Span, i: int, j: int) -> bool:
    """Whether the span `(i, j)` crosses the mark `(a, b)`: `i < a < j < b` or `a < i < b < j`
    (`PricedGrammars.TokenChecker.SpanCrosses`)."""
    a, b = mark
    return (i < a < j < b) or (a < i < b < j)


@dataclass(frozen=True)
class _SpanLaw:
    """What `Law()` reads of the span form: the carried rows conditioned on the span grammar's derivation set."""

    no_law: str = ""

    def carried_log_law(self, old: PricedGrammar, skeleton: Skeleton) -> np.ndarray:
        return log_conditioned_rows(skeleton.grammar, log_base_rows(old, skeleton))

    def describe(self) -> str:
        return "the span form"


@dataclass(frozen=True, eq=False)
class SpanForm:
    """The span form of `sentence` on `source` (see the module): the span grammar priced at its conditional
    share vector, with its maps back.

    - `priced`: the span grammar's pricing (the posterior over the parses of the sentence);
    - `source`: the caller's pricing; `sentence`, `marks`;
    - `copy_of[name] = (R, i, j)` for every rule of the span grammar (the CKY items);
    - `origin[key]`: the position of the source production a span production copies; `label[key]`: its
      kept label, the span `(i_x, j_x)` at each reference, in the order of the references."""

    priced: PricedGrammar
    source: PricedGrammar
    sentence: tuple[str, ...]
    marks: tuple[Span, ...]
    copy_of: Mapping[str, Item]
    origin: Mapping[ProductionKey, int]
    label: Mapping[ProductionKey, tuple[Span, ...]]
    bodies: Any = None
    _by_label: dict = field(default_factory=dict, repr=False)

    def __repr__(self) -> str:
        return (f"<SpanForm of {list(self.sentence)!r}: {len(self.copy_of)} items, "
                f"{len(self.priced.grammar.productions)} kept labels>")

    @property
    def grammar(self) -> Grammar:
        """The span grammar, `priced.grammar`."""
        return self.priced.grammar

    @property
    def items(self) -> tuple[Item, ...]:
        """The CKY items `(R, i, j)`: the productive copies reachable from `(s, 0, n)`."""
        return tuple(self.copy_of[R] for R in self.grammar.rules)

    def copies_per_rule(self) -> dict[str, int]:
        """`R ↦` the number of copies of `R` (at most `(n + 1)²`)."""
        out = dict.fromkeys(self.source.grammar.rules, 0)
        for R, _, _ in self.items:
            out[R] += 1
        return out

    # -- the posterior -------------------------------------------------------------------------------

    def log_acceptance(self) -> float:
        """`ln P_m(𝐰)` — with marks, the log probability of the parses of `𝐰` respecting them: the log mass of the
        start copy under the carried rows (the inside probability of `(s, 0, n)`)."""
        log_Q = log_base_rows(self.source, _skeleton(self))
        beta = named.log_tree_total(self.grammar, log_Q, "the span form", zero="allow")
        return min(float(beta.log[self.grammar.start_index]), 0.0)  # a probability: rounding capped at one

    def acceptance(self) -> float:
        """`P_m(𝐰)`, the exponential of `log_acceptance()` (zero below the smallest double)."""
        return float(np.exp(self.log_acceptance()))

    def surprisal(self) -> float:
        """`−ln P_m(𝐰)`, the surprisal of a sentence (the cost of conditioning on it), read from the logarithm:
        finite at every sentence the grammar spells."""
        return -self.log_acceptance()

    def forget(self, derivation: Derivation) -> Derivation:
        """The parse of the caller's grammar under a span derivation: each node's source production, node for
        node (the forgetting bijection onto the parses, VII.55(b))."""
        own_derivation(derivation, self.grammar, "SpanForm.forget")
        if derivation.rule != self.grammar.start:
            raise InvalidArgument("forget expects a derivation from the span grammar's start copy")
        positions = self.grammar.production_positions
        sequence = [self.origin[self.grammar.productions[positions[node.production.key]].key]
                    for node in derivation.nodes()]
        return assemble(self.source.grammar.productions, sequence)

    def lift(self, parse: Derivation) -> Derivation:
        """The span derivation whose forgetting is `parse` (its one run, read off the yield lengths).
        Refused (`InvalidArgument`) when `parse` is not a parse of the sentence respecting the marks."""
        g = self.source.grammar
        own_derivation(parse, g, "SpanForm.lift")
        if parse.rule != g.start:
            raise InvalidArgument(f"a parse is a derivation from the start {g.start!r}, not from {parse.rule!r}")
        if not self._by_label:
            for q in self.grammar.productions:
                R, i, j = self.copy_of[q.rule]
                self._by_label[(R, i, j, self.origin[q.key], self.label[q.key])] = q
        plans = {}
        nodes = list(parse.nodes())  # preorder; a node is named by its place (a subtree may stand at two places)
        below: list[list[int]] = [[] for _ in nodes]  # the places of each node's children
        length = [0] * len(nodes)  # the yield length of every subtree
        pending: list[int] = []  # places without a parent yet; the last is the leftmost
        for k in reversed(range(len(nodes))):  # children before parents
            p = nodes[k].production
            plan = plans.get(p.key)
            if plan is None:
                plan = plans[p.key] = body_plan(p, _body(self.bodies, p))
            below[k] = [pending.pop() for _ in nodes[k].children]
            lead, pieces = plan
            length[k] = len(lead) + sum(length[below[k][s]] + len(after) for s, after in pieces)
            pending.append(k)
        span: list[Span] = [(0, length[0])] * len(nodes)
        for k, node in enumerate(nodes):  # parents before children: every node's start, from its parent's reading
            lead, pieces = plans[node.production.key]
            pos = span[k][0] + len(lead)
            for s, after in pieces:
                child = below[k][s]
                span[child] = (pos, pos + length[child])
                pos += length[child] + len(after)
        lifted: list[Any] = [None] * len(nodes)
        for k in reversed(range(len(nodes))):
            node, (i, j) = nodes[k], span[k]
            labels = tuple(span[c] for c in below[k])
            q = self._by_label.get((node.rule, i, j, g.production_positions[node.production.key], labels))
            if q is None:
                raise InvalidArgument("the derivation is not a parse of the sentence respecting the marks: no kept "
                                      f"label of {node.production.key} at the span ({i}, {j})")
            lifted[k] = Derivation(q, tuple(lifted[c] for c in below[k]))
        return lifted[0]

    def posterior(self, parse: Derivation) -> float:
        """The posterior mass of `parse`: its span derivation's probability at the span grammar's pricing."""
        return float(np.exp(log_probability(self.priced, self.lift(parse))))

    # -- where a constituent sits; the counting bridge -------------------------------------------------

    def constituent_table(self) -> dict[Item, float]:
        """`(R, i, j) ↦` the expected visits of the copy `(R, i, j)` at the span grammar's pricing (II.D4): the
        expected number of `R`-constituents on words `i+1..j` under the posterior (VII.55(c)). A probability
        only when no parse puts two `R`-nodes on one span; a cycle through `R` whose other items spell no
        token counts its repeats (see the module). Hand-back: a measurement, nothing takes it back in
        (ARCHITECTURE.md, "What the program hands back")."""
        v = visits(self.priced).array
        return {self.copy_of[R]: float(v[k]) for k, R in enumerate(self.grammar.rules)}

    def expected_counts(self) -> np.ndarray:
        """The counting bridge (VII.54(d)): per production of the caller's grammar, the sum over its copies of
        their expected uses at the span grammar's pricing (visits times the row, one linear solve) — the
        expected uses under the base given the sentence (and the marks)."""
        uses = production_visits(self.priced).array
        out = np.zeros(len(self.source.grammar.productions))
        np.add.at(out, [self.origin[q.key] for q in self.grammar.productions], uses)
        return out


def _skeleton(form: SpanForm) -> Skeleton:
    g = form.grammar
    origin = tuple((form.origin[q.key],) for q in g.productions)
    return Skeleton(g, None, origin)


def _marks(marks: Iterable[Any], n: int) -> tuple[Span, ...]:
    out = []
    for m in marks:
        try:
            a, b = m
        except (TypeError, ValueError):
            raise WrongType(f"a mark is a pair (a, b) bracketing words a+1..b, not {m!r}") from None
        if isinstance(a, bool) or isinstance(b, bool) or not isinstance(a, (int, np.integer)) \
                or not isinstance(b, (int, np.integer)):
            raise WrongType(f"a mark is a pair of ints (a, b), not {m!r}")
        if not 0 <= a <= b <= n:
            raise InvalidArgument(f"a mark (a, b) brackets words a+1..b of the sentence: 0 <= a <= b <= {n}, "
                                  f"got {m!r}")
        out.append((int(a), int(b)))
    return tuple(out)


def span_skeleton(grammar: Grammar, sentence: Sequence[str], marks: Iterable[Any] = (), bodies: Any = None):
    """The span grammar of `sentence` on `grammar` (no pricing): `(synchronised, copy_of)`; refused when no
    parse of the sentence (respecting the marks) exists."""
    w = _tokens(sentence)
    n = len(w)
    marks = _marks(marks, n)
    _check_bodies(bodies, grammar)
    plans = {p.key: body_plan(p, _body(bodies, p)) for p in grammar.productions}

    def match(tokens: tuple[str, ...], at: int) -> int | None:
        end = at + len(tokens)
        return end if end <= n and w[at:end] == tokens else None

    def labels(copy: tuple[str, Span]) -> Iterable[tuple[Production, Any]]:
        R, (i, j) = copy
        for p in grammar.rule(R):
            lead, pieces = plans[p.key]
            start = match(lead, i)
            if start is None or start > j:
                continue
            for chain in _chains([(ref, ends[p.refs[ref]], after) for ref, after in pieces], 0, start, j, match):
                spans: list[Span | None] = [None] * len(pieces)
                for ref, ij in chain:
                    spans[ref] = ij
                yield p, tuple(spans)

    lacking = lacks_tokens(w, {t for lead, pieces in plans.values() for t in (*lead, *(s for _, after in pieces for s in after))})
    if lacking:
        raise Refused(f"the span form of {list(w)!r}: {lacking}, so it cannot spell the sentence")
    ends = _spelled(grammar, plans, n, match)
    copies = [(R, (i, j)) for R in grammar.rules for i in range(n + 1) for j in ends[R][i]]
    names = {c: f"{c[0]}#{c[1][0]}-{c[1][1]}" for c in copies}
    what = "no parse of the sentence respects the marks" if marks else "the grammar cannot spell the sentence"
    built = synchronised_skeleton(
        grammar,
        labels=labels,
        next=lambda copy, p, label: label,
        kept=(lambda copy, p, label: not any(crosses(m, *copy[1]) for m in marks)) if marks else None,
        start=(grammar.start, (0, n)),
        copies=copies,
        name=names.__getitem__,
        refused=f"the span form of {list(w)!r}: {what} (no derivation from {grammar.start!r} yields it)",
    )
    copy_of = {name: (R, i, j) for name, (R, (i, j)) in built.copy_of.items()}
    return built, copy_of, w, marks


def _spelled(grammar: Grammar, plans: Mapping, n: int, match) -> dict[str, list[list[int]]]:
    """Per rule `R` and position `i`, the ends `j` in increasing order at which `R` spells words `i+1..j`: the productive
    copies, one reference at a time. The starts are read from the last word back, each until no rule gains an end."""
    ends: dict[str, list[set[int]]] = {R: [set() for _ in range(n + 1)] for R in grammar.rules}
    for i in range(n, -1, -1):
        waiting = [p for p in grammar.productions if match(plans[p.key][0], i) is not None]
        grew = True
        while grew:
            grew = False
            for p in waiting:
                lead, pieces = plans[p.key]
                reached = {match(lead, i)}
                for ref, after in pieces:
                    reached = {match(after, e) for at in reached for e in ends[p.refs[ref]][at]} - {None}
                if not reached <= ends[p.rule][i]:
                    ends[p.rule][i] |= reached
                    grew = True
    return {R: [sorted(at) for at in found] for R, found in ends.items()}


def _chains(pieces, k: int, pos: int, j: int, match):
    """The chaining splits of the reference occurrences `pieces[k:]` from the position `pos` to `j`: tuples
    of `(ref, (start, end))`, each occurrence starting where the reading stands and ending where its rule can."""
    if k == len(pieces):
        if pos == j:
            yield ()
        return
    ref, ends, after = pieces[k]
    for end in ends[pos]:
        nxt = match(after, end)
        if nxt is None or nxt > j:
            continue
        for rest in _chains(pieces, k + 1, nxt, j, match):
            yield ((ref, (pos, end)),) + rest


def span_form(priced: Any, sentence: Sequence[str], marks: Iterable[Any] = (), bodies: Any = None) -> SpanForm:
    """The span form of `sentence` on `priced`'s grammar, priced at its conditional share vector (see the
    module). `marks`: pairs `(a, b)` bracketing words `a+1..b` (marked constituents); a parse respects them when no node
    crosses one, whether or not a node stands on exactly the words marked. `bodies`: None (the
    grammar's own production bodies) or a mapping from production key to a body, as the yield automaton
    reads it. Refused when the grammar cannot spell the sentence, or no parse respects the marks.

    Every way to cut a stretch of the sentence into parts that the references of a body spell is listed, up to about
    `n^{r+1}` over a body with `r` references and no token between them: a long sentence of an ambiguous grammar with such
    bodies can take minutes. For its
    probability alone, `YieldTables` takes one reference at a time."""
    old = pricing(priced, "the span form")
    bodies = dict(bodies) if isinstance(bodies, Mapping) else bodies
    built, copy_of, w, marks = span_skeleton(old.grammar, sentence, marks, bodies)
    new = built.grammar
    origin = {q.key: built.origin[q.key] for q in new.productions}
    skeleton = Skeleton(new, None, tuple((origin[q.key],) for q in new.productions))
    # the charge on the new skeleton, as every change gives it (VII.D3): the family resolved there (a copy has
    # its original's content), or a fixed charge carried along the copies
    if old.family is None:
        spec: Any = old.resolved_charge.restricted(np.array([o for (o,) in skeleton.correspondence]))
    else:
        spec = old.family
    charge = resolve(spec, new)
    shares = Law().shares(_SpanLaw(), old, skeleton, charge)
    expected, rule = old.solved_charge.array, old.grammar.prod_rule
    warm = {q.rule: float(expected[rule[o]]) for q, (o,) in zip(new.productions, skeleton.correspondence)}
    result = price(new, charge, shares, warm_start=warm)
    labels = {q.key: tuple(built.label[q.key]) for q in new.productions}
    return SpanForm(result, old, w, marks, copy_of, origin, labels, bodies)
