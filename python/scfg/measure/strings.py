"""Strings: what the yield keeps of a derivation (VII.57; G104).

A word is what remains of a derivation when its bookkeeping is forgotten: the string law `P^y` is the image of
the priced law `P` under the yield. Everything here is read off two pricings the program already has — the
caller's pricing and, per word, the span form of the word (`structure.span_form`), whose pricing is the
posterior over the parses — and nothing is installed:

- THE CHAIN RULE (VII.57(a)). `−ln P(τ) = −ln P^y(yield τ) − ln P(τ | yield τ)`, so the derivation entropy is
  the string entropy plus the expected parse entropy, `H(P) = H(P^y) + 𝔼_{w∼P^y} H(P(·|w))`. Per derivation the
  three surprises are `parse_by_theorem.chain_rule`; per word the parse entropy is
  `parse_by_theorem.parse_entropy`.
- `string_entropy(pricing, n, seed, size)`: `H(P^y)` read through the chain rule, `H(P)` (closed form, II.9)
  minus the mean parse entropy of `n` drawn words, with a 95% normal half-width; and, with `size`, an
  enumerated BRACKET over the words `W` yielded by the derivations of at most `size` nodes:
  `Σ_{w∈W} η(P^y(w)) ≤ H(P^y) ≤ H(P) − Σ_{w∈W} P^y(w) H(P(·|w))` (`η(t) = −t ln t`; the lower end drops the
  other words' terms, the upper end the other words' parse entropies, both nonnegative). The two ends meet
  when `W` holds every word of positive mass. `H(P^y) ≤ H(P)`, with equality exactly when every word of
  positive probability has one parse of positive mass (VII.57(b)).
- `string_divergence(p, q, n, seed, size)`: `KL(P^y ‖ Q^y)` read, at a finite `KL(P ‖ Q)`, through the chain rule for
  divergence, `KL(P ‖ Q) − 𝔼_{w∼P^y} KL(P(·|w) ‖ Q(·|w))`, with a half-width and, with `size`, the bracket
  `Σ_{w∈W} P(w) ln(P(w)/Q(w)) + r ln(r/r_Q) ≤ KL(P^y ‖ Q^y) ≤ KL(P ‖ Q) − Σ_{w∈W} P(w) KL(P(·|w) ‖ Q(·|w))`
  (`r`, `r_Q` the masses outside `W`; the lower end is the log-sum inequality on the rest). `KL(P^y ‖ Q^y) ≤
  KL(P ‖ Q)` (data processing), with equality, when `KL(P ‖ Q)` is finite, exactly when the parse posteriors
  agree at every word of positive `P`-probability (VII.57(c)) — not when the grammar is unambiguous.
- `posteriors_agree(p, q, w)`: whether the two posteriors over the parses of `w` are one law (the two span
  forms' rows, compared on one span skeleton).
- BOUNDED CHECKS (VII.57(b), (d)). `ambiguous_upto(grammar, size)` looks for a word with two parses among
  the words yielded by the derivations of at most `size` nodes (each word's parses counted exactly, at every
  size, by `parse_by_theorem.parse_count`); `same_string_law(p, q, size)` compares the two string laws on the
  words yielded by either grammar's derivations of at most `size` nodes. Ambiguity of a context-free grammar
  is undecidable in general, so neither check is a decision: a witness found is a proof (a word with two
  parses; a word whose two masses lie in disjoint certified enclosures), and no witness is a statement about the
  words checked only.

## Implements
VII.57(a) (the chain rule, per derivation and in entropy), (b) (the string entropy and its bound; the
unambiguity equality case as a bounded check), (c) (the string divergence and its bound; the posterior
agreement), (d) (identification: two laws compared on words), (e) through `parse_by_theorem.parse_count` and
`structure.yield_neutral_cycles`; G104.

## Scope
The string entropy and divergence are not closed forms: they are estimated by drawing (a normal 95%
half-width on the mean of the per-word terms) and enclosed by the enumerated bracket, which closes only as the
enumerated words exhaust the mass. Its two ends are certified, for the exact pricing outputs: the rows are read
between their row bounds (II.34(c)), a word's mass and its posterior between the certified bounds of the span form's
least solutions, `H(P)` and `KL(P ‖ Q)` at their upper ends, every sum rounded outward. Near the critical wall the
enclosures widen, and the upper end is `inf` where the floats certify none. The estimates, `word_mass` and
`posteriors_agree`'s rows are floating-point solves. The words are the grammar's own (`bodies=None`) or read
through `bodies` (a mapping from production key to a body), as the span form reads them. The divergence reads two
pricings on one skeleton (`measure.divergence`'s contract) whose corresponding productions have the same bodies, the
posterior comparison two span forms on one span skeleton.
"""

from __future__ import annotations

import math
from collections.abc import Iterable, Iterator, Sequence
from dataclasses import dataclass
from typing import Any

import numpy as np

from .. import bracket
from ..certify import U, down, up
from ..errors import InvalidArgument, Refused, Undecided, WrongType
from ..grammar import Grammar
from ..priced import PricedGrammar, priced_of
from ..systems import certified_least_solution
from . import common
from .divergence import divergence
from .entropy import entropy, entropy_bracket

__all__ = [
    "AmbiguityCheck", "StringDivergence", "StringEntropy", "StringLawCheck", "ambiguous_upto", "posteriors_agree",
    "same_string_law", "string_divergence", "string_entropy", "word_mass",
]

Z95 = 1.959963984540054  # the two-sided 95% normal quantile
WORD_LIMIT = 200_000  # the most derivations the bounded checks and brackets enumerate


def _priced(pricing: Any) -> PricedGrammar:
    p = priced_of(pricing)
    if not isinstance(p, PricedGrammar):
        raise WrongType(f"expected a PricedGrammar (a Grammar: call .price() first), not {type(p).__name__}")
    return p


def _grammar(source: Any) -> Grammar:
    if isinstance(source, Grammar):
        return source
    return _priced(source).grammar


def _sentence(sentence: Sequence[str]) -> tuple[str, ...]:
    """The tokens of a sentence. A `str` is refused: read as a sequence it is its characters, a sentence the
    grammar in general cannot spell."""
    if isinstance(sentence, (str, bytes)) or not isinstance(sentence, Iterable):
        raise WrongType(f"a sentence is a sequence of tokens, such as {str(sentence).split()!r}, got {sentence!r}")
    return tuple(sentence)


def _form(p: PricedGrammar, w: Sequence[str], bodies: Any):
    """The span form of `w` on `p`, or None when the grammar cannot spell `w`. A form the grammar spells and the
    floats cannot price is refused as it is: its mass is not zero."""
    from ..structure.span_form import span_form

    return None if _spelled(p.grammar, w, bodies) is None else span_form(p, w, (), bodies)


def _spelled(grammar: Grammar, w: Sequence[str], bodies: Any):
    """The span skeleton of `w` (`structure.span_form.span_skeleton`), or None when the grammar cannot spell `w`: the
    one thing it is refused for."""
    from ..structure.span_form import span_skeleton

    try:
        return span_skeleton(grammar, w, (), bodies)
    except Refused:
        return None


@dataclass(frozen=True, eq=False)
class _WordBounds:
    """What a word's span form is certified to be at the exact pricing output: `log_lo ≤ ln P^y(w) ≤ log_hi`, and the
    posterior's rows between those of `rows`. `copies[k] = (item, production, label)` names the span production `k`,
    the production by its position in the grammar priced."""

    grammar: Grammar
    copies: tuple
    log_lo: float
    log_hi: float
    rows: bracket.RowBounds

    @property
    def lo(self) -> float:
        with np.errstate(under="ignore"):
            return max(float(down(down(np.exp(self.log_lo)))), 0.0)

    @property
    def hi(self) -> float:
        with np.errstate(under="ignore"):
            return min(float(up(up(np.exp(self.log_hi)))), 1.0)

    def visits(self) -> np.ndarray:
        """Checked lower bounds of the posterior's visits from the start copy (II.44(a))."""
        unit = np.zeros(len(self.grammar.rules))
        unit[self.grammar.start_index] = 1.0
        return bracket.affine_lower(self.grammar, self.rows.lo, unit, transpose=True)

    def least(self, rows: np.ndarray) -> float:
        """A lower end of `P^y(w) Σ_R v(R) φ_R` for a nonnegative row reading at least `rows`."""
        value = bracket.sum_bounds(bracket.mul_down(self.visits(), np.maximum(rows, 0.0)))[0]
        return max(float(bracket.mul_down(self.lo, max(value, 0.0))), 0.0)


def _word_bounds(grammar: Grammar, log_rows: tuple[np.ndarray, np.ndarray], w: tuple[str, ...], bodies: Any
                 ) -> _WordBounds | None:
    """`_WordBounds` of `w` from the row bounds `log_rows` of a pricing of `grammar`; None when it cannot spell `w`.
    The inside probabilities `β` are nondecreasing in every row, so the least solutions at the two row ends hold
    them; a posterior row is `P(p|R) Π β(S)/β(R)`, and a rule of one production has the row one."""
    spelled = _spelled(grammar, w, bodies)
    if spelled is None:
        return None
    built, copy_of, _, _ = spelled
    g = built.grammar
    origin = [built.origin[q.key] for q in g.productions]
    log_lo, log_hi = (ends[origin] for ends in log_rows)
    beta_lo = _least_solution_end(g, log_lo, -1)
    beta_hi = _least_solution_end(g, log_hi, 1)
    r, count = g.prod_rule, np.asarray(g.C_sparse.sum(axis=1)).ravel()

    def row(a: np.ndarray, inner: np.ndarray, outer: np.ndarray, side: float) -> np.ndarray:
        size = np.abs(a) + g.C_sparse @ np.abs(inner) + np.abs(outer[r])
        with np.errstate(invalid="ignore"):  # an end not known is infinite, on its own side
            value = a + g.C_sparse @ inner - outer[r] + side * 4 * U * (count + 3) * size
        return np.where(np.isfinite(size), up(value) if side > 0 else down(value), side * np.inf)

    single = g.n[r] == 1
    rows_lo = np.where(single, 0.0, np.minimum(row(log_lo, beta_lo, beta_hi, -1.0), 0.0))
    rows_hi = np.where(single, 0.0, np.minimum(row(log_hi, beta_hi, beta_lo, 1.0), 0.0))
    with np.errstate(under="ignore"):
        lo = np.where(single, 1.0, np.maximum(down(down(np.exp(rows_lo))), 0.0))
        hi = np.where(single, 1.0, np.minimum(up(up(np.exp(rows_hi))), 1.0))
    copies = tuple((copy_of[q.rule], o, built.label[q.key]) for q, o in zip(g.productions, origin))
    s = g.start_index
    return _WordBounds(g, copies, float(beta_lo[s]), float(beta_hi[s]),
                       bracket.RowBounds(lo, hi, rows_lo, rows_hi, np.zeros(0), np.zeros(0)))


def _least_solution_end(grammar: Grammar, log_coef: np.ndarray, side: int) -> np.ndarray:
    """The certified lower (`side < 0`) or upper end of the logarithms of the least solution, a probability at every
    rule: `−∞` and `0` where the floats certify nothing better."""
    try:
        found = certified_least_solution(grammar, log_coef)
    except Undecided:
        return np.full(len(grammar.rules), -np.inf if side < 0 else 0.0)
    return np.minimum(found.lower if side < 0 else found.upper, 0.0)


def _divergence_rows(grammar: Grammar, p: bracket.RowBounds, log_q_lo: np.ndarray, log_q_hi: np.ndarray
                     ) -> tuple[np.ndarray, np.ndarray]:
    """`KL_R(P ‖ Q) = Σ_p P (ln P − ln Q)` enclosed at every rule, both laws between row bounds; never negative."""
    with np.errstate(invalid="ignore"):
        low, high = down(p.log_lo - log_q_hi), up(p.log_hi - log_q_lo)
    low = np.where(np.isnan(low), -np.inf, low)
    high = np.where(np.isnan(high), np.inf, high)
    least = np.minimum(bracket.mul_down(p.lo, low), bracket.mul_down(p.hi, low))
    most = np.maximum(bracket.mul_up(p.lo, high), bracket.mul_up(p.hi, high))
    with np.errstate(invalid="ignore"):
        lo, hi = bracket.row_sum_bounds(grammar, least)[0], bracket.row_sum_bounds(grammar, most)[1]
    return np.where(lo > 0, lo, 0.0), np.where(np.isnan(hi), np.inf, np.maximum(hi, 0.0))


def word_mass(pricing: Any, sentence: Sequence[str], bodies: Any = None) -> float:
    """`P^y(w)`: the probability that the yield is `sentence`, the span form's acceptance (the inside
    probability of its start item); `0.0` when the grammar cannot spell it (VII.57's string law). `sentence` is a
    sequence of tokens; a bare string is refused. A floating-point solve: near the critical wall it loses digits as
    the pricing itself does (at a grammar of expected size `10^6`, some nine of the sixteen are left)."""
    form = _form(_priced(pricing), _sentence(sentence), bodies)
    return 0.0 if form is None else min(float(form.acceptance()), 1.0)


def _words_upto(grammar: Grammar, size: int, bodies: Any, limit: int) -> Iterator[tuple[str, ...]]:
    """The distinct words yielded by the derivations of at most `size` nodes, smallest derivations first."""
    from ..enumeration.canonical import Canonical
    from ..parse_by_theorem import word_of

    size = common.whole(size, "size (the most nodes of an enumerated derivation)", 1)
    canonical = Canonical(grammar)
    total = sum(canonical.count(k) for k in range(1, size + 1))
    if total > limit:
        raise InvalidArgument(f"{total} derivations have at most {size} nodes, above the limit {limit}: "
                              "take a smaller size or raise the limit")
    seen: set = set()
    for k in range(1, size + 1):
        for r in range(canonical.count(k)):
            w = word_of(canonical.unrank(k, r), bodies)
            if w not in seen:
                seen.add(w)
                yield w


def _draws(p: PricedGrammar, n: int, seed: Any, bodies: Any, max_length: int | None) -> list[tuple[str, ...]]:
    from ..parse_by_theorem import word_of

    n = common.whole(n, "n (the number of drawn words)")
    drawn = [word_of(d, bodies) for d in p.sample(n, seed=seed)] if n else []
    longest = max(map(len, drawn), default=0)
    if max_length is not None and longest > common.whole(max_length, "max_length"):
        raise Refused(f"a drawn word has {longest} tokens, past max_length={max_length}, and leaving it out would bias the "
                      "estimate: raise max_length, draw fewer words, or measure the law given short words "
                      "(constrain by TokenAutomaton.token_window)")
    return drawn


def _mean_and_half_width(values: list[float]) -> tuple[float, float]:
    if not values:
        return math.nan, math.nan
    a = np.asarray(values, dtype=float)
    if not np.all(np.isfinite(a)):
        return float(a.mean()), math.nan
    if len(a) < 2:
        return float(a.mean()), math.inf
    return float(a.mean()), float(Z95 * a.std(ddof=1) / math.sqrt(len(a)))


@dataclass(frozen=True)
class StringEntropy:
    """`H(P^y)`, the entropy of the string law (VII.57(a), (b)), in nats.

    `derivation_entropy` is `H(P)` (II.9's closed form); `estimate = H(P) − mean_parse_entropy` over `draws` drawn
    words, with the 95% normal `half_width`; `lower ≤ H(P^y) ≤ upper` the enumerated bracket over the `words`
    yielded by the derivations of at most `size` nodes (None without `size`), certified for the exact pricing output;
    `upper` is `inf` where the floats certify no upper end of `H(P)`. `H(P^y) ≤ H(P)` always; equality exactly when every word of positive probability has one parse of positive mass."""

    derivation_entropy: float
    estimate: float
    half_width: float
    mean_parse_entropy: float
    draws: int
    lower: float | None = None
    upper: float | None = None
    words: int = 0
    size: int | None = None


def string_entropy(pricing: Any, n: int = 200, seed: Any = None, size: int | None = None, bodies: Any = None,
                   limit: int = WORD_LIMIT, *, max_length: int | None = None) -> StringEntropy:
    """`H(P^y)` through the chain rule (VII.57(a)): `H(P)` minus the expected parse entropy, the mean of
    `parse_entropy` over `n` words drawn from the pricing (a 95% half-width), and — with `size` — the enumerated
    bracket over the words of the derivations of at most `size` nodes (see the module). `H(P^y) ≤ H(P)`, with
    equality exactly on an unambiguous support (VII.57(b)). A measurement: nothing is installed.

    Every word drawn is parsed, in a time that grows up to the cube of its length and faster at bodies of more than two
    references, and a law with a heavy tail draws long ones: past `max_length` tokens the measurement is refused before
    anything is parsed."""
    p = _priced(pricing)
    H = float(entropy(p))
    drawn = _draws(p, n, seed, bodies, max_length)
    parse_entropy = {w: float(entropy(_form(p, w, bodies).priced)) for w in dict.fromkeys(drawn)}
    parse_entropies = [parse_entropy[w] for w in drawn]
    mean, half = _mean_and_half_width(parse_entropies)
    lower = upper = None
    words = 0
    if size is not None:
        rows = common.log_row_bounds(p)
        lo, hi, carried = [], [], []
        for w in _words_upto(p.grammar, size, bodies, limit):
            word = _word_bounds(p.grammar, rows, w, bodies)
            lo.append(word.lo)
            hi.append(word.hi)
            carried.append(word.least(bracket.RowEntropy().ends(word.grammar, word.rows)[0]))
            words += 1
        lower = max(bracket.sum_bounds(bracket.neg_mul_log_lo(np.array(lo), np.array(hi)))[0], 0.0)
        try:
            upper = float(up(entropy_bracket(p)[1] - bracket.sum_bounds(np.array(carried))[0]))
        except Undecided:
            upper = math.inf
    return StringEntropy(H, H - mean if parse_entropies else math.nan, half, mean, len(parse_entropies),
                         lower, upper, words, size)


@dataclass(frozen=True)
class StringDivergence:
    """`KL(P^y ‖ Q^y)`, the divergence of the two string laws (VII.57(c)), in nats.

    `derivation_divergence` is `KL(P ‖ Q)` (II.28); at a finite one, `estimate = KL(P ‖ Q) −
    mean_posterior_divergence` over `draws` words drawn from `P`, with the 95% normal `half_width`. At an infinite
    `KL(P ‖ Q)` the subtraction says nothing about the string laws, whose divergence can then be `0` or infinite
    (VII.57(c), the infinite divergence): `estimate` is nan and `upper` is infinite. `lower ≤ KL(P^y ‖ Q^y) ≤ upper` the
    enumerated bracket over the `words` of `P`'s derivations of at most `size` nodes (None without `size`), certified
    for the two exact pricing outputs; `upper` is `inf`, too, where the floats certify no upper end of `KL(P ‖ Q)`.
    `KL(P^y ‖ Q^y) ≤ KL(P ‖ Q)`; at a finite `KL(P ‖ Q)` equality exactly when the parse posteriors agree at
    every word of positive `P`-probability."""

    derivation_divergence: float
    estimate: float
    half_width: float
    mean_posterior_divergence: float
    draws: int
    lower: float | None = None
    upper: float | None = None
    words: int = 0
    size: int | None = None


def _least_term(log_lo: float, log_hi: float, log_c: float) -> float:
    """At most the least of `t ln(t/c)` over `log_lo ≤ ln t ≤ log_hi`, at `c` no less than the other law's mass:
    `t ↦ t ln(t/c)` falls to its minimum at `t = c/e` and rises after it."""
    x = min(max(log_c - 1.0, log_lo), log_hi)
    if x == -math.inf:
        return 0.0
    if log_c == -math.inf:
        return math.inf
    value = math.exp(x) * (x - log_c)
    return value - 8 * U * math.exp(x) * (1.0 + abs(x)) * (1.0 + abs(x) + abs(log_c))


def _posterior_divergence(fp: Any, fq: Any) -> float:
    if fq is None:
        return math.inf
    return float(divergence(fp.priced, fq.priced))


def _log(t: float, side: int) -> float:
    """`ln t` moved outward, `−∞` at `t ≤ 0`."""
    if t <= 0.0:
        return -math.inf
    return float(up(up(math.log(t))) if side > 0 else down(down(math.log(t))))


def _one_yield(gp: Grammar, gq: Grammar, bodies: Any) -> np.ndarray:
    """The position in `gq` of every production of `gp`, `-1` where `gq` (a mask of `gp`) has none; refused unless
    corresponding productions spell the same body: the chain rule compares two laws read by ONE yield."""
    from ..structure.yield_automaton import _body

    if common.skeleton(gp) == common.skeleton(gq):
        in_q = np.arange(len(gp.productions))
    elif (found := common.mask_positions(gp, gq)) is not None:
        in_q = found
    else:
        in_q = np.full(len(gp.productions), -1)
        in_q[common.mask_positions(gq, gp)] = np.arange(len(gq.productions))
    for p, k in zip(gp.productions, in_q):
        if k < 0:
            continue
        first, second = (tuple(r.body if (own := _body(bodies, r)) is None else own) for r in (p, gq.productions[k]))
        if first != second:
            raise InvalidArgument(
                f"the two grammars spell different words with one derivation: production {p.key} has the body "
                f"{list(first)!r} under the first and {list(second)!r} under the second; string_divergence reads two "
                "pricings of the same productions")
    return in_q


def _carried_divergence(a: _WordBounds, b: _WordBounds, in_q: np.ndarray) -> float:
    """A lower end of `P^y(w) KL(P(·|w) ‖ Q(·|w))`; zero where `Q` lacks a production of the parses (the divergence
    of the derivation laws is infinite there, and nothing is subtracted from it)."""
    place = {copy: k for k, copy in enumerate(b.copies)}
    at = [place.get((item, int(in_q[o]), label), -1) for item, o, label in a.copies]
    if -1 in at:
        return 0.0
    return a.least(_divergence_rows(a.grammar, a.rows, b.rows.log_lo[at], b.rows.log_hi[at])[0])


def _divergence_upper(P: PricedGrammar, rows_p: tuple, rows_q: tuple, in_q: np.ndarray) -> float:
    """A certified upper end of `KL(P ‖ Q)` for the two exact pricing outputs (II.28(a), II.44), `inf` where the
    visits have none. Every production of `P` is one of `Q`'s."""
    g = P.grammar
    log_lo, log_hi = rows_p
    rows = bracket.row_bounds(P)
    rows = bracket.RowBounds(rows.lo, rows.hi, log_lo, log_hi, rows.solved_charge_lo, rows.solved_charge_hi)
    try:
        v_lo, v_hi = bracket.visits_bounds(g, rows, g.start_index)
    except Undecided:
        return math.inf
    return bracket.enclose(v_lo, v_hi, *_divergence_rows(g, rows, rows_q[0][in_q], rows_q[1][in_q]))[1]


def string_divergence(p: Any, q: Any, n: int = 200, seed: Any = None, size: int | None = None,
                      bodies: Any = None, limit: int = WORD_LIMIT, *,
                      max_length: int | None = None) -> StringDivergence:
    """`KL(P^y ‖ Q^y)` through the chain rule for divergence (VII.57(c)): at a finite `KL(P ‖ Q)`
    (`measure.divergence`, two pricings on one skeleton) that divergence minus the expected divergence of the parse posteriors, the mean over `n`
    words drawn from `p` of the divergence between the two span forms' pricings (a 95% half-width), and —
    with `size` — the enumerated bracket (see the module). A word `p` spells and `q` cannot makes the
    posterior divergence infinite. `max_length` as in `string_entropy`. A measurement: nothing is installed."""
    P, Q = _priced(p), _priced(q)
    total = float(divergence(P, Q))
    in_q = _one_yield(P.grammar, Q.grammar, bodies)
    drawn = _draws(P, n, seed, bodies, max_length)
    apart = {w: _posterior_divergence(_form(P, w, bodies), _form(Q, w, bodies)) for w in dict.fromkeys(drawn)}
    terms = [apart[w] for w in drawn]
    mean, half = _mean_and_half_width(terms)
    lower = upper = None
    words = 0
    if size is not None:
        rows_p, rows_q = common.log_row_bounds(P), common.log_row_bounds(Q)
        heads, carried, masses_p, masses_q = [], [], [], []
        for w in _words_upto(P.grammar, size, bodies, limit):
            words += 1
            a, b = _word_bounds(P.grammar, rows_p, w, bodies), _word_bounds(Q.grammar, rows_q, w, bodies)
            if b is None:  # a word P spells and Q cannot
                heads.append(math.inf)
                continue
            heads.append(_least_term(a.log_lo, a.log_hi, b.log_hi))
            masses_p.append((a.lo, a.hi))
            masses_q.append(b.lo)
            carried.append(_carried_divergence(a, b, in_q))
        if math.inf in heads:
            lower = math.inf
        else:  # the masses left over, each one minus a sum, between the ends the enclosures give them
            low, high = np.array(masses_p).T
            rest_lo = float(down(1.0 - bracket.sum_bounds(high)[1]))
            rest_hi = float(up(1.0 - bracket.sum_bounds(low)[0]))
            rest_q = float(up(1.0 - bracket.sum_bounds(np.array(masses_q))[0]))
            heads.append(_least_term(_log(rest_lo, -1), _log(rest_hi, 1), _log(rest_q, 1)))
            lower = max(bracket.sum_bounds(np.array(heads))[0], 0.0)
        upper = math.inf
        if math.isfinite(total):
            most = _divergence_upper(P, rows_p, rows_q, in_q)
            upper = float(up(most - bracket.sum_bounds(np.array(carried))[0]))
    estimate = total - mean if terms and math.isfinite(total) else math.nan
    return StringDivergence(total, estimate, half, mean, len(terms), lower, upper, words, size)


def posteriors_agree(p: Any, q: Any, sentence: Sequence[str], tol: float = 1e-9, bodies: Any = None) -> bool:
    """Whether `P(· | w) = Q(· | w)`: the two posteriors over the parses of `sentence` are one law
    (VII.57(c)'s equality case, per word). The two span forms are read on one span skeleton (`p` and `q`
    priced on one skeleton) and their rows compared to `tol` relative to the larger; every copy of a span form is visited with
    positive posterior probability, so equal rows are equal laws. `False` is certified: some row of the two exact
    posteriors lies in disjoint enclosures (or only one grammar spells the word). `Undecided` where the float rows
    differ by more than `tol` and no enclosures are disjoint. Refused when neither grammar spells the word."""
    P, Q = _priced(p), _priced(q)
    w = _sentence(sentence)
    fp, fq = _form(P, w, bodies), _form(Q, w, bodies)
    if fp is None and fq is None:
        raise Refused(f"neither pricing spells {list(w)!r}: there is no posterior to compare")
    if fp is None or fq is None:
        return False
    if common.skeleton(fp.grammar) != common.skeleton(fq.grammar):
        raise InvalidArgument("the two posteriors sit on different span skeletons: price both laws on one skeleton")
    a, b = common.output(fp.priced), common.output(fq.priced)
    apart = np.abs(a - b) > common.real(tol, "tol") * np.maximum(a, b)
    if not apart.any():
        return True
    x, y = (_word_bounds(r.grammar, common.log_row_bounds(r), w, bodies).rows for r in (P, Q))
    if np.any((x.log_lo > y.log_hi) | (y.log_lo > x.log_hi)):
        return False
    raise Undecided(f"the two posteriors at {list(w)!r} differ by {float(np.max(np.abs(a - b) / np.maximum(a, b))):.1g} "
                    "(relative) in some row as the floats solve them, and no row is certified to differ: the pricings are too near the critical wall "
                    "to compare at this tolerance; a larger tol compares fewer digits")


@dataclass(frozen=True)
class AmbiguityCheck:
    """The bounded ambiguity check (VII.57(b)): `witness` a word with `parses ≥ 2` parses (`math.inf` when
    infinitely many), or None when none of the `words` checked — the words yielded by the derivations of at
    most `size` nodes — has two. A witness proves ambiguity; None says nothing about longer words."""

    witness: tuple[str, ...] | None
    parses: int | float
    words: int
    size: int

    @property
    def ambiguous(self) -> bool:
        """Whether a word with two parses was found; False says nothing beyond the words checked."""
        return self.witness is not None


def ambiguous_upto(grammar: Any, size: int, bodies: Any = None, limit: int = WORD_LIMIT) -> AmbiguityCheck:
    """A bounded search for ambiguity: the first word (smallest derivations first) among those yielded by the
    derivations of at most `size` nodes that has at least two parses, each word's parses counted exactly at
    every size (`parse_by_theorem.parse_count`). Ambiguity of a context-free grammar is undecidable in
    general: this check proves ambiguity when it finds a witness and decides nothing otherwise. On the
    support of a law (a mask pricing's grammar) it checks VII.57(b)'s equality case, `H(P^y) = H(P)` iff
    one parse per word of positive probability. `grammar` is a `Grammar` or a pricing."""
    from ..parse_by_theorem import parse_count

    g = _grammar(grammar)
    words = 0
    for w in _words_upto(g, size, bodies, limit):
        words += 1
        count = parse_count(g, w, bodies)
        if count >= 2:
            return AmbiguityCheck(w, count, words, size)
    return AmbiguityCheck(None, 1, words, size)


@dataclass(frozen=True)
class StringLawCheck:
    """The bounded comparison of two string laws (VII.57(d), (f)): `same` is True when every one of the
    `words` checked has the same probability under both (to the tolerance); otherwise `word` is the first word
    whose masses are certified to differ, with its two masses `masses` as the floats give them. A difference proves
    the string laws differ; `same` speaks of the checked words only."""

    same: bool
    words: int
    size: int
    word: tuple[str, ...] | None = None
    masses: tuple[float, float] | None = None


def same_string_law(p: Any, q: Any, size: int, tol: float = 1e-9, bodies: Any = None,
                    limit: int = WORD_LIMIT) -> StringLawCheck:
    """Whether `P^y(w) = Q^y(w)` on every word yielded by either grammar's derivations of at most `size`
    nodes (the same words at other probabilities are not the same string law), each mass read on its own pricing (`word_mass`, the span form's acceptance) and compared to
    `tol` relative to the larger. Where the floats differ by more, the word is a witness only if the two masses lie in
    disjoint certified enclosures (the span form solved at the two ends of the row bounds, II.34(c)); if no word is
    one, and some word was left open, the check raises `Undecided` and names it. The two pricings may sit on different supports (mask pricings of one
    grammar): a word is the common currency. A bounded check: a differing word proves the string laws differ;
    agreement speaks of the checked words only (VII.57(d): identification from strings; (f): what strings
    cannot tell)."""
    tol = common.real(tol, "tol")
    P, Q = _priced(p), _priced(q)
    seen: set = set()
    rows: tuple | None = None
    left_open: tuple | None = None
    for source in (P.grammar, Q.grammar):
        for w in _words_upto(source, size, bodies, limit):
            if w in seen:
                continue
            seen.add(w)
            a, b = word_mass(P, w, bodies), word_mass(Q, w, bodies)
            if abs(a - b) <= tol * max(a, b):
                continue
            rows = rows or (common.log_row_bounds(P), common.log_row_bounds(Q))
            x, y = (_word_bounds(r.grammar, ends, w, bodies) for r, ends in zip((P, Q), rows))
            if x is None or y is None or x.log_lo > y.log_hi or y.log_lo > x.log_hi:
                return StringLawCheck(False, len(seen), size, w, (a, b))
            left_open = left_open or (w, a, b)
    if left_open is not None:
        w, a, b = left_open
        raise Undecided(f"the floats give {list(w)!r} the masses {a!r} and {b!r}, which differ by more than tol = {tol:g}, "
                        "and cannot certify that the exact masses differ: a pricing this near the critical wall is solved "
                        f"to fewer digits. A tol of {2 * abs(a - b) / max(a, b):.1g} compares the digits there are")
    return StringLawCheck(True, len(seen), size)
