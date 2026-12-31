"""Parsing by theorem: what the yield automaton and the span form give a sentence (VII.54, VII.55; G98).

Every function here is a thin instance of what the program already does — CONSTRAIN by a yield automaton or
the span form at the conditional share vector, the acceptance probability, ENUMERATE's probability order,
visitation, the drawer — never a new probability computation:

- `k_best_parses(pricing, w, k)`: the first `k` of ENUMERATE's probability order on the span grammar
  (`structure.span_form`), read through forgetting — the `k` parses of `w` of largest posterior mass, with the
  enumeration's stopping test (II.49(b)), checked against the floats' tail with a 1e-13 margin, not a certificate
  (VII.54(a));
- `surprisal(pricing, w)`: `−ln P_m(w)`, the divergence of the posterior from the base (VII.54(b), VII.53(b)),
  read on the span form (`SpanForm.surprisal`); `perplexity(pricing, sentences,
  omega)`: the exponential of the `ω`-weighted mean surprisal (the code length of the fit, `ω` normalised to sum
  one as the data-provenance weights of an observation set are); `recognised(pricing, w)`: the sentence has a span
  form;
- prefixes (VII.54(e)): `viable(pricing, u)` (CONSTRAIN by the prefix automaton of `u` is not refused),
  `next_token_odds(pricing, u)` (`t ↦` the ratio of the acceptance masses of the prefix automata of `u·t` and
  `u`, over the tokens `t` with `u·t` viable), `completions(pricing, u)` (the conditional at the prefix
  automaton, drawn exactly: `Drawer(pricing, prefix automaton)`);
- THE COUNTING BRIDGE (VII.54(d)) as the program's own E-step: `constrained_counts(pricing, automaton)` is
  the expected uses of each production of the caller's grammar under its law given the observation the
  automaton recognises — the sum over the production's copies in the constrained grammar of their expected uses
  at the conditional share vector (visitation times the row, one linear solve). `AutomatonCounts` is the count
  function (`estimation.em`'s `CountFunction`) over a weighted set of such observations, `sentence_counts` the one over
  a weighted set of sentences (optionally with marked constituents) through the span form, or through the
  yield automaton (`route="yield"`): `em(pricing, sentence_counts(sentences), rounds)` runs EM in shares
  unchanged on string observations with no inside–outside code of its own. Both read their fit (the
  `ω`-weighted log acceptance), so `em` checks that it never falls.
- ANNEALED AND VITERBI ROUNDS, BY TARGET (VII.54(f)′, VII.54(f)″): the program measures and hands back, the caller
  selects; nothing tempered steers the program's own rounds. `tempered_counts(pricing, observations, beta, omega)`
  is the count table of the escort at `β` of each posterior (the escort of the forest's pricing, read through the
  counting bridge at its share vector), flow-conserving with root mass one: the caller may hand it to TARGET
  (`target.from_expected_counts`), the annealed round, which never lowers `tempered_fit` (`L_β`, the annealing
  free energy, from each forest's powered sum). `best_parses(pricing, sentences)` hands back ENUMERATE's first
  parse per sentence, and `best_parse_counts(pricing, sentences, omega)` their `ω`-weighted uses, a count table
  of root mass one: the caller may hand it to TARGET, the Viterbi round (the same share vector the plug-in gives
  the corpus of the best parses), which never lowers `best_parse_fit`. Both rounds re-enter by the share map, TARGET at
  measured counts. What each hand-back is and which test takes it back in: ARCHITECTURE.md, "What the program
  hands back".

The conditioned laws are drawn (`Drawer`) or installed (`pricing.constrain(yield_automaton, shares=Law())`,
`span_form(...)`), as the call selects. Nothing edits a probability.

## Implements
VII.54(a) (k-best), (b) (surprisal, perplexity, recognition), (d) (the counting bridge as the E-step; VI.9 with
the program's own expected counts for sentences, sentences with marks and any constraint automaton), (e)
(prefixes, next-token odds, completions), (f) (the tempered counts and fit, the best parses, their counts and fit: the
measurements the caller's annealed and Viterbi rounds read); VII.55(c) through `structure.span_form`; G98.
VII.57 (G104): the chain rule at the yield per derivation (`chain_rule`, `parse_surprisal`), the parse entropy of a
word (`parse_entropy`), the parse count (`parse_count`, infinite exactly when the word's span grammar is cyclic);
the string entropy and divergence are `measure.strings`, the yield-neutral cycles `structure.yield_neutral_cycles`.

## Scope
VII.54(c) (tempering and mixing on the forest) adds no function: the escort and the geometric mixture of a
posterior are `moves.escort` / `moves.geometric_mix` applied to `span_form(...).priced` (the tempered counts read
the first). No function here runs a round: the annealed and Viterbi rounds are TARGET, called by the caller on
the count tables handed back. The ascent clauses are proved: an annealed round never lowers its tempered fit
(VII.54(f)′, `PricedGrammars.Book.ChapterVII.annealedRound_theory`) and a Viterbi round never lowers its best-parse fit
(VII.54(f)″, `PricedGrammars.Book.ChapterVII.viterbiRound_theory`); the tests check them on runs, nothing checks them at
run time. The best parses are offered for sentences (the span form's enumeration); the drawing route
(draws from the forest escort, `Drawer(escort(span_form(...).priced, beta))`) is supported and not wrapped.
The observations a count function counts are what the program has an automaton for: sentences (the span form or the yield
automaton), sentences with marked constituents (the span form), and any `Automaton` the caller brings (a yield automaton
of any token automaton, a structural automaton, their product); a tree seen down to a frontier has no automaton in
this package and is not offered. The fibre of a tree under a refinement (an annotation, a duplication) is not an
automaton here either: its count function is `estimation.split_merge.fibre_counts` (VI.35(c)). A count function's observation is rebuilt on the
skeleton it is handed (EM masks the productions no observation uses), so an observation tied to one grammar
(a `YieldAutomaton`) is given as a function of the grammar. The token alphabet of `next_token_odds` is the
grammar's own (the tokens of its production bodies).
"""

from __future__ import annotations

import math
from collections.abc import Callable, Iterable, Sequence
from dataclasses import dataclass
from typing import Any

import numpy as np

from .derivation import Derivation
from .draw import Drawer, log_probability
from .draw_conditioning import ConditionalLaw
from .enumeration import enumerate as _enumerate
from .errors import InvalidArgument, Refused, Undecided, WrongType
from .grammar import Grammar
from .measure.common import log_output
from .measure.counting_sequence import discovery_exponent
from .measure.entropy import entropy
from .measure.visitation import production_visits
from .moves.inputs import number_array
from .moves.laws import _abscissa_reason, escort
from .priced import PricedGrammar, priced_of
from .structure import Constrain, Law, TokenAutomaton, YieldAutomaton
from .structure.automaton import Automaton
from .structure.span_form import SpanForm, span_form, span_skeleton
from .structure.yield_automaton import _body, body_plan, lacks_tokens
from .systems import certified_least_solution

__all__ = [
    "AutomatonCounts", "ChainRule", "SentenceCounts", "SpanForm", "best_parse_counts", "best_parse_fit",
    "best_parses", "chain_rule", "completions", "constrained_counts", "k_best_parses", "next_token_odds",
    "parse_count", "parse_entropy", "parse_surprisal", "perplexity", "recognised", "sentence_counts", "span_form",
    "surprisal", "tempered_counts", "tempered_fit", "viable", "word_of",
]


def _priced(pricing: Any) -> PricedGrammar:
    p = priced_of(pricing)
    if not isinstance(p, PricedGrammar):
        raise WrongType(f"expected a PricedGrammar (a Grammar: call .price() first), not {type(p).__name__}")
    return p


def _words(pricing: PricedGrammar, token_automaton: TokenAutomaton) -> YieldAutomaton:
    return YieldAutomaton(pricing.grammar, None, token_automaton)


def _log_acceptance(p: PricedGrammar, automaton: Automaton) -> float:
    """`ln P_m(the automaton accepts)`."""
    return ConditionalLaw(p, automaton).log_acceptance_probability()


def _accepts_something(automaton: YieldAutomaton) -> bool:
    """CONSTRAIN's refusal test (VII.25(a)): some accepting state is attainable from the start."""
    return any(automaton.accepts(e) for e in automaton.attained()[automaton.grammar.start])


# -- exact parses, k-best, surprisal (VII.54(a),(b)) ----------------------------------------------------


def k_best_parses(pricing: Any, sentence: Sequence[str], k: int, marks: Iterable[Any] = (),
                  bodies: Any = None) -> tuple[Derivation, ...]:
    """The `k` parses of `sentence` of largest posterior mass (fewer when it has fewer), most probable first:
    ENUMERATE's probability order on the span grammar, read through forgetting: the first `k` pass II.49(b)'s
    stopping test, checked against the floats' tail with a 1e-13 margin (not a certificate). With `marks`, pairs
    `(a, b)` bracketing words `a+1..b`, among the parses respecting them: no node crosses a mark, and a mark does not
    force a constituent, so a parse with no node on exactly the words marked is kept. Refused when the grammar
    cannot spell the sentence."""
    form = span_form(_priced(pricing), sentence, marks, bodies)
    return tuple(form.forget(d) for d in _enumerate(form.priced, 0, k, order="probability"))


def surprisal(pricing: Any, sentence: Sequence[str]) -> float:
    """`−ln P_m(w)`: the divergence of the posterior over the parses of `w` from the base (VII.54(b)), read on the
    span form. Refused when the grammar cannot spell `w`.
    Hand-back: a measurement, nothing takes it back in (ARCHITECTURE.md, "What the program hands back")."""
    return float(span_form(_priced(pricing), sentence).surprisal())


def perplexity(pricing: Any, sentences: Sequence[Sequence[str]], omega: Sequence[float] | None = None) -> float:
    """The perplexity PER SENTENCE, `exp(Σ_i ω_i · surprisal(w_i))`, the `ω` (data-provenance weights, positive;
    equal by default) normalised to sum one: no division by the lengths, so it grows with them. The language
    modeller's figure per token is `exp(Σ_i surprisal(w_i) / Σ_i len(w_i))`, over the same `surprisal`. Refused when the grammar
    cannot spell one of the sentences."""
    sentences = list(sentences)
    w = _omega(omega, len(sentences))
    return float(math.exp(sum(wi * surprisal(pricing, s) for wi, s in zip(w, sentences))))


def recognised(pricing: Any, sentence: Sequence[str]) -> bool:
    """Whether the grammar spells `sentence`: it has a span form (`structure.span_form.span_skeleton`)."""
    try:
        span_skeleton(_priced(pricing).grammar, sentence)
    except Refused:
        return False
    return True


# -- prefixes (VII.54(e)) -----------------------------------------------------------------------------------


def viable(pricing: Any, prefix: Sequence[str]) -> bool:
    """Whether some derivation's yield starts with `prefix`: CONSTRAIN by the prefix automaton is not refused."""
    return _accepts_something(_words(_priced(pricing), TokenAutomaton.prefix(prefix)))


def next_token_odds(pricing: Any, prefix: Sequence[str]) -> dict[str, float]:
    """`t ↦ P(yield starts with u·t) / P(yield starts with u)` over the grammar's tokens `t` with `u·t` viable:
    the ratio of the acceptance masses of the two prefix automata. Their sum is the probability, given the
    prefix, that the yield goes on past it. Refused when `prefix` is not viable. One automaton is read per token of
    the grammar: seconds a call on the grammar of a programming language."""
    p = _priced(pricing)
    u = list(prefix) if not isinstance(prefix, str) else prefix
    here = _words(p, TokenAutomaton.prefix(u))
    if not _accepts_something(here):
        why = lacks_tokens(u, _alphabet(p.grammar)) or "no derivation's yield starts with it"
        raise Refused(f"the prefix {list(u)!r} is not viable: {why}")
    log_mass = _log_acceptance(p, here)
    out = {}
    for t in _alphabet(p.grammar):
        there = _words(p, TokenAutomaton.prefix(list(u) + [t]))
        if _accepts_something(there):
            out[t] = math.exp(_log_acceptance(p, there) - log_mass)
    return out


def completions(pricing: Any, prefix: Sequence[str]) -> Drawer:
    """The derivations whose yield starts with `prefix`, at the grammar's own odds given it: the drawer of the
    prefix automaton's yield automaton (exact, top-down). Refused when `prefix` is not viable."""
    p = _priced(pricing)
    return Drawer(p, _words(p, TokenAutomaton.prefix(prefix)))


def _alphabet(g: Grammar) -> tuple[str, ...]:
    return tuple(sorted({s for q in g.productions for s in q.body if isinstance(s, str)}))


# -- the counting bridge: the program's own E-step (VII.54(d)) --------------------------------------------


def constrained_counts(pricing: Any, automaton: Automaton) -> np.ndarray:
    """The expected uses of each production of `pricing`'s grammar under its law given that `automaton`
    accepts: CONSTRAIN at the conditional share vector (`Law()`), the expected uses of every copy there
    (visitation times the row), summed over the copies of each production (the fresh start counts nothing).
    Refused when the automaton accepts no derivation."""
    p = _priced(pricing)
    change = Constrain(automaton).apply(p, Law())
    product = change.record.product
    q = change.priced
    uses = production_visits(q).array
    out = np.zeros(len(p.grammar.productions))
    for k, r in enumerate(q.grammar.productions):
        o = product.origin[r.key]
        if o is not None:
            out[o] += uses[k]
    return out


Observation = Automaton | Callable[[Grammar], Automaton]


def _automaton_on(observation: Observation, grammar: Grammar) -> Automaton:
    """An observation's automaton on `grammar` (an `Automaton`, or a function of the grammar)."""
    a = observation if isinstance(observation, Automaton) else observation(grammar)
    if isinstance(a, YieldAutomaton) and a.grammar != grammar:
        raise InvalidArgument("a yield automaton is tied to its grammar's bodies: give the observation as a "
                              "function of the grammar (lambda g: YieldAutomaton(g, token_automaton))")
    return a


class AutomatonCounts:
    """The count function (`estimation.em.CountFunction`) of a weighted set of observations, each recognised by a
    constraint automaton: `f(pricing) = Σ_i ω_i · constrained_counts(pricing, 𝒜_i)` with `ω` normalised to sum
    one (VI.D11). Each observation is an `Automaton` that reads any skeleton (a structural automaton) or a
    function `grammar ↦ Automaton` (a yield automaton, rebuilt on the skeleton each round is handed). It
    reads its fit, `ln L = Σ_i ω_i ln P(𝒜_i accepts)`, which `em` checks never falls."""

    def __init__(self, observations: Sequence[Observation], omega: Sequence[float] | None = None):
        self.observations = tuple(observations)
        if not self.observations:
            raise InvalidArgument("a count function reads at least one observation")
        for o in self.observations:
            if not (isinstance(o, Automaton) or callable(o)):
                raise WrongType(f"an observation is an Automaton or a function of the grammar, not {type(o).__name__}")
        self.omega = _omega(omega, len(self.observations))

    def automaton(self, i: int, grammar: Grammar) -> Automaton:
        """The `i`-th observation's automaton on `grammar`."""
        return _automaton_on(self.observations[i], grammar)

    def __call__(self, pricing: PricedGrammar) -> np.ndarray:
        p = _priced(pricing)
        return sum(w * constrained_counts(p, self.automaton(i, p.grammar)) for i, w in enumerate(self.omega))

    def log_fit(self, pricing: PricedGrammar, original: Any = None, kept: Any = None) -> float:
        """`Σ_i ω_i ln P(𝒜_i accepts)` under `pricing`."""
        p = _priced(pricing)
        return float(sum(w * _log_acceptance(p, self.automaton(i, p.grammar))
                         for i, w in enumerate(self.omega)))


class SentenceCounts:
    """The count function of a weighted set of sentences (see `sentence_counts`)."""

    def __init__(self, sentences: Sequence[Sequence[str]], omega: Sequence[float] | None = None,
                 marks: Sequence[Iterable[Any]] | None = None, route: str = "span", normalise: bool = True):
        self.sentences = tuple(tuple(s) if not isinstance(s, str) else s for s in sentences)
        if not self.sentences:
            raise InvalidArgument("a count function reads at least one sentence")
        if route not in ("span", "yield"):
            raise InvalidArgument(f"route is 'span' or 'yield', got {route!r}")
        if marks is not None:
            marks = tuple(tuple(m) for m in marks)
            if len(marks) != len(self.sentences):
                raise InvalidArgument(f"marks: one collection of marks per sentence, got {len(marks)} for "
                                      f"{len(self.sentences)} sentences")
            if route == "yield" and any(marks):
                raise InvalidArgument("marked constituents are spans, not a condition on the yield: they are read "
                                      "on the span form (route='span')")
        self.marks = marks or tuple(() for _ in self.sentences)
        self.route = route
        self.omega = _omega(omega, len(self.sentences), normalise)
        self._cache: tuple[PricedGrammar, list] | None = None

    def _forms(self, p: PricedGrammar) -> list:
        """Per sentence its span form (route "span") or yield automaton (route "yield") on `p`, cached for
        the one pricing last handed (the round's counts and its fit read the same)."""
        if self._cache is not None and self._cache[0] is p:
            return self._cache[1]
        if self.route == "span":
            forms = [span_form(p, w, m) for w, m in zip(self.sentences, self.marks)]
        else:
            forms = [_words(p, TokenAutomaton.sentence(w)) for w in self.sentences]
        self._cache = (p, forms)
        return forms

    def __call__(self, pricing: PricedGrammar) -> np.ndarray:
        p = _priced(pricing)
        forms = self._forms(p)
        if self.route == "span":
            return sum(w * f.expected_counts() for w, f in zip(self.omega, forms))
        return sum(w * constrained_counts(p, a) for w, a in zip(self.omega, forms))

    def log_fit(self, pricing: PricedGrammar, original: Any = None, kept: Any = None) -> float:
        """`Σ_i ω_i ln P_m(w_i)` (with marks: the mass of the parses respecting them)."""
        p = _priced(pricing)
        forms = self._forms(p)
        if self.route == "span":
            return float(sum(w * f.log_acceptance() for w, f in zip(self.omega, forms)))
        return float(sum(w * _log_acceptance(p, a) for w, a in zip(self.omega, forms)))


def sentence_counts(sentences: Sequence[Sequence[str]], omega: Sequence[float] | None = None,
                    marks: Sequence[Iterable[Any]] | None = None, route: str = "span",
                    normalise: bool = True) -> SentenceCounts:
    """The count function of the sentences `sentences` (token lists) with data-provenance weights `omega` (positive;
    equal by default; normalised to sum one): `f(pricing)` is `Σ_i ω_i` times the expected production uses
    given `w_i` — the counting bridge on the span form (`route="span"`, the default; `marks[i]` the marked
    constituents of sentence `i`, pairs `(a, b)` bracketing words `a+1..b`: the parses with a node that crosses a mark
    are left out, those with no node on exactly the words marked are kept) or on CONSTRAIN by the sentence's yield automaton (`route="yield"`). The
    grammar's own production bodies spell the sentences. Hand it to `estimation.em`.

    `normalise=False` keeps the weights as given (one each by default): the counts are then those of `n` sentences,
    the scale on which a prior strength of `map_em` is read in sentences."""
    return SentenceCounts(sentences, omega, marks, route, normalise)


# -- annealed and Viterbi rounds, by TARGET (VII.54(f)′, VII.54(f)″) ---------------------------------------------


def _forest(p: PricedGrammar, observation: Any) -> tuple[PricedGrammar, np.ndarray, float]:
    """The observation's forest: the conditional pricing `q` (the posterior over its derivations), the map from
    `q`'s productions to `p`'s (`-1` for the fresh start, which copies none), and `ln P_m(observation)`. A token
    list is read on its span form; an `Automaton` (or a function `grammar ↦ Automaton`) by CONSTRAIN at `Law()`."""
    if isinstance(observation, Automaton) or callable(observation):
        a = _automaton_on(observation, p.grammar)
        change = Constrain(a).apply(p, Law())
        q, origin = change.priced, change.record.product.origin
        log_mass = _log_acceptance(p, a)
    else:
        form = span_form(p, observation)
        q, origin, log_mass = form.priced, form.origin, form.log_acceptance()
    at = np.array([-1 if origin[r.key] is None else origin[r.key] for r in q.grammar.productions], dtype=int)
    return q, at, log_mass


def _observations(sentences: Any) -> list:
    out = list(sentences)
    if not out:
        raise InvalidArgument("at least one observation (a sentence, or a constraint automaton) is read")
    return out


def tempered_counts(pricing: Any, sentences: Sequence[Any], beta: float,
                    omega: Sequence[float] | None = None) -> np.ndarray:
    """The TEMPERED COUNTS at `beta` (VII.54(f)′): per observation, the expected uses of every production under
    the escort at `beta` of the posterior over its parses — the escort of the forest's pricing (VII.54(c),
    `moves.escort` on the span grammar or the constrained grammar) read through the counting bridge (the
    expected uses of every copy at the escort's share vector, summed over each production's copies) — and
    their `ω`-weighted sum (`ω` positive, equal by default, normalised to sum one). An array over `pricing`'s
    productions that conserves flow with root mass one: the count table TARGET takes
    (`target.from_expected_counts`). At `beta = 1` the counts of `sentence_counts`.

    An observation is a sentence (a token list, read on its span form) or a constraint automaton (an
    `Automaton`, or a function `grammar ↦ Automaton` as `AutomatonCounts` takes). Refused, naming the
    abscissa, when `beta` is not above a forest's escort abscissa of convergence (its discovery exponent; `0`
    for a finite forest, so every `beta > 0` is admitted there); refused when the grammar cannot spell a
    sentence. Measured and handed back: nothing here installs a grammar or steers a round. Hand-back: the
    table goes back in through TARGET (ARCHITECTURE.md, "What the program hands back")."""
    p = _priced(pricing)
    obs = _observations(sentences)
    w = _omega(omega, len(obs))
    out = np.zeros(len(p.grammar.productions))
    for wi, o in zip(w, obs):
        q, at, _ = _forest(p, o)
        uses = production_visits(escort(q, beta)).array
        kept = at >= 0
        np.add.at(out, at[kept], wi * uses[kept])
    return out


def tempered_fit(pricing: Any, sentences: Sequence[Any], beta: float,
                 omega: Sequence[float] | None = None) -> float:
    """The TEMPERED FIT `L_β(m) = (1/β) Σ_i ω_i ln Σ_{τ ∈ O_i} P_m(τ)^β` (the annealing free energy;
    VII.54(f)′), read off each forest's powered sum with no enumeration: `ln P_m(O_i) + (1/β) ln Y_β(start)`,
    `Y_β` the certified least solution of the forest's tree system at its posterior rows raised to `β` (the
    escort's own decision above its abscissa of convergence, II.38(b)). At `beta = 1` the fit of
    `sentence_counts` (`Σ_i ω_i ln P_m(O_i)`).
    The annealed round — TARGET at `tempered_counts` — never lowers it. Observations, weights and refusals as
    `tempered_counts`."""
    p = _priced(pricing)
    obs = _observations(sentences)
    w = _omega(omega, len(obs))
    beta = float(beta)
    if not math.isfinite(beta):
        raise InvalidArgument(f"beta must be a finite real, got {beta}")
    total = 0.0
    for wi, o in zip(w, obs):
        q, _, log_mass = _forest(p, o)
        if not beta > 0:
            raise Refused(_abscissa_reason(beta, discovery_exponent(q)))
        try:
            solution = certified_least_solution(q.grammar, beta * log_output(q), strict=True)
        except Undecided as err:
            raise Undecided(f"no tempered fit at beta = {beta:g}: the floats cannot tell whether beta is above "
                            f"the forest's abscissa of convergence beta* = {discovery_exponent(q):.10g} ({err})", err.certificate,
                            err.spectral_radius) from err
        log_y = float(solution.log[q.grammar.start_index])
        if not math.isfinite(log_y):
            raise Refused(_abscissa_reason(beta, discovery_exponent(q)))
        total += wi * (log_mass + log_y / beta)
    return float(total)


def best_parses(pricing: Any, sentences: Sequence[Sequence[str]]) -> tuple[Derivation, ...]:
    """One parse per sentence, the most probable: the first of ENUMERATE's probability order on its span form
    (`k_best_parses(pricing, w, 1)`, VII.54(a)), handed back as derivations of `pricing`'s grammar — data the
    caller may use; the Viterbi round reads their uses through `best_parse_counts` (TARGET). Refused when the
    grammar cannot spell a sentence. Hand-back: ARCHITECTURE.md, "What the program hands back"."""
    p = _priced(pricing)
    return tuple(k_best_parses(p, w, 1)[0] for w in _observations(sentences))


def best_parse_counts(pricing: Any, sentences: Sequence[Sequence[str]],
                      omega: Sequence[float] | None = None) -> np.ndarray:
    """The BEST-PARSE COUNTS (VII.54(f)″): the `ω`-weighted uses of every production in the best parses
    (`best_parses`; `ω` positive, equal by default, normalised to sum one). An array over `pricing`'s
    productions that conserves flow with root mass one: the count table TARGET takes
    (`target.from_expected_counts`), the Viterbi round, which never lowers `best_parse_fit`. TARGET at it
    installs the share vector the plug-in (`estimate`) gives the corpus of the best parses — read here as a
    condition the caller submits, not as observations. Refused when the grammar cannot spell a sentence.
    Measured and handed back (ARCHITECTURE.md, "What the program hands back")."""
    p = _priced(pricing)
    obs = _observations(sentences)
    w = _omega(omega, len(obs))
    pos = p.grammar.production_positions
    out = np.zeros(len(p.grammar.productions))
    for wi, d in zip(w, best_parses(p, obs)):
        for node in d.nodes():
            out[pos[node.production.key]] += wi
    return out


def best_parse_fit(pricing: Any, sentences: Sequence[Sequence[str]], omega: Sequence[float] | None = None) -> float:
    """The BEST-PARSE FIT `Σ_i ω_i ln max_{τ ∈ O_i} P_m(τ)` (`ω` normalised to sum one; VII.54(f)″): the Viterbi
    round never lowers it."""
    p = _priced(pricing)
    obs = _observations(sentences)
    w = _omega(omega, len(obs))
    return float(sum(wi * log_probability(p, d) for wi, d in zip(w, best_parses(p, obs))))


def _omega(omega: Sequence[float] | None, n: int, normalise: bool = True) -> np.ndarray:
    if n == 0:
        raise InvalidArgument("at least one observation is read")
    if omega is None:
        return np.full(n, 1.0 / n if normalise else 1.0)
    w = number_array(list(omega) if isinstance(omega, Iterable) else omega, "omega")
    if w.shape != (n,):
        raise InvalidArgument(f"omega: one weight per observation, got {w.size} for {n}")
    if not np.all(np.isfinite(w)) or not np.all(w > 0):
        raise InvalidArgument("omega: every data-provenance weight is a positive number")
    if not normalise:
        return w
    w = w / w.max()  # the sum of the largest doubles is no double
    return w / w.sum()


def word_of(derivation: Derivation, bodies: Any = None) -> tuple[str, ...]:
    """The yield of `derivation`: its tokens left to right, read through the grammar's own production bodies
    (`bodies=None`, `Derivation.tokens`) or through `bodies` (a mapping from production key to a body, tokens
    and `Ref`s, as the span form and the yield automaton read it)."""
    if bodies is None:
        return tuple(derivation.tokens)
    out: list[str] = []
    stack: list[Any] = [derivation]
    plans: dict = {}
    while stack:
        item = stack.pop()
        if isinstance(item, str):
            out.append(item)
            continue
        p = item.production
        plan = plans.get(p.key)
        if plan is None:
            plan = plans[p.key] = body_plan(p, _body(bodies, p))
        lead, pieces = plan
        expanded: list[Any] = list(lead)
        for ref, after in pieces:
            expanded.append(item.children[ref])
            expanded.extend(after)
        stack.extend(reversed(expanded))
    return tuple(out)


def parse_surprisal(pricing: Any, derivation: Derivation, bodies: Any = None) -> float:
    """`−ln P(τ | yield τ)`: the surprise of the parse `τ` given its word, the posterior mass of `τ` among the
    parses of its word read on the span form (`SpanForm.posterior`) — zero exactly when the word has one parse
    (VII.57(a), the parse term of the chain rule). Hand-back: a measurement, nothing takes it back in."""
    p = _priced(pricing)
    form = span_form(p, word_of(derivation, bodies), (), bodies)
    return float(-log_probability(form.priced, form.lift(derivation)))


def parse_entropy(pricing: Any, sentence: Sequence[str], bodies: Any = None) -> float:
    """`H(P(· | w)) = −Σ_τ P(τ|w) ln P(τ|w)`, in nats: the entropy of the posterior over the parses of `w`, the
    derivation entropy (II.9's closed form, `measure.entropy`) of the span form's pricing — the parse term of
    the chain rule for entropy (VII.57(a)); zero exactly when `w` has one parse. Finite also when `w` has
    infinitely many parses (the posterior is a subcritical law on the span grammar). Refused when the grammar
    cannot spell `w`. Hand-back: a measurement, nothing takes it back in."""
    return float(entropy(span_form(_priced(pricing), sentence, (), bodies).priced))


@dataclass(frozen=True)
class ChainRule:
    """The chain rule at the yield for one derivation `τ` of word `w` (VII.57(a)):
    `derivation = word + parse`, i.e. `−ln P(τ) = −ln P^y(w) − ln P(τ | w)`.

    `derivation` is `−ln P(τ)` (the pricing output along `τ`), `word` the surprisal `−ln P^y(w)` (the span
    form's acceptance), `parse` the parse surprisal `−ln P(τ | w)`, `residual` = `derivation − word − parse`
    (zero up to rounding), `sentence` the word."""

    sentence: tuple[str, ...]
    derivation: float
    word: float
    parse: float

    @property
    def residual(self) -> float:
        """`derivation − word − parse`: zero up to rounding."""
        return self.derivation - self.word - self.parse


def chain_rule(pricing: Any, derivation: Derivation, bodies: Any = None) -> ChainRule:
    """The three surprises of the chain rule at the yield for `derivation` (VII.57(a)): the derivation's
    `−ln P(τ)`, its word's `−ln P^y(yield τ)` and its parse's `−ln P(τ | yield τ)`, each read independently —
    the first off the pricing output, the second off the span form's acceptance, the third off the span
    grammar's pricing at the lifted derivation — so `residual` checks the identity. Hand-back: a measurement."""
    p = _priced(pricing)
    w = word_of(derivation, bodies)
    form = span_form(p, w, (), bodies)
    return ChainRule(w, float(-log_probability(p, derivation)), float(form.surprisal()),
                     float(-log_probability(form.priced, form.lift(derivation))))


def parse_count(grammar: Any, sentence: Sequence[str], bodies: Any = None) -> int | float:
    """The number of parses of `sentence` from the start (VII.57(e)): `0` when the grammar cannot spell it,
    `math.inf` when it has infinitely many, else the exact count (a Python int). Read on the span skeleton
    (`structure.span_form.span_skeleton`, the CKY items of the word, productive from the start copy): its
    derivations, forgotten, are the parses one for one, so the count is infinite exactly when the span
    grammar has a cyclic component (VII.57(e), the forest form) — equivalently when a rule of a parse lies
    on a yield-neutral cycle (`structure.yield_neutral_cycles`; VII.57(e), the cycle form);
    otherwise the derivations are counted bottom-up over the condensation. `grammar` is a `Grammar` or
    anything carrying a pricing. A measurement of the skeleton: no pricing is read."""
    g = grammar if isinstance(grammar, Grammar) else getattr(priced_of(grammar), "grammar", None)
    if not isinstance(g, Grammar):
        raise WrongType(f"parse_count reads a Grammar or a pricing, not {type(grammar).__name__}")
    try:
        built, _, _, _ = span_skeleton(g, sentence, (), bodies)
    except Refused:
        return 0
    forest = built.grammar
    if any(c.cyclic for c in forest.condensation):
        return math.inf
    count = [0] * len(forest.rules)
    pos = forest.rule_positions
    for component in forest.condensation:  # bottom-up: every child's count is known
        (R,) = component.rules
        total = 0
        for q in forest.rule(forest.rules[R]):
            term = 1
            for S in q.refs:
                term *= count[pos[S]]
            total += term
        count[R] = total
    return count[forest.start_index]
