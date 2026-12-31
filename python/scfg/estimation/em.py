"""EM in shares (G86; VI.9).

A round takes the EXPECTED PRODUCTION COUNTS under the current pricing, given what was observed, and
re-estimates the shares from them through the share map with the solved charges re-solved:

    N = expected_counts(current pricing),        Γ̄_N = count system of N,        m⁺ = 𝔪_{Γ̄_N}[N],

with the BASE shares `m⁰` on the rules `N` never reaches (VI.D4, VI.D11): not the current iterate's.
The count function (`CountFunction`) is the caller's function `expected_counts(priced) -> counts over
priced.grammar's productions`: it conditions the pricing on the observations (partly seen derivations, strings) however
the caller likes. For strings the package's own count functions are
`parse_by_theorem.sentence_counts(sentences, route="span" | "yield")` (the counting bridge on the span form or on
CONSTRAIN by the sentence's yield automaton, VII.54(d)) and `parse_by_theorem.AutomatonCounts` (observations given
as automata); both read their fit, so the check below applies (VI.9(f), G86). A count function that can
read the fit `ln L` of its observations offers `log_fit(pricing, original, kept)` (`CompleteCounts` does: `Σ_p N(p) ln P(p|R)`); `em` then checks after
every round that the fit did not fall (VI.9(c)), and raises `SolveFailed` naming both values when it
falls by more than `FIT_TOLERANCE` relatively (the rounding of the pricing; in exact arithmetic it
never falls). Counts from a law on complete derivations conserve flow with a positive
root mass, and `em_round` refuses (through the one flow checker, `sharemap.flow_checked`) counts that
do not. Every round is a closed share vector with productive support, priced by its mask: a subcritical
grammar at every round, and the fit never falls (VI.9(b),(c)).

**Damped, averaged and smoothed rounds** (VI.9(e)(ii)) are share mixtures of closed share vectors:
`scfg.mix(step, current, t)` with `step` the `Estimate` a round returned (a closed vector, zeros being
masks) gives `t·step + (1 − t)·current`, priced through the mask of its support; the fit can
fall across one (VI.9(e)(ii)'s witness). Every strictly positive fixed point of a round is a stationary point of the fit, and
every strictly positive limit point of the rounds from a fed start is such a fixed point (VI.9(d), VI.9(d)′; a
closed fixed point on a face is stationary among the closed share vectors that vanish wherever it does, and
nothing is claimed in the directions that open a zero share).

**Convergence** (VI.9(d)′, its four clauses; Lean `PricedGrammars.Book.ChapterVI.exists_isClosedShare_mapClusterPt_emIterate`, `PricedGrammars.Book.ChapterVI.tendsto_emLikelihood_emIterate_of_mapClusterPt`,
`PricedGrammars.Book.ChapterVI.tendsto_emIterate_of_mapClusterPt_of_isolated`, `PricedGrammars.Book.ChapterVI.tendsto_emIterate_of_mapClusterPt_of_finite`): (1) from every fed start the rounds have a limit point
among the closed share vectors; (2) at every strictly positive limit point `m̄` the fit's limit (it is
nondecreasing and at most zero, VI.9(c)) is the fit at `m̄`; (3) if `m̄` is moreover isolated among the
strictly positive fixed points of the round, the share iterates converge to `m̄`; (4) in particular, when
the round has finitely many strictly positive fixed points, every run with a strictly positive limit
point converges. OPEN: convergence when the strictly positive fixed points near a limit point form
a continuum (a ridge: on `S → ⟨S⟩ | ε` with the observation "every derivation" every strictly positive
share vector is fixed), and convergence toward a face. `em` runs a fixed number of rounds and reports
them; it does not decide whether a run has converged.

`complete_counts(corpus)` is the count function for completely seen derivations: the counts of the corpus,
for which one round is exactly the plug-in estimate (VI.9(e)(i)). Hence on the unweighted counts of
the first `n ≥ 1` independent draws from a pricing, one round from any fed shares (which may change
with `n` and with the draws) converges, as `n` grows, to the true shares almost surely at every
production, on either arm (VI.4′(e)(i); `PricedGrammars.Skeleton.ae_tendsto_emStep_ofCorpus`).

**At a cut pricing** (a component-supplied charge, VI.9 by the cut arm, IV.20(d)) the pricing a count
function counts under is the CUT law on `G` (II.D13), and the M-step reads the count system and the share
map on `G_cut`; a round's zeros are a closed face priced with the frozen charge kept (IV.20(d),
`front.install`).

## Implements
G86 (VI.9(a),(b): the M-step and its finishing;
VI.9(c): the fit check; VI.9(d): the rounds whose fixed points and convergence it states;
VI.9(e)(i): one round on complete counts; VI.9(e)(iii): `local_round`, the share map at the expected pooled
subtree charge of a law — a corpus, a pricing, or a posterior forgotten onto the grammar; the cut arm by IV.20(d)).

## Scope
The E-step for strings is `parse_by_theorem.sentence_counts` (span and yield routes) or
`parse_by_theorem.AutomatonCounts`; for other partial observations it is the caller's function. The skeleton the
caller's function sees shrinks as rounds mask productions (renumbered within each rule): it must read
the pricing it is handed. A count function that reads the original skeleton (such as `complete_counts`, whose
derivations are keyed by it) is an `OriginalSkeletonCounts` and is handed the original pricing, its
counts being restricted to the unmasked productions. A production masked in a round stays masked (the function cannot count
what the pricing does not have); the base `m⁰` is the pricing the run started from, kept on the
original skeleton through `Estimate.base` and `Estimate.kept`.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass
from typing import Any, Protocol, runtime_checkable

import numpy as np
import scipy.sparse as sp

from .. import systems
from ..cut import count_charge
from ..errors import InvalidArgument, SolveFailed, WrongType
from ..measure.common import same_skeleton
from ..moves.frame import read_pricing
from ..moves.inputs import kind_of, require_skeleton
from ..priced import PricedGrammar, priced_of
from ..sample import whole_number
from ..structure.span_form import SpanForm
from .corpus import Corpus, counts, tally
from .front import Estimate, install
from .sharemap import count_system, given_counts, share_map

FIT_TOLERANCE = 1e-9  # a round's ln L may sit this far (relatively) below the last: the pricing's rounding
ExpectedCounts = Callable[[PricedGrammar], Any]  # a count function on the current skeleton: any callable


class CountFunction(Protocol):
    """The count function (the E-step): `f(priced)` is the expected counts over `priced.grammar`'s productions."""

    def __call__(self, priced: PricedGrammar) -> Any: ...


@runtime_checkable
class OriginalSkeletonCounts(Protocol):
    """A count function that counts on the ORIGINAL skeleton: `em` hands it the pricing the run started
    from (or the base of the current `Estimate`) and keeps the counts of the productions still unmasked.
    It declares itself by the method `counts_on_original_skeleton`, which returns True."""

    def __call__(self, priced: PricedGrammar) -> Any: ...

    def counts_on_original_skeleton(self) -> bool:
        """True: this declares the count function to `em`."""



@dataclass(frozen=True, eq=False)
class EMRun:
    """The result of `em`: the final pricing, every round's `Estimate`, and the fit `ln L` at the start and after each
    round (None when the count function reads no fit)."""

    priced: PricedGrammar
    rounds: tuple[Estimate, ...]
    fits: tuple[float, ...] | None = None


def em_round(current: PricedGrammar | Estimate, expected_counts: Any, base: PricedGrammar | None = None) -> Estimate:
    """One EM round: the expected counts read through the share map at their count-system solution.

    `current` is the pricing the counts were taken under, or the `Estimate` of the previous round
    (its pricing is the one counted, its `base` the fallback). `expected_counts` is `{(rule, i): N}`,
    `{rule: [N…]}` or an array over that pricing's productions (productions not named count 0): finite,
    nonnegative, not all zero, flow-conserving with a positive root mass, anchored at the start.
    The rules the counts never reach keep the shares of `base` (default: the pricing itself).
    """
    priced, base, kept = _frame(current, base)
    N = given_counts(priced.grammar, expected_counts, "expected counts")
    full = np.zeros(len(base.grammar.productions))  # the counts on the original skeleton: masked ones count 0
    full[kept] = N
    bg = base.grammar
    gamma, cut = count_charge(base.resolved_charge)  # the M-step on G_cut at a cut pricing (IV.20(d))
    shares = share_map(bg, gamma, full, count_system(bg, gamma, full, cut=cut), base.shares.array, cut=cut)
    return install(base, shares)


def em(priced: PricedGrammar, expected_counts: CountFunction | OriginalSkeletonCounts, rounds: int) -> EMRun:
    """`rounds` rounds of EM from `priced`; `expected_counts(current_pricing)` is called once per round. A count
    function that reads its fit (a method `log_fit`, as `complete_counts` and `parse_by_theorem.AutomatonCounts` have)
    is asked for it at the start and after every round: `EMRun.fits`, which never falls (VI.9(c); `SolveFailed` if it
    does)."""
    priced, rounds = read_pricing(priced), whole_number(rounds, "rounds")
    read_count_function(expected_counts)
    current: PricedGrammar | Estimate = priced
    history = []
    fit = _log_fit(expected_counts, current, priced)
    fits = [fit]
    for _ in range(rounds):
        current = em_round(current, _guess(expected_counts, current, priced))
        history.append(current)
        new_fit = _log_fit(expected_counts, current, priced)
        if fit is not None and new_fit is not None and new_fit < fit - FIT_TOLERANCE * (1.0 + abs(fit)):
            raise SolveFailed(
                f"EM round {len(history)}: the fit fell from ln L = {fit!r} to {new_fit!r} (by more than the "
                f"relative tolerance {FIT_TOLERANCE:g}); VI.9(c) says it never falls in exact arithmetic, so the "
                "count function's counts are not the expected counts of its observations under the pricing it was handed"
            )
        fit = new_fit
        fits.append(fit)
    final = current.priced if isinstance(current, Estimate) else priced
    return EMRun(final, tuple(history), None if None in fits else tuple(fits))


class CompleteCounts:
    """The count function for completely seen derivations: the corpus's counts, whatever the current pricing.

    A corpus's derivations are keyed by the ORIGINAL skeleton, so it is an `OriginalSkeletonCounts`: `em` hands
    it the original pricing and restricts its counts to the productions still unmasked, instead
    of the renumbered skeleton a masking round leaves behind. Called directly it counts on the
    grammar of the pricing it is given.

    One round on these counts is the plug-in estimate (VI.9(e)(i)); on unweighted independent draws it
    converges almost surely from any fed shares (VI.4′(e)(i))
    (`PricedGrammars.Skeleton.ae_tendsto_emStep_ofCorpus`).
    """

    def __init__(self, corpus: Corpus | Any):
        self.corpus = Corpus.of(corpus)

    def counts_on_original_skeleton(self) -> bool:
        """True: `em` hands this count function the original pricing."""
        return True

    def __call__(self, priced: PricedGrammar) -> np.ndarray:
        return counts(read_pricing(priced).grammar, self.corpus).array

    def log_fit(self, pricing: PricedGrammar, original: PricedGrammar | None = None, kept: Any = None) -> float:
        """`ln L = Σ_i ω_i ln P(τ_i) = Σ_p N(p) ln P(p|R)`: the fit VI.9(c) says never falls. The corpus is one of
        `pricing`'s grammar, unless `original` and `kept` are given, as `em` gives them: then its counts `N` are taken
        on the skeleton of `original` and read at the productions `kept` in `pricing` (`Estimate.kept`)."""
        pricing = read_pricing(pricing)
        N = np.asarray(self(pricing if original is None else read_pricing(original)), dtype=float)
        logs = np.full(len(N), -np.inf)
        logs[slice(None) if kept is None else kept] = pricing.probabilities.log
        used = N > 0
        return float(np.sum(N[used] * logs[used]))


def complete_counts(corpus: Corpus | Any) -> CompleteCounts:
    """The count function for completely seen derivations (see `CompleteCounts`)."""
    return CompleteCounts(corpus)


def read_count_function(value: Any) -> None:
    """Refuse, with what to pass, an `expected_counts` that is not a function of the pricing."""
    if not callable(value):
        raise WrongType("expected_counts is a count function f(priced) -> counts over priced.grammar's productions "
                        f"(for complete derivations, complete_counts(corpus)), got {kind_of(value)}")


def _guess(count_function: Any, current: Any, original: PricedGrammar) -> Any:
    """The count function's expected counts at the current iterate, over the current pricing's productions."""
    if isinstance(count_function, OriginalSkeletonCounts) and count_function.counts_on_original_skeleton():
        # a count function that reads the ORIGINAL skeleton (a corpus's derivations): count there, keep the unmasked part
        if isinstance(current, Estimate):
            return np.asarray(count_function(current.base))[current.kept]
        return np.asarray(count_function(original))
    return count_function(current.priced if isinstance(current, Estimate) else current)


def _log_fit(count_function: Any, current: Any, original: PricedGrammar) -> float | None:
    """The count function's `log_fit` at the current iterate (None when it has none: the program cannot
    read the fit of observations it does not see, G86)."""
    reader = getattr(count_function, "log_fit", None)
    if reader is None:
        return None
    if isinstance(current, Estimate):
        return reader(current.priced, original, current.kept)
    return reader(current, original, np.arange(len(original.grammar.productions)))


def _frame(current: Any, base: PricedGrammar | None) -> tuple[PricedGrammar, PricedGrammar, np.ndarray]:
    """`(pricing counted, base on the original skeleton, positions of the pricing's productions in it)`."""
    base = None if base is None else read_pricing(base)
    if isinstance(current, Estimate):
        priced, kept, own = current.priced, current.kept, current.base
    else:
        priced = own = read_pricing(current)
        kept = np.arange(len(priced.grammar.productions))
    if base is None:
        return priced, own, kept
    same_skeleton(own, base)
    return priced, base, kept


def local_round(current: PricedGrammar | Estimate, law: Any, base: PricedGrammar | None = None) -> Estimate:
    """THE LOCAL VARIANT (VI.9(e)(iii)): the share map `𝔪_x[N_q]` at the EXPECTED POOLED SUBTREE CHARGE of a law
    `q` on complete derivations with finite mean size, instead of the count system's solution:

        N_q(p) = 𝔼_q[cnt_τ(p)],        x(S) = 𝔼_q[Γ^Σ_τ(S)] / N_q(S),        m = 𝔪_x[N_q],

    with the base `m⁰` on the rules `q` never visits — the pooled estimator (VI.3) read at a law instead of a
    corpus, with no linear algebra in the estimate. A gated closed share vector, installed priced by its mask
    (VI.9(e)(iii)); a round at it can lower the fit (VI.9(e)(iii)'s witness). `Γ^Σ_τ(S)` is the charge of
    `current` summed over the subtrees rooted at `S`-nodes (over pieces at a cut pricing, IV.20(d)).

    `current` is the pricing whose charge and base shares the round reads (or the `Estimate` of a previous
    round, as `em_round` takes it); `law` is `q`, given as one of:
    - a `Corpus` (or an iterable of derivations) of `current`'s grammar: its empirical law — the round is the
      pooled estimate of the corpus (`Pooled`);
    - a `PricedGrammar` on `current`'s skeleton: its own law (there `x` solves the count system of `N_q`, and the
      round is the plug-in at the expected counts, as `em_round` reads them);
    - a law forgotten onto `current`'s grammar: a `SpanForm` (the posterior given a sentence) or the `Change` of
      CONSTRAIN at `Law()` (the posterior given an automaton) — the expectations summed over each rule's and
      production's copies.
    Hand-back: an `Estimate` (`.priced`), as every round."""
    priced, base, kept = _frame(current, base)
    bg, g = base.grammar, priced.grammar
    gamma, cut = count_charge(base.resolved_charge)
    gamma_t = np.asarray(gamma, dtype=float)[kept]
    if not isinstance(law, (SpanForm, Corpus)) and not hasattr(law, "record"):
        law = priced_of(law)
    if isinstance(law, SpanForm):
        F = law.priced
        prod_origin = np.array([law.origin[q.key] for q in F.grammar.productions], dtype=int)
        rule_origin = [g.rule_index(law.copy_of[R][0]) for R in F.grammar.rules]
        source = law.source.grammar
    elif isinstance(law, PricedGrammar):
        F, source = law, law.grammar
        prod_origin = np.arange(len(F.grammar.productions))
        rule_origin = list(range(len(F.grammar.rules)))
    elif hasattr(law, "record") and hasattr(law.record, "product"):
        F, product = law.priced, law.record.product
        source = product.source
        prod_origin = np.array([-1 if product.origin[q.key] is None else product.origin[q.key]
                                for q in F.grammar.productions], dtype=int)
        rule_origin = [None] * len(F.grammar.rules)
        for q, o in zip(F.grammar.productions, prod_origin):
            if o >= 0:
                rule_origin[F.grammar.rule_index(q.rule)] = int(g.prod_rule[o])
    else:
        c = tally(g, Corpus.of(law), gamma_t, pieces=cut)
        return _local_install(base, bg, g, kept, gamma, cut, c.array, c.subtree_charge)
    require_skeleton(g, source, "the law of the local round (or the grammar it is forgotten onto)")
    rows = np.asarray(F.probabilities.array, dtype=float)
    FG = F.grammar
    v = systems.visitation(FG, rows, FG.start_index)
    uses = v[FG.prod_rule] * rows
    N = np.zeros(len(g.productions))
    has = prod_origin >= 0
    np.add.at(N, prod_origin[has], uses[has])
    d = np.bincount(FG.prod_rule, rows * np.where(has, gamma_t[np.maximum(prod_origin, 0)], 0.0),
                    minlength=len(FG.rules))
    C = sp.csr_matrix(FG.C_sparse, dtype=float).tocoo()
    if cut:  # pieces: a reference crossing a component boundary of the caller's grammar carries no charge up
        comp = g.component_of
        here = np.array([-1 if rule_origin[FG.prod_rule[i]] is None else comp[rule_origin[FG.prod_rule[i]]]
                         for i in C.row])
        there = np.array([-2 if rule_origin[j] is None else comp[rule_origin[j]] for j in C.col])
        keep = here == there
        C = sp.coo_matrix((C.data[keep], (C.row[keep], C.col[keep])), shape=C.shape)
    M = sp.csr_matrix(sp.csr_matrix((rows, (FG.prod_rule, np.arange(len(rows)))),
                                    shape=(len(FG.rules), len(rows))) @ C.tocsr())
    A = systems.resolvent_solve(M, d, parts=systems.blocks(FG))
    T = np.zeros(len(g.rules))
    for k, o in enumerate(rule_origin):
        if o is not None:
            T[o] += v[k] * A[k]
    return _local_install(base, bg, g, kept, gamma, cut, N, T)


def _local_install(base: PricedGrammar, bg: Any, g: Any, kept: np.ndarray, gamma: np.ndarray, cut: bool,
                   N: np.ndarray, T: np.ndarray) -> Estimate:
    """`𝔪_x[N]` at `x = T/N(R)` on the base skeleton (`m⁰` where `N(R) = 0`), installed by its mask."""
    full = np.zeros(len(bg.productions))
    full[kept] = N
    pooled = np.zeros(len(bg.rules))
    for k, R in enumerate(g.rules):
        pooled[bg.rule_index(R)] = T[k]
    visits = np.bincount(bg.prod_rule, full, minlength=len(bg.rules))
    x = np.where(visits > 0, pooled / np.where(visits > 0, visits, 1.0), 0.0)
    if not np.all(np.isfinite(N)) or not N.any():
        raise InvalidArgument("the law visits no production: there is nothing to read")
    shares = share_map(bg, gamma, full, x, base.shares.array, cut=cut)
    return install(base, shares)
