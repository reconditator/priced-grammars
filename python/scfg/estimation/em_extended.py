"""EM in shares extended: the MAP round and the generalised round (G97; VI.33, VI.34).

**The MAP round** (VI.33). A prior is a base pricing `m⁰` and a strength `N^pr > 0`, read as COUNTS:
`N^pr` derivations' worth of the base's expected production uses `t^0_s` (VI.D16; the pseudo-counts of
G87, `estimators.prior_counts`). Each round adds them to the guessed counts and reads the sum through
the share map at its count-system solution, exactly as a plain round reads the guesses:

    N^pr_m = N_m + N^pr·t^0_s,        m^{pr+} = 𝔪_{Γ̄_{N^pr_m}}[N^pr_m].

**The strength is weighed against the total weight of the guessed counts.** That total is what the count
function makes it: `n` for `complete_counts` of `n` derivations (each weighs one), ONE for `fibre_counts` and
`parse_by_theorem.sentence_counts`, which normalise the observations' weights. So a prior worth `N^pr` of `n` observed
derivations is `strength = N^pr` with `complete_counts` and `strength = N^pr/n` with a normalised count function (or
`fibre_counts(..., normalise=False)`, whose total weight is `n`).

The augmented counts are strictly positive and conserve flow with root mass `Σ_i ω_i + N^pr`, so every
round is a STRICTLY POSITIVE share vector — no mask, no gate, no floor — whose pricing output is
`N^pr_m(p)/N^pr_m(R)` at every rule; rules the observations never visit carry the base's output exactly
(VI.33(a)). The AUGMENTED FIT `LL^pr(m) = LL(m) + N^pr Σ_p t^0_s(p) ln P_m(p|R)` never falls (VI.33(b)).
When every observation is a finite set of derivations whose largest size is `B`, every round's output
row is at least `N^pr t^0_s(p) / (N^pr v⁰_s(R) + W·B)` (`W = Σ_i ω_i`, one in the book's
normalisation): the iterates stay among strictly positive share vectors and so does every limit point
(VI.33(c)). That bound is CHECKED (`map_em(..., max_size=B)`), never imposed: nothing is floored.
The prior conserves flow, so it never tips a grammar with a cyclic component out of the safe zone; a
uniform pseudo-count added to the rows can (VI.33(d), the witness in the tests).

**The generalised round** (VI.34). `expected_fit(current, counts)` is `Q_m`: the expected complete-data
fit `Q_m(m′) = Σ_p N_m(p) ln P_{m′}(p|R)` of a candidate `m′` under the guesses `N_m` made at the current
iterate `m` (−∞ when the candidate's support misses a guessed production). Any candidate with
`Q_m(m′) ≥ Q_m(m)` raises the fit, `LL(m′) ≥ LL(m)` (VI.34(a)). The program OFFERS rounds with that
check and reports a candidate that fails it instead of taking it (`Offer.accepted`):

- `offer_mixture(current, counts, theta, other)`: the damped, averaged or smoothed round
  `(1 − ϑ)m⁺ + ϑm′` (VI.9(e)(ii); `other` defaults to the current iterate: damping). Share mixing is not
  row mixing, so a damped round need not raise `Q_m`; the witness of VI.9(e)(ii) fails the check;
- `offer_partial(current, counts, rules)`: the partial round, TAKEN IN SHARES: the plain round's share rows
  on the chosen rules `C` and the current share rows elsewhere. It is a share vector, so its pricing
  is always subcritical (no sign check); it is a share mixture per rule, not the count ratios on `C`, so it need not
  raise `Q_m`, and it is offered with the same check (VI.34(b),(c)). No probability rows are spliced:
  a splice of two subcritical row sets need not be subcritical (VI.34(c)'s witness, measured in the
  tests), and the program never installs one;
- `offer(current, counts, candidate)`: any closed share vector with productive support, pricing or `Estimate`, checked
  the same way. A closed share vector whose support is not productive has no pricing to score it by, even when its
  support contains the guessed productions (VI.34(a)'s witness), and is refused by the gate before the check.

`generalised_em(priced, count_function, rounds, propose)` runs rounds that take the proposed candidate when it
passes the check and the plain round `m⁺` otherwise; the plain `em` iteration takes only `m⁺`, the maximiser
of `Q_m`. An estimate reads data only as counts: the prior enters as counts through the share map; no
probability row is floored, mixed or edited, and a mixture is a mixture of share vectors.

## Implements
G97 (VI.33(a)–(c): the MAP round, its augmented fit, the
floor it checks; VI.34(a)–(c): `Q_m`, the checked mixtures and the partial round in shares with the check).
The cut arm (IV.20(d)): the prior's uses are those of the base's cut law, and the count system and the
share map are read on `G_cut`. Lean (VI.33, VI.34): `PricedGrammars.Book.ChapterVI.mapRound_spec`, `PricedGrammars.Book.ChapterVI.augFitAt_le_mapRoundAt`, `PricedGrammars.Book.ChapterVI.isShareVector_mapClusterPt_mapIterateAt_of_bounded`,
`PricedGrammars.Book.ChapterVI.mapIterate_limit_of_finite`, `PricedGrammars.Book.ChapterVI.mapRoundAt_eq_self_iff`, `PricedGrammars.Book.ChapterVI.witness_mapEMGrammar_uniform_not_prior`, `PricedGrammars.Book.ChapterVI.witness_mapEMGrammar_prior_never_tips`, `PricedGrammars.Book.ChapterVI.emLikelihoodAt_le_of_emQAt_le`, `PricedGrammars.Book.ChapterVI.arm_emLikelihood_le_mix_of_prod_rpow_le`,
`PricedGrammars.Book.ChapterVI.witness_dampedWitness_damped_round_fails_check`; `PricedGrammars.Book.ChapterVI.partial_round` and `PricedGrammars.Book.ChapterVI.witness_spliceSkeleton_splice_not_subcritical` stay theorems about spliced ROWS (when the
splice is subcritical it ascends; a splice of two subcritical laws need not be): the witness is measured in
the tests, and the program offers no spliced rows — its partial round is the share mixture above, under (b)'s check.

## Scope
The E-step is the caller's count function (`em.CountFunction`), as for `em`. `LL^pr` is reported only when the
count function reads its fit (`log_fit`, as `complete_counts` does); otherwise the rounds run unchecked for the fit.
VI.33(c)'s floor needs `B`, which only the caller knows. Convergence is not decided: the rounds are run
and reported (the ridge case is OPEN). The check `Q_m(m′) ≥ Q_m(m)` is evaluated in floating
point with a relative slack of `CHECK_TOLERANCE`.
"""

from __future__ import annotations

import math
from collections.abc import Callable, Iterable
from dataclasses import dataclass
from typing import Any

import numpy as np

from ..chart import per_production
from ..cut import count_charge
from ..errors import InvalidArgument, NotProductive, Refused, SolveFailed, WrongType
from ..maps import refuse_nan
from ..moves.frame import read_positive, read_pricing, require_one_charge
from ..moves.inputs import kind_of, number_array, real_number, require_skeleton
from ..priced import PricedGrammar, priced_of
from ..sample import whole_number
from .em import FIT_TOLERANCE, _frame, _guess, _log_fit, em_round, read_count_function
from .estimators import prior_counts, prior_strength
from .front import Estimate, install
from .sharemap import count_system, given_counts, rule_totals, share_map

CHECK_TOLERANCE = 1e-12  # Q_m(m′) may sit this far (relatively) below Q_m(m) and still pass: the rounding
FLOOR_TOLERANCE = 1e-9   # a MAP round's output may sit this far (relatively) below VI.33(c)'s bound


# ------------------------------------------------------------------------------------------ the MAP round


def _prior_frame(base: PricedGrammar, prior: PricedGrammar | None) -> PricedGrammar:
    prior = base if prior is None else read_positive(prior, "a prior's base")
    require_one_charge(base, prior)
    if prior.cut != base.cut:
        raise InvalidArgument("the prior's base and the pricing estimated must both be cut pricings or "
                              "both priced on the whole skeleton: share vectors are charge-specific")
    return prior


def map_round(current: PricedGrammar | Estimate, expected_counts: Any, strength: float,
              prior: PricedGrammar | None = None) -> Estimate:
    """One MAP round (VI.33(a)): the guessed counts plus `strength` derivations' worth of the expected
    uses of `prior` (default: the pricing's own frame), read through the share map at their count-system
    solution. `expected_counts` is as for `em_round` (over the current pricing's productions). `strength` is weighed
    against the counts' total weight (their root mass): 10 against the counts of 600 derivations is a light prior,
    10 against counts normalised to one derivation is ten times all the data. The
    result is a strictly positive share vector on the frame's skeleton; `SolveFailed` if the floats
    ever masked a production (the mathematics never does)."""
    priced, base, kept = _frame(current, None)
    pc = prior_counts(_prior_frame(base, prior), strength)
    return _map_step(base, kept, expected_counts, pc, priced)


def _map_step(base: PricedGrammar, kept: np.ndarray, expected_counts: Any, pc: np.ndarray,
              priced: PricedGrammar) -> Estimate:
    N = given_counts(priced.grammar, expected_counts, "expected counts")
    full = np.zeros(len(base.grammar.productions))
    full[kept] = N
    augmented = full + pc
    bg = base.grammar
    gamma, cut = count_charge(base.resolved_charge)
    shares = share_map(bg, gamma, augmented, count_system(bg, gamma, augmented, cut=cut), base.shares.array, cut=cut)
    est = install(base, shares)
    if est.masked:
        raise SolveFailed(f"a MAP round masked {est.masked} in floating point; VI.33(a) says every round is "
                          "strictly positive (the augmented counts are)")
    return est


def prior_fit(pricing: PricedGrammar, counts: np.ndarray) -> float:
    """`Σ_p N^pr t^0_s(p) ln P_m(p|R)`: the prior's term of the augmented fit (`counts` = `prior_counts`)."""
    pricing = read_pricing(pricing)
    counts = per_production(pricing.grammar, counts, "the prior's counts")
    refuse_nan(counts, "the prior's counts", [p.key for p in pricing.grammar.productions])
    return float(np.dot(counts, pricing.probabilities.log))


def map_row_bound(prior: PricedGrammar, strength: float, max_size: float, total_weight: float = 1.0) -> np.ndarray:
    """VI.33(c)'s bound on every MAP round's output: `N^pr t^0_s(p) / (N^pr v⁰_s(R) + W·B)`, with `B` the
    largest derivation size among finite observations and `W = Σ_i ω_i` (one in the book)."""
    prior = read_pricing(prior)
    pc = prior_counts(prior, strength)
    max_size, total_weight = _largest_size(max_size), real_number(total_weight, "the total weight")
    if not total_weight > 0:
        raise InvalidArgument(f"the observations' total weight is positive, got {total_weight}")
    g = prior.grammar
    return pc / (rule_totals(g, pc)[g.prod_rule] + total_weight * max_size)


def _largest_size(max_size: Any) -> float:
    size = real_number(max_size, "max_size")
    if not size >= 1:
        raise InvalidArgument(f"max_size is the largest size of an observation's derivations, at least 1, got {size}")
    return size


@dataclass(frozen=True, eq=False)
class MAPRun:
    """The result of `map_em`: the final pricing, every round's `Estimate` (all strictly positive),
    and the augmented fit `LL^pr` at the start and after each round (None when the count function reads no fit)."""

    priced: PricedGrammar
    rounds: tuple[Estimate, ...]
    fits: tuple[float, ...] | None
    prior: PricedGrammar
    strength: float


def map_em(priced: PricedGrammar, expected_counts: Any, rounds: int, strength: float,
           prior: PricedGrammar | None = None, max_size: float | None = None) -> MAPRun:
    """`rounds` MAP rounds from `priced` (VI.33) with the prior `(prior, strength)` (default prior: `priced`).

    `strength` is weighed against the total weight of the count function's counts: `n` for `complete_counts` of `n`
    derivations, one for `fibre_counts` and `sentence_counts`, whose weights are normalised. A prior worth 10
    derivations beside 600 observed ones is `strength=10` with the first and `strength=10/600` with the others.

    Checked after every round: the share vector is strictly positive; the augmented fit `LL^pr` did not
    fall (when the count function reads its fit; `SolveFailed` naming both values otherwise); and, with `max_size`
    `B` given (every observation a finite set of derivations of size at most `B`), the output rows are at
    least VI.33(c)'s bound, read at the observations' total weight (the root mass of the guessed counts).
    """
    priced, rounds = read_pricing(priced), whole_number(rounds, "rounds")
    read_count_function(expected_counts)
    strength = prior_strength(strength)
    max_size = None if max_size is None else _largest_size(max_size)
    prior = _prior_frame(priced, prior)
    pc = prior_counts(prior, strength)
    g = priced.grammar
    every = np.arange(len(g.productions))
    pseudo_rows = rule_totals(g, pc)[g.prod_rule]

    def fit_at(pricing: PricedGrammar) -> float | None:
        data = _log_fit(expected_counts, pricing, priced)
        return None if data is None else data + prior_fit(pricing, pc)

    current, history = priced, []
    fit = fit_at(priced)
    fits = [fit]
    for _ in range(rounds):
        counted = _guess(expected_counts, current, priced)
        est = _map_step(priced, every, counted, pc, current)
        if max_size is not None:
            N = given_counts(g, counted, "expected counts")
            root = float(rule_totals(g, N)[g.start_index] - (g.C_sparse.T @ N)[g.start_index])
            bound = pc / (pseudo_rows + root * max_size)
            P = est.priced.probabilities.array
            low = np.flatnonzero(bound * (1.0 - FLOOR_TOLERANCE) > P)
            if low.size:
                k = int(low[0])
                raise SolveFailed(
                    f"MAP round {len(history) + 1}: the output of {g.productions[k].key} is {P[k]!r}, below "
                    f"VI.33(c)'s bound {bound[k]!r} at B = {max_size}: the count function's counts are not those of finite "
                    "observations of size at most B")
        history.append(est)
        current = est.priced
        new_fit = fit_at(current)
        if fit is not None and new_fit is not None and new_fit < fit - FIT_TOLERANCE * (1.0 + abs(fit)):
            raise SolveFailed(
                f"MAP round {len(history)}: the augmented fit fell from {fit!r} to {new_fit!r}; VI.33(b) says it "
                "never falls in exact arithmetic, so the count function's counts are not the expected counts of its "
                "observations under the pricing it was handed")
        fit = new_fit
        fits.append(fit)
    return MAPRun(current, tuple(history), None if fits[0] is None else tuple(fits), prior, strength)


# ------------------------------------------------------------------------------------ the generalised round
def _log_output(est_or_priced: Any, base: PricedGrammar) -> np.ndarray:
    """The pricing output's logs on `base`'s skeleton (−∞ at masked productions and pruned rules)."""
    n = len(base.grammar.productions)
    if isinstance(est_or_priced, Estimate):
        out = np.full(n, -np.inf)
        out[est_or_priced.kept] = est_or_priced.priced.probabilities.log
        return out
    return np.asarray(est_or_priced.probabilities.log, dtype=float)


class ExpectedFit:
    """`Q_m`: the expected complete-data fit under the guesses `N_m` made at the current iterate `m`
    (VI.34). `Q(candidate)` takes a closed share vector (an array on the base skeleton), a pricing on
    that skeleton or an `Estimate` whose base is on it (one on another skeleton is refused); the attribute
    `at_current` is `Q_m(m)`."""

    def __init__(self, current: PricedGrammar | Estimate, counts: Any):
        priced, base, kept = _frame(current, None)
        N = given_counts(priced.grammar, counts, "expected counts")
        self.base = base
        self.counts = np.zeros(len(base.grammar.productions))
        self.counts[kept] = N
        self.current = current
        self.at_current = self._score(_log_output(current if isinstance(current, Estimate) else priced, base))

    def _score(self, logs: np.ndarray) -> float:
        used = self.counts > 0
        if np.any(np.isneginf(logs[used])):
            return -math.inf  # the candidate's support misses a guessed production
        return float(np.dot(self.counts[used], logs[used]))

    def candidate(self, candidate: Any) -> Estimate | PricedGrammar:
        """The candidate as an `Estimate` (a closed share vector installed on `base` by its mask) or a pricing."""
        if isinstance(candidate, Estimate):
            require_skeleton(self.base.grammar, candidate.base.grammar, "the candidate")
            return candidate
        pricing = priced_of(candidate)
        if not isinstance(pricing, PricedGrammar):
            return install(self.base, candidate)
        require_skeleton(self.base.grammar, pricing.grammar, "the candidate (a masked pricing has its own skeleton: "
                         "pass its Estimate)")
        return pricing

    def __call__(self, candidate: Any) -> float:
        return self._score(_log_output(self.candidate(candidate), self.base))


def expected_fit(current: PricedGrammar | Estimate, counts: Any) -> ExpectedFit:
    """`Q_m` at the current iterate and its guessed counts (VI.34)."""
    return ExpectedFit(current, counts)


@dataclass(frozen=True, eq=False)
class Offer:
    """A generalised round offered with its check (VI.34(b),(c)).

    - `kind`: "candidate", "mixture" or "partial" (a share mixture per rule: the plain round's share rows on
      the chosen rules, the current share rows elsewhere);
    - `candidate`: the candidate (an `Estimate`), or None when refused before the check (a partial round
      whose spliced support fails the gate);
    - `q_current`, `q_candidate`: `Q_m(m)` and `Q_m(m′)` (−∞ when refused);
    - `accepted`: `Q_m(m′) ≥ Q_m(m)` (to `CHECK_TOLERANCE`): then `LL(m′) ≥ LL(m)` (VI.34(a));
    - `reason`: why it passes, fails or was refused.

    Hand-back: the verdict is a measurement; the candidate re-enters only as SHARES (`with_shares`, read as a
    given share vector; `generalised_em` takes it so inside) (ARCHITECTURE.md, "What the program hands back").
    """

    kind: str
    candidate: Estimate | PricedGrammar | None
    q_current: float
    q_candidate: float
    accepted: bool
    reason: str


def _checked(kind: str, Q: ExpectedFit, candidate: Any) -> Offer:
    cand = Q.candidate(candidate)
    q, q0 = Q(cand), Q.at_current
    ok = q >= q0 - CHECK_TOLERANCE * (1.0 + abs(q0))
    reason = (f"Q_m(m′) = {q:.12g} ≥ Q_m(m) = {q0:.12g}: the fit does not fall (VI.34(a))" if ok else
              f"Q_m(m′) = {q:.12g} < Q_m(m) = {q0:.12g}: the check fails and the candidate is not taken (VI.34(b))")
    return Offer(kind, cand, q0, q, bool(ok), reason)


def offer(current: PricedGrammar | Estimate, counts: Any, candidate: Any) -> Offer:
    """Any candidate (a closed share vector with productive support on the base skeleton, a pricing or an `Estimate`)
    with the check; the gate refuses a closed share vector whose support is not productive."""
    return _checked("candidate", ExpectedFit(current, counts), candidate)


def _closed(source: Any, base: PricedGrammar) -> np.ndarray:
    """A closed share vector on `base`'s skeleton, at its charge, from an `Estimate`, a pricing or an array."""
    if isinstance(source, Estimate):
        require_one_charge(base, source.base)
        return np.asarray(source.shares.array, dtype=float)
    source = priced_of(source)
    if isinstance(source, PricedGrammar):
        require_one_charge(base, source)
        return np.asarray(source.shares.array, dtype=float)
    out = number_array(source, "a closed share vector")
    if out.shape != (len(base.grammar.productions),):
        raise InvalidArgument("a closed share vector has one value per production of the base skeleton")
    return out


def offer_mixture(current: PricedGrammar | Estimate, counts: Any, theta: float, other: Any = None,
                  step: Estimate | None = None) -> Offer:
    """The share mixture `(1 − ϑ)m⁺ + ϑm′` with the check (VI.9(e)(ii), VI.34(b)).

    `m⁺` is the plain round at `counts` (`step`, when already computed); `m′` = `other` — the current
    iterate when omitted (damping), an earlier iterate (averaging), the base or pseudo-shares (smoothing)
    — a closed share vector on the base skeleton, a pricing or an `Estimate`. `ϑ ∈ [0, 1]`."""
    theta = real_number(theta, "the mixing weight")
    if not 0.0 <= theta <= 1.0:
        raise InvalidArgument(f"the mixing weight must be in [0, 1], got {theta}")
    Q = ExpectedFit(current, counts)
    step = em_round(current, counts) if step is None else step
    other = current if other is None else other
    mixed = (1.0 - theta) * _closed(step, Q.base) + theta * _closed(other, Q.base)
    return _checked("mixture", Q, mixed)


def offer_partial(current: PricedGrammar | Estimate, counts: Any, rules: Any, step: Estimate | None = None) -> Offer:
    """The partial round in shares (VI.34(c)): the plain round's share rows on `rules` (rule names) and the
    current share rows elsewhere — a share mixture taken rule by rule — offered with the check
    `Q_m(m′) ≥ Q_m(m)` like every other candidate.

    `step` is the plain round `m⁺` at `counts` (computed when omitted). The spliced vector is a closed share
    vector on the base skeleton, priced by its mask: its pricing is always subcritical, so no sign check is
    needed. Its output on the chosen rules is not the count ratios (the solved charges move with the other
    rows), so it need not raise `Q_m`: the check decides. On a face (both vectors closed) the spliced support
    can fail the gate (no production that finishes); the offer is then refused before the check."""
    Q = ExpectedFit(current, counts)
    base = Q.base
    g = base.grammar
    if not isinstance(rules, Iterable):
        raise WrongType(f"rules are rule names, got {kind_of(rules)}")
    names = [rules] if isinstance(rules, str) else list(rules)
    unknown = [r for r in names if r not in g.rules]
    if unknown:
        raise InvalidArgument(f"no rule named {unknown[0]!r}")
    step = em_round(current, counts) if step is None else step
    chosen = np.zeros(len(g.rules), dtype=bool)
    chosen[[g.rules.index(x) for x in names]] = True
    shares = np.where(chosen[g.prod_rule], _closed(step, base), _closed(current, base))
    try:
        candidate = install(base, shares)
    except (Refused, NotProductive) as err:
        return Offer("partial", None, Q.at_current, -math.inf, False,
                     f"refused: the spliced share rows' support fails the gate ({err}); no pricing "
                     "exists to check (VI.34(c))")
    return _checked("partial", Q, candidate)


@dataclass(frozen=True, eq=False)
class GeneralisedRun:
    """The result of `generalised_em`: the final pricing, every round's `Estimate`, every offer
    (None where nothing was proposed), and the fit `ln L` at the start and after each round (None when the count
    function reads no fit). A round took its offer's candidate exactly when `offer.accepted`."""

    priced: PricedGrammar
    rounds: tuple[Estimate, ...]
    offers: tuple[Offer | None, ...]
    fits: tuple[float, ...] | None = None


Proposal = Callable[[Any, Any, Estimate], "Offer | None"]


def generalised_em(priced: PricedGrammar, expected_counts: Any, rounds: int, propose: Proposal) -> GeneralisedRun:
    """`rounds` generalised rounds from `priced`: at each, `propose(current, counts, step)` (`step` the plain
    round `m⁺`) returns an `Offer` (from `offer`, `offer_mixture`, `offer_partial`) or None; the round takes
    the offer's candidate when it passed the check and `m⁺` otherwise. The fit is checked as in `em`."""
    priced, rounds = read_pricing(priced), whole_number(rounds, "rounds")
    read_count_function(expected_counts)
    if not callable(propose):
        raise WrongType(f"propose is a function f(current, counts, step) -> Offer or None, got {kind_of(propose)}")
    current: PricedGrammar | Estimate = priced
    history, offers = [], []
    fit = _log_fit(expected_counts, current, priced)
    fits = [fit]
    for _ in range(rounds):
        counted = _guess(expected_counts, current, priced)
        step = em_round(current, counted)
        made = propose(current, counted, step)
        offers.append(made)
        taken = step
        if made is not None and made.accepted:
            shares = _closed(made.candidate, step.base)  # refused at another charge
            same_run = isinstance(made.candidate, Estimate) and made.candidate.base is step.base
            taken = made.candidate if same_run else install(step.base, shares)
        current = taken
        history.append(taken)
        new_fit = _log_fit(expected_counts, current, priced)
        if fit is not None and new_fit is not None and new_fit < fit - FIT_TOLERANCE * (1.0 + abs(fit)):
            raise SolveFailed(
                f"generalised round {len(history)}: the fit fell from {fit!r} to {new_fit!r} although the round "
                "passed the check Q_m(m′) ≥ Q_m(m) (VI.34(a)): the count function's counts are not the expected counts "
                "of its observations under the pricing it was handed")
        fit = new_fit
        fits.append(fit)
    final = current.priced if isinstance(current, Estimate) else priced
    return GeneralisedRun(final, tuple(history), tuple(offers), None if None in fits else tuple(fits))


__all__ = [
    "CHECK_TOLERANCE",
    "ExpectedFit",
    "GeneralisedRun",
    "MAPRun",
    "Offer",
    "expected_fit",
    "generalised_em",
    "map_em",
    "map_round",
    "map_row_bound",
    "offer",
    "offer_mixture",
    "offer_partial",
    "prior_fit",
]
