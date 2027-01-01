"""Split–merge training in shares (G97; VI.D18, VI.35).

Split a grammar `G` into a refinement `G♯` (`structure.Refinement`: copies of rules, or a value at every node),
train `G♯` by EM in shares on the observations seen through the forgetting map, measure, and merge back. Every
law installed is a share vector read off the chart or the share map; no probability is edited.

- **The refined shares** (VI.35(b)): `refined_shares(priced, refinement)` is the share vector of `G♯` at which
  it prices to the UNIFORM REFINEMENT of `priced`'s law — every production of a copy `R′` over `p` gets
  `P(p|R)/k_{R′}(p)` — at the charge carried along forgetting (`γ♯ = γ∘φ`, the default) or any other. At the
  carried charge it is a closed form (the refined shares at the carried charge), `m♯_{p′} = m_p·n_{R′}/(n_R·k_{R′}(p))`; at another
  charge the share vector the chart reads off the uniform refinement (I.21; on the cut arm I.22). Either way the pricing is
  checked to give the uniform refinement back (`SolveFailed` if it misses by more than `linear.MATCH`).
- **The fibre count function** (VI.35(c)): `fibre_counts(observations, omega, refinement)` is `em`'s `CountFunction` for
  `G♯` whose observations are the FIBRES of observations of `G`: a derivation of `G` (a treebank tree) observes
  the set of derivations of `G♯` that forget to it; a finite set of derivations observes the union of their
  fibres. The expected counts of every fine production given the fibre are computed exactly by dynamic
  programming over the copies on the tree's fixed shape (inside sums bottom-up, outside sums top-down, each
  node's vector rescaled to keep the floats in range) — never by enumerating the fibre, which has up to
  `(copies)^nodes` members. It reads its fit `Σ_i ω_i ln P♯(φ⁻¹O_i)` (`ω` normalised to sum one,
  VI.D11), so `em` checks that it never falls. At the refined shares that fit is the base's fit on the
  observations (VI.35(b)): a split loses no fit.
- **The merge back** (VI.35(d)): `merge_back(priced_refined, refinement, base_shares)` is VI.9(a)'s M-step on
  `G` at the forgotten law `μ = φ_*P♯`: its expected uses are the fibre totals of the fine expected uses
  (`linear.visitation` times the rows, summed over the copies, `Refinement.fibre_totals`), read through the
  share map at their count-system solution, the base shares on rules `μ` never visits. Its law is the closest
  pricing of `G` to `μ` (`KL_s(μ ‖ ·)` least). The `MergeReport` says whether the visited copies agree
  (FORGET's agreement test, `Refinement.agreement`) — then the merge back IS `μ` (VI.35(d)(i)) — and gives the
  SPREAD of the copies `𝒮 = Σ_{R′} v♯(R′)·KL(f_{R′} ‖ P_{m^mb}(·|φR′))` in closed form, zero exactly when the
  visited copies agree and an upper bound on `KL_s(μ ‖ P_{m^mb})` (VI.35(d)(ii)), and, with data, the fit on the
  original observations before (`m♯` on the fibre data, which is `μ`'s fit) and after.
- **Share mixtures** (VI.35(d)(iii)): `mixture_merge(...)` mixes the copies' rows of shares — each copy's row
  summed over the productions over each `p` and rescaled to `n_R` — with weights per copy (the copies' visits by
  default), a share vector of `G` (VI.15). Its report gives the same spread, and its EXCESS over the merge back,
  `KL_s(μ ‖ P_mix) − KL_s(μ ‖ P_{m^mb}) = Σ_p N_μ(p) ln(P_{m^mb}(p|R)/P_mix(p|R)) ≥ 0`, exactly (the entropy of
  `μ` cancels).
- **From the data** (VI.35(d)(iv)): `merge_back_from_data(...)` is one VI.9(a) round on `G` at the posterior
  counts of `G♯` given the fibre data, summed over the copies; it can lower the fit (VI.35(e)'s witness).

Every report bounds `KL_s(μ ‖ P)` for its result `P` by `divergence_bounds = (excess, spread)`: the excess
over the merge back from below (the merge back's own divergence is at least zero) and the spread from above.
`KL_s(μ ‖ P)` itself needs `μ`'s entropy, which forgetting does not give in closed form; on a finite set of
derivations `MergeReport.divergence_on(derivations)` sums it exactly and says how much of `μ`'s mass the
set carries.

## Implements
VI.35(b) (the refined shares and their closed form at the carried charge, a split loses no fit), (c) (EM on the refinement: the
E-step on fibre observations), (d) (the merge back; (i) exact when the copies agree; (ii) the spread; (iii)
share mixtures, measured; (iv) from the data), (f) (the split–merge round, end to end: annotate, EM,
MEASURE, merge back; forgetting only some values is the same with the coarser annotation as `G`,
`Refinement.by_rules`). VI.35(a), (b), (d) are the book's theorems (`PricedGrammars.Book.ChapterVI.forgetRows_repricedOutput_law`, `PricedGrammars.Book.ChapterVI.refinedShares_theory`,
`PricedGrammars.Book.ChapterVI.forgottenLaw_mergeBackAt_theory`); the uniform
refinement and the agreement of its copies are shipped (`PricedGrammars.GrammarCoarsening.Refinement.spreadRows_theory`).

## Scope
The fibre count function reads observations that are derivations of `G` or finite sets of them; a sentence's fibre is
`parse_by_theorem.sentence_counts` on `G♯` itself (a sentence of `G♯` is a sentence of `G`). Symmetry breaking is
the caller's: from the refined shares EM keeps the copies of each rule exchangeable, and a share mixture
(`scfg.mix`) with another share vector of `G♯` starts it elsewhere. Annealed and Viterbi rounds are not offered.
"""

from __future__ import annotations

import math
from collections.abc import Iterable, Mapping
from dataclasses import dataclass
from typing import Any

import numpy as np

from ..charge import Resolved, resolve
from ..derivation import Derivation
from ..errors import InvalidArgument, Refused, SolveFailed, WrongType
from ..grammar import Grammar, ProductionMap
from ..linear import MATCH, visitation
from ..measure.common import divergence_terms
from ..moves.inputs import kind_of, number_array, real_number, true_or_false
from ..priced import PricedGrammar, log_read_off, price, priced_of
from ..structure.change import Change
from ..structure.refinement import Refinement
from ..systems import log_row_sum
from .corpus import Corpus
from .em import EMRun, em_round
from .front import Estimate, install

__all__ = [
    "FibreCounts", "MergeReport", "RefinedShares", "fibre_counts", "merge_back", "merge_back_from_data",
    "mixture_merge", "refined_shares",
]


def _refinement(refinement: Any) -> Refinement:
    if isinstance(refinement, Refinement):
        return refinement
    if isinstance(refinement, Change):
        return Refinement.of(refinement)
    raise WrongType(f"expected a Refinement (or the Change of a duplication or annotation), not "
                    f"{type(refinement).__name__}")


def _on(grammar: Grammar, target: Grammar) -> bool:
    return grammar is target or (grammar.start == target.start and grammar.productions == target.productions)


# -- the refined shares (VI.35(b)) ------------------------------------------------------------------------------


@dataclass(frozen=True, eq=False)
class RefinedShares:
    """`refined_shares`' result: `priced`, `G♯` priced at the refined shares (its law the uniform refinement);
    `shares`, those shares; `tied`, whether the charge is the one carried along forgetting (the closed form);
    `law_error`, the largest relative gap of `priced`'s output to the uniform refinement (checked below
    `linear.MATCH`); `refinement`."""

    priced: PricedGrammar
    shares: ProductionMap
    tied: bool
    law_error: float
    refinement: Refinement


def refined_shares(priced: Any, refinement: Any, charge: Any = None) -> RefinedShares:
    """The share vector of the refinement at which it prices to the uniform refinement of `priced`'s law (VI.35(b)).

    `priced` is a pricing of the coarse grammar; `refinement` a `Refinement` or the `Change` of a duplication or
    an annotation. `charge` is the charge of `G♯` (anything `Grammar.price` reads); by default the carried one: the
    pricing's family on `G♯`, or a fixed charge pulled back along forgetting (`γ∘φ`). At the carried charge the
    tied closed form is installed, at another the chart's read-off; the result is checked against the law."""
    p = priced_of(priced)
    if not isinstance(p, PricedGrammar):
        raise WrongType(f"refined_shares reads a pricing of the coarse grammar, not {type(p).__name__}")
    ref = _refinement(refinement)
    if not _on(p.grammar, ref.coarse):
        raise InvalidArgument("the pricing is not on the refinement's coarse grammar")
    fine, coarse, over, k = ref.fine, ref.coarse, ref.over, ref.multiplicity
    spec = charge if charge is not None else (p.family if p.family is not None
                                              else p.resolved_charge.restricted(over))
    resolved = resolve(spec, fine)
    log_Q = p.probabilities.log[over] - np.log(k)  # the uniform refinement, in logs
    tied = (not resolved.cut and not p.cut
            and np.allclose(resolved.values, p.charge.array[over], rtol=1e-12, atol=0))
    r = fine.prod_rule
    if tied:  # m♯ = m_p n_{R′} / (n_R k_{R′}(p))
        log_m = p.shares.log[over] + np.log(fine.n[r]) - np.log(coarse.n[coarse.prod_rule[over]]) - np.log(k)
    else:
        log_m = log_read_off(fine, log_Q, resolved)
    log_m = log_m - (log_row_sum(log_m, r, len(fine.rules)) - np.log(fine.n))[r]
    out = price(fine, resolved, log_shares=log_m)
    with np.errstate(over="ignore"):
        error = float(np.max(np.abs(np.expm1(out.probabilities.log - log_Q))))
    if not error <= MATCH:
        raise SolveFailed(f"refined_shares: the pricing misses the uniform refinement by {error:.3g} (relative), above "
                          f"{MATCH:g}; the chart's solve did not resolve this law in double precision")
    return RefinedShares(out, out.shares, tied, error, ref)


# -- the fibre observations (VI.35(c)) --------------------------------------------------------------------------


class _Tables:
    """Per coarse production `o`: the fine productions over it, the copy (local index among its rule's copies) each
    belongs to, and the copy of each reference (local index among the child rule's copies)."""

    def __init__(self, ref: Refinement):
        fine, coarse = ref.fine, ref.coarse
        local = np.empty(len(fine.rules), dtype=np.int64)
        self.copies = np.zeros(len(coarse.rules), dtype=np.int64)
        for i, r in enumerate(ref.copy_of):
            local[i] = self.copies[r]
            self.copies[r] += 1
        self.rule = coarse.prod_rule
        self.child_rule = [tuple(coarse.rule_index(c) for c in q.refs) for q in coarse.productions]
        self.pos, self.copy, self.child = [], [], []
        for positions in ref.skeleton.correspondence:
            pos = np.array(positions, dtype=np.int64)
            self.pos.append(pos)
            self.copy.append(local[fine.prod_rule[pos]])
            refs = [[local[fine.rule_index(c)] for c in fine.productions[k].refs] for k in pos]
            self.child.append(np.array(refs, dtype=np.int64).reshape(len(pos), -1))


def _tree(coarse: Grammar, d: Any) -> tuple[tuple[int, tuple[int, ...]], ...]:
    """A derivation of the coarse grammar as preorder nodes `(production position, child node indices)`."""
    if not isinstance(d, Derivation):
        raise WrongType(f"an observation is a Derivation of the coarse grammar or a finite set of them, not "
                        f"{type(d).__name__}")
    if d.rule != coarse.start:
        raise InvalidArgument(f"an observed derivation starts at {d.rule!r}, not at the start {coarse.start!r}")
    order = list(d.nodes())
    index = {id(n): i for i, n in enumerate(order)}
    nodes = []
    for n in order:
        o = coarse.production_positions.get(n.production.key)
        if o is None or coarse.productions[o] != n.production:
            raise InvalidArgument(f"{n.production!r} is not a production of the coarse grammar")
        nodes.append((o, tuple(index[id(c)] for c in n.children)))
    return tuple(nodes)


def _fibre(tree: Any, P: np.ndarray, t: _Tables, N: np.ndarray | None, weight: float) -> float:
    """`ln P♯(fibre of the tree)`; with `N`, adds `weight` times the expected uses of every fine production given
    the fibre. Inside sums bottom-up, outside sums top-down, each node's inside vector divided by its largest
    entry (the scales summed in logs)."""
    n = len(tree)
    beta: list[Any] = [None] * n
    gathered: list[Any] = [None] * n
    scale = np.empty(n)
    for u in range(n - 1, -1, -1):  # preorder reversed: children before parents
        o, children = tree[u]
        g = [beta[c][t.child[o][:, j]] for j, c in enumerate(children)]
        term = P[t.pos[o]].copy()
        for x in g:
            term *= x
        b = np.bincount(t.copy[o], term, minlength=t.copies[t.rule[o]])
        c = b.max()
        if not c > 0:
            return -math.inf
        beta[u], gathered[u], scale[u] = b / c, g, c
    log_mass = float(np.sum(np.log(scale)))  # the start has one copy, so the root's scaled inside sum is one
    if N is None:
        return log_mass
    alpha: list[Any] = [None] * n
    alpha[0] = np.ones(1)
    for u in range(n):  # parents before children
        o, children = tree[u]
        g = gathered[u]
        base = alpha[u][t.copy[o]] * P[t.pos[o]] / scale[u]
        w = base.copy()
        for x in g:
            w *= x
        np.add.at(N, t.pos[o], weight * w)
        for j, c in enumerate(children):
            others = base.copy()
            for i, x in enumerate(g):
                if i != j:
                    others *= x
            alpha[c] = np.bincount(t.child[o][:, j], others, minlength=t.copies[t.child_rule[o][j]])
    return log_mass


class FibreCounts:
    """The count function (`estimation.em.CountFunction`) of the fibre observations of a refinement (see `fibre_counts`).

    `f(pricing)` is the expected counts over `pricing.grammar`'s productions (the fine grammar, or the one EM's
    masks left of it), `log_fit(pricing, ...)` the fit `Σ_i ω_i ln P♯(φ⁻¹O_i)`, `log_masses(pricing)` each
    `ln P♯(φ⁻¹O_i)`, and `original_log_fit(pricing)` the fit `Σ_i ω_i ln P(O_i)` of a pricing (or `Estimate`) of
    the coarse grammar on the original observations. `omega` holds the weights as read: summing to one, or as given
    with `normalise=False`."""

    def __init__(self, observations: Any, omega: Any, refinement: Any, normalise: bool = True):
        self.refinement = ref = _refinement(refinement)
        if isinstance(observations, Corpus):
            if omega is None:
                omega = observations.omega
            observations = observations.derivations
        if not isinstance(observations, Iterable):
            raise WrongType(f"observations are derivations or sets of derivations, got {kind_of(observations)}")
        obs = []
        for o in observations:
            if not isinstance(o, Iterable) and not isinstance(o, Derivation):
                raise WrongType(f"an observation is a derivation or a set of derivations, got {kind_of(o)}")
            members = (o,) if isinstance(o, Derivation) else tuple(dict.fromkeys(o))
            if not members:
                raise InvalidArgument("an observation is a nonempty set of derivations (VI.D11)")
            obs.append(tuple(_tree(ref.coarse, d) for d in members))
        if not obs:
            raise InvalidArgument("a count function reads at least one observation")
        self.observations = tuple(obs)
        self.omega = _omega(omega, len(obs), true_or_false(normalise, "normalise"))
        self._tables = _Tables(ref)
        self._cache: tuple[Any, Any] | None = None

    def _read(self, logs: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
        """`(expected counts on every fine production, ln P♯ of each observation)` at the fine rows `logs`."""
        if self._cache is not None and np.array_equal(self._cache[0], logs):
            return self._cache[1]
        with np.errstate(under="ignore"):
            P = np.exp(logs)
        N = np.zeros(len(P))
        masses = np.empty(len(self.observations))
        for i, (members, w) in enumerate(zip(self.observations, self.omega)):
            if len(members) == 1:
                masses[i] = _fibre(members[0], P, self._tables, N, w)
            else:
                logs_j = np.array([_fibre(tree, P, self._tables, None, 0.0) for tree in members])
                masses[i] = float(np.logaddexp.reduce(logs_j))
                for tree, lj in zip(members, logs_j):
                    if lj > -math.inf:
                        _fibre(tree, P, self._tables, N, w * math.exp(lj - masses[i]))
            if masses[i] == -math.inf:
                raise Refused(f"observation {i}: the pricing gives its fibre probability zero (it is not fed, VI.D11)")
        self._cache = (logs.copy(), (N, masses))
        return N, masses

    def fine_counts(self, source: Any) -> np.ndarray:
        """The expected counts on every production of the fine grammar (zero where masked)."""
        return self._read(_fine_log_rows(source, self.refinement))[0]

    def __call__(self, pricing: Any) -> np.ndarray:
        p = priced_of(pricing)
        N = self.fine_counts(p)
        return N[self.refinement.positions_in(p.grammar)]

    def log_masses(self, pricing: Any) -> np.ndarray:
        """`ln P♯(φ⁻¹O_i)` per observation."""
        return self._read(_fine_log_rows(pricing, self.refinement))[1].copy()

    def log_fit(self, pricing: Any, original: Any = None, kept: Any = None) -> float:
        """`Σ_i ω_i ln P♯(φ⁻¹O_i)`: the fit EM checks never falls (VI.35(c))."""
        return float(np.dot(self.omega, self._read(_fine_log_rows(pricing, self.refinement))[1]))

    def original_log_fit(self, pricing: Any) -> float:
        """`Σ_i ω_i ln P(O_i)` for a pricing (or `Estimate`) of the coarse grammar."""
        logs = _coarse_log_rows(pricing, self.refinement.coarse)
        total = 0.0
        for members, w in zip(self.observations, self.omega):
            each = [float(sum(logs[o] for o, _ in tree)) for tree in members]
            total += w * float(np.logaddexp.reduce(each))
        return float(total)


def fibre_counts(observations: Any, omega: Any, refinement: Any, normalise: bool = True) -> FibreCounts:
    """The count function of the fibre observations (VI.D18, VI.35(c)): `observations` are derivations of the coarse
    grammar (a `Corpus`, whose weights are used when `omega` is None, or an iterable), each standing for its
    fibre — every derivation of the refinement that forgets to it — or finite sets of derivations, standing for
    the union of their fibres; `omega` the data-provenance weights (positive; equal by default). Hand it to
    `estimation.em` with a pricing of `refinement.fine`.

    The weights are normalised to sum to one (the book's fit is a mean over the observations), so the counts have
    total weight one. `normalise=False` keeps them as given (one each by default): the counts of `n` observations then
    have total weight `n`, as `complete_counts`' do. A plain round is the same either way (the share map reads ratios);
    a prior is weighed against the total weight, so its strength means `n` times more at total weight one
    (`em_extended.map_em`)."""
    return FibreCounts(observations, omega, refinement, normalise)


def _omega(omega: Any, n: int, normalise: bool) -> np.ndarray:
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


def _fine_log_rows(source: Any, ref: Refinement) -> np.ndarray:
    """`ln P♯(p′|R′)` on every fine production (−inf where EM masked it) of a pricing, `Estimate` or `EMRun`."""
    if isinstance(source, EMRun):
        source = source.rounds[-1] if source.rounds else source.priced
    p = priced_of(source)
    if not isinstance(p, PricedGrammar):
        raise WrongType(f"expected a pricing of the fine grammar, not {type(p).__name__}")
    logs = np.full(len(ref.fine.productions), -np.inf)
    logs[ref.positions_in(p.grammar)] = p.probabilities.log
    return logs


def _coarse_log_rows(source: Any, coarse: Grammar) -> np.ndarray:
    """`ln P(p|R)` on every production of the coarse grammar (−inf where masked) of a pricing or `Estimate`."""
    if isinstance(source, Estimate):
        if not _on(source.base.grammar, coarse):
            raise InvalidArgument("the estimate is not on the coarse grammar")
        logs = np.full(len(coarse.productions), -np.inf)
        logs[source.kept] = source.priced.probabilities.log
        return logs
    p = priced_of(source)
    if not isinstance(p, PricedGrammar) or not _on(p.grammar, coarse):
        raise InvalidArgument("expected a pricing (or an Estimate) of the coarse grammar")
    return np.asarray(p.probabilities.log, dtype=float)


# -- the merge back (VI.35(d)) ----------------------------------------------------------------------------------


@dataclass(frozen=True, eq=False)
class MergeReport:
    """A merge of the copies onto the coarse grammar (VI.35(d)) and what it cost.

    - `kind`: "merge back", "share mixture" or "from data"; `estimate`: the result, an `Estimate` on the coarse
      grammar (`priced`, `shares` below read it);
    - `counts`: the counts the M-step read ("merge back": `N_μ`; "from data": the posterior counts summed over the
      copies; a mixture reads none: `N_μ`); `forgotten_counts`: `N_μ`, the expected uses of the forgotten law;
    - `agree`: whether the copies the fine law visits agree (FORGET's test); `forgotten`: their common forgotten
      rows, NaN over a row where they do not;
    - `spread`: `𝒮 = Σ_{R′} v♯(R′) KL(f_{R′} ‖ P(·|φR′))` at the result `P` (zero exactly when the visited copies
      agree with `P`), the upper end of `divergence_bounds`;
    - `cross_entropy`: `−Σ_p N_μ(p) ln P(p|R)`; `excess`: it less the merge back's (`KL_s(μ ‖ P) − KL_s(μ ‖ P_{m^mb})`,
      zero for the merge back), the lower end of `divergence_bounds`;
    - `fit_before`, `fit_after`: with data, `m♯`'s fit on the fibre data (`μ`'s on the observations) and the result's
      on the observations; None without.

    Hand-back: `forgotten_counts` goes back in through TARGET; the spread and the divergence bounds are
    measurements (ARCHITECTURE.md, "What the program hands back")."""

    kind: str
    estimate: Estimate
    counts: ProductionMap
    forgotten_counts: ProductionMap
    agree: bool
    forgotten: ProductionMap
    spread: float
    cross_entropy: float
    excess: float
    fit_before: float | None
    fit_after: float | None
    refinement: Refinement
    fine_log_rows: np.ndarray

    @property
    def priced(self) -> PricedGrammar:
        """The merged grammar, priced (`estimate.priced`)."""
        return self.estimate.priced

    @property
    def shares(self) -> ProductionMap:
        """The closed share vector on the coarse grammar (zeros at masked productions)."""
        return self.estimate.shares

    @property
    def divergence_bounds(self) -> tuple[float, float]:
        """`(excess, spread)`: `excess ≤ KL_s(μ ‖ P) ≤ spread` (VI.35(d)(ii),(iii))."""
        return self.excess, self.spread

    def divergence_on(self, derivations: Iterable[Derivation]) -> tuple[float, float]:
        """`(Σ_τ μ(τ) ln(μ(τ)/P(τ)), Σ_τ μ(τ))` over the given distinct derivations of the coarse grammar, `μ` the
        forgotten law and `P` the result's law: `KL_s(μ ‖ P)` exactly when the second number is one (the set
        carries all of `μ`), a partial sum otherwise. Summed as `Σ_τ (μ ln(μ/P) − μ + P) + Σ_τ (μ − P)`, whose first
        terms are nonnegative and keep their digits where the laws are near; the second sum is zero where both masses are
        one up to their rounding."""
        fibre = FibreCounts(list(dict.fromkeys(derivations)), None, self.refinement)
        log_mu = fibre._read(self.fine_log_rows)[1]
        logs = _coarse_log_rows(self.estimate, self.refinement.coarse)
        log_P = np.array([float(sum(logs[o] for o, _ in members[0])) for members in fibre.observations])
        with np.errstate(under="ignore", invalid="ignore"):
            mu, P = np.exp(log_mu), np.exp(log_P)
            terms = divergence_terms(mu, log_mu - log_P, P)
            room = np.finfo(float).eps * sum(float(np.sum(np.where(x > 0, x * (2 + np.abs(log_x)), 0.0)))
                                             for x, log_x in ((mu, log_mu), (P, log_P)))
        mass, beside = math.fsum(mu), math.fsum(P)
        whole = abs(mass - 1) <= room and abs(beside - 1) <= room
        return float(np.sum(terms)) + (0.0 if whole else mass - beside), mass


@dataclass(frozen=True, eq=False)
class _Frame:
    ref: Refinement
    logs: np.ndarray       # ln P♯ on every fine production
    visits: np.ndarray     # v♯ per fine rule
    N_mu: np.ndarray       # the fibre totals of the fine expected uses
    base: PricedGrammar    # the coarse grammar at its charge and base shares m⁰


def _frame(priced_refined: Any, refinement: Any, base_shares: Any, charge: Any) -> _Frame:
    ref = _refinement(refinement)
    source = priced_refined.rounds[-1] if isinstance(priced_refined, EMRun) and priced_refined.rounds else (
        priced_refined.priced if isinstance(priced_refined, EMRun) else priced_refined)
    fine_pricing = source.base if isinstance(source, Estimate) else priced_of(source)
    log_rows = _fine_log_rows(source, ref)
    with np.errstate(under="ignore"):
        P = np.exp(log_rows)
    fine = ref.fine
    v = visitation(fine, P, fine.start_index)
    N_mu = ref.fibre_totals(v[fine.prod_rule] * P)
    return _Frame(ref, log_rows, v, N_mu, _coarse_base(fine_pricing, ref, base_shares, charge))


def _coarse_base(fine_pricing: Any, ref: Refinement, base_shares: Any, charge: Any) -> PricedGrammar:
    """The coarse grammar priced at its charge and the base shares `m⁰` (the shares of rules `μ` never visits)."""
    coarse = ref.coarse
    given = priced_of(base_shares) if base_shares is not None else None
    if isinstance(given, PricedGrammar):
        if not _on(given.grammar, coarse):
            raise InvalidArgument("base_shares is a pricing of another grammar than the coarse grammar")
        if charge is None:
            return given
        return price(coarse, charge, given.shares)
    if charge is None:
        if not isinstance(fine_pricing, PricedGrammar):
            raise WrongType("the refined pricing is not a pricing; give the coarse charge (charge=)")
        if fine_pricing.family is not None:
            charge = fine_pricing.family
        else:  # a fixed charge pulls back along forgetting only when it is constant on every fibre
            gamma = fine_pricing.charge.array
            lo = np.full(len(coarse.productions), np.inf)
            hi = np.full(len(coarse.productions), -np.inf)
            np.minimum.at(lo, ref.over, gamma)
            np.maximum.at(hi, ref.over, gamma)
            if not np.allclose(lo, hi, rtol=1e-12, atol=0):
                raise Refused("the refinement's fixed charge differs between productions over one production, so no "
                              "charge of the coarse grammar is carried; give it (charge=)")
            charge = Resolved(lo, fine_pricing.cut)
    return price(coarse, charge, base_shares)


def _report(kind: str, frame: _Frame, estimate: Estimate, counts: np.ndarray, data: FibreCounts | None,
            mb_cross: float | None) -> MergeReport:
    ref, coarse = frame.ref, frame.ref.coarse
    log_P = _coarse_log_rows(estimate, coarse)
    with np.errstate(under="ignore"):
        P_fine = np.exp(frame.logs)
    visited = frame.visits > 0
    forgotten = ref.agreement(P_fine, visited)
    F = ref.copy_rows(P_fine)
    sel = (F.data > 0) & visited[F.row]
    f, i, o = F.data[sel], F.row[sel], F.col[sel]
    with np.errstate(divide="ignore", invalid="ignore"):
        spread = max(float(np.sum(frame.visits[i] * f * (np.log(f) - log_P[o]))), 0.0)  # ≥ 0 exactly; rounding
        used = frame.N_mu > 0
        cross = float(-np.sum(frame.N_mu[used] * log_P[used]))
    excess = 0.0 if mb_cross is None else max(cross - mb_cross, 0.0)
    before = after = None
    if data is not None:
        if not isinstance(data, FibreCounts):
            raise WrongType(f"data is a FibreCounts (fibre_counts(...)), got {kind_of(data)}")
        if data.refinement is not ref and not (_on(data.refinement.fine, ref.fine) and _on(data.refinement.coarse, coarse)):
            raise InvalidArgument("the count function reads another refinement")
        before = float(np.dot(data.omega, data._read(frame.logs)[1]))
        after = data.original_log_fit(estimate)
    return MergeReport(kind, estimate, coarse.production_map(counts), coarse.production_map(frame.N_mu),
                       not bool(np.isnan(forgotten).any()), coarse.production_map(forgotten), spread, cross, excess,
                       before, after, ref, frame.logs)


def merge_back(priced_refined: Any, refinement: Any, base_shares: Any = None, charge: Any = None,
               data: FibreCounts | None = None) -> MergeReport:
    """The merge back (VI.35(d)): VI.9(a)'s M-step on the coarse grammar at the expected uses of the forgotten law.

    `priced_refined` is a pricing of the fine grammar (an `Estimate` or `EMRun` of one too); `refinement` the
    `Refinement`; `base_shares` the shares `m⁰` kept on rules the forgotten law never visits (a share vector or a
    pricing of the coarse grammar, whose charge is then used; equal shares by default); `charge` the coarse
    charge (default: the base pricing's, else the refined pricing's family, else its fixed charge when it is
    constant on every fibre); `data` a `FibreCounts` count function, for the fits before and after. Hand-back: a
    `MergeReport` (ARCHITECTURE.md, "What the program hands back")."""
    frame = _frame(priced_refined, refinement, base_shares, charge)
    estimate = em_round(frame.base, frame.N_mu)
    return _report("merge back", frame, estimate, frame.N_mu, data, None)


def merge_back_from_data(priced_refined: Any, refinement: Any, data: FibreCounts, base_shares: Any = None,
                         charge: Any = None) -> MergeReport:
    """One VI.9(a) round on the coarse grammar at the posterior counts of the refinement given the fibre data,
    each coarse production counted as its copies' counts summed (VI.35(d)(iv)). The round can lower the fit
    (VI.35(e)'s witness); the report measures it."""
    if not isinstance(data, FibreCounts):
        raise WrongType("merge_back_from_data reads a FibreCounts count function (fibre_counts(...))")
    frame = _frame(priced_refined, refinement, base_shares, charge)
    N = frame.ref.fibre_totals(data._read(frame.logs)[0])
    estimate = em_round(frame.base, N)
    mb = em_round(frame.base, frame.N_mu)
    return _report("from data", frame, estimate, N, data, _cross(frame, mb))


def mixture_merge(priced_refined: Any, refinement: Any, weights: Any = None, base_shares: Any = None,
                  charge: Any = None, data: FibreCounts | None = None) -> MergeReport:
    """A share mixture of the copies' rows of shares (VI.35(d)(iii)): each copy's row summed over the productions
    over each coarse production and rescaled to `n_R`, mixed within each rule with `weights` — None: the copies'
    visits (equal weights at a rule no copy of which is visited); "equal"; or `{copy: weight}` (copies not named
    weigh zero; normalised within each rule). A share vector of the coarse grammar, priced by its mask (VI.15);
    its excess over the merge back is never negative."""
    frame = _frame(priced_refined, refinement, base_shares, charge)
    ref, fine, coarse = frame.ref, frame.ref.fine, frame.ref.coarse
    shares = _fine_shares(priced_refined, ref)
    lam = _copy_weights(weights, ref, frame.visits)
    S = ref.copy_rows(shares)
    totals = np.bincount(S.row, S.data, minlength=len(fine.rules))
    dead = [fine.rules[i] for i in np.flatnonzero((lam > 0) & (totals <= 0))]
    if dead:
        raise Refused(f"the copies {dead} carry no shares (EM masked them) and cannot be mixed in; weigh them zero")
    scale = np.divide(coarse.n[ref.copy_of], totals, out=np.zeros(len(fine.rules)), where=totals > 0)
    m = np.bincount(S.col, lam[S.row] * S.data * scale[S.row], minlength=len(coarse.productions))
    estimate = install(frame.base, m)
    mb = em_round(frame.base, frame.N_mu)
    return _report("share mixture", frame, estimate, frame.N_mu, data, _cross(frame, mb))


def _cross(frame: _Frame, estimate: Estimate) -> float:
    log_P = _coarse_log_rows(estimate, frame.ref.coarse)
    used = frame.N_mu > 0
    return float(-np.sum(frame.N_mu[used] * log_P[used]))


def _fine_shares(source: Any, ref: Refinement) -> np.ndarray:
    """The closed share vector of the fine grammar (zeros where masked)."""
    if isinstance(source, EMRun):
        source = source.rounds[-1] if source.rounds else source.priced
    if isinstance(source, Estimate) and _on(source.base.grammar, ref.fine):
        return np.asarray(source.shares.array, dtype=float)
    p = priced_of(source)
    m = np.zeros(len(ref.fine.productions))
    m[ref.positions_in(p.grammar)] = p.shares.array
    return m


def _copy_weights(weights: Any, ref: Refinement, visits: np.ndarray) -> np.ndarray:
    """One weight per fine rule, summing to one over the copies of each coarse rule."""
    fine, coarse = ref.fine, ref.coarse
    if weights is None:
        lam = np.where(visits > 0, visits, 0.0)
        totals = np.bincount(ref.copy_of, lam, minlength=len(coarse.rules))
        lam = np.where(totals[ref.copy_of] > 0, lam, 1.0)  # a rule no copy of which is visited: equal weights
    elif isinstance(weights, str):
        if weights != "equal":
            raise InvalidArgument(f"weights is None (the visits), 'equal' or {{copy: weight}}, got {weights!r}")
        lam = np.ones(len(fine.rules))
    elif isinstance(weights, Mapping):
        unknown = sorted(set(weights) - set(fine.rules))
        if unknown:
            raise InvalidArgument(f"weights names {unknown}, which are not rules of the fine grammar")
        lam = np.array([real_number(weights.get(R, 0.0), f"weights: the weight of {R!r}") for R in fine.rules])
        if np.any(lam < 0):
            raise InvalidArgument("a copy's weight is a nonnegative number")
    else:
        raise WrongType(f"weights is None, 'equal' or {{copy: weight}}, not {type(weights).__name__}")
    totals = np.bincount(ref.copy_of, lam, minlength=len(coarse.rules))
    empty = [coarse.rules[r] for r in np.flatnonzero(totals <= 0)]
    if empty:
        raise Refused(f"the copies of {empty} weigh nothing: a share mixture needs positive weight in every rule")
    return lam / totals[ref.copy_of]
