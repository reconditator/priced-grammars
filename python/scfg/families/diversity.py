"""The Diversity charge: a production priced by the reciprocal of the variety it commits to below.

Chapter 6's reference instance of the extension (`ComponentCharge`, I.D4): a charge on a component's productions
read from the priced grammar strictly below that component.

- An *export vector* is one positive number `pool(S)` per rule. A production `p` of a rule `R` commits,
  outside its own component `C(R)`, to the variety `below_pool(p) = Π_{S∉C(R)} pool(S)^{c_p(S)}`, and
  is charged its reciprocal, `γ_pool(p) = 1 / below_pool(p)` (IV.D2): one for a production that
  references nothing outside its component.
- The *Diversity pricing* at an export vector and shares is the cut pricing at `γ_pool` (IV.D3, II.D13): solved
  on the cut skeleton, drawn on the full grammar. Its law from `S` has a diversity `eff(S) = exp H(S)`,
  the exponential of the derivation entropy (II.D6).
- The *Diversity export vector* is the export vector that is its own diversity, `pool = eff`; its charge is
  the *Diversity charge* `γ_D` and, at equal shares, the pricing is the *Diversity base* `B_D`
  (IV.D5): solved once per skeleton and frozen (IV.D6).

Because the charge on `C` reads the export vector only strictly below `C`, one bottom-up pass computes it
(IV.3): solve each component's cut system at the charge read from the exports already fixed below,
then read the component's own exports from its own solve alone (IV.5(a)):

    ln eff|_C = (I − M_C)^{-1} (ln N_walk + P·g − P·ln m)|_C,

with the walk count `N_walk(R) = n_R / Γ̄(R)`, the stay gain `g(p) = ln(Γ̄(p)/γ(p))` (zero at an exit),
`(P·g)(R) = Σ_p P(p|R) g(p)` and `M_C` the in-component block of the mean matrix. At an all-exit rule
and equal shares this is `eff(R) = Σ_p below(p)` (IV.5(b)).

`DiversityCharge` is a `ComponentCharge`: the solver asks it, component by component, for the charge
given the pricing strictly below (`PricingBelow`). `Grammar.price(charge=DiversityCharge())` is the
Diversity base; at other shares the frozen `γ_D` prices the cut skeleton (IV.19(a)). A structure
change re-bases it: a new base is solved on the new skeleton (VII.D3(b)).

The certified intervals of IV.21 (`certified_exports`, `tightening_iterations`, `CertifiedExports`) live in
`families.diversity_certified` and are re-exported here.

## Implements
IV.D1–IV.D3, IV.D5, IV.D6, IV.D12 (registration: `check_family` passes the positivity condition, locality, naming
and merge); G54 through IV.1 (safe at every export vector: `export_vector_charge` + the cut pricing), IV.2 (the
positivity condition: every export at least one, so `γ_D ∈ (0, 1]`), IV.3 (the bottom-up pass; `export_map` is the
map `E_m` of its lagged global iteration, IV.3(b)), IV.3(f) (locality: the charge on `C` is computed
from the sub-skeleton reachable from `C` alone — `log_of_component` reads only the components `C`
references), IV.3(g) (the assembled route, inhabited: `of_component` is the supplier, fed by the
solver's from-zero cut solves bottom-up over the condensation, I.8(c)), IV.5(a)–(b) (the exports read from each
component's own solve), IV.4(a)–(b) (`ledger`: the entropy ledger at any export vector and share vector,
term by term, and its split at the component boundary), IV.21(a)–(c) (`certified_exports`, and
`DiversityCharge.supply_band`: the charge and the exports in certified intervals, bottom-up; III.18(d)
through the band the solver's bracket reads, `solve.band_bracket`, `cut.band_row_bounds`), IV.21(d)
(`tightening_iterations`, `certified_exports(grammar, tolerance)`: the brackets as `k` synchronous iterations
at the step's own interval charges, the least charge a subsolution and the maximum of two subsolutions
one, the intervals shrinking to their points as `k` grows).

## Scope
Varieties multiply up the condensation, so the charge is carried in logarithms (`log_of_component`,
read by the solver in anchored logs, `logsolve`). A double holds `ln γ_D` to `eps·|ln γ_D|`: past
`|ln γ_D| ≈ 10^15` two charges within a factor `e` of each other are not told apart. The real grammars
measured so far are far inside this: `ln γ_D ≥ −143` on `grammars/real/c.json`, `≥ −43` on `java.json`,
`≥ −67,785` on `plsql.json` (5,208 rules). (The scale check's synthetic generator, a long chain of
components each referencing several below, builds towers past it: `−10^39` at 10,000 rules.)
The exports are computed by IV.5(a), which holds at a Diversity export vector; `of_component` is
therefore correct only on the pricing below that this family itself supplied (the solver's bottom-up
pass), and is not a reading of an arbitrary pricing below. `exports` reads the diversities of any
priced grammar from the full entropy ledger (II.9), the definition, independently of IV.5(a). The
remaining Chapter 6 facts (exit balancing, maximality, level fairness, the base handed on) are
properties of the result and are tested, not built; the ledger is read term by term (`ledger`). Further accounting the book does
not claim is not implemented.

IV.21 is implemented in outward-rounded double precision: every interval it returns contains
the exact value, but the widths compound up the condensation (a component's charge interval reads
the export intervals of every component it references, and the ledger multiplies a row interval by
the component's occupancy), so they are certified, not tight. Measured: below `10^{-10}` (in
`ln eff`) on the test battery, `4·10^{-4}` on `grammars/real/c.json`, `6·10^{-7}` on `java.json`;
on `python.json` the top intervals are vacuous (`~10^3` in `ln eff`), and on `plsql.json` a component
within rounding of critical at its upper rows is `Undecided`. IV.21(d) (the intervals shrink to their
points as the solves tighten) holds in exact arithmetic; in doubles the floor is these widths. Its
iteration route (`tightening_iterations`) reaches a floor of about `10^{-12}` in `ln eff` on the test battery
after 16–32 iterations per component; a tolerance below the floor is `Undecided`. A
bracket or a certificate read at such a band is then certified and wide; where the band is
`Undecided` it says so (`Certificate.charge_certified == "stored"`).
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any

import numpy as np
import scipy.sparse as sp

from ..certify import down, up
from ..charge import ChargeBand, ComponentCharge, PricingBelow, Resolved
from ..chart import per_rule
from ..grammar import Grammar, NamedArray
from ..linear import mean_matrix
from ..logsolve import anchored_through
from ..maps import LogNamedArray
from ..priced import price
from ..systems import Piece, pieces, resolvent_solve
from .diversity_certified import (  # noqa: F401  (IV.21, re-exported: `diversity.certified_exports`, ...)
    CertifiedExports,
    _certified_supply,
    certified_exports,
    tightening_iterations,
)


@dataclass(frozen=True)
class DiversityCharge(ComponentCharge):
    """The Diversity charge `γ_D(p) = Π_{S∉C(R)} eff_D(S)^{−c_p(S)}` (IV.D5), supplied component by
    component from the pricing strictly below (IV.3); positive on every productive skeleton (G54)."""

    def of_component(
        self, grammar: Grammar, component: tuple[int, ...], below: PricingBelow
    ) -> np.ndarray:
        """`γ_D` on the component's productions (its float view: 0 below the smallest double)."""
        with np.errstate(under="ignore"):
            return np.exp(self.log_of_component(grammar, component, below))

    def log_of_component(
        self, grammar: Grammar, component: tuple[int, ...], below: PricingBelow
    ) -> np.ndarray:
        """`ln γ_D(p) = −Σ_{S∉C(R)} c_p(S) ln eff_D(S)`: what the solver reads (varieties multiply up
        the condensation, so the charge itself can lie far below the smallest double)."""
        piece = _piece(grammar, component)
        log_eff = np.zeros(len(grammar.rules))
        all_pieces = pieces(grammar)
        for k in np.unique(grammar.component_of[piece.outside.indices]):  # the components referenced
            referenced = all_pieces[int(k)]
            log_eff[referenced.rules] = _component_exports(grammar, referenced, below.solved)
        return -(piece.outside @ log_eff)

    def supply_band(self, grammar: Grammar, solution: Any, log_m: np.ndarray) -> ChargeBand:
        """The certified interval of `γ_D` on every production (IV.21(a)–(c)), computed bottom-up from the
        solve that assembled it, relative to its `log_scale` (`_certified_supply`; lazily, on the first
        read of a bracket or a certificate)."""
        scale = solution.log_scale[grammar.prod_rule]

        def compute():
            found = _certified_supply(grammar, solution, log_m)
            return down(found.log_charge_lo.array - scale), up(found.log_charge_hi.array - scale)

        return ChargeBand(compute)


def _piece(grammar: Grammar, component: tuple[int, ...]) -> Piece:
    """The `systems.Piece` of a component given by its rules."""
    return pieces(grammar)[int(grammar.component_of[component[0]])]


def _outside(grammar: Grammar, prods: np.ndarray):
    """`c_p(S)` for `S` outside `p`'s component (the references the cut deletes), rows `prods` (sparse)."""
    return (grammar.C_sparse - grammar.C_cut_sparse)[prods].astype(float)


def _component_exports(grammar: Grammar, piece: Piece, below: Any) -> np.ndarray:
    """`ln eff` on the rules of a component (`piece.rules`), from its own solve alone (IV.5(a)); `below` holds
    the solver's arrays (`PricingBelow.solved`, a `SolveResult`), read on this component only.

    Read in the solver's anchored logs (`solve.solve_cut`, `logsolve`): with the anchored
    log through a production `ln Γ̄(·) − σ`, `ln P = ln m + v − ln n − (ln Γ̄(·) − σ)` and the stay gain
    `g = ln Γ̄(·) − ln γ = (ln Γ̄(·) − σ) − (ln γ − σ)`, every ratio is a
    difference within the component; the size of the logs enters only `ln N_walk = ln n − ln Γ̄`.
    """
    rules, prods, r = piece.rules, piece.prods, piece.rule_of
    if below.log_anchor is None:  # a pricing below given as floats only: anchor at zero
        log_solved_charge = _logs(None, below.solved_charge)[rules]
        sigma, v, scale = np.zeros(len(rules)), log_solved_charge, 0.0
        rel = _logs(None, below.charge)[prods]
    else:
        sigma, v = below.log_anchor[rules], below.log_solved_charge[rules]
        scale = below.log_scale[rules]
        rel = below.log_charge[prods]
    log_m = _logs(below.log_shares, below.shares)[prods]
    anchored_through_log = anchored_through(rel, piece.inside, r, sigma, v)
    P = np.exp(log_m + v[r] - np.log(grammar.n[rules][r]) - anchored_through_log)
    gain = np.bincount(r, P * (anchored_through_log - (rel - sigma[r]) - log_m), minlength=len(rules))  # P·g − P·ln m
    source = np.log(grammar.n[rules]) - (scale + sigma + v) + gain                       # + ln N_walk
    agg = sp.csr_matrix((P, (r, np.arange(len(P)))), shape=(len(rules), len(P)))
    return resolvent_solve((agg @ piece.inside).tocsr(), source)


def _logs(log_values: np.ndarray | None, values: np.ndarray) -> np.ndarray:
    if log_values is not None:
        return log_values
    with np.errstate(divide="ignore", invalid="ignore"):
        return np.log(values)


# -- readings at any export vector (IV.D2, IV.D3, IV.3(b)) -----------------------------------------


def export_vector_charge(grammar: Grammar, pool: Any) -> np.ndarray:
    """`γ_pool(p) = 1 / Π_{S∉C(R)} pool(S)^{c_p(S)}` for an export vector `pool` (IV.D2).

    `pool` is `{rule: value}` or an array over rules, every value positive, or a map held in logarithms
    (`exports(p)`). A charge below the smallest double shows as 0 here; `export_vector_pricing` keeps its digits.
    """
    with np.errstate(under="ignore"):
        return np.exp(_log_export_vector_charge(grammar, _log_pool(grammar, pool)))


def _log_pool(grammar: Grammar, pool: Any) -> np.ndarray:
    """`ln pool` per rule: read from the logarithms when the export vector is held in them (`exports`)."""
    if isinstance(pool, LogNamedArray) and tuple(pool) == grammar.rules and np.all(np.isfinite(pool.log)):
        return pool.log
    return np.log(per_rule(grammar, pool, "an export vector (positive and finite at every rule, IV.D2)"))


def _log_export_vector_charge(grammar: Grammar, log_pool: np.ndarray) -> np.ndarray:
    return -(_outside(grammar, np.arange(len(grammar.productions))) @ log_pool)


def export_vector_pricing(grammar: Grammar, pool: Any, shares: Any = None):
    """The Diversity pricing at an export vector and shares (IV.D3): the cut pricing at `γ_pool`, drawn on `G`."""
    log_gamma = _log_export_vector_charge(grammar, _log_pool(grammar, pool))
    with np.errstate(under="ignore"):
        return price(grammar, Resolved(np.exp(log_gamma), True, log_values=log_gamma), shares)


def export_map(grammar: Grammar, pool: Any, shares: Any = None) -> NamedArray:
    """`E_m(pool) = eff_{pool,m}` (IV.3(b)): the diversities of the Diversity pricing at `pool` and `m`.

    Its fixed point is the Diversity export vector at `m` (IV.D5); iterating it from any positive start
    is exact at every rule of closure size (the number of rules in its downward closure) at most `k`
    after `k` passes (IV.3(b)).
    """
    return exports(export_vector_pricing(grammar, pool, shares))


def exports(priced: Any) -> NamedArray:
    """`eff(S) = exp ℓ(S)` at every rule: the diversity of the (drawn) law from `S` (II.D6, II.9).

    A `LogNamedArray`: `.log` is the ledger `H(·)` itself; the float view shows `inf` where the variety
    exceeds the largest double (`e^{67784}` from the start of `grammars/real/plsql.json`)."""
    from ..measure.entropy import entropy_ledger  # the measurement layer (its package loads every measurement)
    from ..priced import pricing_of

    priced = pricing_of(priced, "exports")
    return priced.grammar.log_rule_map(entropy_ledger(priced).array)


# -- the ledger at an export vector (IV.4) --------------------------------------------------------


@dataclass(frozen=True, eq=False)
class DiversityLedger:
    """IV.4's ledger of the Diversity pricing at an export vector `pool` and shares `m`, term by term.

    Per rule `R`: `log_exports` is `ln eff(R)` (the diversity of the cut law from `R`, II.D6 at II.D13);
    `log_walk_count` is `ln N_walk(R) = ln n_R − ln Γ̄(R)`; `solved_charge_term` is
    `Σ_p P(p|R) ln Γ̄(p)` (`Γ̄(p)` the solved charge through `p` on the cut skeleton); `share_term` is
    `Σ_p P(p|R) ln m_p` (zero at `m = 𝟙`); `below_term` is `Σ_S M(R, S) ln eff(S)` over every rule
    (`M` the mean matrix of the drawn law). The split of (b): `gain_term` is `Σ_p P(p|R) g(p)` with the
    stay gain `g(p) = ln(Γ̄(p)/γ_pool(p))` (`stay_gain`, per production; zero at an exit);
    `inside_term` is `Σ_{S∈C(R)} M(R, S) ln eff(S)`; `outside_term` is
    `Σ_{S∉C(R)} M(R, S)(ln eff(S) − ln pool(S))`. `residual_a`, `residual_b` are the largest
    `|ln eff(R) − right-hand side|` of (a) and (b) over the rules (float readings)."""

    log_exports: NamedArray
    log_walk_count: NamedArray
    solved_charge_term: NamedArray
    share_term: NamedArray
    below_term: NamedArray
    stay_gain: Any
    gain_term: NamedArray
    inside_term: NamedArray
    outside_term: NamedArray
    residual_a: float
    residual_b: float

    @property
    def least_export(self) -> float:
        """`min_R eff(R)` (IV.4(a): at least one)."""
        return float(np.exp(np.min(np.asarray(self.log_exports.array), initial=np.inf)))


def ledger(grammar: Grammar, pool: Any, shares: Any = None) -> DiversityLedger:
    """IV.4 (a), (b): the ledger of the Diversity pricing at the export vector `pool` and shares `m`
    (default equal), mirroring IV.4.

    (a) `ln eff(R) = ln N_walk(R) + Σ_p P(p|R) ln Γ̄(p) − Σ_p P(p|R) ln m_p + Σ_S M(R, S) ln eff(S)`,
    with `eff ≥ 1` and the share term zero at `m = 𝟙`; (b) the same split at the component boundary,
    `ln eff(R) = ln N_walk(R) + Σ_p P(p|R) g(p) − Σ_p P(p|R) ln m_p + Σ_{S∈C(R)} M(R, S) ln eff(S)
    + Σ_{S∉C(R)} M(R, S)[ln eff(S) − ln pool(S)]` (`g(p) = ln(Γ̄(p)/γ_pool(p))`). The terms are read from
    the pricing (`export_vector_pricing`) and the diversities from the entropy ledger (`exports`), so
    the two residuals measure the identities, not an assumption of them. Every logarithm is read from
    the pricing's own logs (a cut solve's anchored logs), so a pricing below the smallest double reads
    right."""
    priced = export_vector_pricing(grammar, pool, shares)
    g = grammar
    r = g.prod_rule
    log_pool = _log_pool(g, pool)
    log_P = np.asarray(priced.probabilities.log, dtype=float)
    log_m = np.asarray(priced.shares.log, dtype=float)
    sol = priced.solution
    if sol.log_solved_charge is not None:
        log_solved = np.asarray(sol.log_scale + sol.log_anchor + sol.log_solved_charge, dtype=float)
    else:
        log_solved = np.log(priced.solved_charge.array)
    log_n = np.log(g.n.astype(float))
    log_through = log_m + log_solved[r] - log_n[r] - log_P      # ln Γ̄(p), from P = m Γ̄(R) / (n_R Γ̄(p))
    log_gamma = _log_export_vector_charge(g, log_pool)     # ln γ_pool(p) (IV.D2)
    P = np.exp(log_P)
    log_eff = np.asarray(exports(priced).log, dtype=float)
    M = mean_matrix(g, P, sparse=True)
    M_in = mean_matrix(g, P, cut=True, sparse=True)
    M_out = (M - M_in).tocsr()
    def row(values):
        return np.bincount(r, P * values, minlength=len(g.rules))
    walk = log_n - log_solved
    through_term, share_term = row(log_through), row(log_m)
    below_term = M @ log_eff
    gain = log_through - log_gamma
    gain[np.diff(g.C_cut_sparse.indptr) == 0] = 0.0       # an exit: Γ̄(p) = γ(p) exactly
    gain_term = row(gain)
    inside_term = M_in @ log_eff
    outside_term = M_out @ (log_eff - log_pool)
    res_a = log_eff - (walk + through_term - share_term + below_term)
    res_b = log_eff - (walk + gain_term - share_term + inside_term + outside_term)
    return DiversityLedger(
        log_exports=g.rule_map(log_eff), log_walk_count=g.rule_map(walk),
        solved_charge_term=g.rule_map(through_term), share_term=g.rule_map(share_term),
        below_term=g.rule_map(below_term), stay_gain=g.production_map(gain), gain_term=g.rule_map(gain_term),
        inside_term=g.rule_map(inside_term), outside_term=g.rule_map(outside_term),
        residual_a=float(np.max(np.abs(res_a), initial=0.0)), residual_b=float(np.max(np.abs(res_b), initial=0.0)),
    )
