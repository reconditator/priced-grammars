"""The cut skeleton and the cut pricing: what the charge of a family that reads the solution below (IV.D6) is
solved on and drawn as.

- The *cut skeleton* `G_cut` keeps every production and production count of `G` and deletes every
  reference that crosses a component boundary (I.D14). Its references are `Grammar.C_cut`. A rule
  below a component is not reached from it in `G_cut`, so `G_cut` is not itself a `Grammar`: the
  package keeps it as the matrix `C_cut` beside `G`.
- The *effective (priced-in) charge* of a component `C`, with the solved charges below fixed, is
  `γ_C(p) = γ(p) + Σ_{S below C} c_p(S) Γ̄(S)` (I.D14): what the solver prices `G` itself with,
  component by component (I.26(a)). A cut pricing does NOT use it (IV.19(e)).
- A *cut pricing* (II.D13) is `G_cut` priced at a positive charge and shares: `Γ̄^cut`,
  `Γ̄^cut(p) = γ(p) + Σ_{S∈C(R)} c_p(S) Γ̄^cut(S)`, output `P^cut`. Its *cut law* is the derivation law
  on the full grammar `G` with those rows; it is strictly positive and subcritical on `G` (I.22). In
  the package a cut pricing is a `PricedGrammar` with `cut=True`: its `probabilities` are the cut
  law, its `solved_charge` is `Γ̄^cut`.
- The solved charge `Γ̄^cut(R)` is the expected charge over the *piece* of a derivation from `R`: the nodes
  reached from the root without crossing a component boundary (II.27(a); `piece`, `piece_charge`).
- The *re-chart* at a positive charge `γ′` on `G` is the cut law's share vector at `γ′`,
  `m′ = χ_{γ′}^{-1}(P^cut)`, with `Γ̄′ = (I − M)^{-1} d^{γ′}` its expected `γ′`-charge on
  `G` (II.27(b)): a reading, computed and never installed (`rechart`).

## Implements
I.D14 (cut skeleton; effective charge), I.22 (the chart of the cut skeleton at a frozen charge:
`chart.read_off(..., cut=True)`), I.26(b) (`solve.solve(..., cut=True)`), II.D13 (the cut
pricing and its cut law), II.27(a) (the piece) and (b) (the re-chart), G3's cut clause.

## Scope
II.27(c) (the comparison at `γ′ = γ_cut`) is a property of the two readings and is tested, not built.
The re-chart is the cross-reading of II.30 read at the cut law (`measure.cross_read`).
"""

from __future__ import annotations

from typing import Any

import numpy as np

from . import charge as charges
from . import chart, systems
from .bracket import RowBounds
from .certify import U, down, up
from .derivation import Derivation, positions_in
from .errors import Refused, SolveFailed
from .grammar import Grammar
from .logsolve import LogSystem, solve_log
from .priced import PricedGrammar, price, pricing_of
from .solve import SOLVE_TOLERANCE
from .solve_bracket import band_of, band_systems

SMALLEST_LOG = float(np.log(np.finfo(float).tiny))  # below it a double loses its digits


def effective_charge(grammar: Grammar, gamma: np.ndarray, solved_charge: np.ndarray) -> np.ndarray:
    """`γ_C(p) = γ(p) + Σ_{S below C(R)} c_p(S) Γ̄(S)` at every production (I.D14, the priced-in charge)."""
    below = grammar.C_sparse - grammar.C_cut_sparse
    return np.asarray(gamma, dtype=float) + below @ np.asarray(solved_charge, dtype=float)


def piece(grammar: Grammar, derivation: Derivation) -> list[Derivation]:
    """The nodes of the piece of `derivation`: reached from its root without crossing a component
    boundary (II.D13), root first."""
    home = grammar.component(derivation.production.rule)
    out, stack = [], [derivation]
    while stack:
        node = stack.pop()
        out.append(node)
        stack.extend(c for c in reversed(node.children) if grammar.component(c.production.rule) is home)
    return out


def piece_charge(priced: PricedGrammar, derivation: Derivation) -> float:
    """The accumulated charge over the piece of `derivation` (its mean is `Γ̄^cut(R)`, II.27(a)); `Refused`
    where it lies below the smallest double."""
    priced = pricing_of(priced, "piece_charge")
    g = priced.grammar
    logs = priced.resolved_charge.absolute_logs
    positions_in(g, derivation)  # refuses a derivation of another grammar
    log_total = float(np.logaddexp.reduce([logs[g.production_positions[n.production.key]] for n in piece(g, derivation)]))
    if log_total < SMALLEST_LOG:
        raise Refused(f"the charge of the piece is e^{log_total:.6g}, below the smallest double")
    return float(np.exp(log_total))


def rechart(priced: PricedGrammar, charge: Any = None, start: str | None = None):
    """The re-chart of a cut pricing at a positive charge `γ′` on `G` (II.D13, II.27(b)).

    `charge` defaults to the cut pricing's own charge read on `G`. Returns the `CrossReading`: `shares`
    is `m′`, `expected_charge` is `Γ̄′ = 𝔼[X^{γ′}]` on `G`, `expected_charge_through` is `Γ̄′(·)`. A
    reading: the priced law on `G` at `(γ′, m′)` is the cut law itself, and nothing is installed.
    """
    from .measure.crossread import cross_read, own_charge

    priced = pricing_of(priced, "rechart")
    return cross_read(priced, own_charge(priced) if charge is None else charge, start)


# -- the cut arm of estimation and targets (IV.20(d), VI.24(f), VI.31) -----------------


def count_charge(resolved: Any) -> tuple[np.ndarray, bool]:
    """`(γ, cut)`: the charge a count system, a share map or a pooled charge reads, and whether it is
    read on `G_cut` (the cut arm, IV.20(d)).

    At a cut pricing whose charge is held in logs (a family that reads the solution below (IV.D6)) the charge is given
    relative to each component's own scale, `γ_C = e^{ln γ − s_C}`: on `G_cut` the components do not
    read one another, so the count system's solution on a component scales with that component's
    charge and every share-map ratio within a rule is unchanged (G5). The returned solution is then
    relative to the same scales; the shares read from it are exact. A charge below the smallest
    double keeps its digits this way.
    """
    if resolved.cut and resolved.log_values is not None:
        with np.errstate(over="ignore"):
            gamma = np.exp(resolved.log_values)
        if not np.all(np.isfinite(gamma)):
            raise SolveFailed("the charge spreads past the range of a double within one component, so the uses it is "
                              "weighed by cannot be formed: price the grammar at a charge that reads each production "
                              "alone (the step charge, say) and estimate there")
        return gamma, True
    return np.asarray(resolved.values, dtype=float), bool(resolved.cut)


def face_log_law(priced: PricedGrammar, closed: Any) -> np.ndarray:
    """`ln P(p|R)` on `G` of the cut pricing at a CLOSED share vector (zeros allowed, rows summing to
    `n_R`): the cut law of the restriction `(G_cut)_A` of the cut to the support `A` at the frozen
    charge (IV.20(d); I.24). `-inf` at every production outside the preconditioned `G_A`: the
    productions with share zero and those of the rules the mask orphans.

    The mask is preconditioned FIRST (I.23(b), (c); IV.20(d): "the gate reads the preconditioned
    `G_A`"): a rule the start no longer reaches is an orphan, pruned; a rule the start still reaches
    that is not productive refuses the face (`NotProductive`, I.23(c)). Only the kept rules are solved.
    The cut's components do not read one another, so each is solved on its own on its kept rules and
    productions, a zero share adding nothing to its rule's harmonic sum; a component the mask splits is
    solved as the one block it was on `G_cut` (its references inside kept, as `(G_cut)_A` keeps them).
    """
    return _face(priced, closed)[0]


def _face(priced: PricedGrammar, closed: Any) -> tuple[np.ndarray, Grammar, np.ndarray]:
    """`(ln P on G, G_A, kept)`: `face_log_law` with the preconditioned support it was solved on."""
    g = priced.grammar
    closed = np.asarray(closed, dtype=float)
    G_A, kept = g.restricted(closed > 0)  # I.23(b): orphans pruned; I.23(c): NotProductive, the face refused
    on = np.zeros(len(g.productions), dtype=bool)
    on[kept] = True
    alive = np.zeros(len(g.rules), dtype=bool)
    alive[g.prod_rule[kept]] = True
    resolved = priced.resolved_charge
    rel = np.asarray(resolved.logs, dtype=float)
    scale = None if resolved.log_scale is None else np.asarray(resolved.log_scale, dtype=float)
    with np.errstate(divide="ignore"):
        log_m = np.log(closed)
    log_P = np.full(len(g.productions), -np.inf)
    for piece in systems.pieces(g):
        keep = on[piece.prods]
        if not keep.any():
            continue
        prods = piece.prods[keep]
        rules_alive = alive[piece.rules]
        local = np.cumsum(rules_alive) - 1  # the local index of each surviving rule of the component
        inside = piece.inside[np.flatnonzero(keep)][:, np.flatnonzero(rules_alive)]  # kept rows reach kept rules only
        rule_of = local[piece.rule_of[keep]]
        own = rel[prods] if scale is None else rel[prods] + (scale[prods] - scale[prods[0]])
        n = g.n[piece.rules[rules_alive]]
        sys = LogSystem(own, inside, log_m[prods], n, rule_of)
        if inside.nnz:
            v = solve_log(sys, None, 1e-13, SOLVE_TOLERANCE)[0]
        else:
            v = sys.phi(np.zeros(sys.size))  # closed form: no reference into the component
        log_P[prods] = log_m[prods] + v[rule_of] - np.log(n[rule_of]) - sys.through(v)
    return log_P, G_A, kept


def price_face(priced: PricedGrammar, closed: Any) -> tuple[PricedGrammar, Grammar, np.ndarray]:
    """The re-priced grammar of a closed share vector at a cut pricing (VI.D5, VI.D11 at (C); IV.20(d)).

    Returns `(pricing on G_A, G_A, kept)`: `G_A` is the support mask preconditioned BEFORE anything is
    solved (orphans pruned, `G_A.pruned`, I.23(b); a reachable rule left not productive refuses the
    face with `NotProductive`, I.23(c)), `kept` the position in `G` of each of its productions. Its law is the cut law of
    `(G_cut)_A` at the frozen charge (`face_log_law`), read through the chart of `G_A`'s own cut at
    that charge restricted (I.22 on `G_A`): the frozen charge is kept, no new base is solved. Where the
    mask leaves the condensation as it was, the shares are the closed vector's on the support
    (rescaled to rows summing to the survivors' count); where it splits a component, `G_A`'s cut
    deletes references `(G_cut)_A` keeps, and the shares are the ones that chart reads off the same law.
    """
    log_law, G_A, kept = _face(priced, closed)
    return price_on_support(priced, G_A, kept, log_law[kept]), G_A, kept


def price_on_support(priced: PricedGrammar, G_A: Grammar, kept: np.ndarray, log_law: np.ndarray) -> PricedGrammar:
    """`G_A` (a preconditioned support of `priced.grammar`, `kept` the position of each of its productions)
    priced at the frozen charge of `priced` restricted to it, at the share vector the chart of `G_A`'s own
    cut reads off `log_law` (the law's logs on `G_A`'s productions; I.22 on `G_A`). Only shares are
    installed; the output reproduces the law. No new base is solved."""
    resolved = priced.resolved_charge
    logs = resolved.logs[kept]
    scale = None if resolved.log_scale is None else np.asarray(resolved.log_scale)[kept]
    band = None if resolved.band is None else resolved.band.restricted(kept)
    frozen = charges.Resolved(resolved.values[kept], True, None, log_values=logs, log_scale=scale, band=band)
    gamma, _ = count_charge(charges.Resolved(frozen.values, True, None, log_values=logs))
    log_shares = chart.log_read_off(G_A, log_law, gamma, cut=True)
    return price(G_A, frozen, log_shares=log_shares)


# -- the row bounds of a cut pricing at a supplied charge (III.18(d), IV.21) ---------------------------


def band_row_bounds(priced: PricedGrammar):
    """`P_lo ≤ P ≤ P_hi` (II.34(c)) of a cut pricing for the EXACT supplied charge, when its solve carries a
    certified charge band (`SolveResult.charge_band`; the Diversity family's IV.21 interval), else None.

    Per component, in the solve's anchored logs: `ln P(p|R) = ln m_p + v(R) − ln n_R − (ln Γ̄(p) − σ(R))`;
    the upper end reads `v` at the bracket's upper end and the production charge of `p` at the band's
    LOWER charge and the bracket's lower end, the lower end the other way round (the production
    charge is nondecreasing in the charge and in the state; the bracket is the band's,
    `solve.band_bracket`). Each sum of four logs bounded by `8u` of the sizes of its parts.
    """
    sol = priced.solution
    band = band_of(sol.charge_band) if priced.cut else None
    if band is None or sol.log_solved_charge_lo is None or sol.log_solved_charge_hi is None:
        return None
    g = priced.grammar
    log_m = priced.shares.log
    log_lo = np.empty(len(g.productions))
    log_hi = np.empty(len(g.productions))
    for piece in systems.pieces(g):
        prods, rules, r = piece.prods, piece.rules, piece.rule_of
        sys = LogSystem(sol.log_charge[prods], piece.inside, log_m[prods], g.n[rules], r, sigma=sol.log_anchor[rules])
        sys_lo, sys_hi = band_systems(sys, prods, band)
        v_lo, v_hi = sol.log_solved_charge_lo[rules], sol.log_solved_charge_hi[rules]
        _, through_lo, _ = sys_lo.through_bounds(v_lo)
        _, _, through_hi = sys_hi.through_bounds(v_hi)
        log_n = np.log(g.n[rules].astype(float))[r]
        lm = log_m[prods]
        top = lm + v_hi[r] - log_n - through_lo
        bot = lm + v_lo[r] - log_n - through_hi
        e_top = 8 * U * (np.abs(lm) + np.abs(v_hi[r]) + np.abs(log_n) + np.abs(through_lo))
        e_bot = 8 * U * (np.abs(lm) + np.abs(v_lo[r]) + np.abs(log_n) + np.abs(through_hi))
        log_hi[prods] = np.minimum(0.0, up(top + e_top))
        log_lo[prods] = down(bot - e_bot)
    with np.errstate(under="ignore", over="ignore"):
        lo = np.maximum(down(down(np.exp(log_lo))), 0.0)
        hi = np.minimum(1.0, up(up(np.exp(log_hi))))
    return RowBounds(lo, hi, log_lo, log_hi, sol.solved_charge_lo, sol.solved_charge_hi)


def supplied_charge_error(priced: PricedGrammar) -> float | None:
    """III.18(d)'s `ε` of a pricing's stored charge `γ̂` against the exact supplied charge `γ`: the least
    `ε` with `(1 − ε)γ ≤ γ̂ ≤ (1 + ε)γ` at every production for every `γ` in the certified band, rounded up.
    `0.0` when the stored charge IS the charge (a data family, a fixed charge); None when a supplied charge
    carries no certified band. By III.18(d) the stored charge's fixed point then lies within
    `[(1 − ε)Γ̄, (1 + ε)Γ̄]` of the exact one and its rows within the factor `(1 + ε)/(1 − ε)` of the exact
    rows (per component: on the cut no component reads another's charge)."""
    sol = priced.solution
    if not priced.cut or sol.charge_band is None:
        return 0.0
    band = band_of(sol.charge_band)
    if band is None:
        return None
    rel = sol.log_charge
    with np.errstate(over="ignore"):
        d_lo, d_hi = rel - band[0], rel - band[1]  # an exact zero where the band is the stored value
        above = np.max(np.where(d_lo > 0, up(np.expm1(up(d_lo))), 0.0), initial=0.0)    # γ̂/γ̲ − 1
        below = np.max(np.where(d_hi < 0, up(-np.expm1(down(d_hi))), 0.0), initial=0.0)  # 1 − γ̂/γ̄
    return float(max(0.0, above, below))
