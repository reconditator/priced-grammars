"""Expected-count targets: the priced grammar whose expected production uses are given, in closed form.

An expected-count target `N` gives each production the expected number of times a derivation from the
start applies it. Some priced grammar has exactly these expected uses iff `N` *conserves flow* with
root mass one at the start (VI.24(a), VI.D3):

    N(R) = [R = s] + Σ_q N(q)·c_q(R)        at every rule,  N(R) := Σ_{p∈R} N(p);

in words, every visit to a rule is the root or a reference from some applied production. Then the
grammar is unique and is read off in closed form (VI.24(b)): `Γ̄_N` solves the count system

    N(R)·Γ̄_N(R) = Σ_{p∈R} N(p)·γ_{Γ̄_N}(p),        γ_{Γ̄_N}(p) = γ(p) + Σ_S c_p(S)·Γ̄_N(S)

(one linear solve), and the shares are `m_p = n_R·N(p)·γ_{Γ̄_N}(p) / (N(R)·Γ̄_N(R))`; the pricing at these
shares has solved charges `Γ̄ = Γ̄_N`. A zero count masks its production (VI.24(c)): the counts must
then also be *anchored* — every visited rule reached from the start through productions with a
positive count — and the grammar is priced on the mask, rules never visited pruned.

**Frequency targets** (VI.24(e)). A frequency target `f` gives each production the share of all nodes
of a derivation that apply it (`f ≥ 0`, read as proportions: `f/Σ f`). It is attained at some finite
expected size exactly when it balances at every rule but the start, `f(R) = Σ_q f(q)·c_q(R)` for
`R ≠ s`, and its root mass `a_f := f(s) − Σ_q f(q)·c_q(s)` is positive; then the expected size is `1/a_f` and
the expected uses are `N = f/a_f`, an expected-count target read as above (`from_frequencies`). A
balanced target with `a_f = 0` is attained by no admissible grammar, only approached as the size
diverges (the singular point of Boltzmann tuning), and is refused.

## Implements
G50 (expected-count targets): VI.24(a) the flow check, (b) the closed form and its uniqueness, (c) zero targets on the
mask, (e) frequency targets (`from_frequencies`; Lean `PricedGrammars.Book.ChapterVI.frequencyTarget_attainment`,
stated at a strictly positive `f`: a target with zeros is read through (a) and (c) at `N = f/a_f`), (f) the cut arm;
VI.1 (the count system is solvable when anchored).

## Scope
Floating point: flow is checked (`estimate.sharemap.flow_checked`, the one checker shared with the
estimators and EM) to a relative `FLOW_TOLERANCE`, and the returned pricing's expected
uses are re-read and must match `N` to `MATCH`. Partial targets (VI.24(d)) are count conditions
(`count_conditions`). A frequency target's root mass `a_f` at or below `FLOW_TOLERANCE·f(s)` is read as
zero (refused as the singular point).

**The cut arm** (VI.24(f)): at a component-supplied charge (a cut pricing, II.D13) the flow check is
on `G` — the expected uses are the cut law's — and the count system and the share map are read on
`G_cut`; the share vector is unique by I.22. A target with zero counts is a closed face priced with
the frozen charge kept on its support (IV.20(d), `cut.price_face`).
"""

from __future__ import annotations

from collections.abc import Mapping
from typing import Any

import numpy as np

from .. import chart
from ..charge import resolve
from ..cut import count_charge, price_face
from ..errors import InvalidArgument, Refused, SolveFailed
from ..estimation.sharemap import FLOW_TOLERANCE, count_system, flow_checked, rule_totals, share_map
from ..measure import common
from ..priced import price
from ..systems import MATCH, visitation


def from_expected_counts(grammar: Any, counts: Any, charge: Any = None) -> Any:
    """The priced grammar at `charge` whose expected uses per derivation from the start are `counts` (G50).

    `counts` is `{(rule, i): N}`, `{rule: [N…]}` or an array over productions; rules not named have
    zero counts. Refused, naming the rule, when flow is not conserved or counts circulate on a cyclic
    component no derivation enters; `InvalidArgument`, naming the production, when a count is negative or not a
    finite number (a NaN is not read as zero).

    When some count is zero the answer is priced on the support (VI.24(c)), a grammar of its own: the
    productions with a zero count are removed, the rules no longer visited are pruned (its `pruned`),
    and the surviving productions keep their relative order but are RENUMBERED within their rule, so
    its key `(rule, i)` is not in general the key of the same production in `grammar` (on `R → a | b`
    with a zero count at `a`, the answer's `(R, 0)` is `grammar`'s `(R, 1)`). The position in `grammar`
    of each of its productions is `grammar.restricted(N > 0)[1]` (`N` the counts as an array over
    `grammar`'s productions); on the cut arm, the `kept` of `cut.price_face`, the same positions.
    With every count positive the answer is on `grammar` itself and the keys agree.
    """
    resolved = resolve(charge, grammar)
    family, gamma = resolved.family, resolved.values
    N = flow_checked(grammar, _given(grammar, counts, "count"), root_mass=1.0)  # on G, at every charge (VI.24(a),(f))
    if resolved.cut:
        return _at_cut(grammar, resolved, N)
    G_N, kept = grammar.restricted(N > 0)
    N_kept, gamma_kept = N[kept], gamma[kept]
    expected_charge = count_system(G_N, gamma_kept, N_kept, root_mass=1.0)
    m = share_map(G_N, gamma_kept, N_kept, expected_charge, np.ones(len(kept)))
    m = m * (G_N.n / common.row_sum(G_N, m))[G_N.prod_rule]  # exact row sums n_R
    priced = price(G_N, family if family is not None else gamma_kept, m, warm_start=expected_charge)
    reached = visitation(G_N, common.output(priced), G_N.start_index)[G_N.prod_rule]
    reached = reached * common.output(priced)
    if np.max(np.abs(reached - N_kept) / np.maximum(N_kept, 1.0)) > MATCH:
        raise SolveFailed("the closed-form pricing does not reproduce the counts in floating point")
    return priced


def from_frequencies(grammar: Any, frequencies: Any, charge: Any = None) -> Any:
    """The priced grammar at `charge` whose nodes apply each production in the proportions `frequencies` (VI.24(e)).

    `frequencies` is `{(rule, i): f}`, `{rule: [f…]}` or an array over productions (nonnegative, read as
    proportions of their sum). Checked: balance at every rule but the start, then the root mass
    `a_f > 0`; the answer is `from_expected_counts(grammar, f/a_f, charge)`, whose expected size from the
    start is `1/a_f`. Refused naming the rule that does not balance, as the singular point of Boltzmann
    tuning when `a_f = 0` (approached only as the size diverges), or, when `a_f < 0`, because no law references its
    start more often than it uses it.
    """
    f = _given(grammar, frequencies, "frequency")
    total = float(f.sum())
    if not total > 0:
        raise InvalidArgument("the frequencies are all zero: no node is described")
    f = f / total
    s = grammar.start_index
    mass = rule_totals(grammar, f)
    inflow = grammar.C_sparse.T @ f
    gap = np.abs(mass - inflow) / np.maximum(np.maximum(mass, inflow), np.finfo(float).tiny)
    gap[s] = 0.0
    worst = int(np.argmax(gap))
    if gap[worst] > FLOW_TOLERANCE:
        raise Refused(f"the frequencies do not balance at rule {grammar.rules[worst]!r}: its productions take "
                      f"{mass[worst]:.12g} of the nodes, but references from the others enter it {inflow[worst]:.12g} "
                      "times as often (VI.24(e): f(R) = Σ_q f(q) c_q(R) at every rule but the start)")
    a_f = float(mass[s] - inflow[s])
    zero = FLOW_TOLERANCE * max(float(mass[s]), np.finfo(float).tiny)
    if a_f < -zero:
        raise Refused(f"the frequencies balance at every other rule, but the start {grammar.start!r} is referenced "
                      f"{inflow[s]:.12g} times for every {mass[s]:.12g} uses, more often than it is used: the root mass "
                      f"a_f = {a_f:.3g} is negative, and no law on derivations has these frequencies (VI.24(e))")
    if a_f <= zero:
        raise Refused(f"the frequencies balance everywhere and their root mass a_f = {a_f:.3g} at the start "
                      f"{grammar.start!r} is zero: the singular point of Boltzmann tuning, attained by no admissible "
                      "grammar and approached only as the expected size diverges (VI.24(e))")
    return from_expected_counts(grammar, f / a_f, charge)


def _given(grammar: Any, values: Any, what: str) -> np.ndarray:
    """The caller's nonnegative finite numbers, one per production, zero where a mapping names none."""
    out = chart.per_production(grammar, values, what, whole_rows=False)
    named = np.ones(len(out), dtype=bool)
    if isinstance(values, Mapping):
        named = chart.per_production(grammar, {k: np.zeros(np.shape(v)) for k, v in values.items()}, what,
                                     whole_rows=False) == 0
    bad = np.flatnonzero(named & ~(np.isfinite(out) & (out >= 0)))
    if bad.size:
        k = int(bad[0])
        raise InvalidArgument(f"the {what} of production {grammar.productions[k].key} must be a finite number "
                              f">= 0, got {out[k]}")
    return np.where(named, out, 0.0)


def _at_cut(grammar: Any, resolved: Any, N: np.ndarray) -> Any:
    """VI.24(f): the closed share vector `𝔪_{Γ̄_N}[N]` with `Γ̄_N` the count system on `G_cut`, priced with the
    frozen charge (on its support when a count is zero); its cut law's expected uses are re-read."""
    gamma, _ = count_charge(resolved)
    expected_charge = count_system(grammar, gamma, N, root_mass=1.0, cut=True)
    m = share_map(grammar, gamma, N, expected_charge, np.ones(len(N)), cut=True)
    base = price(grammar, resolved)
    if np.all(m > 0):
        priced, kept = price(grammar, resolved, m), np.arange(len(N))
    else:
        priced, _, kept = price_face(base, m)
    G = priced.grammar
    P = common.output(priced)
    reached = visitation(G, P, G.start_index)[G.prod_rule] * P
    if np.max(np.abs(reached - N[kept]) / np.maximum(N[kept], 1.0)) > MATCH:
        raise SolveFailed("the closed-form pricing does not reproduce the counts in floating point")
    return priced
