"""G4 -- the bottleneck bounds: the pricing at steep charges avoids the dearest step, maximum entropy the dearest total.

Guarantee G4 (quoted):

    "At every charge a rule's solved charge lies between its bottleneck charge (the least possible dearest step of a
    derivation) and a factor of the skeleton and the shares times it, so at steep charges the pricing avoids the
    dearest single step where the maximum-entropy law avoids the dearest total (II.60)."

II.D26 (the bottleneck charge `bt_γ(R)`, `bt_γ(p)`, the node bound `N_G`) and II.60(a)–(f). Lean:
`PricedGrammars.Skeleton.bottleneckCharge`, `PricedGrammars.Skeleton.prodBottleneckCharge`,
`PricedGrammars.Skeleton.shallowNodeBound`; `PricedGrammars.Book.ChapterII.bottleneckCharge_greatest_fixedPoint_bottleneckStep`,
`PricedGrammars.Book.ChapterII.witness_loopExit_fixedPoint_lt_bottleneckCharge`,
`PricedGrammars.Book.ChapterII.bottleneckCharge_le_solvedCharge_le_mul`,
`PricedGrammars.Book.ChapterII.output_le_bottleneckCharge_div`,
`PricedGrammars.Book.ChapterII.tendsto_log_chargedLfp_div_bottleneckCharge`,
`PricedGrammars.Book.ChapterII.tendsto_maxEntropyRows_atTop_zero`,
`PricedGrammars.Book.ChapterII.witness_stepTotal_bottleneck_ne_cheapest`. Public entries: `chains.bottleneck_charge`,
`chains.shallow_node_bound`, `chains.bottleneck_bounds` (`scfg.measure.chains`); the pricing (`Grammar.price`) and the
law of greatest entropy (`measure.max_entropy`).

Oracles (independent): (i) `bt_γ(R)` as a THRESHOLD: the least value `t` of the table at which `R` is productive using
only the productions of value at most `t` (my own productivity closure, no minimax iteration); (ii) `N_G` by my own
enumeration of the node counts of every derivation of height at most `|V|` (sets of counts, not their maxima); (iii)
the rows `Q_θ(p|R) = e^{−θa(p)} Π_S Z_θ(S)^{c_p(S)}/Z_θ(R)` from my own iteration of `Z_θ` in logs. Every claim runs on
every battery shape at three charge families through `charge.resolve` (the step charge, the unit charge, a fixed
log-uniform charge with ratios up to 1e6) and random share vectors (log-normal spread 1 and 3); II.D26 also at signed
real tables. A limit in `θ` is checked by its finite form, a rate that (b) gives exactly: `0 ≤ θ^{-1} ln Γ̄ − bt_a ≤
θ^{-1} ln(factor)` and `P(p|R) ≤ (m_p/n_R) factor e^{−θ(bt_a(p) − bt_a(R))}`; (e) by the envelope
`Q_θ(p|R) ≤ e^{−θ·gap(p)} Π_S (Z_θ(S) e^{θΓ_min(S)})^{c_p(S)}`, whose second factor is nonincreasing in `θ`.
NOT CHECKED: none of the clauses; the upper side of (b) is weak on purpose (its factor is the statement's): it
fails when the factor is dropped, and by no near miss.
"""

from __future__ import annotations

import math

import numpy as np
import oracle as O
import pytest
from moracle import cheapest, n_children
from scipy.special import logsumexp
from witnesses import W_II_60_a, W_II_60_f

import scfg
from scfg import charge
from scfg.measure import chains, max_entropy

FAMILIES = ("step", "unit", "fixed")


def charge_of(g, family, rng):
    """The charge values through `charge.resolve` (one call per family)."""
    spec = {"step": scfg.StepCharge(), "unit": scfg.UnitCharge(),
            "fixed": O.random_charge(g, rng, 1e-3, 1e3)}[family]
    return np.asarray(charge.resolve(spec, g).values, dtype=float)


def threshold_bottleneck(g, values):
    """`bt(R)`: the least value `t` of the table such that `R` derives a finite tree using only productions `≤ t`."""
    ch = n_children(g)
    out = np.full(len(g.rules), np.inf)
    for t in np.unique(values):
        live = np.zeros(len(g.rules), dtype=bool)
        changed = True
        while changed:
            changed = False
            for p in np.flatnonzero(values <= t):
                R = g.prod_rule[p]
                if not live[R] and all(live[S] for S in ch[p]):
                    live[R] = changed = True
        out[np.isinf(out) & live] = t
    return out


def node_count_sets(g):
    """Every node count of a derivation from each rule with at most `|V|` nodes on every root-to-leaf path."""
    ch = n_children(g)
    sets = [set() for _ in g.rules]
    for _ in range(len(g.rules)):
        new = [set() for _ in g.rules]
        for p, kids in enumerate(ch):
            totals = {1}
            for S in kids:
                totals = {a + b for a in totals for b in sets[S]}
                if len(totals) > 20000:
                    totals = set(sorted(totals)[-200:])  # keep the largest: the maximum is what is compared
            if all(sets[S] for S in kids):
                new[g.prod_rule[p]] |= totals
        sets = new
    return sets


def minimax_step(g, values, y):
    """One round of `y ↦ min_p max(γ(p), max_{S∈dest(p)} y(S))`, my own."""
    ch = n_children(g)
    out = np.full(len(g.rules), np.inf)
    for p, kids in enumerate(ch):
        v = max([values[p]] + [y[S] for S in kids])
        out[g.prod_rule[p]] = min(out[g.prod_rule[p]], v)
    return out


def log_Z(g, a, theta, rounds=20000):
    """`ln Z_θ(R)`, `Z_θ(R) = Σ_p e^{−θa(p)} Π_S Z_θ(S)^{c_p(S)}`, least solution by iteration from zero, in logs."""
    ch = n_children(g)
    lz = np.full(len(g.rules), -np.inf)
    for _ in range(rounds):
        terms = np.array([-theta * a[p] + sum(lz[S] for S in kids) for p, kids in enumerate(ch)])
        new = np.array([logsumexp(terms[g.prod_rule == R]) for R in range(len(g.rules))])
        if np.allclose(new, lz, rtol=0, atol=1e-15):
            return new
        lz = new
    raise AssertionError("Z_θ did not settle")


# ----------------------------------------------------------------------------------------- II.D26, II.60(a)


@pytest.mark.parametrize("family", FAMILIES + ("signed",))
def test_bottleneck_charge_is_the_least_dearest_step(grammar, family):
    """II.D26: `bt(R)` is the least possible dearest step of a derivation (the threshold oracle), at every family and
    at a signed real table ("the same formulas define bt at any real table"); `bt(p) = max(γ(p), max_S bt(S))`, and
    `bt(R) = min_p bt(p)`."""
    rng = np.random.default_rng([4, len(grammar.productions), FAMILIES.index(family) if family in FAMILIES else 9])
    if family == "signed":
        values = rng.uniform(-3, 3, len(grammar.productions))
        b = chains.bottleneck_charge(grammar, table=values)
    else:
        values = charge_of(grammar, family, rng)
        b = chains.bottleneck_charge(grammar, values)
    assert np.array_equal(b.rule.array, threshold_bottleneck(grammar, values))
    ch = n_children(grammar)
    for p, kids in enumerate(ch):
        assert b.through.array[p] == max([values[p]] + [b.rule.array[S] for S in kids])
    for R in range(len(grammar.rules)):
        assert b.rule.array[R] == b.through.array[grammar.prod_rule == R].min()


def test_bottleneck_charge_reads_a_family_through_resolve(grammar):
    """II.D26 at a family: `bottleneck_charge(g, StepCharge())` is the table `1 + cost` read through `charge.resolve`
    (and the default is the step charge)."""
    values = 1.0 + grammar.cost
    assert np.array_equal(chains.bottleneck_charge(grammar).rule.array,
                          chains.bottleneck_charge(grammar, table=values).rule.array)
    assert np.array_equal(chains.bottleneck_charge(grammar, scfg.UnitCharge()).rule.array,
                          np.ones(len(grammar.rules)))


@pytest.mark.parametrize("family", FAMILIES + ("signed",))
def test_bottleneck_charge_is_the_greatest_solution_of_the_minimax_system(grammar, family):
    """II.60(a): `bt` solves `y(R) = min_p max(γ(p), max_{S∈dest(p)} y(S))`; the iteration from `+∞` reaches it
    within `|V| + 1` rounds; every other solution found lies below it — the least solution (my iteration from `−∞`)
    and the limits of my iterations from random starts between the two."""
    rng = np.random.default_rng([60, len(grammar.productions)])
    values = (rng.uniform(-3, 3, len(grammar.productions)) if family == "signed"
              else charge_of(grammar, family, rng))
    b = chains.bottleneck_charge(grammar, table=values)
    bt = b.rule.array
    assert np.array_equal(minimax_step(grammar, values, bt), bt)
    assert b.rounds <= len(grammar.rules) + 2
    y = np.full(len(grammar.rules), np.inf)
    for _ in range(len(grammar.rules) + 1):
        y = minimax_step(grammar, values, y)
    assert np.array_equal(y, bt)
    least = np.full(len(grammar.rules), -np.inf)
    for _ in range(len(grammar.productions) + 2):
        least = minimax_step(grammar, values, least)
    assert np.array_equal(minimax_step(grammar, values, least), least) and np.all(least <= bt)
    for _ in range(5):
        y = least + rng.uniform(0, 1, len(bt)) * (bt - least)
        for _ in range(4 * len(grammar.productions) + 4):
            y = minimax_step(grammar, values, y)
        if np.array_equal(minimax_step(grammar, values, y), y):
            assert np.all(y <= bt)


def test_witness_the_least_solution_can_be_smaller():
    """II.60(a), W-II.60(a): on `R → ⟨R⟩ | a` at `(1, 5)` every `y ∈ [1, 5]` solves the system and `bt(R) = 5`."""
    g = W_II_60_a.grammar()
    for y in np.linspace(W_II_60_a.LEAST, W_II_60_a.GREATEST, 17):
        assert minimax_step(g, np.array(W_II_60_a.CHARGE), np.array([y]))[0] == y
    for y in (0.5, 5.5):
        assert minimax_step(g, np.array(W_II_60_a.CHARGE), np.array([y]))[0] != y
    assert chains.bottleneck_charge(g, W_II_60_a.CHARGE).rule["R"] == W_II_60_a.BOTTLENECK


def test_shallow_node_bound_against_an_enumeration(grammar):
    """II.D26, `N_G`: the largest node count of a derivation with at most `|V|` nodes on every root-to-leaf path, from
    any rule, against my own enumeration of the counts; by hand on three shapes."""
    expected = max(max(s) for s in node_count_sets(grammar) if s)
    assert chains.shallow_node_bound(grammar) == expected
    hand = {"S -> S S | \"a\"": 1, 'S -> "s" S | T\nT -> T T | "(" T ")" | D\nD -> "0" | "1"': 5}
    for text, n in hand.items():
        assert chains.shallow_node_bound(scfg.Grammar.from_text(text)) == n


# ----------------------------------------------------------------------------------------- II.60(b), (c)


@pytest.mark.parametrize("family", FAMILIES)
@pytest.mark.parametrize("spread", (1.0, 3.0))
def test_solved_charge_between_the_bottleneck_and_a_factor_of_it(grammar, family, spread):
    """II.60(b): `bt_γ(R) ≤ Γ̄(R) ≤ (max n / min m)^{|V|} N_G bt_γ(R)` at every rule; the factor is the statement's,
    read off the skeleton and the shares (my own `N_G`), and the same at every charge."""
    rng = np.random.default_rng([2, int(spread), FAMILIES.index(family), len(grammar.productions)])
    values = charge_of(grammar, family, rng)
    m = O.random_shares(grammar, rng, spread)
    p = grammar.price(charge=values, shares=m)
    b = chains.bottleneck_bounds(p)
    bt = threshold_bottleneck(grammar, values)
    assert np.allclose(b.bottleneck.array, bt, rtol=0, atol=0)
    log_factor = len(grammar.rules) * math.log(grammar.n.max() / m.min()) + math.log(
        max(max(s) for s in node_count_sets(grammar) if s))
    assert b.log_factor == pytest.approx(log_factor, rel=1e-12)
    G = p.solved_charge.array
    assert np.all(bt <= G * (1 + 1e-12))
    assert np.all(np.log(G) <= log_factor + np.log(bt) + 1e-12)
    other = grammar.price(charge=values * rng.uniform(0.5, 2.0, len(values)), shares=m)
    assert chains.bottleneck_bounds(other).log_factor == b.log_factor  # never the charge


@pytest.mark.parametrize("family", FAMILIES)
def test_rows_below_the_bottleneck_ratio(grammar, family):
    """II.60(c): `P(p|R) ≤ (m_p/n_R) (max n / min m)^{|V|} N_G bt_γ(R)/bt_γ(p)`, `bt_γ(p)` from my own threshold."""
    rng = np.random.default_rng([3, FAMILIES.index(family), len(grammar.productions)])
    values = charge_of(grammar, family, rng)
    m = O.random_shares(grammar, rng, 2.0)
    p = grammar.price(charge=values, shares=m)
    b = chains.bottleneck_bounds(p)
    bt = threshold_bottleneck(grammar, values)
    through = np.array([max([values[q]] + [bt[S] for S in kids]) for q, kids in enumerate(n_children(grammar))])
    r = grammar.prod_rule
    log_bound = np.log(m) - np.log(grammar.n[r]) + b.log_factor + np.log(bt[r]) - np.log(through)
    assert np.allclose(np.log(b.row_bound.array), log_bound, rtol=1e-12, atol=1e-12)
    assert np.all(np.log(p.probabilities.array) <= log_bound + 1e-12)


def test_bottleneck_bounds_refuses_a_cut_pricing():
    """Scope: the bounds read the pricing of the full grammar; a cut pricing is refused."""
    g = scfg.Grammar.from_text('S -> "s" S | T\nT -> T T | "a"')
    cut = scfg.priced.price(g, charge=np.ones(len(g.productions)), cut=True)
    assert cut.cut
    with pytest.raises(scfg.Refused):
        chains.bottleneck_bounds(cut)


# ----------------------------------------------------------------------------------------- II.60(d), (e), (f)


THETAS = (1.0, 2.0, 4.0, 8.0, 16.0, 32.0)


def test_steep_charges_read_the_bottleneck(grammar):
    """II.60(d) by its finite form: at the charge `e^{θa}` (`a` signed, real) and a share vector,
    `0 ≤ θ^{-1} ln Γ̄(R) − bt_a(R) ≤ θ^{-1} ln(factor)` (so the limit is `bt_a`), and at every production with
    `bt_a(p) > bt_a(R)`, `P(p|R) ≤ (m_p/n_R) factor e^{−θ(bt_a(p) − bt_a(R))}` (so the row tends to zero); at the
    largest `θ` the gap is within `ln(factor)/32` and those rows below `e^{−θ·gap/2}`."""
    rng = np.random.default_rng([5, len(grammar.productions)])
    a = rng.uniform(-1, 1, len(grammar.productions))
    m = O.random_shares(grammar, rng, 1.0)
    bt = threshold_bottleneck(grammar, a)
    through = np.array([max([a[q]] + [bt[S] for S in kids]) for q, kids in enumerate(n_children(grammar))])
    r = grammar.prod_rule
    dear = through > bt[r]
    assert np.array_equal(chains.bottleneck_charge(grammar, table=a).rule.array, bt)
    for theta in THETAS:
        p = grammar.price(charge=np.exp(theta * a), shares=m)
        log_factor = chains.bottleneck_bounds(p).log_factor
        gap = np.log(p.solved_charge.array) / theta - bt
        assert np.all(gap >= -1e-12) and np.all(gap <= log_factor / theta + 1e-12)
        log_rows = np.log(m) - np.log(grammar.n[r]) + log_factor - theta * (through - bt[r])
        assert np.all(np.log(p.probabilities.array[dear]) <= log_rows[dear] + 1e-9)
    assert np.all(np.log(p.probabilities.array[dear]) <= -theta * (through - bt[r])[dear] / 2 + log_factor)


def test_max_entropy_concentrates_on_the_least_total(grammar):
    """II.60(e) by its finite form: the law of greatest entropy at a positive charge `a` (`measure.max_entropy` at
    targets falling to `Γ_min(s)`, so `θ` grows) has the rows `Q_θ` (my own `Z_θ`), and at every production that is
    not cheapest `Q_θ(p|R) ≤ e^{−θ·gap(p)} Π_S (Z_θ(S)e^{θΓ_min(S)})^{c_p(S)}`, `gap(p) = γ(p) + Σ c_p(S)Γ_min(S) −
    Γ_min(R) > 0`, the product nonincreasing in `θ`: the row falls to zero at least at the rate `gap(p)`."""
    rng = np.random.default_rng([6, len(grammar.productions)])
    a = O.random_charge(grammar, rng, 0.5, 2.0)
    low = cheapest(grammar, a)
    gap = a + grammar.C @ low - low[grammar.prod_rule]
    dear = gap > 1e-9
    if not dear.any():
        pytest.skip("every production is cheapest")
    s = grammar.start_index
    previous = None
    for excess in (0.5, 0.1, 0.02):
        law = max_entropy(grammar, low[s] * (1 + excess), charge=a)
        theta = law.theta
        lz = log_Z(grammar, a, theta)
        log_rows = -theta * a + grammar.C @ lz - lz[grammar.prod_rule]
        assert np.allclose(law.priced.probabilities.array, np.exp(log_rows), rtol=1e-7, atol=1e-12)
        cushion = grammar.C @ (lz + theta * low)
        envelope = -theta * gap + cushion
        assert np.all(log_rows[dear] <= envelope[dear] + 1e-9)
        if previous is not None and theta > previous[0]:
            assert np.all(cushion <= previous[1] + 1e-9)
        previous = (theta, cushion)
    assert previous is not None, "no target in range"


def test_witness_the_dearest_step_against_the_dearest_total():
    """II.60(f), W-II.60(f): `bt_a = 2, 3` through `S → ⟨A⟩`, `S → b`; `S → b` the one cheapest production of `S`; at
    equal shares `P_{e^{θa}}(S → ⟨A⟩ | S) = 1/(1 + 2e^{−θ}) → 1`, while `Q_θ(S → b | S) = 1/(1 + e^{−θ}) → 1`."""
    g = W_II_60_f.grammar()
    a = W_II_60_f.EXPONENTS
    b = chains.bottleneck_charge(g, table=a)
    assert dict(b.through) == W_II_60_f.THROUGH
    low = cheapest(g, a)
    cheap = np.isclose(a + g.C @ low, low[g.prod_rule])
    assert {pr.key: bool(c) for pr, c in zip(g.productions, cheap)} == W_II_60_f.CHEAPEST
    for theta in (0.5, 1.0, 5.0, 20.0):
        p = g.price(charge=np.exp(theta * a))
        assert p.probabilities[("S", 0)] == pytest.approx(W_II_60_f.pricing_row(theta), rel=1e-13)
    for target in (3.4, 3.1, 3.01, 3.001):
        law = max_entropy(g, target, charge=a)
        assert law.priced.probabilities[("S", 1)] == pytest.approx(W_II_60_f.max_entropy_row(law.theta), rel=1e-9)
    assert W_II_60_f.pricing_row(40) > 1 - 1e-15 and W_II_60_f.max_entropy_row(40) > 1 - 1e-15
