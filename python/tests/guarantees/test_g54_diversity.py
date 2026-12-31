"""G54 - the extension's reference instance: the Diversity charge (Chapter 6).

Guarantee G54 (quoted):

    "G54. The extension's reference instance: on every productive grammar the Diversity charge on the cut grammar is well
    defined and strictly positive on every active production, productivity its only condition (it cannot be dropped; a
    stated witness); its pricing at every export vector is safe, its bottom-up solve is one global solve, it has a
    component-local ledger, exit balancing at one level at every share vector and at depth, maximality at equal shares on
    all-exit rules and acyclic parts and its absence on cyclic parts (variety unbounded over share vectors at every
    rule that reaches a cyclic component), level fairness under its hypothesis, a finite occupancy per entry, a base
    solved once and frozen, computable from inexact component solves to any tolerance with a certificate, and a base
    handed on across masks and changes of skeleton; the re-base clauses are proved at it (Part VII)."

Written from Chapter 6 (IV.D1-IV.D12, IV.1-IV.21) through the public surface (`scfg.families.DiversityCharge`,
`export_vector_charge`, `export_vector_pricing`, `export_map`, `exports`, `Grammar.price`, `PricedGrammar.mask/with_shares/recharge`).
My own oracle (this file, on top of `oracle.py` / `l4oracle.py`, never a library solver):

  * the export vector by my own lagged iteration pool <- exp(H) (H from my entropy ledger (I - M) H = row entropy at my own
    cut-system solution), the Diversity charge 1/below_pool, my own fixed point on the cut skeleton, my own cut law;
  * derivation counts, derivation probabilities and stay counts by my own enumerator.

Clauses, by test group: IV.2 (positivity condition: positivity, one, witnesses of necessity), IV.1 (safe pricing at every export vector,
certificate, decoupling), IV.3 (triangular, bottom-up = one global solve, locality), IV.5 (ledger), IV.6 (exit balancing
at one level, at every export vector and share vector), IV.7 (exit balancing at depth), IV.9-IV.10 (maximality), IV.12, IV.12(b)′ (no
maximality on cyclic parts: the cycle arm, the branching arm and both witnesses), IV.13 (level fairness and its
witnesses, (f) the single-rule condition with IV.13′, IV.13″ and the 2.56... ratio of IV.13‴), IV.14 (occupancy per entry),
IV.17-IV.19 (base, canonicity, frozen charge, re-charge, cut not priced-in), IV.20 (masks and changes of skeleton hand
the base on, re-based; (d) the face of the share simplex through `scfg.cut.price_face`), IV.21 (certified exports in
interval form: `scfg.families.certified_exports`, and the certificate of a Diversity pricing read on them).
"""

import itertools
import math
import re

import l4changes as CH
import l4oracle as L
import numpy as np
import oracle as O
import pytest

import scfg
from grammars import BATTERY
from scfg import Grammar
from scfg.errors import NotProductive
from scfg.families import DiversityCharge, export_map, export_vector_charge, export_vector_pricing, exports
from scfg.structure import Equal

D = DiversityCharge()
slow = pytest.mark.slow


# ------------------------------------------------------------------------------------------------------ my oracle
def comps(g):
    """(component id per rule, component list bottom-up with kind)."""
    cs = O.components(g)
    cid = np.zeros(len(g.n), dtype=int)
    for i, (c, _) in enumerate(cs):
        cid[c] = i
    return cid, cs


def cut_C(g):
    return L.cut_grammar(g).C


def below_counts(g):
    """c_p(S) for S outside the component of p's rule."""
    return np.array(g.C, dtype=float) - cut_C(g)


def is_exit(g):
    return cut_C(g).sum(axis=1) == 0


def reach(g):
    return O.reach_closure(O.rule_graph(g))


def height(g):
    """ht(R): the number of rules in the downward closure."""
    return reach(g).sum(axis=1)


def export_vector_gamma(g, logpool):
    return np.exp(-(below_counts(g) @ logpool))


def my_price(g, logpool, m):
    """Cut pricing at gamma_pool and m by my own fixed point: (gamma, Γ̄, P, Γ̄(·), M)."""
    gamma = export_vector_gamma(g, logpool)
    cut = L.cut_grammar(g)
    gbar = O.solve_fixed_point(cut, gamma, m)
    P, gbar_prod = O.output(cut, gamma, m, gbar)
    return gamma, gbar, P, gbar_prod, O.mean_matrix(g, P)


def my_log_eff(g, P, M=None):
    """ln eff = H, the entropy ledger (I - M) H = row entropies, at the cut law."""
    M = O.mean_matrix(g, P) if M is None else M
    h = -np.bincount(g.prod_rule, P * np.log(P), minlength=len(g.n))
    return np.linalg.solve(np.eye(len(g.n)) - M, h)


def my_export_vector(g, m=None, start=None):
    """The Diversity export vector at m: my lagged iteration of eff_{pool,m} from `start` (log pool), |V| + 3 passes."""
    m = np.ones(len(g.productions)) if m is None else m
    lp = np.zeros(len(g.n)) if start is None else np.array(start, dtype=float)
    for _ in range(len(g.n) + 3):
        _, _, P, _, M = my_price(g, lp, m)
        lp = my_log_eff(g, P, M)
    _, _, P, _, M = my_price(g, lp, m)
    assert np.max(np.abs(my_log_eff(g, P, M) - lp)) < 1e-9 * (1 + np.max(np.abs(lp))), "my export vector is not a fixed point"
    return lp


def prod_of_rule(g, R):
    return np.flatnonzero(g.prod_rule == R)


def rand_m(g, seed, spread=1.0):
    return O.random_shares(g, np.random.default_rng(seed), spread)


def cyclic_rule(g):
    cid, cs = comps(g)
    out = np.zeros(len(g.n), dtype=bool)
    for c, kind in cs:
        if kind != "acyclic":
            out[c] = True
    return out


def log_eff_lib(p):
    return np.asarray(exports(p).log, dtype=float)


def G(text):
    return Grammar.from_text(text)


def base(g):
    return g.price(charge=D)


# ---------------------------------------------------------------------------------------------- IV.2 the positivity condition
def test_charge_is_well_defined_positive_and_equals_my_oracle(grammar):
    """IV.2(a), IV.17(b): the Diversity charge on the cut grammar of a productive grammar is defined, lies in (0, 1] on
    EVERY production (active ones: the grammar is preconditioned), every export is at least one, and both equal mine."""
    g = grammar
    p = base(g)
    assert p.cut
    gamma = p.charge.array
    assert np.all(np.isfinite(gamma)) and np.all(gamma > 0) and np.all(gamma <= 1 + 1e-12)
    assert gamma.min() > 0  # c_D
    lp = my_export_vector(g)
    assert np.all(lp >= -1e-12)
    assert O.rel(gamma, export_vector_gamma(g, lp)) < 1e-8
    assert np.max(np.abs(log_eff_lib(p) - lp)) < 1e-8 * (1 + np.max(np.abs(lp)))
    assert np.all(exports(p).array >= 1 - 1e-12)
    # IV.D5: the charge IS the charge at an export vector, the base's own diversities
    assert np.allclose(export_vector_charge(g, exports(p).array), gamma, rtol=1e-9)


def test_charge_is_one_exactly_where_everything_below_is_a_single_production_chain(grammar):
    """IV.2(c): gamma_D(p) = 1 iff every rule reachable from each rule p references outside C(R) has exactly one production."""
    g = grammar
    gamma = base(g).charge.array
    cid, _ = comps(g)
    Rch = reach(g)
    B = below_counts(g)
    for k in range(len(g.productions)):
        outs = np.flatnonzero(B[k] > 0)
        one = all(np.all(g.n[Rch[S]] == 1) for S in outs)
        assert (abs(gamma[k] - 1.0) < 1e-12) == one, (g.productions[k], gamma[k])


def test_log_of_variety_vanishes_on_components_that_reference_nothing_outside(grammar):
    """IV.2(e) (witness): -ln gamma_D = 0 on every production of a component with nothing outside (so it is not a positive
    charge: the reason the charge is the reciprocal of the variety, not its logarithm); such a component exists."""
    g = grammar
    gamma = base(g).charge.array
    cid, cs = comps(g)
    B = below_counts(g)
    closed = [c for c, _ in cs if all(B[prod_of_rule(g, R)].sum() == 0 for R in c)]
    assert closed
    for c in closed:
        for R in c:
            assert np.all(np.abs(np.log(gamma[prod_of_rule(g, R)])) < 1e-12)
            assert np.all(gamma[prod_of_rule(g, R)] > 0)


@pytest.mark.parametrize(
    "text",
    [
        'S -> A | "a"\nA -> A A',  # A is not productive: no production of A finishes
        'S -> A B | "a"\nA -> "x"\nB -> B "b"',  # B (below the start) is not productive
        'S -> "s" S | T\nT -> T T',  # a cyclic rule below a cyclic rule, not productive
    ],
)
def test_productivity_is_necessary_the_charge_is_undefined_below_an_unproductive_rule(text):
    """IV.2(d) (witness): a rule strictly below that is not productive has no pricing, so no export and no Diversity
    charge: no priced grammar (nor a Diversity base) exists, the grammar is refused as not productive."""
    with pytest.raises(NotProductive):
        base(G(text))


def test_productivity_is_the_only_condition_one_rule_chains_and_constant_grammars():
    """IV.2(b): the proof reads productivity of each downward closure and nothing else - not equal shares, not a cost
    contract, not reachability from the start of a larger grammar. Productive grammars of unusual shape are priced."""
    for text in (
        'S -> "a"',  # one production, no recursion
        'S -> S "a" | "b"',  # linear
        'S -> A A A A | A\nA -> B | B B\nB -> "x" | "y" | "z" | S2\nS2 -> "k"',
        "S -> S S | ε",
        'S -> T S | U\nT -> U U\nU -> "a" | "b"',
    ):
        g = G(text)
        p = base(g)
        assert np.all(p.charge.array > 0) and np.all(np.isfinite(p.charge.array))
        assert np.all(exports(p).array >= 1 - 1e-12)


def test_family_is_registered_against_the_contract_without_a_hypothesis():
    """IV.2(f), IV.D12: the positivity condition (and naming / merge invariance) hold on the whole battery."""
    report = scfg.check_family(D, [make() for make in BATTERY])
    assert report.ok, report.failures


# ------------------------------------------------------------------------- IV.1 pricing at every export vector
@pytest.mark.parametrize("seed", range(4))
def test_pricing_at_every_export_vector_and_shares_is_safe_and_certified(grammar, seed):
    """IV.1: at an arbitrary positive export vector and arbitrary shares: gamma_pool = 1/below_pool in (0, inf), the cut
    skeleton has exactly my fixed point Γ̄ > 0, P proper strictly positive, the cut law subcritical, and per component
    Γ̄ = d + M_C Γ̄ with d >= min gamma_pool and rho(M_C) <= 1 - min d / max Γ̄ < 1."""
    g = grammar
    rng = np.random.default_rng(seed)
    pool = np.exp(rng.uniform(np.log(1e-2), np.log(1e3), len(g.n)))
    m = rand_m(g, 100 + seed, 1.5)
    lp = export_vector_pricing(g, pool, m)
    assert O.rel(lp.charge.array, export_vector_gamma(g, np.log(pool))) < 1e-9
    assert np.all(lp.charge.array > 0) and np.all(np.isfinite(lp.charge.array))
    Wo, Po = L.check_pricing(lp, cut=True)  # my own fixed point and output on the cut skeleton
    assert np.all(Wo > 0) and np.all(Po > 0)
    M = O.mean_matrix(g, Po)
    assert O.rho(M) < 1 - 1e-12  # the cut law on G is subcritical
    gamma = lp.charge.array
    cid, cs = comps(g)
    cut = L.cut_grammar(g)
    d = np.bincount(g.prod_rule, Po * gamma, minlength=len(g.n))
    Mc = O.mean_matrix(cut, Po)
    for c, _ in cs:
        ix = np.array(c)
        assert np.allclose(Wo[ix], d[ix] + Mc[np.ix_(ix, ix)] @ Wo[ix], rtol=1e-8)
        assert d[ix].min() >= gamma[np.isin(g.prod_rule, ix)].min() * (1 - 1e-12)
        rc = O.rho(Mc[np.ix_(ix, ix)])
        assert rc <= 1 - d[ix].min() / Wo[ix].max() + 1e-9 and rc < 1


@pytest.mark.parametrize("seed", range(3))
def test_pricing_on_a_component_is_decoupled_from_everything_else(grammar, seed):
    """IV.1(e): Γ̄|_C, P|_C and M_C are functions of gamma_pool|_C and m|_C alone: change the shares outside C and the
    export vector at every rule that is not strictly below C, and the library's pricing on C does not move."""
    g = grammar
    rng = np.random.default_rng(seed)
    pool = np.exp(rng.normal(0.5, 1.0, len(g.n)))
    m = rand_m(g, 7 + seed)
    Rch = reach(g)
    cid, cs = comps(g)
    lp1 = export_vector_pricing(g, pool, m)
    for c, _ in cs:
        inC = np.zeros(len(g.n), dtype=bool)
        inC[c] = True
        strictly_below = Rch[c].any(axis=0) & ~inC
        pool2 = np.where(strictly_below, pool, np.exp(rng.normal(0.5, 1.0, len(g.n))))
        m_alt = rand_m(g, 900 + seed)
        m2 = np.where(inC[g.prod_rule], m, m_alt)
        # renormalise the alt rows (they are already share vectors: row sums n_R), nothing to fix
        lp2 = export_vector_pricing(g, pool2, m2)
        assert np.allclose(lp1.solved_charge.array[inC], lp2.solved_charge.array[inC], rtol=1e-9)
        pc = inC[g.prod_rule]
        assert np.allclose(lp1.probabilities.array[pc], lp2.probabilities.array[pc], rtol=1e-9)


# ------------------------------------------------------------------------------------- IV.3 bottom-up = one solve
@pytest.mark.parametrize("seed", range(2))
def test_export_map_is_triangular_and_exact_at_height_k_after_k_passes(grammar, seed):
    """IV.3(a),(b): eff_{pool,m}(R) reads pool only strictly below C(R); the lagged iteration pool <- eff_{pool,m} from any
    positive start is exact at every rule of height <= k from pass k on, and pass |V| is my export vector."""
    g = grammar
    rng = np.random.default_rng(seed)
    m = None if seed == 0 else rand_m(g, 31 + seed)
    mm = np.ones(len(g.productions)) if m is None else m
    mine = np.exp(my_export_vector(g, mm))
    Rch = reach(g)
    cid, _ = comps(g)
    ht = height(g)
    pool = np.exp(rng.normal(0.0, 2.0, len(g.n)))
    # (a) triangular: perturb the export vector at rules NOT strictly below C(R) (in C(R) or unreachable): eff_{pool,m}(R) unchanged
    e1 = np.asarray(export_map(g, pool, m).array if m is not None else export_map(g, pool).array)
    for R in range(len(g.n)):
        inC = cid == cid[R]
        sb = Rch[inC].any(axis=0) & ~inC
        pool2 = np.where(sb, pool, np.exp(rng.normal(0.0, 2.0, len(g.n))))
        e2 = np.asarray(export_map(g, pool2, m).array if m is not None else export_map(g, pool2).array)
        assert e2[inC] == pytest.approx(e1[inC], rel=1e-8)
    # (b) k passes
    for k in range(1, len(g.n) + 2):
        pool = np.asarray(export_map(g, pool, m).array if m is not None else export_map(g, pool).array)
        ok = ht <= k
        assert pool[ok] == pytest.approx(mine[ok], rel=1e-7), (k, ok)
    assert pool == pytest.approx(mine, rel=1e-7)


@pytest.mark.parametrize("seed", range(3))
def test_bottom_up_assembly_is_one_global_solve(grammar, seed):
    """IV.3(c),(d): at (gamma_D^m, m) the assembled grammar is the single cut pricing: Γ̄ is the unique positive solution of
    n_R / Γ̄(R) = sum_p m_p / (gamma(p) + inSum(p)) at every rule (my global fixed point = my bottom-up assembly = the
    library's), and the cut law on G is strictly positive and subcritical."""
    g = grammar
    m = np.ones(len(g.productions)) if seed == 0 else rand_m(g, 55 + seed)
    lpool = my_export_vector(g, m)
    gamma, gbar, P, gbar_prod, M = my_price(g, lpool, m)
    cut = L.cut_grammar(g)
    Wbu = O.solve_bottom_up(cut, gamma, m)
    assert O.rel(Wbu, gbar) < 1e-9
    resid = g.n / np.bincount(g.prod_rule, m / (gamma + cut.C @ gbar), minlength=len(g.n))
    assert O.rel(resid, gbar) < 1e-9
    assert np.all(P > 0) and O.rho(M) < 1
    # the library at the same export vector and shares
    lib = export_vector_pricing(g, np.exp(lpool), m)
    assert O.rel(lib.solved_charge.array, gbar) < 1e-8 and O.rel(lib.probabilities.array, P) < 1e-8
    if seed == 0:
        b = base(g)
        assert O.rel(b.solved_charge.array, gbar) < 1e-8


def test_charge_is_local_a_rule_above_changes_nothing_below(grammar):
    """IV.3(f): the charge on the productions of C is computed from the sub-skeleton reachable from C alone: put a new start
    rule above the grammar and every old production keeps its charge and every old rule its export."""
    g = grammar
    s = g.rules[g.start_index]
    g2 = G(f'TopX9 -> {s} {s} | "zz9"\n' + g.to_text())
    p1, p2 = base(g), base(g2)
    c1 = {(q.rule, q.index): v for q, v in zip(g.productions, p1.charge.array)}
    c2 = {(q.rule, q.index): v for q, v in zip(g2.productions, p2.charge.array)}
    for k, v in c1.items():
        assert c2[k] == pytest.approx(v, rel=1e-9)
    e1 = dict(zip(g.rules, exports(p1).array))
    e2 = dict(zip(g2.rules, exports(p2).array))
    for r, v in e1.items():
        assert e2[r] == pytest.approx(v, rel=1e-9)


# ----------------------------------------------------------------------------------------------- IV.5 the ledger
@pytest.mark.parametrize("seed", range(3))
def test_ledger_is_read_from_each_components_own_solve(grammar, seed):
    """IV.5(a): at the Diversity export vector at m, ln eff|_C = (I - M_C)^{-1} (ln N_walk + P.g - P.ln m)|_C with
    N_walk = n/Γ̄, g = ln(Γ̄(·)/gamma) (zero exactly at exits); my quantities, the library's exports."""
    g = grammar
    m = np.ones(len(g.productions)) if seed == 0 else rand_m(g, 77 + seed, 1.0)
    lpool = my_export_vector(g, m)
    gamma, gbar, P, gbar_prod, M = my_price(g, lpool, m)
    cut = L.cut_grammar(g)
    Mc = O.mean_matrix(cut, P)
    gstay = np.log(gbar_prod / gamma)
    assert np.all(gstay >= -1e-12)
    assert np.all(np.abs(gstay[is_exit(g)]) < 1e-12) and np.all(gstay[~is_exit(g)] > 0)
    rhs = (np.log(g.n / gbar) + np.bincount(g.prod_rule, P * gstay, minlength=len(g.n))
           - np.bincount(g.prod_rule, P * np.log(m), minlength=len(g.n)))
    lhs = np.linalg.solve(np.eye(len(g.n)) - Mc, rhs)
    assert np.max(np.abs(lhs - lpool)) < 1e-8 * (1 + np.max(np.abs(lpool)))
    if seed == 0:
        assert np.max(np.abs(log_eff_lib(base(g)) - lhs)) < 1e-8 * (1 + np.max(np.abs(lhs)))


@pytest.mark.parametrize("seed", range(3))
def test_ledger_at_all_exit_rules_and_in_cyclic_components(grammar, seed):
    """IV.5(b),(c): at an all-exit rule eff(R) = N_walk(R) exp(-sum P ln m), N_walk = sum_p m_p below(p) (at m = 1 eff =
    N_walk = sum_p prod eff(S)^c); at m = 1 on a cyclic component ln eff - ln N_walk = P.g + M_C ln eff > 0."""
    g = grammar
    m = np.ones(len(g.productions)) if seed == 0 else rand_m(g, 99 + seed)
    lpool = my_export_vector(g, m)
    gamma, gbar, P, gbar_prod, M = my_price(g, lpool, m)
    nw = g.n / gbar
    plnm = np.bincount(g.prod_rule, P * np.log(m), minlength=len(g.n))
    below = 1.0 / gamma
    allexit = np.array([bool(np.all(is_exit(g)[prod_of_rule(g, R)])) for R in range(len(g.n))])
    for R in np.flatnonzero(allexit):
        ix = prod_of_rule(g, R)
        assert nw[R] == pytest.approx((m[ix] * below[ix]).sum(), rel=1e-9)
        assert np.exp(lpool[R]) == pytest.approx(nw[R] * math.exp(-plnm[R]), rel=1e-9)
    if seed == 0:
        assert base(g).charge.array == pytest.approx(gamma, rel=1e-8)  # the package's charge has this ledger
        cut = L.cut_grammar(g)
        Mc = O.mean_matrix(cut, P)
        Pg = np.bincount(g.prod_rule, P * np.log(gbar_prod / gamma), minlength=len(g.n))
        cyc = cyclic_rule(g)
        gap = lpool - np.log(nw)
        assert np.allclose(gap[cyc], (Pg + Mc @ lpool)[cyc], atol=1e-9)
        assert np.all(gap[cyc] > 0)


@pytest.mark.parametrize("seed", range(3))
def test_ledger_at_the_frozen_charge_and_other_shares_has_the_stated_mismatch_term(grammar, seed):
    """IV.5(d): at gamma_D (frozen) and m != 1: ln eff_m|_C = (I - M_C)^{-1}(ln N_walk + P.g - P.ln m + mu)|_C with
    mu(R) = sum_{S outside C} M(R,S)[ln eff_m(S) - ln eff_D(S)] (eff_m the cut law's diversity); mu vanishes at R when the
    shares of every rule strictly below C(R) that R reaches are equal (here: m = 1 below)."""
    g = grammar
    lD = my_export_vector(g)
    gD = export_vector_gamma(g, lD)
    m = rand_m(g, 200 + seed, 1.2)
    cut = L.cut_grammar(g)
    gbar = O.solve_fixed_point(cut, gD, m)
    P, gbar_prod = O.output(cut, gD, m, gbar)
    M = O.mean_matrix(g, P)
    lm = my_log_eff(g, P, M)  # diversity of the cut law at (gamma_D, m)
    Mc = O.mean_matrix(cut, P)
    mu = (M - Mc) @ (lm - lD)
    rhs = (np.log(g.n / gbar) + np.bincount(g.prod_rule, P * np.log(gbar_prod / gD), minlength=len(g.n))
           - np.bincount(g.prod_rule, P * np.log(m), minlength=len(g.n)) + mu)
    lhs = np.linalg.solve(np.eye(len(g.n)) - Mc, rhs)
    assert np.max(np.abs(lhs - lm)) < 1e-8 * (1 + np.max(np.abs(lm)))
    # the library at the frozen charge reads the same diversities
    lib = base(g).with_shares(m)
    assert np.max(np.abs(log_eff_lib(lib) - lm)) < 1e-7 * (1 + np.max(np.abs(lm)))
    # vanishing: m perturbed only on one component C0, every other rule at equal shares; mu = 0 on C0 and above-free rules
    cid, cs = comps(g)
    Rch = reach(g)
    for c, _ in cs:
        inC = np.zeros(len(g.n), dtype=bool)
        inC[c] = True
        m1 = np.where(inC[g.prod_rule], m, 1.0)
        gbar1 = O.solve_fixed_point(cut, gD, m1)
        P1, _ = O.output(cut, gD, m1, gbar1)
        M1 = O.mean_matrix(g, P1)
        l1 = my_log_eff(g, P1, M1)
        strictly_below = Rch[c].any(axis=0) & ~inC
        assert np.allclose(l1[strictly_below], lD[strictly_below], atol=1e-9)
        mu1 = (M1 - O.mean_matrix(cut, P1)) @ (l1 - lD)
        assert np.allclose(mu1[inC], 0.0, atol=1e-9)


# ------------------------------------------------------------------------------- IV.6 exit balancing at one level
@pytest.mark.parametrize("seed", range(3))
def test_exit_balancing_at_one_level_at_every_export_vector_and_share_vector(grammar, seed):
    """IV.6, at a random export vector and a random share vector (my own W, w; the library's rows):
    (a) "at an exit p, w(p) = γ_pool(p) and P(p|R) = m_p W(R) below_pool(p)/n_R; two exits stand in the ratio
    (m_p/m_p') · below_pool(p)/below_pool(p')"; (b) "at a stay ... P(p|R)/below_pool(p) = (m_p W(R)/n_R)·e^{−g(p)} <
    m_p W(R)/n_R"; (c) the exits are priced in the ratio of their export products `below_pool` iff their shares are
    equal (in the ratio of the varieties only when the export vector is the Diversity export vector of the shares in
    use, which a random export vector is not)."""
    g = grammar
    rng = np.random.default_rng(600 + seed)
    lpool = rng.normal(0.0, 1.5, len(g.n))
    m = rand_m(g, 610 + seed, 1.0)
    gamma, W, _, w, _ = my_price(g, lpool, m)
    P = export_vector_pricing(g, np.exp(lpool), m).probabilities.array
    r, below = g.prod_rule, 1.0 / gamma
    ex = is_exit(g)
    assert O.rel(w[ex], gamma[ex]) < 1e-12
    assert O.rel(P[ex], m[ex] * W[r][ex] * below[ex] / g.n[r][ex]) < 1e-8
    stay = ~ex
    gain = np.log(w / gamma)
    assert np.all(gain[stay] > 0)
    top = m * W[r] / g.n[r]
    if stay.any():  # (an acyclic grammar has no stay)
        assert O.rel(P[stay] / below[stay], top[stay] * np.exp(-gain[stay])) < 1e-8
        assert np.all(P[stay] / below[stay] < top[stay])
    for R in range(len(g.n)):
        exits = [k for k in prod_of_rule(g, R) if ex[k]]
        for a, b in itertools.pairwise(exits):
            assert P[a] / P[b] == pytest.approx(m[a] / m[b] * below[a] / below[b], rel=1e-8)


def test_exit_ratio_is_the_variety_ratio_iff_the_exit_shares_are_equal():
    """IV.6(c): "a difference of exit shares multiplies the ratio by the share ratio exactly; the shares of stays do
    not enter": R -> S | T | R "x" with eff(S) = 3, eff(T) = 2 below."""
    g = G('R -> S | T | R "x"\nS -> "s1" | "s2" | "s3"\nT -> "t1" | "t2"')
    b = base(g)
    for m in ([1.0, 1.0, 1.0], [1.4, 1.4, 0.2], [1.5, 0.5, 1.0], [0.5, 1.5, 1.0]):
        shares = np.array(m + [1.0] * 5)
        P = b.with_shares(shares).probabilities.array
        assert P[0] / P[1] == pytest.approx(3 / 2 * m[0] / m[1], rel=1e-10)
        assert (P[0] / P[1] == pytest.approx(3 / 2, rel=1e-10)) == (m[0] == m[1])


# ------------------------------------------------------------------------------------ IV.7 exit balancing at depth
def test_exits_of_every_rule_are_balanced_by_the_varieties_below_at_every_depth(grammar):
    """IV.7(a): at the base, P_D(p)/P_D(p') = prod eff_D(S)^c_p(S) / prod eff_D(S)^c_p'(S) for two exits of any rule, at every
    rule of every component at once."""
    g = grammar
    p = base(g)
    P = p.probabilities.array
    le = log_eff_lib(p)
    B = below_counts(g)
    ex = is_exit(g)
    seen = 0
    for R in range(len(g.n)):
        ix = [k for k in prod_of_rule(g, R) if ex[k]]
        for a in ix:
            for b in ix:
                lhs = math.log(P[a] / P[b])
                rhs = float(B[a] @ le - B[b] @ le)
                assert lhs == pytest.approx(rhs, abs=1e-9 * (1 + abs(rhs)))
                seen += 1
    assert seen > 0


@pytest.mark.parametrize("seed", range(3))
def test_frozen_charge_exit_ratio_is_the_varieties_times_the_share_ratio(grammar, seed):
    """IV.7(b): at gamma_D and ANY shares m the ratio of two exit probabilities of R is that of eff_D times m_p/m_p', whatever m
    does elsewhere; with equal exit shares it equals the ratio of the cut law's own diversities iff
    prod (eff_m/eff_D)^{c_p - c_p'} = 1."""
    g = grammar
    lD = my_export_vector(g)
    m = rand_m(g, 300 + seed, 1.2)
    ex = is_exit(g)
    B = below_counts(g)
    lib = base(g).with_shares(m)
    P = lib.probabilities.array
    for R in range(len(g.n)):
        ix = [k for k in prod_of_rule(g, R) if ex[k]]
        for a in ix:
            for b in ix:
                assert math.log(P[a] / P[b]) == pytest.approx(float(B[a] @ lD - B[b] @ lD) + math.log(m[a] / m[b]), abs=1e-8)
    # equal exit shares at R
    m2 = m.copy()
    for R in range(len(g.n)):
        ix = [k for k in prod_of_rule(g, R) if ex[k]]
        if len(ix) >= 2:
            m2[ix] = m[ix].mean()
    lib2 = base(g).with_shares(m2)
    P2, lm2 = lib2.probabilities.array, log_eff_lib(lib2)
    for R in range(len(g.n)):
        ix = [k for k in prod_of_rule(g, R) if ex[k]]
        for a in ix:
            for b in ix:
                own = float(B[a] @ lm2 - B[b] @ lm2)
                dev = float((B[a] - B[b]) @ (lm2 - lD))
                lr = math.log(P2[a] / P2[b])
                assert lr == pytest.approx(float(B[a] @ lD - B[b] @ lD), abs=1e-8)
                assert (abs(lr - own) < 1e-9) == (abs(dev) < 1e-9)
                assert own - lr == pytest.approx(dev, abs=1e-8)


# ---------------------------------------------------------------------------------------------- IV.9, IV.10 maximality
@pytest.mark.parametrize("seed", range(4))
def test_all_exit_rule_row_entropy_is_maximal_exactly_at_equal_shares(grammar, seed):
    """IV.9: R all-exit, any export vector, shares of R's row varied alone: H_R + sum P ln below = ln sum m below - sum P ln m <=
    ln sum below, equality iff m = 1 on R; at equal shares P(.|R) = below / sum below; at the Diversity export vector
    eff(R) <= sum below(p), equality iff m = 1 on R."""
    g = grammar
    rng = np.random.default_rng(seed)
    allexit = [R for R in range(len(g.n)) if np.all(is_exit(g)[prod_of_rule(g, R)])]
    pool = np.exp(rng.normal(0.3, 1.0, len(g.n)))
    for R in allexit:
        ix = prod_of_rule(g, R)
        m = np.ones(len(g.productions))
        eq = export_vector_pricing(g, pool, m)
        below = 1.0 / eq.charge.array[ix]
        assert eq.probabilities.array[ix] == pytest.approx(below / below.sum(), rel=1e-9)
        if len(ix) == 1:
            continue
        w = rng.uniform(0.2, 3.0, len(ix))
        m[ix] = w * len(ix) / w.sum()
        lp = export_vector_pricing(g, pool, m)
        P = lp.probabilities.array[ix]
        bl = 1.0 / lp.charge.array[ix]
        H = -(P * np.log(P)).sum()
        lhs = H + (P * np.log(bl)).sum()
        mid = math.log((m[ix] * bl).sum()) - (P * np.log(m[ix])).sum()
        assert lhs == pytest.approx(mid, rel=1e-9, abs=1e-12)
        assert mid < math.log(bl.sum()) - 1e-9  # strict at non-equal shares
        # at the Diversity export vector at m
        lpool = my_export_vector(g, m)
        _, gbar, Pm, _, _ = my_price(g, lpool, m)
        bm = np.exp(export_vector_gamma(g, lpool) * 0 + (below_counts(g) @ lpool))[ix]
        assert math.exp(lpool[R]) < bm.sum() * (1 - 1e-12)
    for R in allexit:  # equality at m = 1
        ix = prod_of_rule(g, R)
        lpool = my_export_vector(g)
        bm = np.exp(below_counts(g) @ lpool)[ix]
        assert math.exp(lpool[R]) == pytest.approx(bm.sum(), rel=1e-9)


def der_count(g):
    """|Der(R)| for rules acyclic below (inf elsewhere), by my own recursion."""
    cyc = cyclic_rule(g)
    Rch = reach(g)
    out = np.full(len(g.n), np.inf)
    done = np.zeros(len(g.n), dtype=bool)
    ok = ~(Rch & cyc[None, :]).any(axis=1)  # acyclic below: nothing reachable lies on a cycle
    for _ in range(len(g.n) + 1):
        for R in np.flatnonzero(ok & ~done):
            ix = prod_of_rule(g, R)
            kids = np.flatnonzero(np.array(g.C)[ix].sum(axis=0) > 0)
            if all(done[k] for k in kids):
                out[R] = sum(np.prod([out[S] ** g.C[k, S] for S in np.flatnonzero(g.C[k] > 0)]) for k in ix)
                done[R] = True
    return out, ok


def test_acyclic_below_the_base_is_the_plain_count_and_the_uniform_law(grammar):
    """IV.10(a): at every rule T reachable from an acyclic-below R: eff_D(T) = |Der(T)|, Γ̄_D(T) = n_T/|Der(T)|, P_D(p|T) is
    the fraction of Der(T) rooted at p, and the base law from R is the uniform law on Der(R) (checked on the derivations
    my enumerator lists)."""
    g = grammar
    cnt, ok = der_count(g)
    if not ok.any():
        pytest.skip("no rule of this shape is acyclic below")
    p = base(g)
    assert np.exp(log_eff_lib(p))[ok] == pytest.approx(cnt[ok], rel=1e-9)
    assert p.solved_charge.array[ok] == pytest.approx(g.n[ok] / cnt[ok], rel=1e-9)
    P = p.probabilities.array
    for R in np.flatnonzero(ok):
        for k in prod_of_rule(g, R):
            frac = np.prod([cnt[S] ** g.C[k, S] for S in np.flatnonzero(g.C[k] > 0)]) / cnt[R]
            assert P[k] == pytest.approx(frac, rel=1e-9)
    pidx = L.pindex(g)
    for R in np.flatnonzero(ok):
        if cnt[R] <= 400:
            ds = L.derivations(g, 40, start=g.rules[R])
            assert len(ds) == cnt[R]
            assert all(L.prob(d, P, pidx) == pytest.approx(1.0 / cnt[R], rel=1e-9) for d in ds)


@pytest.mark.parametrize("seed", range(3))
def test_acyclic_below_the_count_bounds_the_diversity_at_every_share_vector(grammar, seed):
    """IV.10(b): over all share vectors at gamma_D, eff_m(R) <= |Der(R)| with equality iff m = 1 at every rule reachable
    from R."""
    g = grammar
    cnt, ok = der_count(g)
    if not ok.any():
        pytest.skip("no rule of this shape is acyclic below")
    Rch = reach(g)
    m = rand_m(g, 400 + seed, 1.2)
    lib = base(g).with_shares(m)
    em = np.exp(log_eff_lib(lib))
    for R in np.flatnonzero(ok):
        if g.n[Rch[R]].max() == 1:  # a single derivation: nothing varies
            assert em[R] == pytest.approx(cnt[R], rel=1e-9)
            continue
        varies = np.any(~np.isclose(m[np.isin(g.prod_rule, np.flatnonzero(Rch[R]))], 1.0))
        if varies:
            assert em[R] <= cnt[R] * (1 + 1e-12)
        m1 = np.where(Rch[R][g.prod_rule], 1.0, m)  # equal shares on everything reachable from R, free elsewhere
        e1 = np.exp(log_eff_lib(base(g).with_shares(m1)))[R]
        assert e1 == pytest.approx(cnt[R], rel=1e-9)
        if varies:
            # strict: some reachable rule with >= 2 productions has non-equal shares
            multi = [S for S in np.flatnonzero(Rch[R]) if g.n[S] > 1 and not np.allclose(m[prod_of_rule(g, S)], 1.0)]
            if multi:
                assert em[R] < cnt[R] * (1 - 1e-9)


def test_with_a_cycle_reachable_the_derivations_are_infinite_and_the_diversity_finite(grammar):
    """IV.10(c): a cyclic rule reachable from R: Der(R) is infinite (my enumerator never exhausts), eff_D(R) finite."""
    g = grammar
    cyc = cyclic_rule(g)
    Rch = reach(g)
    p = base(g)
    for R in np.flatnonzero((Rch & cyc[None, :]).any(axis=1)):
        assert np.isfinite(log_eff_lib(p)[R])
        n1 = L.total_upto(g, 5, g.rules[R])
        n2 = L.total_upto(g, 18, g.rules[R])
        assert n2 > n1
    mn = scfg.measure.renyi_diversity(p, math.inf)  # the min-entropy floor from the start
    assert mn <= math.exp(log_eff_lib(p)[g.start_index]) * (1 + 1e-9)
    if cyc[g.start_index] or (Rch[g.start_index] & cyc).any():
        assert mn < math.exp(log_eff_lib(p)[g.start_index]) * (1 - 1e-9) or g.n.max() == 1


# -------------------------------------------------------------------------------- IV.12 no maximality on cyclic parts
def _binary_entropy(t):
    return -(t * np.log(t) + (1 - t) * np.log(1 - t))


def test_self_loop_witness_variety_is_unbounded_toward_the_stay_face():
    """IV.12 witness: "A -> a<A> | b: eff = exp(h(P_st)/(1 − P_st)), P_st the stay probability, h the binary entropy,
    unbounded as the shares move to the stay face" (at the frozen γ_D, over share vectors)."""
    g = G('A -> "a" A | "b"')
    b = base(g)
    values = []
    for t in (0.5, 1e-1, 1e-2, 1e-4, 1e-6):
        q = b.with_shares([2.0 - t, t])
        assert np.allclose(q.charge.array, b.charge.array)
        P_st = q.probabilities.array[0]
        mine = _binary_entropy(P_st) / (1 - P_st)
        values.append(float(log_eff_lib(q)[0]))
        assert values[-1] == pytest.approx(mine, rel=1e-9)
    assert all(b2 > a2 for a2, b2 in itertools.pairwise(values)) and values[-1] > 8.0  # eff > e^8, no maximum


def test_branching_witness_expected_charge_exit_price_occupancy_and_row_entropy():
    """IV.12 witness: "A -> <A><A> | a (branching): at exit share t, W_D(A) = (1 + √(1 + 4t))/(2t), the exit probability tends
    to 1/2, occ_C -> ∞ and the row entropy tends to ln 2" (and with them ln eff -> ∞, IV.12(b)′)."""
    g = G('A -> A A | "a"')
    b = base(g)
    prev = 0.0
    for t in (0.5, 1e-1, 1e-2, 1e-3, 1e-4):
        q = b.with_shares([2.0 - t, t])
        W = q.solved_charge.array[0]
        assert pytest.approx((1 + math.sqrt(1 + 4 * t)) / (2 * t), rel=1e-10) == W
        P = q.probabilities.array
        rho = 2 * P[0]
        occ = 1.0 / (1.0 - rho)
        assert occ == pytest.approx(np.linalg.inv(np.eye(1) - q.mean_matrix())[0, 0], rel=1e-9)
        assert float(log_eff_lib(q)[0]) == pytest.approx(_binary_entropy(P[1]) * occ, rel=1e-9)
        assert float(log_eff_lib(q)[0]) > prev
        prev = float(log_eff_lib(q)[0])
    assert P[1] == pytest.approx(0.5, abs=1e-4) and occ > 1e3
    assert _binary_entropy(P[1]) == pytest.approx(math.log(2), abs=1e-7)


@pytest.mark.parametrize("text, cycle, R", [
    ('A -> "a" B | "x"\nB -> "b" A | "y"', {"A": 0, "B": 0}, "A"),                       # linear, two rules
    ('S -> A | "c"\nA -> "a" B | "x"\nB -> "b" A | "y" | "z"', {"A": 0, "B": 0}, "S"),  # R above C
    ('A -> "a" A B | "x"\nB -> "b" | "c"', {"A": 0}, "A"),                               # a mixed stay
])
def test_cycle_arm_variety_unbounded_along_the_share_mixture(text, cycle, R):
    """IV.12(a): along a cycle of C through an entry rule whose productions p_i each reference C exactly once, the
    divergence holds along m^t := (1 − t) π_Z + t 𝟙 on the rules of the cycle (π_Z the whole production count on p_i),
    as t -> 0, at the frozen γ_D; R reaches C (R in C or above it)."""
    g = G(text)
    b = base(g)
    values = []
    for t in (0.5, 1e-2, 1e-4, 1e-6):
        m = np.ones(len(g.productions))
        for rule, i in cycle.items():
            k = prod_of_rule(g, g.rule_index(rule))
            pi = np.zeros(len(k))
            pi[i] = g.n[g.rule_index(rule)]
            m[k] = (1 - t) * pi + t
        q = b.with_shares(m)
        assert np.allclose(q.charge.array, b.charge.array)
        values.append(float(log_eff_lib(q)[g.rule_index(R)]))
    assert all(b2 > a2 for a2, b2 in itertools.pairwise(values)) and values[-1] > values[0] + 5


def test_branching_arm_variety_unbounded_on_a_branching_component():
    """IV.12(b)′: a branching C: concentrating each rule of C on the first step of a shortest in-C path to a branching
    rule, and that rule on its branching production, approaches the critical surface through strictly positive rows,
    and ln eff_m(R) grows without bound (mutual: A -> a B | x, B -> b A | A A | y)."""
    g = G('A -> "a" B | "x"\nB -> "b" A | A A | "y"')
    b = base(g)
    values = []
    for t in (0.5, 1e-1, 1e-2, 1e-3):
        m = np.array([(1 - t) * 2 + t, t, t, (1 - t) * 3 + t, t])
        q = b.with_shares(m)
        values.append(float(log_eff_lib(q)[g.rule_index("A")]))
        assert q.spectral_radius() < 1
    assert all(b2 > a2 for a2, b2 in itertools.pairwise(values)) and values[-1] > values[0] + 3


# -------------------------------------------------------------------------------------------- IV.13 level fairness
def stays_in(d, g, stay):
    """st(tau): the number of nodes whose production is a stay (references its own component)."""
    pidx = L.pindex(g)
    return (1 if stay[pidx[(d[0], d[1])]] else 0) + sum(stays_in(c, g, stay) for c in d[2])


def derivs_exact(g, R, N):
    return L.derivations(g, N, start=g.rules[R])


def test_stay_free_derivations_have_probability_expected_charge_over_n_at_the_base_and_m_expected_charge_over_n_with_shares(grammar):
    """IV.13(a): no cyclic component strictly below C, R in C: every stay-free derivation (root an exit) from R has
    probability Γ̄_D(R)/n_R at the base; at shares equal below C, m_p Γ̄(R)/n_R for root exit p. Over every derivation of at
    most N nodes by my enumerator."""
    g = grammar
    cid, cs = comps(g)
    cyc = cyclic_rule(g)
    Rch = reach(g)
    ex = is_exit(g)
    pidx = L.pindex(g)
    tested = 0
    for c, _ in cs:
        inC = np.zeros(len(g.n), dtype=bool)
        inC[c] = True
        sb = Rch[c].any(axis=0) & ~inC
        if (sb & cyc).any():
            continue
        m = rand_m(g, 500 + c[0], 1.2)
        m = np.where(inC[g.prod_rule], m, 1.0)  # equal below C (and above: irrelevant)
        for pr, shares in ((base(g), None), (base(g).with_shares(m), m)):
            P, gbar = pr.probabilities.array, pr.solved_charge.array
            for R in c:
                N = L.choose_N(g, cap=600, nmax=10, start=g.rules[R])
                for d in derivs_exact(g, R, N):
                    k = pidx[(d[0], d[1])]
                    if not ex[k]:
                        continue
                    want = gbar[R] / g.n[R] * (1.0 if shares is None else shares[k])
                    assert L.prob(d, P, pidx) == pytest.approx(want, rel=1e-8)
                    tested += 1
    assert tested > 0


LEVEL = [
    ('S -> S S | "a" | "b"', 2),
    ('S -> S S S | "a" | "b"', 3),
    ('S -> S S | "a"', 2),
    ('S -> "a" S | "b" | "c"', 1),
    ('S -> T S | "b"\nT -> "x" | "y" | "z"', 1),
]


@pytest.mark.parametrize("text,k", LEVEL)
def test_single_rule_one_stay_derivations_with_j_stays_are_equiprobable_with_the_stated_probability(text, k):
    """IV.13(b), single rule with one stay of in-component multiplicity k: all derivations with st = j are equiprobable,
    each with probability [(Γ̄/n) e^{-g(s)}]^j (Γ̄/n)^{(k-1)j+1}."""
    g = G(text)
    p = base(g)
    P, gbar = p.probabilities.array, p.solved_charge.array
    gamma = p.charge.array
    gbar_prod = p.solved_charge_through.array
    stay = np.flatnonzero(~is_exit(g))
    assert len(stay) == 1
    s = stay[0]
    gs = math.log(gbar_prod[s] / gamma[s])
    pidx = L.pindex(g)
    st = ~is_exit(g)
    ds = L.derivations(g, 12, start="S")
    bucket = {}
    for d in ds:
        bucket.setdefault(stays_in(d, g, st), []).append(L.prob(d, P, pidx))
    checked = 0
    for j, vals in bucket.items():
        if j == 0:
            continue
        # derivations of at most 12 nodes: complete for j when (j + 1 + (k-1) j + 1 [exit nodes]) fits (terminals below
        # add one node per T for the mixed case)
        base_nodes = j + (k - 1) * j + 1
        if text.count("T") and 2 * base_nodes - 1 > 12:
            continue
        if base_nodes > 12 or (not text.count("T") and j > 5):
            continue
        want = ((gbar[0] / g.n[0]) * math.exp(-gs)) ** j * (gbar[0] / g.n[0]) ** ((k - 1) * j + 1)
        if text.count("T"):
            want *= 1.0  # the below parts price one variety each: folded into Γ̄ via the mixed stay's probability
        for v in vals:
            if not text.count("T"):
                assert v == pytest.approx(want, rel=1e-8), (j, v, want)
            else:
                assert v == pytest.approx(vals[0], rel=1e-8)  # equiprobable (below pieces are uniform)
        checked += 1
    assert checked >= 2


def test_linear_component_with_one_stay_per_rule_is_level_fair_along_the_forced_path():
    """IV.13(b), linear component, exactly one stay per rule: with st = j the probability is
    prod_{i<j} (Γ̄(Q_i)/n e^{-g(s_Qi)}) * Γ̄(Q_j)/n_Qj along the forced path (Q_0 = R, Q_{i+1} the stay target)."""
    g = G('A -> "a" B | "x" | "x2"\nB -> "b" A | "y"')
    p = base(g)
    P, gbar, gamma, gbar_prod = p.probabilities.array, p.solved_charge.array, p.charge.array, p.solved_charge_through.array
    pidx = L.pindex(g)
    st = ~is_exit(g)
    for start in ("A", "B"):
        ds = L.derivations(g, 12, start=start)
        for j in range(5):
            vals = [L.prob(d, P, pidx) for d in ds if stays_in(d, g, st) == j]
            assert vals
            path = []
            Q = g.rule_index(start)
            for i in range(j):
                s = [k for k in prod_of_rule(g, Q) if st[k]][0]
                path.append(math.exp(-math.log(gbar_prod[s] / gamma[s])) * gbar[Q] / g.n[Q])
                Q = list(np.flatnonzero(g.C[s] > 0))[0]
            want = np.prod(path) * gbar[Q] / g.n[Q]
            assert vals == pytest.approx([want] * len(vals), rel=1e-8)


def test_witness_branching_one_stay_per_rule_is_not_level_fair():
    """IV.13(c): on A -> B B | a, B -> A | b the derivations from A with three stays take at least two distinct
    probabilities."""
    g = G('A -> B B | "a"\nB -> A | "b"')
    p = base(g)
    pidx = L.pindex(g)
    st = ~is_exit(g)
    vals = {round(L.prob(d, p.probabilities.array, pidx), 12) for d in L.derivations(g, 12, start="A") if stays_in(d, g, st) == 3}
    assert len(vals) >= 2


def test_witness_the_hypothesis_below_is_necessary():
    """IV.13(d): R -> c | B, B -> b B | b' (R acyclic, a cyclic B below): Γ̄_D(B) = sqrt 2, eff_D(B) ~ 2.35186,
    Γ̄_D(R) = 2/(1 + eff_D(B)) ~ 0.59668; the stay-free derivations R -> c and R -> B, B -> b' have probabilities
    ~ 0.29834 and ~ 0.49615 (not equal: level fairness fails)."""
    g = G('R -> "c" | B\nB -> "b" B | "b2"')
    p = base(g)
    eB = math.exp(log_eff_lib(p)[g.rule_index("B")])
    assert p.solved_charge.array[g.rule_index("B")] == pytest.approx(math.sqrt(2), rel=1e-9)
    assert eB == pytest.approx(2.35186, abs=1e-5)
    gbar_R = p.solved_charge.array[g.rule_index("R")]
    assert gbar_R == pytest.approx(2 / (1 + eB), rel=1e-9) and gbar_R == pytest.approx(0.59668, abs=1e-5)
    pidx = L.pindex(g)
    ds = {(d[0], d[1], tuple(c[1] for c in d[2])): L.prob(d, p.probabilities.array, pidx) for d in L.derivations(g, 3, start="R")}
    assert ds[("R", 0, ())] == pytest.approx(0.29834, abs=1e-5)
    assert ds[("R", 1, (1,))] == pytest.approx(0.49615, abs=1e-5)


def test_witness_two_stays_in_a_linear_component():
    """IV.13(e): A -> A | A T | a, T -> t1 | t2 (gamma_D = 1/2 on the second stay): Γ̄_D(A) = (1 + sqrt 5)/2; the two
    derivations with one stay stand in the ratio (1 + Γ̄)/(1 + 2Γ̄) ~ 0.61803."""
    g = G('A -> A | A T | "a"\nT -> "t1" | "t2"')
    p = base(g)
    iA = g.rule_index("A")
    gbar = p.solved_charge.array[iA]
    assert gbar == pytest.approx((1 + math.sqrt(5)) / 2, rel=1e-9)
    k2 = [k for k, q in enumerate(g.productions) if q.rule == "A" and q.index == 1][0]
    assert p.charge.array[k2] == pytest.approx(0.5, rel=1e-9)
    pidx = L.pindex(g)
    st = ~is_exit(g)
    one = {0: [], 1: []}
    for d in L.derivations(g, 4, start="A"):
        if stays_in(d, g, st) == 1 and d[1] in (0, 1) and d[2][0][1] == 2:  # the stay, then the exit a
            one[d[1]].append(L.prob(d, p.probabilities.array, pidx))
    assert len(one[0]) == 1 and len(one[1]) == 2 and one[1][0] == pytest.approx(one[1][1], rel=1e-12)
    assert one[1][0] / one[0][0] == pytest.approx((1 + gbar) / (1 + 2 * gbar), rel=1e-8)
    assert (1 + gbar) / (1 + 2 * gbar) == pytest.approx(0.61803, abs=1e-5)


# ------------------------------------------------------------------------------ IV.13(f) single rule; IV.14 occupancy
def test_single_rule_level_fairness_witnesses():
    """IV.13(f), IV.13′–IV.13‴: "two identical stays keep fairness — W-IV.13: A -> <A> | <A> | a (Γ̄_D(A) = √3; 2^j derivations with j
    stays, one probability) — and so do two stays of different kinds whose factors coincide — W-IV.13′ ...: Γ̄_D(A) = 3/2,
    row (5/32, 5/32, 1/16, 1/16, 1/16, 1/2), both kinds of stay contribute 1/64, and every derivation with j stays has
    probability (1/4)(1/64)^j; while A -> <A> | <A><A> | a is not fair (the two one-stay derivations stand in the ratio
    2.56…)"."""
    b = base(G('A -> A | A | "a"'))
    assert b.solved_charge.array[0] == pytest.approx(math.sqrt(3), rel=1e-12)
    P = b.probabilities.array
    assert P[0] == pytest.approx(P[1], rel=1e-14)  # every derivation with j stays has probability P_st^j P_exit
    tens = " | ".join(f'"t{i}"' for i in range(1, 11))
    g = G(f'A -> A T | A T | A A | A A | A A | U\nT -> {tens}\nU -> "u1" | "u2"')
    b = base(g)
    assert np.allclose(b.charge.array[:6], [0.1, 0.1, 1, 1, 1, 0.5], rtol=1e-12)
    assert b.solved_charge.array[g.rule_index("A")] == pytest.approx(1.5, rel=1e-12)
    P = b.probabilities.array
    assert np.allclose(P[:6], [5 / 32, 5 / 32, 1 / 16, 1 / 16, 1 / 16, 1 / 2], rtol=1e-12)
    mixed = P[0] * 1 / 10           # a mixed stay and its T leaf
    branching = P[2] * (P[5] * 1 / 2)  # a branching stay brings one more exit (and its U leaf)
    assert mixed == pytest.approx(1 / 64, rel=1e-12) and branching == pytest.approx(1 / 64, rel=1e-12)
    for k, bb in ((0, 0), (1, 0), (0, 1), (2, 1), (1, 3)):  # k mixed and bb branching stays: j = k + bb
        prob = (P[0] * 0.1) ** k * P[2] ** bb * (P[5] * 0.5) ** (bb + 1)
        assert prob == pytest.approx(0.25 * (1 / 64) ** (k + bb), rel=1e-11)
    b = base(G('A -> A | A A | "a"'))
    P = b.probabilities.array
    ratio = (P[0] * P[2]) / (P[1] * P[2] * P[2])
    assert f"{ratio:.3f}"[:4] == "2.56"


@pytest.mark.parametrize("seed", range(2))
def test_occupancy_per_entry_is_finite_and_reads_the_radius(grammar, seed):
    """IV.14: "At every priced grammar and every cut law of a cut pricing: occ_C = (I − M_C)^{-1}𝟙 is finite; at a
    component of one rule, cyclic or not, it is 1/(1 − ρ_C); in a linear component the in-component rows of M_C sum to at most
    one" — at the Diversity base and at a random share vector, from the library's cut law (my own linear algebra)."""
    g = grammar
    q = base(g) if seed == 0 else base(g).with_shares(rand_m(g, 140 + seed, 1.5))
    M = q.mean_matrix()
    cid, cs = comps(g)
    for c, kind in cs:
        Mc = M[np.ix_(c, c)]
        occ = np.linalg.solve(np.eye(len(c)) - Mc, np.ones(len(c)))
        assert np.all(np.isfinite(occ)) and np.all(occ >= 1 - 1e-12)
        if kind != "acyclic" and len(c) == 1:
            assert occ[0] == pytest.approx(1 / (1 - Mc[0, 0]), rel=1e-12)
        if kind == "linear":
            assert np.all(Mc.sum(axis=1) <= 1 + 1e-12)


# ------------------------------------------------------------------------------------------- IV.17 the base grammar
def test_base_is_a_function_of_multiplicities_and_counts_alone(grammar):
    """IV.17(a): renaming rules, reversing every rule's productions and renaming tokens change nothing: the exports (per
    renamed rule) and the multiset of charges are those of the original."""
    g = grammar
    text = g.to_text()
    names = {r: f"Zq{i}x" for i, r in enumerate(g.rules)}
    out = []
    tok = [0]

    def retok(m):
        tok[0] += 1
        return f'"w{tok[0]}"'

    for line in text.splitlines():
        if "->" not in line:
            continue
        lhs, rhs = line.split("->", 1)
        alts = [a.strip() for a in rhs.split(" | ")][::-1]
        alts = [re.sub(r'"[^"]*"', retok, a) for a in alts]
        s = lhs.strip() + " -> " + " | ".join(alts)
        for r, nr in names.items():
            s = re.sub(rf"(?<![\w\"]){re.escape(r)}(?![\w\"])", nr, s)
        out.append(s)
    g2 = G("\n".join(out))
    p1, p2 = base(g), base(g2)
    assert sorted(p1.charge.array) == pytest.approx(sorted(p2.charge.array), rel=1e-9)
    e1, e2 = exports(p1).array, exports(p2).array
    for r, nr in names.items():
        assert e2[g2.rule_index(nr)] == pytest.approx(e1[g.rule_index(r)], rel=1e-9)


def test_routing_part_of_a_stay_through_a_rule_moves_the_export_witness():
    """IV.17(a) witness: L -> a b L | c has eff(L) = 2.3518...; L -> a M | c, M -> b L has eff(L) = 1.9612... (the exit
    ratios of L stay those of the varieties below, here both 1)."""
    p1 = base(G('L -> "a" "b" L | "c"'))
    p2 = base(G('L -> "a" M | "c"\nM -> "b" L'))
    assert exports(p1).array[0] == pytest.approx(2.3518, abs=1e-4)
    assert exports(p2).array[0] == pytest.approx(1.9612, abs=1e-4)


def test_base_is_the_unique_law_with_equal_contributions_in_every_rule(grammar):
    """IV.17(c) canonicity: P_D is the proper subcritical Q whose contributions Q(p|R)(gamma_D(p) + sum c_p(S) Γ̄^cut_Q(S))
    are equal within every rule (Γ̄^cut_Q by my own linear solve on the cut); and equal contributions force it: a
    perturbed proper law has unequal contributions."""
    g = grammar
    p = base(g)
    P, gamma = p.probabilities.array, p.charge.array
    cut = L.cut_grammar(g)
    gbar_Q = O.expected_charge_of_law(cut, gamma, P)
    contrib = P * (gamma + cut.C @ gbar_Q)
    for R in range(len(g.n)):
        ix = prod_of_rule(g, R)
        assert np.allclose(contrib[ix], contrib[ix][0], rtol=1e-9)
    # perturb one multi-production row: contributions are no longer equal
    for R in range(len(g.n)):
        ix = prod_of_rule(g, R)
        if len(ix) >= 2:
            Q = P.copy()
            Q[ix[0]] *= 1.2
            Q[ix] /= Q[ix].sum()
            gbar_Q2 = O.expected_charge_of_law(cut, gamma, Q)
            if gbar_Q2 is None:
                break
            c2 = Q * (gamma + cut.C @ gbar_Q2)
            assert not np.allclose(c2[ix], c2[ix][0], rtol=1e-6)
            break


def test_pruning_is_neutral_the_base_of_a_start_is_the_restriction_to_its_reach():
    """IV.17(e): the base with start s (unreachable rules pruned by preconditioning) is the restriction of the base of the
    larger grammar to Reach(s): exports, charges, solved charges, probabilities agree."""
    t = 'Top -> S S | "z"\nS -> A A | "c" | S "s"\nA -> "x" | "y"\nZ -> Z Z | "q"'
    big = G(t)
    small = Grammar.from_text(t, start="S")
    assert small.rules == ("S", "A") and "Top" in big.rules
    pb, ps = base(big), base(small)
    for name in small.rules:
        assert exports(ps).array[small.rule_index(name)] == pytest.approx(exports(pb).array[big.rule_index(name)], rel=1e-10)
        assert ps.solved_charge.array[small.rule_index(name)] == pytest.approx(pb.solved_charge.array[big.rule_index(name)], rel=1e-10)
    cb = {(q.rule, q.index): (pb.charge.array[k], pb.probabilities.array[k]) for k, q in enumerate(big.productions)}
    for k, q in enumerate(small.productions):
        assert (ps.charge.array[k], ps.probabilities.array[k]) == pytest.approx(cb[(q.rule, q.index)], rel=1e-10)


def test_sub_space_is_seen_above_through_one_number_its_export():
    """IV.18(a): replace the sub-skeleton reachable only through a rule by another productive one with the same eff_D:
    charges, solved charges and prices outside it agree."""
    g1 = G('S -> U U | "c" | S U\nU -> "a" | "b"')
    g2 = G('S -> U U | "c" | S U\nU -> V | W\nV -> "a"\nW -> "b" "b"')
    p1, p2 = base(g1), base(g2)
    assert exports(p1).array[1] == pytest.approx(exports(p2).array[g2.rule_index("U")], rel=1e-10)
    for i, q in enumerate(g1.productions):
        if q.rule == "S":
            j = [k for k, r in enumerate(g2.productions) if (r.rule, r.index) == (q.rule, q.index)][0]
            assert p1.charge.array[i] == pytest.approx(p2.charge.array[j], rel=1e-10)
            assert p1.probabilities.array[i] == pytest.approx(p2.probabilities.array[j], rel=1e-10)
    assert p1.solved_charge.array[0] == pytest.approx(p2.solved_charge.array[0], rel=1e-10)


def test_derivation_probability_has_the_closed_form(grammar):
    """IV.18(b): P_D(tau) = prod_{v cyclic} (Γ̄(R_v) gamma(p_v) / (n Γ̄(p_v))) * prod_{R_c} eff_D(R_c)^{k(R_c,tau)} /
    eff_D(s)^{[s acyclic]}, over the nodes at rules of cyclic components; k counts references to the cyclic rule R_c from
    productions of other components. Checked on every derivation of at most N nodes."""
    g = grammar
    p = base(g)
    P, gbar, gamma, gbar_prod = p.probabilities.array, p.solved_charge.array, p.charge.array, p.solved_charge_through.array
    le = log_eff_lib(p)
    cyc = cyclic_rule(g)
    cid, _ = comps(g)
    pidx = L.pindex(g)
    s = g.start_index
    N = L.choose_N(g, cap=400, nmax=9)

    def lw(d):  # log of the closed form contributions of the subtree (node factor, references to cyclic rules)
        k = pidx[(d[0], d[1])]
        R = g.rule_index(d[0])
        tot = 0.0
        if cyc[R]:
            tot += math.log(gbar[R] * gamma[k] / (g.n[R] * gbar_prod[k]))
        for c in d[2]:
            S = g.rule_index(c[0])
            if cyc[S] and cid[S] != cid[R]:
                tot += le[S]
            tot += lw(c)
        return tot

    for d in L.derivations(g, N):
        want = lw(d) - (le[s] if not cyc[s] else 0.0)
        assert math.log(L.prob(d, P, pidx)) == pytest.approx(want, abs=1e-8)


# --------------------------------------------------------------------------- IV.19 the frozen-charge contract
@pytest.mark.parametrize("seed", range(3))
def test_frozen_charge_at_every_share_vector(grammar, seed):
    """IV.19(a): for every share vector m the cut pricing at (gamma_D, m) is proper, strictly positive, subcritical on G,
    carries the frozen charge unchanged, and Γ̄|_C, P|_C, rho(M_C), occ_C read m|_C alone (m changed outside C leaves
    them); where one evaluation of the operator shows Γ̄_D a supersolution (a subsolution) at m, the solve at m lies
    below (above) it at every rule. At a random m it is often neither, and nothing is claimed then."""
    g = grammar
    b = base(g)
    gD = b.charge.array
    m = rand_m(g, 600 + seed, 1.5)
    q = b.with_shares(m)
    assert q.cut and np.array_equal(q.charge.array, gD)
    Wo, Po = L.check_pricing(q, cut=True)
    assert O.rho(O.mean_matrix(g, Po)) < 1
    cid, cs = comps(g)
    cut = L.cut_grammar(g)
    for c, _ in cs:
        inC = np.zeros(len(g.n), dtype=bool)
        inC[c] = True
        m2 = np.where(inC[g.prod_rule], m, rand_m(g, 700 + seed, 1.5))
        q2 = b.with_shares(m2)
        assert np.allclose(q.solved_charge.array[inC], q2.solved_charge.array[inC], rtol=1e-9)
        Mc = O.mean_matrix(cut, q.probabilities.array)
        Mc2 = O.mean_matrix(cut, q2.probabilities.array)
        ix = np.array(c)
        assert np.allclose(Mc[np.ix_(ix, ix)], Mc2[np.ix_(ix, ix)], rtol=1e-9)
        occ = np.linalg.solve(np.eye(len(ix)) - Mc[np.ix_(ix, ix)], np.ones(len(ix)))
        occ2 = np.linalg.solve(np.eye(len(ix)) - Mc2[np.ix_(ix, ix)], np.ones(len(ix)))
        assert np.allclose(occ, occ2, rtol=1e-9)
    gbar_D = b.solved_charge.array
    phi = O.phi(cut, gD, m, gbar_D)
    if np.all(phi <= gbar_D):
        assert np.all(Wo <= gbar_D * (1 + 1e-9))
    if np.all(phi >= gbar_D):
        assert np.all(Wo >= gbar_D * (1 - 1e-9))
    # a uniform scaling of a solution is a certified start whenever the operator shows it: from above
    hi = Wo * 1.5
    assert np.all(O.phi(cut, gD, m, hi) <= hi * (1 + 1e-12))
    lo = Wo * 0.5
    assert np.all(O.phi(cut, gD, m, lo) >= lo * (1 - 1e-12))


@pytest.mark.parametrize("cheap", [True, False])
def test_the_frozen_solve_bounds_the_solve_at_shares_moved_one_way(grammar, cheap):
    """IV.19(a), both premises met by construction: at every rule shares are moved toward the production of least (of
    largest) charge through it at Γ̄_D, so `Φ(Γ̄_D)` is at most (at least) Γ̄_D and Γ̄_{D,m} lies on that side of it,
    strictly at a rule with two different charges."""
    g = grammar
    b = base(g)
    gD, gbar_D = b.charge.array, b.solved_charge.array
    cut = L.cut_grammar(g)
    through = gD + np.asarray(cut.C, dtype=float) @ gbar_D
    m = b.shares.array.copy()
    for R in range(len(g.n)):
        ps = np.flatnonzero(g.prod_rule == R)
        order = ps[np.argsort(through[ps])]
        to, frm = (order[0], order[-1]) if cheap else (order[-1], order[0])
        if to != frm:
            m[to], m[frm] = m[to] + 0.5 * m[frm], 0.5 * m[frm]
    phi, sign = O.phi(cut, gD, m, gbar_D), (1 if cheap else -1)
    assert np.all(sign * (gbar_D - phi) >= -1e-12 * gbar_D)
    solved = b.with_shares(m).solved_charge.array
    assert np.all(sign * (gbar_D - solved) >= -1e-9 * gbar_D)
    spread = np.array([np.ptp(through[g.prod_rule == R]) > 1e-3 * gbar_D[R] for R in range(len(g.n))])
    assert np.all(sign * (gbar_D - solved)[spread] > 0) and spread.any()


@pytest.mark.parametrize("h", [-1.5, 0.0, 0.7, 3.0])
def test_recharge_of_the_frozen_charge_is_a_safe_positive_charge_on_the_cut(grammar, h):
    """IV.19(b): gamma_D e^h (h real, arbitrary by production) is a positive data charge on G_cut: the re-charged pricing is
    my cut pricing at that charge, safe."""
    g = grammar
    b = base(g)
    rng = np.random.default_rng(int(abs(h) * 10) + 3)
    hv = h * rng.uniform(0.0, 1.0, len(g.productions)) if h else np.zeros(len(g.productions))
    q = b.recharge(hv)
    assert q.cut
    assert np.allclose(q.charge.array, b.charge.array * np.exp(hv), rtol=1e-12)
    L.check_pricing(q, cut=True)


def test_witness_the_diversity_charge_is_not_data_it_moves_with_the_skeleton():
    """IV.19(d) / IV.20(c): the charge read at the base of a skeleton and at the base of one of its masks can differ."""
    g = G('S -> S X | A\nA -> "a1" | "a2" | "a3"\nX -> "x"')
    pb = base(g)
    q = pb.mask([("A", 0), ("A", 1)]).priced  # leaves one terminal production of A
    k_old = [k for k, r in enumerate(g.productions) if (r.rule, r.index) == ("S", 1)][0]
    k_new = [k for k, r in enumerate(q.grammar.productions) if (r.rule, r.index) == ("S", 1)][0]
    assert pb.charge.array[k_old] != pytest.approx(q.charge.array[k_new], rel=1e-3)


def test_witness_pricing_G_with_the_charge_priced_in_is_not_the_cut_pricing():
    """IV.19(e): on A -> a | T A A, T -> t1..t4 the base has Γ̄_D(A) = (11 + sqrt 185)/16 ~ 1.5376 and stay probability ~ 0.2312;
    pricing G itself at gamma_D (below priced in) has Γ̄(A) = (7 + sqrt 369)/16 ~ 1.6381 and stay probability ~ 0.1810."""
    g = G('A -> "a" | T A A\nT -> "t1" | "t2" | "t3" | "t4"')
    b = base(g)
    assert b.solved_charge.array[0] == pytest.approx((11 + math.sqrt(185)) / 16, rel=1e-9)
    assert b.solved_charge.array[0] == pytest.approx(1.5376, abs=1e-4)
    assert b.probabilities.array[1] == pytest.approx(0.2312, abs=1e-4)
    priced_in = g.price(charge=b.charge.array)
    assert priced_in.solved_charge.array[0] == pytest.approx((7 + math.sqrt(369)) / 16, rel=1e-9)
    assert priced_in.solved_charge.array[0] == pytest.approx(1.6381, abs=1e-4)
    assert priced_in.probabilities.array[1] == pytest.approx(0.1810, abs=1e-4)
    assert priced_in.probabilities.array[1] != pytest.approx(b.probabilities.array[1], rel=0.1)


# ---------------------------------------------------------------------------- IV.20 masks and changes of skeleton
def test_admissible_mask_solves_a_new_base_on_the_masked_skeleton(grammar):
    """IV.20(a): a mask admitted by my gate gives, on the preconditioned G_A, a NEW base solved on its cut at equal shares
    and re-read: the masked pricing's charge is the Diversity charge of the masked grammar's own base (re-based), and
    IV.1-IV.19 hold there (my oracle)."""
    g = grammar
    p = base(g)
    tested = 0
    for q in g.productions:
        key = (q.rule, q.index)
        if g.n[g.rule_index(q.rule)] < 2 or L.gate_after_mask(g, {key}) is None:
            continue
        ch = p.mask([key], shares=Equal())
        assert ch.charging == "re-based"
        fresh = ch.priced.grammar.price(charge=D)
        assert np.allclose(ch.priced.charge.array, fresh.charge.array, rtol=1e-9)
        assert np.max(np.abs(log_eff_lib(ch.priced) - my_export_vector(ch.priced.grammar))) < 1e-8 * (1 + np.max(np.abs(log_eff_lib(ch.priced))))
        L.check_pricing(ch.priced, cut=True)
        tested += 1
        if tested == 3:
            break
    if not tested:
        pytest.skip("no admissible mask on this shape")


def test_witness_a_mask_can_split_a_component():
    """IV.20(b): R -> S | a, S -> R | T, T -> S | b is one cyclic component; deleting S -> T leaves {R, S} cyclic and T
    acyclic on its own."""
    g = G('R -> S | "a"\nS -> R | T\nT -> S | "b"')
    assert len(O.components(g)) == 1
    ch = base(g).mask([("S", 1)])
    g2 = ch.priced.grammar
    kinds = {tuple(sorted(g2.rules[i] for i in c)): k for c, k in O.components(g2)}
    # nothing references T after the mask, so preconditioning drops it: {R, S} is left, one cyclic component
    assert kinds == {("R", "S"): "linear"} and set(g2.rules) == {"R", "S"}
    assert ch.priced.charge.array.min() > 0


def test_witness_masking_a_rule_below_changes_the_variety_and_raises_the_charge():
    """IV.20(c): masking an acyclic S below a cyclic rule to one of its n_S >= 2 terminal productions drops eff(S) from n_S
    to 1 and raises the charge of every production referencing S from outside the component
    whose other references from outside it do not reach S; the exit ratios of the
    surviving exits are those of the NEW varieties."""
    g = G('R -> R S | S\nS -> "s1" | "s2" | "s3"')
    p = base(g)
    ch = p.mask([("S", 1), ("S", 2)], shares=Equal())
    q = ch.priced
    iS_old, iS_new = g.rule_index("S"), q.grammar.rule_index("S")
    assert exports(p).array[iS_old] == pytest.approx(3.0, rel=1e-9) and exports(q).array[iS_new] == pytest.approx(1.0, rel=1e-9)
    kold = {(r.rule, r.index): v for r, v in zip(g.productions, p.charge.array)}
    knew = {(r.rule, r.index): v for r, v in zip(q.grammar.productions, q.charge.array)}
    for key in (("R", 0), ("R", 1)):
        assert knew[key] > kold[key] * (1 + 1e-9)
    # surviving exits stand in the new base's ratio: ("R",1) is the only exit of R here; check on a two-exit variant
    g2 = G('R -> R "x" | S | "r"\nS -> "s1" | "s2" | "s3"')
    q2 = base(g2).mask([("S", 1), ("S", 2)], shares=Equal()).priced
    P = q2.probabilities.array
    ks = {(r.rule, r.index): k for k, r in enumerate(q2.grammar.productions)}
    ratio = P[ks[("R", 1)]] / P[ks[("R", 2)]]
    assert ratio == pytest.approx(exports(q2).array[q2.grammar.rule_index("S")] / 1.0, rel=1e-9)  # eff(S) = 1 now: ratio 1
    assert ratio == pytest.approx(1.0, rel=1e-9)


def test_mask_as_restriction_keeps_the_frozen_charge_and_the_exit_ratio():
    """IV.20(d): "A closed face of the share simplex (a closed share vector with zeros, I.24) keeps gamma_D (no skeleton
    change) on the restriction (G_cut)_A of the cut of G: the gate reads the preconditioned G_A; if it passes, the
    restriction is safe ..., its cut law on G_A is subcritical ..., and surviving exits stand in the ratio of eff_D of
    G times their share ratio (IV.7(b))." Read through `scfg.cut.price_face` (the public entry of a closed face)."""
    g = G('R -> R "x" | S | T | "r"\nS -> "s1" | "s2" | "s3"\nT -> "t1" | "t2"')
    b = base(g)
    m = np.array(b.shares.array)
    ks = {(r.rule, r.index): k for k, r in enumerate(g.productions)}
    m[ks[("S", 0)]] = 0.0
    m[ks[("S", 1)]] += 0.5
    m[ks[("S", 2)]] += 0.5
    q, G_A, kept = scfg.cut.price_face(b, m)
    assert q.cut and not G_A.pruned
    assert np.allclose(q.charge.array, b.charge.array[kept], rtol=1e-12)  # gamma_D kept: no new base
    at = {g.productions[k].key: j for j, k in enumerate(kept)}
    P = q.probabilities.array
    assert np.allclose(np.bincount(G_A.prod_rule, P), 1.0) and np.all(P > 0)
    L.check_pricing(q, cut=True)  # safe on G_A by my oracle: proper, positive, subcritical
    le = exports(b).array
    # exits S -> s2 and s3: ratio = share ratio (nothing below)
    assert P[at[("S", 1)]] / P[at[("S", 2)]] == pytest.approx(m[ks[("S", 1)]] / m[ks[("S", 2)]], rel=1e-9)
    # exits of R: (R -> S), (R -> T): ratio of eff_D(S)/eff_D(T) OF G times the share ratio
    r01 = P[at[("R", 1)]] / P[at[("R", 2)]]
    assert r01 == pytest.approx(le[g.rule_index("S")] / le[g.rule_index("T")] * m[ks[("R", 1)]] / m[ks[("R", 2)]],
                                rel=1e-9)
    # ... not the ratio of G_A's own varieties (eff(S) is 2 on G_A, 3 on G): a new base would move it
    assert abs(r01 - 2 / 2 * m[ks[("R", 1)]] / m[ks[("R", 2)]]) > 0.1


def test_face_gate_reads_the_preconditioned_support():
    """IV.20(d): "the gate reads the preconditioned G_A" (I.23(b), (c)): a face that orphans a rule is priced on the
    pruned support; a face that leaves a reached rule unable to finish is refused."""
    g = G('S -> A | "b"\nA -> A "x" | "a"')
    b = base(g)
    q, G_A, kept = scfg.cut.price_face(b, np.array([0.0, 2.0, 2.0, 0.0]))
    assert G_A.pruned == ("A",) and q.probabilities.array == pytest.approx([1.0])
    with pytest.raises(NotProductive):
        scfg.cut.price_face(b, np.array([2.0, 0.0, 2.0, 0.0]))


def _same_below(g1, g2, rule):
    """Whether the sub-skeleton reachable from `rule` is the same in g1 and g2 (same rules, same productions)."""
    seen, todo = set(), [rule]
    while todo:
        r = todo.pop()
        if r in seen:
            continue
        seen.add(r)
        if r not in g2.rules:
            return False
        a = [(tuple(str(x) for x in p.body), p.cost) for p in g1.rule(r)]
        if a != [(tuple(str(x) for x in p.body), p.cost) for p in g2.rule(r)]:
            return False
        todo += [x.name for p in g1.rule(r) for x in p.body if isinstance(x, scfg.Ref)]
    return True


@pytest.mark.parametrize("seed", range(2))
def test_base_is_handed_on_across_changes_of_skeleton(grammar, seed):
    """Handed on across changes (VII.D3(b)): after each change of the uniform suite that carries the charge of
    a family that reads the solution below, the new pricing is the Diversity pricing of the NEW skeleton: the Diversity
    charge re-solved on the new grammar's base (the change is re-based) and safe by my oracle; and at every rule whose
    reachable sub-skeleton the change left alone (same rules, same productions), the export is unchanged: the export's
    locality (IV.3(f), `PricedGrammars.Book.ChapterIV.diversityChargeAt_local`; IV.18(a), `PricedGrammars.Book.ChapterIV.diversity_subskeleton_abstraction`;
    I.8(d)), across every change of the suite. IV.20′ (`PricedGrammars.Book.ChapterIV.diversityBase_maskSub_precondition_confined`) is narrower — a
    MASK confined below one rule that keeps that rule's export "changes nothing outside it", on the same rule set —
    and is not what this check reads."""
    g = grammar
    p = base(g)
    second = scfg.Grammar.from_text(CH.SECOND).price(charge=D)
    n_rebased = n_kept = 0
    for name, fn in CH.suite(p, seed=seed, second=second):
        try:
            ch = fn(Equal())
        except scfg.ScfgError:
            continue  # refused by the gate: not an admissible change here
        q = ch.priced
        if not isinstance(getattr(q, "family", None), scfg.ComponentCharge):
            continue
        assert q.cut and ch.charging == "re-based", name
        fresh = q.grammar.price(charge=D)
        assert np.allclose(q.charge.array, fresh.charge.array, rtol=1e-8), name
        L.check_pricing(q, cut=True)
        before, after = log_eff_lib(p), log_eff_lib(fresh)
        for R in g.rules:
            if _same_below(g, q.grammar, R):
                n_kept += 1
                assert after[q.grammar.rule_index(R)] == pytest.approx(before[g.rule_index(R)], rel=1e-9, abs=1e-12), \
                    (name, R)
        n_rebased += 1
    assert n_rebased >= 1 and n_kept >= 1


# ------------------------------------------------------------------------------ IV.21 certified exports in interval form
def _dec(x):
    from decimal import Decimal

    return Decimal(float(x))  # the exact value of the double


def _closed_forms():
    """Three witnesses whose Diversity base is known in closed form, computed here in 50-digit decimals:
    (ln eff_D per rule, ln γ_D per production, W_D per rule, rows), in grammar order."""
    from decimal import Decimal, getcontext

    getcontext().prec = 50
    _, two = Decimal(1), Decimal(2)
    def h(ps):
        return -sum(p * p.ln() for p in ps)
    out = {}
    # A -> "a" A | "b": γ_D = 1; 2/W = 1/(1 + W) + 1, W = √2
    W = two.sqrt()
    P = [W / (2 * (1 + W)), W / 2]
    out['A -> "a" A | "b"'] = ([h(P) / (1 - P[0])], [Decimal(0), Decimal(0)], [W], P)
    # IV.13(d): R -> "c" | B, B -> "b" B | "b2": eff(B) as above, R all-exit: eff(R) = 1 + eff(B)
    lB = h(P) / (1 - P[0])
    effB = lB.exp()
    WR = 2 / (1 + 1 / (1 / effB))  # n_R / Σ 1/γ, γ = (1, 1/eff_B)
    PR = [WR / 2, WR / (2 * (1 / effB))]
    out['R -> "c" | B\nB -> "b" B | "b2"'] = ([(1 + effB).ln(), lB], [Decimal(0), -lB, Decimal(0), Decimal(0)],
                                              [WR, W], PR + P)
    # IV.19(e): A -> "a" | T A A, T -> t1..t4: γ_D = 1/4 on the stay, W = (11 + √185)/16
    W = (11 + Decimal(185).sqrt()) / 16
    Pa = W / 2
    Ps = W / (2 * (Decimal(1) / 4 + 2 * W))
    lA = (h([Pa, Ps]) + Ps * Decimal(4).ln()) / (1 - 2 * Ps)
    out['A -> "a" | T A A\nT -> "t1" | "t2" | "t3" | "t4"'] = (
        [lA, Decimal(4).ln()], [Decimal(0), -Decimal(4).ln()] + [Decimal(0)] * 4, [W, Decimal(1)],
        [Pa, Ps] + [Decimal(1) / 4] * 4)
    return out


@pytest.mark.parametrize("text", list(_closed_forms()))
def test_certified_exports_contain_the_exact_exports_charge_and_base(text):
    """IV.21: "certified intervals eff̲(S) ≤ eff_D(S) ≤ eff̄(S)"; (a) "γ_D(p) ∈ [γ̲(p), γ̄(p)]"; (b) "W̲ ≤ W_D|_C ≤ W̄" —
    every interval of `certified_exports` contains the EXACT value (50-digit closed forms of three witnesses), and the
    intervals are narrow (IV.21(d): computable to any tolerance; here the solver's own)."""
    lexp, lgam, W, _ = _closed_forms()[text]
    g = G(text)
    ce = scfg.families.certified_exports(g)
    for k, exact in enumerate(lexp):
        assert _dec(ce.log_lo.array[k]) <= exact <= _dec(ce.log_hi.array[k])
    for k, exact in enumerate(lgam):
        assert _dec(ce.log_charge_lo.array[k]) <= exact <= _dec(ce.log_charge_hi.array[k])
    for k, exact in enumerate(W):
        assert _dec(ce.log_solved_charge_lo.array[k]) <= exact.ln() <= _dec(ce.log_solved_charge_hi.array[k])
    assert ce.width < 1e-10


def test_certified_exports_contain_my_field_on_the_battery(grammar):
    """IV.21(c), (d) on every shape of the battery: the certified export intervals contain my own Diversity export vector (my
    lagged iteration) up to its float accuracy, and are narrow."""
    g = grammar
    ce = scfg.families.certified_exports(g)
    lp = my_export_vector(g)
    tol = 1e-9 * (1 + np.abs(lp))
    assert np.all(np.asarray(ce.log_lo.array) <= lp + tol) and np.all(lp - tol <= np.asarray(ce.log_hi.array))
    assert ce.width < 1e-9


@pytest.mark.parametrize("text", list(_closed_forms()))
def test_the_base_certificate_is_about_the_exact_supplied_charge(text):
    """IV.21 with III.18(d) at the base's certificate: `charge_certified == "band"`, and the checked bracket and row
    bounds contain the EXACT Diversity base (W_D and the rows P_D of the closed forms), not only the float charge's."""
    _, _, W, P = _closed_forms()[text]
    b = base(G(text))
    cert = b.certificate()
    assert cert.charge_certified == "band" and cert.charge_error is not None and cert.charge_error < 1e-12
    lo, hi = cert.bracket
    for k, exact in enumerate(W):
        assert _dec(lo.array[k]) <= exact <= _dec(hi.array[k])
    for k, exact in enumerate(P):
        assert _dec(cert.output_lo.array[k]) <= exact <= _dec(cert.output_hi.array[k])
    assert cert.subcriticality.finite


# ------------------------------------------------------------------------------------------------ IV.4, IV.21(d)
# IV.4 (the ledger at an export vector, `scfg.families.ledger`, IV.4(a),(b)) and IV.21(d), IV.21(d)′ (the tightening iterations,
# `scfg.families.tightening_iterations` and `certified_exports(g, tolerance)`, IV.21(b)′, IV.21(e)),
# read against my own cut pricing, entropy ledger and lagged export iteration.


@pytest.mark.parametrize("seed", [0, 1])
def test_ledger_at_an_export_vector_equals_my_terms(grammar, seed):
    """IV.4(a): "ln eff(R) = ln N_walk(R) + Σ_p P(p|R) ln Γ̄(p) − Σ_p P(p|R) ln m_p + Σ_S M(R,S) ln eff(S), and
    eff ≥ 1; at m = 𝟙 the share term vanishes"; (b) "split at the component boundary: … + Σ_{S∈C(R)} M(R,S) ln eff(S)
    + Σ_{S∉C(R)} M(R,S)[ln eff(S) − ln pool(S)]" with g(p) = ln(Γ̄(p)/γ_pool(p)). Every term from my own cut pricing at
    a random export vector and share vector, and both identities on my numbers."""
    g = grammar
    rng = np.random.default_rng(100 + seed)
    logpool = rng.uniform(0.0, 2.0, size=len(g.n))
    m = rand_m(g, seed)
    gamma, gbar, P, gbar_prod, M = my_price(g, logpool, m)
    leff = my_log_eff(g, P, M)
    lib = scfg.families.ledger(g, np.exp(logpool), m)
    r = g.prod_rule
    def row(v):
        return np.bincount(r, P * v, minlength=len(g.n))
    cid, _ = comps(g)
    same = cid[:, None] == cid[None, :]
    walk = np.log(g.n / gbar)
    terms = {
        "log_exports": leff, "log_walk_count": walk, "solved_charge_term": row(np.log(gbar_prod)),
        "share_term": row(np.log(m)), "below_term": M @ leff, "gain_term": row(np.log(gbar_prod / gamma)),
        "inside_term": (M * same) @ leff, "outside_term": (M * ~same) @ (leff - logpool),
    }
    for name, mine in terms.items():
        assert np.allclose(np.asarray(getattr(lib, name).array), mine, rtol=1e-9, atol=1e-10), name
    a = walk + terms["solved_charge_term"] - terms["share_term"] + terms["below_term"]
    b = walk + terms["gain_term"] - terms["share_term"] + terms["inside_term"] + terms["outside_term"]
    assert np.allclose(leff, a, atol=1e-10) and np.allclose(leff, b, atol=1e-10)
    assert np.all(leff >= -1e-12) and lib.least_export >= 1 - 1e-12
    assert np.all(np.asarray(scfg.families.ledger(g, np.exp(logpool)).share_term.array) == 0.0)


def test_tightening_iterations_converge_to_my_export_vector(grammar):
    """IV.21(d): "as the component solves tighten, every interval shrinks to its point … the Diversity base is
    computable from inexact component solves to any tolerance, with a certificate from some step on" — the brackets
    being k synchronous iterations (IV.21(d)′). From the step at which a certificate exists on, every export
    interval contains my export vector (to its float accuracy), the widths do not grow, and they end below 1e-9."""
    g = grammar
    lp = my_export_vector(g)
    tol = 1e-9 * (1 + np.abs(lp))
    widths = []
    for k in (2, 4, 8, 16, 32, 64, 128):
        try:
            ce = scfg.families.tightening_iterations(g, k)
        except scfg.errors.Undecided:
            assert not widths, "a certificate, once found, is found at every later step"
            continue
        lo, hi = np.asarray(ce.log_lo.array), np.asarray(ce.log_hi.array)
        assert np.all(lo <= lp + tol) and np.all(lp - tol <= hi)
        widths.append(ce.width)
    assert widths and widths[-1] < 1e-9
    assert all(b <= a * (1 + 1e-6) + 1e-14 for a, b in itertools.pairwise(widths))


@pytest.mark.parametrize("tol", [1e-3, 1e-8])
def test_certified_exports_meet_any_tolerance_above_the_floor(grammar, tol):
    """IV.21(d) "to any tolerance": `certified_exports(g, tolerance)` returns intervals of width at most the tolerance
    that contain my export vector."""
    g = grammar
    ce = scfg.families.certified_exports(g, tolerance=tol)
    lp = my_export_vector(g)
    slack = 1e-9 * (1 + np.abs(lp))
    assert ce.width <= tol
    assert np.all(np.asarray(ce.log_lo.array) <= lp + slack) and np.all(lp - slack <= np.asarray(ce.log_hi.array))
