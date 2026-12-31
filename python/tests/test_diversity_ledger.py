"""Chapter 6: the Diversity ledger at an export vector (IV.4, `families.ledger`) and the certified exports
from tightening iterations (IV.21(d), IV.21(d)′, `families.tightening_iterations`, `certified_exports(grammar, tolerance)`)."""

import itertools
import math

import numpy as np
import pytest

import scfg
from grammars import BATTERY
from scfg.errors import InvalidArgument, Undecided
from scfg.families import DiversityCharge, certified_exports, export_vector_charge, export_vector_pricing, exports
from scfg.families.diversity import ledger, tightening_iterations
from scfg.logsolve import LogSystem
from scfg.systems import pieces


def random_shares(g, rng, spread=1.0):
    w = np.exp(spread * rng.normal(size=len(g.productions)))
    tot = np.bincount(g.prod_rule, w)
    return w * g.n[g.prod_rule] / tot[g.prod_rule]


def random_pool(g, rng):
    return np.exp(rng.uniform(0.0, 2.5, size=len(g.rules)))


# -- IV.4 (a), (b): the ledger at an export vector -------------------------------------------------


@pytest.mark.parametrize("make", BATTERY)
def test_ledger_identities_at_every_export_vector_and_share_vector(make):
    """IV.4(a): `ln eff = ln N_walk + P·ln Γ̄(·) − P·ln m + M ln eff`, `eff ≥ 1`; (b): the same split at the
    component boundary, `P·g + M_in ln eff + M_out (ln eff − ln pool)`; both to a few roundings."""
    g = make()
    rng = np.random.default_rng(7)
    for _ in range(3):
        pool, m = random_pool(g, rng), random_shares(g, rng)
        L = ledger(g, pool, m)
        assert L.residual_a < 1e-11 and L.residual_b < 1e-11
        assert L.least_export >= 1 - 1e-12


@pytest.mark.parametrize("make", BATTERY)
def test_ledger_terms_read_independently(make):
    """Each term against its definition, read from the pricing's float views: `N_walk = n/Γ̄`, `Γ̄(p)` the solved
    charge through `p`, `g = ln(Γ̄(p)/γ_pool(p))` (zero at an exit), the mean matrix split by the condensation, and
    `(b) − (a)`: `P·ln γ_pool = −M_out ln pool` (the charge reads the export vector strictly below, IV.D2)."""
    g = make()
    rng = np.random.default_rng(11)
    pool, m = random_pool(g, rng), random_shares(g, rng)
    L = ledger(g, pool, m)
    p = export_vector_pricing(g, pool, m)
    P = p.probabilities.array
    r = g.prod_rule
    W, Wp = p.solved_charge.array, p.solved_charge_through.array
    def row(v):
        return np.bincount(r, P * v, minlength=len(g.rules))
    assert np.allclose(L.log_walk_count.array, np.log(g.n / W), rtol=1e-12, atol=1e-12)
    assert np.allclose(L.solved_charge_term.array, row(np.log(Wp)), rtol=1e-11, atol=1e-11)
    assert np.allclose(L.share_term.array, row(np.log(m)), atol=1e-12)
    gamma = export_vector_charge(g, pool)
    assert np.allclose(L.stay_gain.array, np.log(Wp / gamma), rtol=1e-10, atol=1e-11)
    M = p.mean_matrix()
    comp = np.asarray(g.component_of)
    same = comp[:, None] == comp[None, :]
    leff = np.asarray(exports(p).log)
    assert np.allclose(L.below_term.array, M @ leff, atol=1e-10)
    assert np.allclose(L.inside_term.array, (M * same) @ leff, atol=1e-10)
    assert np.allclose(L.outside_term.array, (M * ~same) @ (leff - np.log(pool)), atol=1e-10)
    assert np.allclose(row(np.log(gamma)), -((M * ~same) @ np.log(pool)), atol=1e-10)


@pytest.mark.parametrize("make", BATTERY)
def test_ledger_share_term_vanishes_at_equal_shares(make):
    """IV.4(a), third clause: at `m = 𝟙` the share term `Σ_p P(p|R) ln m_p` is zero at every rule."""
    g = make()
    L = ledger(g, random_pool(g, np.random.default_rng(2)))
    assert np.all(np.asarray(L.share_term.array) == 0.0)


def test_ledger_closed_form_on_a_single_rule_cycle():
    """`A → a A | b` at any export vector (nothing below: `γ = 1`): `Γ̄ = √2`, rows `(√2/(2(1+√2)), √2/2)`,
    `ln eff = H_row/(1 − P(stay))`; the stay gain `ln(1 + √2)`, zero at the exit."""
    g = scfg.Grammar.from_text('A -> "a" A | "b"')
    L = ledger(g, [3.0])
    W = math.sqrt(2)
    P = [W / (2 * (1 + W)), W / 2]
    h = -sum(x * math.log(x) for x in P)
    assert L.log_exports["A"] == pytest.approx(h / (1 - P[0]), rel=1e-13)
    assert L.log_walk_count["A"] == pytest.approx(math.log(2 / W), rel=1e-13)
    assert L.stay_gain[("A", 0)] == pytest.approx(math.log(1 + W), rel=1e-13)
    assert L.stay_gain[("A", 1)] == 0.0
    assert L.outside_term["A"] == 0.0


def test_ledger_at_the_diversity_export_vector_drops_the_outside_term():
    """At `pool = eff_D` and equal shares the pricing is the Diversity base and `ln eff(S) − ln pool(S) = 0` below:
    (b) is IV.5(a), the component's ledger from its own solve."""
    g = scfg.Grammar.from_text('S -> A S | B\nA -> "a" | "b" A\nB -> "c" | "d" | "e" B')
    base = g.price(charge=DiversityCharge())
    pool = np.exp(np.asarray(exports(base).log))
    L = ledger(g, pool)
    assert np.max(np.abs(L.outside_term.array)) < 1e-12
    assert np.allclose(np.asarray(L.log_exports.array), np.log(pool), rtol=1e-12)


# -- IV.21(d), IV.21(d)′: tightening iterations -------------------------------------------------------------------


@pytest.mark.parametrize("make", BATTERY)
def test_tightening_iterations_contain_the_base_and_shrink(make):
    """IV.21(d)′ with IV.21(e): at every step that is certified the intervals contain the solver route's (hence the exact) exports;
    the widths shrink as the step grows and reach the float floor."""
    g = make()
    solver = certified_exports(g)
    widths = []
    for k in (4, 8, 16, 32, 64):
        ce = tightening_iterations(g, k)
        assert ce.iterations == k
        assert np.all(np.asarray(ce.log_lo.array) <= np.asarray(solver.log_hi.array) + 1e-15)
        assert np.all(np.asarray(solver.log_lo.array) <= np.asarray(ce.log_hi.array) + 1e-15)
        assert np.all(np.asarray(ce.log_charge_lo.array) <= np.asarray(solver.log_charge_hi.array) + 1e-15)
        assert np.all(np.asarray(ce.log_solved_charge_lo.array)
                      <= np.asarray(solver.log_solved_charge_hi.array) + 1e-15)
        widths.append(ce.width)
    assert widths and all(b <= a * (1 + 1e-9) for a, b in itertools.pairwise(widths))
    assert widths[-1] < 1e-9


@pytest.mark.parametrize("make", BATTERY)
def test_certified_exports_to_a_tolerance(make):
    """IV.21(d): "computable from inexact component solves to any tolerance, with a certificate from some step on" —
    `certified_exports(g, tolerance)` returns a step whose widest interval meets the tolerance."""
    g = make()
    for tol in (1e-2, 1e-6):
        ce = certified_exports(g, tolerance=tol)
        assert ce.width <= tol and ce.iterations is not None
        solver = certified_exports(g)  # the two certified intervals meet (each contains the exact export)
        assert np.all(np.asarray(ce.log_lo.array) <= np.asarray(solver.log_hi.array))
        assert np.all(np.asarray(solver.log_lo.array) <= np.asarray(ce.log_hi.array))


def test_tolerance_below_the_float_floor_is_undecided():
    """A tolerance below the doubles' floor: the widths stop shrinking and the call says so (`Undecided`)."""
    g = scfg.Grammar.from_text('S -> "a" S | "b" S | "c"')
    with pytest.raises(Undecided):
        certified_exports(g, tolerance=1e-30)
    with pytest.raises(InvalidArgument):
        certified_exports(g, tolerance=0.0)
    with pytest.raises(InvalidArgument):
        tightening_iterations(g, -1)


def test_step_zero_reads_the_least_charge_and_the_structural_bound():
    """Step 0 (no iteration): the component bracket is the least charge from below and the structural bound from above
    (IV.21(b)′: the least charge is a subsolution); on an acyclic grammar one iteration is the exact operator, so
    every step is as narrow as the floor."""
    acyclic = scfg.Grammar.from_text('S -> A B | "c"\nA -> "a1" | "a2"\nB -> "b1" | "b2" | "b3"')
    for k in (0, 1, 5):
        assert tightening_iterations(acyclic, k).width < 1e-12
    cyc = scfg.Grammar.from_text('S -> "a" S | "b"')
    zero = tightening_iterations(cyc, 0)
    assert zero.width > 1e-3
    W = math.sqrt(2)  # S → a S | b: Γ̄ = √2, least charge 1
    assert zero.log_solved_charge_lo["S"] <= 0.0 + 1e-15 and zero.log_solved_charge_hi["S"] >= math.log(W)


@pytest.mark.parametrize("make", BATTERY)
def test_maximum_of_subsolutions_and_the_least_charge_are_subsolutions(make):
    """IV.21(b)′ on every component's cut system at the Diversity charge: the least charge on `C` is positive
    and the constant state at it is a CHECKED subsolution; the pointwise maximum of two checked subsolutions (a
    vector iterated from below, and the least charge) is a checked subsolution."""
    g = make()
    base = g.price(charge=DiversityCharge())
    sol = base.solution
    for piece in pieces(g):
        rules, prods, r = piece.rules, piece.prods, piece.rule_of
        log_gamma = sol.log_charge[prods]
        sys = LogSystem(log_gamma, piece.inside, np.zeros(len(prods)), g.n[rules].astype(float), r)
        least = float(np.min(log_gamma))
        assert math.isfinite(least)
        # a constant at most the least charge (here a hair below it, so the check clears the rounding where
        # Φ equals the least charge exactly: one production, nothing in the component)
        const = least - 1e-9 * (1 + abs(least)) - sys.sigma
        assert sys.is_checked_subsolution(const)
        iterate = const.copy()
        for _ in range(3):
            iterate = np.maximum(iterate, sys.phi_bounds(iterate)[0])
        other = np.nextafter(sys.phi_bounds(np.full(len(rules), -np.inf))[0] - 1.0, -np.inf)
        assert sys.is_checked_subsolution(iterate) and sys.is_checked_subsolution(other)
        assert sys.is_checked_subsolution(np.maximum(iterate, other))


def test_tightening_brackets_the_closed_forms():
    """IV.21(d) at the three closed-form witnesses (`A → a A | b`: `Γ̄ = √2`; IV.19(e): `Γ̄ = (11 + √185)/16`):
    at every step tried the export and solved-charge intervals contain the exact value, and they narrow to it."""
    from decimal import Decimal, getcontext

    getcontext().prec = 40
    W = Decimal(2).sqrt()
    P = [W / (2 * (1 + W)), W / 2]
    lA = -sum(x * x.ln() for x in P) / (1 - P[0])
    g = scfg.Grammar.from_text('A -> "a" A | "b"')
    for k in (1, 3, 10, 40):
        ce = tightening_iterations(g, k)
        assert Decimal(float(ce.log_lo["A"])) <= lA <= Decimal(float(ce.log_hi["A"]))
        assert Decimal(float(ce.log_solved_charge_lo["A"])) <= W.ln() <= Decimal(float(ce.log_solved_charge_hi["A"]))
    assert tightening_iterations(g, 40).width < 1e-12
    W2 = (11 + Decimal(185).sqrt()) / 16
    g2 = scfg.Grammar.from_text('A -> "a" | T A A\nT -> "t1" | "t2" | "t3" | "t4"')
    for k in (2, 8, 64):
        ce = tightening_iterations(g2, k)
        assert Decimal(float(ce.log_solved_charge_lo["A"])) <= W2.ln() <= Decimal(float(ce.log_solved_charge_hi["A"]))
        assert Decimal(float(ce.log_lo["T"])) <= Decimal(4).ln() <= Decimal(float(ce.log_hi["T"]))
