"""Ends and verdicts on the safe side: a certified end bounds the exact value, and a verdict is read from the end that
makes it safe. Each case here is one where the unsafe reading differs from the safe one by enough to be seen, and the
exact value has a closed form or a sum of its own."""

import importlib
import math

import numpy as np
import pytest

import scfg
from grammars import BATTERY
from scfg.estimation.decision import decide
from scfg.logsolve import LogSystem
from scfg.measure import string_divergence
from scfg.solve_bracket import band_bracket
from scfg.sweep import Sweep
from scfg.sweep.laps import Laps
from scfg.sweep.staleness import Context, UniformStaleness
from scfg.systems import pieces

# -- the divergence of two string laws ---------------------------------------------------------------------


@pytest.mark.parametrize("size", [1, 2, 3, 6])
def test_the_lower_end_of_the_string_divergence_counts_the_unread_words(size):
    """`S → a S | b` spells each word once, so the string laws' divergence is the derivation laws':
    `Σ_k (1/2)^{k+1} ln((1/2)^{k+1} / (0.6^k 0.4)) = ln(1/2) − ln 0.6 + ln(1/2) − ln 0.4`. The words past `size` carry a
    negative term (the second law gives them more mass): left out, the lower end would lie above the value."""
    g = scfg.Grammar.from_text('S -> "a" S | "b"')
    p, q = (g.import_probabilities({"S": [x, 1 - x]}) for x in (0.5, 0.6))
    exact = 2 * math.log(0.5) - math.log(0.6) - math.log(0.4)
    got = string_divergence(p, q, n=0, size=size)
    assert got.lower <= exact + 1e-15 and exact <= got.upper + 1e-15
    a, b = 1 - 0.5**got.words, 1 - 0.6**got.words  # the mass of the words read, under each law
    read = sum(0.5 ** (k + 1) * math.log(0.5 ** (k + 1) / (0.6**k * 0.4)) for k in range(got.words))
    least = read + (1 - a) * math.log((1 - a) / (1 - b))
    assert least - 2e-12 <= got.lower <= least  # moved outward by the rounding of the masses, 1e-13 of each number
    assert read > exact  # the words read alone are no lower bound


# -- the repeat fraction and the budget --------------------------------------------------------------------


@pytest.mark.parametrize("N", [20, 200])
def test_the_upper_end_of_the_repeat_fraction_counts_the_sizes_beyond_the_tables(N):
    """`S → a S | b` at the law (0.9, 0.1) has one derivation of each size `n`, of mass `0.1·0.9^{n−1}`, so the expected
    number of distinct derivations among `N` draws is `Σ_n 1 − (1 − 0.1·0.9^{n−1})^N`. The route reads the sizes up to 6
    only, with half the mass beyond them: its two ends must hold the exact repeat fraction all the same."""
    p = scfg.Grammar.from_text('S -> "a" S | "b"').import_probabilities({"S": [0.9, 0.1]})
    sweep = Sweep(p, budget=0.5, measure="exact")
    classes = sweep.classes(6)
    report = UniformStaleness(Context(sweep.tables, classes, N, N, (), 6)).repeat(classes.log_mass)
    exact = 1 - sum(-math.expm1(N * math.log1p(-0.1 * 0.9 ** (n - 1))) for n in range(1, 2000)) / N
    assert report.exact and report.lower <= exact <= report.value


def test_a_laps_stage_whose_reading_straddles_the_budget_is_not_met():
    """The budget is put between the certified ends of the reading a stage starts from. The upper end decides: the stage
    goes on searching, and ends met by a reading whose upper end is within the budget."""
    g = scfg.Grammar.from_text('S -> S S | "a"')
    start = Laps(g, budget=0.9, step_cap=0).stage(1).readings[0]
    assert start.lower < start.value < start.upper
    stage = Laps(g, budget=start.value).stage(1)
    assert stage.readings[0].lower <= start.value < stage.readings[0].upper
    assert stage.steps > 0 and stage.met and stage.reading.upper <= start.value


# -- a charge known to a band ------------------------------------------------------------------------------


@pytest.mark.parametrize("make", BATTERY)
def test_the_bracket_at_a_band_of_charges_holds_the_solve_at_both_ends(make):
    """Every component of every battery grammar at a charge known within a factor `e^{±0.2}` (a random band inside it):
    the bracket holds the solved charges at the lower and at the upper end of the band, each solved on its own."""
    g = make()
    rng = np.random.default_rng(len(g.productions))
    log_gamma = np.zeros(len(g.productions))
    band = (log_gamma - rng.uniform(0, 0.2, len(log_gamma)), log_gamma + rng.uniform(0, 0.2, len(log_gamma)))

    def solved(prods, inside, rule_of, n, charge):
        x = np.zeros(len(n))
        for _ in range(20_000):
            new = n / np.bincount(rule_of, 1 / (np.exp(charge[prods]) + inside @ x), minlength=len(n))
            if np.max(np.abs(new - x) / new) < 1e-15:
                break
            x = new
        return new

    for piece in pieces(g):
        n = g.n[piece.rules].astype(float)
        system = LogSystem(log_gamma[piece.prods], piece.inside, np.zeros(len(piece.prods)), n, piece.rule_of)
        at = [np.log(solved(piece.prods, piece.inside, piece.rule_of, n, c)) - system.sigma for c in (band[0], log_gamma, band[1])]
        lo, hi = band_bracket(system, piece.prods, band, at[1], piece.cyclic)
        assert np.all(lo <= at[0] + 1e-13) and np.all(at[2] <= hi + 1e-13)


@pytest.mark.parametrize("make", BATTERY)
def test_the_reported_width_is_the_widest_rules(make):
    """`Certificate.width` bounds the relative width of the bracket at every rule and is attained at one."""
    rng = np.random.default_rng(3)
    g = make()
    m = np.exp(rng.normal(0, 1.5, len(g.productions)))
    certificate = g.price(shares=m * (g.n / np.bincount(g.prod_rule, m))[g.prod_rule]).certificate()
    lo, hi = (end.array for end in certificate.bracket)
    assert certificate.width == pytest.approx(np.max(hi / lo - 1), rel=1e-6, abs=1e-18)


# -- the margin of an import decision -------------------------------------------------------------------------


@pytest.mark.parametrize("family, on_branch, on_exit, below", [
    ([1.0, 50.0, 1.0, 1.0, 1.0], 1, 50, 1), ([50.0, 1.0, 1.0, 1.0, 1.0], 50, 1, 1), (scfg.DiversityCharge(), 1, 1 / 3, 0)])
def test_an_import_certifies_the_radius_of_every_law_in_its_box(family, on_branch, on_exit, below):
    """`S → S S | T`, `T → b | c | d`: a law with `q` on the branching production has radius `2q`, so the certified bound
    is at least twice the box's upper end, at charges fifty times apart too; and it is no better than `1 − γ_min/Γ̄(S)`
    at that corner. The Diversity charge of the exit is one over the three derivations below it, and its solve leaves
    out what is below."""
    g = scfg.Grammar.from_text('S -> S S | T\nT -> "b" | "c" | "d"')
    decision = decide(g, np.array([800.0, 3200.0, 1000.0, 1100.0, 1100.0]), family, 0.05, protocol="complete")
    assert decision.verdict == "import"
    q = decision.box.high[0]
    assert 0.2 < q < 0.3 and 2 * q <= decision.radius_bound < 1
    solved = (q * on_branch + (1 - q) * (on_exit + below)) / (1 - 2 * q)
    assert decision.radius_bound >= 1 - min(on_branch, on_exit) / solved


# -- a stationary law that is no maximum --------------------------------------------------------------------


@pytest.mark.parametrize("ways, kind", [(12, "none"), (1, "local")])
def test_a_stationary_law_is_a_local_maximum_only_by_its_curvature(ways, kind):
    """`A` steps to `B` and `B` to `A`, each in `ways` ways, or stops. With `p`, `q` the two step probabilities the
    radius is `√(pq)`, held at 1/2, and by symmetry the law with `p = q` and equal shares elsewhere is stationary. Along
    `p = e^t/2`, `q = e^{−t}/2` the entropy from `S` is `ln 2 + ½(H_A + H_B)` with `H_A = (h(p) + p h(q)) / (1 − pq)`,
    `h(p) = −p ln p − (1 − p) ln(1 − p) + p ln ways`: a maximum at `t = 0` for one way, a minimum for twelve."""
    radius = importlib.import_module("scfg.measure.maxent_radius")
    steps = ["A -> " + " | ".join(f'"b{i}" B' for i in range(ways)) + ' | "x"',
             "B -> " + " | ".join(f'"a{i}" A' for i in range(ways)) + ' | "y"']
    g = scfg.Grammar.from_text("S -> A | B\n" + "\n".join(steps))
    frame, free = radius._RadiusFrame(g, 0, 0.5), np.ones(len(g.productions), dtype=bool)
    law = frame.project(np.zeros(len(free)), free, frame.pieces(free))
    certificate = radius._local_certificate(frame, law, free)

    def entropy(t):
        p, q = math.exp(t) / 2, math.exp(-t) / 2
        h_p, h_q = (-x * math.log(x) - (1 - x) * math.log(1 - x) + x * math.log(ways) for x in (p, q))
        return math.log(2) + (h_p + p * h_q + h_q + q * h_p) / (2 * (1 - p * q))

    bends_up = entropy(0.01) + entropy(-0.01) > 2 * entropy(0.0)
    assert law["H"] == pytest.approx(entropy(0.0), rel=1e-12) and bends_up == (kind == "none")
    assert certificate.gradient < 1e-9 and certificate.kind == kind
    assert (certificate.curvature > 1e-3) if bends_up else (certificate.curvature < -1e-3)
