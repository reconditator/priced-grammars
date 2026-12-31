"""CHART and IMPORT: share validation, the chart's read-off, refusals, the finishing mode, masks."""

import numpy as np
import pytest

from grammars import BATTERY, branching, chain
from scfg import Grammar, GrammarError, InvalidArgument, Refused, ScfgError, UnitCharge, UnknownName, chart
from scfg.chart import shares_array


def test_share_forms():
    g = chain()
    a = shares_array(g, {"T": [1.5, 0.5, 1.0]})
    b = shares_array(g, {("T", 0): 1.5, ("T", 1): 0.5, ("T", 2): 1.0})
    assert np.allclose(a, b) and np.allclose(shares_array(g, a), a)
    assert np.allclose(shares_array(g, None), 1.0)


@pytest.mark.parametrize("bad", [
    {"T": [1.5, 0.5, 2.0]},          # wrong sum
    {"T": [2.5, -0.5, 1.0]},         # negative
    {"T": [1.0, 1.0]},               # wrong length
    {("T", 0): 1.0},                 # partial rule
    {"Nope": [1.0]},                 # unknown rule
])
def test_share_validation_names_the_problem(bad):
    with pytest.raises(ScfgError):
        shares_array(chain(), bad)


def test_partial_rule_message_and_unknown_names():
    with pytest.raises(GrammarError, match="give all 3 productions of 'T' or none; missing index 1, 2"):
        shares_array(chain(), {("T", 0): 1.0})
    with pytest.raises(UnknownName, match="no rule 'Nope'") as err:
        shares_array(chain(), {"Nope": [1.0]})
    assert isinstance(err.value, KeyError)
    with pytest.raises(UnknownName):
        shares_array(chain(), {("T", 7): 1.0})


def random_shares(g, rng):
    m = rng.uniform(0.1, 1.0, len(g.productions))
    totals = np.bincount(g.prod_rule, m)
    return m * g.n[g.prod_rule] / totals[g.prod_rule]


@pytest.mark.parametrize("make", BATTERY)
def test_read_off_round_trip(make):
    """Price at random shares, import the output: the same shares come back (G8, G51)."""
    rng = np.random.default_rng(3)
    g = make()
    m = random_shares(g, rng)
    p = g.price(shares=m)
    q = g.import_probabilities(p.probabilities.array)
    assert np.allclose(q.shares.array, m, rtol=1e-9)
    assert np.allclose(q.probabilities.array, p.probabilities.array, rtol=1e-9)


@pytest.mark.parametrize("make", BATTERY)
def test_import_at_another_charge_keeps_the_law(make):
    p = make().price()
    q = p.grammar.import_probabilities(p.probabilities.array, charge=UnitCharge())
    assert np.allclose(q.probabilities.array, p.probabilities.array, rtol=1e-9)


def test_import_equal_share_pricing_gives_equal_shares():
    p = chain().price()
    assert np.allclose(chain().import_probabilities(p.probabilities.array).shares.array, 1.0)


def test_import_refuses_supercritical_naming_recast_and_reads_subcritical_exactly():
    g = branching()
    with pytest.raises(Refused, match="recast") as err:
        g.import_probabilities({"S": [0.6, 0.4]})
    assert err.value.spectral_radius == pytest.approx(1.2)
    rows, rep = g.recast({"S": [0.6, 0.4]})                             # conditioned on finishing, x = 1 (I.38(d))
    assert rep.x == 1.0 and rep.finishing_probability == pytest.approx(2 / 3) and not rep.exact
    p = g.import_probabilities({"S": [0.4, 0.6]})
    assert np.allclose(p.probabilities.array, [0.4, 0.6])
    assert p.imported.expected_size == pytest.approx(5.0)


def test_critical_is_refused_by_import_and_recast_below_its_radius():
    with pytest.raises(Refused, match="recast"):
        branching().import_probabilities({"S": [0.5, 0.5]})
    rows, rep = branching().recast({"S": [0.5, 0.5]})
    assert rep.x < 1 and rep.spectral_radius < 1
    assert rep.change == "stays turned down; odds within each size unchanged"


def test_conditioned_reading_witness_I31():
    """S → S S | a at 0.6: q = 2/3, conditioned law (0.4, 0.6), mean 0.8."""
    rows, rep = branching().recast({"S": [0.6, 0.4]})
    assert rep.finishing_probability == pytest.approx(2 / 3)
    assert np.allclose(rows.array, [0.4, 0.6])
    assert rep.spectral_radius == pytest.approx(0.8)


def test_a_critical_component_under_the_start_is_recast_below_its_radius():
    g = Grammar.from_text('s -> A | B\nA -> A A | "a"\nB -> B B | "b"')
    law = {"s": [0.5, 0.5], "A": [0.5, 0.5], "B": [0.6, 0.4]}
    with pytest.raises(Refused, match="recast"):
        g.import_probabilities(law)
    rows, rep = g.recast(law)
    assert rep.x < 1 and rep.spectral_radius < 1


def test_the_recast_drops_what_cannot_finish():
    """A rule the law never lets finish is dead: dropped with its productions (the live preconditioned support)."""
    g = Grammar.from_text('s -> A | "x"\nA -> A "a" | "a"')
    with pytest.raises(Refused, match="recast"):
        g.import_probabilities({"s": [0.5, 0.5], "A": [1.0, 0.0]})
    rows, rep = g.recast({"s": [0.5, 0.5], "A": [1.0, 0.0]})
    p = g.import_probabilities(rows)
    assert p.grammar.rules == ("s",) and rep.finishing_probability == pytest.approx(0.5)
    assert rep.dead == ("A",)


def test_zero_entries_are_masks_and_orphans_are_pruned():
    g = Grammar.from_text('S -> A "+" S | B | "x"\nA -> "a"\nB -> "b" | "c"')
    p = g.import_probabilities({"S": [0.3, 0.0, 0.7], "A": [1.0]})  # B never visited: no row needed
    assert p.grammar.rules == ("S", "A") and p.imported.pruned == ("B",)
    assert ("S", 1) in p.imported.masked
    assert np.allclose(p.probabilities.row("S"), [0.3, 0.7])
    assert np.allclose(p.shares.row("S").sum(), 2.0)


@pytest.mark.parametrize("bad", [{"S": [0.5, 0.4]}, {"S": [1.2, -0.2]}])
def test_improper_law_is_a_grammar_error(bad):
    with pytest.raises(GrammarError):
        branching().import_probabilities(bad)


def test_missing_row_of_a_visited_rule():
    g = Grammar.from_text('S -> A | "x"\nA -> "a"')
    with pytest.raises(GrammarError, match="no row"):
        g.import_probabilities({"S": [0.5, 0.5]})


# -- inputs that are easy to get wrong ----------------------------------------------------------


@pytest.mark.parametrize("delta", [1e-8, 1e-10])
def test_subcritical_close_to_one_is_imported(delta):
    """ρ = 1 − δ passes the sign check of I.20(a); no ±1e-9 band refuses it."""
    q = 0.5 - delta / 2
    p = branching().import_probabilities({"S": [q, 1 - q]})
    assert np.allclose(p.probabilities.array, [q, 1 - q], rtol=0, atol=1e-14)
    assert p.imported.expected_size == pytest.approx(1 / delta, rel=1e-4)


@pytest.mark.parametrize("delta", [1e-3, 1e-5, 1e-7, 1e-8, 1e-10])
def test_supercritical_close_to_one_is_conditioned(delta):
    """ρ = 1 + δ, recast at x = 1: q_s = (1 − Q(stay))/Q(stay) to full precision, quickly; the rows import exactly."""
    stay = 0.5 + delta / 2
    rows, rep = branching().recast({"S": [stay, 1 - stay]})
    exact = (1 - stay) / stay
    assert rep.finishing_probability == pytest.approx(exact, rel=1e-14)
    conditioned = np.array([stay * exact, (1 - stay) / exact])
    assert np.allclose(rows.array, conditioned, rtol=0, atol=1e-14)
    assert rep.finishing_residual < 1e-15
    p = branching().import_probabilities(rows)
    assert p.imported.residual < 1e-14


def test_critical_and_witness_are_recast_below_the_radius():
    g = branching()
    assert g.recast({"S": [0.5, 0.5]})[1].x < 1
    g2 = Grammar.from_text('s -> A | B\nA -> A A | "a"\nB -> B B | "b"')
    assert g2.recast({"s": [.5, .5], "A": [.5, .5], "B": [.6, .4]})[1].x < 1


def test_finishing_probabilities_on_a_mixed_skeleton():
    """Newton per component: a supercritical component below a linear one, and a stuck rule."""
    g = Grammar.from_text('s -> "x" s | B | C\nB -> B B | "b"\nC -> C "c" | "d"')
    Q = np.array([0.5, 0.25, 0.25, 0.7, 0.3, 1.0, 0.0])  # C never finishes under the law
    q = chart.finishing_probabilities(g, Q)
    qB = 0.3 / 0.7
    assert q[g.rule_index("C")] == 0 and q[g.rule_index("B")] == pytest.approx(qB, rel=1e-15)
    assert q[0] == pytest.approx(0.25 * qB / 0.5, rel=1e-14)  # q_s = 0.5 q_s + 0.25 q_B + 0


def test_noise_in_a_law_row_is_reported():
    """A row summing to 1 + 5e-10 is read as given; the reproduction residual says how far off."""
    g = branching()
    noisy = g.import_probabilities({"S": [0.3 + 5e-10, 0.7]})
    assert 1e-10 < noisy.imported.residual < 1e-9
    exact = g.import_probabilities({"S": [0.3, 0.7]})
    assert exact.imported.residual < 1e-15


def test_unknown_reading_is_an_invalid_argument():
    with pytest.raises(InvalidArgument, match="reading must be one of"):
        branching().import_probabilities({"S": [0.4, 0.6]}, reading="sometimes")
