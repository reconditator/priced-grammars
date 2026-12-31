"""PricedGrammar: the pricing output, its safety, Monte Carlo agreement, re-charge, display."""

import itertools

import numpy as np
import pytest

from grammars import BATTERY, branching, chain, costs, mutual
from scfg import Grammar, StepCharge, UnitCharge, WrongType


def random_shares(g, rng):
    m = rng.uniform(0.1, 1.0, len(g.productions))
    totals = np.bincount(g.prod_rule, m)
    return m * g.n[g.prod_rule] / totals[g.prod_rule]


@pytest.mark.parametrize("make", BATTERY)
def test_output_is_proper_positive_subcritical(make):
    rng = np.random.default_rng(2)
    g = make()
    for shares in (None, random_shares(g, rng)):
        p = g.price(shares=shares)
        P = p.probabilities.array
        assert np.allclose(np.bincount(g.prod_rule, P), 1.0)
        assert np.all(P > 0)
        cert = p.certificate()
        assert cert.spectral_radius < 1
        assert cert.spectral_radius <= cert.subcriticality_bound + 1e-12
        assert cert.supersolution and cert.residual < 1e-12


@pytest.mark.parametrize("make", BATTERY)
def test_expected_charge_solves_the_linear_system(make):
    """Γ̄ = d + M Γ̄ with d(R) = Σ_p P(p|R) γ(p) (I.13(b))."""
    p = make().price()
    g, P, gamma, gbar = p.grammar, p.probabilities.array, p.charge.array, p.solved_charge.array
    d = np.bincount(g.prod_rule, P * gamma)
    assert np.allclose(d + p.mean_matrix() @ gbar, gbar, rtol=1e-12)


@pytest.mark.parametrize("make", BATTERY)
def test_equal_shares_balance_contributions(make):
    """At equal shares every production of a rule contributes P(p|R) Γ̄(p) = Γ̄(R)/n_R (G4)."""
    p = make().price()
    g = p.grammar
    contribution = p.probabilities.array * p.solved_charge_through.array
    assert np.allclose(contribution, p.solved_charge.array[g.prod_rule] / g.n[g.prod_rule])


@pytest.mark.parametrize("make", [branching, costs, chain])
def test_expected_charge_is_the_mean_accumulated_charge(make):
    p = make().price()
    draws = p.sample(4000, seed=11)
    values = np.array([d.accumulated_charge(p.charge) for d in draws])
    se = values.std() / np.sqrt(len(values))
    assert abs(values.mean() - p.solved_charge[p.grammar.start]) < 5 * se


def test_rescaling_leaves_the_output():
    g = costs()
    p = g.price()
    q = g.price(charge=7.5 * p.charge.array)
    assert np.allclose(q.probabilities.array, p.probabilities.array, rtol=1e-12)
    assert np.allclose(q.solved_charge.array, 7.5 * p.solved_charge.array, rtol=1e-12)


def test_with_shares_keeps_skeleton_and_family():
    p = mutual().price(charge=UnitCharge())
    q = p.with_shares({"B": [0.5, 2.0, 0.5]})
    assert isinstance(q.family, UnitCharge) and q.shares.row("B").tolist() == [0.5, 2.0, 0.5]
    assert np.allclose(q.charge.array, 1.0)


@pytest.mark.parametrize("make", BATTERY)
def test_recharge_one_production_cheaper(make):
    """G85: the cheaper production is drawn strictly more often, every rival strictly less."""
    p = make().price()
    g = p.grammar
    for prod in g.productions:
        q = p.recharge({prod.key: -0.7})
        assert np.isclose(q.charge[prod.key], p.charge[prod.key] * np.exp(-0.7))
        assert np.all(q.solved_charge.array <= p.solved_charge.array * (1 + 1e-12))
        row = [r.key for r in g.rule(prod.rule)]
        if len(row) == 1:
            continue
        assert q.probabilities[prod.key] > p.probabilities[prod.key]
        for key in row:
            if key != prod.key:
                assert q.probabilities[key] < p.probabilities[key]
        assert q.family is None


@pytest.mark.parametrize("make", BATTERY)
def test_recharge_of_several_productions_moves_rows_by_self_compensation(make):
    """The recharge docstring, I.36(a), (c): "P′(q|R)/P(q|R) = g(R)/g(q)" with the growth factors g = Γ̄′/Γ̄, and
    "P′(q|R) > P(q|R) iff g(q) < g(R)": at a random emphasis h on every production (not one production, where
    I.32(a) applies)."""
    rng = np.random.default_rng(11)
    g = make()
    p = g.price(shares=random_shares(g, rng))
    q = p.recharge(rng.normal(0.0, 1.0, len(g.productions)))
    r = g.prod_rule
    g_rule = q.solved_charge.array / p.solved_charge.array
    g_prod = q.solved_charge_through.array / p.solved_charge_through.array
    ratio = q.probabilities.array / p.probabilities.array
    assert np.allclose(ratio, g_rule[r] / g_prod, rtol=1e-9)
    gains = g_prod < g_rule[r] * (1 - 1e-9)
    loses = g_prod > g_rule[r] * (1 + 1e-9)
    assert np.all(ratio[gains] > 1) and np.all(ratio[loses] < 1)


def test_a_uniform_cheapening_of_the_productions_a_derivation_uses_never_lowers_it():
    """The recharge docstring, I.32(e): with U the productions a derivation t uses and γ_z = γ·e^{−z·𝟙_U}, the
    shares held, z ↦ P_z(t) is nondecreasing."""
    g = costs()
    p = g.price()
    d = p.sample(1, seed=5)[0]
    used = sorted({n.production.key for n in d.nodes()})
    at = [g.production_positions[n.production.key] for n in d.nodes()]
    def log_t(q):
        return float(np.sum(q.probabilities.log[at]))
    values = [log_t(p.recharge(dict.fromkeys(used, -z))) for z in (0.0, 0.5, 1.0, 2.0, 4.0)]
    assert all(b >= a - 1e-12 for a, b in itertools.pairwise(values))


@pytest.mark.parametrize("text, kept, limit", [
    ('R -> R | R | ""', [0], [1 / 3, 2 ** 0.5 / (3 * (1 + 2 ** 0.5)), 2 / 3 - 2 ** 0.5 / (3 * (1 + 2 ** 0.5))]),
    ('R -> R R | ""', [0], [1 / 4, 3 / 4]),
])
def test_pricing_out_by_charge_is_not_masking_at_a_rule_that_needs_the_priced_out_production(text, kept, limit):
    """The recharge docstring, III.16(d): "pricing a production out does not suppress it at a rule that cannot finish
    without it" — on R → ⟨R⟩ | ⟨R⟩ | ε with one stay kept the limit rows are (1/3, 0.1952…, 0.4714…), on
    R → ⟨R⟩⟨R⟩ (kept) | ε they are (1/4, 3/4): strictly positive on the priced-out productions."""
    g = Grammar.from_text(text)
    p = g.price(charge=np.ones(len(g.productions)))
    out = [k for k in range(len(g.productions)) if k not in kept]
    rows = [p.recharge({g.productions[k].key: h for k in out}).probabilities.array for h in (10.0, 20.0, 30.0)]
    assert np.allclose(rows[-1], limit, rtol=1e-9)
    assert np.all(rows[-1][out] > 0.1)  # the priced-out productions keep their mass


def test_display():
    p = costs().price()
    text = str(p)
    assert "spectral radius" in text and '"x"' in text and "share" in text
    assert "PricedGrammar" in repr(p)


def test_probability_accessor_and_maps():
    p = Grammar.from_text('S -> S S | "a"').price()
    assert p.probability("S", 0) == p.probabilities[("S", 0)]
    assert set(p.solved_charge) == {"S"}


def test_certificate_reports_the_bound_factor_and_the_stopping_rule():
    """The supersolution slack is stated as a bound factor; the I.D7 stopping rule halts."""
    cert = costs().price().certificate()
    assert 1.0 <= cert.upper_bound_factor < 1 + 1e-9
    assert cert.stopping_epochs is not None and cert.stopping_epochs > 0
    assert cert.stopping_tolerance == pytest.approx(cert.least_charge / 2)


def test_a_string_charge_is_a_type_error():
    with pytest.raises(WrongType, match="charge must be a ChargeFamily, an array or a mapping"):
        costs().price(charge="step")


def test_recharge_gives_a_fixed_charge_that_with_shares_keeps():
    p = costs().price()
    assert isinstance(p.family, StepCharge)
    q = p.recharge({("E", 0): -0.5})
    assert q.family is None
    r = q.with_shares({"E": [1.5, 0.5]})
    assert r.family is None and np.allclose(r.charge.array, q.charge.array)


def test_recharge_errors_speak_plainly():
    with pytest.raises(KeyError, match="recharge"):
        costs().price().recharge({("E", 9): -0.5})


def test_a_pricing_within_float_resolution_of_critical_is_refused_not_returned():
    """Every share vector is safe in exact arithmetic (G7); in float64 shares too close to a face cannot be
    told from critical, and the L0 pricing path refuses them instead of returning Γ̄ = 3.6e23 (a float limit)."""
    from scfg import SolveFailed

    g = Grammar.from_text('S -> S S | "a"')
    p = g.price(charge=UnitCharge(), shares={"S": [1.5, 0.5]})
    assert p.temper(0.5).spectral_radius() < 1                       # near, but resolvable: returned
    with pytest.raises(SolveFailed, match="too close to a face of the simplex for float64"):
        p.temper(0.02)                                               # every move inherits the refusal
    with pytest.raises(SolveFailed, match="too close to a face"):
        g.price(charge=UnitCharge(), shares={"S": [2 - 1e-14, 1e-14]})


# -- shares and the pricing output in logs ---------------------------------------------------


def test_a_share_below_the_float_range_keeps_its_digits():
    """A share of e^-800 is positive: its float view is 0, its log is exact, and the output follows."""
    g = Grammar.from_text('S -> "a" | "b" | S S')
    log_m = np.array([np.log(3.0), -800.0, -800.0])  # the third share as small; the row sums to 3
    from scfg import priced
    p = priced.price(g, None, log_shares=log_m)
    assert p.shares.array[1] == 0.0 and p.shares.log[1] == pytest.approx(-800.0)
    assert p.probabilities.array[1] == 0.0
    gbar_prod = p.solved_charge_through.array
    gbar = p.solved_charge.array[0]
    assert p.probabilities.log[1] == pytest.approx(-800.0 + np.log(gbar / (3 * gbar_prod[1])), rel=1e-14)
    assert np.isclose(p.probabilities.array[0], 1.0)
    again = p.with_shares(p.shares)
    np.testing.assert_allclose(again.probabilities.log, p.probabilities.log, rtol=1e-14)


@pytest.mark.parametrize("make", BATTERY)
def test_log_views_agree_with_the_floats(make):
    g = make()
    p = g.price(shares=random_shares(g, np.random.default_rng(4)))
    np.testing.assert_allclose(np.exp(p.shares.log), p.shares.array, rtol=1e-13)
    np.testing.assert_allclose(np.exp(p.probabilities.log), p.probabilities.array, rtol=1e-12)
    from scfg import chart
    m = chart.log_read_off(g, p.probabilities.log, p.charge.array)
    np.testing.assert_allclose(np.exp(m), p.shares.array, rtol=1e-9)


def _reaches(g) -> np.ndarray:
    """`reach[T, R]`: rule `T` reaches rule `R` (reflexive), from the references `C`."""
    C = g.references().toarray()
    k = len(g.rules)
    step = np.zeros((k, k), dtype=bool)
    np.logical_or.at(step, g.prod_rule, C > 0)
    reach = np.eye(k, dtype=bool) | step
    for _ in range(k):
        reach = reach | ((reach.astype(int) @ reach.astype(int)) > 0)
    return reach


@pytest.mark.parametrize("make", BATTERY)
def test_share_transfer_moves_the_law_as_I_39_states(make):
    """`share_transfer`, I.39(a)–(d) (`PricedGrammars.Book.ChapterI.isShareTransfer_chart_receiver_lt` through
    `PricedGrammars.Book.ChapterI.isShareTransfer_sign_prodChargeFun_sub`): at random transfers between two productions of one rule, charges held —
    the receiver up, the giver down, the rivals by `g(R)/g(r)`; every solved charge one way, strictly exactly at the
    rules reaching `R` and the productions referencing one; the largest proportional change at `R`; the other rows by
    self-compensation; no sign reversal; and, where `Γ̄(p) = Γ̄(q)`, the equality case."""
    rng = np.random.default_rng(39)
    g = make()
    p = g.price(shares=random_shares(g, rng))
    reach, r, C = _reaches(g), g.prod_rule, g.references().toarray()
    for R in range(len(g.rules)):
        row = np.flatnonzero(r == R)
        if len(row) < 2:
            continue
        ip, iq = rng.choice(row, 2, replace=False)
        delta = float(rng.uniform(0.2, 0.9)) * p.shares.array[iq]
        q = p.share_transfer(g.productions[ip].key, g.productions[iq].key, delta)
        assert np.array_equal(q.charge.array, p.charge.array)                       # charges held
        P, P2 = p.probabilities.array, q.probabilities.array
        g_rule = q.solved_charge.array / p.solved_charge.array
        g_prod = q.solved_charge_through.array / p.solved_charge_through.array
        # (a) the receiver up, the giver down, the rivals by g(R)/g(r)
        assert P2[ip] > P[ip] and P2[iq] < P[iq]
        rivals = [i for i in row if i not in (ip, iq)]
        assert np.allclose(P2[rivals] / P[rivals], g_rule[R] / g_prod[rivals], rtol=1e-10)
        through = p.solved_charge_through.array
        if abs(through[ip] - through[iq]) <= 1e-12 * through[ip]:              # (b), the equality case
            assert np.allclose(g_rule, 1.0, rtol=1e-12) and np.allclose(g_prod, 1.0, rtol=1e-12)
            assert np.allclose(P2 / P, q.shares.array / p.shares.array, rtol=1e-12)
            continue
        sign = np.sign(through[ip] - through[iq])
        assert sign == np.sign(q.solved_charge_through.array[ip] - q.solved_charge_through.array[iq])  # (d)
        # (b) every solved charge moves one way, strictly exactly where R is reached
        moved_rule = reach[:, R]
        moved_prod = (C[:, moved_rule] > 0).any(axis=1)
        assert np.allclose(g_rule[~moved_rule], 1.0, rtol=1e-12) and np.allclose(g_prod[~moved_prod], 1.0, rtol=1e-12)
        assert np.all(sign * (g_rule[moved_rule] - 1) > 0) and np.all(sign * (g_prod[moved_prod] - 1) > 0)
        # (c) the largest proportional change at R; the other rows by self-compensation
        others = np.arange(len(g.rules)) != R
        assert np.all(sign * (g_rule[R] - g_rule[others]) > 0) and np.all(sign * (g_rule[R] - g_prod) > 0)
        off = r != R
        assert np.allclose((P2 / P)[off], (g_rule[r] / g_prod)[off], rtol=1e-10)
        gains = off & (g_prod < g_rule[r] * (1 - 1e-9))
        loses = off & (g_prod > g_rule[r] * (1 + 1e-9))
        assert np.all(P2[gains] > P[gains]) and np.all(P2[loses] < P[loses])
        fixed = off & ~moved_prod
        assert np.all(sign * (P2[fixed] - P[fixed]) >= -1e-15)                     # never gains when p is cheaper


def test_share_transfer_between_equally_dear_productions_moves_only_their_row():
    """I.39(b), the equality case (`PricedGrammars.Book.ChapterI.isShareTransfer_pricing_of_eq`): when `Γ̄(p) = Γ̄(q)`, `Γ̄′ = Γ̄`, the
    rule's row moves by `m′/m` and every other row is unchanged."""
    g = Grammar.from_text('R -> T | "r"\nT -> "t" | "u" | "v"')
    p = g.price(charge={("R", 0): 1.0, ("R", 1): 2.0, ("T", 0): 2.0, ("T", 1): 2.0, ("T", 2): 5.0})
    q = p.share_transfer(("T", 0), ("T", 1), 0.4)
    assert np.allclose(q.solved_charge.array, p.solved_charge.array, rtol=1e-14)
    assert np.allclose(q.probabilities.array / p.probabilities.array, q.shares.array / p.shares.array, rtol=1e-14)


def test_share_transfer_refuses_what_is_no_transfer():
    """`share_transfer` needs two productions of one rule and `0 < δ < m_q`."""
    p = Grammar.from_text('R -> T | "r"\nT -> "t" | "u"').price()
    for args in ((("T", 0), ("T", 0), 0.5), (("T", 0), ("R", 1), 0.5), (("T", 0), ("T", 1), 0.0),
                 (("T", 0), ("T", 1), 1.0)):
        with pytest.raises(ValueError):
            p.share_transfer(*args)
