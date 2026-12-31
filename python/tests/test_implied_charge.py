"""The implied charge: `priced.implied_charge` and its share-accounting check, against I.15(b): the pricing
data map (γ, m) ↦ (Γ̄, Γ̄(·), m) is a bijection onto share-accounted data with inverse γ_imp."""

import re

import numpy as np
import pytest

import scfg
from grammars import BATTERY, expression
from scfg.priced import implied_charge


def random_shares(g, rng):
    w = np.exp(rng.normal(0.0, 1.0, len(g.productions)))
    return w * g.n[g.prod_rule] / np.bincount(g.prod_rule, w)[g.prod_rule]


@pytest.mark.parametrize("make", BATTERY)
def test_implied_charge_of_a_pricing_is_its_charge(make):
    """I.15(b), injectivity: the data of a pricing at (γ, m) is share-accounted and its implied charge is γ."""
    g = make()
    rng = np.random.default_rng(0)
    for _ in range(3):
        gamma = np.exp(rng.uniform(-3, 3, len(g.productions)))
        p = g.price(charge=gamma, shares=random_shares(g, rng))
        c = implied_charge(g, p.solved_charge, p.solved_charge_through, p.shares.array)
        assert np.allclose(c.array, gamma, rtol=1e-11)
        assert set(c) == {q.key for q in g.productions}


@pytest.mark.parametrize("make", BATTERY)
def test_share_accounted_data_is_the_pricing_of_its_implied_charge(make):
    """I.15(b), surjectivity: share-accounted data built WITHOUT a solve — Γ̄(·) > 0 chosen per production, Γ̄ the
    share-weighted harmonic mean, only the data with a positive implied charge kept — is the pricing at (γ_imp, m):
    the solve at the handed-back charge returns Γ̄ and Γ̄(·)."""
    g = make()
    rng = np.random.default_rng(1)
    kept = 0
    for _ in range(200):
        guess = np.exp(rng.uniform(-1, 2, len(g.rules)))
        m = random_shares(g, rng)
        through = g.C_sparse @ guess + np.exp(rng.uniform(-2, 1, len(g.productions)))
        x = g.n / np.bincount(g.prod_rule, m / through)  # the harmonic identity holds exactly; γ_imp > 0 is tried
        try:
            c = implied_charge(g, x, through, m)
        except scfg.Refused:
            continue
        kept += 1
        p = g.price(charge=c, shares=m)
        assert np.allclose(p.solved_charge.array, x, rtol=1e-9)
        assert np.allclose(p.solved_charge_through.array, through, rtol=1e-9)
        if kept >= 3:
            break
    assert kept >= 1


def test_the_validity_check_names_each_failed_clause():
    """I.D10 clause by clause: non-positive Γ̄, non-positive Γ̄(·), a non-share vector, a broken harmonic identity
    and a non-positive implied charge are each refused, the message naming the clause."""
    g = expression()
    p = g.price()
    x, through, m = p.solved_charge.array, p.solved_charge_through.array, p.shares.array
    cases = [
        ((-x, through, m), "Γ̄(R)"),
        ((x, -through, m), "Γ̄(p)"),
        ((x, through, 2 * m), "share vector"),
        ((1.1 * x, through, m), "harmonic"),
    ]
    for args, word in cases:
        with pytest.raises(scfg.Refused, match=re.escape(word)):
            implied_charge(g, *args)
    # a positive harmonic Γ̄ whose references outweigh Γ̄(·): the implied charge is negative somewhere
    small = 0.5 * through * np.where(g.C_sparse @ x > 0, 1e-3, 1.0)
    harmonic = g.n / np.bincount(g.prod_rule, m / small)
    with pytest.raises(scfg.Refused, match="implied charge"):
        implied_charge(g, harmonic, small, m)


def test_implied_charge_reads_names():
    """`gbar_rule` as `{rule: v}` (or the pricing's `NamedArray`), `gbar_prod` and `m` as maps by production key."""
    g = expression()
    p = g.price(charge=np.linspace(0.5, 2.0, len(g.productions)))
    by_name = implied_charge(g, dict(p.solved_charge), dict(p.solved_charge_through), dict(p.shares))
    assert np.allclose(by_name.array, p.charge.array, rtol=1e-12)
