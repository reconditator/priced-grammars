"""MASK and UNMASK (VII.D8; `structure/mask.py`): round trips, refusals, orphans, the law
given the mask, the conditioned rows in logs."""

import numpy as np
import pytest
from structure_oracle import assert_same, attempt, derivations, probability, random_shares

import scfg
from grammars import BATTERY, acyclic, chain, costs, expression
from scfg import Grammar, Refused
from scfg.structure import Equal, Law, Mask
from scfg.structure.mask import kept_probabilities

# -- MASK and UNMASK (VII.D8) ---------------------------------------------------------


@pytest.mark.parametrize("make", BATTERY)
def test_mask_then_unmask_returns_the_priced_grammar(make):
    """Every admissible single mask, at kept shares: unmask returns the skeleton, the shares and the
    pricing exactly (G59, VII.37(a)); the shares sum to the survivors' count (G9)."""
    g = make()
    p = g.price(shares=random_shares(g, 1))
    tried = 0
    for q in g.productions:
        try:
            change = p.mask([q.key])
        except Refused:
            continue
        tried += 1
        new = change.priced.grammar
        assert q.key not in change.correspondence.values()
        rows = np.bincount(new.prod_rule, change.priced.shares.array, minlength=len(new.rules))
        np.testing.assert_allclose(rows, new.n)
        assert_same(change.undo().priced, p)
        assert_same(change.undo(Equal()).priced, g.price())
    assert tried >= 1


def test_mask_refused_with_the_gate_reason():
    g = chain()
    with pytest.raises(Refused, match=r"gate.*not productive"):
        g.price().mask([("S", 1)])  # S -> "s" S alone never finishes


def test_mask_prunes_and_reports_orphans_and_unmask_restores_them():
    g = Grammar.from_text('''
        S -> A "x" | "b" | "c"
        A -> "a1" | "a2" | A "a3"
    ''')
    p = g.price(shares={"S": [1.5, 1.0, 0.5], "A": [0.4, 1.2, 1.4]})
    change = p.mask([("S", 0)])
    assert change.pruned == ("A",) and change.record.pruned == ("A",)
    assert change.priced.shares.row("S").tolist() == pytest.approx([4 / 3, 2 / 3])  # (1, 1/2) rescaled to 2
    back = change.undo()
    assert_same(back.priced, p)
    assert back.change.describe() == "Unmask"
    assert back.inverse() == Mask([("S", 0)])


def test_mask_law_is_the_old_law_given_the_mask():
    """LAW: the pricing of the masked grammar is the old law conditioned on using only kept
    productions (VII.D20, VII.35(c)), checked derivation by derivation on a finite grammar."""
    g = acyclic()
    p = g.price(shares=random_shares(g, 3))
    change = Mask([("A", 0), ("B", 2)]).apply(p, Law())
    q = change.priced
    kept = {old[0] for old in change.correspondence.values()}
    old_all = [d for n in range(1, 4) for d in derivations(g, n)]
    old_kept = [d for d in old_all if all(node.production.key in kept for node in d.nodes())]
    mass = sum(probability(p, d) for d in old_kept)
    new_all = [d for n in range(1, 4) for d in derivations(q.grammar, n)]
    assert len(new_all) == len(old_kept)
    got = sorted(probability(q, d) for d in new_all)
    want = sorted(probability(p, d) / mass for d in old_kept)
    np.testing.assert_allclose(got, want, rtol=1e-10)


@pytest.mark.parametrize("make", BATTERY)
def test_mask_law_is_a_conditioning_on_every_shape(make):
    """At LAW, every kept derivation's probability is its old probability times one constant, 1/P(kept)."""
    g = make()
    p = g.price(shares=random_shares(g, 8))
    for q in g.productions:
        change = attempt(lambda: Mask([q.key]).apply(p, Law()))
        if change is None:
            continue
        new = change.priced
        ratios = []
        for n in range(1, 6):
            for d in derivations(new.grammar, n)[:40]:
                old_nodes = [change.correspondence[node.production.key][0] for node in d.nodes()]
                old = float(np.prod([p.probabilities[k] for k in old_nodes]))
                ratios.append(probability(new, d) / old)
        np.testing.assert_allclose(ratios, ratios[0], rtol=1e-9)
        assert ratios[0] >= 1


def test_estimate_masks_through_the_mask_change():
    """ESTIMATE prices a closed share vector by its MASK; the change undoes it."""
    g = Grammar.from_text('''
        S -> A "x" | "b" | "c"
        A -> "a1" | "a2"
    ''')
    corpus = [scfg.Derivation(g.production("S", 1))] * 3 + [scfg.Derivation(g.production("S", 2))]
    fit = scfg.estimate(g, corpus)
    assert fit.masked == (("S", 0),) and fit.pruned == ("A",)
    assert isinstance(fit.change.change, Mask)
    assert fit.change.undo().priced.grammar == g


def test_unmask_applies_only_to_its_masks_result():
    p = costs().price()
    change = p.mask([("F", 2)])
    with pytest.raises(Refused, match="only to the grammar its change produced"):
        change.inverse().apply(expression().price())


def test_fixed_charge_is_carried_and_restored():
    """A fixed positive charge (a re-charge) is carried along the correspondence; unmask restores the
    masked production's value from the record."""
    p = costs().price().recharge({("F", 1): -0.7, ("T", 0): 0.3})
    assert p.family is None
    change = p.mask([("F", 1)])
    for new, (old,) in change.correspondence.items():
        assert change.priced.charge[new] == p.charge[old]
    assert_same(change.undo().priced, p)


@pytest.mark.parametrize("make", BATTERY)
def test_conditioned_rows_in_logs_are_the_kept_probability_formula(make):
    """`Q Π β^c / β(R)` read in logs equals the product form wherever the floats hold it."""
    from scfg.structure.mask import conditioned_rows, kept_probabilities

    g = make()
    Q = g.price().probabilities.array.copy()
    Q[np.argmax(g.n[g.prod_rule] > 1)] = 0.0  # a production of a rule with a rival, masked
    beta = kept_probabilities(g, Q)
    with np.errstate(invalid="ignore", divide="ignore"):
        direct = Q * np.prod(beta[None, :] ** g.C, axis=1) / beta[g.prod_rule]
    ok = beta[g.prod_rule] > 0
    np.testing.assert_allclose(conditioned_rows(g, Q)[ok], direct[ok], rtol=1e-12, atol=1e-300)


def test_law_across_a_mask_keeps_a_probability_below_the_float_range():
    """The carried law is read in logs: a production at e^-800 stays in the masked grammar
    with its probability, where the float rows would have divided zero by zero."""
    from scfg import priced
    from scfg.structure import Law

    g = Grammar.from_text('S -> "a" | "b" | "c" | S S')
    p = priced.price(g, None, log_shares=np.array([np.log(4.0), -800.0, -800.0, -800.0]))
    q = p.mask([("S", 2)], shares=Law()).priced
    assert q.probabilities.array[1] == 0.0
    shift = q.probabilities.log[0] - p.probabilities.log[0]  # conditioning rescales each row by one factor
    np.testing.assert_allclose(q.probabilities.log[1] - p.probabilities.log[1], shift, atol=1e-9)


def test_kept_probabilities_are_one_without_a_mask_and_unmask_takes_the_change():
    p = Grammar.from_text('s -> "a" s | "b" | s s').price()
    assert np.allclose(kept_probabilities(p.grammar, p.probabilities.array), 1.0, rtol=1e-13)
    change = p.mask([("s", 2)])
    assert p.mask([("s", 2)]).priced.unmask(change).priced.grammar == p.grammar
