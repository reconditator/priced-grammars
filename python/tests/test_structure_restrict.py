"""The restriction to the productive part (VII.D8; VII.6(d), VII.9(b),(c),(e), VII.35(a),(c),(d), the
restriction; VII.38(a), the restriction; VII.42, restriction) and its reinstatement."""

import numpy as np
import pytest
from structure_oracle import SMALL, assert_same, probability, random_shares, uses

import scfg
from scfg import Grammar
from scfg.errors import Refused
from scfg.structure import Equal, Given, Keep, Law, Mask, ReinstateRestriction, Restrict
from scfg.structure.mask import kept_probabilities

TEXT = 's -> A B | "x" | C\nA -> "a" | B "b"\nB -> "c" | A A "d" B\nC -> "e" C | "f"'


def grammar():
    return Grammar.from_text(TEXT)


def test_restriction_deletes_what_cannot_finish():
    """VII.9(c), VII.6(d): masking `B → c` makes `B` unable to finish; the mask is refused, the restriction
    deletes `B` with every production referencing it (`s → A B`, `A → B b`) and prunes what is orphaned."""
    p = grammar().price()
    with pytest.raises(Refused):
        Mask([("B", 0)]).apply(p)
    r = Restrict([("B", 0)]).apply(p)
    g = r.priced.grammar
    assert g.rules == ("s", "C") and [q.body for q in g.rule("s")] == [("x",), (scfg.Ref("C"),)]
    assert set(r.record.pruned) == {"A", "B"}
    assert r.altered == {"s"} and r.unaltered_rules() == ("C",)


def test_restriction_refused_only_when_the_start_is_lost():
    """VII.6(d): refused iff `s` is deleted."""
    p = Grammar.from_text('s -> A | B\nA -> "a" A | "b"\nB -> "c"').price()
    with pytest.raises(Refused, match="start"):
        Restrict([("A", 1), ("B", 0)]).apply(p)
    assert Restrict([("A", 1)]).apply(p).priced.grammar.rules == ("s", "B")


@pytest.mark.parametrize("make", SMALL, ids=lambda m: m.__name__)
def test_identity_on_an_admissible_grammar(make):
    """On an admissible grammar with nothing masked the restriction is the identity, its record empty."""
    p = make().price(shares=random_shares(make(), 3))
    r = Restrict().apply(p)
    assert_same(r.priced, p)
    assert not r.record.deleted and not r.record.pruned


def test_reinstatement_returns_g():
    """VII.38(a), the restriction (and its pricing); VII.42, restriction: the reinstatement from
    the record returns `G` itself with every production's data; at KEEP the shares, hence the pricing."""
    g = grammar()
    p = g.price(shares=random_shares(g, 5))
    r = Restrict([("B", 0)]).apply(p)
    assert isinstance(r.inverse(), ReinstateRestriction)
    back = r.undo()
    assert_same(back.priced, p)
    eq = Restrict([("B", 0)]).apply(g.price()).undo(Equal())
    assert_same(eq.priced, g.price())
    again = back.undo()  # the reinstatement's own inverse restricts again
    assert again.priced.grammar == r.priced.grammar


def test_every_policy_hands_on_a_share_vector():
    """VII.35(a), the restriction: every policy hands on a share vector at which the result prices safely;
    a GIVEN non-share vector is refused."""
    p = grammar().price(shares=random_shares(grammar(), 7))
    for policy in (Keep(), Equal(), Law()):
        q = Restrict([("B", 0)]).apply(p, policy).priced
        assert np.allclose(np.bincount(q.grammar.prod_rule, q.shares.array), q.grammar.n)
        assert q.spectral_radius() < 1 and np.all(q.probabilities.array > 0)
    with pytest.raises(scfg.ScfgError):
        Restrict([("B", 0)]).apply(p, Given([5.0, 0.1, 1.0, 1.0]))


def test_law_is_the_conditioned_law():
    """VII.35(c), the restriction: at LAW each kept derivation has `P(τ)/P(kept)` (the law of `G` given that
    only kept productions are used), and it is the one such vector."""
    g = grammar()
    p = g.price(shares=random_shares(g, 9))
    r = Restrict([("C", 0)]).apply(p, Law())
    Q = p.probabilities.array.copy()
    Q[g.production_positions[("C", 0)]] = 0.0
    beta = kept_probabilities(g, Q)[g.start_index]
    for d in p.sample(300, seed=2):
        if uses(d, ("C", 0)):
            continue
        t = r.forward(d)
        assert probability(r.priced, t) == pytest.approx(probability(p, d) / beta, rel=1e-9)


def test_keep_and_law_agree_off_the_altered_rules():
    """VII.35(d), locality: the restriction: KEEP and LAW agree at every rule from which no altered rule is
    reachable."""
    g = Grammar.from_text('s -> A C | B | "x"\nA -> "a" A | "b"\nB -> "c" B | "d"\nC -> "e" | "f" C')
    p = g.price(shares=random_shares(g, 11))
    keep, law = Restrict([("B", 1)]).apply(p, Keep()), Restrict([("B", 1)]).apply(p, Law())
    off = keep.unaltered_rules()
    assert set(off) == {"A", "C"}
    for R in off:
        assert np.allclose(keep.priced.shares.row(R), law.priced.shares.row(R), rtol=1e-9)


def test_keep_charge_reads_the_restriction_as_a_closed_face():
    """VII.9(e): read as a restriction, the charge of `G` restricted to the kept productions is kept (no base
    solved), positive."""
    from scfg.families import DiversityCharge
    p = grammar().price(charge=DiversityCharge())
    r = Restrict([("C", 0)], keep_charge=True).apply(p)
    kept = [o[0] for o in r.correspondence.values()]
    assert np.allclose(r.priced.charge.array, [float(p.charge[k]) for k in kept])
    assert r.charging == "fixed" and np.all(r.priced.charge.array > 0)
