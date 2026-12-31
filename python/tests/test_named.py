"""The named-law install (I.D21, I.35; `scfg/named.py`): normaliser, rows, size verdict, shares;
its two refusals; zero weights read on the support skeleton; every Lean name cited resolves."""

import pathlib
import re

import lean_index
import numpy as np
import pytest
from structure_oracle import random_shares

import scfg
from grammars import BATTERY
from scfg import Grammar, Refused, UnitCharge, bases, named
from scfg.priced import price


def _unit(g):
    return np.ones(len(g.productions))


@pytest.mark.parametrize("make", BATTERY)
def test_a_pricings_own_rows_name_it_and_the_door_returns_its_shares(make):
    """A proper subcritical law is the named law of its own rows (Z = 1, I.35(a)); the install reads back the
    pricing's shares (I.35(b): exactly one share vector prices to it)."""
    g = make()
    p = g.price(shares=random_shares(g, 5))
    out = named.install_named_law(g, p.probabilities.log, p.charge.array)
    assert out.kept is None
    np.testing.assert_allclose(out.law.log_tree_total.log, 0.0, atol=1e-12)
    np.testing.assert_allclose(out.law.log_rows, p.probabilities.log, atol=1e-12)
    np.testing.assert_allclose(np.exp(out.log_shares), p.shares.array, rtol=1e-9)
    assert out.law.size is not None and out.law.size.route in ("post-fixed point", "subcritical law")


@pytest.mark.parametrize("make", BATTERY)
def test_a_scaled_table_names_the_same_law_and_its_mass_is_the_partition(make):
    """The table `P^0.7` names a proper law (rows `ω Π Z^c / Z`, `partitionRows_apply`): its rows sum to
    one, and the pricing at the returned shares reproduces them (I.35(b))."""
    g = make()
    p = g.price(shares=random_shares(g, 9))
    log_w = 0.7 * p.probabilities.log  # P^0.7: a named law (an escort when admissible)
    try:
        out = named.install_named_law(g, log_w, p.charge.array)
    except Refused:
        return  # past the escort's abscissa of convergence: refused as normaliser infinite or undecided
    rows = np.exp(out.law.log_rows)
    np.testing.assert_allclose(np.bincount(g.prod_rule, rows), 1.0, rtol=1e-10)
    q = price(g, p.resolved_charge, log_shares=out.log_shares)
    np.testing.assert_allclose(q.probabilities.array, rows, rtol=1e-8, atol=1e-300)


def test_post_fixed_point_certifies_the_size_at_some_x_above_one():
    """I.35(c): `S → S S | a` at `ω = (0.4, 0.6)` is subcritical; the tree system at `x ω` has a finite
    certified least solution for an `x > 1` below `1/√0.96`."""
    g = Grammar.from_text('S -> S S | "a"')
    out = named.install_named_law(g, np.log([0.4, 0.6]), _unit(g))
    assert out.law.size.route == "post-fixed point"
    assert 1 < out.law.size.x < 1 / np.sqrt(0.96)


def test_refused_normaliser_infinite():
    """I.35(a) (PricedGrammars.Book.ChapterI.namedLaw_normalizable): where the sum of the weights diverges, no law is named."""
    g = Grammar.from_text('S -> S S | "a"')
    with pytest.raises(Refused, match="normaliser infinite"):
        named.install_named_law(g, np.log([0.6, 0.6]), _unit(g))


def test_refused_infinite_expected_size_at_the_witness():
    """I.35(f)'s witness (PricedGrammars.Book.ChapterI.witness_doubleStayExitGraph_chart_ne_namedRows): `R → ⟨R⟩⟨R⟩ | ε` at `ω = (1/2, 1/2)` has `Z = 1` but is critical: the
    size-weighted total is infinite and no share vector prices to it. The floats cannot certify a
    critical system finite, so the refusal is `Undecided` (a `Refused`) naming the infinite size."""
    g = Grammar.from_text('R -> R R | ""')
    with pytest.raises(Refused, match="infinite expected size") as err:
        named.install_named_law(g, np.log([0.5, 0.5]), _unit(g))
    assert "I.35(c), (f)" in str(err.value)


def test_zero_weights_are_read_on_the_support_skeleton():
    """I.35(e): a zero weight removes its production; the shares are those of the support skeleton
    (preconditioned at the start), and the pricing there reproduces the named law's rows."""
    g = Grammar.from_text('S -> A | B\nA -> "a" A | "x"\nB -> "b"')
    log_w = np.log([0.5, 0.5, 0.3, 0.6, 1.0])
    log_w[1] = -np.inf  # S -> B: zero weight; B becomes unreachable and is pruned
    out = named.install_named_law(g, log_w, _unit(g))
    support = out.grammar
    assert len(support.productions) == 3 and "B" not in support.rules
    assert list(out.kept) == [0, 2, 3]
    # the named law on the support: Z_A = 0.6 / (1 − 0.3), so the rows of A are (0.3, 0.7), S's is (1)
    np.testing.assert_allclose(np.exp(out.law.log_rows), [1.0, 0.3, 0.7], rtol=1e-12)
    q = price(support, UnitCharge(), log_shares=out.log_shares)
    np.testing.assert_allclose(q.probabilities.array, [1.0, 0.3, 0.7], rtol=1e-10)
    assert np.all(np.isfinite(out.log_shares))


def test_zero_weights_with_a_stuck_rule_are_refused():
    """I.35(e)'s hypothesis: a rule the start reaches with no derivation of positive weight."""
    g = Grammar.from_text('S -> "s" S | "x"')
    with pytest.raises(Refused, match="normaliser zero"):
        named.install_named_law(g, np.array([0.0, -np.inf]), _unit(g))


def test_routed_sites_agree_with_the_door():
    """The escort and the flat base are the named-law install's instances: their shares are the helper's."""
    g = Grammar.from_text('S -> S S | "a" | "b"')
    p = g.price(shares={"S": [0.5, 1.2, 1.3]})
    e = p.escort(1.3)
    out = named.install_named_law(g, 1.3 * p.probabilities.log, p.charge.array)
    np.testing.assert_allclose(e.shares.array, np.exp(out.log_shares), rtol=1e-12)
    f = bases.FlatBase(0.2).build(g)
    out = named.install_named_law(g, np.full(3, np.log(0.2)), np.ones(3))
    np.testing.assert_allclose(f.shares.array, np.exp(out.log_shares), rtol=1e-12)


# ------------------------------------------------------------------------------------------ the Lean cited


ROUTED = ["named.py", "moves/laws.py", "measure/maxent.py", "flat.py", "bases.py", "structure/mask.py",
          "finishing.py", "chart.py"]


def test_cited_lean_names_resolve():
    """Every full Lean name cited by the named-law install and its routed sites names a shipped declaration."""
    index = lean_index.tree_index_or_skip()

    names = {line.split("\t")[1] for line in index.read_text(encoding="utf-8").splitlines() if line.count("\t") >= 2}
    names |= lean_index.book_declarations(index.parent.parent / "Book")  # the statement layer's theorems
    root = pathlib.Path(scfg.__file__).resolve().parent
    cited = set()
    for rel in ROUTED:
        cited |= set(re.findall(r"PricedGrammars(?:\.[A-Za-z_][A-Za-z0-9_']*)+",
                                (root / rel).read_text(encoding="utf-8")))
    assert len(cited) >= 15, sorted(cited)
    assert not (cited - names), sorted(cited - names)


def test_cited_lean_tokens_resolve():
    """Every Lean-shaped backticked token of two or more dotted components in the named-law install and its routed
    sites (short forms included) resolves in the index: a full name, or the dotted suffix of exactly one
    entry (`lean_index.scan`)."""
    root = pathlib.Path(scfg.__file__).resolve().parent
    found = lean_index.scan([root / rel for rel in ROUTED])
    if found is None:
        pytest.skip(lean_index.SKIP_REASON)
    missing, cited = found
    assert cited >= 15, cited
    assert not missing, missing
