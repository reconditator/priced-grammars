"""SAMPLE: reproducible seeds, explicit generators, frequencies matching the pricing output."""

import numpy as np
import pytest

from grammars import BATTERY, expression
from scfg import Grammar, InvalidArgument, ScfgError, UnknownName, WrongType


def test_seed_reproducible_and_generator_accepted():
    p = expression().price()
    assert p.sample(20, seed=5) == p.sample(20, seed=5)
    rng = np.random.default_rng(5)
    first = p.sample(seed=rng)
    assert isinstance(first.text, str) and p.sample(seed=rng) is not first


@pytest.mark.parametrize("make", BATTERY)
def test_draws_are_derivations_of_the_grammar(make):
    p = make().price()
    for d in p.sample(20, seed=1):
        assert d.rule == p.grammar.start
        assert all(node.production in p.grammar.productions for node in d.nodes())


def test_root_frequencies_match_the_output():
    p = Grammar.from_text('S -> S S | "a" | "b"').price()
    roots = np.array([d.production.index for d in p.sample(20_000, seed=3)])
    for i in range(3):
        freq, prob = np.mean(roots == i), p.probability("S", i)
        assert abs(freq - prob) < 5 * np.sqrt(prob * (1 - prob) / len(roots))


def test_sample_from_another_rule():
    p = expression().price()
    assert all(d.rule == "Var" for d in p.sample(5, seed=0, rule="Var"))


def test_mean_size_is_expected_charge_at_the_unit_charge():
    from scfg import UnitCharge

    p = expression().price(charge=UnitCharge())
    sizes = np.array([d.size for d in p.sample(4000, seed=9)])
    assert abs(sizes.mean() - p.solved_charge["Exp"]) < 5 * sizes.std() / np.sqrt(len(sizes))


@pytest.mark.parametrize("seed,kind,base", [("a", WrongType, TypeError), (1.5, WrongType, TypeError),
                                             (-1, InvalidArgument, ValueError)])
def test_bad_seeds_are_named(seed, kind, base):
    with pytest.raises(kind, match="seed must be a non-negative int or a numpy Generator") as err:
        expression().price().sample(seed=seed)
    assert isinstance(err.value, base)


def test_bad_counts_and_rules():
    p = expression().price()
    with pytest.raises(InvalidArgument):
        p.sample(-1, seed=0)
    with pytest.raises(WrongType):
        p.sample("3", seed=0)
    assert p.sample(0, seed=0) == ()
    with pytest.raises(UnknownName, match="no rule 'Nope'"):
        p.sample(seed=0, rule="Nope")


def test_no_seed_is_fresh_entropy(monkeypatch):
    """Without a seed every call asks numpy for a new generator from the machine's entropy (`default_rng(None)`), and the
    draws are that generator's; the generators handed out here are seeded, by the number of the call."""
    p = Grammar.from_text('S -> S S | "a" | "b"').price()
    asked, make = [], np.random.default_rng
    monkeypatch.setattr(np.random, "default_rng", lambda seed=None: (asked.append(seed), make(len(asked)))[1])
    first, second = p.sample(50), p.sample(50)
    assert asked == [None, None] and first != second
    monkeypatch.undo()
    assert (first, second) == (p.sample(50, seed=1), p.sample(50, seed=2))


def test_rows_are_checked_before_drawing():
    """A row that does not sum to one is an error, never silently renormalised."""
    import dataclasses

    p = Grammar.from_text('S -> S S | "a"').price()
    broken = dataclasses.replace(p, probabilities=p.grammar.production_map(np.array([0.3, 0.6])))
    with pytest.raises(ScfgError, match="sums to"):
        broken.sample(seed=0)
