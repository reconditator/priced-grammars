"""`measure.strings`, parts of `parse_by_theorem` and `structure.yield_cycles`: arguments, bodies and
refusals (the numbers of VII.57 are in `tests/guarantees/test_g104_strings.py`)."""

import math

import numpy as np
import pytest

from scfg import Grammar, InvalidArgument, Refused, WrongType
from scfg.grammar import Ref
from scfg.measure import (
    ambiguous_upto,
    posteriors_agree,
    same_string_law,
    string_divergence,
    string_entropy,
    strings,
    word_mass,
)
from scfg.parse_by_theorem import chain_rule, parse_count, parse_entropy, parse_surprisal, word_of
from scfg.structure import nullable_rules, yield_neutral_cycles


def test_word_of_reads_the_bodies():
    g = Grammar.from_text('s -> A B\nA -> "a"\nB -> "b"')
    d = g.price().sample(1, seed=0)[0]
    assert word_of(d) == ("a", "b")
    swapped = {("s", 0): [Ref("B"), "x", Ref("A")]}
    assert word_of(d, swapped) == ("b", "x", "a")
    p = g.price()
    assert parse_count(g, ["b", "x", "a"], swapped) == 1 and parse_count(g, ["a", "b"], swapped) == 0
    assert chain_rule(p, d, swapped).residual == pytest.approx(0.0, abs=1e-12)
    assert parse_surprisal(p, d, swapped) == pytest.approx(0.0, abs=1e-12)
    assert word_mass(p, ["b", "x", "a"], swapped) == pytest.approx(1.0)
    # a body that spells nothing: the step through it is yield-neutral once its other references are nullable
    assert yield_neutral_cycles(Grammar.from_text('s -> s | "a"'), {("s", 0): [Ref("s"), "t"]}) == ()


def test_refusals_and_zero_cases():
    g = Grammar.from_text('s -> "a" s | "b"')
    p = g.price()
    assert parse_count(g, ["c"]) == 0 and word_mass(p, ["c"]) == 0.0
    with pytest.raises(Refused):
        parse_entropy(p, ["c"])
    with pytest.raises(Refused):
        posteriors_agree(p, p, ["c"])
    with pytest.raises(InvalidArgument):
        string_entropy(p, n=0, size=0)
    with pytest.raises(InvalidArgument):
        string_entropy(p, n=-1)
    with pytest.raises(InvalidArgument):
        ambiguous_upto(g, 30, limit=10)
    with pytest.raises(WrongType):
        parse_count(object(), ["a"])
    with pytest.raises(WrongType):
        word_mass(g, ["a"])
    q = Grammar.from_text('s -> "a" s | "b" | B\nB -> "b"').price()
    with pytest.raises(InvalidArgument):
        posteriors_agree(p, q, ["b"])  # different span skeletons
    s = string_entropy(p, n=0)
    assert math.isnan(s.estimate) and s.lower is None and s.draws == 0


def test_a_word_past_the_largest_length_is_refused_before_it_is_parsed(monkeypatch):
    p = Grammar.from_text('s -> s s | "a"').price()
    longest = max(len(d.tokens) for d in p.sample(50, seed=1))
    assert string_entropy(p, n=50, seed=1, max_length=longest) == string_entropy(p, n=50, seed=1)
    assert string_divergence(p, p, n=50, seed=1, max_length=longest).estimate == pytest.approx(0.0, abs=1e-12)
    monkeypatch.setattr(strings, "_form", None)  # nothing is parsed
    for measured in (lambda n: string_entropy(p, n=50, seed=1, max_length=n),
                     lambda n: string_divergence(p, p, n=50, seed=1, max_length=n)):
        with pytest.raises(Refused, match=f"has {longest} tokens"):
            measured(longest - 1)


def test_nullable_rules():
    g = Grammar.from_text('s -> A B | "x"\nA -> ε | "a"\nB -> A A\nC -> "c"\nD -> C')
    assert nullable_rules(g) == ("s", "A", "B")
    assert yield_neutral_cycles(g) == ()


def test_string_divergence_at_a_mask_pricing():
    g = Grammar.from_text('s -> "a" | "b"')
    p = g.price()
    from scfg.estimation import install
    q = install(p, np.array([2.0, 0.0])).priced  # q spells only "a"
    s = string_divergence(q, p, n=0, size=2)  # q is the mask pricing: KL(Q ‖ P) finite
    assert s.lower == pytest.approx(math.log(2)) and s.upper == pytest.approx(math.log(2))
    check = same_string_law(p, q, 2)
    assert not check.same and check.word == ("a",) and check.masses == pytest.approx((0.5, 1.0))
    s = string_divergence(p, q, n=20, seed=1, size=2)  # P charges "b", which Q cannot spell
    assert s.derivation_divergence == math.inf and math.isnan(s.estimate) and s.lower == s.upper == math.inf
