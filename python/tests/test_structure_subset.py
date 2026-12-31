"""Determinisation by the subset construction (VII.D10, VII.59; VII.53, determinisation): the subset automaton of a
nondeterministic bottom-up automaton evaluates every derivation to the set of states carrying a run, accepts
exactly where an accepting state does, and CONSTRAIN takes it as any automaton."""

import itertools

import pytest
from structure_oracle import upto

from scfg import Grammar
from scfg.errors import InvalidArgument
from scfg.structure import Constrain, Law, acceptance_probability, subset_automaton
from scfg.structure.automaton import run


def _runs(transitions, states, d):
    """The states from which the nondeterministic automaton has a run on `d` (by brute force)."""
    kids = [_runs(transitions, states, c) for c in d.children]
    out = set()
    for choice in itertools.product(*kids):
        out |= set(transitions(d.production, choice))
    return out


def _guess_a_letter(p, kids):
    """Nondeterministic: a node guesses whether its subtree holds the token `a` ("yes") — a leaf `a` must say
    yes, any node may say yes when some child says yes, and "no" only when no child says yes and it emits no
    `a`; the guess "maybe" is always allowed."""
    out = {"maybe"}
    if "a" in p.body or "yes" in kids:
        out.add("yes")
    elif all(k != "yes" for k in kids):
        out.add("no")
    return out


GRAMMAR = 's -> A s | B\nA -> "a" | "b"\nB -> "c" | A B'


def test_subset_automaton_reads_the_runs():
    """VII.53, determinisation: at every derivation the subset automaton's state is the set of states with a
    run, and it accepts exactly the derivations where an accepting state has one."""
    g = Grammar.from_text(GRAMMAR)
    states = ("yes", "no", "maybe")
    det = subset_automaton(states, _guess_a_letter, {"yes"})
    assert len(det.states) == 8
    for d in upto(g, 6):
        want = _runs(_guess_a_letter, states, d)
        assert run(det, d) == frozenset(want)
        assert det.accepts(run(det, d)) == ("yes" in want) == ("a" in d.tokens)


def test_declared_states_from_the_grammar():
    """Given the grammar, only the attained subsets are declared; CONSTRAIN by the subset automaton is the
    condition "a token `a` occurs", whose acceptance probability it reads."""
    g = Grammar.from_text(GRAMMAR)
    p = g.price()
    det = subset_automaton(("yes", "no", "maybe"), _guess_a_letter, {"yes"}, grammar=g)
    assert set(det.states) <= set(subset_automaton(("yes", "no", "maybe"), _guess_a_letter, {"yes"}).states)
    change = Constrain(det).apply(p, Law())
    accept = acceptance_probability(p, det)
    sampled = list(p.sample(4000, seed=5))
    frac = sum("a" in d.tokens for d in sampled) / len(sampled)
    assert abs(frac - accept) < 4 * (accept * (1 - accept) / len(sampled)) ** 0.5
    for t in change.priced.sample(50, seed=1):
        assert "a" in change.back(t).tokens


def test_refusals():
    with pytest.raises(InvalidArgument):
        subset_automaton(("x",), lambda p, k: {"x"}, {"y"})
    with pytest.raises(InvalidArgument):
        subset_automaton(tuple(range(20)), lambda p, k: set(), {0})
