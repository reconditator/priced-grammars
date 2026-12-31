"""Constraint automata written for the L4 tests (public interface `scfg.Automaton`: `step`, `accepts`), each with my own
exact acceptance probability under a pricing's rows (my own recursions, no library routine)."""

import l4oracle as L
import numpy as np

import scfg
from scfg import Ref


class YieldIs(scfg.Automaton):
    """The ordered yield equals `target` (tokens in body order, children's yields spliced in). The state is
    the yield while it is a substring of `target` (a yield only grows by concatenation, so any other can
    never become `target`), else the dead state `None`: finitely many states, as VII.D10 asks."""

    def __init__(self, target):
        self.target = target

    @property
    def states(self):
        t = self.target
        return tuple({t[i:j] for i in range(len(t) + 1) for j in range(i, len(t) + 1)}) + (None,)

    def step(self, production, child_states):
        if None in child_states:
            return None
        it = iter(child_states)
        y = "".join(next(it) if isinstance(x, Ref) else x for x in production.body)
        return y if y in self.target else None

    def accepts(self, state):
        return state == self.target


class Never(scfg.Automaton):
    """One state, accepts nothing."""

    states = (0,)

    def step(self, production, child_states):
        return 0

    def accepts(self, state):
        return False


class Parity(scfg.Automaton):
    """The number of nodes is even (state: size mod 2)."""

    states = (0, 1)

    def step(self, production, child_states):
        return (1 + sum(child_states)) % 2

    def accepts(self, state):
        return state == 0


class Contains(scfg.Automaton):
    """Some node applies the production `key = (rule, index)`."""

    states = (False, True)

    def __init__(self, key):
        self.key = key

    def step(self, production, child_states):
        return bool((production.rule, production.index) == self.key or any(child_states))

    def accepts(self, state):
        return bool(state)


def state_of(automaton, g, d):
    """The root state of derivation `d` (nested tuple) of grammar `g`, by the automaton's own `step`."""
    pidx = L.pindex(g)
    kids = [state_of(automaton, g, c) for c in d[2]]
    return automaton.step(g.productions[pidx[(d[0], d[1])]], kids)


def accepted(automaton, g, ds):
    return [d for d in ds if automaton.accepts(state_of(automaton, g, d))]


def exact_acceptance(automaton, g, P):
    """P(accepted) from my own closed forms for the automata here (Parity, Contains), or None."""
    ks = L.child_rules(g)
    idx = {r: i for i, r in enumerate(g.rules)}
    s = g.start_index
    if isinstance(automaton, Parity):
        eps = np.zeros(len(g.n))
        for _ in range(100000):
            new = np.zeros(len(g.n))
            for k, p in enumerate(g.productions):
                new[idx[p.rule]] += -P[k] * np.prod([eps[idx[c]] for c in ks[k]] or [1.0])
            if np.max(np.abs(new - eps)) < 1e-16:
                eps = new
                break
            eps = new
        return (1 + eps[s]) / 2
    if isinstance(automaton, Contains):
        beta = np.zeros(len(g.n))
        for _ in range(100000):
            new = np.zeros(len(g.n))
            for k, p in enumerate(g.productions):
                if (p.rule, p.index) == automaton.key:
                    continue
                new[idx[p.rule]] += P[k] * np.prod([beta[idx[c]] for c in ks[k]] or [1.0])
            if np.max(np.abs(new - beta)) < 1e-16:
                beta = new
                break
            beta = new
        return 1 - beta[s]
    return None
