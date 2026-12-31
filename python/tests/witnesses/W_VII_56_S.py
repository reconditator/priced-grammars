"""VII.56(b), witness S: `s → ⟨A⟩⟨A⟩`, `A → a` at its pricing output `P ≡ 1`, the 0/1 weighting of the automaton
whose every transition goes into `0` (states `Bool`, `False` the state 0, accepting `{False}`).

The raw table reaches the copy `(A, 1)` through the child tuple `(0, 1)` of positive weight, and `(A, 1)` has total
`0` (no transition goes into `1`): the live part of the raw table is not trim, the trim part omits `(A, 1)`, `W ≡ 1`,
`Z = 1`, and the image is `P` itself.
"""

from collections.abc import Hashable, Sequence

import scfg
from scfg.structure import Automaton, Weighting

LAW = (1.0, 1.0)


class IntoZero(Automaton):
    """Every transition into the state `False` (the state 0); accepting `{False}`."""

    states = (False, True)

    def step(self, production, child_states: Sequence[Hashable]) -> Hashable:
        return False

    def accepts(self, state: Hashable) -> bool:
        return state is False

    def __repr__(self) -> str:
        return "IntoZero()"


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('s -> A A\nA -> "a"')


def priced():
    return grammar().import_probabilities(list(LAW))


def weighting() -> Weighting:
    return Weighting.of_automaton(IntoZero())
