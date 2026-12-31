"""VII.56(b), witness U: on witness C's `S → ⟨S⟩⟨S⟩ | a` at `P = (1/4, 3/4)`, an unreachable copy of infinite total.

States `Bool` (`False` the state 0, `True` the state 1), start weight `1` at `start` (default `False`); in state
`False` weight `1` when every child is in state `False`, `0` otherwise; in state `True` weight `4` on the stay with
both children `True` (`0` with another tuple) and `1` on the exit. The copy `(S, 1)` has total `∞`
(`z = z² + 3/4` has no real root); from state 0, `Z = 1` (`z = z²/4 + 3/4`, least root 1), `W ≡ 1`, the size-weighted
total is `P`'s expected size `2`, `(S, 1)` is not in the trim part and the image is `P` itself. From state 1
(`start=True`), `Z = ∞`: the start law vanishes and the trim part is not formed, while the raw table reaches
`(S, 1)` — the two parts differ.
"""

from scfg.structure import Weighting
from witnesses.W_VII_56_C import LAW, grammar, priced  # noqa: F401  (witness C's grammar and law)


def weight(q, p, c) -> float:
    if q:
        return (4.0 if all(c) else 0.0) if p.index == 0 else 1.0
    return 1.0 if not any(c) else 0.0


def weighting(start: bool = False) -> Weighting:
    return Weighting((False, True), lambda q: 1.0 if q == start else 0.0, weight, name="witness U")
