"""W-VI.39(c): a supercritical environment whose conditioned law keeps a critical component.

THE PATH WITNESS (`PricedGrammars.Book.ChapterVI.witness_pathDependentWallGrammar_path_dependent_limits`):
`S → ⟨A⟩ | ⟨B⟩ | s` with probability `r` on `⟨A⟩` and on `⟨B⟩`, `A → ⟨A⟩⟨A⟩ | a`, `B → ⟨B⟩⟨B⟩ | b`, critical at the stay
rows `(1/2, 1/2)` (two maximal critical components for `S`), approached at the unit charge along the stay rows
`(1/2 − ε_A, 1/2 − ε_B)`: along `(ε_A, ε_B) = (ε, ε)`, `(ε, ε²)`, `(ε, 2ε)`, `ε ↓ 0`, the shares at `S` (in the order
`⟨A⟩`, `⟨B⟩`, `s`) tend to `(3/2, 3/2, 0)`, `(0, 3, 0)`, `(2, 1, 0)`, while `A` and `B` tend to `(2, 0)` on every path.
By hand at the unit charge: `Γ̄(A) = 1/(2ε_A)`, `Γ̄(B) = 1/(2ε_B)`, `Γ̄(S) = r(2 + Γ̄(A) + Γ̄(B)) + 1 − 2r`, the share
of `S → ⟨A⟩` is `3r(1 + Γ̄(A))/Γ̄(S)`.

THE STACKED GRAMMAR (the book's case `q_s < 1` of VI.39(c), a hand-built grammar beside the battery, which has no
shape with a branching component above another): `S → ⟨S⟩⟨S⟩ | ⟨A⟩ | ⟨T⟩`, `A → ⟨A⟩⟨A⟩ | a`, `T → ⟨T⟩⟨T⟩ | t` with
`Q^env = S (0.6, 0.2, 0.2), A (1/2, 1/2), T (0.3, 0.7)`. By hand: `A` is critical and finishes with probability one, `T` is
subcritical, `S` is supercritical (`2·0.6 > 1`); `q_S` is the least root of `0.6q² − q + 0.4 = 0`, `q_S = 2/3`; the
conditioned law `Q_fin = S (0.4, 0.3, 0.3), A (1/2, 1/2), T (0.3, 0.7)` keeps the critical component `{A}`, which is
the one maximal critical component for `S`; the wall direction is `y = (y_S, y_A, y_T) = (3/2, 1, 0)` (`y_A` the
Perron vector, `y_T = 0`, `y_S = 0.8 y_S + 0.3 y_A`); the limits of VI.39(c) at the unit charge are: at `T` the
read-off `(1.44, 0.56)` (`Γ̄(T) = 2.5`), at `A` the size-biased shares `(2, 0)`, at `S` the wall shares
`(2.4, 0.6, 0)`.
"""

import numpy as np

import scfg

PATH_TEXT = 'S -> A | B | "s"\nA -> A A | "a"\nB -> B B | "b"'
PATHS = {  # (ε_A, ε_B) as functions of ε, and the limit of the shares at S
    "(e,e)": (lambda e: (e, e), (1.5, 1.5, 0.0)),
    "(e,e^2)": (lambda e: (e, e * e), (0.0, 3.0, 0.0)),
    "(e,2e)": (lambda e: (e, 2 * e), (2.0, 1.0, 0.0)),
}
STAY_LIMIT = (2.0, 0.0)


def path_grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text(PATH_TEXT)


def path_law(r: float, eps_a: float, eps_b: float) -> np.ndarray:
    """The rows `S (r, r, 1 − 2r)`, `A (1/2 − ε_A, 1/2 + ε_A)`, `B (1/2 − ε_B, 1/2 + ε_B)`."""
    return np.array([r, r, 1 - 2 * r, 0.5 - eps_a, 0.5 + eps_a, 0.5 - eps_b, 0.5 + eps_b])


def path_shares_at_S(r: float, eps_a: float, eps_b: float) -> np.ndarray:
    """The read-off at `S` at the unit charge, by hand."""
    ga, gb = 1 / (2 * eps_a), 1 / (2 * eps_b)
    gs = r * (2 + ga + gb) + 1 - 2 * r
    return 3 * np.array([r * (1 + ga), r * (1 + gb), 1 - 2 * r]) / gs


STACKED_TEXT = 'S -> S S | A | T\nA -> A A | "a"\nT -> T T | "t"'
STACKED_LAW = np.array([0.6, 0.2, 0.2, 0.5, 0.5, 0.3, 0.7])
STACKED_FINISHING = np.array([2 / 3, 1.0, 1.0])
STACKED_CONDITIONED = np.array([0.4, 0.3, 0.3, 0.5, 0.5, 0.3, 0.7])
STACKED_DIRECTION = np.array([1.5, 1.0, 0.0])
STACKED_LIMITS = np.array([2.4, 0.6, 0.0, 2.0, 0.0, 1.44, 0.56])  # at the unit charge


def stacked_grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text(STACKED_TEXT)
