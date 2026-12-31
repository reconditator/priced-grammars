"""VI.43(b): the size tilt of the fit is not the size-constrained maximum likelihood.

`S → ⟨S⟩ | ⟨A⟩`, `A → ⟨A⟩ | a`; a corpus of `n` derivations with `n` stays at `S` and `n/3` at `A` (here `n = 3`: the
derivations `S → S → A → a`, `S → S → A → a` and `S → S → A → A → a`, stays `1, 0; 1, 0; 1, 1`). The fit has stay frequencies
`1/2`, `1/4` at every charge and expected size `10/3`; the size tilt of the fit at `x` has stays `(x/2, x/4)`, of expected size
`10/3` only at `x = 1`; there the Lagrange condition of the corpus log-likelihood on the laws of expected size `L` reads
`2 − x = 4/3 − x/3`, true only at `x = 1` (`PricedGrammars.Book.ChapterVI.witness_sizeTargetFitGrammar_size_target_fit`).
"""

import scfg

FIT_STAYS = (0.5, 0.25)
FIT_SIZE = 10 / 3
RADIUS = 2.0  # the tilt's range is 0 < x < 2


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('S -> S | A\nA -> A | "a"')


def derivation(stays_s: int, stays_a: int) -> scfg.Derivation:
    """`S` stays `stays_s` times, enters `A`, `A` stays `stays_a` times, then `a`."""
    g = grammar()
    S_stay, S_exit, A_stay, A_exit = (g.productions[k] for k in range(4))
    node = scfg.Derivation(A_exit)
    for _ in range(stays_a):
        node = scfg.Derivation(A_stay, (node,))
    node = scfg.Derivation(S_exit, (node,))
    for _ in range(stays_s):
        node = scfg.Derivation(S_stay, (node,))
    return node


def corpus() -> list:
    """`n = 3` derivations: 3 stays and 3 exits at `S`, 1 stay and 3 exits at `A`."""
    return [derivation(1, 0), derivation(1, 0), derivation(1, 1)]


def size(p: float, r: float) -> float:
    """The expected size of the rows with stays `(p, r)`: `1/(1 − p) + 1/(1 − r)`."""
    return 1.0 / (1.0 - p) + 1.0 / (1.0 - r)
