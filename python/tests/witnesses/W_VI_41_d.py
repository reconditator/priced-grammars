"""VI.41(d): an optimum of a linear objective that no law attains.

`S → ⟨A⟩ | a`, `A → b⟨A⟩ | c`; maximise `t(A → b⟨A⟩)` at expected size at most `L > 2` (a Slater point exists): `val = L − 1`,
attained only by the circulation on `A` with `N(S → ⟨A⟩) = 0` (`N(S → a) = 1`, `N(A → b⟨A⟩) = L − 1`, `N(A → c) = 0`), which
no law has. The law entering `A` with probability `ε` and leaving at rate `ε/(L − 1)` has value `L − 1 − ε` at expected size
`L`; every law that always enters `A` has value at most `L − 2`
(`PricedGrammars.Book.ChapterVI.witness_linearObjectiveGrammar_optimum_not_law`).
"""

import scfg
from scfg import Expect


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('S -> A | "a"\nA -> "b" A | "c"')


def objective() -> Expect:
    """`t(A → b⟨A⟩)`."""
    return Expect(("A", 0))


def conditions(L: float) -> list:
    """Expected size at most `L`."""
    return [Expect.total_size() <= L]


def circulation(L: float) -> dict:
    return {("S", 0): 0.0, ("S", 1): 1.0, ("A", 0): L - 1.0, ("A", 1): 0.0}


def law(L: float, eps: float) -> dict:
    """The rows entering `A` with probability `ε`, leaving at rate `ε/(L − 1)`."""
    return {"S": [eps, 1.0 - eps], "A": [1.0 - eps / (L - 1.0), eps / (L - 1.0)]}
