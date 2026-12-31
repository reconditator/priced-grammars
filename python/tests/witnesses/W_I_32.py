"""W-I.32: `S → ⟨T⟩⟨R⟩`, `T → ⟨R⟩ | a`, `R → b | c`, charges `1` except `100` on `R → c`, equal shares (I.32′;
`PricedGrammars.Book.ChapterI.witness_rechargeDerivationGrammar_derivation_values`, `PricedGrammars.Book.ChapterI.witness_rechargeDerivationGrammar_cutCharge_lowers`, `PricedGrammars.Book.ChapterI.witness_rechargeDerivationGrammar_singleCharge_lowers`).

Acyclic, so every quantity is rational. The derivation `t = (S → ⟨T⟩⟨R⟩, T → a, R → b)` has `P(t) = 15050/20301`
`= 0.74134…`; cutting `R → b` to a tenth of its charge and the other two productions of `t` to `99/100` of theirs gives
`P_cut(t) = 120100000/219418199 = 0.54736…`. Cutting `R → b` alone to `x ∈ (0, 1)` lowers it too:
`P_x(t) = 100(100 + 201x)/((100 + x)(200 + 202x))`.
"""

import numpy as np

import scfg

# production order: (S,0) S→TR, (T,0) T→R, (T,1) T→a, (R,0) R→b, (R,1) R→c
CHARGE = np.array([1.0, 1.0, 1.0, 1.0, 100.0])
CUT = np.array([0.99, 1.0, 0.99, 0.1, 100.0])
T_USES = (("S", 0), ("T", 1), ("R", 0))


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('S -> T R\nT -> R | "a"\nR -> "b" | "c"')


def single(x: float) -> np.ndarray:
    """The charge with `R → b` alone re-charged to `x`."""
    return np.array([1.0, 1.0, 1.0, x, 100.0])


def priced(charge=CHARGE):
    return grammar().price(charge=np.asarray(charge, dtype=float))


def prob_t(p) -> float:
    """`P(t)`: the product of the pricing output over the three nodes of `t`."""
    return float(np.prod([p.probability(*k) for k in T_USES]))
