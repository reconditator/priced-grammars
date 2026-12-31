"""II.42(d): three proper laws on which the one visitation is read at its true value (II.42(d), witnesses).

(i) `S → ⟨S⟩⟨S⟩ | ε` at `Q = (1/2, 1/2)`: critical, `q ≡ 1`, `v^Q_S(S) = ∞`, and (b) reads `∞ = ∞ · 1/2`.
(ii) `s → ⟨s⟩⟨s⟩ | a` at `Q(stay) = 0.6`: supercritical, `q_s = 2/3`, `v^Q_s(s) = 10/3`, `t^Q_s(a) = 2 ≠ 4/3`.
(iii) `s → ⟨A⟩ | b` at `(1/2, 1/2)`, `A → ⟨A⟩ | a` at `(1, 0)`: critical, `q_A = 0`, `q_s = 1/2`,
`t^Q_s(s → ⟨A⟩) = 0 ≠ 1/4 = v^Q_s(s) · 1/2`.

Each function returns `(grammar, law)`, the law as its literal rows (a table read by a measurement, never priced).
"""

import scfg


def critical():
    return scfg.Grammar.from_text('S -> S S | ""'), {"S": [0.5, 0.5]}


def supercritical():
    return scfg.Grammar.from_text('s -> s s | "a"'), {"s": [0.6, 0.4]}


def zero_row():
    return scfg.Grammar.from_text('s -> A | "b"\nA -> A | "a"'), {"s": [0.5, 0.5], "A": [1.0, 0.0]}
