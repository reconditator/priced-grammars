"""VI.23: `A → ⟨A⟩⟨B⟩ | ε`, `B → ⟨A⟩ | ε` at the unit charge; the conditioning near criticality is not a
function of `ρ`.

The output rows `(a, 1 − a)` at `A` and `(b, 1 − b)` at `B` (pricing outputs, entered by the chart) give the mean
matrix `[[a, a], [b, 0]]`. Curve one, `a = 2/3 − e`, `b = (1 − e)/(2 − 3e)`: `ρ = 1 − e`, the second eigenvalue
held at `−1/3`; `cond(∇²Obj)` stays bounded while `‖(I − M)⁻¹‖` diverges. Curve two, `a = 1 − e − e²`,
`b = e²(1 − e)/(1 − e − e²)`: `ρ = 1 − e` and `cond(∇²Obj)·(1 − ρ)⁴ → 1/4`.
"""

import scfg


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('A -> A B | ""\nB -> A | ""')


def curve_one(e: float) -> tuple[float, float]:
    return 2.0 / 3.0 - e, (1.0 - e) / (2.0 - 3.0 * e)


def curve_two(e: float) -> tuple[float, float]:
    return 1.0 - e - e * e, e * e * (1.0 - e) / (1.0 - e - e * e)


def priced(a: float, b: float):
    return grammar().import_probabilities({"A": [a, 1.0 - a], "B": [b, 1.0 - b]}, charge=scfg.UnitCharge())
