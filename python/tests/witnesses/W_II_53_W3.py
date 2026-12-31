"""II.53's witness W3, the boundary outside the domain: `s → ⟨s⟩ | e`.

`Z(θ) = e^{θ_e}/(1 − e^{θ_stay})` when `θ_stay < 0`, infinite otherwise: `D_s = {θ_stay < 0}` is open, a linear
grammar (II.53-W3).
"""

import math

import scfg


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('s -> s | "e"')  # production 0 the stay, 1 the exit


def total(theta_stay: float, theta_exit: float) -> float:
    return math.exp(theta_exit) / (1 - math.exp(theta_stay)) if theta_stay < 0 else math.inf
