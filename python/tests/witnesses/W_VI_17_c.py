"""VI.17(c)'s witness: the unit chain of length `d` with `b` references per step.

Rules `R0, …, R{d−1}`, one production each: `R{k+1}` references `R{k}` `b` times and `R0` is terminal; the start
is `R{d−1}`. `n_max = 1`, `b_max = b`, productive depth `d`; at the unit charge the structural bound at the
shares `λ_sh 𝟙` attains `max bnd = (1/λ_sh) Σ_{j<d} (b/λ_sh)^j`.
"""

import scfg


def grammar(d: int, b: int) -> scfg.Grammar:
    lines = [f"R{k} -> " + " ".join([f"R{k - 1}"] * b) for k in range(d - 1, 0, -1)]
    lines.append('R0 -> "t"')
    return scfg.Grammar.from_text("\n".join(lines))


def attained(d: int, b: int, lam: float) -> float:
    """`(n_max/λ_sh) Σ_{j<d} (b_max n_max/λ_sh)^j` at `n_max = 1`."""
    return (1.0 / lam) * sum((b / lam) ** j for j in range(d))
