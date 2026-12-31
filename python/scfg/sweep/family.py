"""The size-invariant family and its truncation: a member is one factor per size class.

The family of a base with size law `p_n` is `F(P) = {Q : Q(τ) = P(τ) f_{|τ|}/Z_f}` (V.D12): the
base's law within every size, one factor per size. The `𝒥`-truncated family `F_𝒥(P)` has `f`
constant on the saturated class `L ∩ [𝒥, ∞)` (V.D16), so a member has one factor per *class*: the
attainable sizes `n < 𝒥` and, when the base reaches size `𝒥`, the saturated class. Its size
law is `q_n = p_n f_{c(n)} / Z`, its relative entropy from the base `KL(Q ‖ P) = Σ_c q_c ln(f_c/Z)`
(the within-size laws agree, V.D14), and its largest density ratio against the base is
`max_c f_c / Z` (V.29(c)).

## Implements
V.D12, V.D16 (the truncated family), the family-side formulas of V.D14 and V.29(c).

## Scope
Factors are kept as logarithms (`-inf` for an empty class of the closure); the base is read only
through its class masses `p_c`.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any

import numpy as np

from .._frozen import set_frozen
from ..errors import InvalidArgument


@dataclass(frozen=True, eq=False)
class Classes:
    """The classes of `F_𝒥(P)`: `sizes[c]` is `n` for a class `n < 𝒥`, and `𝒥` for the saturated class.

    `log_mass[c]` is the log of the base's class mass `p_c` (`p_n`, or `P(|τ| ≥ 𝒥)` at the saturated
    class — kept in logs, since that tail can lie far below the float range, as on `S → a S | b`);
    `saturated` says whether the last class is the saturated one.
    """

    frontier: int
    sizes: np.ndarray
    log_mass: np.ndarray
    saturated: bool

    def __init__(self, frontier: int, sizes: Any, log_mass: Any = None, saturated: bool = False, mass: Any = None):
        """Built from `log_mass`, or from `mass` (positive floats, taken in logs) when that is what a caller has."""
        if (log_mass is None) == (mass is None):
            raise InvalidArgument("give exactly one of log_mass and mass")
        with np.errstate(divide="ignore"):
            logs = np.array(log_mass, dtype=float) if mass is None else np.log(np.asarray(mass, dtype=float))
        set_frozen(self, frontier=int(frontier), sizes=np.array(sizes), log_mass=logs, saturated=bool(saturated))

    @property
    def mass(self) -> np.ndarray:
        """The base's mass of each class, `e^{log_mass}`."""
        return np.exp(self.log_mass)

    def index_of(self, n: np.ndarray) -> np.ndarray:
        """The class of each size in `n` (`-1` for an unattainable size below the frontier)."""
        n = np.asarray(n)
        capped = np.minimum(n, self.frontier)
        pos = np.searchsorted(self.sizes, capped)
        pos = np.minimum(pos, len(self.sizes) - 1)
        hit = self.sizes[pos] == capped
        return np.where(hit, pos, -1)


@dataclass(frozen=True, eq=False)
class Member:
    """A member of `F_𝒥(P)`: `log_factor[c] = ln f_c` per class and `log_Z = ln Z_f`.

    A factor `-inf` marks an empty class (a member of the closure `F̄(P)`, the fallback of V.D15).
    """

    classes: Classes
    log_factor: np.ndarray
    log_Z: float

    @property
    def log_class_law(self) -> np.ndarray:
        """`ln q_c = ln p_c + ln f_c − ln Z`."""
        return self.classes.log_mass + self.log_factor - self.log_Z

    @property
    def class_law(self) -> np.ndarray:
        """The member's mass of each class, `e^{log_class_law}`."""
        return np.exp(self.log_class_law)

    def log_ratio(self, n: np.ndarray) -> np.ndarray:
        """`ln(q_n / p_n) = ln f_{c(n)} − ln Z` at the sizes `n` (`-inf` where unattainable)."""
        c = self.classes.index_of(n)
        out = np.where(c >= 0, self.log_factor[np.maximum(c, 0)] - self.log_Z, -np.inf)
        return out

    @property
    def log_ratio_beyond(self) -> float:
        """`ln(q_n/p_n)` for every `n ≥ 𝒥`: the saturated class's ratio (`-inf` with no such class)."""
        if not self.classes.saturated:
            return -np.inf
        return float(self.log_factor[-1] - self.log_Z)

    @property
    def log_max_density_ratio(self) -> float:
        """`ln max_c f_c / Z`, the member's largest density ratio against the base (V.29(c))."""
        return float(np.max(self.log_factor) - self.log_Z)

    @property
    def max_density_ratio(self) -> float:
        """The largest ratio of the member's law to the base's, `e^{log_max_density_ratio}`."""
        return float(np.exp(self.log_max_density_ratio))

    def log_max_density_ratio_from(self, frontier: int) -> float:
        """`ln max_{n ≥ 𝒥} f_n / Z`: the largest density ratio at sizes `≥ 𝒥` (V.D16),
        over the classes of size `≥ 𝒥` and the saturated class (it covers every size `≥ 𝒥_i`)."""
        sizes = self.classes.sizes
        covers = sizes >= frontier
        if self.classes.saturated:
            covers = covers.copy()
            covers[-1] = True
        if not covers.any():
            return -np.inf
        return float(np.max(self.log_factor[covers]) - self.log_Z)

    @property
    def relative_entropy(self) -> float:
        """`KL(Q ‖ P) = Σ_{c: q_c > 0} q_c (ln f_c − ln Z)` (an empty class contributes nothing)."""
        q = self.class_law
        live = q > 0
        return float(np.sum(q[live] * (self.log_factor[live] - self.log_Z)))

    def divergence(self) -> float:
        """`relative_entropy`, under the name the laws of the other drawers give it."""
        return self.relative_entropy

    @property
    def positive_classes(self) -> tuple[int, ...]:
        """The sizes (class keys) carrying positive mass; the others are masked on the skeleton (V.D17)."""
        return tuple(int(n) for n, f in zip(self.classes.sizes, self.log_factor) if f > -np.inf)

    @property
    def expected_size_below_frontier(self) -> float:
        """`Σ_{n<𝒥} n q_n`: the part of the expected size the classes resolve (the tail is the base's)."""
        q = self.class_law
        below = self.classes.sizes < self.classes.frontier
        return float(np.sum(q[below] * self.classes.sizes[below]))


def base_member(classes: Classes) -> Member:
    """The base itself as a member: every factor one, `Z = 1` (`Q_0 = P`, V.D14)."""
    return Member(classes, np.zeros(len(classes.sizes)), 0.0)
