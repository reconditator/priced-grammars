"""DRAW's conditionings: the values a `Drawer` takes as `on=` and the laws it hands back as `law`.

`ConditionalLaw` (rejection, a window, coverage: `pricing`'s law given that an automaton accepts), the reach
label `Reach` and its law `ReachLaw`, the windows `Window`, the quotas `Quota` (and `quota_member`, the quota
law as a member of the truncated family), the coverage conditioning `Cover`, the regular mixture `Mixture` and
its law `MixtureLaw` (VII.D27, VII.D28), and
the law of a window at the caller's own odds `OwnOddsLaw` (VII.52). Values only: the tables each is drawn over, and the drawers, are in
`draw.py`, which re-exports every name here; its module docstring holds the mathematics.
"""

from __future__ import annotations

import math
from collections.abc import Mapping
from dataclasses import dataclass, field
from typing import Any

import numpy as np

from ._frozen import set_frozen
from .errors import InvalidArgument, Refused, WrongType
from .maps import float_array, refuse_nan

__all__ = ["ConditionalLaw", "Cover", "Mixture", "MixtureLaw", "OwnOddsLaw", "Quota", "Reach", "ReachLaw",
           "WINDOW_KINDS", "WINDOW_METHODS", "Window", "quota_member"]


@dataclass(frozen=True)
class ConditionalLaw:
    """The law of a rejection drawer: `pricing`'s law given that `automaton` accepts (VII.25(d), VII.29)."""

    pricing: Any
    automaton: Any
    # `ln P(accepted)` where the drawer has read it off its tables already
    _log_accept: float | None = field(default=None, repr=False, compare=False, kw_only=True)

    def acceptance_probability(self) -> float:
        """`P(accepted)`; the expected base draws per accepted draw are its inverse (VII.29)."""
        return float(np.exp(self.log_acceptance_probability()))

    def log_acceptance_probability(self) -> float:
        """`ln P(accepted)`, finite where the probability is below the smallest double. Read off the state masses
        of a fold automaton (a count, a height, coverage), a size window or a condition on the words; for any other
        automaton CONSTRAIN's product is formed, within its memory limit."""
        from .structure.automaton import FoldAutomaton, SizeWindow
        from .structure.automaton_draw import FoldTables
        from .structure.constrain import log_acceptance_probability
        from .structure.yield_automaton import YieldAutomaton, YieldTables

        if self._log_accept is not None:
            return self._log_accept
        if isinstance(self.automaton, YieldAutomaton):
            return YieldTables(self.pricing, self.automaton).log_acceptance()
        if isinstance(self.automaton, SizeWindow):
            return log_size_window(self.pricing, self.automaton.lo, self.automaton.hi)
        if isinstance(self.automaton, FoldAutomaton):
            require_fold_room(self.pricing.grammar, self.automaton, MAX_MEMORY)
            return FoldTables(self.pricing, self.automaton).log_acceptance()
        return log_acceptance_probability(self.pricing, self.automaton)

    def divergence(self) -> float:
        """`−ln P(accepted)`: the relative entropy of the conditional law from the caller's (VII.47(a)),
        the cost of the window; rejection takes `e^{divergence}` base draws on average (VII.47(b))."""
        return -self.log_acceptance_probability()

    def expected_rejection_cost(self, cost: Any = "nodes") -> float:
        """`𝔼_P[c]/P(accepted)`: the expected total cost of the base draws up to and including the first
        accepted one (Wald; VII.29(c),(d)); `cost` is `"nodes"` (generated nodes), `"draws"`, `"charge"`
        or a cost per production `{(rule, i): c}` (`structure.constrain.expected_rejection_cost`)."""
        from .structure.automaton import NodeCounter
        from .structure.constrain import expected_rejection_cost

        log_draws = -self.log_acceptance_probability()
        if log_draws > math.log(np.finfo(float).max):
            raise Refused(f"a draw is accepted with probability e^{-log_draws:.6g}, so the mean number of draws is past "
                          "the largest double: draw top-down (method='topdown'), or from the constrained grammar "
                          "(`constrain(automaton, shares=Law())`)")
        # one node class accepts every derivation: what one draw costs on average
        return expected_rejection_cost(self.pricing, NodeCounter(1), cost) * math.exp(log_draws)


def log_size_window(pricing: Any, lo: int, hi: int) -> float:
    """`ln P(lo ≤ |τ| ≤ hi)`, summed over the size law's table (`-inf` where the window holds no derivation)."""
    from .counting import SizeTables

    masses = SizeTables.of(pricing, horizon=hi).masses
    return min(masses.log_sum(pricing.grammar.start, lo, hi + 1), 0.0)  # a probability: rounding capped at one


MAX_MEMORY = 4 * 2**30  # bytes: what the tables of a condition may take, by their estimate
FOLD_TERM_BYTES = 300  # measured peak per term of the system the state masses solve


def memory_limit(max_memory: Any) -> float | None:
    """`max_memory`, a positive number of bytes or None for no limit."""
    from .moves.inputs import real_number

    if max_memory is None:
        return None
    limit = real_number(max_memory, "max_memory", finite=False)
    if not limit > 0:
        raise InvalidArgument(f"max_memory is a positive number of bytes, or None for no limit, got {max_memory!r}")
    return limit


def require_fold_room(grammar: Any, automaton: Any, max_memory: float | None) -> None:
    """Refuse, before anything is tabulated, the fold tables of `automaton` on `grammar` past `max_memory` bytes
    (None: no limit): a production of two references or more lists a pair of states per reference after its first."""
    if max_memory is None:
        return
    states, folds = len(tuple(automaton.states)), len(tuple(automaton.folds))
    terms, tails = 0, set()
    for p in grammar.productions:
        for j in range(len(p.refs) or 1):
            rest = p.refs[j + 1:]
            if j == 0 or (rest and p.refs[j:] not in tails):
                tails.add(p.refs[j:])
                terms += states * (1 if not rest else states if len(rest) == 1 else folds)
    if terms * FOLD_TERM_BYTES > max_memory:
        raise Refused(f"the state masses of {automaton!r} on this grammar need about {terms} terms, about "
                      f"{terms * FOLD_TERM_BYTES / 2**30:.3g} GiB (limit {max_memory / 2**30:.3g} GiB): draw by "
                      "rejection from Drawer(pricing, automaton), narrow the condition, or raise max_memory")


# -- the reach label, the windows, the quota law (VII.D27) ---------------------------------------------


@dataclass(frozen=True)
class Reach:
    """VII.D27's reach label: the `target` rule (reachable from the start) and the budget `K ≥ 0`."""

    target: str
    budget: int

    def __post_init__(self) -> None:
        _check_reach(self.target, self.budget)


def _check_reach(target: Any, budget: Any) -> None:
    from .sample import whole_number

    if not isinstance(target, str):
        raise WrongType(f"a reach label names its target rule, got {target!r}")
    whole_number(budget, "the budget of a reach label")


@dataclass(frozen=True)
class ReachLaw:
    """The reach-label law `P^{R₀,K}` of `pricing` (VII.D27): the law a reach drawer draws. It is no conditional
    of the caller's law (W-VII.48) and the package has no closed form of its measures: it is read through the
    drawer's `density` and `importance` (VII.51)."""

    pricing: Any
    target: str
    budget: int

    def __post_init__(self) -> None:
        _check_reach(self.target, self.budget)

    def divergence(self) -> float:
        """Refused: the relative entropy of the reach-label law from the caller's has no closed form here."""
        raise Refused("the reach-label law has no closed-form divergence: estimate it as the mean of "
                      "drawer.log_density(d) over the drawer's own draws")


WINDOW_KINDS = ("count", "height", "size")
WINDOW_METHODS = ("topdown", "rejection")


@dataclass(frozen=True)
class Window:
    """VII.D27's windows: `kind="count"` (the occurrences of `production`, capped at `cap`, default
    `hi + 1` so that the window counts exactly) or `kind="height"`, in `[lo, hi]`; and `kind="size"`, the number of
    nodes (production applications, not tokens) in `[lo, hi]`, the quota law at the base's own masses of those
    sizes. Drawn top-down (`method="topdown"`) or by rejection (`method="rejection"`)."""

    kind: str
    lo: int
    hi: int
    production: Any = None
    cap: int | None = None
    method: str = "topdown"

    def __post_init__(self) -> None:
        if self.kind not in WINDOW_KINDS:
            raise InvalidArgument(f"a window's kind is one of {WINDOW_KINDS}, not {self.kind!r}")
        if self.method not in WINDOW_METHODS:
            raise InvalidArgument(f"a window is drawn by one of {WINDOW_METHODS}, not {self.method!r}")
        if (self.kind == "count") != (self.production is not None):
            raise InvalidArgument("a count window names its production; a height or a size window none")
        if self.kind != "count" and self.cap is not None:
            raise InvalidArgument(f"a {self.kind} window takes no cap (its bound is hi)")
        from .sample import whole_number

        set_frozen(self, lo=whole_number(self.lo, "lo"), hi=whole_number(self.hi, "hi"),
                   cap=None if self.cap is None else whole_number(self.cap, "cap"))

    def automaton(self) -> Any:
        """The window's constraint automaton (`ProductionCounter`, `HeightWindow` or `SizeWindow`)."""
        from .structure.automaton import HeightWindow, ProductionCounter, SizeWindow

        if self.kind == "height":
            return HeightWindow(self.lo, self.hi)
        if self.kind == "size":
            return SizeWindow(self.lo, self.hi)
        return ProductionCounter(self.production, self.hi + 1 if self.cap is None else self.cap, self.lo, self.hi)


@dataclass(frozen=True)
class Quota:
    """VII.D27's quotas: `q` on the size classes `1, …, 𝒥` — a sequence (`q[k − 1]` for class `k`,
    `𝒥 = len(q)`, the last class saturated: size `≥ 𝒥`) or a mapping `{k: q_k}` with `frontier` `𝒥`."""

    q: Any
    frontier: int | None = None

    def __post_init__(self) -> None:
        from .sample import whole_number

        set_frozen(self, q=(dict(self.q) if isinstance(self.q, Mapping)
                            else tuple(float_array(self.q, "quotas").ravel().tolist())),
                   frontier=None if self.frontier is None else whole_number(self.frontier, "frontier", 1))

    def vector(self) -> np.ndarray:
        """`(q_1, …, q_𝒥)`, checked: non-negative, summing to one."""
        from .sample import whole_number

        if isinstance(self.q, dict):
            if self.frontier is None:
                raise InvalidArgument("quotas given as a mapping name their frontier")
            q = np.zeros(self.frontier)
            for k, v in self.q.items():
                k = whole_number(k, "a quota's class", 1)
                if k > self.frontier:
                    raise InvalidArgument(f"a quota's class is 1..{self.frontier}, got {k}")
                q[k - 1] = float_array(v, f"the quota of class {k}")
        else:
            q = np.array(self.q, dtype=float)
            if self.frontier is not None and len(q) != self.frontier:
                raise InvalidArgument(f"{len(q)} quotas at the frontier {self.frontier}")
        if len(q) < 1 or not np.all(np.isfinite(q)) or np.any(q < 0) or abs(q.sum() - 1) > 1e-9:
            raise InvalidArgument(f"quotas are non-negative and sum to one, got {q!r}")
        return q


def quota_member(tables: Any, quota: Quota) -> Any:
    """The quota law as a member of the truncated family (V.D16) at the class factor `f_k = q_k / P_𝒜(s, k)`,
    `Z = 1`: its class law, the stage draw's start law, is `q` (VII.48(c)). Refused where `q_k > 0` on a
    class of no base mass."""
    q = quota.vector()
    frontier = tables.frontier
    if len(q) != frontier:
        raise InvalidArgument(f"{len(q)} quotas for class tables at the frontier {frontier}")
    log_mass = tables.log_mass[tables.grammar.start_index, 1:frontier + 1]
    dead = (q > 0) & ~np.isfinite(log_mass)
    if dead.any():
        raise Refused(f"a quota on the size class {int(np.flatnonzero(dead)[0]) + 1}, where the base puts no mass")
    with np.errstate(divide="ignore"):
        log_factor = np.log(q) - np.where(np.isfinite(log_mass), log_mass, 0.0)
    return _member(tables, log_factor, 0.0)


def size_window_member(tables: Any, lo: int, hi: int) -> Any:
    """The law given `lo ≤ |τ| ≤ hi` as a member of the truncated family: the factor one on those classes and zero
    elsewhere (`hi` below the frontier), `Z = P(lo ≤ |τ| ≤ hi)`. Refused where the window holds no derivation."""
    size = np.arange(1, tables.frontier + 1)
    inside = (size >= lo) & (size <= hi)
    log_Z = float(np.logaddexp.reduce(tables.log_mass[tables.grammar.start_index, 1:][inside], initial=-np.inf))
    if log_Z == -np.inf:
        raise Refused(f"no derivation of the grammar has a size in [{lo}, {hi}] (nodes, not tokens)")
    return _member(tables, np.where(inside, 0.0, -np.inf), log_Z)


def _member(tables: Any, log_factor: np.ndarray, log_Z: float) -> Any:
    """The member with the class factors `log_factor` (classes `1..𝒥`) over the classes the base attains."""
    from .sweep.family import Classes, Member

    log_mass = tables.log_mass[tables.grammar.start_index, 1:]
    live = np.isfinite(log_mass)
    classes = Classes(tables.frontier, np.arange(1, tables.frontier + 1)[live], log_mass[live], bool(live[-1]))
    return Member(classes, log_factor[live], log_Z)


@dataclass(frozen=True)
class Cover:
    """VII.D28's coverage conditioning: `rules` a rule name (the base given that the rule occurs) or a
    sequence of names (given that every one occurs; the product of the coverage automata), drawn top-down
    (`method="topdown"`) or by rejection (`method="rejection"`)."""

    rules: Any
    method: str = "topdown"

    def __post_init__(self) -> None:
        if self.method not in WINDOW_METHODS:
            raise InvalidArgument(f"coverage is drawn by one of {WINDOW_METHODS}, not {self.method!r}")

    def automaton(self) -> Any:
        """The coverage automaton (`structure.Coverage`)."""
        from .structure.automaton import Coverage

        return Coverage(self.rules)


@dataclass(frozen=True, eq=False)
class Mixture:
    """VII.D28's regular mixture: an automaton `automaton` and factor `w ≥ 0` on its accepting states — a
    mapping `{state: w}` (an unlisted state weighs zero), a callable `state ↦ w`, or a sequence in the order
    of `automaton.states`; drawn top-down (`method="topdown"`, a fold automaton `structure.FoldAutomaton`
    only) or by rejection (`method="rejection"`, any `structure.Automaton`: the base drawn, kept with
    probability `w(q)/max w`, `q` the state the draw evaluates to). `log_factor` gives `ln w` in place of
    `factor`, in the same three forms (`-inf` for a zero weight): a factor that spans more than the range of a
    double keeps every weight."""

    automaton: Any
    factor: Any = None
    method: str = "topdown"
    log_factor: Any = None

    def __post_init__(self) -> None:
        from .structure.automaton import Automaton, FoldAutomaton

        if self.method not in WINDOW_METHODS:
            raise InvalidArgument(f"a regular mixture is drawn by one of {WINDOW_METHODS}, not {self.method!r}")
        if not isinstance(self.automaton, Automaton):
            raise WrongType(f"a regular mixture reads a structure.Automaton, not {type(self.automaton).__name__}")
        if self.method == "topdown" and not isinstance(self.automaton, FoldAutomaton):
            raise WrongType(f"a regular mixture is drawn top-down for a FoldAutomaton, not "
                            f"{type(self.automaton).__name__}: draw it with method='rejection'")
        if self.factor is not None and self.log_factor is not None:
            raise InvalidArgument("a regular mixture takes its factor as `factor` or as `log_factor`, one of them")
        name = "factor" if self.log_factor is None else "log_factor"
        given = getattr(self, name)
        if callable(given):
            return
        refuse_nan(given, "the factor of a regular mixture")
        set_frozen(self, **{name: dict(given) if isinstance(given, Mapping)
                            else float_array(given, "the factor of a regular mixture").ravel()})

    def _per_state(self, given: Any, unlisted: float) -> np.ndarray:
        """What the caller gave, one value per state in the order of `automaton.states`."""
        states = tuple(self.automaton.states)
        if isinstance(given, dict):
            unknown = set(given) - set(states)
            if unknown:
                raise InvalidArgument(f"a factor on states the automaton does not have: {sorted(map(str, unknown))}")
            return np.array([float(given.get(q, unlisted)) for q in states])
        if callable(given):
            return np.array([float(given(q)) for q in states])
        if len(given) != len(states):
            raise InvalidArgument(f"{len(given)} factors for the {len(states)} states of {self.automaton!r}")
        return given

    def _accepting(self) -> np.ndarray:
        return np.array([bool(self.automaton.accepts(q)) for q in self.automaton.states])

    def vector(self) -> np.ndarray:
        """`w` per state in the order of `automaton.states` (zero off the accepting states), checked
        finite and non-negative; of a factor given by its logarithms the float view (`log_vector` has the digits)."""
        if self.log_factor is not None:
            with np.errstate(over="ignore", under="ignore"):
                return np.exp(self.log_vector())
        v = self._per_state(self.factor, 0.0)
        if not np.all(np.isfinite(v)) or np.any(v < 0):
            raise InvalidArgument(f"the factor of a regular mixture is finite and non-negative, got {v!r}")
        return v * self._accepting()

    def log_vector(self) -> np.ndarray:
        """`ln w` per state in the order of `automaton.states` (`-inf` off the accepting states and at a zero)."""
        if self.log_factor is None:
            with np.errstate(divide="ignore"):
                return np.log(self.vector())
        v = self._per_state(self.log_factor, -np.inf)
        if np.any(np.isnan(v) | (v == np.inf)):
            raise InvalidArgument(f"the logarithms of a regular mixture's factor are finite, or -inf for zero, got {v!r}")
        return np.where(self._accepting(), v, -np.inf)


@dataclass(frozen=True, eq=False)
class MixtureLaw:
    """The law of a mixture drawer (VII.50(b)): mass `π(q) P(τ) / P_𝒜(s, q)` on a derivation evaluating to
    the accepting state `q`, `π(q) = w(q) P_𝒜(s, q) / Σ_{q′} w(q′) P_𝒜(s, q′)`; zero on the others. `log_factor`
    is `ln w`, which keeps a weight the float view `factor` cannot hold (None: the logarithms of `factor`)."""

    pricing: Any
    automaton: Any
    tables: Any  # structure.automaton_draw.FoldTables, or StateMasses for a mixture by rejection
    factor: np.ndarray
    log_factor: np.ndarray | None = field(default=None, kw_only=True)

    def log_weighted_mass(self) -> np.ndarray:
        """`ln (w(q) P_𝒜(s, q))` per state, in the order of the states (`-inf` at a zero)."""
        with np.errstate(divide="ignore"):
            log_w = np.log(self.factor) if self.log_factor is None else self.log_factor
        return log_w + self.tables.log_beta[self.tables.grammar.start_index]

    def start_law(self) -> dict:
        """`{q: π(q)}` over the states (zero off the accepting states and at weight zero)."""
        log = self.log_weighted_mass()
        with np.errstate(under="ignore"):
            law = np.exp(log - log.max())
        return dict(zip(self.tables.states, (law / law.sum()).tolist()))

    def state_mass(self) -> dict:
        """`{q: P_𝒜(s, q)}`: the base's mass of the derivations evaluating to `q`."""
        return dict(zip(self.tables.states, self.tables.beta[self.tables.grammar.start_index].tolist()))

    def log_normaliser(self) -> float:
        """`ln Σ_q w(q) P_𝒜(s, q)`."""
        return float(np.logaddexp.reduce(self.log_weighted_mass()))

    def divergence(self) -> float:
        """The relative entropy of the mixture from the caller's law, `Σ_q π(q) (ln w(q) − ln Z)`, `Z` the
        normaliser: every derivation evaluating to `q` has the density `w(q)/Z` (VII.50(b)). At a factor one on some
        states and zero on the others it is `−ln P` of those states."""
        log = self.log_weighted_mass()
        with np.errstate(divide="ignore"):
            log_w = np.log(self.factor) if self.log_factor is None else np.asarray(self.log_factor)
        log_Z = np.logaddexp.reduce(log)
        live = log > -np.inf
        return max(float(np.sum(np.exp(log[live] - log_Z) * (log_w[live] - log_Z))), 0.0)  # rounding capped at zero


@dataclass(frozen=True, eq=False)
class OwnOddsLaw(MixtureLaw):
    """The law of a window at the caller's own odds (VII.52(a)), in the caller's terms: `start_law()` is its size
    law; `state_mass()` and `log_normaliser()` read the caller's table `ω`, not the pricing formed at the size tilt
    `x` (`pricing` is None: it is not handed back). `ω(τ) = P^x(τ) Z^x x^{−|τ|}`."""

    log_x: float
    log_total: float  # ln Z^x
    log_window_mass: float
    is_law: bool = True  # whether the caller's table is a probability law (False: read as "weights")

    def state_mass(self) -> dict:
        """`{k: ω(|τ| = k)}` over the exact sizes `k` below the cap: the probability of the size under the caller's
        law, or its total weight for a weighted grammar (`inf` past the largest double). The class at the cap ("this size or more") has no mass
        read off the tilted pricing and is left out."""
        cap = self.automaton.frontier
        log_mass = self.tables.log_beta[self.tables.grammar.start_index].tolist()
        with np.errstate(over="ignore", under="ignore"):
            return {k: float(np.exp(lp - k * self.log_x + self.log_total))
                    for k, lp in zip(self.tables.states, log_mass) if k < cap}

    def log_normaliser(self) -> float:
        """`ln ω(a ≤ |τ| ≤ b)`: the logarithm of the window's mass under the caller's table."""
        return self.log_window_mass

    def divergence(self) -> float:
        """`−ln P(a ≤ |τ| ≤ b)`, `P` the law of the caller's table: the relative entropy of the window from that law.
        Refused for a table read as "weights", which is no law."""
        if not self.is_law:
            raise Refused("a table read as 'weights' is no probability law, so the window has no divergence from it: "
                          "`log_normaliser()` is the logarithm of its total weight")
        return max(-self.log_window_mass, 0.0)
