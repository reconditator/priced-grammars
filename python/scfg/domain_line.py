"""Lines of the natural domain (II.53(d)): the line theorem, the slice form and the four instances as lines.

A piece of `domain` (its module docstring is the mathematics and says how each end is certified and when
its kind is a reading; `domain` re-exports every public name here): `line_exit` with `LineExit` and
`LineEnd` (the interior interval of `θ_0 + t·v`, bisected on certified interior verdicts, and the kind of
each end), the slice through a pricing's law (`slice_table`, `slice_tilt`, installed by the chart,
`slice_line`), and `Line`, `as_line` (the escort, the size tilt, the geometric mixture and the
maximum-entropy line). It reads tables through the points' readers (`domain_point`).

## Implements
II.53(d) (see `domain`).

## Scope
As `domain`: the kind of an end on a branching grammar is a reading, flagged (`LineEnd.certified`).
"""

from __future__ import annotations

import math
from collections.abc import Mapping, Sequence
from dataclasses import dataclass, field
from fractions import Fraction
from typing import Any

import numpy as np
import scipy.sparse as sp

from . import named
from ._frozen import read_only, set_frozen
from .certify import ConvergenceBracket, bisect_convergence, decided
from .charge import require_data
from .domain_point import _components, _gauge_matrix, _reach, _solve, _start, _table
from .errors import InvalidArgument, Refused, SolveFailed, Undecided, WrongType
from .grammar import Grammar
from .linear import mean_matrix
from .maps import float_array
from .priced import install_named_law, price, pricing_of

END_KINDS = ("none", "diverges", "critical", "undecided")
BISECTION = 1e-10  # the relative width at which an end's bracket stops (as the radius brackets)
DOUBLINGS = 200  # the doubling search for an end stops after this many doublings (implementation choice)
FAR = 1.0e4  # the second probe of the end reading sits this many bracket widths inside (implementation choice)


# -- the line theorem (II.53(d)) --------------------------------------------------------------------------


@dataclass(frozen=True)
class LineEnd:
    """One end of a line's interior interval (`line_exit`).

    - `side`: `-1` (the lower end) or `+1` (the upper end).
    - `bracket`: where the line leaves the interior, a certified bracket in `t` (every probe at or inside
      its near end was certified interior, every probe at or beyond its far end certified not interior);
      None when the line has no end on this side.
    - `kind`: "none" (no end: interior to infinity), "diverges" (the total is infinite at the end), "critical"
      (the end lies in `D_s` and names a strictly positive critical law), "undecided" (with a bracket, the end
      is placed and its kind is not; without one, no end was found and none was excluded).
    - `reached`: where no end was found and none excluded, the last parameter certified interior: the line is
      certified interior from `0` to it, and nothing is known beyond.
    - `certified`: whether `kind` is certified (always for "none"; for "diverges" on a grammar with no
      branching component; a reading otherwise, see the module doc).
    - `components`: the rules of each component whose radius reaches one at the end (the reading's
      grounds); `grounds`: in words.
    """

    side: int
    bracket: ConvergenceBracket | None
    kind: str
    certified: bool
    grounds: str
    components: tuple[tuple[str, ...], ...] = ()
    reached: float | None = None

    @property
    def t(self) -> float:
        """The end's parameter: the bracket's midpoint, `±inf` where the line has no end on this side, `nan`
        where none was found and none excluded."""
        if self.bracket is not None:
            return self.bracket.value
        return self.side * math.inf if self.kind == "none" else math.nan

    @property
    def inner(self) -> float:
        """The certified-interior side of the end: the near end of the bracket, `±inf` where the line has no
        end on this side, `reached` where none was found and none excluded."""
        if self.bracket is not None:
            return self.bracket.lo if self.side > 0 else self.bracket.hi
        return self.side * math.inf if self.kind == "none" else self.reached


@dataclass(frozen=True, eq=False)
class LineExit:
    """The line `θ_0 + t·v` through an interior table and its interior interval (II.53(d)).

    `lower`, `upper`: its ends. Every `t` in `certified_interval` names a safe law (certified); the open
    interval of the line theorem lies between the brackets of the two ends."""

    grammar: Grammar
    start: str
    base: np.ndarray
    direction: np.ndarray
    lower: LineEnd
    upper: LineEnd

    def __post_init__(self) -> None:
        set_frozen(self, base=read_only(self.base), direction=read_only(self.direction))

    @property
    def interval(self) -> tuple[float, float]:
        """The two ends (`LineEnd.t`): `±inf` where there is none, `nan` where none was found or excluded."""
        return (self.lower.t, self.upper.t)

    @property
    def certified_interval(self) -> tuple[float, float]:
        """An interval on which every table is certified interior (`LineEnd.inner`)."""
        return (self.lower.inner, self.upper.inner)

    def table(self, t: float) -> np.ndarray:
        """The table `θ_0 + t·v` on the line."""
        return self.base + float(t) * self.direction


def line_exit(grammar: Grammar, theta0: Any, direction: Any, start: str | None = None) -> LineExit:
    """The interval of `t` on which `θ_0 + t·v` lies in the interior of `D_s`, and the kind of each end
    (II.53(d), the line theorem).

    `θ_0` must lie in the interior (refused otherwise: the theorem's hypothesis). On each side: no end when a
    rule potential `c` lies above the direction (`v ≤ c(R_p) − Σ c(S)` at every reached production, checked in
    exact rationals; on that side the line stays below the gauge orbit of `θ_0`), or no rule reached is on a
    cycle (`Der(s)` finite); otherwise the end is found by doubling and bisected to a relative `BISECTION` on
    certified interior verdicts (`certify.bisect_convergence`), and its kind read as the module doc says.
    """
    theta0, v = _table(grammar, theta0, "the base table"), _table(grammar, direction, "the direction")
    s = _start(grammar, start)
    reach = _reach(grammar, s)
    if not _interior(grammar, theta0, s, reach):
        raise Refused("the line theorem reads a line through an interior table: the base is not certified in the "
                      "interior of D_s (II.53(d))")
    cycles = _components(grammar, reach)
    ends = []
    for side in (-1, 1):
        if not cycles:
            ends.append(LineEnd(side, None, "none", True, "no rule the start reaches is on a cycle: Der(s) is finite, "
                                "every table names a safe law"))
        elif _below_a_potential(grammar, side * v, reach):
            ends.append(LineEnd(side, None, "none", True, "a rule potential lies above the direction on this side: the "
                                "line stays below a gauge orbit of the base"))
        else:
            ends.append(_end(grammar, theta0, v, s, reach, side, cycles))
    return LineExit(grammar, grammar.rules[s], theta0, v, ends[0], ends[1])


def _interior(g: Grammar, theta: np.ndarray, s: int, reach: np.ndarray) -> bool:
    """Certified: True when the table is in the interior (a supersolution with the Jacobian's radius below
    one, `strict`), False when not (infinite, or radius at least one below the total); `Undecided` else."""
    sol = _solve(g, theta, s, strict=True)
    return bool(np.all(np.isfinite(sol.log[reach])))


def _below_a_potential(g: Grammar, v: np.ndarray, reach: np.ndarray) -> bool:
    """Whether some rule potential `c` has `v_p ≤ c(R_p) − Σ_S c_p(S) c(S)` at every reached production,
    found by a linear program and checked in exact rationals."""
    from scipy.optimize import linprog  # scipy.optimize is heavy and only this test needs it

    rules, prods, A = _gauge_matrix(g, reach)
    scale = max(1.0, float(np.max(np.abs(v[prods]), initial=0.0)))
    for margin in (1e-9 * scale, 0.0):
        try:
            res = linprog(np.zeros(len(rules)), A_ub=-A, b_ub=-(v[prods] + margin), bounds=[(None, None)] * len(rules),
                          method="highs")
        except ValueError:
            return False
        if res.status != 0:
            continue
        for c in (res.x, np.array([float(Fraction(x).limit_denominator(10**9)) for x in res.x])):
            if _exact_above(A, c, v[prods]):
                return True
    return False


def _exact_above(A: sp.csr_matrix, c: np.ndarray, v: np.ndarray) -> bool:
    cf = [Fraction(float(x)) for x in c]
    for p in range(A.shape[0]):
        total = Fraction(0)
        for k in range(A.indptr[p], A.indptr[p + 1]):
            total += Fraction(float(A.data[k])) * cf[A.indices[k]]
        if Fraction(float(v[p])) > total:
            return False
    return True


def _end(g: Grammar, theta0: np.ndarray, v: np.ndarray, s: int, reach: np.ndarray, side: int, cycles: list) -> LineEnd:
    """One end: doubling, bisection, and its kind."""
    w = side * v
    step = 1.0 / max(float(np.max(np.abs(w))), 1e-300)

    def inside(t: float) -> bool:
        return _interior(g, theta0 + t * w, s, reach)

    lo, hi, found = 0.0, step, False
    for _ in range(DOUBLINGS):
        verdict = decided(inside, hi)
        if verdict is False:
            found = True
            break
        if verdict:
            lo = hi
        hi = 2.0 * hi
    if not found:
        return LineEnd(side, None, "undecided", False,
                       f"no end found up to t = {side * hi / 2:.6g}, and no rule potential above the direction was "
                       f"found; certified interior up to t = {side * lo:.6g}", reached=side * lo)
    bracket = bisect_convergence(lambda t: not inside(t), lo, hi, lambda a, b: b - a <= BISECTION * b,
                                 lo_certified=True, hi_certified=True)
    oriented = bracket if side > 0 else ConvergenceBracket(-bracket.hi, -bracket.lo, bracket.hi_certified,
                                                           bracket.lo_certified, tuple(-u for u in bracket.undecided))
    if not any(c.kind == "branching" for c in cycles):
        return LineEnd(side, oriented, "diverges", True,
                       "no component the start reaches is branching: D_s is open and its boundary holds no point of "
                       "it (II.53(c)), so the total diverges at the end")
    kind, comps, grounds = _end_reading(g, theta0, w, s, reach, bracket, cycles)
    return LineEnd(side, oriented, kind, False, grounds, comps)


def _end_reading(g: Grammar, theta0: np.ndarray, w: np.ndarray, s: int, reach: np.ndarray,
                 bracket: ConvergenceBracket, cycles: list) -> tuple[str, tuple, str]:
    """Which components' radii reach one at the end: the named rows' mean matrix, block by block, at the
    last interior probe and at a probe `FAR` bracket widths inside; a block whose gap to one shrinks by at
    least ten between them is read as reaching one. A linear one makes the end a pole of the total
    ("diverges"); if all are branching the total stays finite there ("critical": each such block's total is
    bounded by its own quadratic term)."""
    near = bracket.lo
    width = max(bracket.hi - bracket.lo, BISECTION * max(abs(near), 1e-300))
    far = near - min(FAR * width, abs(near) / 2) if near > 0 else near
    gaps = []
    for t in (near, far):
        theta = theta0 + t * w
        try:
            sol = _solve(g, theta, s)
        except (Undecided, SolveFailed):
            return "undecided", (), "the named rows at the last interior probe could not be read"
        rows = np.exp(named.log_named_rows(g, theta, np.where(reach, sol.log, 0.0)))
        rows[~reach[g.prod_rule]] = 0.0
        M = mean_matrix(g, rows, sparse=True)
        gaps.append([1.0 - _block_radius(M, np.asarray(c.rules)) for c in cycles])
    gaps_near, gaps_far = np.array(gaps[0]), np.array(gaps[1])
    reaching = [c for c, a, b in zip(cycles, gaps_near, gaps_far) if a <= 0.1 * b or a <= 1e-12]
    if not reaching:
        return "undecided", (), "no component's radius was read approaching one at the end"
    names = tuple(tuple(g.rules[r] for r in c.rules) for c in reaching)
    if any(c.kind == "linear" for c in reaching):
        return "diverges", names, ("a linear component's radius reaches one at the end: the total has a pole there "
                                   "(read from the named rows' radii)")
    return "critical", names, ("only branching components' radii reach one at the end: the total stays finite and "
                               "the named law is critical there (read from the named rows' radii)")


def _block_radius(M: sp.csr_matrix, block: np.ndarray) -> float:
    sub = M[block][:, block].toarray()
    return float(np.max(np.abs(np.linalg.eigvals(sub)))) if sub.size else 0.0


# -- the slice form (II.53(d)) ------------------------------------------------------------------------------


def _statistics(priced: Any, f: Any) -> list[np.ndarray]:
    from .measure.common import statistic

    if f is None or isinstance(f, (str, Mapping)) or (isinstance(f, np.ndarray) and f.ndim == 1):
        return [statistic(priced, f)]
    if isinstance(f, Sequence) and f and not isinstance(f[0], (int, float, np.floating, np.integer)):
        return [statistic(priced, x) for x in f]
    return [statistic(priced, f)]


def slice_table(priced: Any, f: Any, lam: Any) -> np.ndarray:
    """The table `ln P + Σ_i λ_i f_i` of the slice through a pricing's law (II.53(d), the slice form).

    `f`: one statistic (None, the charge; "size"; an array or `{(rule, i): f}` mapping) or a sequence of
    them; `lam` a number or one per statistic. `ln P` is the pricing output's logarithm."""
    from .measure.common import log_output

    priced = pricing_of(priced, "slice_table")
    stats = _statistics(priced, f)
    lam = np.atleast_1d(float_array(lam, "slice_table: lambda"))
    if lam.shape != (len(stats),) or not np.all(np.isfinite(lam)):
        raise InvalidArgument(f"one finite lambda per statistic ({len(stats)}) is needed, got {lam!r}")
    return log_output(priced) + sum(l * x for l, x in zip(lam, stats))


def slice_tilt(priced: Any, f: Any, lam: Any) -> Any:
    """The tilt `exp⟨λ, f(τ)⟩·P(τ)`, normalised, of a pricing's law by a tree-additive statistic (II.53(d),
    the slice form): the law named by the table `ln P + Σ_i λ_i f_i`, installed as the share vector the chart
    reads off it at the pricing's charge (`named.install_named_law`). Nothing edits a row.

    Refused ("normaliser infinite", "infinite expected size") where the table leaves the interior of the
    natural domain: there the tilt diverges or is critical, and no share vector prices to it. The interval of
    `λ` along one statistic is `slice_line(priced, f).exit()`.
    """
    priced = pricing_of(priced, "slice_tilt")
    table = slice_table(priced, f, lam)
    what = f"the slice tilt at lambda = {np.atleast_1d(lam).tolist()}"
    installed = install_named_law(priced.grammar, table, priced.resolved_charge, what)
    try:
        return price(priced.grammar, priced.resolved_charge, log_shares=installed.log_shares,
                     warm_start=priced.solved_charge.array)
    except (Refused, SolveFailed) as err:
        raise Refused(f"{what} is critical or too close to critical for double precision: {err}") from err


# -- the instances as lines (II.53(d)) ---------------------------------------------------------------------


@dataclass(frozen=True, eq=False)
class Line:
    """An instance of the line theorem: the tables `base + t·direction`, read at the instance's own
    parameter (`parameter(t)`: `t + offset`, or `e^t` for the size tilt's `x`).

    `kind` names the instance ("escort", "size_tilt", "geometric_mix", "max_entropy", "slice")."""

    kind: str
    grammar: Grammar
    start: str
    base: np.ndarray
    direction: np.ndarray
    offset: float = 0.0
    exponential: bool = False
    _cache: dict = field(default_factory=dict, compare=False, repr=False)

    def __post_init__(self) -> None:
        set_frozen(self, base=read_only(self.base), direction=read_only(self.direction))

    def parameter(self, t: float) -> float:
        """The instance's own parameter at the line's `t`."""
        return math.exp(t) if self.exponential else t + self.offset

    def t(self, parameter: float) -> float:
        """The line's `t` at the instance's parameter."""
        if self.exponential:
            if not parameter > 0:
                raise InvalidArgument(f"the size tilt is read at x > 0, got {parameter!r}")
            return math.log(parameter)
        return float(parameter) - self.offset

    def table(self, parameter: float) -> np.ndarray:
        """The table at the instance's parameter."""
        if math.isnan(parameter):
            raise InvalidArgument(f"the {self.kind} line is read at a real parameter, got nan")
        return self.base + self.t(parameter) * self.direction

    def exit(self) -> LineExit:
        """The ends of the line's interior interval (`line_exit`), computed once."""
        if "exit" not in self._cache:
            self._cache["exit"] = line_exit(self.grammar, self.base, self.direction, self.start)
        return self._cache["exit"]

    def end(self, side: int) -> ConvergenceBracket | None:
        """The end on `side` (`-1`, `+1`) in the instance's parameter, as a bracket (None: no end). `Undecided`
        where none was found and none excluded."""
        end = self.exit().lower if side < 0 else self.exit().upper
        if end.bracket is None and end.kind != "none":
            raise Undecided(f"the {self.kind} line: {end.grounds}")
        if end.bracket is None:
            return None
        b = end.bracket
        return ConvergenceBracket(self.parameter(b.lo), self.parameter(b.hi), b.lo_certified, b.hi_certified,
                                  tuple(self.parameter(u) for u in b.undecided))

    def interval(self) -> tuple[float, float]:
        """The instance's parameters of the interior interval (the ends' midpoints; `±inf`, or `0` for the
        size tilt's lower end, where there is none). `Undecided` as in `end`."""
        lo, hi = self.end(-1), self.end(1)
        low = (0.0 if self.exponential else -math.inf) if lo is None else lo.value
        return (low, math.inf if hi is None else hi.value)


def slice_line(priced: Any, f: Any = None, start: str | None = None) -> Line:
    """The slice of a pricing's law along one statistic `f` as a line: `ln P + λ·f`, at `λ = t`."""
    from .measure.common import log_output

    priced = pricing_of(priced, "slice_line")
    g = priced.grammar
    return Line("slice", g, g.rules[_start(g, start)], log_output(priced), _statistics(priced, f)[0])


def as_line(kind: str, *args: Any, start: str | None = None) -> Line:
    """An instance of II.53(d) as a line of the natural domain (II.53(d), the instances).

    - `as_line("escort", priced)`: `β·ln P`, the parameter `β` (base `ln P` at `β = 1`); its lower end is the
      discovery exponent `β*` when `Der(s)` is infinite (II.53(d), escort).
    - `as_line("size_tilt", priced)`: `ln P + (ln x)·𝟙`, the parameter `x`; its upper end is the radius of
      convergence `x_P` (II.53(d), size).
    - `as_line("geometric_mix", p, q)`: `α·ln P + (1 − α)·ln Q`, the parameter `α` (base `ln Q` at `α = 0`);
      `[0, 1]` lies in the interior (II.53(d), mixture). Two strictly positive pricings of one grammar.
    - `as_line("max_entropy", grammar, charge=None)`: `−θ·γ`, the parameter `θ`, through the counting table
      `0` (`γ` the resolved charge; None is the step charge); its lower end is the abscissa `θ_γ` (II.53(d),
      maximum entropy). The base is an interior point `−θ₁γ`, `θ₁` above the abscissa.
    """
    from .measure.common import log_output

    if kind in ("escort", "size_tilt"):
        if len(args) != 1:
            raise InvalidArgument(f"as_line({kind!r}, priced) takes one pricing")
        priced = pricing_of(args[0], f"as_line({kind!r}, priced)")
        g = priced.grammar
        s = g.rules[_start(g, start)]
        log_P = log_output(priced)
        if kind == "escort":
            return Line(kind, g, s, log_P, log_P, offset=1.0)
        return Line(kind, g, s, log_P, np.ones(len(g.productions)), exponential=True)
    if kind == "geometric_mix":
        if len(args) != 2:
            raise InvalidArgument("as_line('geometric_mix', p, q) takes two pricings")
        p, q = (pricing_of(a, "as_line('geometric_mix', p, q)") for a in args)
        if p.grammar != q.grammar:
            raise InvalidArgument("the geometric mixture's line is read for two pricings of one grammar")
        g = p.grammar
        log_P, log_Q = log_output(p), log_output(q)
        if not (np.all(np.isfinite(log_P)) and np.all(np.isfinite(log_Q))):
            raise InvalidArgument("the geometric mixture's line is read for two strictly positive pricings")
        return Line(kind, g, g.rules[_start(g, start)], log_Q, log_P - log_Q)
    if kind == "max_entropy":
        if not 1 <= len(args) <= 2:
            raise InvalidArgument("as_line('max_entropy', grammar, charge=None) takes a grammar and a charge")
        from .measure.counting_sequence import abscissa  # the measurement layer sits above

        g = args[0]
        if not isinstance(g, Grammar):
            raise WrongType(f"as_line('max_entropy', grammar, charge=None) reads a Grammar, got {type(g).__name__}")
        gamma = require_data(args[1] if len(args) == 2 else None, g, "as_line('max_entropy', grammar, charge)",
                             remedy="the line reads a data charge (a family or fixed values); a component-supplied "
                                    "charge is read as the frozen values it supplied: pass them as a fixed charge").values
        s = _start(g, start)
        if not _components(g, _reach(g, s)):
            theta1 = 0.0
        else:
            theta1 = abscissa(g, np.zeros(len(g.productions)), gamma, s)
            theta1 = theta1 + max(1.0, abs(theta1))
        return Line(kind, g, g.rules[s], -theta1 * gamma, -gamma, offset=theta1)
    raise InvalidArgument(f"as_line: unknown instance {kind!r} (escort, size_tilt, geometric_mix, max_entropy)")


__all__ = ["Line", "LineEnd", "LineExit", "as_line", "line_exit", "slice_line", "slice_table", "slice_tilt"]
