"""Countable grammars from a finite description (keys IX.*): the solved charge from below and from above on a ball
of references, the two ends of the rule cut at rules with infinitely many productions, the two rule truncations, a
read law's finishing probability and expected charge from below, the fold onto finitely many classes, the linear
one-counter test, and the local rate from below.

A countable grammar has countably many rules; the package holds it as a FINITE DESCRIPTION: a start rule and a
function giving the productions of any rule (`CountableGrammar`, `CountableLaw`), with two constructors for the
families of the book, a chain (IX.D7) and a one-counter pattern (IX.D9). A computation reads the productions of
the rules within a finite number of references of one rule, the ball (`ball`), and nothing else (IX.12(a)).

**What is computed, and what it is worth.** The charged operator on a countable skeleton works at shares measured
against one (IX.D3, IX.D4; a share profile where they sum to one): `Φ_sp(x)(R) = (Σ_{p∈R} sp_p/γ_x(p))^{-1}`, with
`1/∞ = 0`. At depth `n` the ball around `R` holds the rules within `n` references; the rules at distance `n`
are its edge, held at `0` (for the iterate from zero) or at `+∞` (for the iterate from `∞`); a production that
references a rule held at `+∞` drops out of the harmonic sum, and a rule left with none is `+∞` (explicitly, no
`0·∞`). The module never renormalises on its own judgement (IX.D6): a truncation is read, never repaired; the
renormalised cut and the renormalised rule truncation are offered as IX.D52 defines them, where IX.145 and IX.12(d)
state something of them, each result carrying its clause and its hypotheses.

- `solved_charge_ends`: `Φ^j(0)(R) ≤ Γ̄(R)` at every depth (IX.121(a): an iterate from zero is a graded
  sequence), and `Γ̄(R) ≤ x^⊤(R) ≤ Φ^j(∞)(R)` (IX.98(a): every fixed point lies below the greatest, the limit of
  the iterates from `∞`). The pair is called a BRACKET only under a charge floor over all rules at share scale
  at most one at every rule (unnormalised shares, every profile among them), on every countable skeleton, productive
  or not: the lower end increases to `Γ̄` and lies below it at every depth (IX.12(a), the brackets), the limits of
  the iterates from zero and from `∞` agree at every rule (IX.11(b)), so the greatest fixed point is `Γ̄` and the
  upper end decreases to it (IX.98(a)); at a rule that is not productive both limits are `∞`. Without the floor
  they are returned as the least end and the greatest end, which may converge to two different fixed points
  (IX.98(b), IX.W3: `1.2420` and `1.3599`), and above share scale one the two limits differ under a floor
  (IX.11(b), IX.W38(ii)). A rate is returned only from the terminal
  bounds (IX.12(c′) with IX.18(e)): every rule has a terminal production and the terminal bound is
  finite. More generally, wherever `Γ̄` is finite at every rule, the relative error of the `j`-th
  iterate from zero is at most `(1 − υ_min)^j`, `υ_min` III.6's modulus at `Γ̄` (IX.12(c′)); on
  IX.W1 `υ_min = 0` and the gap closes at order `1/n` (IX.12(c)).
- `rule_truncation_upper`: the least fixed point of the ball with its edge held at `+∞`, solved in anchored
  logarithms (`logsolve.LogSystem`, so solved charges past a double do not overflow) and CHECKED as a
  supersolution of the whole countable operator, hence `Γ̄(R) ≤` it (IX.121(a), Park); IX.12(a) proves the rule
  truncation decreases to `Γ̄` as its level grows under a charge floor, at unnormalised shares of share scale at
  most one, productive or not.
- `rule_cut_ends` (with `kept_row`, `cut_rows`, `tail_error_bounds`): at a rule with infinitely many productions
  (an `InfiniteRow`) a KEPT SET keeps finitely many of them (IX.D52). The LOWER END `low_{A,tsc}` prices the dropped
  tail as one terminal production, the TAIL STOP, carrying the tail share (as the caller states it at an
  `InfiniteRow`) at a caller-given charge `tsc`; it is at most `Γ̄_sp` where `tsc` is at most every dropped charge
  (IX.145(a)). The CUT prices at the kept shares as they
  are; its least fixed point lies above `Γ̄_sp` at every charge and shares (IX.12(d)). The RENORMALISED CUT divides
  the kept shares by their share scale (shares, a pricing coordinate; never a probability row); it is offered
  exactly where IX.145(b), (c) and IX.12(d) state something of it. With an indexing and a level `n`, the lower and
  the upper system of the joint bracket hold the rules of index above `n` at `tsc` and at `+∞` (IX.145(e)). The
  pair is called a bracket only under a charge floor at share scale at most one (IX.145(h): without a floor
  the cut and the renormalised cut converge to the greatest fixed point on IX.W3). `cut_rows` brackets the output
  row (IX.145(f)); `tail_error_bounds` evaluates IX.145(g)'s bounds in exact rationals before any solve.
- `renormalised_rule_truncation`, `productive_rule_truncation`: IX.D52's two rule truncations at `N` for an
  indexing of the rules (IX.145(d)); each converges to `Γ̄_sp` only at the hypotheses its clause states.
- `finishing_lower`, `expected_charge_lower`: for a law that is READ (its rows are data, never
  installed), `T_Q^j(0)(R) = Q_R(height ≤ j) ≤ q(R)` (IX.110(a)) and the partial sums `Σ_{k<j} M_Q^k d^γ_Q ≤
  Γ̄^γ_Q` (IX.D5, IX.109(a)). One-sided: no upper end is offered.
- `fold`, `fold_law`: a map of the rules onto finitely many classes. Along a bisimulation merge the solved
  charge is pulled back, `Γ̄_sp = Γ̄′∘π` (IX.81(a)), and the finite grammar is priced by the package; for a law
  lumpable over the classes the finishing probability is constant on classes, the global rate is the
  quotient's (IX.113(a)), and finishing reads `ρ(M_𝔓) ≤ 1` where every rule can finish (IX.113(b)). The class
  map is CHECKED when the description is a one-counter pattern and the map is constant per index from a level
  on; otherwise it is the caller's promise, spot-checked at the rules the caller lists. The local rate is not
  carried by a fold (IX.113(c): on IX.W12 `ρ_loc = 9/10` while the quotient's mean is `3/2`).
- `linear_one_counter_test`: whether a linear law-homogeneous law on a one-counter pattern finishes, and whether
  it has finite expected size, decided by IX.118's criterion in exact arithmetic on the finite rows, at any
  finite number of rules per level and with nothing promised.
- `local_rate_lower`: `ρ(M_Q|_F) ≤ ρ_loc` for a finite window `F` (IX.42(a), at an irreducible mean matrix), with
  a Collatz–Wielandt vector checked under outward rounding; above one it is the finite certificate of local
  survival (IX.69(a)).
- `equal_shares`: the equal-share profile of a rule with finitely many productions; at a rule with infinitely
  many productions there is none (IX.111) and the request is refused, naming the alternatives (IX.105(b)).

**Hypotheses.** A clause's hypotheses are checked where finite data can show them and otherwise named as the
caller's promise: a declared charge floor, share scale or terminal bound (`CountableGrammar(...,
charge_floor=…)`), or a `promised=` entry (`PRODUCTIVE`, `IRREDUCIBLE`, `POSITIVE`, `CAN_FINISH`). Productivity of
a countable skeleton is never reported as checked (IX.12(a), IX.124): an upper end of `∞` at depth `n` says the rule
was not shown productive within `n` references, not that it is not productive. A promise that the rows read show
false is refused. Every result records which hypotheses were
checked and which were promised. The numbers given exactly (`int`, `fractions.Fraction`; a `float` is read as the
rational it stores) are checked in exact arithmetic; the iterates are certified under outward rounding for those
exact numbers (`certify`).

Truncated balls are not grammars the program accepts (their edge rules may have no production): a ball's systems
are `operator.System` and `logsolve.LogSystem`, never `Grammar`.

## Implements
IX.D3, IX.D4, IX.D5, IX.D6, IX.D7, IX.D9 (the objects); IX.12(a) (the iterates read the ball; the brackets and the
rule truncation under a charge floor at share scale at most one, productive or not), IX.11(b) (the two limits agree
under a charge floor), IX.98(a) (IX.98-P1: the ends and the greatest fixed point), IX.121(a) (Park and graded
soundness), IX.12(c′) with IX.18(e) (the a priori rate), IX.12(c) (no rate in general); IX.110(a) (IX.110-P1),
IX.109(a), IX.121(c) (a read law from below); IX.81(a) (the fold of a pricing), IX.113(a), (b) (the fold of a lumpable
law), IX.113(c) (what a fold does not carry); IX.118 (the linear one-counter test); IX.42(a), IX.69(a) (the local rate
from below, the finite certificate of local survival); IX.111, IX.105(b) (no equal shares at a rule with infinitely
many productions); IX.D52, IX.145(a)–(g), IX.12(d), IX.145(c) (the rule cut, its two ends, the renormalised cut, the
two rule truncations, the joint bracket, the bracketed row, the error in the tail's share).

## Scope
Rules with finitely many productions in every computation but the rule cut (`rule_cut_ends`, `kept_row`), which
keeps a finite prefix of an `InfiniteRow` and reads its tail through the tail share the description supplies.
The rule cut computes on the rules reached from one rule along kept productions, finitely many (or, with a level
`n`, finitely many of index at most `n`); kept sets are prefixes of each rule's enumeration.
Floating point with outward rounding for the iterates, the ends and the certificates (IEEE-754 round-to-nearest
assumed, as in `certify`); the finite grammar of a fold is priced by the package's solver at the doubles nearest
the exact description.
"""

from __future__ import annotations

import functools
import math
from collections import Counter, deque
from collections.abc import Callable, Hashable, Iterable, Mapping, Sequence
from dataclasses import dataclass, field, replace
from fractions import Fraction
from typing import Any

import numpy as np
import scipy.sparse as sp
from scipy.sparse.csgraph import connected_components

from .certify import ENTRY_ERROR as _ENTRY_ERROR
from .certify import SUBNORMAL as _SUBNORMAL
from .certify import U as _U
from .certify import _lower_ratio, _upper_ratio, certify_radius, down, mulvec_bounds, up
from .certify import gamma as dot_error
from .errors import InvalidArgument, NotProductive, Refused, SolveFailed, Undecided, UnknownName, WrongType
from .graph import productivity
from .logsolve import LogSystem, solve_log
from .operator import System, operator_bounds
from .solve_bracket import log_lower_bracket, log_upper_bracket

PRODUCTIVE = "productive skeleton"
IRREDUCIBLE = "irreducible mean matrix"
POSITIVE = "proper strictly positive law"
CAN_FINISH = "every rule can finish"
PROMISES = (PRODUCTIVE, IRREDUCIBLE, POSITIVE, CAN_FINISH)

LARGEST = float(np.finfo(float).max)

CHECKED, PROMISED, FAILS, UNKNOWN = "checked", "promised", "fails", "unknown"


# -- exact numbers --------------------------------------------------------------------------------------------


def _exact(value: Any, what: str) -> Fraction:
    """`value` as the rational it denotes (a float as the rational it stores); finite and nonnegative."""
    if isinstance(value, bool) or not isinstance(value, (int, Fraction, float, np.integer, np.floating)):
        raise WrongType(f"{what} is a number (int, fractions.Fraction or float), got {value!r}")
    if isinstance(value, (float, np.floating)) and not math.isfinite(float(value)):
        raise InvalidArgument(f"{what} is finite, got {value!r}")
    # Python's own numbers: a Fraction built on a NumPy integer keeps its 64 bits and overflows in silence
    q = Fraction(int(value) if isinstance(value, np.integer) else float(value) if isinstance(value, np.floating) else value)
    if q < 0:
        raise InvalidArgument(f"{what} is nonnegative, got {value!r}")
    return q


FLOATS_ARE_EXACT = "a float is read as the exact number it stores (0.3 + 0.7 is not one): write the row in fractions.Fraction"


def _fdown(q: Fraction) -> float:
    """The largest double at most `q` (`q ≥ 0`; the largest double past it)."""
    try:
        f = float(q)
    except OverflowError:
        return LARGEST
    return float(np.nextafter(f, -np.inf)) if Fraction(f) > q else f


def _double(q: Fraction, what: str) -> float:
    """The double nearest `q`, for the package's finite solvers; refused past the largest double."""
    try:
        return float(q)
    except OverflowError:
        raise InvalidArgument(f"{what} is past the largest double, and the finite system is solved in doubles") from None


def _natural(value: Any, what: str) -> int:
    if isinstance(value, bool) or not isinstance(value, (int, np.integer)) or value < 0:
        raise InvalidArgument(f"{what} is a nonnegative integer, got {value!r}")
    return int(value)


def _promises(promised: Any, known: Sequence[str]) -> set:
    """The caller's `promised=` as a set of the names in `known` (one name may be given bare)."""
    out = {promised} if isinstance(promised, str) else set(promised)
    if out - set(known):
        raise InvalidArgument(f"unknown promises {sorted(map(repr, out - set(known)))}; the names here are {tuple(known)}")
    return out


def _fup(q: Fraction) -> float:
    """The least double at least `q` (`inf` past the largest double)."""
    try:
        f = float(q)
    except OverflowError:
        return math.inf
    return float(np.nextafter(f, np.inf)) if Fraction(f) < q else f


# -- the description ------------------------------------------------------------------------------------------


@dataclass(frozen=True)
class InfiniteRow:
    """A rule with countably many productions, indexed `k = 0, 1, 2, …`: `production(k)` gives the `k`-th as
    `(refs, charge, share)` (a grammar's; no equal-share default exists here, IX.111).

    The rule cut (`rule_cut_ends`) keeps finitely many of them and reads the dropped tail through its tail share
    and a lower bound on its charges, which the finite description cannot compute from `production` alone, so
    they are the CALLER'S STATEMENT, entered in every result's `hypotheses` as promises: `share_scale` (the `Σ_k
    sp_k`) or `tail_share` (a function `k ↦ Σ_{j≥k} sp_j`) give the tail share as the caller states it, exactly;
    `share_scale_bound` (a number the caller states to be at least `Σ_k sp_k`) gives an upper bound on it as the
    caller states it; with none of them the tail share is unknown and the cut is refused at this rule. Two of them
    given together must agree at every kept set read. A bound gives sound lower ends and no convergence: a share the
    row does not have stays on the tail stop at every kept set, so the lower ends stay below the solved charge.
    `tail_charge_bound` (a function `k ↦` a lower bound on the charges of the productions `j ≥ k`, as the caller
    states it) is the caller's statement on the tail's charges. Only the kept sum is read from `production`. Every
    other computation of this module reads rules with finitely many productions and refuses a rule given this
    way; `equal_shares` refuses the equal-share profile here (IX.111)."""

    production: Callable[[int], tuple]
    share_scale: Any = None
    tail_share: Callable[[int], Any] | None = None
    share_scale_bound: Any = None
    tail_charge_bound: Callable[[int], Any] | None = None


@dataclass(frozen=True)
class _Production:
    refs: tuple  # the referenced rules, once per reference
    first: Fraction  # the charge (grammar) or the row entry (law)
    second: Fraction  # the share (grammar) or the charge (law)


@dataclass(frozen=True)
class _Pattern:
    """A one-counter pattern (IX.D9): boundary rows at the levels below `n_boundary`, one interior list per index."""

    n_boundary: int
    indices: tuple
    boundary: Mapping  # (level, index) -> rows; references (level, index)
    interior: Mapping  # index -> rows; references (shift, index)


class _Description:
    """The shared part of `CountableGrammar` and `CountableLaw`: a start, a row function, a cache, the ball."""

    _kind = ""

    def __init__(self, start: Hashable, out: Callable[[Hashable], Any], *, name: str | None = None):
        if not callable(out):
            raise WrongType("`out` is a function from a rule to its productions")
        self.start = start
        self._out = out
        self.name = name
        self.pattern: _Pattern | None = None
        self.index: Callable[[Hashable], int] | None = None  # an indexing of the rules by the naturals, if known
        self._rows: dict = {}
        self._floor_fails = False  # whether a charge read lies below the declared floor

    def _raw(self, rule: Hashable):
        return self._out(rule)

    def productions(self, rule: Hashable) -> tuple:
        """The productions of `rule` as `(refs, value, value)` triples of exact numbers (cached once they pass
        every check of the row: a row refused is refused at every read)."""
        if rule not in self._rows:
            raw = self._raw(rule)
            if isinstance(raw, InfiniteRow):
                raise Refused(f"rule {rule!r} has infinitely many productions; this computation reads rules with "
                              "finitely many productions only (IX.12(a): the iterate reads finitely many rules "
                              "where every rule has finitely many productions)")
            try:
                entries = list(raw)
            except TypeError:
                raise WrongType(f"the productions of {rule!r} are a finite sequence, got {raw!r}") from None
            if not entries:
                raise InvalidArgument(f"rule {rule!r} has no production")
            rows = tuple(self._normalise(rule, entries))
            self._validate(rule, rows)
            self._rows[rule] = rows
        return self._rows[rule]

    def _normalise(self, rule, entries) -> list:
        """The entries a description lists for a rule, each in its own form; every kind of description says how."""
        raise WrongType(f"{type(self).__name__} does not say how its productions are listed")

    def _validate(self, rule, rows) -> None:
        """Refuse a row that is none, or that shows a promise of the description false."""

    def __repr__(self) -> str:
        name = f" {self.name!r}" if self.name is not None else ""
        kind = "" if self.pattern is None else \
            f": one-counter pattern, {self.pattern.n_boundary} boundary level(s), indices {list(self.pattern.indices)}"
        return f"<{type(self).__name__}{name} start={self.start!r}{kind}{self._stated()}>"

    def _stated(self) -> str:
        """What the description says of every rule, for `repr`."""
        return ""

    def ball(self, rule: Hashable, depth: int) -> "Ball":
        """The rules within `depth` references of `rule`, and the productions of those within fewer (IX.12(a))."""
        return _build_ball(self, rule, _natural(depth, "a depth"))

    def _refuse_false(self, promised: set) -> None:
        """Refuse the promise of a productive skeleton, or of an irreducible mean matrix, where the finite rows of a
        pattern show it false (elsewhere the rows show neither)."""
        pat = self.pattern
        if pat is not None and PRODUCTIVE in promised:
            stuck = _cannot_finish(self, lambda p: True)
            if stuck:
                raise Refused(f"no terminal production can be reached from the rule {stuck[0]!r} of the pattern, so it is not "
                              "productive: the promise of a productive skeleton is false (IX.W86)")
        if pat is not None and IRREDUCIBLE in promised:
            shifts = {n - pat.n_boundary for k in pat.indices for p in self.productions((pat.n_boundary, k)) if p.first > 0
                      for n, _ in p.refs}
            for way, missing in (("upward", not any(j > 0 for j in shifts)), ("downward", not any(j < 0 for j in shifts))):
                if missing:
                    raise Refused("the promise of an irreducible mean matrix is false: it is not irreducible where the "
                                  f"interior has no {way} reference")


def _refs(rule, refs, what: str) -> tuple:
    if isinstance(refs, (str, bytes)) or not isinstance(refs, (tuple, list)):
        raise WrongType(f"the references of a production of {rule!r} are a tuple of rules, got {refs!r} ({what})")
    return tuple(refs)


class CountableGrammar(_Description):
    """A countable skeleton with a charge and a share profile, given by a finite description (IX.D1–IX.D4).

    `out(rule)` gives the productions of a rule as a finite sequence of `(refs, charge, share)`: `refs` the referenced
    rules, once per reference; `charge > 0` (IX.D2); `share > 0` measured against one (IX.D3; a share profile where
    the shares of every rule sum to one, unnormalised shares otherwise). A pair `(refs, charge)` with no share gives
    the rule the equal-share profile `1/n_R` (a rule with finitely many productions; at a rule with infinitely many
    productions there is none, IX.111). `out` may return an `InfiniteRow`.

    The caller's promises about the rules no computation reads (checked at every rule read, refused there when
    false): `charge_floor` (a `c > 0` at most every charge, IX.D2), `share_scale` (`"at most one"` or `"one"` at
    every rule), `terminal_bound` (a `B` with a terminal production `e` of every rule having `γ(e)/sp_e ≤ B`).
    A one-counter pattern computes all three from its finite rows (`one_counter`), so they are checked there.
    """

    _kind = "grammar"

    def __init__(self, start: Hashable, out: Callable[[Hashable], Any], *, charge_floor: Any = None,
                 share_scale: str | None = None, terminal_bound: Any = None, name: str | None = None):
        super().__init__(start, out, name=name)
        self.charge_floor = None if charge_floor is None else _exact(charge_floor, "the charge floor")
        if self.charge_floor is not None and self.charge_floor <= 0:
            raise InvalidArgument("a charge floor is positive (IX.D2)")
        if share_scale not in (None, "at most one", "one"):
            raise InvalidArgument(f"share_scale is None, 'at most one' or 'one', got {share_scale!r}")
        self.share_scale = share_scale
        self.terminal_bound = None if terminal_bound is None else _exact(terminal_bound, "the terminal bound")
        self.status = {"charge floor": PROMISED if charge_floor is not None else UNKNOWN,
                       "share scale": PROMISED if share_scale is not None else UNKNOWN,
                       "terminal bound": PROMISED if terminal_bound is not None else UNKNOWN}

    def _normalise(self, rule, entries) -> list:
        out = []
        n = len(entries)
        for e in entries:
            if not isinstance(e, (tuple, list)) or len(e) not in (2, 3):
                raise WrongType(f"a production of {rule!r} is (refs, charge) or (refs, charge, share), got {e!r}")
            if len(e) != len(entries[0]):
                raise InvalidArgument(f"the productions of {rule!r} give a share at some and none at others: give every "
                                      "share, or none (equal shares)")
            share = Fraction(1, n) if len(e) == 2 else _exact(e[2], f"a share at {rule!r}")
            out.append(_Production(_refs(rule, e[0], "grammar"), _exact(e[1], f"a charge at {rule!r}"), share))
        return out

    def _validate(self, rule, rows) -> None:
        for p in rows:
            if p.first <= 0:
                raise InvalidArgument(f"a charge is positive (IX.D2); rule {rule!r} has {p.first}")
            if p.second <= 0:
                raise InvalidArgument(f"a share is positive (IX.D3); rule {rule!r} has {p.second}")
            self._check_floor(rule, p.first)
        scale = sum(p.second for p in rows)
        if (self.share_scale == "one" and scale != 1) or (self.share_scale == "at most one" and scale > 1):
            raise InvalidArgument(f"the shares of {rule!r} sum to {scale}: the promised share scale "
                                  f"({self.share_scale}) is false; {FLOATS_ARE_EXACT}")
        bound = _terminal_bound(rows)
        if self.terminal_bound is not None and (bound is None or bound > self.terminal_bound):
            raise InvalidArgument(f"rule {rule!r} has no terminal production within the promised terminal bound "
                                  f"{self.terminal_bound}")

    def _check_floor(self, rule, charge: Fraction) -> None:
        """Refuse a charge below the promised floor."""
        if self.charge_floor is not None and charge < self.charge_floor:
            self._floor_fails = True  # remembered: a later call that does not read this rule claims nothing of the floor
            raise InvalidArgument(f"the charge floor {self.charge_floor} is above the charge {charge} at rule "
                                  f"{rule!r}: the promise is false")

    def _stated(self) -> str:
        said = [f"{what} {value} ({_floor_status(self) if what == 'charge floor' else self.status[what]})" for what, value in
                (("charge floor", self.charge_floor), ("share scale", self.share_scale),
                 ("terminal bound", self.terminal_bound)) if value is not None]
        return f"; {', '.join(said)}" if said else ""

    @classmethod
    def chain(cls, row: Callable[[int], Sequence], **promises) -> "CountableGrammar":
        """A chain grammar (IX.D7): rules `0, 1, 2, …` (`R_n` is `n`, the start `0`), every production of `R_n`
        referencing only `R_{n+1}`. `row(n)` gives `R_n`'s productions as `(k, charge, share)` or `(k, charge)`, `k`
        the number of references to `R_{n+1}`. The keywords are `CountableGrammar`'s promises and `name`."""
        g = cls(0, _chain_out(row), **promises)
        g.index = int  # R_n has index n
        return g

    @classmethod
    def one_counter(cls, boundary: Mapping, interior: Mapping, n_boundary: int, *, start: Hashable = None,
                    name: str | None = None) -> "CountableGrammar":
        """A one-counter pattern (IX.D9): rules `(n, k)`, `n ≥ 0` the level and `k` an index of `interior`.

        `interior[k]` is the list copied at every interior level `n ≥ n_boundary`, each production `(shifts,
        charge[, share])` with `shifts` a tuple of `(j, k′)`, one per reference to `R_{n+j,k′}` (every `j ≥
        −n_boundary`). `boundary[(n, k)]` gives the productions at each boundary level `n < n_boundary`, references
        `(level, k′)` absolute. The start is `(0, k)` for the first index unless given. The charge floor, the share
        scale and the terminal bound are computed from these finite rows: CHECKED."""
        pattern = _make_pattern(boundary, interior, n_boundary)
        g = cls(_pattern_start(pattern, start), _pattern_out(pattern), name=name)
        g.pattern = pattern
        g.index = _level  # R_{n,k} has index n
        rows = [g.productions((n, k)) for n in range(pattern.n_boundary + 1) for k in pattern.indices]
        g.charge_floor = min(p.first for r in rows for p in r)
        scales = [sum(p.second for p in r) for r in rows]
        g.share_scale = "one" if all(s == 1 for s in scales) else "at most one" if all(s <= 1 for s in scales) \
            else None
        bounds = [_terminal_bound(r) for r in rows]
        g.terminal_bound = max(bounds) if all(b is not None for b in bounds) else None
        g.status = {"charge floor": CHECKED,
                    "share scale": CHECKED if g.share_scale is not None else FAILS,
                    "terminal bound": CHECKED if g.terminal_bound is not None else FAILS}
        return g


class CountableLaw(_Description):
    """A law READ on a countable skeleton, given by a finite description (IX.D5): its rows are data, never
    installed. `out(rule)` gives the productions as `(refs, probability)` or `(refs, probability,
    charge)`, the charge (default one, the expected size) read by `expected_charge_lower`; it may be zero, as nothing
    is priced here. The rows are not required to sum to one: each function names where it reads a proper row, or says
    whether the rows it read are."""

    _kind = "law"

    def _normalise(self, rule, entries) -> list:
        out = []
        for e in entries:
            if not isinstance(e, (tuple, list)) or len(e) not in (2, 3):
                raise WrongType(f"a row entry of {rule!r} is (refs, probability) or (refs, probability, charge), "
                                f"got {e!r}")
            charge = Fraction(1) if len(e) == 2 else _exact(e[2], f"a charge at {rule!r}")
            out.append(_Production(_refs(rule, e[0], "law"), _exact(e[1], f"a row entry at {rule!r}"), charge))
        return out

    @classmethod
    def chain(cls, row: Callable[[int], Sequence], *, name: str | None = None) -> "CountableLaw":
        """A law on a chain grammar (IX.D7): `row(n)` gives `R_n`'s entries `(k, probability[, charge])`, `k` the
        number of references to `R_{n+1}`; rules `0, 1, 2, …`, the start `0`."""
        return cls(0, _chain_out(row), name=name)

    @classmethod
    def one_counter(cls, boundary: Mapping, interior: Mapping, n_boundary: int, *, start: Hashable = None,
                    name: str | None = None) -> "CountableLaw":
        """A law-homogeneous law on a one-counter pattern (IX.D9): the rows as in `CountableGrammar.one_counter`,
        with `(shifts, probability[, charge])` in place of `(shifts, charge[, share])`: the same interior rows at
        every interior level."""
        pattern = _make_pattern(boundary, interior, n_boundary)
        law = cls(_pattern_start(pattern, start), _pattern_out(pattern), name=name)
        law.pattern = pattern
        for n in range(pattern.n_boundary + 1):
            for k in pattern.indices:
                law.productions((n, k))
        return law


def _level(rule) -> int:
    return int(rule[0])


def _chain_out(row: Callable[[int], Sequence]) -> Callable:
    if not callable(row):
        raise WrongType("`row` is a function from a level n to the productions of R_n")

    def out(n):
        if not (isinstance(n, (int, np.integer)) and n >= 0):
            raise InvalidArgument(f"the rules of a chain are 0, 1, 2, …, got {n!r}")
        raw = row(int(n))
        if isinstance(raw, InfiniteRow):
            base = raw.production

            def production(k, n=int(n)):
                e = base(k)
                if not isinstance(e, (tuple, list)) or len(e) < 2 or not isinstance(e[0], (int, np.integer)) \
                        or e[0] < 0:
                    raise WrongType(f"a chain production is (k, value[, value]) with k ≥ 0 references, got {e!r}")
                return ((n + 1,) * int(e[0]),) + tuple(e[1:])

            return replace(raw, production=production)
        entries = []
        for e in raw:
            if not isinstance(e, (tuple, list)) or len(e) < 2 or not isinstance(e[0], (int, np.integer)) or e[0] < 0:
                raise WrongType(f"a chain production is (k, value[, value]) with k ≥ 0 references, got {e!r}")
            entries.append(((int(n) + 1,) * int(e[0]),) + tuple(e[1:]))
        return entries

    return out


def _make_pattern(boundary: Mapping, interior: Mapping, n_boundary: int) -> _Pattern:
    if not (isinstance(n_boundary, (int, np.integer)) and n_boundary >= 1):
        raise InvalidArgument("a one-counter pattern has at least one boundary level (IX.D9: n_∂ ≥ 1)")
    if not isinstance(interior, Mapping) or not interior:
        raise WrongType("`interior` maps each index to its interior productions (a nonempty mapping)")
    if not isinstance(boundary, Mapping):
        raise WrongType("`boundary` maps each (level, index) below n_boundary to its productions")
    n_boundary = int(n_boundary)

    def copied(rows, where) -> tuple:  # a later change to the caller's lists changes nothing here
        try:  # a level or a shift as Python's own integer: a NumPy one would overflow in the exact arithmetic
            return tuple((tuple((int(j) if isinstance(j, np.integer) else j, k) for j, k in e[0]), *e[1:]) for e in rows)
        except (TypeError, ValueError, IndexError):
            raise WrongType(f"a production of {where} is (references, value[, value]), the references a tuple of pairs "
                            f"(level or shift, index), one per reference; got {rows!r}") from None

    boundary = {key: copied(rows, f"the boundary rule {key!r}") for key, rows in boundary.items()}
    interior = {k: copied(rows, f"the interior list of index {k!r}") for k, rows in interior.items()}
    indices = tuple(interior)
    for n in range(n_boundary):
        for k in indices:
            if not boundary.get((n, k)):
                raise InvalidArgument(f"the boundary rule {(n, k)!r} has no productions (IX.D9)")
    for key in boundary:
        if not (isinstance(key, tuple) and len(key) == 2 and 0 <= key[0] < n_boundary and key[1] in interior):
            raise InvalidArgument(f"{key!r} is not a boundary rule (level below {n_boundary}, an index of interior)")
    for k, rows in interior.items():
        if not rows:
            raise InvalidArgument(f"the interior list of index {k!r} is empty (IX.D9)")
        for e in rows:
            for j, k2 in e[0]:
                if not isinstance(j, (int, np.integer)) or j < -n_boundary or k2 not in interior:
                    raise InvalidArgument(f"an interior reference is (shift ≥ −n_∂, index), got {(j, k2)!r}")
    for rows in boundary.values():
        for e in rows:
            for m, k2 in e[0]:
                if not isinstance(m, (int, np.integer)) or m < 0 or k2 not in interior:
                    raise InvalidArgument(f"a boundary reference is (level ≥ 0, index), got {(m, k2)!r}")
    return _Pattern(int(n_boundary), indices, boundary, interior)


def _pattern_rule(pattern: _Pattern, rule: Any) -> tuple:
    """`rule` as a rule `(level, index)` of the pattern, or refused."""
    if not (isinstance(rule, tuple) and len(rule) == 2 and isinstance(rule[0], (int, np.integer)) and rule[0] >= 0
            and any(rule[1] == k for k in pattern.indices)):
        raise InvalidArgument(f"the rules of this one-counter pattern are (level, index), the level 0, 1, 2, … and the "
                              f"index one of {list(pattern.indices)}; got {rule!r}")
    return int(rule[0]), rule[1]


def _pattern_start(pattern: _Pattern, start: Any) -> tuple:
    return (0, pattern.indices[0]) if start is None else _pattern_rule(pattern, start)


def _pattern_out(pattern: _Pattern) -> Callable:
    def out(rule):
        n, k = _pattern_rule(pattern, rule)
        if n < pattern.n_boundary:
            return [(tuple(e[0]),) + tuple(e[1:]) for e in pattern.boundary[(n, k)]]
        return [(tuple((n + j, k2) for j, k2 in e[0]),) + tuple(e[1:]) for e in pattern.interior[k]]

    return out


def _terminal_bound(rows) -> Fraction | None:
    """`min_e γ(e)/sp_e` over the terminal productions of a rule (None without one): `Γ̄(R)` lies below it
    (IX.18(e)(i))."""
    values = [p.first / p.second for p in rows if not p.refs]
    return min(values) if values else None


# -- the ball -------------------------------------------------------------------------------------------------


@dataclass(frozen=True, eq=False)
class Ball:
    """The rules within `depth` references of `centre` (IX.12(a)): `rules` in order of distance (the centre
    first), `distance` per rule; the first `inner` rules (distance below `depth`) have their productions read,
    the others are the edge. Per production read: its rule `rule_of` (an inner index), its references `C` (a
    sparse count matrix over `rules`), and the two exact values of the description bracketed by doubles
    (`first_lo ≤ first ≤ first_hi`, likewise `second`): charge and share for a grammar, row entry and charge for a
    law. A ball is not a grammar: its edge rules carry no productions."""

    centre: Hashable
    depth: int
    rules: tuple
    distance: np.ndarray
    inner: int
    rule_of: np.ndarray
    C: sp.csr_matrix
    first_lo: np.ndarray
    first_hi: np.ndarray
    second_lo: np.ndarray
    second_hi: np.ndarray
    exact: tuple = field(repr=False)  # the exact rows of the inner rules

    def system(self, edge: str = "zero") -> tuple[System, tuple]:
        """The charged operator of a grammar's ball with its edge held, as an `operator.System` over the rules it
        keeps (`n_R = 1`: shares measured against one), and those rules.

        `edge="zero"`: every inner rule, the references to the edge dropped (they add `0` to `γ_x`), at the
        lower doubles of the charges and the upper doubles of the shares (an operator below the exact one).
        `edge="infinity"`: the productions referencing the edge dropped (`1/∞ = 0`); the rules kept are the rules
        productive within the ball (the least set of rules with a production all of whose references are in it),
        the others are `+∞`, with the productions referencing them dropped; at the upper doubles of the charges and
        the lower doubles of the shares (an operator above the exact one)."""
        if edge not in ("zero", "infinity"):
            raise InvalidArgument(f"edge is 'zero' or 'infinity', got {edge!r}")
        n = self.inner
        if edge == "zero":
            C = self.C[:, :n]
            return System(self.first_lo, C, self.second_hi, np.ones(n), self.rule_of), self.rules[:n]
        # a share whose lower double is 0, or a charge whose upper double is ∞, adds nothing to the harmonic sum of
        # the operator above the exact one: the production drops out (which only raises the operator)
        keep, idx, C, rule_of = _productive_part(self.C, self.rule_of, len(self.rules),
                                                 (self.second_lo > 0) & np.isfinite(self.first_hi))
        return (System(self.first_hi[keep], C, self.second_lo[keep], np.ones(len(idx)), rule_of),
                tuple(self.rules[i] for i in idx))


def _productive_part(C: sp.csr_matrix, rule_of: np.ndarray, n_rules: int, usable: np.ndarray):
    """The rules productive along the `usable` productions (the others are `+∞`), and the productions between them:
    `(keep, idx, C, rule_of)`, the productions kept (a mask), the productive rules, and the kept productions'
    references and rules counted in `idx`."""
    alive = np.zeros(n_rules, dtype=bool)
    if usable.any():
        alive = productivity(C[usable], rule_of[usable], n_rules)[0] > 0
    keep = usable & (np.asarray((C > 0).astype(float) @ (~alive).astype(float)).ravel() == 0)
    idx = np.flatnonzero(alive)
    local = np.full(n_rules, -1)
    local[idx] = np.arange(len(idx))
    return keep, idx, C[keep][:, idx].tocsr(), local[rule_of[keep]]


def _build_ball(desc: _Description, centre: Hashable, depth: int) -> Ball:
    distance = {centre: 0}
    order = [centre]
    queue = deque([centre])
    while queue:
        r = queue.popleft()
        d = distance[r]
        if d >= depth:
            continue
        for p in desc.productions(r):
            for s in p.refs:
                if s not in distance:
                    distance[s] = d + 1
                    order.append(s)
                    queue.append(s)
    order.sort(key=lambda r: distance[r])  # stable: BFS order within a distance
    index = {r: i for i, r in enumerate(order)}
    inner = sum(1 for r in order if distance[r] < depth)
    rule_of, rows, cols, vals, exact = [], [], [], [], []
    f_lo, f_hi, s_lo, s_hi = [], [], [], []
    for i, r in enumerate(order[:inner]):
        prods = desc.productions(r)
        exact.append(prods)
        for p in prods:
            k = len(rule_of)
            rule_of.append(i)
            for s, c in Counter(p.refs).items():
                rows.append(k)
                cols.append(index[s])
                vals.append(float(c))
            f_lo.append(_fdown(p.first))
            f_hi.append(_fup(p.first))
            s_lo.append(_fdown(p.second))
            s_hi.append(_fup(p.second))
    C = sp.csr_matrix((vals, (rows, cols)), shape=(len(rule_of), len(order)))
    return Ball(centre, depth, tuple(order), np.array([distance[r] for r in order]), inner,
                np.array(rule_of, dtype=int), C, np.array(f_lo), np.array(f_hi), np.array(s_lo), np.array(s_hi),
                tuple(exact))


def ball(description: _Description, rule: Hashable, depth: int) -> Ball:
    """`description.ball(rule, depth)`: the rules within `depth` references of `rule` (IX.12(a))."""
    return description.ball(rule, depth)


# -- the solved charge from below and from above ---------------------------------------------------------------


def _phi_bounds(ball: Ball, Cb: sp.csr_matrix, x: np.ndarray, side: str) -> np.ndarray:
    """One step of the charged operator at the inner rules from the state `x` over the ball, under outward rounding: a
    lower end of `Φ(x)` (`side="lo"`, at the lower charges and upper shares) or an upper end (`side="hi"`, at the
    upper charges and lower shares). A production referencing a rule at `+∞` drops out, and so does one whose charge
    is past the doubles in the upper end (which only raises it); a rule left with no production is `+∞`."""
    n = ball.inner
    gamma = ball.first_lo if side == "lo" else ball.first_hi
    keep = np.isfinite(gamma) & (np.asarray(Cb @ np.isinf(x).astype(float)).ravel() == 0)
    x0 = np.where(np.isinf(x), 0.0, x)
    m = ball.second_hi if side == "lo" else ball.second_lo
    sys = System(gamma[keep], ball.C[keep], m[keep], np.ones(n), ball.rule_of[keep])
    lo, hi = operator_bounds(sys, x0)
    out = np.minimum(lo, LARGEST) if side == "lo" else hi  # a lower end past the doubles is the largest one
    none = np.bincount(ball.rule_of[keep], minlength=n) == 0
    return np.where(none, np.inf, out)


@dataclass(frozen=True, eq=False)
class SolvedChargeEnds:
    """The iterates of the charged operator at one rule, from zero and from `∞`, depth by depth (IX.D6).

    - `lower_iterates[j] ≤ Φ^j(0)(R) ≤ Γ̄(R)` (outward rounding; IX.121(a): the iterates from zero are a graded
      sequence, sound for lower bounds of the least fixed point).
    - `upper_iterates[j] ≥ Φ^j(∞)(R) ≥ x^⊤(R) ≥ Γ̄(R)`, `x^⊤` the greatest fixed point (IX.98(a)). `∞` at depth `j`
      means the rule was not shown productive within `j` references (`infinite_at_depth`), not that it is not.
    - `is_bracket` is True exactly when a charge floor over all rules and share scale at most one at every rule
      are checked or promised (`hypotheses`): then `x^⊤ = Γ̄` (IX.98(a)) and both ends converge to `Γ̄(R)`
      (IX.98(a), IX.11(b) from above; IX.12(a) from below), on every countable skeleton, productive or not: unnormalised
      shares of share scale at most one, every profile among them (IX.12(a) states it at the iterates from the
      structural bound; the iterates read here are from `∞`, above those, and agree in the limit by IX.11(b)). At a
      rule that is not productive both limits are `∞`. Otherwise the pair is the least end and the greatest end:
      they may converge to two different fixed points (IX.98(b), IX.W3), and above share scale one under a floor
      the two limits differ (IX.11(b), IX.W38(ii)).
    - `claims`: one sentence per clause whose hypotheses `hypotheses` shows checked or promised, worded "under the
      caller's promise that …" for each only promised; no productive skeleton is asked for any of them.
    - `rate` and `gap_bound`: where every rule has a terminal production with a finite terminal bound `B`, at a
      profile under a charge floor `c`, `Γ̄(R) − Φ^j(0)(R) ≤ (1 − c/B)^j Γ̄(R) ≤ gap_bound[j]` (IX.12(c′), III.6's
      modulus at least `γ_min/sup Γ̄`, and `Γ̄ ≤ γ(e)/sp_e` at every terminal `e`, IX.18(e)); `rate = 1 − c/B`.
      None elsewhere: the function computes a rate only from the
      terminal bounds. Wherever `Γ̄` is finite at every rule, the relative error is at most `(1 −
      υ_min)^j`, `υ_min` III.6's modulus at `Γ̄` (IX.12(c′)); on IX.W1 `υ_min = 0` and the gap is of
      order `1/n` (IX.12(c))."""

    rule: Hashable
    depth: int
    lower_iterates: np.ndarray
    upper_iterates: np.ndarray
    is_bracket: bool
    hypotheses: dict
    rate: float | None
    gap_bound: np.ndarray | None
    claims: tuple = ()

    @property
    def lower(self) -> float:
        """The lower end at the last depth."""
        return float(self.lower_iterates[-1])

    @property
    def upper(self) -> float:
        """The upper end at the last depth (`inf` when the rule was not shown productive within it)."""
        return float(self.upper_iterates[-1])

    @property
    def infinite_at_depth(self) -> bool:
        """Whether the upper end is still `∞`: the rule was not shown productive within the depth."""
        return math.isinf(self.upper)

    def __repr__(self) -> str:
        kind = "bracket" if self.is_bracket else "least end, greatest end (not a bracket)"
        return (f"SolvedChargeEnds({self.rule!r}, depth {self.depth}: {kind} [{self.lower:.10g}, {self.upper:.10g}]"
                f"{'' if self.rate is None else f', rate {self.rate:.6g}'}; {self.hypotheses})")


def solved_charge_ends(grammar: CountableGrammar, rule: Hashable, depth: int) -> SolvedChargeEnds:
    """The solved charge at `rule` from below and from above at every depth up to `depth`: `Φ^j(0)(R)` and
    `Φ^j(∞)(R)`, each computed on the ball of radius `depth` with its edge held at `0` and at `+∞` (the iterate at
    depth `j ≤ depth` reads only the productions within `j` references, IX.12(a)). See `SolvedChargeEnds` for the
    guarantee of each output and when the pair is called a bracket (IX.12(a), IX.11(b), IX.98(a)) and given a rate
    (IX.12(c′), IX.18(e))."""
    if not isinstance(grammar, CountableGrammar):
        raise WrongType("solved_charge_ends reads a CountableGrammar (a law is read by finishing_lower)")
    b = grammar.ball(rule, depth)
    lower = np.zeros(depth + 1)
    upper = np.full(depth + 1, np.inf)
    x = np.zeros(len(b.rules))
    y = np.full(len(b.rules), np.inf)
    Cb = (b.C > 0).astype(float).tocsr()
    with np.errstate(over="ignore", divide="ignore", invalid="ignore"):
        for j in range(1, depth + 1):
            x[:b.inner] = _phi_bounds(b, Cb, x, "lo")
            y[:b.inner] = _phi_bounds(b, Cb, y, "hi")
            lower[j], upper[j] = x[0], y[0]
    hyp = _grammar_hypotheses(grammar, b)
    bracket = hyp["charge floor"] in (CHECKED, PROMISED) and hyp["share scale at most one"] in (CHECKED, PROMISED)
    rate = gaps = None
    if (bracket and hyp["share scale one"] in (CHECKED, PROMISED)
            and hyp["terminal bound"] in (CHECKED, PROMISED)):
        c, B = grammar.charge_floor, grammar.terminal_bound
        rate = float(up(1.0 - _fdown(c / B)))  # 1 − c/B rounded up
        gaps = np.empty(depth + 1)
        gaps[0] = _fup(_terminal_bound(grammar.productions(rule)))  # Γ̄(R) ≤ min_e γ(e)/sp_e (IX.18(e))
        with np.errstate(under="ignore"):
            for j in range(1, depth + 1):
                gaps[j] = up(gaps[j - 1] * rate)
    claims = ["IX.121(a): at every depth the iterate from zero lies below Γ̄(R)",
              "IX.98(a): at every depth the iterate from ∞ lies above the greatest fixed point, itself above Γ̄(R)"]
    need = ("charge floor", "unnormalised shares", "share scale at most one")
    if bracket and _holds(hyp, *need):
        claims += [
            _claim("IX.12(a): the iterates from zero increase to Γ̄ at every rule, productive skeleton or not (∞ at a "
                   "rule that is not productive)", hyp, *need),
            _claim("IX.11(b): the limits of the iterates from zero and from ∞ agree at every rule, productive "
                   "skeleton or not", hyp, *need),
            _claim("IX.98(a): the greatest fixed point is Γ̄ and the iterates from ∞ decrease to the greatest fixed "
                   "point", hyp, *need)]
    return SolvedChargeEnds(rule, depth, lower, upper, bracket, hyp, rate, gaps, tuple(claims))


def _floor_status(grammar: CountableGrammar) -> str:
    """The status of the charge floor against EVERY row the description has read, refused ones included: FAILS where
    a charge read lies below the declared floor, else the declared status."""
    if grammar.charge_floor is None:
        return UNKNOWN
    if grammar._floor_fails:
        return FAILS
    return grammar.status["charge floor"]


def _grammar_hypotheses(grammar: CountableGrammar, b: Ball) -> dict:
    """The status of each hypothesis: checked on the finite rows of a pattern, promised by the caller (and true at
    every rule read), or unknown / failing."""
    scales = [sum(p.second for p in rows) for rows in b.exact]
    st = grammar.status
    complete = grammar.pattern is not None

    def scale(ok_read: bool, promised: bool) -> str:
        if not ok_read:
            return FAILS
        if complete:
            return CHECKED if promised else FAILS
        return PROMISED if promised else UNKNOWN

    at_most = grammar.share_scale in ("at most one", "one")
    hyp = {"charge floor": _floor_status(grammar),
           "unnormalised shares": CHECKED if complete else DESCRIBED,  # 0 < sp < ∞, the description's own contract
           "share scale at most one": scale(all(s <= 1 for s in scales), at_most),
           "share scale one": scale(all(s == 1 for s in scales), grammar.share_scale == "one"),
           "terminal bound": st["terminal bound"] if grammar.terminal_bound is not None else
           (FAILS if complete else UNKNOWN)}
    return hyp


@dataclass(frozen=True)
class RuleTruncation:
    """`upper ≥ Γ̄(R)`: a supersolution of the charged operator, CHECKED under outward rounding, on the ball of radius
    `depth` with its edge held at `+∞` and `+∞` beyond; by Park induction it lies above the least fixed point
    (IX.121(a)). It is the least fixed point of that truncation up to the solver's tolerance; IX.12(a) proves the rule
    truncation decreases to `Γ̄(R)` as its level grows under a charge floor, at unnormalised shares of share scale at
    most one, productive or not. `∞` (`infinite_at_depth`) when the rule is not shown productive within the ball.
    `log_upper` is its natural logarithm (finite where `upper` overflows)."""

    rule: Hashable
    depth: int
    upper: float
    log_upper: float

    @property
    def infinite_at_depth(self) -> bool:
        """Whether the upper end is `∞`: the rule was not shown productive within the ball."""
        return math.isinf(self.log_upper)


def rule_truncation_upper(grammar: CountableGrammar, rule: Hashable, depth: int) -> RuleTruncation:
    """An upper end of `Γ̄(rule)` from the rule truncation of the ball of radius `depth` (IX.D6, IX.12(a)): its least
    fixed point solved in anchored logarithms (`logsolve`; the solved charges may be past a double) and checked as a
    supersolution (IX.121(a)); see `RuleTruncation`."""
    if not isinstance(grammar, CountableGrammar):
        raise WrongType("rule_truncation_upper reads a CountableGrammar")
    b = grammar.ball(rule, depth)
    keep, idx, C, rule_of = _productive_part(b.C, b.rule_of, len(b.rules), np.ones(len(b.rule_of), dtype=bool))
    if not len(idx) or idx[0] != 0:  # the centre is the ball's first rule
        return RuleTruncation(rule, depth, math.inf, math.inf)
    exact = [p for p, k in zip((p for rows in b.exact for p in rows), keep) if k]
    log_gamma = np.array([_log_bounds(p.first)[1] for p in exact])  # Φ rises with the charge: the logs rounded up
    log_m = np.array([_log_bounds(p.second)[0] for p in exact])  # and falls with the shares: rounded down
    ls = LogSystem(log_gamma, C, log_m, np.ones(len(idx)), rule_of)
    v, _, _ = solve_log(ls)
    w = log_upper_bracket(ls, v)
    if w is None:
        raise SolveFailed(f"no checked supersolution of the rule truncation at depth {depth} near the solved point",
                          ls.residual(v))
    t = float(ls.sigma[0] + w[0])
    t_hi = float(up(up(t + 2 * _U * abs(t))))
    with np.errstate(over="ignore"):
        value = float(up(up(np.exp(t_hi))))
    return RuleTruncation(rule, depth, value, t_hi)


# -- a read law from below -------------------------------------------------------------------------------------


@dataclass(frozen=True, eq=False)
class ReadLowerEnds:
    """Lower ends of one quantity of a read law at one rule, depth by depth: `iterates[j]` is at most the
    quantity's `j`-th approximant (outward rounding), which increases to the quantity. One-sided: no upper end is
    offered (an upper end needs a Park certificate, IX.110(c), IX.121(b)). `proper` says whether every row read sums
    to one, exactly: where it is False the rows are no law's, and the numbers are those of the rows as they stand (a
    "finishing probability" can then pass one)."""

    rule: Hashable
    depth: int
    quantity: str
    iterates: np.ndarray
    proper: bool

    @property
    def lower(self) -> float:
        """The lower end at the last depth."""
        return float(self.iterates[-1])


def finishing_lower(law: CountableLaw, rule: Hashable, depth: int) -> ReadLowerEnds:
    """`T_Q^j(0)(R) = Q_R(height ≤ j)` for `j ≤ depth`, under outward rounding: lower ends of the finishing
    probability `q(R) = sup_j T_Q^j(0)(R)` (IX.110(a), at every row function on every countable skeleton; `q(R) > a`
    iff some `T_Q^j(0)(R) > a`, IX.121(c), at a proper law, which `proper` of the result checks on the
    rows read). The rows are read, never installed. The iterate at depth `j` reads the ball of radius `j` with its edge
    at `0`."""
    if not isinstance(law, CountableLaw):
        raise WrongType("finishing_lower reads a CountableLaw")
    b = law.ball(rule, depth)
    s = np.zeros(len(b.rules))
    out = np.zeros(depth + 1)
    Cb = (b.C > 0).astype(float)
    k = np.diff(b.C.indptr).astype(float)
    counts = np.bincount(b.rule_of, minlength=b.inner).astype(float)
    with np.errstate(divide="ignore", invalid="ignore", over="ignore", under="ignore"):
        for j in range(1, depth + 1):
            zero = np.asarray(Cb @ (s <= 0).astype(float)).ravel() > 0
            logs = np.where(s > 0, np.log(np.where(s > 0, s, 1.0)), 0.0)
            E = np.asarray(b.C @ logs).ravel()
            size = np.asarray(b.C @ np.abs(logs)).ravel()
            err = (2 * _U + dot_error(k + 1)) * size
            rel = np.expm1(err) + 4 * _U
            term = np.where(zero, 0.0, b.first_lo * np.exp(E))
            term = np.maximum(down(term * np.maximum(1.0 - rel, 0.0)), 0.0)
            total = np.bincount(b.rule_of, term, minlength=b.inner)
            total = np.minimum(total, LARGEST)
            s[:b.inner] = np.maximum(down(down(total - counts * _SUBNORMAL) * down(1.0 - 2 * dot_error(counts + 1))),
                                     0.0)
            out[j] = s[0]
    return ReadLowerEnds(rule, depth, "finishing probability", out, _sums_to_one(b))


def expected_charge_lower(law: CountableLaw, rule: Hashable, depth: int) -> ReadLowerEnds:
    """The partial sums `Σ_{k<j} M_Q^k d^γ_Q (R)` for `j ≤ depth`, under outward rounding, with the charges of the
    law's description (one where none is given: the expected size): lower ends of the expected charge
    `Γ̄^γ_Q = Σ_{k≥0} M_Q^k d^γ_Q` (IX.D5; the partial sums are those of IX.109(a)), at every row function. The
    `j`-th is the `j`-th iterate of `g ↦ d^γ_Q + M_Q g` from zero, read on the ball of radius `j` with its edge at
    `0`. The rows are read, never installed; `proper` of the result says whether those read sum to one. Near a
    critical law the ends climb slowly; on a one-counter pattern `linear_one_counter_test` says whether the expected
    size is finite at all."""
    if not isinstance(law, CountableLaw):
        raise WrongType("expected_charge_lower reads a CountableLaw")
    b = law.ball(rule, depth)
    g = np.zeros(len(b.rules))
    out = np.zeros(depth + 1)
    counts = np.bincount(b.rule_of, minlength=b.inner).astype(float)
    with np.errstate(over="ignore", under="ignore", invalid="ignore"):
        for j in range(1, depth + 1):
            Cg, _ = mulvec_bounds(b.C, g, entry_error=0.0)
            term = np.minimum(np.maximum(down(b.first_lo * down(b.second_lo + Cg)), 0.0), LARGEST)
            total = np.minimum(np.bincount(b.rule_of, term, minlength=b.inner), LARGEST)
            g[:b.inner] = np.maximum(down(down(total - counts * _SUBNORMAL) * down(1.0 - 2 * dot_error(counts + 1))),
                                     0.0)
            out[j] = g[0]
    return ReadLowerEnds(rule, depth, "expected charge", out, _sums_to_one(b))


def _sums_to_one(b: Ball) -> bool:
    """Whether every row of the ball sums to one, exactly."""
    return all(sum(p.first for p in row) == 1 for row in b.exact)


# -- the fold onto finitely many classes -----------------------------------------------------------------------


def _class_map(desc: _Description, classes: Any, stable_from: int | None, check_rules: Iterable | None):
    """`(π, rules to check, status)`. On a one-counter pattern with `stable_from = L`, `π` is tabulated from
    `classes` at the levels below `L` and taken constant per index from level `L` on, and the levels up to
    `L + n_∂` are checked: every row the map can produce occurs there, so the check is complete. Otherwise `π` is
    the caller's map, checked at `check_rules` only (the caller's promise elsewhere)."""
    lookup = classes.__getitem__ if isinstance(classes, Mapping) else classes
    if not callable(lookup):
        raise WrongType("`classes` maps each rule to its class (a mapping or a function)")

    def class_of(rule):
        try:
            return lookup(rule)
        except KeyError:
            raise InvalidArgument(f"`classes` gives no class for the rule {rule!r}") from None

    if stable_from is not None:
        pat = desc.pattern
        if pat is None:
            raise InvalidArgument("stable_from reads a one-counter pattern (CountableGrammar.one_counter, "
                                  "CountableLaw.one_counter)")
        L = _natural(stable_from, "stable_from, a level,")
        table = {(n, k): class_of((n, k)) for n in range(L) for k in pat.indices}
        tail = {k: class_of((L, k)) for k in pat.indices}

        def pi(rule):
            n, k = _pattern_rule(pat, rule)
            return table[n, k] if n < L else tail[k]

        rules = [desc.start] + [(n, k) for n in range(L + pat.n_boundary + 1) for k in pat.indices
                                if (n, k) != desc.start]
        return pi, rules, CHECKED
    if check_rules is None:
        raise InvalidArgument("a fold of a description that is not a one-counter pattern with stable_from reads the "
                              "rules to check (check_rules=); the class map is the caller's promise elsewhere")
    rules = [desc.start] + [r for r in check_rules if r != desc.start]
    return class_of, rules, PROMISED


def _merge_rows(desc: _Description, pi: Callable, rules: Sequence, kind: str):
    """The representative of each class (the first rule of `rules` in it) and each checked rule's row mapped by
    `π`; a mismatch refuses."""
    rep: dict = {}
    order: list = []
    for r in rules:
        c = pi(r)
        if c not in rep:
            rep[c] = r
            order.append(c)
    mapped = {}
    for r in rules:
        prods = desc.productions(r)
        if kind == "merge":
            key = Counter((tuple(sorted(Counter(pi(s) for s in p.refs).items(), key=repr)), p.first, p.second)
                          for p in prods)
        else:  # the law of the class counts of the drawn production's references (IX.D24)
            key = Counter()
            prods = tuple(p for p in prods if p.first > 0)  # an entry of probability zero is never drawn
            for p in prods:
                key[tuple(sorted(Counter(pi(s) for s in p.refs).items(), key=repr))] += p.first
        mapped[r] = key
        for p in prods:
            for s in p.refs:
                if pi(s) not in rep:
                    raise InvalidArgument(f"class {pi(s)!r} (of rule {s!r}) has no rule among the rules checked: "
                                          "list one of its rules")
    for r in rules:
        if mapped[r] != mapped[rep[pi(r)]]:
            what = "a bisimulation merge (IX.81)" if kind == "merge" else "lumpable (IX.D24)"
            raise Refused(f"the class map is not {what} at rule {r!r}: its row read in classes differs from that of "
                          f"{rep[pi(r)]!r}, of the same class {pi(r)!r}")
    return rep, order


@dataclass(frozen=True)
class Fold:
    """A countable grammar folded along a bisimulation merge onto finitely many classes (IX.81): `grammar` the finite
    grammar of the classes (`scfg.Grammar`, rule `c<i>` for the `i`-th of `classes`), `priced` its pricing at the
    pulled-back charge and the share-consistent profile. Along the merge `Γ̄_sp = Γ̄′∘π` (IX.81(a), with no floor and
    no productive skeleton), so `solved_charge(R)` is `Γ̄′(π R)` and `solved_charge_bracket(R)` the finite solve's
    checked bracket at `π R`. `grammar` and `priced` hold the classes the start's reaches; a rule of another class is
    read from a pricing of its own class as the start. `class_map` says whether the merge was CHECKED (a one-counter
    pattern with `stable_from`) or is the caller's promise, verified at `checked_rules`. The profile is exact, on a
    productive skeleton or not, and with `G` productive (not checked) it is bounded (IX.81(a)); on the one-rule loop
    it is not (IX.W62). The local rate is not carried (IX.113(c)). The finite grammar is priced at the doubles nearest
    the exact charges and shares, and the package prices productive grammars only: a class that cannot finish is
    refused (`NotProductive`), though its solved charge is `∞` and `solved_charge_ends` reads it."""

    classes: tuple
    grammar: Any
    priced: Any
    class_map: str
    checked_rules: tuple
    _pi: Callable = field(repr=False)
    _price_from: Callable = field(repr=False)  # a class's name -> the pricing with that class as the start

    def class_of(self, rule: Hashable) -> str:
        """The name of the finite grammar's rule that `rule` folds to."""
        c = self._pi(rule)
        if c not in self.classes:
            raise UnknownName(c, self.classes, f"class (of rule {rule!r}) among the rules checked:")
        return f"c{self.classes.index(c)}"

    def _pricing_of(self, name: str) -> Any:
        return self.priced if name in self.grammar.rule_positions else self._price_from(name)

    def solved_charge(self, rule: Hashable) -> float:
        """`Γ̄(rule)`, the finite grammar's solved charge at the class of `rule`."""
        name = self.class_of(rule)
        return float(self._pricing_of(name).solved_charge[name])

    def solved_charge_bracket(self, rule: Hashable) -> tuple[float, float]:
        """The checked bracket of the finite solve at the class of `rule`: of the grammar at the doubles nearest the
        exact charges and shares, which may be off the exact grammar by a rounding."""
        name = self.class_of(rule)
        lo, hi = self._pricing_of(name).certificate().bracket
        return float(lo[name]), float(hi[name])


def fold(grammar: CountableGrammar, classes: Any, *, stable_from: int | None = None,
         check_rules: Iterable | None = None) -> Fold:
    """Fold a countable grammar onto finitely many classes along a bisimulation merge (IX.81): the class of the
    start alone in its fibre, each rule's productions in bijection with those of its class, references mapped to
    classes, charge and share copied. The finite grammar is priced by the package; `Fold` reads the solved charge
    pulled back (IX.81(a)). See `Fold` and `_class_map` for what is checked."""
    from .grammar import Grammar, Ref

    if not isinstance(grammar, CountableGrammar):
        raise WrongType("fold reads a CountableGrammar (a law is folded by fold_law)")
    pi, rules, status = _class_map(grammar, classes, stable_from, check_rules)
    rep, order = _merge_rows(grammar, pi, rules, "merge")
    start_class = pi(grammar.start)
    others = [r for r in rules if r != grammar.start and pi(r) == start_class]  # complete on a pattern
    if others:
        raise Refused(f"the start's class {start_class!r} holds other rules ({others[0]!r}): a merge keeps the start "
                      "alone in its fibre (IX.81, VII.D6)")
    for c in order:
        if sum(p.second for p in grammar.productions(rep[c])) != 1:
            raise Refused(f"the shares of class {c!r} sum to "
                          f"{sum(p.second for p in grammar.productions(rep[c]))}: the package prices a finite "
                          f"grammar at a share profile (scale one), and nothing is renormalised; {FLOATS_ARE_EXACT}")
    names = {c: f"c{i}" for i, c in enumerate(order)}
    rules_text, charge, shares = {}, {}, {}
    for c in order:
        prods = grammar.productions(rep[c])
        body = []
        for i, p in enumerate(prods):
            refs = sorted(names[pi(s)] for s in p.refs)
            body.append([Ref(n) for n in refs] if refs else ["t"])
            charge[(names[c], i)] = _double(p.first, f"a charge of class {c!r}")
            shares[(names[c], i)] = float(p.second) * len(prods)  # the package's shares sum to n_R
        rules_text[names[c]] = body

    @functools.cache
    def price_from(name: str) -> Any:
        try:
            g = Grammar(rules_text, start=name)
        except NotProductive as err:
            stuck = [repr(order[int(n[1:])]) for n in err.rules]
            raise NotProductive(stuck, "classes of the fold, whose finite grammar the package prices only where every "
                                       "class can finish; solved_charge_ends reads the countable grammar as it is") from None
        return g.price(charge={key: v for key, v in charge.items() if key[0] in g.rule_positions},
                       shares={key: v for key, v in shares.items() if key[0] in g.rule_positions})

    priced = price_from(names[start_class])
    return Fold(tuple(order), priced.grammar, priced, status, tuple(rules), pi, price_from)


@dataclass(frozen=True)
class LawFold:
    """A law lumpable over a map onto finitely many classes (IX.D24): the law of the class counts of the drawn
    production's references depends only on the class. `mean_matrix` is `M_𝔓` (exact, classes in the order of
    `classes`); `terminal_mass` the mass of the productions with no reference, per class. `class_map` says whether the
    lumping was CHECKED (a one-counter pattern with `stable_from`) or is the caller's promise, verified at
    `checked_rules`; `cannot_finish` the classes whose rules finish with probability zero (`q` is constant on classes,
    so the rows of the classes show it). What the quotient gives: `q` constant on classes (IX.113(a)); `global_rate`
    (IX.113(a)); `finishes` (IX.113(b)). The local rate is not carried (IX.113(c))."""

    classes: tuple
    mean_matrix: tuple
    terminal_mass: tuple
    proper: bool
    class_map: str
    checked_rules: tuple
    cannot_finish: tuple = ()

    def _irreducible(self) -> bool:
        M = np.array([[float(v > 0) for v in row] for row in self.mean_matrix])
        n = len(M)
        return n > 0 and connected_components(sp.csr_matrix(M), directed=True, connection="strong")[0] == 1 and \
            (n > 1 or M[0, 0] > 0)

    def global_rate(self) -> tuple:
        """`(lo, hi)` with `lo ≤ ρ_glob(R) ≤ hi` at every rule: `ρ_glob(R) = ρ(M_𝔓)` where `M_𝔓` is irreducible with
        finite entries (IX.113(a)); exact (`Fraction`) at one class, else checked Collatz–Wielandt ends."""
        if not self._irreducible():
            raise Refused("the quotient's mean matrix is not irreducible: IX.113(a) reads ρ_glob as ρ(M_𝔓) only "
                          "where it is")
        if len(self.classes) == 1:
            v = self.mean_matrix[0][0]
            return v, v
        M = sp.csr_matrix(np.array([[_double(v, "a mean of the quotient") for v in row] for row in self.mean_matrix]))
        w, V = np.linalg.eig(M.toarray())
        v = np.abs(np.real(V[:, int(np.argmax(np.real(w)))]))
        lo = _lower_ratio(M, v, _ENTRY_ERROR, True)
        hi = _upper_ratio(M, v, _ENTRY_ERROR, True)
        if lo is None or hi is None:
            raise Undecided("no positive Perron vector of the quotient checks", spectral_radius=float(np.max(w.real)))
        return lo[0], hi[0]

    def finishes(self, *, promised: Iterable[str] = ()) -> bool:
        """Finishing read at the quotient: `q ≡ 1` iff `ρ(M_𝔓) ≤ 1` (IX.113(b)), for a proper law with finitely many
        productions at every rule, at which every rule can finish. That last hypothesis is CHECKED on the rows of the
        classes, and refused with the classes that cannot (`cannot_finish`): the law does not finish from their rules,
        and the reading fails there (IX.W62). `promised=(CAN_FINISH,)` is not needed. Where the floats do not place
        `ρ(M_𝔓)` against one, as at a critical law, it is placed in exact arithmetic (`_radius_at_most_one`)."""
        _promises(promised, (CAN_FINISH,))
        if not self.proper:
            raise Refused("the rows are not proper at the rules checked: IX.113(b) reads a proper law, its rows summing "
                          f"to one; {FLOATS_ARE_EXACT}")
        if self.cannot_finish:
            raise Refused(f"no derivation finishes from the rules of the class(es) {', '.join(map(repr, self.cannot_finish))}: "
                          "the law does not finish there, and IX.113(b) reads a law at which every rule can finish (IX.W62)")
        if len(self.classes) == 1:
            return self.mean_matrix[0][0] <= 1
        M = np.array([[_double(v, "a mean of the quotient") for v in row] for row in self.mean_matrix])
        verdict = certify_radius(M, 0.0).verdict
        return verdict == "finite" if verdict in ("finite", "infinite") else _radius_at_most_one(self.mean_matrix)


def _radius_at_most_one(M: Sequence[Sequence[Fraction]]) -> bool:
    """Whether `ρ(M) ≤ 1` for a nonnegative matrix of fractions, in exact arithmetic. The radius is the largest of
    those of the strong components `B`; an irreducible `B` has `ρ(B) ≤ 1` exactly when elimination without pivoting
    on `I − B` meets positive pivots, the last one at least `0` (`I − B` is then an M-matrix, singular at `ρ = 1`)."""
    for block in _strong_components(M):
        A = [[(i == j) - M[i][j] for j in block] for i in block]
        for k, row in enumerate(A):
            if row[k] < 0 or (row[k] == 0 and k < len(A) - 1):
                return False
            for below in A[k + 1:]:
                factor = below[k] / row[k]
                for j in range(k, len(A)):
                    below[j] -= factor * row[j]
    return True


def fold_law(law: CountableLaw, classes: Any, *, stable_from: int | None = None,
             check_rules: Iterable | None = None) -> LawFold:
    """Read a law through a map of its rules onto finitely many classes over which it is lumpable (IX.D24, IX.113):
    the lumped mean matrix, the terminal mass per class and the readings of `LawFold`. The rows are read, never
    installed. See `_class_map` for what is checked."""
    if not isinstance(law, CountableLaw):
        raise WrongType("fold_law reads a CountableLaw")
    pi, rules, status = _class_map(law, classes, stable_from, check_rules)
    rep, order = _merge_rows(law, pi, rules, "lump")
    index = {c: i for i, c in enumerate(order)}
    M = [[Fraction(0)] * len(order) for _ in order]
    term = [Fraction(0)] * len(order)
    for c in order:
        for p in law.productions(rep[c]):
            if not p.refs:
                term[index[c]] += p.first
            for s in p.refs if p.first > 0 else ():
                M[index[c]][index[pi(s)]] += p.first
    proper = all(sum(p.first for p in law.productions(r)) == 1 for r in rules)
    prods = [(index[c], [index[pi(s)] for s in p.refs]) for c in order for p in law.productions(rep[c]) if p.first > 0]
    depth = productivity(reference_counts([refs for _, refs in prods], len(order)),
                         np.array([i for i, _ in prods], dtype=int), len(order))[0]
    stuck = tuple(c for c, d in zip(order, depth) if d <= 0)
    return LawFold(tuple(order), tuple(tuple(r) for r in M), tuple(term), proper, status, tuple(rules), stuck)


# -- the linear one-counter test ------------------------------------------------------------------------------


@dataclass(frozen=True)
class LinearOneCounterReading:
    """IX.118 read on the exact rows of a linear one-counter law: `finishes`, and `finite_expected_size` (from every
    rule). The numbers they are read from:

    - `cannot_finish`: the rules `(level, index)` of level at most `n_∂` from which the law finishes with probability
      zero; empty exactly when it finishes with positive probability from every rule, a condition of both readings.
    - `closed_classes`: `(indices, drift)` for every set of indices that the interior steps move about in and never
      leave nor end in, and the mean change of the level per step in its stationary law. `finishes` asks each drift to
      be at most `0`, `finite_expected_size` each to be negative. These are the conditions of IX.118 on a real vector
      `f`: a closed class is where a stationary law can rule `f` out. With one rule per level there is one such class,
      of drift `mp′(1)`, where no interior production of positive probability is terminal, and none otherwise.
    - `drifts`: `mp′_k(1)`, the mean change of the level in one interior step from the index `k`; `drift` the one there
      is with one rule per level (None with several).
    - `interior_terminal`: whether some interior production of positive probability is terminal.
    - `checked`: the hypotheses, each checked on the rows; `promised`: the caller's promises, none needed."""

    finishes: bool
    finite_expected_size: bool
    interior_terminal: bool
    drift: Fraction | None
    checked: tuple
    promised: tuple
    drifts: dict
    closed_classes: tuple
    cannot_finish: tuple


def linear_one_counter_test(law: CountableLaw, *, promised: Iterable[str] = ()) -> LinearOneCounterReading:
    """Decide whether a linear law on a one-counter pattern (`CountableLaw.one_counter`) finishes, and whether it has
    finite expected size from every rule, on its exact rows (IX.118, any finite number of rules per level).

    The law finishes exactly when it finishes with positive probability from every rule and some real `f` over the
    indices has `mp′_k(1) + Σ_k′ A(k, k′) f(k′) ≤ f(k)` at every index `k`, `A(k, k′)` the mean number of references
    to `k′` in one interior step from `k`; it has finite expected size exactly when the same holds with `<`. Both are
    read in exact arithmetic from the finite rows (`LinearOneCounterReading` says from which numbers). With one rule
    per level the condition on `f` is that some interior production of positive probability is terminal, or `mp′(1) ≤
    0` (`< 0`).

    The verdict is on finiteness only: `expected_charge_lower` gives lower ends of the expected size itself, which near
    drift zero climb slowly (steps down and up at 501/1000 and 499/1000 from level 3: 1501, of which depth 4000 gives
    273).

    CHECKED, and refused where it fails: every production has at most one reference (linear), every row sums to
    one. The skeleton may be productive or not, the law strictly positive or not, the mean matrix irreducible or
    not. `promised=` is not needed; a promise given (`PRODUCTIVE`, `IRREDUCIBLE`) is refused where the rows show
    it false."""
    pat = law.pattern if isinstance(law, CountableLaw) else None
    if pat is None:
        raise WrongType("linear_one_counter_test reads a CountableLaw built by CountableLaw.one_counter")
    promised = _promises(promised, (PRODUCTIVE, IRREDUCIBLE))
    rows = [p for n in range(pat.n_boundary + 1) for k in pat.indices for p in law.productions((n, k))]
    if any(len(p.refs) > 1 for p in rows):
        raise Refused("IX.118 reads a linear pattern: some production has more than one reference")
    if any(sum(p.first for p in law.productions((n, k))) != 1 for n in range(pat.n_boundary + 1) for k in pat.indices):
        raise Refused(f"IX.118 reads a proper law: some row does not sum to one; {FLOATS_ARE_EXACT}")
    law._refuse_false(promised)
    interior = {k: [p for p in law.productions((pat.n_boundary, k)) if p.first > 0] for k in pat.indices}
    drifts = {k: sum((p.first * (p.refs[0][0] - pat.n_boundary) for p in interior[k] if p.refs), Fraction(0))
              for k in pat.indices}
    steps = [[sum((p.first for p in interior[k] if p.refs and p.refs[0][1] == k2), Fraction(0)) for k2 in pat.indices]
             for k in pat.indices]
    closed = []
    for block in _strong_components(steps):
        if all(sum(steps[i][j] for j in block) == 1 for i in block):
            weights = _stationary([[steps[i][j] for j in block] for i in block])
            indices = tuple(pat.indices[i] for i in block)
            closed.append((indices, sum(w * drifts[k] for w, k in zip(weights, indices))))
    stuck = _cannot_finish(law, lambda p: p.first > 0)
    return LinearOneCounterReading(
        not stuck and all(d <= 0 for _, d in closed), not stuck and all(d < 0 for _, d in closed),
        any(not p.refs for ps in interior.values() for p in ps), drifts[pat.indices[0]] if len(drifts) == 1 else None,
        ("linear", "proper", "law-homogeneous"), tuple(h for h in PROMISES if h in promised), drifts, tuple(closed), stuck)


def _strong_components(M: Sequence[Sequence[Fraction]]) -> list[list[int]]:
    """The strong components of the positive entries of `M`, each a list of positions."""
    edges = sp.csr_matrix(np.array([[float(v > 0) for v in row] for row in M]))
    count, labels = connected_components(edges, directed=True, connection="strong")
    return [np.flatnonzero(labels == lab).tolist() for lab in range(count)]


def _stationary(M: Sequence[Sequence[Fraction]]) -> list[Fraction]:
    """The stationary law of an irreducible matrix of fractions whose rows sum to one: its states are taken out one
    by one, the last first, each row left again summing to one, and put back in the other order."""
    A = [list(row) for row in M]
    for n in range(len(A) - 1, 0, -1):
        out = sum(A[n][:n])
        for i in range(n):
            A[i][n] /= out
            for j in range(n):
                A[i][j] += A[i][n] * A[n][j]
    weights = [Fraction(1)]
    for n in range(1, len(A)):
        weights.append(sum(weights[i] * A[i][n] for i in range(n)))
    total = sum(weights)
    return [w / total for w in weights]


def _cannot_finish(desc: _Description, usable: Callable[[_Production], bool]) -> tuple:
    """The rules of level at most `n_∂` of a one-counter pattern from which no derivation finishes along the `usable`
    productions, where every production has at most one reference; there is none exactly when there is none at any
    level (from a level above `n_∂` an interior derivation of level `n_∂` can be followed, shifted, until it ends or
    has come down). With more references a production counts here as if one of them had to finish, so a rule listed
    cannot finish, and one not listed is not shown to.

    An interior rule finishes through its descents: `falls[k]` holds `(d, k′)` where a derivation from the index `k`
    at a level `n` can first come below `n` at `(n − d, k′)`, `ends` the indices from which one can end before that.
    Both are the same at every interior level, and are found together as least sets."""
    pat, top = desc.pattern, desc.pattern.n_boundary
    moves: dict = {k: [] for k in pat.indices}
    ends = set()
    for k in pat.indices:
        for p in desc.productions((top, k)):
            if usable(p):
                moves[k] += [(n - top, k2) for n, k2 in p.refs]
                ends |= {k} if not p.refs else set()
    falls: dict = {k: {(-j, k2) for j, k2 in moves[k] if j < 0} for k in pat.indices}
    changed = True
    while changed:
        changed = False
        for k in pat.indices:
            seen = {(j, k2) for j, k2 in moves[k] if j >= 0}  # above or at the level of `k`: descents only, from here
            todo, found = list(seen), set()
            while todo:
                height, a = todo.pop()
                if a in ends and k not in ends:
                    ends.add(k)
                    changed = True
                for d, b in falls[a]:
                    if d > height:
                        found.add((d - height, b))
                    elif (height - d, b) not in seen:
                        seen.add((height - d, b))
                        todo.append((height - d, b))
            if not found <= falls[k]:
                falls[k] |= found
                changed = True

    low = [(n, k) for n in range(top + 1) for k in pat.indices]
    reached_from: dict = {}
    seen_rules, todo_rules, finish = set(low), list(low), []
    while todo_rules:
        rule = todo_rules.pop()
        n, k = rule
        if n >= top:
            following, done = [(n - d, b) for d, b in falls[k]], k in ends
        else:
            prods = [p for p in desc.productions(rule) if usable(p)]
            following, done = [s for p in prods for s in p.refs], any(not p.refs for p in prods)
        if done:
            finish.append(rule)
        for s in following:
            reached_from.setdefault(s, []).append(rule)
            if s not in seen_rules:
                seen_rules.add(s)
                todo_rules.append(s)
    alive = set(finish)
    while finish:
        for rule in reached_from.get(finish.pop(), ()):
            if rule not in alive:
                alive.add(rule)
                finish.append(rule)
    return tuple(rule for rule in low if rule not in alive)


# -- the local rate from below ---------------------------------------------------------------------------------


@dataclass(frozen=True, eq=False)
class LocalRateLower:
    """`lower ≤ ρ(M_Q|_F) ≤ ρ_loc(o)` at every rule `o`, for the finite window `F` (IX.42(a), at an irreducible
    mean matrix, the caller's promise). `block` is a set of rules of `F` on which `M_Q|_{block}` is irreducible and
    `vector` a positive vector on it with `M_Q|_{block} v ≥ lower·v`, checked under outward rounding (`certify`;
    Collatz–Wielandt: `Matrix.le_spectralRadius_of_le_mulVec`, `Matrix.spectralRadius_blockOn_le`). Where `lower > 1`
    this is IX.69(a)'s finite certificate (`F′ = block`, `cv = vector`, the factor `lower > 1`): the convergence norm
    of `M_Q|_{F′}` exceeds one at every rule of `F′`; then `local_survival` lists the rules of `F′`, at each of which
    the local extinction probability is below one (IX.69(a)), returned only when the skeleton is productive and
    the law strictly positive and proper (promised, and checked at the window); None otherwise."""

    lower: float
    block: tuple
    vector: np.ndarray
    local_survival: tuple | None
    checked: tuple
    promised: tuple


def local_rate_lower(law: CountableLaw, window: Iterable, *, promised: Iterable[str] = ()) -> LocalRateLower:
    """A lower end of the local rate from the mean matrix truncated to a finite window of rules (IX.42(a)), with
    its Collatz–Wielandt vector, and, above one, the finite certificate of local survival (IX.69(a)). Needs
    `promised=(IRREDUCIBLE,)` (IX.42(a) reads an irreducible mean matrix, which finitely many rows do not show);
    the local-survival reading needs `PRODUCTIVE` and `POSITIVE` as well. See `LocalRateLower`."""
    if not isinstance(law, CountableLaw):
        raise WrongType("local_rate_lower reads a CountableLaw")
    promised = _promises(promised, PROMISES)
    law._refuse_false(promised)
    if IRREDUCIBLE not in promised:
        raise Refused("IX.42(a) reads the local rate as the supremum over finite windows at an irreducible mean "
                      "matrix, which finitely many rows do not show: pass promised=(IRREDUCIBLE,) to state it")
    F = list(dict.fromkeys(window))
    if not F:
        raise InvalidArgument("the window is a nonempty finite set of rules")
    index = {r: i for i, r in enumerate(F)}
    rows, cols, vals = [], [], []
    positive = proper = True
    for i, r in enumerate(F):
        prods = law.productions(r)
        positive &= all(p.first > 0 for p in prods)
        proper &= sum(p.first for p in prods) == 1
        for p in prods:
            for s, c in Counter(p.refs).items():
                if s in index and p.first > 0:  # an entry of probability zero is no reference: it joins no two rules
                    rows.append(i)
                    cols.append(index[s])
                    vals.append(_double(p.first * c, f"a mean at {r!r}"))
    M = sp.csr_matrix((vals, (rows, cols)), shape=(len(F), len(F)))
    M.sum_duplicates()
    _, labels = connected_components(M, directed=True, connection="strong")
    best = (0.0, (), np.zeros(0))
    for lab in np.unique(labels):
        idx = np.flatnonzero(labels == lab)
        B = M[idx][:, idx].tocsr()
        if B.nnz == 0:
            continue
        # the float eigenvalue of a non-normal block is no guide; bisect the threshold between checked verdicts:
        # "infinite" at s gives a vector with B v ≥ bound·v (a lower end), "finite" a vector with B u ≤ bound·u
        lo, hi = 0.0, float(abs(B).sum(axis=1).max())  # the row-sum norm bounds ρ above
        found = None
        for _ in range(40):
            if hi - lo <= 1e-6 * hi:
                break
            cert = certify_radius(B, math.log((lo + hi) / 2))
            if cert.verdict == "infinite":
                lo, found = cert.bound, cert
            elif cert.verdict == "finite":
                hi = cert.bound
            else:
                break
        if found is not None and found.bound > best[0]:
            block_rows = np.asarray(found.rows) if found.rows is not None else np.arange(len(idx))
            best = (found.bound, tuple(F[idx[i]] for i in block_rows), np.asarray(found.vector))
    lower, block, vec = best
    checked = tuple(h for h, ok in (("proper at the window", proper), ("strictly positive at the window", positive))
                    if ok)
    if law.pattern is not None:  # the rows of every rule are at hand: the promise of a proper positive law is read there
        every = [law.productions((n, k)) for n in range(law.pattern.n_boundary + 1) for k in law.pattern.indices]
        positive &= all(p.first > 0 for prods in every for p in prods)
        proper &= all(sum(p.first for p in prods) == 1 for prods in every)
    survival = None
    if lower > 1 and PRODUCTIVE in promised and POSITIVE in promised and proper and positive:
        survival = block
    return LocalRateLower(lower, block, vec, survival, checked, tuple(sorted(promised)))


# -- the rule cut: kept sets, the tail stop, the two ends (IX.D52, IX.145) ---------------------------------------


@dataclass(frozen=True)
class KeptRow:
    """One rule read at a kept set (IX.D52): `kept` its kept productions (a prefix of its enumeration), `dropped`
    the dropped productions of a finite row (None for an `InfiniteRow`, whose dropped tail is not listed),
    `tail_share` the tail share `tsh_A(R) = Σ_{p∉A(R)} sp_p` and `tail_share_kind` ``EXACT`` ("exact": computed from
    a finite row), ``STATED`` ("as the caller states, exact": the row's `share_scale` or `tail_share`) or ``BOUND``
    ("as the caller states, an upper bound": its `share_scale_bound`), `share_scale` the rule's share scale
    `ms_R(sp)` and its kind (the same three), and `tail_charge_bound` a number at most every dropped charge: the
    least dropped charge of a finite row (None when nothing is dropped), the caller's `tail_charge_bound` of an
    `InfiniteRow` (None when not given), `tail_charge_bound_kind` "checked" or "promised"."""

    rule: Hashable
    kept: tuple
    dropped: tuple | None
    tail_share: Fraction
    tail_share_kind: str
    share_scale: Fraction
    share_scale_kind: str
    tail_charge_bound: Fraction | None
    tail_charge_bound_kind: str

    @property
    def kept_share_scale(self) -> Fraction:
        """The sum of the kept shares."""
        return sum((p.second for p in self.kept), Fraction(0))


EXACT = "exact"
STATED = "as the caller states, exact"
BOUND = "as the caller states, an upper bound"


def _kept_count(kept: Any, N: int, rule: Hashable, raw: Any) -> int:
    if kept is None:
        return N if isinstance(raw, InfiniteRow) else len(raw)
    return _natural(kept(N, rule), f"kept(N, rule), the number of leading productions kept, at {rule!r}")


def kept_row(grammar: CountableGrammar, rule: Hashable, N: int, kept: Callable | None = None) -> KeptRow:
    """The rule `rule` read at the kept set `A_N` (IX.D52): its first `kept(N, rule)` productions kept (default: `N`
    at a rule given as an `InfiniteRow`, the whole row at a rule with finitely many productions), the tail share and
    a lower bound on the dropped charges, each with its kind (see `KeptRow`). At an `InfiniteRow` the tail share and
    the bound are the caller's statement."""
    if not isinstance(grammar, CountableGrammar):
        raise WrongType("kept_row reads a CountableGrammar")
    N = _natural(N, "N")
    raw = grammar._raw(rule)
    if not isinstance(raw, InfiniteRow):
        rows = grammar.productions(rule)
        k = min(_kept_count(kept, N, rule, rows), len(rows))
        keep, drop = rows[:k], rows[k:]
        return KeptRow(rule, keep, drop, sum((p.second for p in drop), Fraction(0)), EXACT,
                       sum((p.second for p in rows), Fraction(0)), EXACT,
                       min((p.first for p in drop), default=None), CHECKED)
    k = _kept_count(kept, N, rule, raw)
    keep = []
    for i in range(k):
        e = raw.production(i)
        if not isinstance(e, (tuple, list)) or len(e) != 3:
            raise WrongType(f"production {i} of the infinite row of {rule!r} is (refs, charge, share), got {e!r} "
                            "(no equal-share default at a rule with infinitely many productions, IX.111)")
        keep.extend(grammar._normalise(rule, [e]))
    for p in keep:
        if p.first <= 0 or p.second <= 0:
            raise InvalidArgument(f"charges and shares are positive (IX.D2, IX.D3); rule {rule!r} has {p}")
        grammar._check_floor(rule, p.first)
    kept_sum = sum((p.second for p in keep), Fraction(0))
    stated = {}  # the share scale as each statement given has it
    if raw.share_scale is not None:
        stated["share_scale"] = _exact(raw.share_scale, f"the share scale of {rule!r}")
    if raw.tail_share is not None:
        stated["tail_share"] = kept_sum + _exact(raw.tail_share(k), f"the tail share of {rule!r} from {k}")
    if len(set(stated.values())) > 1:
        raise InvalidArgument(f"at rule {rule!r} the share_scale is {stated['share_scale']}, and the kept shares and the "
                              f"tail_share from {k} sum to {stated['tail_share']}: the two statements disagree")
    upper = None if raw.share_scale_bound is None else _exact(raw.share_scale_bound, f"the share scale bound of {rule!r}")
    if stated:
        total, kind = next(iter(stated.values())), STATED
        if upper is not None and upper < total:
            raise InvalidArgument(f"the share_scale_bound {upper} of {rule!r} is below its share scale {total}")
    elif upper is not None:
        total, kind = upper, BOUND
    else:
        raise Refused(f"the tail share of the infinite row of {rule!r} is unknown: give its share_scale, its "
                      "tail_share or a share_scale_bound (IX.D52's tail share is a sum the description must supply)")
    tail = total - kept_sum
    if tail < 0:
        raise InvalidArgument(f"the kept shares of {rule!r} sum to {kept_sum}, above the given share scale {total}")
    if (grammar.share_scale == "one" and (total < 1 if kind == BOUND else total != 1)) or \
            (grammar.share_scale == "at most one" and kind != BOUND and total > 1):
        raise InvalidArgument(f"the share scale of {rule!r} is {total} ({kind}): the promised share scale "
                              f"({grammar.share_scale}) is false; {FLOATS_ARE_EXACT}")
    bound = None if raw.tail_charge_bound is None else _exact(raw.tail_charge_bound(k), f"the tail charge bound "
                                                                                        f"of {rule!r}")
    if bound is not None and grammar.charge_floor is not None and bound < grammar.charge_floor:
        raise InvalidArgument(f"the tail charge bound {bound} of {rule!r} is below the charge floor "
                              f"{grammar.charge_floor}: the promises disagree")
    return KeptRow(rule, tuple(keep), None, tail, kind, total, kind, bound, PROMISED)


def _tsc_of(tsc: Any) -> Callable[[Hashable], Fraction]:
    """The tail stop's charge as a function of the rule; `.constant` is its value when it is one number (a
    hypothesis at every rule is then read in full), None when it is a function of the rule."""
    if callable(tsc):
        def f(r):
            return _exact(tsc(r), f"the tail stop's charge at {r!r}")

        f.constant = None
        return f
    value = _exact(tsc, "the tail stop's charge")

    def g(r):
        return value

    g.constant = value
    return g


@dataclass
class _Assembled:
    """A finite system read from a grammar: `rules` (the rules computed, the centre first when computed), per
    production its rule, references (indices into `rules`), exact charge and exact share; `held` the rules held
    (index above `n`) with their value; `rows` the `KeptRow` of every rule computed."""

    rules: list
    rule_of: list
    refs: list
    charge: list
    share: list
    held: dict
    rows: dict


def _assemble(grammar: CountableGrammar, centre: Hashable, N: int, kept: Callable | None, mode: str,
              tsc: Callable | None, index: Callable | None, n: int | None, cap: int) -> _Assembled:
    """The finite system of `mode` ("tail": the tail stops, the held rules at `tsc`; "cut": the kept shares, the
    held rules at `∞`; "renormalised": the kept shares divided by their share scale) on the rules reached from
    `centre` along kept productions, a rule of index above `n` held (not expanded)."""
    def held(r):
        return n is not None and index(r) > n

    rules, pos, queue, out = [], {}, deque(), _Assembled([], [], [], [], [], {}, {})
    if held(centre):
        out.held[centre] = tsc(centre) if mode == "tail" else None
        out.rows[centre] = kept_row(grammar, centre, N, kept)  # read for the hypotheses, which are at every rule
        return out
    pos[centre] = 0
    rules.append(centre)
    queue.append(centre)
    while queue:
        r = queue.popleft()
        row = kept_row(grammar, r, N, kept)
        out.rows[r] = row
        for p in row.kept:
            for s in p.refs:
                if s in pos or s in out.held:
                    continue
                if held(s):
                    out.held[s] = tsc(s) if mode == "tail" else None
                    out.rows[s] = kept_row(grammar, s, N, kept)  # read for the hypotheses only
                    continue
                if len(rules) >= cap:
                    raise Refused(f"more than {cap} rules are reached from {centre!r} along the kept productions"
                                  f"{'' if n is None else f' within index {n}'}: give an indexing and a level n "
                                  "(the joint bracket, IX.145(e)) or raise cap")
                pos[s] = len(rules)
                rules.append(s)
                queue.append(s)
    out.rules = rules
    for i, r in enumerate(rules):
        row = out.rows[r]
        scale = row.kept_share_scale
        for p in row.kept:
            charge, refs, dropped = p.first, [], False
            for s in p.refs:
                if s in out.held:
                    if mode == "tail":
                        charge += out.held[s]  # a held value is a surcharge on the referencing production
                    else:
                        dropped = True  # 1/∞ = 0: the production drops out
                else:
                    refs.append(pos[s])
            if dropped:
                continue
            share = p.second / scale if mode == "renormalised" else p.second
            out.rule_of.append(i)
            out.refs.append(refs)
            out.charge.append(charge)
            out.share.append(share)
        if mode == "tail" and row.tail_share > 0:
            out.rule_of.append(i)
            out.refs.append([])
            out.charge.append(tsc(r))
            out.share.append(row.tail_share)
    return out


def _log_bounds(q: Fraction) -> tuple[float, float]:
    """`lo ≤ ln q ≤ hi` for a positive rational `q` (`math.log` of the numerator and the denominator, each within an
    ulp of the exact value, widened)."""
    a, b = math.log(q.numerator), math.log(q.denominator)
    value = a - b
    err = 4 * _U * (abs(a) + abs(b)) + _SUBNORMAL
    return float(down(value - err)), float(up(value + err))


def reference_counts(refs: Sequence[Sequence[int]], n_rules: int) -> sp.csr_matrix:
    """The count matrix of the references of each production (`refs[i]`: rule positions, once per reference)."""
    rows = np.repeat(np.arange(len(refs)), [len(r) for r in refs])
    cols = np.array([s for r in refs for s in r], dtype=int)
    C = sp.csr_matrix((np.ones(len(cols)), (rows, cols)), shape=(len(refs), n_rules))
    C.sum_duplicates()
    return C


def _solve_finite(sys: _Assembled) -> tuple[np.ndarray, np.ndarray, str]:
    """`(lo, hi, how)` with `lo ≤ x ≤ hi` at every rule of `sys.rules`, `x` the least fixed point of its charged
    operator. `hi`: a supersolution of the operator at the upper charges and lower shares, CHECKED in anchored logs
    (IX.121(a), Park; `∞` at a rule with no production whose references can be finite). `lo`: where every rule's
    share scale is at most one, a CHECKED subsolution at the lower charges and upper shares, below the greatest fixed
    point, which is the least (IX.98(a): a finite system has a charge floor), and `∞` exactly at the rules that are
    not productive (IX.98(b)); otherwise the iterates from zero, graded and sound (IX.121(a))."""
    k = len(sys.rules)
    if k == 0:
        return np.zeros(0), np.zeros(0), "empty"
    rule_of = np.array(sys.rule_of, dtype=int)
    C = reference_counts(sys.refs, k)
    keep, idx, C_alive, rule_alive = _productive_part(C, rule_of, k, np.array([s > 0 for s in sys.share], dtype=bool))
    hi = np.full(k, np.inf)
    lo = np.zeros(k)
    log_g = np.array([_log_bounds(g) for g in sys.charge]).reshape(-1, 2)
    log_m = np.array([_log_bounds(m) if m > 0 else (-np.inf, -np.inf) for m in sys.share]).reshape(-1, 2)
    if len(idx):
        hi_sys = LogSystem(log_g[keep, 1], C_alive, log_m[keep, 0], np.ones(len(idx)), rule_alive)
        v, _, _ = solve_log(hi_sys)
        w = log_upper_bracket(hi_sys, v)
        if w is not None:
            with np.errstate(over="ignore"):
                hi[idx] = up(up(np.exp(up(hi_sys.sigma + w))))
    scale = [Fraction(0)] * k
    for r, m in zip(sys.rule_of, sys.share):
        scale[r] += m
    if all(s <= 1 for s in scale):
        lo[:] = np.inf  # at the rules that are not productive
        if len(idx):
            lo_sys = LogSystem(log_g[keep, 0], C_alive, log_m[keep, 1], np.ones(len(idx)), rule_alive)
            v, _, _ = solve_log(lo_sys)
            w = log_lower_bracket(lo_sys, v)
            with np.errstate(over="ignore", under="ignore"):
                lo[idx] = np.minimum(down(down(np.exp(down(lo_sys.sigma + w)))), LARGEST)
        return lo, hi, "a checked subsolution (IX.98(a))"
    gamma_lo = np.array([_fdown(g) for g in sys.charge])
    m_hi = np.array([_fup(m) for m in sys.share])
    full = System(gamma_lo, C, m_hi, np.ones(k), rule_of)
    x = np.zeros(k)
    with np.errstate(over="ignore", divide="ignore", invalid="ignore"):
        for _ in range(ITERATES):
            y = np.minimum(np.maximum(operator_bounds(full, x)[0], x), LARGEST)
            if np.array_equal(y, x):
                break
            x = y
    return x, hi, "the iterates from zero (IX.121(a))"


ITERATES = 20000  # the most iterates from zero taken for a lower end where no subsolution is read


@dataclass(frozen=True)
class RuleCutEnds:
    """The two ends of the rule cut at one rule (IX.145; IX.12(d)), each named for what the cited clause proves of it
    at the hypotheses the call meets (`hypotheses`: "checked", "promised", "fails", "unknown" or "the description's
    contract" each).

    - `lower`: a lower end of `lower_object`'s value at the rule, computed under outward rounding from the rows read
      and the tails as the caller states them: the lower end of the rule cut `low_{A_N,tsc}` (no level `n`), or the
      lower system's least fixed point (a level `n`, IX.145(e)). With an upper bound on a tail share in place of the
      tail share (as the caller states it), the operator read is below the one at the tail share, and `lower` lies
      below the latter's least fixed point all the same; it then need not converge to `Γ̄_sp` as `N` grows (the
      surplus stays on the tail stop), so no convergence is claimed and the pair is not called a bracket.
    - `upper`: an upper end of `upper_object`'s value, computed the same way: the cut's least fixed point (no
      level), or the upper system's (a level `n`); `∞` where nothing is kept along a finite path.
    - `renormalised`: `(lo, hi)` enclosing the renormalised cut's least fixed point (no level, when asked).
    - `claims`: one sentence per clause whose hypotheses the call meets, with the clause, worded "under the caller's
      promise that …" for each hypothesis only promised; `is_bracket` is True only where a charge floor and share
      scale at most one at every rule hold, every tail share stated exactly, with the lower end below `Γ̄_sp`, and,
      with a level `n`, where the clause (IX.145(e)(iv)) is issued: its family, its tail stop's charge positive and at
      most every charge at every rule, checked or promised; otherwise the pair is a lower and an upper end, which may
      close on different values (IX.145(h), or an upper bound on a tail share).
    - `lower_values`, `upper_values`, `renormalised_values`: the same at every rule computed (for `cut_rows`);
      `held`: the rules held at a level `n` with their value (`tsc(R)` in the lower system, `∞` in the upper);
      `rows`: the `KeptRow` of every rule computed. The convergence statements are limits in `N`
      (and `n`); under its hypotheses IX.145(g) bounds the errors of the lower end and of the cut
      through the tail ratio (`tail_error_bounds`)."""

    rule: Hashable
    N: int
    n: int | None
    lower: float
    lower_object: str
    upper: float
    upper_object: str
    renormalised: tuple | None
    is_bracket: bool
    hypotheses: dict
    claims: tuple
    lower_values: dict = field(repr=False)
    upper_values: dict = field(repr=False)
    renormalised_values: dict | None = field(repr=False)
    held: dict = field(repr=False)
    rows: dict = field(repr=False)
    tsc: Callable = field(repr=False)


FAMILY = "the kept sets are a family"
RF = "(RF) at the shares"
TSC_POSITIVE = "tail stop's charge positive at every rule"
TSC_BELOW = "tail stop's charge at most every charge at every rule"
TAIL_SHARES = "tail shares as the description states them"
TAIL_EXACT = "tail share stated exactly, not by an upper bound, at every rule"
DESCRIBED = "the description's contract"
CUT_PROMISES = (PRODUCTIVE, RF, FAMILY, TSC_POSITIVE, TSC_BELOW)


def _global(status_read: bool | None, promise: bool, complete: bool) -> str:
    """A hypothesis "at every rule": FAILS when a rule read contradicts it, CHECKED on a pattern, PROMISED when the
    caller declared it, UNKNOWN otherwise."""
    if status_read is False:
        return FAILS
    if promise:
        return CHECKED if complete else PROMISED
    return UNKNOWN


def _weaker(*statuses: str) -> str:
    for s in (FAILS, UNKNOWN, PROMISED, DESCRIBED):
        if s in statuses:
            return s
    return CHECKED


def _cut_hypotheses(grammar: CountableGrammar, rows: dict, tsc: Callable, kept: Any, promised: set) -> dict:
    """The status of each hypothesis of the rule cut's clauses. A hypothesis ranging over every rule is CHECKED only
    where the check covers every rule (a pattern, whose rule of formation is read in full; a constant tail stop's
    charge); PROMISED where the caller declared it (and no row read contradicts it); FAILS where a row read
    contradicts it; UNKNOWN otherwise (the claims that need it are not issued)."""
    complete = grammar.pattern is not None
    const = getattr(tsc, "constant", None)
    scale_le = grammar.share_scale in ("one", "at most one")
    le_one = all(r.share_scale <= 1 for r in rows.values() if r.share_scale_kind != BOUND) and \
        all(r.share_scale <= 1 for r in rows.values() if r.share_scale_kind == BOUND and scale_le)
    eq_one = all(r.share_scale == 1 for r in rows.values() if r.share_scale_kind != BOUND)
    ge_one = eq_one if grammar.share_scale == "one" else all(r.share_scale >= 1 for r in rows.values()
                                                             if r.share_scale_kind != BOUND)

    def below(what):
        statuses = []
        for r in rows.values():
            t = tsc(r.rule)
            if what in ("dropped", "row"):
                if r.dropped is not None:
                    statuses.append(CHECKED if all(t <= p.first for p in r.dropped) else FAILS)
                elif r.tail_charge_bound is not None:
                    statuses.append(PROMISED if t <= r.tail_charge_bound else UNKNOWN)
                else:
                    statuses.append(UNKNOWN)
            if what in ("kept", "row"):
                statuses.append(CHECKED if all(t <= p.first for p in r.kept) else FAILS)
        for s in (FAILS, UNKNOWN, PROMISED):
            if s in statuses:
                return s
        return CHECKED

    floor = grammar.charge_floor is not None and _floor_status(grammar) != FAILS  # a falsified promise is no floor
    tails_floored = all(r.dropped is not None or (r.tail_charge_bound is not None and floor and
                                                  r.tail_charge_bound >= grammar.charge_floor) for r in rows.values())
    # at EVERY rule (IX.145(a), (e), (iv)): a constant is read in full; a function of the rule is read on the rows
    # read and the caller promises the rest
    derived: set = set()
    if const is not None:
        tsc_positive = CHECKED if const > 0 else FAILS
    elif any(tsc(r.rule) <= 0 for r in rows.values()):
        tsc_positive = FAILS
    else:
        tsc_positive = PROMISED if TSC_POSITIVE in promised else UNKNOWN
    if below("row") == FAILS:
        tsc_below_all = FAILS
    elif const is not None and floor and const <= grammar.charge_floor:
        tsc_below_all = CHECKED if complete else PROMISED  # a pattern's floor is read from all its rows
        if not complete:
            derived.add(TSC_BELOW)  # follows from the declared charge floor (the constant is at most it)
    elif TSC_BELOW in promised:
        tsc_below_all = PROMISED
    else:
        tsc_below_all = UNKNOWN
    charge_floor = (CHECKED if complete else PROMISED) if floor and tails_floored else (PROMISED if floor else UNKNOWN)
    if _floor_status(grammar) == FAILS:
        charge_floor = FAILS  # a charge read (at any rule, cached) lies below the promised floor
    finite_scale = _global(True, scale_le, complete)
    if charge_floor in (CHECKED, PROMISED) and finite_scale in (CHECKED, PROMISED):
        rf = _weaker(charge_floor, finite_scale)  # Σ' sp/γ ≤ ms/c under a charge floor c and a finite share scale
        if rf == PROMISED:
            derived.add(RF)
    else:
        rf = PROMISED if RF in promised else UNKNOWN
    out = _Hyp({
        "tail stop's charge positive on the rows read": CHECKED if all(tsc(r) > 0 for r in rows) else FAILS,
        "tail stop's charge at most every dropped charge": below("dropped"),
        "tail stop's charge at most every kept charge": below("kept"),
        "tail stop's charge at most every charge on the rows read": below("row"),
        TSC_POSITIVE: tsc_positive,
        TSC_BELOW: tsc_below_all,
        TAIL_SHARES: PROMISED if any(r.dropped is None for r in rows.values()) else CHECKED,
        TAIL_EXACT: _global(all(r.tail_share_kind != BOUND for r in rows.values()), True, complete),
        "share scale at most one": _global(le_one, scale_le, complete),
        "share scale one": _global(eq_one, grammar.share_scale == "one", complete),
        "share scale at least one": _global(ge_one, grammar.share_scale == "one", complete),
        "finite share scale": finite_scale,
        "unnormalised shares": CHECKED if complete else DESCRIBED,  # 0 < sp < ∞, the description's own contract
        "charge floor": charge_floor,
        RF: rf,
        FAMILY: CHECKED if kept is None else PROMISED if FAMILY in promised else UNKNOWN,
        PRODUCTIVE: PROMISED if PRODUCTIVE in promised else "not checked (IX.12(a), IX.124)",
    })
    out.derived = derived
    return out


class _Hyp(dict):
    """The hypotheses dict of a cut result; `derived` names the promised ones the module derives from a declared charge
    floor (and share scale), worded as derived in the claims."""
    derived: set = frozenset()


def _holds(hyp: dict, *names: str) -> bool:
    return all(hyp[n] in (CHECKED, PROMISED, DESCRIBED) for n in names)


def _claim(text: str, hyp: dict, *names: str) -> str:
    """`text`, worded "under the caller's promise that …" for each hypothesis among `names` that is PROMISED."""
    derived = getattr(hyp, "derived", ())
    promised = [n for n in names if hyp[n] == PROMISED and n not in derived]
    follows = [n for n in names if hyp[n] == PROMISED and n in derived]
    if follows:
        text += f" (follows from the charge floor and share scale the caller declared: {'; '.join(follows)})"
    if any(hyp[n] == DESCRIBED for n in names):
        text += " (the shares positive and finite: the description's contract)"
    return text if not promised else f"{text} (under the caller's promise that: {'; '.join(promised)})"


def rule_cut_ends(grammar: CountableGrammar, rule: Hashable, N: int, *, tsc: Any, kept: Callable | None = None,
                  n: int | None = None, index: Callable | None = None, renormalised: bool = False,
                  promised: Iterable[str] = (), cap: int = 200_000) -> RuleCutEnds:
    """The two ends of the rule cut at `rule`, at the kept set `A_N` (`kept_row`) and the tail stop's charge `tsc`
    (a number, or a function of the rule), on the rules reached from `rule` along kept productions (IX.D52).

    Without a level `n` (IX.145(a), (b), (c); IX.12(d)): `lower` lies below the lower end `low_{A_N,tsc}`, itself
    at most `Γ̄_sp` where the tail stop's charge is at most every dropped charge, with no other hypothesis, the tail
    shares being as the description states them (IX.145(a)); `upper` lies above the cut's least fixed point, itself
    above `Γ̄_sp` at every charge and shares (IX.12(d)); with `renormalised=True` the renormalised cut's least
    fixed point is enclosed too, and placed between them where IX.145(b)'s hypotheses hold. With a level `n` and an
    indexing `index` (default: the chain's or the pattern's level), the rules of index above `n` are held, and the
    ends are those of the lower and the upper system of the joint bracket (IX.145(e)): the lower system's least
    fixed point lies below `low_{A_N,tsc}` and `Γ̄_sp` at share scale at most one with `0 < tsc(R) ≤ γ(p)` at every
    production of every rule (IX.145(e)(i)); the upper system's lies above `Γ̄_sp` at every charge and shares
    (IX.145(e)(ii)).

    A hypothesis of a clause that ranges over every rule or production is reported by one of five statuses
    (`RuleCutEnds.hypotheses`): "checked" (the check covers every rule: a one-counter pattern, whose rule of formation
    is read in full, or a constant tail stop's charge), "promised" (the caller declared it: the grammar's
    `charge_floor` and `share_scale`, an `InfiniteRow`'s tail share and `tail_charge_bound`, and `promised=` among
    `FAMILY` (the kept sets `kept(N, ·)` increase with `N` and exhaust every row), `RF`, `PRODUCTIVE`, `TSC_POSITIVE`
    and `TSC_BELOW` (the tail stop's charge positive, and at most every charge, at every rule); the rows read are
    checked against each, and one that contradicts it makes the status "fails") or "unknown" (the claim that needs it
    is not issued), plus "the description's contract" (the shares positive and finite, which the description itself
    promises) and "fails" (a row read contradicts it). The convergence and the monotonicity of an end along the
    family, as `N` (and `n`) grow, are stated in `claims` only where the clause's hypotheses are checked or promised,
    never from the rows read at one `N`; each is a limit, never a rate. (RF) is derived from a charge floor and a
    finite share scale where both hold. See `RuleCutEnds`."""
    if not isinstance(grammar, CountableGrammar):
        raise WrongType("rule_cut_ends reads a CountableGrammar")
    N = _natural(N, "N")
    promised = _promises(promised, CUT_PROMISES)
    grammar._refuse_false(promised)
    if kept is not None and not callable(kept):
        raise WrongType("kept is a function (N, rule) -> the number of leading productions kept")
    tsc_f = _tsc_of(tsc)
    if n is not None:
        n = _natural(n, "a level n")
        index = _index_of(grammar, index)
        if renormalised:
            raise InvalidArgument("the renormalised cut is offered without a level n (IX.145(e) states no "
                                  "renormalised system)")
    low = _assemble(grammar, rule, N, kept, "tail", tsc_f, index, n, cap)
    if any(tsc_f(r) <= 0 for r in low.rules):
        raise InvalidArgument("the tail stop's charge is positive here (a tail stop charged 0 prices its rule at 0)")
    cut = _assemble(grammar, rule, N, kept, "cut", tsc_f, index, n, cap)
    lo, _, how = _solve_finite(low)
    _, hi, _ = _solve_finite(cut)
    lower_values = dict(zip(low.rules, lo.tolist()))
    upper_values = dict(zip(cut.rules, hi.tolist()))
    for s, v in low.held.items():
        lower_values[s] = _fdown(v)
    for s in cut.held:
        upper_values[s] = math.inf
    renorm = renorm_values = None
    if renormalised:
        rc = _assemble(grammar, rule, N, kept, "renormalised", tsc_f, index, n, cap)
        rlo, rhi, _ = _solve_finite(rc)
        renorm_values = {r: (a, b) for r, a, b in zip(rc.rules, rlo.tolist(), rhi.tolist())}
        renorm = renorm_values[rule]
    hyp = _cut_hypotheses(grammar, low.rows, tsc_f, kept, promised)
    claims = []
    BELOW_DROPPED = "tail stop's charge at most every dropped charge"
    if n is None:
        lower_object, upper_object = "the lower end low_{A_N,tsc}", "the cut's least fixed point"
        lower_below = _holds(hyp, BELOW_DROPPED, TAIL_SHARES)
        if lower_below:
            claims.append(_claim("IX.145(a): the lower end lies below Γ̄_sp", hyp, BELOW_DROPPED, TAIL_SHARES))
        need = (FAMILY, "finite share scale", TSC_POSITIVE, TSC_BELOW, TAIL_SHARES, TAIL_EXACT)
        if _holds(hyp, *need):
            claims.append(_claim("IX.145(a): along the family, with this tail stop's charge at every N, the lower "
                                 "ends increase and converge to Γ̄_sp at every rule", hyp, *need))
        claims.append("IX.12(d): the cut's least fixed point lies above Γ̄_sp")
        if _holds(hyp, FAMILY):
            claims.append(_claim("IX.12(d): along the family the cut's least fixed point decreases", hyp, FAMILY))
        need = (FAMILY, "charge floor", "unnormalised shares", "share scale at most one")
        if _holds(hyp, *need):
            claims.append(_claim("IX.12(d): under the charge floor, along the family, the cut's least fixed point "
                                 "converges to Γ̄_sp at every rule", hyp, *need))
        if renormalised:
            need = ("share scale at least one", "tail stop's charge at most every kept charge")
            if _holds(hyp, *need):
                claims.append(_claim("IX.145(b): the renormalised cut's least fixed point lies above the lower end",
                                     hyp, *need))
            if _holds(hyp, "share scale at most one"):
                claims.append(_claim("IX.145(b): the renormalised cut's least fixed point lies below the cut's", hyp,
                                     "share scale at most one"))
            need = (FAMILY, "charge floor", "share scale one")
            if _holds(hyp, *need):
                claims.append(_claim("IX.12(d): under the charge floor at a share profile, along the family, the "
                                     "renormalised cut's least fixed point converges to Γ̄_sp at every rule", hyp,
                                     *need))
                claims.append(_claim("IX.145(c): under the charge floor at a share profile, along the family, the "
                                     "renormalised cut's pricing outputs (rows, mean matrix entries, charges per "
                                     "node) converge to those at Γ̄_sp at every rule where Γ̄_sp is finite, with no "
                                     "productive skeleton", hyp, *need))
        bracket = lower_below and _holds(hyp, "charge floor", "share scale at most one", TAIL_EXACT)
    else:
        lower_object, upper_object = "the lower system's least fixed point", "the upper system's least fixed point"
        need = ("share scale at most one", "tail stop's charge positive on the rows read",
                "tail stop's charge at most every charge on the rows read", TAIL_SHARES)
        lower_below = _holds(hyp, *need)
        if lower_below:
            claims.append(_claim("IX.145(e)(i): the lower system's least fixed point lies below low_{A_N,tsc} and "
                                 "below Γ̄_sp", hyp, *need))
        need = (FAMILY, "share scale at most one", TSC_POSITIVE, TSC_BELOW, TAIL_SHARES, TAIL_EXACT)
        if _holds(hyp, *need):
            claims.append(_claim("IX.145(e)(i): along the family the lower system's least fixed point increases in "
                                 "(N, n) and converges to Γ̄_sp at every rule as both grow", hyp, *need))
        claims.append("IX.145(e)(ii): the upper system's least fixed point lies above Γ̄_sp")
        if _holds(hyp, FAMILY):
            claims.append(_claim("IX.145(e)(ii): along the family the upper system's least fixed point decreases in "
                                 "(N, n)", hyp, FAMILY))
        need = (FAMILY, "charge floor", "unnormalised shares", "share scale at most one")
        if _holds(hyp, *need):
            claims.append(_claim("IX.145(e)(iii): under the charge floor, along the family, the upper system's least "
                                 "fixed point converges to Γ̄_sp at every rule as both indices grow", hyp, *need))
        need = (FAMILY, "charge floor", "unnormalised shares", "share scale at most one", TSC_POSITIVE, TSC_BELOW,
                TAIL_SHARES, TAIL_EXACT)
        bracket = lower_below and _holds(hyp, *need)
        if bracket:
            claims.append(_claim("IX.145(e)(iv): the joint bracket", hyp, *need))
    return RuleCutEnds(rule, int(N), n, float(lower_values[rule]), lower_object, float(upper_values[rule]),
                       upper_object, renorm, bool(bracket), hyp, tuple(claims), lower_values, upper_values,
                       renorm_values, {**low.held}, low.rows, tsc_f)


# -- the rows of the rule cut (IX.145(f)) ----------------------------------------------------------------------


@dataclass(frozen=True)
class CutRows:
    """Brackets on the output row at one rule (IX.145(f)), each from vectors `ℓ ≤ x ≤ u` at the rule and its
    references: `kept[i] = (lo, hi)` encloses `P_x(p_i|R) = sp_i x(R)/γ_x(p_i)` for the `i`-th kept production (`sp_i
    ℓ(R)/γ_u(p_i) ≤ P_x ≤ sp_i u(R)/γ_ℓ(p_i)`, no other hypothesis); `mean_kept[S]` and `charge_per_node_kept` enclose
    the kept productions' part of `M_x(R, S)` and `d_x(R)`. For `x = Γ̄_sp` (`of="solved charge"`): `tail_hi`, the
    tail's probability `Σ_{p∉A(R)} P_x(p|R) ≤ tsh_A(R)x(R)/tsc(R)` (the tail stop's charge is at most every dropped
    charge here: `cut_rows` is refused otherwise; `None` only where the upper end is `∞`); `tail_lo = 1 − Σ_kept hi`
    where `Γ̄_sp(R)` is finite and positive (`u(R) < ∞`, `ℓ(R) > 0`), the rule's row summing to one at a fixed point
    (None otherwise); `tail_mean(S)` and `tail_charge_per_node`, the dropped productions' part of `M_x(R, S)` (at most
    `tsh_A(R)x(R)/x(S)`) and of `d_x(R)` (at most `tsh_A(R)x(R)`), no hypothesis. For `x` the renormalised cut's least
    fixed point (`of="renormalised cut"`), the kept productions at the renormalised shares are the whole row; no
    tail."""

    rule: Hashable
    of: str
    kept: tuple
    mean_kept: dict
    charge_per_node_kept: tuple
    tail_hi: Fraction | None
    tail_lo: Fraction | None
    tail_share: Fraction
    _u_rule: Fraction | None = field(repr=False)

    def tail_mean(self, lower_at_S: Any) -> Fraction | None:
        """At most the dropped productions' part of `M_x(R, S)`, for `lower_at_S ≤ x(S)` (IX.145(f))."""
        lower_at_S = _exact(lower_at_S, "a lower end at S")
        if self._u_rule is None or lower_at_S == 0:
            return None
        return self.tail_share * self._u_rule / lower_at_S

    @property
    def tail_charge_per_node(self) -> Fraction | None:
        """At most the dropped productions' part of the expected charge per node; None where the upper end is `∞`."""
        return None if self._u_rule is None else self.tail_share * self._u_rule


def _as_q(x: float) -> Fraction | None:
    return None if not math.isfinite(x) else Fraction(x)


def cut_rows(ends: RuleCutEnds, *, of: str = "solved charge") -> CutRows:
    """The bracketed output row at `ends.rule` (IX.145(f)) from the ends of a `rule_cut_ends` call without a level:
    at `x = Γ̄_sp` (`of="solved charge"`, between the lower end and the cut's least fixed point; refused where the
    lower end is not shown below `Γ̄_sp`), or at `x` the renormalised cut's least fixed point (`of="renormalised
    cut"`, between the ends of its enclosure; the call must have asked `renormalised=True`). See `CutRows`."""
    if ends.n is not None:
        raise InvalidArgument("cut_rows reads the ends of a call without a level n")
    R = ends.rule
    row = ends.rows[R]
    if of == "solved charge":
        if not _holds(ends.hypotheses, "tail stop's charge at most every dropped charge"):
            raise Refused("the lower end is not shown below Γ̄_sp (IX.145(a) reads the tail stop's charge at most "
                          "every dropped charge): it is no lower vector for Γ̄_sp")
        lo_v = {r: _as_q(v) or Fraction(0) for r, v in ends.lower_values.items()}
        hi_v = {r: _as_q(v) for r, v in ends.upper_values.items()}
        prods = [(p, p.second) for p in row.kept]
    elif of == "renormalised cut":
        if ends.renormalised_values is None:
            raise InvalidArgument("of='renormalised cut' reads a call made with renormalised=True")
        lo_v = {r: _as_q(a) or Fraction(0) for r, (a, b) in ends.renormalised_values.items()}
        hi_v = {r: _as_q(b) for r, (a, b) in ends.renormalised_values.items()}
        scale = row.kept_share_scale
        prods = [(p, p.second / scale) for p in row.kept]
    else:
        raise InvalidArgument(f"of is 'solved charge' or 'renormalised cut', got {of!r}")
    uR, lR = hi_v.get(R), lo_v.get(R, Fraction(0))
    kept, mean, d_lo, d_hi = [], {}, Fraction(0), Fraction(0)
    for p, share in prods:
        g_lo = p.first + sum((lo_v.get(s, Fraction(0)) for s in p.refs), Fraction(0))
        g_hi = None if any(hi_v.get(s) is None for s in p.refs) else p.first + sum((hi_v[s] for s in p.refs),
                                                                                    Fraction(0))
        a = Fraction(0) if g_hi is None else share * lR / g_hi
        b = None if uR is None else share * uR / g_lo
        kept.append((a, b))
        d_lo += a * p.first
        d_hi = None if b is None or d_hi is None else d_hi + b * p.first
        for s, c in Counter(p.refs).items():
            lo_s, hi_s = mean.get(s, (Fraction(0), Fraction(0)))
            mean[s] = (lo_s + c * a, None if b is None or hi_s is None else hi_s + c * b)
    tail_hi = tail_lo = None
    if of == "solved charge":
        t = ends.tsc(R)
        if uR is not None and row.tail_share == 0:
            tail_hi = Fraction(0)
        elif uR is not None and t > 0:
            tail_hi = row.tail_share * uR / t
        if uR is not None and lR > 0 and all(b is not None for _, b in kept):
            tail_lo = max(Fraction(0), 1 - sum((b for _, b in kept), Fraction(0)))
    return CutRows(R, of, tuple(kept), mean, (d_lo, d_hi), tail_hi, tail_lo,
                   row.tail_share if of == "solved charge" else Fraction(0), uR if of == "solved charge" else None)


# -- the error in the tail's share (IX.145(g)) --------------------------------------------------------------------


@dataclass(frozen=True)
class TailErrorBounds:
    """Relative error bounds of the two ends of the rule cut, in exact rationals, before any solve (IX.145(g)):
    `Γ̄_sp(R) − low_{A,tsc}(R) ≤ lower_gap·Γ̄_sp(R)` and, where returned, `cut(R) − Γ̄_sp(R) ≤ upper_gap·Γ̄_sp(R)`
    at every rule, under the hypotheses listed (the caller's statement: they are not checked here)."""

    clause: str
    lower_gap: Fraction | None
    upper_gap: Fraction | None
    hypotheses: tuple


def tail_error_bounds(*, c: Any = None, y: Any = None, tail_share_sup: Any = None, eps: Any = None,
                      upsilon: Any = None) -> TailErrorBounds:
    """IX.145(g) evaluated in exact rationals.

    With `c`, `y` and `tail_share_sup` (`T = sup_R tsh_A(R)`), clause (g)(iii): `lower_gap = (T·y/c)/(c/y)`, and,
    where `4(T·y/c) ≤ c/y` (checked here), `upper_gap = 4(T·y/c)/(c/y)`; outside that region `upper_gap` is None
    (nothing is claimed). Hypotheses: unnormalised shares of share scale at most one at every rule, `c > 0` at most
    every charge and at most `tsc(R)` at every rule, `tsc(R) ≤ γ(p)` for every dropped `p`, and a finite `y ≥ Γ̄_sp` at
    every rule (which makes the skeleton productive).
    With `eps` (the tail ratio `ε_A = sup_R tsh_A(R)Γ̄_sp(R)/tsc(R)`, finite) and `upsilon` (III.6's modulus
    `υ_min` at `Γ̄_sp`, between 0 and 1), clauses (g)(i) and (ii), on every countable skeleton, productive or not:
    `lower_gap = ε/(υ_min + ε)` (under a charge floor, at unnormalised shares of share scale at most one, with
    `c ≤ tsc(R)` for a constant `c > 0`, the tail stop's charge at most every dropped charge), and `upper_gap` (at
    unnormalised shares under (RF), the tail stop's charge at most every dropped charge) the bound up to the exact
    threshold, `ε(1 − υ_min ε)/(υ_min(1 − ε + ε²) − ε)` where `ε < 1` and `ε < υ_min(1 − ε + ε²)`; it is at most the
    clause's two shorter bounds, `ε/(υ_min − 2ε)` where `2ε < υ_min` and `4ε/υ_min` where `4ε ≤ υ_min`. Where
    `υ_min(1 − ε + ε²) ≤ ε`, `upper_gap` is None: at every such `ε` and `υ_min` in `(0, 1)` some cut with these two
    numbers is infinite.
    Every quantity is the caller's: `c`, `y`, the tail share's supremum, `eps` and `upsilon` are entered as stated,
    and the result's `hypotheses` are the caller's statement."""
    if c is not None or y is not None or tail_share_sup is not None:
        if c is None or y is None or tail_share_sup is None or eps is not None or upsilon is not None:
            raise InvalidArgument("(g)(iii) reads c, y and tail_share_sup together, and nothing else")
        c, y, T = _exact(c, "c"), _exact(y, "y"), _exact(tail_share_sup, "the supremum of the tail shares")
        if c <= 0 or y <= 0:
            raise InvalidArgument("(g)(iii) reads c > 0 and y > 0")
        if c > y:
            raise InvalidArgument(f"y = {y} is below c = {c}: a solved charge is at least the least charge, so no grammar "
                                  "has a floor c above a bound y on its solved charges")
        lower = (T * y / c) / (c / y)
        upper = 4 * lower if 4 * (T * y / c) <= c / y else None
        hyp = ("unnormalised shares of share scale at most one at every rule",
               "c > 0 at most every charge and at most tsc(R) at every rule",
               "tsc(R) at most the charge of every dropped production", "y ≥ Γ̄_sp at every rule")
        return TailErrorBounds("IX.145(g)(iii)", lower, upper, hyp)
    if eps is None or upsilon is None:
        raise InvalidArgument("give c, y and tail_share_sup ((g)(iii)) or eps and upsilon ((g)(i), (ii))")
    e, u = _exact(eps, "eps"), _exact(upsilon, "upsilon")
    if e < 0 or not 0 <= u <= 1:
        raise InvalidArgument("(g)(i), (ii) read eps ≥ 0 and upsilon between 0 and 1")
    lower = e / (u + e) if u + e > 0 else Fraction(0)
    room = u * (1 - e + e * e) - e
    upper = e * (1 - u * e) / room if e < 1 and room > 0 else None
    hyp = ("(i): a charge floor, unnormalised shares of share scale at most one at every rule, c ≤ tsc(R) at every "
           "rule for a constant c > 0, tsc(R) at most every dropped charge, eps finite",
           "(ii): unnormalised shares under (RF) at sp, tsc(R) at most the charge of every dropped production, "
           "eps < 1 and eps < upsilon·(1 − eps + eps²)")
    return TailErrorBounds("IX.145(g)(i), (ii)", lower, upper, hyp)


# -- the two rule truncations (IX.145(d)) -------------------------------------------------------------------------


@dataclass(frozen=True)
class RuleTruncationValue:
    """`lo ≤ x(R) ≤ hi` for `x` the least fixed point of one of IX.D52's two rule truncations at `N` (`which`),
    `∞` where it is infinite; `claims` the clauses' statements at the hypotheses the call meets; `rules` the rules
    of index at most `N` the computation read."""

    rule: Hashable
    N: int
    which: str
    lo: float
    hi: float
    claims: tuple
    hypotheses: dict
    rules: tuple


def _index_of(grammar: CountableGrammar, index: Callable | None) -> Callable:
    index = index or grammar.index
    if index is None:
        raise InvalidArgument("an indexing of the rules is needed here (index=, a function rule -> natural)")
    return lambda r: _natural(index(r), f"the index of the rule {r!r}")


def _survivors(grammar: CountableGrammar, centre: Hashable, N: int, index: Callable, cap: int):
    """The rules of index at most `N` reached from `centre` along surviving productions, and each one's survivors
    (the productions none of whose references has index above `N`)."""
    order, surv, queue = [centre], {}, deque([centre])
    seen = {centre}
    while queue:
        r = queue.popleft()
        raw = grammar._raw(r)
        if isinstance(raw, InfiniteRow):
            raise Refused(f"rule {r!r} has infinitely many productions: its survivors at N may be infinitely many, "
                          "and this computation reads finitely many; use rule_cut_ends with a level n (IX.145(e))")
        surv[r] = [p for p in grammar.productions(r) if all(index(s) <= N for s in p.refs)]
        for p in surv[r]:
            for s in p.refs:
                if s not in seen:
                    if len(order) >= cap:
                        raise Refused(f"more than {cap} rules of index at most {N} are reached from {centre!r}")
                    seen.add(s)
                    order.append(s)
                    queue.append(s)
    return order, surv


def _renormalised_system(order: list, rows: dict) -> _Assembled:
    pos = {r: i for i, r in enumerate(order)}
    out = _Assembled(list(order), [], [], [], [], {}, {})
    for i, r in enumerate(order):
        scale = sum((p.second for p in rows[r]), Fraction(0))
        for p in rows[r] if scale > 0 else ():  # a rule whose shares so divided are all 0 prices at ∞ (IX.D52)
            out.rule_of.append(i)
            out.refs.append([pos[s] for s in p.refs])
            out.charge.append(p.first)
            out.share.append(p.second / scale)
    return out


def _truncation_claims(grammar: CountableGrammar, which: str, promised: Any) -> tuple[dict, tuple]:
    promised = _promises(promised, (PRODUCTIVE,))
    grammar._refuse_false(promised)
    complete = grammar.pattern is not None
    hyp = {"charge floor": _floor_status(grammar),
           "share scale one": (CHECKED if complete else PROMISED) if grammar.share_scale == "one" else UNKNOWN,
           PRODUCTIVE: PROMISED if PRODUCTIVE in promised else "not checked (IX.12(a), IX.124)"}
    claims = []
    if which == "renormalised" and _holds(hyp, "charge floor", "share scale one"):
        claims.append(_claim("IX.145(d)(i): under the charge floor at a share profile it converges to Γ̄_sp at every rule "
                             "as N grows", hyp, "charge floor", "share scale one"))
    if which == "productive" and _holds(hyp, "charge floor", "share scale one", PRODUCTIVE):
        claims.append(_claim("IX.145(d)(ii): on a productive skeleton under the charge floor at a share profile it "
                             "converges to Γ̄_sp along the N at which the rule is productive within the first N rules",
                             hyp, "charge floor", "share scale one", PRODUCTIVE))
    return hyp, tuple(claims)


def renormalised_rule_truncation(grammar: CountableGrammar, rule: Hashable, N: int, *, index: Callable | None = None,
                                 promised: Iterable[str] = (), cap: int = 200_000) -> RuleTruncationValue:
    """The least fixed point at `rule` of the renormalised rule truncation at `N` (IX.D52): at every rule of index
    at most `N`, its survivors (the productions none of whose references has index above `N`) at their shares
    divided by the survivors' share scale; `∞` at a rule of index above `N` and at a rule whose survivors are none
    (IX.145(d)(i), no hypothesis). It converges to `Γ̄_sp` as `N` grows under a charge floor at a share profile
    (IX.145(d)(i)); `claims` says so only at those hypotheses. `index` defaults to the chain's or the pattern's
    level."""
    if not isinstance(grammar, CountableGrammar):
        raise WrongType("renormalised_rule_truncation reads a CountableGrammar")
    index = _index_of(grammar, index)
    N = _natural(N, "N")
    hyp, claims = _truncation_claims(grammar, "renormalised", promised)
    if index(rule) > N:
        return RuleTruncationValue(rule, N, "renormalised", math.inf, math.inf, claims, hyp, ())
    order, surv = _survivors(grammar, rule, N, index, cap)
    lo, hi, _ = _solve_finite(_renormalised_system(order, surv))
    return RuleTruncationValue(rule, N, "renormalised", float(lo[0]), float(hi[0]), claims, hyp, tuple(order))


def productive_rule_truncation(grammar: CountableGrammar, rule: Hashable, N: int, *, index: Callable | None = None,
                               promised: Iterable[str] = (), cap: int = 200_000) -> RuleTruncationValue:
    """The least fixed point at `rule` of the productive rule truncation at `N` (IX.D52): the skeleton on the rules
    productive within the first `N` rules, each keeping the productions all of whose references are among them, at
    their shares divided by the share scale of those kept productions. Refused at a rule of index above `N` (not a
    rule of the truncation: it has no value there), and at a rule of index at most `N` that is not productive
    within the first `N` rules: the renormalised cut at the productive kept family is `∞` there (IX.145(d)(ii)).
    It converges to `Γ̄_sp` along the `N` at which the rule is productive within the first `N` rules on a
    productive skeleton under a charge floor at a share profile (IX.145(d)(ii)); `claims` says so only there."""
    if not isinstance(grammar, CountableGrammar):
        raise WrongType("productive_rule_truncation reads a CountableGrammar")
    index = _index_of(grammar, index)
    N = _natural(N, "N")
    hyp, claims = _truncation_claims(grammar, "productive", promised)
    if index(rule) > N:
        raise Refused(f"rule {rule!r} has index above N = {N}: it is not a rule of the productive rule truncation at "
                      "N (IX.D52), so that truncation has no value there")
    order, surv = _survivors(grammar, rule, N, index, cap)
    pos = {r: i for i, r in enumerate(order)}
    prods = [(pos[r], [pos[s] for s in p.refs]) for r in order for p in surv[r]]
    depth = productivity(reference_counts([refs for _, refs in prods], len(order)),
                         np.array([r for r, _ in prods], dtype=int), len(order))[0]
    productive = {r for r, d in zip(order, depth) if d > 0}
    if rule not in productive:
        raise Refused(f"rule {rule!r} is not productive within the first N = {N} rules: the productive kept family "
                      "keeps none of its productions, and the renormalised cut there is ∞ (IX.145(d)(ii))")
    kept_rows = {r: [p for p in surv[r] if all(s in productive for s in p.refs)] for r in order if r in productive}
    reach, queue = [rule], deque([rule])
    seen = {rule}
    while queue:
        r = queue.popleft()
        for p in kept_rows[r]:
            for s in p.refs:
                if s not in seen:
                    seen.add(s)
                    reach.append(s)
                    queue.append(s)
    lo, hi, _ = _solve_finite(_renormalised_system(reach, kept_rows))
    return RuleTruncationValue(rule, N, "productive", float(lo[0]), float(hi[0]), claims, hyp, tuple(reach))


# -- equal shares ----------------------------------------------------------------------------------------------


def equal_shares(description: _Description, rule: Hashable) -> tuple:
    """The equal-share profile of `rule`, `1/n_R` on each of its finitely many productions. At a rule with
    infinitely many productions there is none: no profile has all shares equal there (IX.111), so the equal-share
    pricing, the unit base and the flat base do not exist; the module works in profiles and refuses, asking for a
    base profile (an ordering makes one: IX.105(b), on the rule `R → t_k` with `γ(t_k) = k + 1`, equal shares on its
    choice chain at the unit charge price a geometric law in the order of the enumeration)."""
    raw = description._raw(rule)
    if isinstance(raw, InfiniteRow):
        raise Refused(f"rule {rule!r} has infinitely many productions: no share profile gives them equal shares "
                      "(IX.111), so there is no equal-share default; give a base profile (IX.105(b): on the rule "
                      "R → t_k with γ(t_k) = k + 1, equal shares on its choice chain at the unit charge price a "
                      "geometric law in the order of the enumeration)")
    n = len(description.productions(rule))
    return tuple(Fraction(1, n) for _ in range(n))
