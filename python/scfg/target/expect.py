"""Stating count conditions: linear conditions on the expected production uses from the start.

A count condition (VI.D17) is `Σ_p a(p)·U(p) ≤ ā`, `≥ ā` or `= ā`, where `U(p)` is the expected number
of nodes of a derivation from the start that apply production `p`. They are written as Python
comparisons of `Expect` terms:

    Expect(("term", 1)) <= 3.0                 # production 1 of term: at most 3 uses on average
    Expect("term") >= 2                        # visits to rule term (the uses of all its productions)
    Expect.total_size() == 20                  # expected size: the uses of every production
    Expect.total_charge() <= 40                # expected charge (whole derivation), charge in force
    Expect(("E", 0)) - 2 * Expect(("T", 0)) == 0
    Expect(("E", 0)) <= Expect(("E", 1))       # both sides may be expectations

An `Expect` is a linear expression; `+`, `-`, a number times it, and division by a number build more.
A comparison with `<=`, `>=` or `==` gives a `Condition`. Strict comparisons are refused: a count
condition is closed. `Expect({("E", 0): 1, ("T", 0): 2})` takes coefficients as a mapping.

## Implements
VI.D17 (count conditions `(a_i, ā_i)`; an equality is two conditions): some counts fixed, some bounded, a
total expected size or charge.

## Scope
Linear conditions only. A term is resolved against a grammar when the conditions are applied
(`Condition.coefficients`), so a rule or production the grammar lacks is reported then. A coefficient that is
what rounding leaves of terms that cancel (`Expect("S") - Expect(("S", 0)) - Expect(("S", 1))`), at most
`ROUNDING` of the terms it was summed from, is read as zero.
"""

from __future__ import annotations

import operator
from collections.abc import Mapping
from dataclasses import dataclass
from numbers import Real
from typing import Any

import numpy as np

from ..errors import InvalidArgument, UnknownName, WrongType

ROUNDING = 1e-12  # a coefficient this small against the terms it was summed from is what rounding left of them


class Expect:
    """A linear combination of expected uses from the start (see the module docstring).

    `Expect(("rule", i))` is the expected uses of one production, `Expect("rule")` the expected visits
    to a rule, `Expect({key: coefficient, …})` a combination; `Expect.total_size()` and
    `Expect.total_charge()` are the expected size and accumulated charge.
    """

    __hash__ = None  # `==` builds a Condition, so an Expect is not a dictionary key

    def __init__(self, what: Any = None, *, _terms: tuple = ()):
        if what is None:
            self.terms = tuple(_terms)
        elif isinstance(what, Mapping):
            self.terms = tuple((_number(c), _selector(k)) for k, c in what.items())
        else:
            self.terms = ((1.0, _selector(what)),)

    @classmethod
    def total_size(cls) -> "Expect":
        """The expected size: the expected number of production applications."""
        return cls(_terms=((1.0, ("size",)),))

    @classmethod
    def total_charge(cls) -> "Expect":
        """The expected charge over the WHOLE derivation: `Σ_p γ(p)·U(p)`, each production's
        expected uses from the start weighted by its charge `γ` in force.

        It is a linear condition on the expected uses (VI.D17, the coefficients `a(p) = γ(p)`), so it is covered by
        G88 as every linear condition is: VI.31 (stated in
        `PricedGrammars.Book.ChapterVI.countDivergence_eq_discreteRelEntropy_and_convexOn`–`PricedGrammars.Book.ChapterVI.countConditions_solvedCharge_targets`,
        both arms), with no statement of its own. At a charge priced on the whole skeleton it is the pricing's
        `Γ̄(s)`. At a cut pricing (a component-supplied charge, II.D13) `γ` is the frozen charge and the uses are the
        cut law's on `G`, so it is the expected frozen charge accumulated over the whole derivation on `G` — the
        re-chart's `Γ̄′(s)` at `γ′ = γ_cut` (II.27(b), `scfg.cut.rechart`) — NOT the cut pricing's own solved charge
        `Γ̄^cut(s)`, which is the expected charge of the start's piece only (a target for `Γ̄^cut` is
        `solved_charge_targets`, VI.29's cut arm)."""
        return cls(_terms=((1.0, ("charge",)),))

    # -- arithmetic -------------------------------------------------------------------------------

    def __add__(self, other: Any) -> "Expect":
        return Expect(_terms=self.terms + _expect(other).terms)

    def __sub__(self, other: Any) -> "Expect":
        return self + (-_expect(other))

    def __neg__(self) -> "Expect":
        return -1.0 * self

    def __mul__(self, factor: Any) -> "Expect":
        f = _number(factor)
        return Expect(_terms=tuple((f * c, s) for c, s in self.terms))

    __rmul__ = __mul__

    def __truediv__(self, divisor: Any) -> "Expect":
        d = _number(divisor)
        if d == 0:
            raise InvalidArgument("an Expect is divided by a number other than zero")
        return Expect(_terms=tuple((c / d, s) for c, s in self.terms))

    # -- comparisons: each is a count condition -----------------------------------------------------

    def __le__(self, other: Any) -> "Condition":
        return _condition(self, "<=", other)

    def __ge__(self, other: Any) -> "Condition":
        return _condition(self, ">=", other)

    def __eq__(self, other: Any) -> "Condition":  # type: ignore[override]
        return _condition(self, "==", other)

    def __lt__(self, other: Any):
        raise InvalidArgument("a count condition is closed: use <= instead of <")

    def __gt__(self, other: Any):
        raise InvalidArgument("a count condition is closed: use >= instead of >")

    def __bool__(self) -> bool:
        raise WrongType("an Expect is a linear expression, not a truth value")

    def __repr__(self) -> str:
        text = ""
        for c, s in self.terms:
            sign = "-" if c < 0 else "+"
            size = "" if abs(c) == 1 else f"{abs(c):g}·"
            text += f" {sign} {size}{_name(s)}"
        if not text:
            return "0"
        return text[3:] if text.startswith(" + ") else "-" + text[3:]

    def coefficients(self, grammar: Any, charge: np.ndarray) -> np.ndarray:
        """`a(p)` for every production of `grammar`; `charge` resolves `total_charge`."""
        a, size = np.zeros((2, len(grammar.productions)))  # the sums, and the sizes of what was summed
        for c, s in self.terms:
            where, term = slice(None), c
            if s[0] == "production":
                if s[1] not in grammar.production_positions:
                    raise UnknownName(s[1], grammar.production_positions, "production")
                where = grammar.production_positions[s[1]]
            elif s[0] == "rule":
                where = grammar.prod_rule == grammar.rule_index(s[1])
            elif s[0] == "charge":
                term = c * charge
            a[where] += term
            size[where] += np.abs(term)
        if not np.all(np.isfinite(size)):
            raise InvalidArgument(f"a coefficient of {self!r} is past the largest double")
        a[np.abs(a) <= ROUNDING * size] = 0.0
        return a


@dataclass(frozen=True)
class Condition:
    """One count condition: `expression sense bound`, `sense` one of `<=`, `>=`, `==`."""

    expression: Expect
    sense: str
    bound: float

    def __post_init__(self) -> None:
        if not isinstance(self.expression, Expect):
            raise WrongType(f"a count condition compares an Expect with a number, got {self.expression!r}")
        if self.sense not in ("<=", ">=", "=="):
            raise InvalidArgument(f"a count condition's sense is '<=', '>=' or '==', got {self.sense!r}")
        object.__setattr__(self, "bound", _number(self.bound))

    def coefficients(self, grammar: Any, charge: np.ndarray) -> np.ndarray:
        """`a(p)` for every production (the bound is `self.bound`)."""
        return self.expression.coefficients(grammar, charge)

    def __bool__(self) -> bool:
        raise WrongType("a Condition is stated, not evaluated; pass it to count_conditions")

    def __repr__(self) -> str:
        return f"{self.expression!r} {self.sense} {self.bound:g}"


def as_conditions(conditions: Any) -> tuple[Condition, ...]:
    """One `Condition` or several, as a tuple."""
    items = (conditions,)
    if not isinstance(conditions, (Condition, Expect)):
        try:
            items = tuple(conditions)
        except TypeError:
            pass
    for c in items:
        if not isinstance(c, Condition):
            raise WrongType(f"write a count condition with Expect, e.g. Expect(('S', 0)) <= 3; got {c!r}")
    return items


# -- helpers ----------------------------------------------------------------------------------------


def _number(x: Any) -> float:
    if isinstance(x, bool) or not isinstance(x, Real):
        raise WrongType(f"expected a number, got {x!r}")
    try:
        value = float(x)
    except OverflowError:
        value = np.inf
    if not np.isfinite(value):
        raise InvalidArgument(f"expected a finite number, got {x!r}")
    return value


def _selector(what: Any) -> tuple:
    if isinstance(what, str):
        return ("rule", what)
    if isinstance(what, tuple) and len(what) == 2 and isinstance(what[0], str) and not isinstance(what[1], bool):
        try:
            return ("production", (what[0], operator.index(what[1])))
        except TypeError:
            pass
    raise WrongType(f"Expect takes a rule name, a production key (rule, i) with i an int, or a mapping; got {what!r}")


def _expect(x: Any) -> Expect:
    if isinstance(x, Expect):
        return x
    raise WrongType(f"only expectations combine with an Expect (numbers go to the right of <=); got {x!r}")


def _condition(left: Expect, sense: str, right: Any) -> Condition:
    if isinstance(right, Expect):
        return Condition(left - right, sense, 0.0)
    return Condition(left, sense, _number(right))


def _name(selector: tuple) -> str:
    kind = selector[0]
    if kind == "production":
        return f"U{selector[1]!r}"
    if kind == "rule":
        return f"U({selector[1]})"
    return "size" if kind == "size" else "charge"
