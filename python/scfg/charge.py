"""Charges: the family contract, the step and unit charges, and fixed positive charges.

A *charge* puts a positive value `γ(p) > 0` on every production (I.D4). It comes either from a
*family* — an object implementing `ChargeFamily` — or as a fixed positive charge given directly (an
array or a `{(rule, i): γ}` mapping), which is a positive charge, not a family.
`family_of` is the one place that tells the two apart.

Two kinds of family, one contract (I.D4, I.8):
- `DataCharge`: one method `of(content) -> float`. The method receives a `ProductionContent` — the
  production's tokens, cost, label and number of references — and nothing else: no rule name, no
  production index, no referenced rule. Charging a grammar maps `of` over the productions' contents.
  Locality, naming invariance and merge invariance therefore hold by construction: an isomorphism or
  a merge carries each production to one with the same content, hence the same charge. So does the
  *carried* charge at a structure change: a copy of a production has its original's content.
- `ComponentCharge`: the extension, a charge on a component's productions read from the solved
  pricing strictly below that component (`PricingBelow`, restricted to the rules the component
  reaches). The solver calls `of_component` bottom-up on the cut skeleton (I.D14, I.26(b)); the
  program solves it once at the family's own frozen share vector (`ComponentCharge.frozen_shares`,
  I.D4; equal shares `𝟙` unless the family names another — the package's default, the Diversity
  family's by IV.D5) and freezes it (`ComponentCharge.resolve`); its law at a
  structure change is *re-based*. Its locality and invariance clauses are not structural (`of_component`
  receives the whole grammar), so `check_family` tests them. No implementation lives here (the Diversity
  charge is Chapter 6's).

`resolve(spec, grammar) -> Resolved(values, cut, family)` is the ONE place a charge specification is
made concrete on a grammar: a data family is evaluated, a component family is solved once at its
frozen share vector (`frozen_shares`; equal shares by default) on the cut skeleton and frozen
(`cut=True`), a fixed charge is validated. The operators (`price`,
`Base.build`, `CounterSkeleton.build`, `StructureChange.apply`) call it and never test a family's
type. `require_data` is the one refusal of an operation that reads a full-grammar accounting and so
is not offered at a cut pricing.

`positivity_condition.check_family` checks a family's contract numerically on the grammars given (the positivity condition, and
the clauses a family proves at registration, I.D4, I.8(b): locality and merge invariance, with naming
invariance, which follows from locality).

## Implements
I.D4 (with "the family's own frozen share vector": `ComponentCharge.frozen_shares`); I.8(a)–(c);
III.18(d) (a supplied charge's certified band, `ChargeBand`, the interface a family fills through
`ComponentCharge.supply_band`);
the step charge `1 + cost` (I.8(b)) and the unit charge `γ ≡ 1` (I.D12, I.D18).

## Scope
Positivity, locality and the invariances are checked by `positivity_condition.check_family`, not here. No family beyond the step and unit charges; the `ComponentCharge` interface
is the hook for Chapter 6.
"""

from __future__ import annotations

import abc
import functools
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass
from typing import Any, ClassVar

import numpy as np

from . import graph
from ._frozen import read_only, set_frozen
from .errors import GrammarError, Refused, ScfgError, Undecided, UnknownName, WrongType
from .grammar import Grammar, Production, ProductionContent
from .maps import float_array


class ChargeBand:
    """A certified interval of a SUPPLIED charge: `lo ≤ ln γ(p) ≤ hi` at every production, for the exact
    charge the family defines (not its float reading), relative to the `log_scale` of the `Resolved`
    or `SolveResult` that carries it (III.18(d), IV.21(a)). Computed lazily, once, on the first `get`.

    `ChargeBand(compute)` holds a thunk returning `(lo, hi)`; `ChargeBand.uncertified(reason)` is the
    band of a family that certifies none: `get` raises `Undecided` with the reason, and the readers
    that need a band then certify the STORED charge only (and say so). `restricted` carries a band
    through a face, `offset` through a re-charge `γ·e^h` and a change of scale, rounding outward.
    A pickled or copied band holds its values: they are computed first (a band that cannot be
    certified stays uncertified, with the reason).
    """

    def __init__(self, compute: Callable[[], tuple[np.ndarray, np.ndarray]] | None, reason: str = ""):
        self._compute = compute
        self._value: tuple[np.ndarray, np.ndarray] | None = None
        self.reason = reason

    @classmethod
    def uncertified(cls, reason: str) -> "ChargeBand":
        """The band of a family that certifies none: `get` raises `Undecided` with the reason."""
        return cls(None, reason)

    @property
    def certified(self) -> bool:
        """Whether the family supplies a certified interval (it may still be Undecided when computed)."""
        return self._compute is not None or self._value is not None

    def get(self) -> tuple[np.ndarray, np.ndarray]:
        """`(lo, hi)` per production; `Undecided` when no band is certified."""
        if self._value is None:
            if self._compute is None:
                raise Undecided(self.reason or "the charge carries no certified interval")
            lo, hi = self._compute()
            self._value = (read_only(np.asarray(lo, dtype=float)), read_only(np.asarray(hi, dtype=float)))
        return self._value

    def __getstate__(self) -> dict[str, Any]:
        try:
            value, reason = self.get(), self.reason
        except ScfgError as err:
            value, reason = None, str(err)
        return {"_compute": None, "_value": value, "reason": reason}

    def restricted(self, kept: np.ndarray) -> "ChargeBand":
        """The band on the productions `kept` (a face, a support)."""
        if not self.certified:
            return self
        return ChargeBand(lambda: tuple(a[kept] for a in self.get()))

    def offset(self, delta: np.ndarray) -> "ChargeBand":
        """The band of `ln γ + delta` (a re-charge by `e^h`, or a change of the scale it is read against),
        each sum rounded outward."""
        if not self.certified:
            return self
        delta = np.array(delta, dtype=float)

        def compute():
            lo, hi = self.get()
            return np.nextafter(lo + delta, -np.inf), np.nextafter(hi + delta, np.inf)

        return ChargeBand(compute)


@dataclass(frozen=True, eq=False)
class Resolved:
    """A charge made concrete on one grammar: what every operator prices with.

    - `values`: the positive charge per production, in grammar order (for a component family, its
      frozen base charge);
    - `cut`: True when the grammar is priced on its cut skeleton (a family that reads the solution below (IV.D6), II.D13);
    - `family`: the family the values came from, None for a fixed positive charge;
    - `solution`: the solve that froze a component family's charge (reused by `price` at the shares it
      was solved at, `solution_shares`), else None;
    - `log_values`: the charge's logarithms when it was supplied in logs (a component family), relative
      to `log_scale` (per production; zero when None): a value below the smallest double keeps its
      digits there, and `values` shows it as 0. None otherwise.
    - `band`: the certified interval of a SUPPLIED charge (`ChargeBand`, relative to `log_scale`): the
      exact charge the family defines lies in it, its float reading `log_values` need not be exact
      (III.18(d), IV.21). None when the stored values ARE the charge (a data family, a fixed charge).
    - `solution_shares`: the shares `solution` was solved at (None: equal shares).
    """

    values: np.ndarray
    cut: bool = False
    family: "ChargeFamily | None" = None
    solution: Any = None
    log_values: np.ndarray | None = None
    log_scale: np.ndarray | None = None
    band: ChargeBand | None = None
    solution_shares: np.ndarray | None = None

    def __post_init__(self) -> None:
        for name in ("values", "log_values", "log_scale", "solution_shares"):
            value = getattr(self, name)
            if value is not None:  # its own arrays: a caller's later change cannot reach a pricing
                set_frozen(self, **{name: read_only(np.asarray(value, dtype=float))})

    @property
    def logs(self) -> np.ndarray:
        """`ln γ` per production relative to `log_scale`, from `log_values` when held, else `ln values`."""
        return self.log_values if self.log_values is not None else np.log(self.values)

    @property
    def absolute_logs(self) -> np.ndarray:
        """`ln γ` per production itself (finite where the float view `values` shows a tiny charge as 0)."""
        return self.logs if self.log_scale is None else self.logs + self.log_scale

    def component_logs(self, grammar: Grammar) -> np.ndarray:
        """`ln γ` per production of `grammar`, relative to the least charge of its component. On the cut
        skeleton no component reads another's charge, so nothing read there depends on that scale (G5)."""
        logs = np.array(self.logs)
        home = grammar.component_of[grammar.prod_rule]
        if self.log_scale is not None:  # differences of scales, exact zeros within a component solved as one
            first = np.unique(home, return_index=True)[1]
            logs += self.log_scale - self.log_scale[first][home]
        least = np.full(len(grammar.condensation), np.inf)
        np.minimum.at(least, home, logs)
        return logs - least[home]

    def restricted(self, kept: np.ndarray) -> "Resolved":
        """This charge on the productions `kept` (a support): the same values, no new base solved, so a
        component family's is there a fixed charge, not the one the family would supply."""
        def on(values: np.ndarray | None) -> np.ndarray | None:
            return None if values is None else values[kept]

        return Resolved(self.values[kept], self.cut, None if self.cut else self.family, log_values=on(self.log_values),
                        log_scale=on(self.log_scale), band=None if self.band is None else self.band.restricted(kept))


class ChargeFamily(abc.ABC):
    """A cost family (I.D4): a rule producing a positive charge on every production.

    `resolve(grammar)` makes the family concrete on a grammar. `law_at_change` ("carried" for a data
    charge, "re-based" for a component charge) and `cut` are fixed by the interface a family
    implements; `StructureChange.apply` reads `law_at_change` into the `Change` it returns, and no
    operator branches on a family's type or name.
    """

    law_at_change: ClassVar[str]
    cut: ClassVar[bool]

    @abc.abstractmethod
    def resolve(self, grammar: Grammar) -> Resolved:
        """The family's charge on `grammar`."""


class DataCharge(ChargeFamily):
    """A charge read from each production's own content: tokens, cost, label, number of references."""

    law_at_change: ClassVar[str] = "carried"
    cut: ClassVar[bool] = False

    @abc.abstractmethod
    def of(self, content: ProductionContent) -> float:
        """The charge of one production, from its content alone."""

    def evaluate(self, grammar: Grammar) -> np.ndarray:
        """`γ(p) = of(content of p)` for every production of `grammar`, in order."""
        return np.array([self.of(p.content) for p in grammar.productions], dtype=float)

    def resolve(self, grammar: Grammar) -> Resolved:
        """`of` mapped over the productions' content (the CARRIED law at a change), validated."""
        return Resolved(validated(self.evaluate(grammar), grammar.productions), False, self)


class PricingBelow:
    """The solved pricing strictly below a component, as the solver hands it to a `ComponentCharge`.

    `rules` are the rule indices the component reaches outside itself, `productions` the positions
    of their productions (I.D4, I.26(b): the sub-skeleton strictly below). The arrays span all rules /
    productions of the grammar and are NaN everywhere else: `solved_charge` (Γ̄) on `rules`,
    `charge` and `shares` on `productions`. From these the pricing output below reads
    `P(p|R) = m_p Γ̄(R) / (n_R Γ̄(p))`, with the cut's `Γ̄(p) = γ(p) + Σ_{S∈C(R)} c_p(S) Γ̄(S)` (II.D13).
    `log_charge`, `log_shares` and `log_solved_charge` are the same values in logarithms, which keep
    their digits where a charge or a solved charge lies below the smallest double (the float views
    then show 0). They are anchored as `solve.solve_cut` holds them, so that differences within a
    component keep their digits: per rule a component scale `log_scale` and an anchor `log_anchor`,
    with `ln Γ̄(S) = log_scale(S) + log_anchor(S) + log_solved_charge(S)` and
    `ln γ(p) = log_scale(R_p) + log_charge(p)`.

    Each array is formed when it is read, at a cost of one pass over the grammar (the first also searches the
    rules below). `solved` holds the same arrays under the same names as the solver keeps them, over every
    component solved so far and not only those below: a family that reads the rules its productions reference,
    and no other, reads them there without that cost.
    """

    def __init__(self, grammar: Grammar, component: tuple[int, ...], solved: Any,
                 successors: list[list[int]] | None = None):
        self.solved = solved
        self._grammar, self._component, self._successors = grammar, component, successors

    @functools.cached_property
    def _below(self) -> np.ndarray:
        g, own = self._grammar, list(self._component)
        below = graph.reachable(g.C_sparse, g.prod_rule, len(g.rules), own, self._successors)
        below[own] = False
        return below

    def _on_rules(self, values: np.ndarray | None) -> np.ndarray | None:
        return None if values is None else np.where(self._below, values, np.nan)

    def _on_productions(self, values: np.ndarray | None) -> np.ndarray | None:
        return None if values is None else np.where(self._below[self._grammar.prod_rule], values, np.nan)

    @functools.cached_property
    def rules(self) -> tuple[int, ...]:
        """The indices of the rules the component reaches outside itself."""
        return tuple(np.flatnonzero(self._below).tolist())

    @functools.cached_property
    def productions(self) -> tuple[int, ...]:
        """The positions of the productions of those rules."""
        return tuple(np.flatnonzero(self._below[self._grammar.prod_rule]).tolist())

    @functools.cached_property
    def charge(self) -> np.ndarray:
        """`γ` on those productions, NaN elsewhere."""
        return self._on_productions(self.solved.charge)

    @functools.cached_property
    def shares(self) -> np.ndarray:
        """The shares on those productions, NaN elsewhere."""
        return self._on_productions(self.solved.shares)

    @functools.cached_property
    def solved_charge(self) -> np.ndarray:
        """`Γ̄` on those rules, NaN elsewhere."""
        return self._on_rules(self.solved.solved_charge)

    @functools.cached_property
    def log_charge(self) -> np.ndarray | None:
        """`ln γ(p) − log_scale` on those productions."""
        return self._on_productions(self.solved.log_charge)

    @functools.cached_property
    def log_shares(self) -> np.ndarray | None:
        """The logarithms of the shares on those productions."""
        return self._on_productions(self.solved.log_shares)

    @functools.cached_property
    def log_solved_charge(self) -> np.ndarray | None:
        """`ln Γ̄(S) − log_scale(S) − log_anchor(S)` on those rules."""
        return self._on_rules(self.solved.log_solved_charge)

    @functools.cached_property
    def log_scale(self) -> np.ndarray | None:
        """The scale of each rule's component."""
        return self._on_rules(self.solved.log_scale)

    @functools.cached_property
    def log_anchor(self) -> np.ndarray | None:
        """The anchor of each rule."""
        return self._on_rules(self.solved.log_anchor)


class ComponentCharge(ChargeFamily):
    """The extension (I.D4): a component's charge read from the priced grammar below it."""

    law_at_change: ClassVar[str] = "re-based"
    cut: ClassVar[bool] = True

    def frozen_shares(self, grammar: Grammar) -> np.ndarray:
        """The family's own frozen share vector on `grammar` (I.D4: each skeleton "priced at the family's
        own frozen share vector"), at which its charge is solved once and frozen. Equal shares `𝟙` by
        default: the Diversity family's (IV.D5, `m = 𝟙`). A family that freezes at other shares
        overrides it; the vector must be a share vector of `grammar` (positive, rows summing to `n_R`)."""
        return np.ones(len(grammar.productions))

    def resolve(self, grammar: Grammar) -> Resolved:
        """Solved ONCE: bottom-up on the cut skeleton at the family's frozen share vector
        (`frozen_shares`, equal shares unless the family names another; its base, I.D4, I.26(b);
        VII.D3(b)), then frozen, a fixed positive charge thereafter (IV.D6). On a new skeleton this is
        the RE-BASED law. The certified interval of the supplied charge (`supply_band`) rides along."""
        from .chart import shares_array

        return self._resolved(grammar, shares_array(grammar, self.frozen_shares(grammar)))

    def resolve_at(self, grammar: Grammar, shares: Any) -> Resolved:
        """The charge solved on the cut skeleton at `shares` instead of the family's frozen shares, and
        frozen there: what the family would charge had it named `shares` as its frozen share vector."""
        from .chart import shares_array

        return self._resolved(grammar, shares_array(grammar, shares))

    def _resolved(self, grammar: Grammar, m: np.ndarray) -> Resolved:
        from .solve import solve  # the component route needs the solver, a layer above

        at = solve(grammar, self, m)
        band = self.supply_band(grammar, at, np.log(m))
        set_frozen(at, charge_band=band)  # a fresh result: its lazy bracket reads the band
        equal = bool(np.all(m == 1.0))
        return Resolved(at.charge, True, self, at, at.log_charge, at.log_scale[grammar.prod_rule], band,
                        None if equal else m)

    def supply_band(self, grammar: Grammar, solution: Any, log_m: np.ndarray) -> ChargeBand:
        """The certified interval of the charge this family supplies, read from the solve that
        assembled it (`solution`, a cut `SolveResult` at shares `e^{log_m}`), relative to its
        `log_scale` per production (III.18(d)). By default none: `ChargeBand.uncertified`, and every
        bracket of a pricing at this charge certifies the stored float charge only. The Diversity
        family certifies its interval bottom-up (IV.21)."""
        return ChargeBand.uncertified(f"{type(self).__name__} certifies no interval of its supplied charge "
                                      "(ComponentCharge.supply_band): the bracket is of the stored charge")

    @abc.abstractmethod
    def of_component(
        self, grammar: Grammar, component: tuple[int, ...], below: PricingBelow
    ) -> np.ndarray:
        """The charge on the productions of the rules in `component` (rule indices), in grammar order."""

    def log_of_component(
        self, grammar: Grammar, component: tuple[int, ...], below: PricingBelow
    ) -> np.ndarray:
        """The logarithm of that charge: what the solver reads. By default `ln of_component(...)`,
        checked positive; a family whose charge can lie below the smallest double overrides it."""
        prods = [grammar.productions[k] for k in np.flatnonzero(np.isin(grammar.prod_rule, component))]
        return np.log(validated(self.of_component(grammar, component, below), prods))


@dataclass(frozen=True)
class StepCharge(DataCharge):
    """The step charge `γ(p) = 1 + cost(p)` (I.D4); `γ ≥ 1`, so it is positive at once."""

    def of(self, content: ProductionContent) -> float:
        return 1.0 + content.cost


@dataclass(frozen=True)
class UnitCharge(DataCharge):
    """The unit charge `γ ≡ 1`: the step charge at zero cost; `Γ̄` is then the expected size."""

    def of(self, content: ProductionContent) -> float:
        return 1.0


ChargeSpec = Any  # None | ChargeFamily | array-like | Mapping[(rule, i), float]


def family_of(spec: ChargeSpec) -> ChargeFamily | None:
    """The family a charge specification comes from: None is the step charge, a `ChargeFamily` is
    itself, and a fixed positive charge (an array or a mapping) has no family."""
    if spec is None:
        return StepCharge()
    if isinstance(spec, ChargeFamily):
        return spec
    if isinstance(spec, type) and issubclass(spec, ChargeFamily):
        raise WrongType(f"charge must be a ChargeFamily instance; did you mean {spec.__name__}()?")
    if isinstance(spec, (str, bytes)) or not isinstance(spec, (Mapping, Sequence, np.ndarray)):
        raise WrongType(f"charge must be a ChargeFamily, an array or a mapping, got {spec!r}")
    return None


def resolve(spec: ChargeSpec, grammar: Grammar) -> Resolved:
    """The charge on `grammar`'s productions (see `Resolved`): the one place a specification is read.

    `None` is the step charge. A family resolves itself (`ChargeFamily.resolve`: a data family is
    evaluated, a component family solved once at its frozen share vector on the cut skeleton and
    frozen); a
    fixed charge is read from an array (one value per production) or a complete `{(rule, i): γ}`
    mapping, and copied; a `Resolved` is passed through (its shape checked against `grammar`).
    """
    if isinstance(spec, Resolved):
        if spec.log_values is None:
            validated(spec.values, grammar.productions)
        else:
            validated_logs(spec.log_values, grammar.productions)
        return spec
    family = family_of(spec)
    if family is not None:
        return family.resolve(grammar)
    if isinstance(spec, Mapping):
        missing = [p.key for p in grammar.productions if p.key not in spec]
        if missing:
            raise GrammarError(f"charge mapping misses production(s) {missing}")
        for key in spec:
            if key not in grammar.production_positions:
                raise UnknownName(key, grammar.production_positions, "production in charge")
        values = [spec[p.key] for p in grammar.productions]
    else:
        values = spec
    return Resolved(validated(values, grammar.productions))


def same_family(first: "ChargeFamily | None", second: "ChargeFamily | None") -> bool:
    """Whether two charge specifications are one family: equal (a dataclass family compares its
    parameters), or of one type with equal attributes (a family written as a plain class). Two fixed
    charges (None) are one in this sense; their values are compared where they are carried."""
    if first is None or second is None:
        return first is second
    if first == second:
        return True
    return type(first) is type(second) and _same_attributes(vars(first), vars(second))


def _same_attributes(a: dict, b: dict) -> bool:
    if a.keys() != b.keys():
        return False
    for key in a:
        x, y = a[key], b[key]
        if isinstance(x, np.ndarray) or isinstance(y, np.ndarray):
            if not (np.shape(x) == np.shape(y) and np.array_equal(x, y)):
                return False
        elif x != y:
            return False
    return True


CUT_REFUSAL_REMEDY = "read the law at a data charge with scfg.cut.rechart"


def require_data(spec: ChargeSpec, grammar: Grammar, what: str, remedy: str | None = None) -> Resolved:
    """`resolve(spec, grammar)` for an operation that reads a full-grammar accounting; the ONE refusal of
    such an operation at a cut pricing (the charge of a family that reads the solution below (IV.D6), or a `Resolved` with `cut`).

    Such a pricing is solved on the cut skeleton and drawn on the full grammar (II.D13); the operations
    that refuse it read the solved charges as the expected charges on the full grammar,
    which at a cut pricing hold only through the re-chart (II.27(b)). `what` names the operation,
    `remedy` (default: the re-chart) says what to do instead. Refused before anything is solved.
    """
    cut = spec.cut if isinstance(spec, Resolved) else getattr(family_of(spec), "cut", False)
    if cut:
        raise Refused(
            f"{what} is not offered at a cut pricing (the charge of a family that reads the solution below, IV.D6, "
            "solved on the cut "
            "skeleton and drawn on the full grammar, II.D13): it reads the solved charges as the expected charges "
            "on the full grammar, which holds there only through the re-chart (II.27(b)); "
            + (remedy or CUT_REFUSAL_REMEDY)
        )
    return resolve(spec, grammar)


def validated_logs(log_values: Any, productions: Sequence[Production]) -> np.ndarray:
    """Check that `ln γ(p)` is finite (so `γ(p) > 0` and finite) on every one of `productions`; the
    result is read-only and never the caller's own array."""
    log_values = float_array(log_values, "charge (logarithms)")
    if log_values.shape != (len(productions),):
        raise GrammarError(f"charge has shape {log_values.shape}, expected ({len(productions)},)")
    bad = np.flatnonzero(~np.isfinite(log_values))
    if bad.size:
        raise GrammarError(f"charge must be positive and finite on every production; production "
                           f"{productions[bad[0]].key} has log-charge {log_values[bad[0]]}")
    log_values.flags.writeable = False
    return log_values


def validated(values: Any, productions: Sequence[Production]) -> np.ndarray:
    """Check `γ(p) > 0` and finite on every one of `productions`; the message names the first offender.
    The result is read-only and never the caller's own array, so a pricing keeps the charge it was given."""
    values = float_array(values, "charge")
    if values.shape != (len(productions),):
        raise GrammarError(f"charge has shape {values.shape}, expected ({len(productions)},)")
    bad = np.flatnonzero(~(np.isfinite(values) & (values > 0)))
    if bad.size:
        p = productions[bad[0]]
        raise GrammarError(
            f"charge must be positive and finite on every production; "
            f"production {p.key} has {values[bad[0]]}"
        )
    values.flags.writeable = False
    return values
