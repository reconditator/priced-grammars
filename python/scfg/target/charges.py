"""Solved-charge targets: which share vectors give every rule a chosen solved charge (G82).

A target `Γ̄^tgt` asks for a solved charge `Γ̄^tgt(R) > 0` at every rule. At the target, each production would carry
the production charge at the target, `γ_{Γ̄^tgt}(p) = γ(p) + Σ_S c_p(S)·Γ̄^tgt(S)` — known before any share is chosen.
A share vector prices to `Γ̄ = Γ̄^tgt` exactly when at every rule (VI.29(a))

    Σ_{p∈R} m_p / γ_{Γ̄^tgt}(p) = n_R / Γ̄^tgt(R),

and then the pricing output is `P(p|R) = m_p·Γ̄^tgt(R) / (n_R·γ_{Γ̄^tgt}(p))`. Since the shares of a rule are
positive and sum to `n_R`, this asks for `1/Γ̄^tgt(R)` as a strict average of the `1/γ_{Γ̄^tgt}(p)`: it is met
exactly when `Γ̄^tgt(R)` lies strictly between the least and the largest `γ_{Γ̄^tgt}(p)` of the rule, or equals
their common value (VI.29(b)). That is a per-rule interval check with no solve. The attainable share
vectors are, rule by rule, the slice of the share simplex by that hyperplane; a target names this set,
not one grammar.

Two members can be asked for:
- `member()`: in each rule the share row of least relative entropy to equal shares on the slice,
  `m_p = n_R·e^{θ_R / γ_{Γ̄^tgt}(p)} / Σ_q e^{θ_R / γ_{Γ̄^tgt}(q)}` with the one `θ_R` that meets the hyperplane
  (one bisection per rule, no grammar solve);
- `member(base)`: the member whose law is closest to the base in derivation divergence — the count
  conditions' answer with one equality `Σ_{p∈R} (γ_{Γ̄^tgt}(p) − Γ̄^tgt(R))·U(p) = 0` per rule, `U` the
  priced law's expected uses from the start (VI.31(f), at both arms).

## Implements
G82 (targets of solved charges): VI.29(a) the fibre, (b) the
check and the slices, (c) the refusal naming the rule and its interval; VI.31(f) (the member closest to
a base). A target of expected sizes is the unit charge (`charge=scfg.UnitCharge()`); `expected_size_target`
reads it back at the charge in force (VI.29(c)).

**The cut arm** (the cut arm, IV.20(d); VI.29 at `cut = true`,
`PricedGrammars.Book.ChapterVI.cutIf_chargedLfp_eq_iff_sum_div_prodChargeFun_eq`,
`PricedGrammars.Book.ChapterVI.targetFiber_output`,
`PricedGrammars.Book.ChapterVI.exists_chargedLfp_eq_iff_passesIntervalCheck`,
`PricedGrammars.Book.ChapterVI.exists_safe_chargedLfp_eq_of_passesIntervalCheck`, whose only hypotheses are the
grammar admissible at the charge and `Γ̄^tgt > 0`). At a component-supplied charge the pricing is a cut pricing
(II.D13): the skeleton priced is `G_cut` at the frozen charge, so a target names the solved charges `Γ̄^cut` of the
cut pricing, and `γ_{Γ̄^tgt}(p) = γ(p) + Σ_{S∈C(R)} c_p(S)·Γ̄^tgt(S)` reads the in-component references only. The
check, the fibre and `member()` are the same at that arm; the member is priced at the frozen charge (nothing
re-solved) and is a cut pricing. So is `member(base)`: VI.31(f) holds at the cut arm by (C)
(`PricedGrammars.Book.ChapterVI.countConditions_solvedCharge_targets` with `cut = true`): `Γ̄^cut = Γ̄^tgt` exactly
when the cut law's uses on `G` meet the |V| equalities with `γ_{Γ̄^tgt}` read on `G_cut`
(`PricedGrammars.Skeleton.cutIf_chargedLfp_eq_iff_sum_drawnUses_eq_zero`,
`PricedGrammars.Skeleton.cutIf_setOf_meetsCountConditions_eq_of_targets`), and `count_conditions` answers them at its
cut arm, read back through the chart of `G_cut` at the frozen charge.

## Scope
The equality case of the check (a rule whose `γ_{Γ̄^tgt}(p)` all agree) is read to a relative `EQUAL`. `member(base)`
is found by `count_conditions` (floating point, its Scope). A frozen charge with a value below the smallest double (a
large grammar's Diversity charge) is refused: the check is read in floats. """

from __future__ import annotations

from dataclasses import dataclass, replace
from typing import Any

import numpy as np
from scipy.optimize import brentq

from ..charge import UnitCharge, resolve
from ..chart import per_rule, shares_array
from ..errors import InvalidArgument, Refused, SolveFailed, UnknownName
from ..grammar import Grammar
from ..measure import common
from ..priced import price, priced_of, pricing_of
from ..systems import productions_by_rule
from .closest import count_conditions
from .expect import Expect

EQUAL = 1e-12
ON_SLICE = 1e-8  # a share row or a solved member this close (relatively) lies on the slice; tighter than systems.MATCH


@dataclass(frozen=True)
class RuleSlice:
    """One rule's part of a target: its target `Γ̄^tgt(R)`, the `γ_{Γ̄^tgt}(p)` of its productions, the interval.

    The attainable share rows are `{m > 0 : Σ m_p = n_R, Σ m_p / γ_{Γ̄^tgt}(p) = n_R / Γ̄^tgt(R)}`; nonempty
    exactly when `attainable`.
    """

    rule: str
    target: float
    through: tuple[float, ...]
    low: float
    high: float
    attainable: bool

    def contains(self, row: Any) -> bool:
        """Whether a share row lies on the slice (to a relative `ON_SLICE`)."""
        m = np.asarray(row, dtype=float)
        if np.any(np.isnan(m)):
            raise InvalidArgument(f"the share row of rule {self.rule!r} holds a NaN: {row!r}")
        n = len(self.through)
        if m.shape != (n,) or np.any(m <= 0) or abs(m.sum() - n) > ON_SLICE * n:
            return False
        return abs(float(m @ (1 / np.array(self.through))) - n / self.target) <= ON_SLICE * n / self.target

    def least_entropy_row(self) -> np.ndarray:
        """The share row on the slice of least relative entropy to equal shares (see the module)."""
        if not self.attainable:
            raise Refused(self.refusal())
        u = 1 / np.array(self.through)
        n = len(u)
        if self.high - self.low <= EQUAL * self.high:
            return np.ones(n)
        scale = 1 / (u.max() - u.min())

        def row(theta: float) -> np.ndarray:
            z = np.exp(theta * scale * (u - u.max()))
            return n * z / z.sum()

        def gap(theta: float) -> float:
            return float(row(theta) @ u) / n - 1 / self.target

        lo, hi = -1.0, 1.0
        while gap(lo) > 0:
            lo *= 2
        while gap(hi) < 0:
            hi *= 2
        m = row(brentq(gap, lo, hi, xtol=1e-14, rtol=4 * np.finfo(float).eps, maxiter=500))
        if not np.all(m > 0):
            raise Refused(f"a share of rule {self.rule!r} underflows to zero in floating point")
        return m

    def refusal(self) -> str:
        """The sentence that says why this rule's target is not attainable, with the numbers."""
        if self.high - self.low <= EQUAL * self.high:
            return (f"rule {self.rule!r}: every production carries {self.low:.12g} at the target, "
                    f"so its solved charge must be that, not {self.target:.12g}")
        return (f"rule {self.rule!r}: the target {self.target:.12g} is not strictly between "
                f"{self.low:.12g} and {self.high:.12g}, the least and largest production charge "
                f"at the target")


@dataclass(frozen=True, eq=False)
class ChargeTargets:
    """The attainable share vectors of a solved-charge target: one `RuleSlice` per rule (VI.29).

    `attainable` says whether every rule passes; `failing` names the rules that do not. `member()`
    and `member(base)` return a priced grammar from the set; `contains(shares)` tests a share vector.
    """

    grammar: Any
    family: Any
    charge: np.ndarray
    slices: tuple[RuleSlice, ...]
    resolved: Any = None  # the charge in force (`charge.Resolved`); `cut` for a cut pricing's frozen charge

    @property
    def cut(self) -> bool:
        """Whether the target names the solved charges `Γ̄^cut` of a cut pricing (VI.29 at `cut = true`)."""
        return bool(getattr(self.resolved, "cut", False))

    @property
    def attainable(self) -> bool:
        """Whether every rule's target is attainable."""
        return all(s.attainable for s in self.slices)

    @property
    def failing(self) -> tuple[str, ...]:
        """The rules whose target is not attainable."""
        return tuple(s.rule for s in self.slices if not s.attainable)

    def __getitem__(self, rule: str) -> RuleSlice:
        for s in self.slices:
            if s.rule == rule:
                return s
        raise UnknownName(rule, self.grammar.rules, "rule")

    def contains(self, shares: Any) -> bool:
        """Whether a share vector prices to the target (`{rule: [m…]}`, `{(rule, i): m}` or an array)."""
        m = shares_array(self.grammar, shares)
        rows = productions_by_rule(self.grammar)
        return all(s.contains(m[rows[k]]) for k, s in enumerate(self.slices))

    def member(self, base: Any = None) -> Any:
        """A priced grammar whose solved charges are the target; refused naming a failing rule.

        Without `base`: in each rule the share row of least relative entropy to equal shares on the
        slice. With a `base` on this grammar (a priced grammar, a record that carries one, or the grammar for its
        unit base): the member closest to it in derivation
        divergence (VI.31(f)), returned as `count_conditions` returns it (`.priced` is the member); at
        a cut pricing the member is a cut pricing at the frozen charge (VI.31(f)'s cut arm).
        """
        failing = [s for s in self.slices if not s.attainable]
        if failing:
            raise Refused("the target is not attainable: " + "; ".join(s.refusal() for s in failing))
        if base is not None:
            return self._closest(base)
        m = np.zeros(len(self.grammar.productions))
        for positions, s in zip(productions_by_rule(self.grammar), self.slices):
            m[positions] = s.least_entropy_row()
        # at a cut pricing the frozen charge itself (nothing re-solved); else the family or the values
        spec = self.resolved if self.cut else (self.family if self.family is not None else self.charge)
        target = np.array([s.target for s in self.slices])
        priced = price(self.grammar, spec, m, warm_start=target)
        _check_reached(priced, target)
        return priced

    def _closest(self, base: Any) -> Any:
        base = priced_of(base)
        g = base if isinstance(base, Grammar) else pricing_of(base, "member(base)").grammar
        if common.skeleton(g) != common.skeleton(self.grammar):
            raise InvalidArgument("the base is a pricing of another skeleton than the target's grammar: the member closest "
                                  "to it is read on one skeleton (VI.31(f))")
        conditions = []
        for s in self.slices:
            coefficients = {(s.rule, i): 0.0 if abs(through - s.target) <= EQUAL * s.target else through - s.target
                            for i, through in enumerate(s.through)}
            conditions.append(Expect(coefficients) == 0)
        # at a cut pricing the frozen charge itself: the answer is read back through the chart of G_cut
        spec = self.resolved if self.cut else (self.family if self.family is not None else self.charge)
        answer = count_conditions(base, conditions, charge=spec)
        _check_reached(answer.priced, np.array([s.target for s in self.slices]))
        return answer

    def __str__(self) -> str:
        head = ("rule", "target Γ̄^tgt", "interval (least γ_{Γ̄^tgt}, largest γ_{Γ̄^tgt})", "attainable")
        rows = [(s.rule, f"{s.target:.6g}", f"({s.low:.6g}, {s.high:.6g})",
                 "yes" if s.attainable else "no") for s in self.slices]
        widths = [max(len(r[k]) for r in rows + [head]) for k in range(4)]
        return "\n".join("  ".join(c.ljust(w) for c, w in zip(r, widths)).rstrip()
                         for r in [head] + rows)


def solved_charge_targets(grammar: Any, targets: Any, charge: Any = None) -> ChargeTargets:
    """The per-rule interval check of a solved-charge target (G82, VI.29); no solve.

    `targets` is `{rule: Γ̄^tgt(R)}` naming every rule, or an array over rules. `charge` defaults to the step charge;
    `scfg.UnitCharge()` makes the targets expected sizes. At a component-supplied charge (a cut pricing) the targets
    are the solved charges `Γ̄^cut` of the cut pricing and `γ_{Γ̄^tgt}` reads the in-component references (VI.29 at
    its cut arm,
    `PricedGrammars.Book.ChapterVI.cutIf_chargedLfp_eq_iff_sum_div_prodChargeFun_eq`–`PricedGrammars.Book.ChapterVI.exists_safe_chargedLfp_eq_of_passesIntervalCheck`
    with `cut = true`). """
    resolved = resolve(charge, grammar)
    resolved = replace(resolved, values=np.array(resolved.values, dtype=float))  # a copy: the target keeps it
    family, gamma = resolved.family, resolved.values
    if resolved.cut and not np.all(gamma > 0):
        raise Refused("a solved-charge target at this cut pricing: its frozen charge has values below the "
                      "smallest double, and the interval check is read in floats")
    target = per_rule(grammar, targets, "targets")
    prod_solved_charge = gamma + grammar.references(resolved.cut) @ target
    slices = []
    for k, (name, positions) in enumerate(zip(grammar.rules, productions_by_rule(grammar))):
        row = prod_solved_charge[positions]
        low, high = float(row.min()), float(row.max())
        if high - low <= EQUAL * high:
            ok = abs(target[k] - low) <= EQUAL * high
        else:
            ok = low < target[k] < high
        slices.append(RuleSlice(name, float(target[k]), tuple(row.tolist()), low, high, bool(ok)))
    return ChargeTargets(grammar, family, gamma, tuple(slices), resolved)


def expected_size_target(grammar: Any, sizes: Any, charge: Any = None) -> Any:
    """The pricing whose expected size from every rule is `sizes`, read back at the charge in force (VI.29(c)).

    A target of expected sizes is the target of solved charges at the unit charge (`γ ≡ 1`: the
    solved charge is the expected size). The least-entropy member of that target is
    found at the unit charge, and its law's shares are then read off by the chart at `charge` (default
    the step charge): the result is a pricing at `charge` whose output law has the target sizes. Refused,
    naming the rule and its interval, when a size is unattainable (VI.29(b)).
    """
    unit = solved_charge_targets(grammar, sizes, UnitCharge()).member()
    return grammar.import_probabilities(unit.probabilities.array, charge)


def _check_reached(priced: Any, target: np.ndarray) -> None:
    miss = float(np.max(np.abs(priced.solved_charge.array - target) / target))
    if miss > ON_SLICE:
        raise SolveFailed(f"the member's solved charges miss the target by {miss:.3g}, relatively")
