"""The three size tables of a law: the counting sequence, the size law and the collision size strata, per rule.

`SizeTables` holds, to one horizon, `ln |Der_n(R)|` (order 0), `ln p^R_n` (order 1) and `ln S^R_n(2)`
(order 2) with their tails beyond the horizon (`Tail`) and `ln Y_2`, the collision probability (the least
fixed point of the powered system, II.11(a)); `cross` is the table of two laws on one skeleton.

## Implements
II.47 (the size tables at orders 0 and 1), the order-two size strata and `Y_2` that V.31 reads; V.D19's
heavy mass `P^≥_n(θ)` (`heavy_mass`, the clause V.24(h) reads; V.36's heavy witness).

## Scope
The counting sequence is held as floats in logs (`count` gives exact integers on demand, for small grammars and
tests); `mass`, `mass2` underflow to zero below `1e-308`, their log forms do not.
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from typing import Any

import numpy as np

from .. import linear
from ..dial import component_radius
from ..errors import InvalidArgument, Refused, SolveFailed, Undecided
from ..grammar import Grammar
from .size_strata import SizeStrata
from .sums import log_least_fixed_point
from .tail import PLAIN_ROUNDING, Tail


def _logs(P: np.ndarray) -> np.ndarray:
    with np.errstate(divide="ignore"):
        return np.log(P)


def _finishes(grammar: Grammar, P: np.ndarray) -> None:
    """Refuse a supercritical law: a cyclic component whose mean matrix has spectral radius above one, with a
    checked vector (`linear.below_one`). Within rounding of one the law is read as critical."""
    parts = [np.array(c.rules, dtype=np.int64) for c in grammar.condensation if c.cyclic]
    M = linear.mean_matrix(grammar, P, sparse=True)
    for part, block in zip(parts, linear.diagonal_blocks(M, parts)):
        try:
            below = linear.below_one(block)
        except Undecided:
            continue
        if not below:
            radius = component_radius(block)
            raise Refused(f"the law is supercritical (spectral radius {radius:.12g} on the component of rule "
                          f"{grammar.rules[part[0]]!r}): its derivations finish with probability below one, and the size "
                          "tables read a law that finishes. Read its law conditioned on finishing: the rows of "
                          "scfg.recast(grammar, law)", radius)


@dataclass(eq=False)
class SizeTables:
    """The counting sequence, the size law and the collision size strata of a base, per rule, to one horizon.

    `log_count(R)[n] = ln |Der_n(R)|`, `log_mass(R)[n] = ln p^R_n`, `log_mass2(R)[n] = ln S^R_n(2)` (the
    float views `mass`, `mass2` are their exponentials); `log_mass_tail(R, n) = ln P_R(|τ| ≥ n)` and
    `log_mass2_tail(R, n) = ln Σ_{m≥n} S^R_m(2)` are tabulated sums plus the remainders (`Tail`:
    upper bounds by default, best estimates with `outward=False`); `log_collision_probability` is
    `ln Y_2`, the log collision probability, the least fixed point of the powered system (II.11(a)),
    `collision_probability` its exponential.
    """

    grammar: Grammar
    probabilities: np.ndarray
    counts: SizeStrata
    masses: SizeStrata
    masses2: SizeStrata
    log_collision_probability: np.ndarray
    mass_remainder: Tail
    mass2_remainder: Tail

    @classmethod
    def of(cls, priced: Any, horizon: int = 0) -> "SizeTables":
        """The tables of a priced grammar's law (`priced.probabilities` is the pricing output), or of the law of a
        record that carries one."""
        from ..priced import pricing_of  # the same rank as this module: imported here

        priced = pricing_of(priced, "SizeTables.of")
        g = priced.grammar
        log = getattr(priced.probabilities, "log", None)  # the pricing's own logarithms, when kept
        P = np.asarray(priced.probabilities.array, dtype=float)
        return cls._of_logs(g, P, horizon, _logs(P) if log is None else np.asarray(log))  # a priced law is subcritical

    @classmethod
    def of_law(cls, grammar: Grammar, P: np.ndarray, horizon: int = 0, log_P: np.ndarray | None = None) -> "SizeTables":
        """The tables of a proper, strictly positive law `P` on `grammar` that finishes from every rule (`q = 1`: a
        subcritical or a CRITICAL law; the critical size law is read here too). The mass tail's remainder takes
        `Σ_n p^R_n = 1`, so a supercritical law (`q_R < 1`), whose sizes sum to `q_R`, is refused (`Refused`): read
        its law conditioned on finishing, `scfg.recast`'s rows. A row that does not sum to one, or a value not
        positive, is refused too (`InvalidArgument`). `log_P`, when given, carries the digits of entries below the
        smallest double."""
        P = np.array(P, dtype=float)
        n_rules = len(grammar.rules)
        if P.shape != (len(grammar.productions),) or not np.all(np.isfinite(P) & (P >= 0)):
            raise InvalidArgument("a law is one non-negative finite value per production")
        log_P = _logs(P) if log_P is None else np.array(log_P, dtype=float)
        if log_P.shape != P.shape or not np.all(np.isfinite(log_P)):
            raise InvalidArgument("the size tables read a strictly positive law: every production has a positive "
                                  "probability (a masked law is read on the grammar without its zero productions)")
        sums = np.bincount(grammar.prod_rule, P, minlength=n_rules)
        wrong = np.flatnonzero(np.abs(sums - 1.0) > 1e-9)
        if wrong.size:
            raise InvalidArgument(f"the size tables read a proper law: the row of rule {grammar.rules[wrong[0]]!r} sums "
                                  f"to {sums[wrong[0]]:.12g}, not one")
        _finishes(grammar, P)
        return cls._of_logs(grammar, P, horizon, log_P)

    @classmethod
    def _of_logs(cls, grammar: Grammar, P: np.ndarray, horizon: int, log_P: np.ndarray) -> "SizeTables":
        """The tables of a law known to finish from every rule."""
        Y2 = log_least_fixed_point(grammar, 2 * log_P)
        if Y2 is None:
            raise SolveFailed("the collision probability has no finite solution: the law is not subcritical")
        masses = SizeStrata(grammar, P, exact=False, horizon=horizon, log_coefficient=log_P)
        masses2 = SizeStrata(grammar, P**2, exact=False, horizon=horizon, log_coefficient=2 * log_P)
        return cls(
            grammar=grammar,
            probabilities=P,
            counts=SizeStrata(grammar, [1.0] * len(P), exact=False, horizon=horizon),
            masses=masses,
            masses2=masses2,
            log_collision_probability=Y2,
            mass_remainder=Tail(masses, np.zeros(len(grammar.rules))),  # a proper law: Σ_n p^R_n = 1
            mass2_remainder=Tail(masses2, Y2),
        )

    @property
    def collision_probability(self) -> np.ndarray:
        """`Y_2` per rule, the probability that two independent draws agree: `exp(log_collision_probability)`."""
        with np.errstate(over="ignore"):
            return np.exp(self.log_collision_probability)

    @property
    def horizon(self) -> int:
        """The largest size tabulated."""
        return self.masses.horizon

    def extend(self, horizon: int) -> None:
        """Tabulate every size up to `horizon`."""
        for s in (self.counts, self.masses, self.masses2):
            s.extend(horizon)

    def log_count(self, rule: str) -> np.ndarray:
        """`ln |Der_n(R)|` (`-inf` where no derivation has size `n`)."""
        return self.counts.table(rule)

    def count(self, rule: str) -> np.ndarray:
        """`|Der_n(R)|` as exact integers to the current horizon (computed on demand, production by
        production: for small grammars and tests; the sweep reads `log_count`)."""
        exact = SizeStrata(self.grammar, [1] * len(self.probabilities), exact=True, horizon=self.horizon)
        return exact.table(rule)

    def log_mass(self, rule: str) -> np.ndarray:
        """`ln p^R_n` for `n = 0, …, H`: the log size law of a rule."""
        return self.masses.table(rule)

    def log_mass2(self, rule: str) -> np.ndarray:
        """`ln S^R_n(2)` for `n = 0, …, H`: the logs of the summed squared probabilities of the derivations of size
        `n`."""
        return self.masses2.table(rule)

    def mass(self, rule: str) -> np.ndarray:
        """`p^R_n` for `n = 0, …, H`: the size law of a rule."""
        return np.exp(self.log_mass(rule))

    def mass2(self, rule: str) -> np.ndarray:
        """`S^R_n(2)` for `n = 0, …, H`: the summed squared probabilities of the derivations of size `n`."""
        return np.exp(self.log_mass2(rule))

    def log_mass_tail(self, rule: str, n: int, outward: bool = True) -> float:
        """`ln P_R(|τ| ≥ n)`: `ln(Σ_{m=n}^{H} p^R_m + remainder)`; an upper bound when `outward`, else the
        best estimate (accurate to `1e-9` from `n` after `resolve_tails(n)`)."""
        return self.mass_remainder.log_beyond(rule, n, outward)

    def log_mass2_tail(self, rule: str, n: int, outward: bool = True) -> float:
        """`ln Σ_{m ≥ n} S^R_m(2)`: the tabulated sum plus the remainder (an upper bound when `outward`)."""
        return self.mass2_remainder.log_beyond(rule, n, outward)

    def log_mass_tails(self, n: int, outward: bool = True) -> np.ndarray:
        """`ln P_R(|τ| ≥ n)` for every rule at once (grammar order)."""
        return self.mass_remainder.log_beyonds(n, outward)

    def mass_tail(self, rule: str, n: int) -> float:
        """`P_R(|τ| ≥ n)`: `exp(log_mass_tail(rule, n))`."""
        return math.exp(self.log_mass_tail(rule, n))

    def mass2_tail(self, rule: str, n: int) -> float:
        """`Σ_{m ≥ n} S^R_m(2)`: `exp(log_mass2_tail(rule, n))`."""
        return math.exp(self.log_mass2_tail(rule, n))

    def log_remainders(self) -> tuple[float, float]:
        """The log remainder bounds beyond the horizon from the start, at orders 1 and 2."""
        s = self.grammar.start_index
        return float(self.mass_remainder.log_remainders()[s]), float(self.mass2_remainder.log_remainders()[s])

    def remainders(self) -> tuple[float, float]:
        """The remainder bounds beyond the horizon from the start, at orders 1 and 2."""
        r1, r2 = self.log_remainders()
        return math.exp(r1), math.exp(r2)

    def resolve_tails(self, from_n: int, relative: float = 1e-6, absolute: float = 1e-12,
                      max_extra: int = 20_000) -> None:
        """Grow the horizon until the plain tail `log_mass_tail(R, from_n, outward=False)` is accurate
        enough for the class masses: to `relative` at the start rule (the stage law's saturated class
        reads it), and at every other rule to `relative` or to `absolute`. That is enough for the draw: where the
        start's tail is read off the difference it is far above `absolute`, and where it is read off the tilt so are
        the others, whose remainders at the same tilt are part of its own. So a rule whose saturated class is
        less well known is reached saturated with a probability of at most the start's error. Accurate
        means: the plain form's rounding, `PLAIN_ROUNDING` of the total, is at most `relative` times
        the tail from `from_n` (the difference form is a sum of positives plus one difference from
        the total, so this is its whole error), or the tilt remainder beyond `H` is at most that
        (tails too small for the difference, where the tilt is strong, as on `S → a S | b`), or at most
        `absolute` (other rules); a rule of bounded size is exact once the horizon passes it. A
        class mass to `1e-6` relative perturbs the stage law by that much in that class, below
        anything the sweep reads. Usually no growth at all; bounded by `max_extra` sizes beyond
        `from_n`."""
        self.extend(from_n)
        tail = self.mass_remainder
        if tail.longest is not None and tail.longest.max() <= from_n + max_extra:  # the tables end where the derivations end
            self.extend(max(from_n, int(tail.longest.max())))
            return
        log_rel, log_abs = math.log(relative), math.log(absolute)
        others = np.ones(len(self.grammar.rules), dtype=bool)
        others[self.grammar.start_index] = False
        if not others.any() or math.log(PLAIN_ROUNDING) + float(np.max(tail.log_total[others])) <= log_abs:
            others_done = others  # the plain form's whole error is already within `absolute` there
        else:
            others_done = np.zeros_like(others)
        while True:
            log_beyond = tail.log_beyonds(from_n, outward=False)
            accurate = math.log(PLAIN_ROUNDING) + tail.log_total <= log_rel + log_beyond
            accurate |= tail.bounded <= self.horizon  # every derivation of the rule is tabulated
            accurate |= others_done
            tilt = tail.log_tilt()
            if tilt is not None:
                accurate |= tilt <= log_rel + self.masses.log_sums(from_n, self.horizon + 1)
            if np.all(accurate) or self.horizon >= from_n + max_extra or tilt is None:
                return
            self.extend(max(self.horizon + 8, int(1.5 * self.horizon)))

    @property
    def log_probabilities(self) -> np.ndarray:
        """`ln P(p|R)` per production, the law the tables are of (with the digits below a double)."""
        return self.masses.log_coefficient

    def heavy_mass(self, n: int, theta: float, rule: str | None = None, slack: float = 1e-9) -> float:
        """The heavy mass `P^≥_n(θ)` (V.D19): the mass the within-size law `P(· | n)` from `rule` (the
        start by default) puts on the derivations `τ` of size `n` with `P(τ | n) ≥ θ` — the clause V.24(h)
        reads (`hheavy`) and V.36 bounds below at the tie (V.36, witness: the heavy mass). Zero at an
        unattainable size.

        At most `1/θ` derivations are heavy, and they are found without enumerating the size: a
        branch-and-bound walk expands one pending node at a time, choosing its production and the sizes of
        its children, and keeps a partial derivation only while its mass times the heaviest completion of
        every pending node reaches `θ p_n` (the heaviest derivation of each rule and size is the min-plus
        table of the size strata, `SizeStrata(minplus=True)`, at the cost `−ln P`, and is attained, so every kept
        branch ends in a heavy derivation). A float reading: `P(τ | n) ≥ θ` is compared in logs with the
        relative `slack` in favour of the derivation, so a derivation whose share is `θ` exactly (V.36's
        `A` at `θ = π_A`) is counted."""
        if not 0 < theta <= 1:
            raise InvalidArgument("the heavy-mass threshold θ lies in (0, 1]")
        if not slack >= 0:
            raise InvalidArgument(f"slack is a relative tolerance of at least 0, got {slack!r}")
        from ..sample import whole_number  # above this module: imported here

        n = whole_number(n, "a size")
        rule = self.grammar.start if rule is None else self.grammar.rules[self.grammar.rule_index(rule)]
        self.extend(n)
        log_pn = float(self.log_mass(rule)[n]) if n >= 1 else -math.inf
        if log_pn == -math.inf:
            return 0.0
        heavy = _heavy_log_masses(self, rule, n, math.log(theta) + log_pn - slack)
        if not heavy:
            return 0.0
        return float(min(1.0, sum(math.exp(lm - log_pn) for lm in heavy)))

    def cross(self, other_P: np.ndarray, horizon: int | None = None) -> SizeStrata:
        """`ln Σ_{|τ|=n} P(τ) P'(τ)` per rule for another law `P'` on the same skeleton (V.31(a))."""
        return SizeStrata(
            self.grammar,
            self.probabilities * np.asarray(other_P, dtype=float),
            exact=False,
            log_coefficient=self.log_probabilities + _logs(np.asarray(other_P, dtype=float)),  # no product below a double
            horizon=self.horizon if horizon is None else horizon,
        )


def _heavy_log_masses(tables: SizeTables, rule: str, n: int, log_threshold: float) -> list[float]:
    """`ln P(τ)` of every derivation of `rule` of size `n` with `ln P(τ) ≥ log_threshold`, by branch and
    bound on the heaviest completions (`SizeTables.heavy_mass`). The pending nodes are a linked list
    `((rule, size), rest)`, so a step copies nothing; the walk is a stack, so no recursion depth."""
    g = tables.grammar
    log_P = tables.log_probabilities
    cost = getattr(tables, "_heaviest", None)
    if cost is None or cost.horizon < n:
        cost = SizeStrata(g, np.exp(log_P), exact=False, horizon=n, log_coefficient=-log_P, minplus=True)
        tables._heaviest = cost
    best = -cost.tables  # best[R, k]: ln of the heaviest derivation of R of size k (-inf: none)
    kids = [[g.rule_positions[s] for s in p.refs] for p in g.productions]
    by_rule: list[list[int]] = [[] for _ in g.rules]
    for i, r in enumerate(g.prod_rule):
        by_rule[int(r)].append(i)
    start = g.rule_positions[rule]
    found: list[float] = []
    # a state: (ln mass so far, ln of the heaviest completion of the pending nodes, pending list)
    stack = [(0.0, float(best[start, n]), ((start, n), None))]
    while stack:
        acc, rest_best, pending = stack.pop()
        if pending is None:
            found.append(acc)
            continue
        (R, k), tail = pending
        tail_best = rest_best - float(best[R, k])
        for p in by_rule[R]:
            lp = float(log_P[p])
            ch = kids[p]
            if not ch:
                if k == 1 and acc + lp + tail_best >= log_threshold:
                    stack.append((acc + lp, tail_best, tail))
                continue
            if k - 1 < len(ch):
                continue
            # choose the children's sizes one by one, bounded by the heaviest completion of the rest
            choices = [(0, k - 1, 0.0, tail)]
            while choices:
                j, left, chosen_best, pend = choices.pop()
                child = ch[j]
                if j == len(ch) - 1:
                    b = float(best[child, left]) if left <= n else -math.inf
                    total = chosen_best + b
                    if b > -math.inf and acc + lp + total + tail_best >= log_threshold:
                        # the last child goes in front of the ones chosen before it, which were pushed onto
                        # `pend` in order; the order the pending nodes are expanded in changes no derivation found
                        stack.append((acc + lp, total + tail_best, ((child, left), pend)))
                    continue
                after = cost.suffix(p, j + 1)
                for a in range(1, left - (len(ch) - 1 - j) + 1):
                    b = float(best[child, a])
                    if b == -math.inf:
                        continue
                    bound = acc + lp + chosen_best + b - float(after[left - a]) + tail_best
                    if bound >= log_threshold:
                        choices.append((j + 1, left - a, chosen_best + b, ((child, a), pend)))
    return found
