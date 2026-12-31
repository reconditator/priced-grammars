"""Bases: the `Base` interface, the named bases, and how to choose one.

A *base* is the priced grammar whose law the sweep starts from and fades size by size (V.D11);
the probability order and `count_conditions` read one too. A `Base` is a recipe, not a value:
`build(grammar, charge)` prices the grammar afresh, so a base handed across a structure change is
recomputed on the new skeleton. Every recipe names its law and installs the share
vector the chart reads off it at the charge in force (I.D12, I.21): no row is edited.

The book names no default base (V.D11): a bare grammar gets the UNIT
BASE here, an implementation choice. Pick another by name (`Sweep(g, base=FlatBase())`,
`Sweep(g, base=DiversityBase())`) or pass a pricing (`Sweep(g.import_probabilities(rows))`): the
sweep takes every base the same way, with nothing to choose about charges. Its stage law reads only
the base's law, and is drawn at the base's own charge lifted by copying onto the counter skeleton's
classes — a cut base's frozen charge included; its door share vector is a theorem (V.30(c)), never
installed (PricedGrammars.Book.ChapterV.counterSkeleton_admissible_install, PricedGrammars.Book.ChapterV.counterLaw_safe_existsUnique_chart; `sweep/topdown.py`).

## Choosing a base

Numbers measured on the four ANTLR grammars of `grammars/real/` (C 276 rules, Java 344, Python 3.14
418, PL/SQL 5,208), budget `δ = 0.01`, one core, 2026-10-06 (the evidence for the unit base as the
default). *Coverage* is the
share of the grammar's rules that the first `N` draws of the sweep use at least once.

**`UnitBase()` — the default.** Equal shares at the unit charge: at every rule each production
contributes equally to the expected size (I.D18, the size-balanced pricing). It writes short,
ordinary programs with a long tail — most mass on the shortest program (C 91 %, Python 96 %, PL/SQL
81 %; Java's median is 6 nodes) and 99 % within 16–27 nodes — and the sweep turns that into steady
coverage: C 79 % / 95 % of the rules at 10³ / 10⁴ draws, Java 32 / 58 %, Python 82 / 95 %, PL/SQL
30 / 59 %. Fast: built in 0.1–2.4 s, stages of 2–45 s, 0.4–2 ms a draw, 10⁴ draws in 44–145 s. Its
within-size law is in general not uniform, so the sweep holds the collision bound against the
budget by default (met with a margin, G67; `Sweep(..., measure=)` names the measure). Guarantees:
G24, G25, G63–G67 (every base); G79's linear clause on V.24(c)'s grammar (a one-way cyclic
component outweighing one with choices: the largest expected size among the stage laws used up to a
checkpoint grows linearly in the count),
and G79's logarithmic clause wherever its order-one gap is positive — at every grammar on which no
reachable rigid component turns at the top rate (V.24(e), (k); `scfg.sweep.order_one_gap`). Choose it unless
you have a reason not to.

**`FlatBase(x=None)`.** Every derivation of a size equally likely: the flat law at `x` (the
classical Boltzmann sampler), by default at `x_U`, where its expected size is the unit base's
(I.D18, I.29, I.30(b)). Its own facts are G68; G79's logarithmic clause (frontier and expected size
`O(ln N)` on a non-rigid cyclic reach) is stated at it (V.24(b), (g)); and being uniform within
every size, the sweep reads it on the exact route by default (staleness and repeats exact). On real
grammars it is poor. On C and Java `x_U` lies within a relative `≈ 2e-20` of the singular point, beyond double precision, and
`FlatBase()` is REFUSED there (`Unrepresentable`, with the largest certified parameter and its expected
size: 2.0004 on C and 4.08 on Java against the unit base's 2.82 and 8.25); `FlatBase(x)` at that
parameter builds the flat law there, by name. On Python and PL/SQL it puts 99.96 % / 99.05 % of its
mass on the shortest program and carries the mean by rare giants of 10⁴–10⁵ nodes; its spectral
radius is 0.996–0.9992. Swept (2026-10-08, the C and Java runs at the parameter just named), it
covers 21 % of Java's rules and 3 % of PL/SQL's at 10⁴ draws, while C and Python did not reach 10³
draws in 30 minutes (28 % at 220 draws, 38 % at 943), one draw taking up to minutes. The stall guard
predicts this: `stall_guard(base)` reads V.24(l)'s floor on the stage laws' expected size,
`(1 − (δ + c)/(1 − 1/e)) · m_P(L_c)` with `L_c` the largest size holding at most `c·N` smaller
derivations and `m_P(L_c)` the base's expected size beyond it (V.24(b), (l)), and `FlatBase.build`
issues a `StallWarning` when `floor/L_c > 100` at `N = 10⁴`, `δ = 0.01`: C (at that parameter)
8.0·10⁴ and Python 1.9·10³ warn; Java (at that parameter) 0.54, PL/SQL 9.6 and the small grammars at
most 0.9 do not. Built in 1.2–8.9 s. Choose it for uniform-within-size
studies, for exact repeat accounting, or to work where G68 and G79's logarithmic clause speak.

**`DiversityBase()`.** Equal shares at the Diversity charge (IV.D5): Chapter 6's reference instance,
which charges a production the reciprocal of the variety it commits to below its component. Its
charge is solved once per skeleton on the cut skeleton and frozen, the base is drawn on the full
grammar (a cut base, V.D11), and a structure change re-bases it on the new skeleton (IV.20(a)). Its
law is uniform on the derivations from every rule acyclic below and exit-balanced at every depth
(IV.17(d)): it gives each production mass in proportion to the variety beneath it, so it draws LARGE,
highly varied programs — expected size C 422, Java 49, Python 2,209, PL/SQL 59,499 nodes (medians
323, 37, 1,603, about 50,000); entropy C 143, Java 43 nats. The base alone meets the budget on C,
Python and PL/SQL at every count measured (strength 0, frontier 1), so stages are nearly free and the
time is in drawing: 3–15 ms a draw on Java, 10–140 ms on C and Python, 2–5 s on PL/SQL. Rules used at
10³ / 10⁴ draws: C 61 / 74 %, Java 11 / 21 %, Python 45 / 47 %; PL/SQL 20 % at 524 draws (30 min).
Rules on low-variety branches are seldom reached, so its coverage trails the unit base's. Built in
0.06–3.0 s. Swept with `Sweep(g, base=DiversityBase())`, drawn top-down like every base: the stages
through count 1,000 take 0.1–2 s on C, Java and Python and 20 s on PL/SQL (Java's frontier 39–45,
the others' 1). Guarantees: G54 (IV.17, IV.19, IV.20), G24, G25, G63–G67, and G79's linear clause on the
grammar it states. Choose it for big, varied inputs that exercise the grammar's breadth at once
(stress, fuzzing large inputs), not for coverage of every rule.

**Your own law.** `Grammar.import_probabilities(rows)` (IMPORT, I.27; G51) reads the share vector
off it by the chart; pass the `PricedGrammar` it returns as the base (`Sweep(priced)`).
No recipe here takes probabilities. Every base guarantee (G24, G25, G63–G67) holds at it.

## Implements
V.D11 (the base; the named bases), I.D18 and I.30(b) (the unit base, the flat base at `x_U`), IV.D5 and IV.17 (the
Diversity base), ARCHITECTURE §4a `Base`; the unit base as the default base is an
implementation choice.

## Scope
At a component-supplied charge (`ComponentCharge`) a recipe builds a *cut base* (V.D11): the
family's charge is solved once and frozen (`ComponentCharge.resolve`), and the recipe's law is read
through the chart of the cut skeleton at it (I.22); the base's law is the cut law of that cut
pricing (II.D13). The sweep reads that cut law and copies the frozen charge onto the counter
classes; it never re-bases the family on the counter skeleton. The numbers above are measurements of
this implementation, not claims of the book. The stall guard (`stall_guard`) reads the
quantity of V.24(b) and (l): the floor `(1 − (δ + c)/(1 − 1/e)) · m_P(L_c)` on the expected size of
every stage law at a count `≥ N`, proved beyond the stage's frontier at every base and repeat measure
((l7), `PricedGrammars.Book.ChapterV.ratioCap_stageLaws_frontier_floor`) and below it under a rising size factor ((l6), `PricedGrammars.Book.ChapterV.stageLaws_lawMeanSize_ge_of_monotone`, with
`PricedGrammars.Book.ChapterV.ratioCap_stageLaws_tail_mass_floor`); its numbers are float readings, the converse (a small floor rules out a stall)
fails (V.24(l)), and the warning's threshold is fitted on four real outcomes, not derived.
"""

from __future__ import annotations

import abc
import dataclasses
import math
import numbers
import warnings
from dataclasses import dataclass
from typing import Any

import numpy as np

from . import flat, linear, priced
from .charge import Resolved, UnitCharge, family_of, resolve, same_family
from .counting.size_strata import SizeStrata
from .errors import InvalidArgument, StallWarning, WrongType
from .families.diversity import DiversityCharge
from .grammar import Grammar
from .priced import PricedGrammar, priced_of, pricing_of


class Base(abc.ABC):
    """A recipe for a base: `build(grammar, charge=None) -> PricedGrammar` (ARCHITECTURE §4a)."""

    @abc.abstractmethod
    def default_charge(self) -> Any:
        """The charge the recipe is stated at (`None` is the step charge)."""

    @abc.abstractmethod
    def law(self, grammar: Grammar) -> np.ndarray:
        """The base's rows `P(p|R)` on `grammar`, one value per production: a named law, no edit."""

    def build(self, grammar: Grammar, charge: Any = None) -> PricedGrammar:
        """The grammar priced at the share vector the chart reads off the base's law; the result
        records this recipe as `.base`, so a structure change can recompute it.

        The law is read in logarithms (`log_law`, `priced.log_read_off`), so a row entry below the
        smallest double (a flat-law probability on a grammar whose counting series span hundreds of
        orders) keeps its share: the base covers every derivation, and only the float views of its
        `.shares` and `.probabilities` show such an entry as zero.
        """
        spec = self.default_charge() if charge is None else charge
        gamma = resolve(spec, grammar)
        # at a component family a cut base (V.D11): the frozen charge, the law read through the cut's chart (I.22)
        log_m = priced.log_read_off(grammar, self.log_law(grammar), gamma)
        return dataclasses.replace(priced.price(grammar, gamma, log_shares=log_m), base=self)

    def log_law(self, grammar: Grammar) -> np.ndarray:
        """`ln P(p|R)` of the base's law (the log of `law` unless a recipe has it in better digits)."""
        with np.errstate(divide="ignore"):
            return np.log(self.law(grammar))


@dataclass(frozen=True)
class FlatBase(Base):
    """The flat base: every derivation of a size equally likely — the flat law at `x` (I.D18), at
    `x_U` (the unit base's expected size) when `x` is None, refused (`Unrepresentable`) where the
    floats cannot certify `x_U` (a double-precision limit of this package: the book's flat base
    exists at every productive grammar, I.29(d), I.30(b)); at the unit charge unless another is given. The classical Boltzmann
    sampler, read exactly by the sweep (G68, G79's logarithmic clause). On real grammars nearly all
    its mass sits on the shortest program and rare giants carry the mean; `build` warns
    (`StallWarning`) when the stall guard predicts a stalled sweep. See the module's guide."""

    x: float | None = None

    def default_charge(self) -> Any:
        return UnitCharge()

    def _parameter(self, grammar: Grammar) -> float:
        """`x`, or `x_U` (`flat.unit_parameter`) when it is None."""
        return flat.unit_parameter(grammar) if self.x is None else self.x

    def law(self, grammar: Grammar) -> np.ndarray:
        return flat.flat_rows(grammar, self._parameter(grammar))

    def log_law(self, grammar: Grammar) -> np.ndarray:
        return np.minimum(flat.log_flat_rows(grammar, self._parameter(grammar)), 0.0)  # capped at log one against rounding (a reading)

    def build(self, grammar: Grammar, charge: Any = None) -> PricedGrammar:
        """The flat law named by its constant weight `x` and installed through the chart as a named law
        (`flat.install_flat_law`, `priced.install_named_law`, I.35;
        `PricedGrammars.NamedLaw.flatLaw_door`): the share vector the chart reads off it at the
        charge in force — at a component family the frozen charge on the cut's chart (I.22, V.D11).

        At `x = None` the parameter is `x_U` or the build is refused (`flat.unit_parameter`,
        `Unrepresentable`). The built base is measured by `stall_guard` at `STALL_DRAWS` and `STALL_BUDGET`
        and a `StallWarning` is issued when its `floor / L_c > STALL_THRESHOLD` (the measurement only;
        nothing is changed)."""
        gamma = resolve(self.default_charge() if charge is None else charge, grammar)
        x = self._parameter(grammar)
        installed = flat.install_flat_law(grammar, x, gamma)
        built = dataclasses.replace(priced.price(grammar, gamma, log_shares=installed.log_shares), base=self)
        guard = stall_guard(built, STALL_DRAWS, STALL_BUDGET)
        if guard is not None and guard.ratio > STALL_THRESHOLD:  # NaN (unresolved) never warns
            warnings.warn(f"the flat base at x = {x:.12g} is predicted to stall a sweep: {guard.describe()}",
                          StallWarning, stacklevel=2)
        return built


@dataclass(frozen=True)
class UnitBase(Base):
    """The unit base, the package's default for a bare grammar: equal shares at the unit
    charge (I.D18), each production contributing equally to the expected size. Representative,
    short programs with a long tail, fast to build and to sweep; at another charge, the same law read
    through the chart there. See the module's guide for the measured trade-offs."""

    def default_charge(self) -> Any:
        return UnitCharge()

    def law(self, grammar: Grammar) -> np.ndarray:
        return priced.price(grammar, UnitCharge()).probabilities.array

    def log_law(self, grammar: Grammar) -> np.ndarray:
        return priced.price(grammar, UnitCharge()).probabilities.log


@dataclass(frozen=True)
class DiversityBase(Base):
    """The Diversity base `B_D` (IV.D5, IV.17): equal shares at the Diversity charge.

    The reference instance's base (IV.D5, IV.17): equal shares at the frozen Diversity charge, a cut
    base drawn on the full grammar, recomputed (re-based) on a new skeleton after a structure change.
    Its law spreads mass by the variety below each production: large, highly varied programs
    (expected size C 422, Java 49, Python 2,209, PL/SQL 59,499 nodes; 10–140 ms a draw on C and
    Python, seconds on PL/SQL; rule coverage at 10⁴ draws C 74 %, Java 21 %, Python 47 %). Sweep it
    with `Sweep(g, base=DiversityBase())`. See the module's guide.
    """

    def default_charge(self) -> Any:
        return DiversityCharge()

    def law(self, grammar: Grammar) -> np.ndarray:
        return self._at_own_charge(grammar).probabilities.array

    def log_law(self, grammar: Grammar) -> np.ndarray:
        return self._at_own_charge(grammar).probabilities.log

    def build(self, grammar: Grammar, charge: Any = None) -> PricedGrammar:
        """At its own charge (the default) the base itself: the cut pricing at equal shares, its
        charge solved on this skeleton and frozen (IV.D5, IV.D6). At another charge, the law `P_D`
        read through the chart there (I.21(b); I.22 at a cut)."""
        own = charge is None or (not isinstance(charge, Resolved)
                                 and same_family(family_of(charge), DiversityCharge()))
        if own:
            return dataclasses.replace(self._at_own_charge(grammar), base=self)
        return super().build(grammar, charge)

    @staticmethod
    def _at_own_charge(grammar: Grammar) -> PricedGrammar:
        return priced.price(grammar, DiversityCharge())


def as_priced(source: Any, base: Base | None = None, charge: Any = None) -> PricedGrammar:
    """A `PricedGrammar` as given (or the pricing a record carries, `.priced`), or a `Grammar` built
    at `base` (default `UnitBase()`, the package's choice for a bare grammar)."""
    source = priced_of(source)
    if isinstance(source, PricedGrammar):
        if base is not None:
            raise InvalidArgument("a priced grammar is already a base; give a Grammar with a Base recipe")
        if charge is not None:
            raise InvalidArgument("a priced grammar carries its own charge; give a Grammar with charge=")
        return source
    if base is not None and not isinstance(base, Base):
        raise WrongType(f"base is a recipe such as UnitBase() or FlatBase(), got {base!r}")
    if isinstance(source, Grammar):
        return (UnitBase() if base is None else base).build(source, charge)
    raise WrongType(f"expected a Grammar or a PricedGrammar, got {type(source).__name__}")


# -- the stall guard: V.24(l)'s floor read before a run (V.24(b), (l)) --------------------------------

STALL_DRAWS = 10_000  # the draw count the flat base's guard reads (implementation choice)
STALL_BUDGET = 0.01  # the budget δ the guard reads when none is named: the sweep's default (V.D15)
STALL_THRESHOLD = 100.0  # floor/L_c above this warns (fitted on four real grammars, not derived)
TAIL_RESOLUTION = 1e-12  # a tail mass P(|τ| ≥ L) below this is not resolved by `1 − Σ p_n` in doubles
COUNT_MARGIN = 1e-9  # D_{<L} ≤ cN is read in logarithms and accepted only with this relative margin
ONE_MINUS_INV_E = 1.0 - math.exp(-1.0)


def default_short_share(budget: float) -> float:
    """The default `c` of V.24(l): `c = (1 − 1/e − δ)/2`, so `δ + c < 1 − 1/e` with a margin."""
    return (ONE_MINUS_INV_E - budget) / 2


def floor_coefficient(budget: float, c: float) -> float:
    """The factor of V.24(l)'s floors, `1 − (δ + c)/(1 − 1/e)` (positive exactly when `δ + c < 1 − 1/e`)."""
    return 1.0 - (budget + c) / ONE_MINUS_INV_E


def checked_short_share(budget: float, c: float | None) -> float:
    """The short share `c` of V.24(l)'s floor at the repeat budget `δ` (`default_short_share` when None),
    refused unless `0 < δ < 1`, `c ≥ 0` and `δ + c < 1 − 1/e`; read here and by a sweep's stage floor."""
    if not 0 < budget < 1:
        raise InvalidArgument("the repeat budget δ lies in (0, 1)")
    if budget >= ONE_MINUS_INV_E:
        raise InvalidArgument(f"V.24(l) needs δ + c < 1 − 1/e = {ONE_MINUS_INV_E:.6f}; the budget {budget} leaves no c ≥ 0")
    c = default_short_share(budget) if c is None else float(c)
    if not (c >= 0 and budget + c < ONE_MINUS_INV_E):
        raise InvalidArgument(f"V.24(l) needs c ≥ 0 and δ + c < 1 − 1/e = {ONE_MINUS_INV_E:.6f}; got δ = {budget}, c = {c}")
    return c


def short_size(grammar: Grammar, bound: float, max_horizon: int = 4096) -> tuple[int, float] | None:
    """`(L, D_{<L})` for the largest size `L` with `D_{<L} ≤ bound` (V.24(l): `D_{<L}` the number of
    derivations from the start of size below `L`), from the counting sequence in logarithms grown by
    doubling from 16 sizes (a count below `2^50` rounded to its integer, a larger one accepted only
    with the relative margin `COUNT_MARGIN`); None when
    every derivation below `max_horizon` fits under the bound (finitely many included)."""
    if math.isnan(bound):
        raise InvalidArgument("short_size: the bound on the number of short derivations is NaN")
    counting_sequence = SizeStrata(grammar, [1.0] * len(grammar.productions), exact=False, horizon=16)
    target = math.log(bound) - COUNT_MARGIN if bound > 0 else -math.inf
    whole = math.floor(bound) if bound < 2.0**50 else math.inf
    while True:
        cumulative = np.logaddexp.accumulate(counting_sequence.table(grammar.start))  # [n] = ln D_{<n+1}
        with np.errstate(over="ignore"):
            d = np.exp(cumulative)
        # a count below 2^50 is an integer read to far better than one unit: rounded, it is exact
        fits = np.where(d < 2.0**50, np.rint(d) <= whole, cumulative <= target)
        over = np.flatnonzero(~fits)
        if over.size:
            size = int(over[0])  # D_{<size} = cumulative[size − 1] ≤ bound < D_{<size+1}
            return size, (float(np.rint(d[size - 1])) if size >= 1 else 0.0)
        if counting_sequence.horizon >= max_horizon:
            return None
        counting_sequence.extend(min(2 * counting_sequence.horizon, max_horizon))


def tail_mean(base: Any, size: int) -> tuple[float, float, float]:
    """`(P(|τ| ≥ L), m_P(L), n̄_P)` of a base at size `L` (V.24(l), (l4), `PricedGrammars.Book.ChapterV.lintegral_cond_mul_measure_eq_sub`):
    `m_P(L) = (n̄_P − 𝔼_P[|τ|; |τ| < L]) / P(|τ| ≥ L)` with `p_n` the base's size law from the start
    (its size strata of probability mass to `L − 1`, in logarithms), `n̄_P` its expected size from the certified
    expected-size solve (at the flat base the built law's own, I.D18's `n̄(x_U)`), both sums by
    `math.fsum`: a float reading. `m_P(L)` is NaN when the tail mass is below `TAIL_RESOLUTION`."""
    base = pricing_of(base, "tail_mean")
    if not isinstance(size, numbers.Integral):
        raise WrongType(f"tail_mean: the size is an integer, got {size!r}")
    g = base.grammar
    probabilities = base.probabilities
    log_rows = getattr(probabilities, "log", None)
    log_rows = np.log(probabilities.array) if log_rows is None else np.asarray(log_rows, dtype=float)
    rows = np.exp(log_rows)
    M = linear.mean_matrix(g, rows, sparse=True)
    sizes, _ = linear.certified_expected_size(M, linear.blocks(g), limit=False)
    if sizes is None:
        raise InvalidArgument("V.24(l) reads a subcritical base; this law's expected size is not certified")
    mean = float(sizes[g.start_index])
    if size <= 1:
        return 1.0, mean, mean
    mass = SizeStrata(g, rows, exact=False, horizon=size - 1, log_coefficient=log_rows).table(g.start)[:size]
    p = np.where(np.isfinite(mass), np.exp(mass), 0.0)
    tail = 1.0 - math.fsum(p)
    if tail < TAIL_RESOLUTION:
        return tail, math.nan, mean
    return tail, (mean - math.fsum(np.arange(size) * p)) / tail, mean


@dataclass(frozen=True)
class StallGuard:
    """V.24(l)'s floor on a base at a draw count `draws` and budget `budget` (`stall_guard`).

    `c` is (l)'s share of the count the short derivations may take; `size` is `L_c`, the largest size
    with `D_{<L_c} ≤ c·N` (`short` is `D_{<L_c}`, read in floats); `tail_mass` is the base's
    `P(|τ| ≥ L_c)`; `mean_beyond` is `m_P(L_c) = 𝔼_P[|τ| | |τ| ≥ L_c]` ((l4)); `coefficient` is
    `1 − (δ + c)/(1 − 1/e)`; `floor` is `coefficient · m_P(L_c)`, the floor (l) puts on the expected
    size of every stage law of the sweep at every count `≥ N` — unconditionally at a stage whose
    frontier is at most `L_c` ((l7)), and under the rising size factor below it ((l6)); `ratio`
    is `floor / L_c`; `mean` is the base's own expected size. `mean_beyond`, `floor` and `ratio` are
    NaN when `tail_mass` is below `TAIL_RESOLUTION` (`resolved` False). Float readings, not certified
    brackets. A small floor does not rule out a stall (the converse fails, V.24(l)).
    """

    draws: int
    budget: float
    c: float
    size: int
    short: float
    tail_mass: float
    mean_beyond: float
    coefficient: float
    floor: float
    ratio: float
    mean: float

    @property
    def resolved(self) -> bool:
        """Whether doubles resolve the tail mass (at least `TAIL_RESOLUTION`); if not, `mean_beyond`, `floor` and
        `ratio` are NaN."""
        return self.tail_mass >= TAIL_RESOLUTION

    def describe(self) -> str:
        """The floor and the numbers it is read from, in one sentence."""
        return (f"V.24(l)'s floor at N = {self.draws}, δ = {self.budget:g}, c = {self.c:.4g}: every stage law at "
                f"a count >= N has expected size at least {self.coefficient:.3g} * m(L) = {self.floor:.3g} nodes "
                f"(beyond its frontier unconditionally, below it under a rising size factor), where L = {self.size} "
                f"is the largest size with at most c*N derivations below it and m(L) = {self.mean_beyond:.3g} the "
                f"base's expected size beyond L (its mean is {self.mean:.6g}, its mass at sizes >= L "
                f"{self.tail_mass:.3g}); floor/L = {self.ratio:.3g}")


def stall_guard(base: Any, draws: int = STALL_DRAWS, budget: float = STALL_BUDGET,
                c: float | None = None, max_horizon: int = 4096) -> StallGuard | None:
    """V.24(l)'s floor of a base at `N = draws` and `δ = budget`, read before a run (V.24(b); a
    measurement: nothing is installed). `base` is a priced grammar or a record that carries one.

    With `c` (default `(1 − 1/e − δ)/2`, so `δ + c < 1 − 1/e` with a margin), `L_c` is the largest
    size with `D_{<L_c} ≤ c·N` (`short_size`), and the guard reports `L_c`, `m_P(L_c)` (V.24(l), (l4),
    `tail_mean`), the floor `(1 − (δ + c)/(1 − 1/e)) · m_P(L_c)` and `floor / L_c`. Since `D_{<L_c} ≤
    c·N ≤ c·N_{j+1}` at every stage ending at a count `N_{j+1} ≥ N`, the floor bounds the expected
    size of every such stage law at every repeat measure: unconditionally when the stage's frontier
    is at most `L_c` (V.24(l), (l7), `PricedGrammars.Book.ChapterV.ratioCap_stageLaws_frontier_floor`), under the rising size factor on the sizes
    `≥ L_c` otherwise (V.24(l), (l6), `PricedGrammars.Book.ChapterV.stageLaws_lawMeanSize_ge_of_monotone`; the mass half is `PricedGrammars.Book.ChapterV.ratioCap_stageLaws_tail_mass_floor`).
    That the factor rises is a hypothesis: there is a grammar whose flat base has a stage law of falling
    factor (`PricedGrammars.Book.ChapterV.witness_threeSizesGrammar_factor_falls`), and nothing is
    claimed for a stage whose frontier lies beyond `L_c` where it is not known to rise.
    A light-tailed base gives `floor/L_c` of order one; a base whose mean is carried by rare giants
    gives `floor/L_c ≫ 1`: the flat base's sweeps that stalled on the C and Python grammars, at
    `N = 10⁴`, `δ = 0.01`, have `floor/L_c ≈ 8.0e4` and `1.9e3`, the ones that ran (Java, PL/SQL, the
    small grammars) at most `9.6`. The converse fails: a small floor does not rule out a
    stall. Cost: two tables to about `L_c` sizes and one linear solve (well under a second on the
    real grammars). None when `Der(s)` is finite (V.24(l) is stated along a cyclic reach) or every
    derivation below `max_horizon` fits under `c·N`.
    """
    if not isinstance(draws, numbers.Integral) or isinstance(draws, bool):
        raise WrongType(f"the draw count of the stall guard is a positive integer, got {draws!r}")
    if draws < 1:
        raise InvalidArgument(f"the draw count of the stall guard is a positive integer, got {draws!r}")
    draws = int(draws)
    base = pricing_of(base, "the stall guard")
    c = checked_short_share(budget, c)
    g = base.grammar
    if flat.largest_size(g) is not None:
        return None
    found = short_size(g, c * draws, max_horizon)
    if found is None:
        return None
    size, short = found
    coefficient = floor_coefficient(budget, c)
    tail, beyond, mean = tail_mean(base, size)
    floor = coefficient * beyond
    return StallGuard(draws, budget, c, size, short, tail, beyond, coefficient, floor, floor / size, mean)
