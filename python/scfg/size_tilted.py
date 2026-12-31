"""THE SIZE-TILTED READING: every input read as a subcritical grammar at a size target (I.38; G51).

A caller's table `ω` — a proper law's rows, or a weighted grammar's weights (I.D16's readings) — is read on
its *live preconditioned support* `G_ω`: the *live* rules are those holding a derivation of positive weight
(`Z_ω(R) > 0`, the same rules at every `x > 0`); a production of positive weight whose children are all
live is kept, every other production is dropped; `G_ω` is the kept productions preconditioned at the start
(`live_support`). The one input with no reading is a table under which no derivation from the start has
positive weight (`Z_ω(s) = 0`): nothing finishes, reported as such (`Refused`).

On `G_ω`, for `x > 0`, `Z^x` is the least solution of the tree system at `xω` (I.D19) and the *size-tilted
reading* at `x` is the named law of `xω` (I.D21): rows `ω(p) x Π_S (Z^x_S)^{c_p(S)} / Z^x_R`, mass
`x^{|τ|} Π_τ ω / Z^x_s` on a derivation (`tilted_rows`). Within each size every odds between derivations is
the caller's; between sizes the odds move by `x^{n−n′}` (I.38(b)): the stays turned down (`x < 1`) or up
(`x > 1`), nothing else changed. *The radius of convergence* is `x_ω = sup{x : Z^x_s < ∞}` (`RecastReport.radius`,
`radius_bracket`). The expected size `n̄_ω(x) = x ∂_x Z^x_s / Z^x_s` is the expected size under the reading,
`((I − M_x)^{-1} 𝟙)_s` with `M_x` its mean matrix (`expected_size`); it is continuous and strictly increasing
below `x_ω`, from the least size of positive weight (`least_size`) to `∞` at a finite `x_ω` (I.38(c)). *The
size target* `L` is met at exactly one `x(L)` below `x_ω` (`parameter`), found by the monotone bracketing the
flat base's parameter rule uses (`flat.unit_parameter`); the flat law is the case `ω ≡ 1`.

RECAST (`recast`) hands the caller the reading's ROWS and a report of what changed — the adjusted table in
the caller's hands before anything is installed. Nothing here installs anything: the reading is a named law,
and IMPORT (`chart.import_law`, `priced.import_probabilities`), which reads safe tables only, installs only
the share vector the chart reads off it (a law named by a property enters by the chart; probabilities
are output only, no operation edits a probability row). The core never accepts an
improper grammar.

## Implements
I.38 (the live preconditioned support, the radius of convergence, (a)'s rows, (c)'s parameter rule,
(d)'s target rule: RECAST); recast then import, the path for a caller's table (the support of a reading is
its live preconditioned support; `Z_ω(s) = 0` is the one input with no reading); II.58 (RECAST's report
read against its target at a charge, `RecastReport.move_to_target`: the input's shares at the target's expected
charges, the move per production, the excess per rule and the divergence ledger, as arrays in a `TargetMove`).

## Scope
Floating point, on certified verdicts (checked under outward rounding): the tilt's normaliser is `systems.certified_least_solution`,
the expected size the certified sign check (`linear.certified_expected_size`); a parameter the floats
cannot decide is never read as either side. `x_ω` is a certified bracket to a relative `1e-10` at a linear
wall (a pole) and at a branching one (a square root) alike: its probes are read in the strict mode of the
polynomial engine (`systems.log_least_solution(strict=True)`: "finite" needs the Jacobian's radius certified
below one, "infinite" a radius certified at least one at a point below the solution), not in the margin mode of
the counting series (`counting.CRITICAL_SLACK`), which would place a linear wall a relative `≈ 1e-7` low. Where the target is not met at any parameter the floats certify — `x(L)`
within rounding of `x_ω` — the reading is refused with `Unrepresentable` (as the flat base is), never
replaced by another law. The move to the target (II.58) is a reading in floats: one linear solve for the
target's expected charges and one for its visits, uncertified; it reads a proper law (not the "weights"
reading) on the live preconditioned support, takes its charge through `charge.resolve` and reads a component
family at its frozen values on the full support (II.58 states no cut arm); it returns arrays and installs
nothing.
"""

from __future__ import annotations

import functools
import math
import sys
from dataclasses import dataclass, field

import numpy as np
from scipy.optimize import brentq

from . import charge as charges
from . import graph, linear, systems
from ._frozen import set_frozen
from .certify import ConvergenceBracket, bisect_convergence, decided
from .charge import UnitCharge
from .dial import component_radii
from .errors import InvalidArgument, Refused, Undecided, Unrepresentable
from .grammar import Grammar

BISECTION_RTOL = 1e-13
SEARCH = (1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1023)  # the exponents of two at which a side of the radius is sought
NOTHING_FINISHES = ("nothing finishes: no derivation from the start has positive weight under the table "
                    "(Z_ω(s) = 0, I.38), so the table has no reading")


@dataclass(frozen=True, eq=False)
class LiveSupport:
    """A table's live preconditioned support `G_ω` (I.38): `grammar` is `G_ω`, `kept` the positions of its
    productions in the input grammar, `log_weights` the table's logarithms on `G_ω`; `dead` the rules the
    start reaches through productions of positive weight that hold no derivation of positive weight
    (`Z_ω(R) = 0`), `dropped` every production of the input grammar not in `G_ω`, `pruned` every rule of the
    input grammar not in `G_ω`."""

    grammar: Grammar
    kept: np.ndarray
    log_weights: np.ndarray
    dead: tuple[str, ...]
    dropped: tuple[tuple[str, int], ...]
    pruned: tuple[str, ...]


def live_support(grammar: Grammar, omega: np.ndarray) -> LiveSupport:
    """`G_ω` for the table `omega` (one non-negative finite value per production of `grammar`).

    Refused ("nothing finishes") when the start is not live."""
    omega = np.asarray(omega, dtype=float)
    if omega.shape != (len(grammar.productions),) or not np.all(np.isfinite(omega) & (omega >= 0)):
        raise InvalidArgument("a weight table is one non-negative finite value per production")
    n_rules, rule_of, C = len(grammar.rules), grammar.prod_rule, grammar.C_sparse
    positive = omega > 0
    keep = np.flatnonzero(positive)
    live = graph.productivity(C[keep], rule_of[keep], n_rules)[0] >= 0  # Z_ω(R) > 0: a derivation of positive weight
    if not live[grammar.start_index]:
        raise Refused(NOTHING_FINISHES)
    children_live = np.asarray(C @ (~live).astype(float)).ravel() == 0
    kept_mask = positive & children_live
    G, kept = grammar.restricted(kept_mask)
    kept_set = set(kept.tolist())
    reach = graph.reachable(C[keep], rule_of[keep], n_rules, grammar.start_index)
    dead = tuple(grammar.rules[k] for k in np.flatnonzero(reach & ~live))
    dropped = tuple(p.key for k, p in enumerate(grammar.productions) if k not in kept_set)
    pruned = tuple(r for r in grammar.rules if r not in set(G.rules))
    with np.errstate(divide="ignore"):
        log_w = np.log(omega[kept])
    return LiveSupport(G, kept, log_w, dead, dropped, pruned)


def solution(support: LiveSupport, x: float) -> systems.LeastSolution:
    """The certified least solution `ln Z^x` of the tree system at `xω` on `G_ω`."""
    if not x > 0:
        raise InvalidArgument("the parameter of the size-tilted reading is positive")
    return systems.certified_least_solution(support.grammar, support.log_weights + math.log(x))


def log_tilted_rows(support: LiveSupport, x: float, sol: systems.LeastSolution | None = None) -> np.ndarray:
    """`ln(ω(p) x Π_S (Z^x_S)^{c_p(S)} / Z^x_R)` on `G_ω`: the size-tilted reading's rows (I.38(a)), the
    named law of `xω` (`named.log_named_rows`). Refused at or beyond `x_ω` (the normaliser infinite)."""
    from . import named  # same rank as this module (ARCHITECTURE §3): imported here

    sol = solution(support, x) if sol is None else sol
    if np.any(np.isposinf(sol.log)):
        raise Refused(f"the size-tilted reading at x = {x:.12g}: the normaliser is infinite (at or beyond the radius of convergence)")
    return named.log_named_rows(support.grammar, support.log_weights + math.log(x), sol.log)


def tilted_rows(support: LiveSupport, x: float) -> np.ndarray:
    """The size-tilted reading's rows at `x` (`exp` of `log_tilted_rows`, capped at one against rounding)."""
    with np.errstate(under="ignore"):
        return np.exp(np.minimum(log_tilted_rows(support, x), 0.0))


def handed_back(grammar: Grammar, support: LiveSupport, rows: np.ndarray) -> np.ndarray:
    """`rows`, a reading's rows on the live support `G_ω` of `grammar`, checked to be a table a caller can take: every entry positive with all its
    digits and every row summing to one. `Refused` otherwise: an entry rounded to zero would drop its production
    from the table, and with it every derivation that applies it."""
    from .chart import ROW_TOLERANCE, _row_error  # above this module: imported here

    small = np.flatnonzero(rows < np.finfo(float).tiny)
    if small.size:
        raise Refused(f"the reading's probability of production {grammar.productions[support.kept[small[0]]].key} is below "
                      "the smallest double, so rows of numbers cannot hold the reading: recast at another size target "
                      "(target=...; a larger one turns the stays up), or drop the production from the table")
    error = _row_error(support.grammar, rows)
    if error > ROW_TOLERANCE:
        raise Refused(f"the reading's rows sum to one only within {error:.3g}: the table is too close to a boundary "
                      "for double precision; recast at a smaller size target (target=...)")
    return rows


def expected_size(support: LiveSupport, x: float) -> float | None:
    """`n̄_ω(x)`, the expected size from the start under the reading at `x`, certified (a Collatz–Wielandt vector
    for its mean matrix); None at or beyond `x_ω`, or where the floats cannot tell."""
    try:
        rows = tilted_rows(support, x)
        M = systems.mean_matrix(support.grammar, rows, sparse=True)
        sizes, _ = systems.certified_expected_size(M, systems.blocks(support.grammar), limit=False)
    except Refused:  # Undecided is a Refused
        return None
    if sizes is None or not np.all(np.isfinite(sizes)):
        return None
    return float(sizes[support.grammar.start_index])


def has_infinite_total(support: LiveSupport) -> bool:
    """Whether the table's tree total `Z_ω` is certified infinite at some rule of `G_ω`."""
    try:
        return bool(np.isposinf(solution(support, 1.0).log).any())
    except Undecided:
        return False


def has_finite_derivations(support: LiveSupport) -> bool:
    """`Der(s)` on `G_ω` is finite exactly when no component of `G_ω` is cyclic (then `x_ω` is `∞`)."""
    return not any(comp.cyclic for comp in support.grammar.condensation)


def radius_bracket(support: LiveSupport) -> ConvergenceBracket:
    """The radius of convergence `x_ω` as a certified bracket; `∞` when `Der(s)` is finite. From `x = 1` outwards, the
    exponent of two doubling, until one parameter is certified on each side (`Undecided` where no double is: `x_ω` is
    positive, I.38(a1), but weights near the ends of the doubles put it past them), then bisection to a relative
    `1e-10` on the certified verdict of the polynomial system at `xω` in the engine's strict mode. Strict, not the
    margin mode of the counting series: at a linear wall `1 − ρ(J)` is linear in `1 − x/x_ω`, so a margin `ε` on the
    Jacobian's radius would place the bracket a relative `≈ ε` below `x_ω`."""
    if has_finite_derivations(support):
        return ConvergenceBracket(math.inf, math.inf, True, True)
    G, lw = support.grammar, support.log_weights

    def finite(x: float) -> bool:
        L = systems.log_least_solution(G, lw + math.log(x), strict=True)
        return not np.any(np.isposinf(L))

    at_one = decided(finite, 1.0)
    lo, hi = (1.0 if at_one else 0.0), (1.0 if at_one is False else math.inf)
    for x in (2.0 ** k for k in SEARCH):
        if hi < math.inf:
            break
        verdict = decided(finite, x)
        lo, hi = (x if verdict else lo), (x if verdict is False else hi)
    for x in (2.0 ** -k for k in SEARCH):
        if lo > 0:
            break
        verdict = decided(finite, x)
        lo, hi = (x if verdict else lo), (x if verdict is False else hi)
    if lo == 0 or hi == math.inf:
        raise Undecided(f"the radius of convergence lies {'below' if lo == 0 else 'above'} every parameter a double "
                        "holds and the floats decide: rescale the weights (a common factor c on every production "
                        "divides the radius by c)")
    while lo < hi / 2:  # the ends may be hundreds of orders apart: the middle of their logarithms first
        x = math.sqrt(lo) * math.sqrt(hi)
        verdict = decided(finite, x)
        if verdict is None:
            break
        lo, hi = (x, hi) if verdict else (lo, x)
    return bisect_convergence(lambda x: not finite(x), lo, hi, lambda a, b: b - a <= 1e-10 * b,
                              lo_certified=True, hi_certified=True)


def least_size(support: LiveSupport) -> int:
    """The least size of a derivation of positive weight from the start (`n̄_ω(x) → it` as `x → 0`)."""
    G = support.grammar
    size = np.full(len(G.rules), np.inf)
    C = G.C_sparse
    for _ in range(len(G.rules) + 1):
        through = 1.0 + np.asarray(C @ np.where(np.isfinite(size), size, 0.0)).ravel()
        through[np.asarray(C @ (~np.isfinite(size)).astype(float)).ravel() > 0] = np.inf
        new = np.full(len(G.rules), np.inf)
        np.minimum.at(new, G.prod_rule, through)
        if np.array_equal(new, size):
            break
        size = new
    return int(size[G.start_index])


def largest_size(support: LiveSupport) -> float:
    """The largest size of a derivation from the start when `Der(s)` is finite, else `inf` (`sup n̄_ω`)."""
    from .counting.sums import largest_sizes

    longest = largest_sizes(support.grammar)
    size = math.inf if longest is None else int(longest[support.grammar.start_index])
    return float(size) if size <= sys.float_info.max else math.inf


def unit_expected_size(support: LiveSupport) -> float:
    """`n̄_U` on `G_ω`: the unit base's expected size there (I.D18), the default target when the reading at
    `x = 1` is not exact (I.38(d))."""
    from .priced import price  # above this module (ARCHITECTURE §3): imported here

    G = support.grammar
    return float(price(G, UnitCharge()).solved_charge[G.start])


def parameter(support: LiveSupport, target: float) -> float:
    """`x(L)`: the one `x` below `x_ω` with `n̄_ω(x) = L` (I.38(c)), `L` strictly between the least size of
    positive weight and `sup n̄_ω`. A doubling bracket of the root of `1/n̄_ω(x) − 1/L` (decreasing, None at
    or beyond `x_ω`), then Brent's method; `Unrepresentable` when the floats certify no parameter that
    reaches `L` (as `flat.unit_parameter`)."""

    def gap(x: float) -> float | None:
        size = expected_size(support, x)
        return None if size is None else 1.0 / size - 1.0 / target

    lo, f_lo = 1.0, gap(1.0)
    while f_lo is None or f_lo <= 0:
        lo /= 2
        if lo == 0:
            raise Refused(f"the size target {target:.6g} is met below every parameter a double holds: rescale the weights "
                          "(a common factor on every production changes no reading at a size target)")
        f_lo = gap(lo)
    hi, f_hi = lo, f_lo
    while f_hi is not None and f_hi > 0:
        hi *= 2
        if hi == math.inf:
            raise Refused(f"the size target {target:.6g} is met above every parameter a double holds: rescale the weights "
                          "(a common factor on every production changes no reading at a size target)")
        f_hi = gap(hi)
    while f_hi is None and hi - lo > BISECTION_RTOL * hi:
        mid = 0.5 * (lo + hi)
        f_mid = gap(mid)
        if f_mid is None or f_mid <= 0:
            hi, f_hi = mid, f_mid
        else:
            lo, f_lo = mid, f_mid
    if f_hi is None:
        reached = 1.0 / (f_lo + 1.0 / target)
        raise Unrepresentable(
            f"the size target {target:.6g} is met strictly below the radius of convergence (I.38(c)) but beyond every parameter "
            f"the floats certify: the largest certified parameter, x = {lo:.15g}, gives the expected size "
            f"{reached:.6g}; x = {hi:.15g} is refused (the normaliser certified infinite or within rounding of "
            f"critical there). No other law is read in its place: name a smaller target",
            target=target, reached=reached, parameter=lo, refused_at=hi)
    if f_hi == 0:
        return hi
    def signed(x: float) -> float:  # an infinite size, or one the floats cannot certify, lies beyond the target
        value = gap(x)
        return -1.0 / target if value is None else value

    return float(brentq(signed, lo, hi, xtol=5e-324, rtol=4 * np.finfo(float).eps, maxiter=200))


# -- RECAST: the caller's table as the rows of its size-tilted reading ------------------------------------

EXACT = "the exact reading: the exact import of a subcritical law; every odds unchanged"
TURNED_DOWN = "stays turned down; odds within each size unchanged"
TURNED_UP = "stays turned up; odds within each size unchanged"
EXACT_WEIGHTS = ("the exact reading of a weighted grammar: the law proportional to its weights; every odds between "
                 "derivations unchanged")
EXACT_WEIGHTS_DROPPED = ("the exact reading of a weighted grammar: the law proportional to its weights, the rules that hold "
                         "no derivation of positive weight dropped; every odds between finite derivations unchanged")
CONDITIONED = ("the exact reading of a law that may never finish: its law conditioned on finishing (the community's "
               "renormalisation of an inconsistent grammar into a tight one); every odds between finite derivations "
               "unchanged")


@dataclass(frozen=True)
class RecastReport:
    """What RECAST did (I.38): the size-tilted reading of the caller's table at a size target.

    `reading` names the input's reading (I.D16). `x` is the size tilt; `radius` the table's radius of
    convergence `x_ω` (computed on first read; `inf` when the derivations are finitely many);
    `expected_size_before` the expected size under the caller's own law, `inf` where it is infinite
    and `nan` where the floats cannot settle that (a table within rounding of critical);
    `size_target` the size target `L` (None for the reading at `x = 1`, which has none) and `expected_size` the
    expected size the reading reaches: within the solve's rounding of `L`, but for a target close to the radius of
    convergence, where one step between neighbouring doubles `x` moves the expected size by more (`target_miss`,
    the relative miss, says by how much); `finishing_probability` the finishing
    probability `q_s` of a proper law (I.31; 1 when nothing is conditioned away; None for the "weights"
    reading); `change` says in words what changed;
    `spectral_radius` is the reading's. `masked` lists the productions not in the live preconditioned support
    (zero in the table, or referencing a dead rule), `dead` the rules the start reaches through productions of
    positive weight that hold no derivation of positive weight, `pruned` every rule not in the support.
    `exact`: `x = 1` and nothing dropped (no rule dead, nothing conditioned away) — the rows are the caller's
    own law. `finishing_residual` is `max_R |q_R − F(q)_R|`; `row_error` how far the rows are from summing to
    one. `move_to_target(charge)` reads the caller's law against the target at a charge (II.58, `TargetMove`).
    """

    reading: str
    x: float
    expected_size_before: float
    expected_size: float
    finishing_probability: float | None
    spectral_radius: float
    change: str
    masked: tuple[tuple[str, int], ...]
    pruned: tuple[str, ...]
    dead: tuple[str, ...]
    exact: bool
    finishing_residual: float = 0.0
    row_error: float = 0.0
    size_target: float | None = None
    radius_source: object = field(default=None, repr=False, compare=False)
    move_source: object = field(default=None, repr=False, compare=False)

    @property
    def target_miss(self) -> float:
        """`|expected_size − size_target| / size_target`; zero when no target was named or needed."""
        return 0.0 if self.size_target is None else abs(self.expected_size - self.size_target) / self.size_target

    def move_to_target(self, charge=None) -> "TargetMove":
        """II.58 (G61): the move from the caller's law `Q` to the safe target `P` this RECAST named, at the
        charge `charge` (read by `charge.resolve`; None is the step charge) — see `TargetMove`.

        The target is the reading's rows: the conditioned law `Q_fin` or the recast law `ℙ^Q_{x(L)}` (I.31(a),
        I.38(a), (d)), or `Q` itself when it is safe (then every move and excess is zero). A reading: the arrays
        are returned and nothing is installed. Refused for the "weights" reading (a weighted grammar's table is no
        proper law) and when `Q` is not a proper law on the live preconditioned support (a production of positive
        probability references a dead rule: no admissible grammar carries it)."""
        source = self.move_source
        if source is None:
            raise Refused("this report carries no law to read against its target (II.58 reads RECAST's own report)")
        return _target_move(source, charge)

    @property
    def radius(self) -> float:
        """The radius of convergence `x_ω` (I.38): the lower end of its certified bracket,
        computed on first read; `radius_bracket` says how close the upper end is. `Undecided` where the search
        could not bring the two ends together (weights hundreds of orders of magnitude apart)."""
        bracket = self.radius_bracket
        return float(bracket.settled(bracket.lo, bracket.hi))

    @property
    def radius_bracket(self) -> ConvergenceBracket:
        """The radius of convergence `x_ω` as a certified bracket (`radius`)."""
        source = self.radius_source
        if callable(source):
            source = source()
            set_frozen(self, radius_source=source)
        return source


def recast(grammar: Grammar, probs, target: float | None = None, reading: str = "law"):
    """RECAST (I.38; G51): the caller's table as the ROWS of its size-tilted reading at a size target, and a
    report of what changed — the adjusted table in the caller's hands before anything is installed.

    `probs` is read as `reading` says (I.D16): "law" — a proper law's rows; "frequencies" — a weight file, its
    rows normalised; "weights" — a weighted grammar whose weights multiply along a derivation. It is read on
    its live preconditioned support `G_ω` (`live_support`). `target=None` is the default size target of
    I.38(d): the reading at `x = 1` when it is exact — the exact import of a subcritical law (I.27); for a
    supercritical one, its law conditioned on finishing (the community's renormalisation of an inconsistent
    grammar into a tight one) when that is subcritical (I.31); a weighted grammar of finite expected size —
    and otherwise the unit base's expected size on `G_ω`, read below `x_ω`. `target=L`, a number strictly
    between the least size of positive weight and the supremum of the expected size, is met at the one
    `x(L)` below `x_ω`. Sizes count derivation nodes (production applications), not tokens.

    Returns `(rows, report)`: `rows` a `ProductionMap` over `grammar`'s productions, the reading's rows on
    `G_ω` and zero off it — a proper, strictly positive, subcritical stochastic grammar on its support, which
    `Grammar.import_probabilities` reads exactly — and a `RecastReport`. Within each size every odds between
    derivations is the caller's; across sizes they move by `x^{n−n′}`. Nothing is installed.

    Without a target every table under which something finishes has a reading; one under which nothing does
    (`Z_ω(s) = 0`) is `Refused`. A target that is no such number is an `InvalidArgument`; one too close to the radius
    of convergence for the floats is `Unrepresentable`. A reading with a probability below the smallest double is
    `Refused` too: rows of numbers cannot hold it. Hand-back: the rows go back in through IMPORT
    (ARCHITECTURE.md, "What the program hands back").
    """
    from .chart import (  # above this module: imported here
        READINGS,
        _exact_size,
        _row_error,
        _size_past_import,
        _subcritical,
        _table,
    )
    from .finishing import conditioned_law, failure_probabilities, finishing_from, finishing_residual

    if reading not in READINGS:
        raise InvalidArgument(f"reading must be one of {READINGS}, got {reading!r}")
    if target is not None:
        try:
            target = float(target)
        except (TypeError, ValueError):
            raise InvalidArgument(f"the size target is a positive finite number, got {target!r}") from None
        if not (math.isfinite(target) and target > 0):
            raise InvalidArgument(f"the size target is a positive finite number, got {target!r}")
    omega = _table(grammar, probs, reading)
    s = grammar.start_index
    finishing: float | None = None if reading == "weights" else 1.0
    finishing_res, before = 0.0, math.inf
    conditioned = None
    if reading != "weights":
        size = _exact_size(grammar, omega)  # a subcritical law whose every visited rule finishes
        if size is not None:
            before = size
        else:
            e = failure_probabilities(grammar, omega)
            finishing = float(finishing_from(grammar, omega, e)[s])
            finishing_res = finishing_residual(grammar, omega, e)
            conditioned = conditioned_law(grammar, omega, e)
    support = live_support(grammar, omega)
    G, kept = support.grammar, support.kept
    if conditioned is not None:
        before = _size_past_import(grammar, omega, support)

    law, x, L = None, None, None
    if target is None:  # the reading at x = 1, when it is exact
        if reading != "weights":
            candidate = omega[kept] if conditioned is None else conditioned[kept]
            if conditioned is None:
                law, x = candidate, 1.0  # the caller's own rows
            elif _subcritical(G, candidate):
                law, x = handed_back(grammar, support, candidate), 1.0
        else:
            own = expected_size(support, 1.0)
            if own is not None:
                before = own
            elif not has_infinite_total(support):
                before = math.nan
            if own is not None:
                law, x = handed_back(grammar, support, tilted_rows(support, 1.0)), 1.0
    if law is None:
        least, largest = least_size(support), largest_size(support)
        if least == largest:  # one size: every x gives the same reading (I.38(d))
            if target is not None and target != least:
                raise InvalidArgument(f"every derivation of positive weight has size {least}: the size target is "
                                      f"{least}, not {target!r}")
            x, L = 1.0, float(least)
        else:
            L = unit_expected_size(support) if target is None else target
            if not least < L < largest:
                raise InvalidArgument(f"the size target lies strictly between the least size of positive weight "
                                      f"({least}) and the supremum of the expected size ({largest:g}); got {L!r}")
            x = parameter(support, L)
        law = handed_back(grammar, support, tilted_rows(support, x))

    M, parts = systems.mean_matrix(G, law, sparse=True), systems.blocks(G)
    rho = float(component_radii(G, law).max(initial=0.0))
    sizes, _ = systems.certified_expected_size(M, parts, limit=False)
    if sizes is None:  # the size-tilted reading is subcritical below x_ω (I.38(a)): a float limit
        raise Refused(f"the size-tilted reading at x = {x:.12g} is too close to critical for double precision "
                      f"(spectral radius {rho:.12g})", rho)
    after = float(sizes[G.start_index])
    nothing_dropped = not support.dead and finishing in (None, 1.0)
    if x == 1.0:
        if reading == "weights":
            change = EXACT_WEIGHTS if nothing_dropped else EXACT_WEIGHTS_DROPPED
        else:
            change = EXACT if nothing_dropped else CONDITIONED
    else:
        change = TURNED_DOWN if x < 1 else TURNED_UP
    report = RecastReport(
        reading, x, before, after, finishing, rho, change, support.dropped, support.pruned, support.dead,
        x == 1.0 and nothing_dropped, finishing_residual=finishing_res, row_error=_row_error(G, law),
        size_target=L, radius_source=functools.partial(radius_bracket, support),
        move_source=_MoveSource(grammar, G, kept, omega[kept], np.asarray(law, dtype=float), reading),
    )
    full = np.zeros(len(grammar.productions))
    full[kept] = law
    return grammar.production_map(full), report


# -- II.58: the move from the caller's law to its safe target, per production and per rule ----------------

@dataclass(frozen=True, eq=False)
class _MoveSource:
    """What `RecastReport.move_to_target` reads: the input grammar, the live preconditioned support `G_ω`
    with its productions' positions `kept`, the caller's table `Q` and the target's rows `P` on `G_ω`."""

    grammar: Grammar
    support: Grammar
    kept: np.ndarray
    Q: np.ndarray
    P: np.ndarray
    reading: str


@dataclass(frozen=True, eq=False)
class TargetMove:
    """II.58 (G61): the caller's law `Q` read against the safe target `P` RECAST named for it, at a charge `γ`.

    Every array is over the live preconditioned support `grammar` (`G_ω`; the input grammar itself when `Q` is
    strictly positive on an admissible grammar): productions in its order, `kept` their positions in the input
    grammar; rules in its order. With `Γ̄_P := Γ̄^γ_P` the target's expected charges:
    - `charge`: `γ(p)`; `expected_charge`: `Γ̄_P(R)`; `expected_charge_through`: `Γ̄_P(p) = γ(p) + Σ_S c_p(S) Γ̄_P(S)`;
    - `shares_at_target`: `m^{Q|P}_p = n_R Q(p|R) Γ̄_P(p)/Γ̄_P(R)`, unnormalised shares pricing `Q` with fixed
      point `Γ̄_P` (I.43(a) at `y = Γ̄_P`); `target_shares`: `χ_γ^{-1}(P)_p = n_R P(p|R) Γ̄_P(p)/Γ̄_P(R)`;
    - `move`: the move per production `n_R (Q − P)(p|R) Γ̄_P(p)/Γ̄_P(R)` (II.58(a));
    - `excess`: the excess per rule `exc_R = ms_R(m^{Q|P}) − 1 = Σ_p (Q − P)(p|R) Γ̄_P(p)/Γ̄_P(R)`, with
      `exc ⊙ Γ̄_P = (M_Q − M_P) Γ̄_P + (d^γ_Q − d^γ_P)` (II.58(a));
    - `visits`: `v^P_s(R)`, the expected visits from the start under `P`; `row_divergence`: `KL_R(P ‖ Q)`;
      `ledger`: `v^P_s(R)·KL_R(P ‖ Q)`, each nonnegative, summing to `divergence = KL_s(P ‖ Q)` (II.58(b)).
    The move and the excess are computed in difference form (no cancellation when `Q` is near `P`).
    A reading: nothing here is installed, and no row is edited.
    """

    grammar: Grammar
    kept: np.ndarray
    charge: np.ndarray
    expected_charge: np.ndarray
    expected_charge_through: np.ndarray
    shares_at_target: np.ndarray
    target_shares: np.ndarray
    move: np.ndarray
    excess: np.ndarray
    visits: np.ndarray
    row_divergence: np.ndarray
    ledger: np.ndarray

    @property
    def divergence(self) -> float:
        """`KL_s(P ‖ Q) = Σ_R v^P_s(R)·KL_R(P ‖ Q)` (II.58(b)): the ledger's total."""
        return float(self.ledger.sum())


def _target_move(source: _MoveSource, charge) -> TargetMove:
    """II.58(a), (b) on the support: one linear solve for `Γ̄_P`, one for the visits; see `TargetMove`."""
    from .measure.common import row_divergence

    if source.reading == "weights":
        raise Refused("II.58 reads a proper law against its target: a weighted grammar's table is no law "
                      "(read it as 'frequencies' to read its rows normalised)")
    G, kept, Q, P = source.support, source.kept, source.Q, source.P
    r, size = G.prod_rule, len(G.rules)
    if not np.allclose(np.bincount(r, Q, minlength=size), 1.0, rtol=0.0, atol=1e-9):
        raise Refused("the caller's law is not proper on its live preconditioned support (a production of positive "
                      "probability references a rule under which nothing finishes): II.58 reads a proper strictly "
                      "positive law on an admissible grammar")
    gamma = np.asarray(charges.resolve(charge, source.grammar).values, dtype=float)[kept]
    if not np.all(np.isfinite(gamma) & (gamma > 0)):
        raise Refused("the charge is not a positive double on every production of the support")
    M, parts = linear.mean_matrix(G, P, sparse=True), linear.blocks(G)
    expected = linear.resolvent_solve(M, np.bincount(r, P * gamma, minlength=size), parts=parts)
    through = gamma + np.asarray(G.C_sparse @ expected).ravel()
    n, per = G.n[r], through / expected[r]
    divergence = row_divergence(G, np.log(P), np.log(Q))
    visits = linear.visitation(G, P, G.start_index)
    return TargetMove(
        grammar=G, kept=np.asarray(kept), charge=gamma, expected_charge=expected, expected_charge_through=through,
        shares_at_target=n * Q * per, target_shares=n * P * per, move=n * (Q - P) * per,
        excess=np.bincount(r, (Q - P) * per, minlength=size), visits=visits, row_divergence=divergence,
        ledger=visits * divergence,
    )
