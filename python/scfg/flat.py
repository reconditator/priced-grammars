"""The flat law: counting series, singular point, flat rows, expected size and the parameter rule.

For a productive preconditioned skeleton and `x > 0` the *counting series* from `R` is
`𝒞_R(x) := Σ_{τ∈Der(R)} x^{|τ|}`, the least solution of `C_R = x Σ_{p∈R} Π_S C_S^{c_p(S)}` (I.D18); the
*singular point* is `x_G := sup{x : 𝒞_s(x) < ∞}`, infinite exactly when `Der(s)` is finite. Below it
the *flat law* `ℙ_x(τ) := x^{|τ|}/𝒞_s(x)` makes every derivation of a size equally likely; its rows
and expected size are

    ℙ_x(p|R) = x Π_S 𝒞_S(x)^{c_p(S)} / 𝒞_R(x),        n̄_R(x) = x 𝒞_R'(x) / 𝒞_R(x) = ((I − M_x)^{-1} 𝟙)_R,

the second form because differentiating `ln C_R = ln x + ln F_R(C)` gives `n̄ = 𝟙 + M_x n̄` with `M_x`
the flat law's mean matrix: the expected size is the expected size under `ℙ_x`. The *parameter
rule* picks `x_U`, the parameter at which the flat law's expected size from the start equals the
unit base's expected size `n̄_U` (`Γ̄_𝟙(s)` at equal shares and the unit charge); `ℓ` is continuous
and strictly increasing (I.29(d)), unbounded at a finite singular point (I.30(b)), so `x_U` exists
and is unique and lies below the singular point; `x_U := 1` when every derivation has one size.
The *flat base* is the pricing at the unit charge and the share vector the chart reads off
`ℙ_{x_U}` (I.29(b)) — the law is never installed, the chart is.

Everything is computed in logarithms, component by component (`systems.log_least_solution` for the
series, the block-triangular resolvent for the expected size): on a grammar of thousands of rules
`𝒞_R(x)` spans hundreds of orders of magnitude across the rules.

## Implements
I.D18, I.29 (G68: (a)–(d); (e)'s tilt is the flat law at the product of the parameters), I.30(b)
(the parameter rule's target is `n̄_U` itself); one of the named bases (V.D11); I.35 (the flat law is the
named law of the constant weight `x`, installed through `named.install_named_law`:
`PricedGrammars.NamedLaw.flatLaw_door`).

## Scope
`x_U` is found by bisection to a relative `1e-13`, the singular point to `1e-10`, on CERTIFIED
verdicts (checked under outward rounding). For the flat law and `x_U`, "below the singular point" is a checked
supersolution of the counting series with its Jacobian's radius checked below `1 − counting.CRITICAL_SLACK`
(`systems.log_least_solution` in margin mode), "at or above" a checked growth vector or a checked radius at
least that. The singular point's bracket reads its probes in the engine's strict mode instead (a radius
checked below one, or at least one; `singular_bracket`): at a linear wall `1 − ρ` is linear in `1 − x/x_G`,
so the margin would place the bracket a relative `≈ 1e-7` below `x_G` (at a branching wall
`1 − ρ ~ √(1 − x/x_G)` and the margin costs `≈ 1e-14`). Probes the floats cannot decide can leave the
bracket wider than `1e-10` (on `grammars/real/java.json` a relative `≈ 2.5e-9`, in either mode); it
still contains `x_G`. The flat law's own sign check is a Collatz–Wielandt vector (`linear.certified_expected_size`). A parameter the floats
cannot decide is never read as either side: the searches move past it (`certify.bisect_convergence`), and
every parameter returned is one where the series and the law are certified. The flat law at a
parameter `x ≥ x_G` is refused (I.30).

The parameter rule never returns a parameter other than `x_U`: where `n̄_U` is not reached at
any parameter the floats certify — `x_U` within rounding of the singular point, on the C and Java
grammars of `grammars/real/` a relative `≈ 2e-20` below it — `unit_parameter` refuses with
`Unrepresentable`, naming the largest certified parameter, its expected size and the first parameter
refused. Representing `x_U` there would need an extended-precision counting series AND a certificate
of the normaliser within `1e-11` of criticality, which the named-law install (I.35, step 1) does
not have in doubles; the refusal is the chosen behaviour, not a silently different law. It is a
double-precision limit of this package, not a clause of the book: the book's flat base exists and is
unique at every productive grammar (V.D11, I.29(d)), and I.30(b) is cited only for where `x_U` lies
(strictly below the singular point), not for the refusal.
"""

from __future__ import annotations

import math
from typing import Any

import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as spla
from scipy.optimize import brentq

from . import counting, named, priced, systems
from .certify import ConvergenceBracket, bisect_convergence, decided
from .charge import Resolved, UnitCharge, require_data
from .errors import InvalidArgument, Refused, Unrepresentable
from .grammar import Grammar
from .maps import float_array, refuse_nan

BISECTION_RTOL = 1e-13


def counting_solution(grammar: Grammar, x: float) -> systems.LeastSolution:
    """The certified least solution `ln C(x)` of `C_R = x Σ_{p∈R} Π_S C_S^{c_p(S)}` (I.D18), at the margin
    `counting.CRITICAL_SLACK` (the engine of `counting.log_least_fixed_point`): the normaliser of the
    named law of the constant weight `x`.

    Refused at `x ≥ x_G`, where the series from the start diverges or the system is critical (I.30).
    """
    if not x > 0:
        raise InvalidArgument("the parameter of the flat law is positive")
    solution = systems.certified_least_solution(grammar, np.full(len(grammar.productions), np.log(x)),
                                                critical=counting.CRITICAL_SLACK)
    if np.any(np.isposinf(solution.log)):
        raise Refused(f"the counting series diverges at x = {x:.12g}: at or above the singular point")
    return solution


def log_counting_series(grammar: Grammar, x: float) -> np.ndarray:
    """`ln 𝒞_R(x)` for every rule, the least solution of `C_R = x Σ_{p∈R} Π_S C_S^{c_p(S)}` (I.D18).

    Refused at `x ≥ x_G`, where the series from the start diverges or the system is critical (I.30).
    """
    return counting_solution(grammar, x).log


def counting_series(grammar: Grammar, x: float) -> np.ndarray:
    """`𝒞_R(x)` itself (`inf` past the float range; the digits are in `log_counting_series`)."""
    with np.errstate(over="ignore"):
        return np.exp(log_counting_series(grammar, x))


def log_flat_rows(grammar: Grammar, x: float) -> np.ndarray:
    """`ln ℙ_x(p|R) = ln x + Σ_S c_p(S) ln 𝒞_S(x) − ln 𝒞_R(x)`, one value per production: the rows of the
    named law of the constant weight `x` (`named.log_named_rows`)."""
    return named.log_named_rows(grammar, np.full(len(grammar.productions), np.log(x)),
                                log_counting_series(grammar, x))


def install_flat_law(grammar: Grammar, x: float, charge: Resolved) -> named.InstalledNamedLaw:
    """The share vector the chart reads off the flat law `ℙ_x` at a resolved charge (at a cut pricing's,
    the chart of the cut skeleton at the frozen charge, I.22), through the chart as a named law
    (`priced.install_named_law`, I.35): `ℙ_x` is the named law of the constant weight `x`, its normaliser
    the counting series (`counting_solution`, which refuses at `x ≥ x_G`), its size finite below the
    singular point (`PricedGrammars.NamedLaw.flatLaw_door`: rows, normaliser and size-weighted
    total `x 𝒞_s'(x)`); the install re-checks the size (defensive)."""
    solution = counting_solution(grammar, x)
    return priced.install_named_law(grammar, np.full(len(grammar.productions), np.log(x)), charge,
                                    f"the flat law at x = {x:.12g}", solution)


def flat_rows(grammar: Grammar, x: float) -> np.ndarray:
    """`ℙ_x(p|R) = x Π_S 𝒞_S(x)^{c_p(S)} / 𝒞_R(x)`: the flat law's rows, one value per production."""
    return np.exp(np.minimum(log_flat_rows(grammar, x), 0.0))  # capped at one against rounding (a reading)


def expected_size(grammar: Grammar, x: float) -> np.ndarray:
    """`n̄_R(x) = ((I − M_x)^{-1} 𝟙)_R`: the expected size of the flat law at `x` from every rule.

    The sign check is certified (`linear.certified_expected_size`, a Collatz–Wielandt vector for `ρ(M_x) < 1`);
    `Undecided` (a `Refused`) where the floats cannot tell."""
    M = systems.mean_matrix(grammar, flat_rows(grammar, x), sparse=True)
    sizes, _ = systems.certified_expected_size(M, systems.blocks(grammar), limit=False)
    if sizes is None or not np.all(np.isfinite(sizes)):
        raise Refused(f"the flat law at x = {x:.12g} has no finite expected size: at or above the singular point")
    return sizes


def has_finite_derivations(grammar: Grammar) -> bool:
    """`Der(s)` is finite exactly when no component is cyclic (every rule is reachable, I.D2)."""
    return not any(comp.cyclic for comp in grammar.condensation)


def largest_size(grammar: Grammar) -> int | None:
    """The largest size of a derivation from the start when `Der(s)` is finite, else None."""
    longest = counting.largest_sizes(grammar)
    return None if longest is None else int(longest[grammar.start_index])


def derivation_count(grammar: Grammar) -> int | None:
    """`|Der(s)|` when finite, else None: `n(R) = Σ_p Π_S n(S)`, a rule after the rules it uses. `Refused` where the
    number has more than 100,000 digits."""
    from .sweep.finite import Total  # inside the function: the package `sweep` reads this module

    return Total(grammar).exact() if has_finite_derivations(grammar) else None


def singular_point(grammar: Grammar) -> float:
    """`x_G = sup{x : 𝒞_s(x) < ∞}`; `inf` when `Der(s)` is finite, else `singular_bracket(grammar).lo`:
    the largest parameter found at which the counting series is certified finite and subcritical (its
    Jacobian's radius certified below one). The flat law itself is installed only with the margin
    `CRITICAL_SLACK` (`counting_solution`), so at a linear wall it may be refused at this parameter."""
    if has_finite_derivations(grammar):
        return float("inf")
    bracket = singular_bracket(grammar)
    return bracket.settled(bracket.lo, bracket.hi)


def singular_bracket(grammar: Grammar) -> ConvergenceBracket:
    """The singular point as a certified bracket (checked under outward rounding): at `lo` the counting series has a checked
    supersolution and its Jacobian a checked radius below one (so `lo < x_G`, I.30(a)'s supersolution
    route); at `hi` it is certified infinite or its Jacobian's radius certified at least one. Doubling, then
    bisection to a relative `1e-10` on the certified verdict (`certify.bisect_convergence`; an undecided
    probe is never read as either side, and a band of them can leave the bracket wider). The probes are
    read in the engine's strict mode, not in the margin mode of the counting series: at a linear wall
    `1 − ρ(J)` is linear in `1 − x/x_G`, so a margin `ε` on the radius would put the bracket a relative
    `≈ ε` below `x_G`."""
    if has_finite_derivations(grammar):
        return ConvergenceBracket(math.inf, math.inf, True, True)
    lo, hi = 0.0, 1.0
    for _ in range(2100):
        verdict = decided(lambda x: _finite(grammar, x), hi)
        if verdict is False:
            break
        if verdict:
            lo = hi
        hi = 2 * hi
    return bisect_convergence(lambda x: not _finite(grammar, x), lo, hi, lambda a, b: b - a <= 1e-10 * b,
                       lo_certified=lo > 0, hi_certified=True)


def _finite(grammar: Grammar, x: float) -> bool:
    """The certified verdict "the counting series is finite at `x` with its Jacobian's radius below one"
    (`systems.log_least_solution` in strict mode; `Undecided` where neither side certifies)."""
    L = systems.log_least_solution(grammar, np.full(len(grammar.productions), np.log(x)), strict=True)
    return not np.any(np.isposinf(L))


def unit_expected_size(grammar: Grammar) -> float:
    """`n̄_U = Γ̄_𝟙(s)`: the unit base's expected size (equal shares, unit charge; I.D18)."""
    return priced.price(grammar, UnitCharge()).solved_charge[grammar.start]


def unit_parameter(grammar: Grammar) -> float:
    """The parameter rule (I.D18, I.29(d), I.30(b)): `x_U` with `n̄_s(x_U) = n̄_U`, strictly below the
    singular point; `1` when every derivation has one size.

    `n̄_s` increases continuously (I.29(d)) and is unbounded at a finite singular point (I.30(b)), so
    `n̄_U` is reached at exactly one `x_U < x_G`. When the floats reach it — `n̄_s` is certified at or
    above `n̄_U` at some parameter certified below the singular point — a doubling bracket holds the
    root of `1/n̄_s(x) − 1/n̄_U`, smooth and decreasing up to the singular point, and Brent's method
    closes it in a handful of counting-series solves.

    When they do not, the flat base is REFUSED (`Unrepresentable`, a `Refused`: a double-precision
    limit of this package, not a clause of the book), never replaced by another law. This is the case on real grammars whose start reaches the critical component with a
    tiny flat-law weight (the C and Java grammars of `grammars/real/`): `x_U` sits within a relative
    `1e-20` of the singular point, below the resolution of the doubles (`1.1e-16`), and the counting
    series there is within rounding of critical — a fixed point within `δ` of its fold has a checked
    supersolution only when `δ²` (roughly) exceeds the rounding, and the critical component's `1 − ρ`
    there is about `1e-11` (its expected size per entry about `1e11`) — so the normaliser the named-law install needs (I.35, step 1) cannot be certified. The
    refusal carries the certified facts: `n̄_s` at the largest parameter certified below the singular
    point (resolved to a relative `1e-13` against the first parameter refused) is short of `n̄_U`, so
    `x_U` lies in the unresolved band between them and the singular point. A flat law at an explicit
    parameter (`flat_law(g, x)`, `FlatBase(x)`) is still installed as asked. Every iteration here is a
    bisection or a doubling to a fixed resolution: it terminates.
    """
    target = unit_expected_size(grammar)
    one = _size_at(grammar, 1.0)
    if one is not None and abs(one - target) <= 1e-12 * max(1.0, target):
        return 1.0  # every derivation has one size (or n̄_U is met at 1 exactly)

    def gap(x: float) -> float | None:
        """`1/n̄_s(x) − 1/n̄_U`, decreasing in `x`; None at or above the singular point."""
        size = _size_at(grammar, x)
        return None if size is None else 1.0 / size - 1.0 / target

    lo, f_lo = 1.0, gap(1.0)
    for _ in range(2100):  # down to the smallest positive double: a finite search
        if f_lo is not None and f_lo > 0:
            break
        lo /= 2
        f_lo = gap(lo)
    else:
        raise Refused("no parameter below the singular point gives the flat law a finite expected size")
    hi, f_hi = lo, f_lo
    for _ in range(2100):
        if f_hi is None or f_hi <= 0:
            break
        hi *= 2
        f_hi = gap(hi)
    # pull the right end below the singular point: f_hi is None there; the bracket shrinks to resolution
    while f_hi is None and hi - lo > BISECTION_RTOL * hi:
        mid = 0.5 * (lo + hi)
        f_mid = gap(mid)
        if f_mid is None or f_mid <= 0:
            hi, f_hi = mid, f_mid
        else:
            lo, f_lo = mid, f_mid
    if f_hi is None:  # n̄_U is not reached at any parameter the floats certify (I.30(b): it is reached beyond)
        reached = 1.0 / (f_lo + 1.0 / target)
        raise Unrepresentable(
            f"the flat base cannot be installed in double precision: its parameter x_U (the flat law of "
            f"expected size n̄_U = {target:.6g}, the unit base's) lies strictly below the singular point "
            f"(I.30(b)) but beyond every parameter the floats certify. The largest certified parameter, "
            f"x = {lo:.15g}, gives the flat law the expected size {reached:.6g} < n̄_U; the parameter "
            f"x = {hi:.15g} (a relative {(hi - lo) / hi:.1e} further) is refused (the counting series is "
            f"certified infinite or within rounding of critical there, or its expected size undecided), "
            f"so x_U lies beyond x = {lo:.15g}, within rounding of the singular point, where the "
            f"normaliser is not certified (I.35, step 1). No other law is installed in its place: the flat "
            f"law at an explicit parameter is flat_law(g, x) or FlatBase(x) (at x = {lo:.15g} its expected "
            f"size is {reached:.6g}); the unit base is g.unit_base(). This is a double-precision limit of "
            f"the package: the book's flat base exists at every productive grammar (I.29(d))",
            target=target, reached=reached, parameter=lo, refused_at=hi)
    if f_hi == 0:
        return hi
    return float(brentq(gap, lo, hi, xtol=1e-300, rtol=4 * np.finfo(float).eps, maxiter=200))


def _size_at(grammar: Grammar, x: float) -> float | None:
    try:
        return float(expected_size(grammar, x)[grammar.start_index])
    except Refused:
        return None


def flat_law(grammar: Grammar, x: float | None = None, charge: Any = None):
    """The flat law at `x` (default `x_U`) as a priced grammar: the share vector the chart reads off it at the charge.

    The shares are `χ_γ^{-1}(ℙ_x)`, at the unit charge by default (I.29(b)); the pricing output then
    reproduces the flat rows. Refused at or above the singular point.
    """
    x = unit_parameter(grammar) if x is None else x
    spec = UnitCharge() if charge is None else charge
    gamma = require_data(spec, grammar, "flat_law", remedy="at a component-supplied charge the flat law "
                         "is a cut base: scfg.bases.FlatBase(x).build(grammar, charge) (V.D11)")
    installed = install_flat_law(grammar, x, gamma)  # the named-law install (I.35), in logarithms
    return priced.price(grammar, gamma, log_shares=installed.log_shares)


def log_law(P: Any) -> np.ndarray:
    """`ln P(p|R)` of a law given as a `ProductionMap` (its `.log` view when the pricing keeps the
    logarithms, so an entry below the smallest double keeps its digits), or as an array."""
    log = getattr(P, "log", None)
    if log is not None:
        return np.asarray(log, dtype=float)
    with np.errstate(divide="ignore", invalid="ignore"):
        return np.log(float_array(getattr(P, "array", P), "a law"))


def is_flat(grammar: Grammar, P: Any, tol: float = 1e-9) -> bool:
    """Whether a law is uniform within every size: every derivation of a size equally likely from every rule.

    Two sufficient tests, either one enough. (1) The rows telescope: `ln P(p|R) = ln x + Σ_S c_p(S) ln φ_S −
    ln φ_R` is solvable, so `P(τ) = x^{|τ|}/φ_s` along every derivation (I.29(c)); the flat law at any
    parameter passes. The system is sparse (`productions × (rules + 1)`) and solved in the least-squares
    sense; the residual, relative to the largest log entry (thousands of nats on a large grammar), decides
    at `tol`. (2) Every rule has at most one derivation of each size (`one_derivation_per_size`, decided
    exactly), so every law with no zero entry is uniform within every size: W-V.20's base
    (`S → e | ⟨T⟩`, `T → ⟨T⟩ | c`) passes by (2) though its rows do not telescope. A law passing either test
    is what the sweep's exact route needs.
    """
    b = log_law(P)
    refuse_nan(b, "is_flat: the law", tuple(grammar.production_positions))
    if b.shape != (len(grammar.productions),):
        raise InvalidArgument(f"is_flat reads a law, one value per production ({len(grammar.productions)}), "
                              f"got shape {b.shape}")
    if not np.all(np.isfinite(b)):
        return False
    n_p, n_r = len(b), len(grammar.rules)
    C = sp.csr_matrix(grammar.references(), dtype=float)
    minus_own = sp.csr_matrix((-np.ones(n_p), (np.arange(n_p), grammar.prod_rule)), shape=(n_p, n_r))
    A = sp.hstack([C + minus_own, sp.csr_matrix(np.ones((n_p, 1)))]).tocsr()
    sol = spla.lsqr(A, b, atol=1e-14, btol=1e-14, iter_lim=20 * (n_r + 1))[0]
    scale = max(1.0, float(np.max(np.abs(b))))  # log rows span thousands of nats on a large grammar
    if bool(np.max(np.abs(A @ sol - b)) <= tol * scale):
        return True
    return one_derivation_per_size(grammar)


ONE_PER_SIZE_TERMS = 200_000  # the most finite sizes one rule's series may list before the test gives up (False)


def one_derivation_per_size(grammar: Grammar) -> bool:
    """Whether every rule has at most one derivation of each size, decided exactly.

    Each rule's size series `Σ_n d_n(R) z^n` is built bottom-up over the condensation as a set of finite
    sizes and a set of progressions `{c + tL : t ≥ 0}`, each size counted once; the answer is False as soon
    as a coefficient reaches two. A branching component, a rule of a cyclic component with two stays, a
    stay whose other children do not have exactly one derivation, and an exit or a production with two
    children of infinitely many sizes each make the counts grow, so each answers False at once. A linear
    component with one stay per rule is one cycle of `L` nodes (the stays' subtrees counted in); a rule of
    it reads `N(z)/(1 − z^L)`, `N` its exits' finite sizes shifted along the cycle, which has counts at
    most one exactly when no two of them, nor two progressions anywhere, meet. Since every rule is
    reachable and productive, a size with two derivations at any rule gives one at the start, so the test
    is the same from the start alone. Gives up (False, never a wrong True) past `ONE_PER_SIZE_TERMS` sizes.
    """
    C = sp.csr_matrix(grammar.references())
    children = [list(zip(C.indices[C.indptr[k]:C.indptr[k + 1]].tolist(), C.data[C.indptr[k]:C.indptr[k + 1]].tolist()))
                for k in range(len(grammar.productions))]
    by_rule: list[list[int]] = [[] for _ in grammar.rules]
    for k, r in enumerate(grammar.prod_rule):
        by_rule[int(r)].append(k)
    series: dict[int, tuple[frozenset, frozenset]] = {}  # rule -> (finite sizes, progressions (c, L))

    def product(k: int, skip: int | None = None) -> tuple[frozenset, frozenset] | None:
        """The size series of production `k` (one node, times its children's series), leaving out one
        reference to rule `skip`; None when its counts grow."""
        fin, prog = frozenset({1}), frozenset()
        left = skip
        for S, c in children[k]:
            for _ in range(int(c)):
                if left == S:
                    left = None
                    continue
                f2, p2 = series[S]
                if prog and p2:
                    return None  # two children of infinitely many sizes: the counts grow
                if len(fin) * max(1, len(f2)) > ONE_PER_SIZE_TERMS:
                    return None
                sums = [a + b for a in fin for b in f2]
                if len(set(sums)) < len(sums):
                    return None
                new_prog = [(c0 + a, L) for (c0, L) in p2 for a in fin] + [(c0 + b, L) for (c0, L) in prog for b in f2]
                fin, prog = frozenset(sums), frozenset(new_prog)
                if len(new_prog) != len(prog):
                    return None
        return fin, prog

    def merged(parts: list[tuple[frozenset, frozenset]]) -> tuple[frozenset, frozenset] | None:
        """The sum of series, None when two of them share a size."""
        fin: list[int] = [a for f, _ in parts for a in f]
        prog: list[tuple[int, int]] = [q for _, p in parts for q in p]
        if len(set(fin)) < len(fin) or len(set(prog)) < len(prog):
            return None
        for i, (c1, L1) in enumerate(prog):
            for c2, L2 in prog[i + 1:]:
                if (c1 - c2) % math.gcd(L1, L2) == 0:
                    return None  # two progressions meet (Chinese remainder theorem)
            if any(a >= c1 and (a - c1) % L1 == 0 for a in fin):
                return None
        return frozenset(fin), frozenset(prog)

    for comp in grammar.condensation:
        rules = list(comp.rules)
        if comp.kind == "branching":
            return False
        if comp.kind == "acyclic":
            R = rules[0]
            parts = [product(k) for k in by_rule[R]]
            if any(x is None for x in parts):
                return False
            out = merged(parts)
            if out is None:
                return False
            series[R] = out
            continue
        inside = set(rules)
        nxt, weight, exits = {}, {}, {}
        for R in rules:
            stays = [k for k in by_rule[R] if any(S in inside for S, _ in children[k])]
            if len(stays) != 1:
                return False  # two stays: two closed walks, the counts grow
            k = stays[0]
            target = next(S for S, _ in children[k] if S in inside)
            side = product(k, skip=target)  # the stay's node and its other children
            if side is None or side[1] or len(side[0]) != 1:
                return False  # a side child with other than one derivation: the counts grow
            nxt[R], weight[R] = target, next(iter(side[0]))
            ex = [product(k2) for k2 in by_rule[R] if k2 != k]
            if any(x is None or x[1] for x in ex):
                return False  # an exit of infinitely many sizes, repeated along the cycle: the counts grow
            exits[R] = [a for x in ex for a in x[0]]
        L = sum(weight.values())
        for R in rules:
            numerator, shift, Q = [], 0, R
            for _ in rules:
                numerator += [shift + a for a in exits[Q]]
                shift += weight[Q]
                Q = nxt[Q]
            out = merged([(frozenset(), frozenset((a, L) for a in numerator))]) if len(set(numerator)) == len(numerator) else None
            if out is None:
                return False
            series[R] = out
    return True

