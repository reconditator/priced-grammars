"""Points of the natural domain (II.53(a)–(c)): a log-weight table's tree total, where it lies, the gauge.

A piece of `domain` (its module docstring is the mathematics and says how each verdict is certified;
`domain` re-exports every public name here): `log_tree_total`, `classify` and `DomainPoint` (outside,
interior, boundary, undecided; the face at `−∞`), the exact boundary route for a proper rational row table,
and the gauge (`potential_shift`, `gauge_potential`, `normal_form`, `quotient_dimension`). The tables'
readers (`_table`, `_start`, `_reach`, `_components`, `_solve`, `_gauge_matrix`) are shared with the lines
(`domain_line`).

## Implements
II.53(a), (b), (c) (see `domain`).

## Scope
As `domain`: floating point with certified verdicts; the boundary is decided only on the exact route; the
gauge test is a linear solve checked within rounding.
"""

from __future__ import annotations

import math
from collections.abc import Mapping
from dataclasses import dataclass
from fractions import Fraction
from typing import Any

import numpy as np
import scipy.sparse as sp
from scipy.sparse.linalg import lsqr

from . import named, systems
from .certify import certify_radius, strong_components
from .errors import InvalidArgument, NotProductive, Refused, Undecided, UnknownName
from .grammar import Grammar, NamedArray
from .graph import reachable
from .maps import float_array, refuse_nan

KINDS = ("outside", "interior", "boundary", "undecided")
PROPER = 1e-12  # a table whose rows of e^θ sum to one within this is read as the logarithm of a law
GAUGE_ROUNDING = 64.0  # the gauge test's slack, in units of the rounding of its terms (implementation choice)
EXACT_BLOCK = 64  # the exact boundary route eliminates blocks of at most this many rules


# -- tables ---------------------------------------------------------------------------------------------


def _table(grammar: Grammar, theta: Any, what: str = "the log-weight table", allow_zero: bool = False) -> np.ndarray:
    """One log-weight per production: an array over `grammar.productions`, a `{(rule, i): θ}` mapping
    naming every production, or a production map held in logs (its `.log`, e.g. a pricing's
    `probabilities`: the table `ln P`)."""
    n = len(grammar.productions)
    log = getattr(theta, "log", None)
    if log is not None and not callable(log):  # a production map held in logs: its logarithms
        values = np.array(log, dtype=float).ravel()
    elif hasattr(theta, "array"):
        raise InvalidArgument(f"{what}: a production map without logarithms is ambiguous; pass its .log, or "
                              "np.log of its .array for the log of a row table")
    elif isinstance(theta, Mapping):
        missing = [p.key for p in grammar.productions if p.key not in theta]
        if missing:
            raise InvalidArgument(f"{what}: no value for the production(s) {missing[:6]}")
        _known(grammar, theta, what)
        values = float_array([theta[p.key] for p in grammar.productions], what)
    else:
        values = float_array(theta, what).ravel()
    if values.shape != (n,):
        raise InvalidArgument(f"{what}: one value per production ({n}) is needed, got shape {values.shape}")
    bad = np.flatnonzero(np.isnan(values) | (values == np.inf))
    if bad.size:
        raise InvalidArgument(f"{what}: every log-weight must be a real number (−inf for a zero weight); production "
                              f"{grammar.productions[bad[0]].key} has {values[bad[0]]}")
    if not allow_zero and np.any(np.isneginf(values)):
        raise InvalidArgument(f"{what}: a point of the domain has a real log-weight at every production; a zero "
                              "weight is a point of the face at −∞ (pass it to `classify`)")
    return values


def _known(grammar: Grammar, table: Mapping, what: str) -> None:
    """Refuse a key of the caller's `table` that is no production of `grammar`."""
    for key in table:
        if key not in grammar.production_positions:
            raise UnknownName(key, grammar.production_positions, f"production in {what}")


def _start(grammar: Grammar, start: str | None) -> int:
    return grammar.start_index if start is None else grammar.rule_index(start)


def _reach(grammar: Grammar, s: int) -> np.ndarray:
    return reachable(grammar.C_sparse, grammar.prod_rule, len(grammar.rules), s)


def _components(grammar: Grammar, reach: np.ndarray) -> list:
    """The cyclic components the start reaches, bottom-up."""
    return [c for c in grammar.condensation if c.cyclic and reach[c.rules[0]]]


def _solve(grammar: Grammar, theta: np.ndarray, s: int, strict: bool = False) -> systems.LeastSolution:
    return systems.certified_least_solution(grammar, theta, strict=strict, targets=[s])


# -- the tree total and where a table lies (II.53(a), (c)) --------------------------------------------


@dataclass(frozen=True, eq=False)
class DomainPoint:
    """Where a log-weight table lies (`classify`).

    - `kind`: "outside" (`Z_s = ∞`), "interior" (the named rows are safe), "boundary" (in `D_s`, the named
      rows critical) or "undecided" (the floats cannot place it: within rounding of the boundary).
    - `log_total`: `ln Z_s(θ)` (`inf` outside, `nan` undecided); `log_total_bracket` its certified bracket.
    - `log_rows`: the named rows' logarithms at every production of a rule the start reaches (`nan`
      elsewhere); None outside or undecided.
    - `proper`: `e^θ` is a proper row table (θ is the logarithm of a law `P`, within `PROPER`).
    - `conditioned`: for a proper table, True when `P` is certified supercritical (its mean matrix on the
      rules the start reaches has spectral radius above one): it does not finish with probability one,
      `q_s < 1`, and the table names `P` conditioned on finishing, not `P` (II.53(c), I.31(a)). False when
      that radius is certified below one (or `P` critical, on the exact route); None where the floats cannot
      tell, and for a table that is not proper.
    - `face`: the table had zero weights; it was read on its support skeleton `grammar` (`kept`: the
      positions of its productions in the input grammar).
    - `grounds`: how the kind was certified, in words; `grammar`, `start` the skeleton read.
    """

    kind: str
    log_total: float
    log_total_bracket: tuple[float, float]
    log_rows: np.ndarray | None
    proper: bool
    conditioned: bool | None
    grounds: str
    grammar: Grammar
    start: str
    face: bool = False
    kept: np.ndarray | None = None

    @property
    def total(self) -> float:
        """`Z_s(θ)`."""
        with np.errstate(over="ignore"):
            return float(np.exp(self.log_total))

    @property
    def rows(self):
        """The named rows as a production map (None when there are none)."""
        if self.log_rows is None:
            return None
        return self.grammar.production_map(np.exp(self.log_rows))


def log_tree_total(grammar: Grammar, theta: Any, start: str | None = None) -> float:
    """`ln Z_s(θ)`, the logarithm of the tree total `Σ_{τ∈Der(s)} exp⟨θ, N(τ)⟩` (II.53(a)).

    `+inf` outside the natural domain. The certified least solution of the tree system (I.33); `Undecided`
    where the floats cannot tell finite from infinite (within rounding of a critical point).
    """
    s = _start(grammar, start)
    return float(_solve(grammar, _table(grammar, theta), s).log[s])


def classify(grammar: Grammar, theta: Any = None, start: str | None = None, *, rows: Any = None) -> DomainPoint:
    """Where the log-weight table `θ` lies in the natural domain `D_s` (II.53(c)): outside, interior
    (safe), boundary (critical), or undecided, with its tree total and named rows.

    `rows`: instead of `θ`, a proper row table `Q` (`{(rule, i): q}`, an array, a production map; floats are
    read as the exact rationals they are, `Fraction`s as given), classified at `θ = ln Q` with the exact
    boundary route of the module doc: a critical `Q` is certified on the boundary with `Z ≡ 1`. Both `θ` and
    `rows=Q`: `θ` is read in the gauge orbit of `ln Q` (`gauge_potential`, within rounding; refused when it is
    not there): it lies where `ln Q` lies, names `Q`, and its tree total is `e^{c(s)} Z_s(ln Q)` (II.53(b)). A table with
    zero weights (`−inf`) is a point of the face at `θ = −∞` on those productions: it is classified on its
    support skeleton, preconditioned at the start (II.53(c), the face clause; `named.install_named_law`
    reads it the same way). The named rows of an interior or boundary table enter a grammar only by the
    chart (`named.install_named_law`, `slice_tilt`); nothing is installed here.
    """
    exact = None
    if rows is not None:
        exact = _exact_rows(grammar, rows)
        with np.errstate(divide="ignore"):
            log_q = np.log(np.array([float(q) for q in exact]))
        if theta is not None:
            return _in_orbit(grammar, _table(grammar, theta), exact, log_q, start)
        theta = log_q
    elif theta is None:
        raise InvalidArgument("classify needs a log-weight table (theta) or a row table (rows=)")
    theta = _table(grammar, theta, allow_zero=True)
    s_name = grammar.rules[_start(grammar, start)]
    if np.all(np.isfinite(theta)):
        return _classify(grammar, theta, s_name, exact)
    try:  # the face at −∞: the support skeleton, preconditioned at the start (I.D13, I.23(b))
        support, kept = _support(grammar, np.isfinite(theta), s_name)
    except NotProductive as err:
        return DomainPoint("outside", -math.inf, (-math.inf, -math.inf), None, False, None,
                           f"no derivation of positive weight from the start on the support ({err}): Z_s = 0 "
                           "names no law", grammar, s_name, face=True)
    point = _classify(support, theta[kept], s_name, None if exact is None else [exact[k] for k in kept])
    return DomainPoint(point.kind, point.log_total, point.log_total_bracket, point.log_rows, point.proper,
                       point.conditioned, point.grounds + "; read on the support skeleton (the face at −∞)",
                       support, s_name, face=True, kept=kept)


def _in_orbit(grammar: Grammar, theta: np.ndarray, exact: list[Fraction], log_q: np.ndarray,
              start: str | None) -> DomainPoint:
    """`θ` in the gauge orbit of `ln Q`: classified as `ln Q`, its total shifted by the potential at the start."""
    if not np.all(np.isfinite(log_q)):
        raise InvalidArgument("classify(theta, rows=Q) reads a strictly positive row table Q")
    c = gauge_potential(grammar, log_q, theta, start)
    if c is None:
        raise Refused("classify(theta, rows=Q): theta is not in the gauge orbit of ln Q (no rule potential carries "
                      "one to the other, II.53(b))")
    s_name = grammar.rules[_start(grammar, start)]
    point = _classify(grammar, log_q, s_name, exact)
    shift = float(c.array[grammar.rule_index(s_name)])
    lo, hi = point.log_total_bracket
    proper = _proper(grammar, theta, _reach(grammar, grammar.rule_index(s_name)))
    return DomainPoint(point.kind, point.log_total + shift, (lo + shift, hi + shift), point.log_rows, proper,
                       _conditioned(grammar, theta, _reach(grammar, grammar.rule_index(s_name))) if proper else None,
                       point.grounds + f"; theta is ln Q shifted by a rule potential (c(start) = {shift!r}, II.53(b))",
                       grammar, s_name)


def _proper(g: Grammar, theta: np.ndarray, reach: np.ndarray) -> bool:
    """Whether `e^θ` is a proper row table on the reached rules (each row sums to one within `PROPER`)."""
    with np.errstate(over="ignore"):
        row_sums = np.bincount(g.prod_rule, np.exp(theta), minlength=len(g.rules))
    return bool(np.all(np.abs(row_sums[reach] - 1.0) <= PROPER))


def _conditioned(g: Grammar, theta: np.ndarray, reach: np.ndarray) -> bool | None:
    """Whether the law with the rows `e^θ` (proper within `PROPER`) is supercritical on the reached rules,
    certified for every table within that tolerance; None where it is not certified either way. The tree
    total cannot say it: at rows short of one by a rounding it is below one at a subcritical law too."""
    rows = np.where(reach[g.prod_rule], np.exp(theta), 0.0)
    cert = certify_radius(systems.mean_matrix(g, rows, sparse=True), entry_error=2 * PROPER)
    return None if cert.undecided else cert.infinite


def _support(grammar: Grammar, keep: np.ndarray, start: str) -> tuple[Grammar, np.ndarray]:
    if start == grammar.start:
        return grammar.restricted(keep)
    rules: dict[str, list] = {name: [] for name in grammar.rules}
    origin = {}
    for pos, p in enumerate(grammar.productions):
        if keep[pos]:
            origin[(p.rule, len(rules[p.rule]))] = pos
            rules[p.rule].append((p.body, {"cost": p.cost, "label": p.label}))
    support = Grammar(rules, start=start)
    return support, np.array([origin[p.key] for p in support.productions], dtype=int)


def _classify(g: Grammar, theta: np.ndarray, start: str, exact: list | None) -> DomainPoint:
    s = g.rule_index(start)
    reach = _reach(g, s)
    on = reach[g.prod_rule]
    proper = _proper(g, theta, reach)
    if exact is not None:
        verdict = _exact_verdict(g, exact, reach)
        if verdict is not None:
            kind, grounds = verdict
            log_rows = np.where(on, theta, np.nan)
            return DomainPoint(kind, 0.0, (0.0, 0.0), log_rows, True, False, grounds, g, start)
    try:
        sol = _solve(g, theta, s)
    except Undecided as err:
        return DomainPoint("undecided", math.nan, (-math.inf, math.inf), None, proper, None,
                           f"the floats cannot tell the tree total finite or infinite: the table is within rounding "
                           f"of the boundary of D_s (a critical table, or one just outside); a proper rational row "
                           f"table is decided exactly by classify(..., rows=Q) ({err})", g, start)
    value, upper, lower = float(sol.log[s]), float(sol.upper[s]), float(sol.lower[s])
    if value == math.inf:
        return DomainPoint("outside", math.inf, (lower, math.inf), None, proper, None,
                           "the tree total is certified infinite (a checked growth vector)", g, start)
    if value == -math.inf:
        return DomainPoint("outside", -math.inf, (-math.inf, -math.inf), None, proper, None,
                           "no derivation of positive weight from the start: Z_s = 0 names no law", g, start)
    log_rows = np.where(on, named.log_named_rows(g, theta, np.where(reach, sol.log, 0.0)), np.nan)
    conditioned = _conditioned(g, theta, reach) if proper else None
    radius = sol.radius[reach]
    if np.all(radius < 1.0):
        return DomainPoint("interior", value, (lower, upper), log_rows, proper, conditioned,
                           "the tree system's Jacobian at the total has certified radius below one: the named rows "
                           "are subcritical (I.35(c))", g, start)
    verdict = named.size_verdict(g, np.where(on, theta, -math.inf), sol)
    if verdict is not None:
        return DomainPoint("interior", value, (lower, upper), log_rows, proper, conditioned,
                           f"Z is finite at x·e^θ, x = {verdict.x!r} > 1 (a checked post-fixed point; I.35(c))", g, start)
    try:
        strict = _solve(g, theta, s, strict=True)
        if np.all(np.isfinite(strict.log[reach])):
            return DomainPoint("interior", value, (lower, upper), log_rows, proper, conditioned,
                               "a checked supersolution with the Jacobian's radius below one (strict)", g, start)
    except Undecided:
        pass
    return DomainPoint("undecided", value, (lower, upper), log_rows, proper, conditioned,
                       "the tree total is finite but the floats cannot tell the named rows subcritical from critical: "
                       "the table is within rounding of the boundary; a proper rational row table is decided "
                       "exactly by classify(..., rows=Q)", g, start)


# -- the exact boundary route: a proper rational row table ------------------------------------------------


def _exact_rows(grammar: Grammar, rows: Any) -> list[Fraction]:
    """A row table read as exact rationals, one per production (floats are the rationals they are)."""
    n = len(grammar.productions)
    if isinstance(rows, Mapping):
        missing = [p.key for p in grammar.productions if p.key not in rows]
        if missing:
            raise InvalidArgument(f"the row table: no value for the production(s) {missing[:6]}")
        _known(grammar, rows, "the row table")
        values = [rows[p.key] for p in grammar.productions]
    else:
        values = list(np.asarray(getattr(rows, "array", rows), dtype=object).ravel())
    if len(values) != n:
        raise InvalidArgument(f"the row table: one value per production ({n}) is needed, got {len(values)}")
    out = []
    for p, q in zip(grammar.productions, values):
        try:
            frac = q if isinstance(q, Fraction) else Fraction(q)
        except (TypeError, ValueError, OverflowError) as err:
            raise InvalidArgument(f"the row table: production {p.key} has {q!r}, not a real number") from err
        if frac < 0:
            raise InvalidArgument(f"the row table: production {p.key} has {q!r}, a negative number")
        out.append(frac)
    return out


def _exact_verdict(g: Grammar, Q: list[Fraction], reach: np.ndarray) -> tuple[str, str] | None:
    """For a proper, strictly positive rational `Q` on the reach: ("interior", …) when every block of its
    mean matrix has radius below one (certified), ("boundary", …) when every block is below or exactly at
    one and some block is at one (a rational positive eigenvector at one); None otherwise (supercritical, not
    proper, not positive, or not decided), the float route then reads the table."""
    rule_of = g.prod_rule
    on = np.flatnonzero(reach[rule_of])
    if any(Q[p] <= 0 for p in on):
        return None
    sums: dict[int, Fraction] = {}
    for p in on:
        sums[int(rule_of[p])] = sums.get(int(rule_of[p]), Fraction(0)) + Q[p]
    if any(v != 1 for v in sums.values()):
        return None
    C = g.C_sparse.tocsr()
    entries: dict[tuple[int, int], Fraction] = {}
    for p in on:
        for k in range(C.indptr[p], C.indptr[p + 1]):
            key = (int(rule_of[p]), int(C.indices[k]))
            entries[key] = entries.get(key, Fraction(0)) + Q[p] * int(round(C.data[k]))
    size = len(g.rules)
    if not entries:
        return "interior", "a proper strictly positive table on finitely many derivations: Q is safe, Z ≡ 1"
    rows_i = [i for i, _ in entries]
    cols_i = [j for _, j in entries]
    S = sp.csr_matrix(([float(v) for v in entries.values()], (rows_i, cols_i)), shape=(size, size))
    at_one = False
    for block in strong_components(S):
        block = np.asarray(block)
        sub = S[block][:, block]
        if sub.nnz == 0:
            continue
        cert = certify_radius(sub)
        if cert.finite:
            continue
        if cert.infinite or len(block) > EXACT_BLOCK:
            return None
        if not _unit_eigenvector(entries, [int(b) for b in block]):
            return None
        at_one = True
    if at_one:
        return "boundary", ("a proper strictly positive rational table whose mean matrix has radius exactly one (a "
                            "rational positive eigenvector at one, the other blocks certified below): Q is critical, "
                            "finishes with probability one, Z ≡ 1, and ln Q names Q on the boundary of D_s (II.53(c))")
    return "interior", "a proper strictly positive table with certified radius below one: Q is safe, Z ≡ 1, ln Q names Q"


def _unit_eigenvector(entries: dict[tuple[int, int], Fraction], block: list[int]) -> bool:
    """Whether the block `B` of the exact mean matrix has a positive vector `v` with `B v = v` (exactly,
    by Gaussian elimination of `B − I` in fractions): then `ρ(B) = 1` (Perron–Frobenius, `B` irreducible)."""
    index = {r: k for k, r in enumerate(block)}
    n = len(block)
    A = [[Fraction(0)] * n for _ in range(n)]
    for (i, j), v in entries.items():
        if i in index and j in index:
            A[index[i]][index[j]] += v
    for k in range(n):
        A[k][k] -= 1
    pivots: list[int] = []
    row = 0
    for col in range(n):
        piv = next((r for r in range(row, n) if A[r][col] != 0), None)
        if piv is None:
            continue
        A[row], A[piv] = A[piv], A[row]
        inv = 1 / A[row][col]
        A[row] = [x * inv for x in A[row]]
        for r in range(n):
            if r != row and A[r][col] != 0:
                factor = A[r][col]
                A[r] = [a - factor * b for a, b in zip(A[r], A[row])]
        pivots.append(col)
        row += 1
    free = [c for c in range(n) if c not in pivots]
    if len(free) != 1:  # an irreducible block at radius one has a one-dimensional eigenspace
        return False
    v = [Fraction(0)] * n
    v[free[0]] = Fraction(1)
    for r, col in enumerate(pivots):
        v[col] = -A[r][free[0]]
    if all(x < 0 for x in v):
        v = [-x for x in v]
    if not all(x > 0 for x in v):
        return False
    for i in range(n):  # the check itself, exactly: (B v)_i = v_i
        total = sum((entries.get((block[i], block[j]), Fraction(0)) * v[j] for j in range(n)), Fraction(0))
        if total != v[i]:
            return False
    return True


# -- the gauge (II.53(b)) ---------------------------------------------------------------------------------


def potential_shift(grammar: Grammar, c: Any) -> np.ndarray:
    """The rule potential `c` as a table: `c(R_p) − Σ_{references of p} c(S)` at every production (II.53(b)).

    Adding it to a table changes no named law: the tree totals become `e^{c(R)} Z(R)`."""
    c = _rule_values(grammar, c, "the potential")
    return c[grammar.prod_rule] - np.asarray(grammar.C_sparse @ c).ravel()


def gauge_potential(grammar: Grammar, theta1: Any, theta2: Any, start: str | None = None) -> NamedArray | None:
    """The rule potential `c` with `θ₂ = θ₁ + c(R_p) − Σ_{references of p} c(S)`, or None when there is none
    (II.53(b), the gauge): two tables of the natural domain name one law from the start exactly when
    such a `c` exists.

    Read on the productions of the rules the start reaches (a production it does not reach can change
    freely); `c` is `nan` at the other rules. On a productive grammar the potential is unique. A linear
    solve, its residual checked against the rounding of its terms (`GAUGE_ROUNDING`): a test within
    rounding, not an exact one.
    """
    t1, t2 = _table(grammar, theta1, "the first table"), _table(grammar, theta2, "the second table")
    s = _start(grammar, start)
    rules, prods, A = _gauge_matrix(grammar, _reach(grammar, s))
    delta = t2[prods] - t1[prods]
    if len(rules) <= 2000:
        c, *_ = np.linalg.lstsq(A.toarray(), delta, rcond=None)
    else:
        c = lsqr(A, delta, atol=1e-15, btol=1e-15, iter_lim=50 * len(rules))[0]
    residual = A @ c - delta
    scale = np.abs(t1[prods]) + np.abs(t2[prods]) + abs(A) @ np.abs(c) + 1.0
    if np.any(np.abs(residual) > GAUGE_ROUNDING * np.finfo(float).eps * scale * (np.diff(A.indptr) + 2)):
        return None
    out = np.full(len(grammar.rules), np.nan)
    out[rules] = c
    return grammar.rule_map(out)


def _gauge_matrix(g: Grammar, reach: np.ndarray) -> tuple[np.ndarray, np.ndarray, sp.csr_matrix]:
    """The reached rules, the reached productions and the matrix `A` of the rule potentials on them:
    `(A c)_p = c(R_p) − Σ_S c_p(S) c(S)`, so `A c` is `potential_shift(c)` on the reached productions."""
    rules = np.flatnonzero(reach)
    prods = np.flatnonzero(reach[g.prod_rule])
    position = np.full(len(g.rules), -1)
    position[rules] = np.arange(len(rules))
    E = sp.csr_matrix((np.ones(len(prods)), (np.arange(len(prods)), position[g.prod_rule[prods]])),
                      shape=(len(prods), len(rules)))
    return rules, prods, (E - g.C_sparse[prods][:, rules]).tocsr()


def normal_form(grammar: Grammar, theta: Any, start: str | None = None) -> np.ndarray:
    """The log of the named rows, `θ(p) + Σ_S c_p(S) ln Z(S) − ln Z(R)`: the table of the gauge orbit of `θ`
    whose tree totals are all one (II.53(b), (c)); `nan` at the productions of rules the start does not
    reach.

    It is `θ` shifted by the potential `−ln Z`. Refused outside the natural domain ("normaliser infinite");
    read through `named.log_tree_total` and `named.log_named_rows`.
    """
    theta = _table(grammar, theta)
    s = _start(grammar, start)
    reach = _reach(grammar, s)
    sol = named.log_tree_total(grammar, theta, "the table's named law", solution=_solve(grammar, theta, s))
    rows = named.log_named_rows(grammar, theta, np.where(reach, sol.log, 0.0))
    return np.where(reach[grammar.prod_rule], rows, np.nan)


def quotient_dimension(grammar: Grammar, start: str | None = None) -> int:
    """`Σ_R (n_R − 1)` over the rules the start reaches: the dimension of the log-weight tables modulo the
    rule potentials, the dimension of the share simplices (II.53(b))."""
    reach = _reach(grammar, _start(grammar, start))
    return int(np.sum(grammar.n[reach] - 1))


def _rule_values(grammar: Grammar, values: Any, what: str) -> np.ndarray:
    if isinstance(values, Mapping):
        missing = [r for r in grammar.rules if r not in values]
        if missing:
            raise InvalidArgument(f"{what}: no value for the rule(s) {missing[:6]}")
        for r in values:
            grammar.rule_index(r)  # a key that names no rule is refused
        values = [values[r] for r in grammar.rules]
    out = float_array(getattr(values, "array", values), what).ravel()
    if out.shape != (len(grammar.rules),):
        raise InvalidArgument(f"{what}: one value per rule ({len(grammar.rules)}) is needed, got {out.shape}")
    refuse_nan(out, what, grammar.rules)
    return out


__all__ = [
    "DomainPoint", "classify", "gauge_potential", "log_tree_total", "normal_form", "potential_shift",
    "quotient_dimension",
]
