"""Systems on a skeleton: the least solution of its positive polynomial systems, and the solves in `I − M`.

Two kinds of system recur through the whole program, and each is solved once, in this engine.

**Linear: the resolvent of a mean matrix** (`linear.py`, re-exported here). For one value per
production `rows(p)`, `M(R, S) = Σ_{p∈R} rows(p) c_p(S)` (`mean_matrix`); when `ρ(M) < 1` every
expectation over derivations is a solve of `(I − M) x = b` (`resolvent_solve`, `neumann`,
`visitation`, `expected_size` with the sign check of I.20(a)), block by block over the condensation;
`below_one` decides `ρ(B) < 1` for one block by a single solve (the M-matrix test).

**Polynomial: the least solution.** Every sum over derivations of a product of per-node
coefficients is the least solution in `[0, ∞]` of

    x(R) = Σ_{p∈R} a_p Π_S x(S)^{c_p(S)},        a_p ≥ 0,

read at different coefficients: `a_p = x` (the counting series, I.D18), `a_p = P(p|R)^k` (the powered
system `Y_k`, II.11(a)), `a_p = P(p|R)^α Q(p|R)^{1−α}` (the two-law system, II.28(c)), `a_p =
P(p|R)^β e^{−z B(p)}` (II.D19, II.56(d)), `a_p = e^{−θγ(p)}` (the charge-graded counting sequence, II.D20, II.56(e)), and `a_p = Q(p|R)` with
the masked productions at zero (the probability that a derivation uses only kept productions,
VII.D8). `log_least_solution` takes `ln a_p` (`-inf` for a zero coefficient) and returns `ln x(R)`:
`-inf` where no derivation has a positive product, `+inf` where the sum diverges, so sums far beyond
the range of a double keep their digits. (That the sums are the least solution, reached by Kleene
iteration from zero, is `PricedGrammars.TreeSystem.treeStep_treeTotal` and `PricedGrammars.TreeSystem.treeTotal_eq_iSup_iterate`.) It works component by component, bottom-up through the
condensation:
- a rule with no derivation through positive coefficients is zero (the productivity gate run on the
  productions with `a_p > 0`), and its productions drop out of every other rule's sum;
- a rule that references an infinite rule is infinite (every term is positive, every rule finishes);
- an acyclic rule is its finite sum (a log-sum-exp);
- on a cyclic component, plain iterations from zero (in logs), each rounded DOWN, until every value is
  positive (one per stage of the productivity gate) give a point `x₀ ≤ f(x₀) ≤ μf`, certified
  (`_anchor`). In the coordinates `y = x/x₀` Newton's method `y ← y + (I − J)^{-1}(f(y) − y)` then
  runs from `y = 1`. From such a point the exact Newton iterates rise monotonically to a finite
  least solution `μf` (I.34(e), whose condition, radius below one at every iterate, holds by itself on
  a strongly connected system until `μf` is reached; Esparza, Kiefer and Luttenberger, "Newtonian
  program analysis", J. ACM 2010), and at every point below a finite `μf` the tree Jacobian (I.D20)
  has spectral radius at most one on every set of rules where the totals are finite (I.34(b)), strictly
  below one where the point is strictly below them (I.34(d)); the witness I.34(c) has radius exactly
  one at `μf` itself; an iterate with `ρ(J) ≥ 1` (read from the step's factorisation: `(I − J) u = 1` has `u > 0`
  exactly when `ρ(J) < 1`), or a ratio `y` past `OVERFLOW`, reads infinite.
**Every verdict is then certified under outward rounding (`polycert`).** A finite answer by a checked
supersolution `b ≥ μf` (`T(b) ≤ b` under outward rounding), with a checked subsolution below for the
lower end of the bracket; an infinite one by a certified ascent from below ending in a checked growth
vector. Each component's coefficients carry the brackets of the components below. When neither
checks, `Undecided` is raised with the numbers — at a critical system (`ρ(J(μf)) = 1`), and within
about `2e-8` of one in the Jacobian's radius, where no float supersolution can beat the curvature.
A caller that must not read a critical system as finite passes `critical=ε` (or `strict=True`, `ε =
0`): a finite verdict then also needs the Jacobian's radius at `b` certified below `1 − ε`, and a
radius at least `1 − ε` certified at a point below `μf` reads infinite (the counting series at the
singular point, I.30; the escort's and the maximum-entropy law's abscissae of convergence, II.38(b), II.37). Every
caller that locates a boundary (an abscissa of convergence, a root, the singular point) bisects on these verdicts and
steps around an undecided probe (`certify.bisect_convergence`).

`cheapest` is the min-plus counterpart: `Γ_min(R) = min_p (γ(p) + Σ_S c_p(S) Γ_min(S))`, the least
accumulated charge of a derivation from `R` (II.D20).

The one system NOT solved here is the finishing probability of a supercritical law (I.31): it is the
same least solution at `a_p = Q(p|R)`, but its complement `e = 1 − q` is read near `q = 1`, where the
least solution in logs keeps `ln q` to a relative `1e-14` and so `e` only to an absolute `1e-14`.
`finishing.failure_probabilities` solves for `e` directly (`tests/test_systems.py` shows the digits).

## Implements
The tree system of Chapter 1 (the monotone polynomial system of a weighted grammar, its least solution
the tree total): I.D19 (coefficient tables, tree totals, the tree operator and its real
reading), I.33(a)–(f) (closure; the least solution by the iteration from zero; the supersolution
bound; finiteness from a real supersolution; the real reading; the instances — the counting series,
the size tilt's normaliser, the finishing probabilities, `Σ_τ P(τ) Π ζ`), I.D20 (the tree Jacobian
and its radius on a set of rules), I.34 (the divergence bridge: finite totals give radius `≤ 1`, a
radius `> 1` at a point below the totals gives an infinite total; strictly below finite
totals the radius is `< 1`, I.34(d), and exact Newton steps from below converge to them, I.34(e)). Read at: I.D18 (the counting series), I.20(a) (the sign
check), II.1(e), II.2 (the linear solves), II.11(a), II.28(c), II.35(a), II.D20, VII.D8 (the kept
probabilities of a mask); the cheapest derivations of II.D20.

## Scope
The solve is floating point; its verdicts are certified (`polycert`, `certify`), never guessed: the
float Newton's reading of a component as infinite (past `OVERFLOW`, a monomial past a double) is only
the trigger for the certified ascent, whose growth vector may be read on the Jacobian scaled in logs. Each component reads only its own references (`pieces`, sliced once per
grammar); its Jacobian is assembled sparse and factored dense within `DENSE_BLOCK` rules, by sparse LU
past it. A component's solve (`solve_component`) runs with one BLAS thread (`certify.one_math_thread`).
"""

from __future__ import annotations

from dataclasses import dataclass

import numpy as np
import scipy.sparse as sp

from . import graph, polycert
from ._frozen import set_frozen
from .certify import U as U_ROUND
from .certify import gamma as certify_gamma
from .certify import single_threaded
from .certify import up as up_round
from .errors import InvalidArgument, SolveFailed
from .grammar import Grammar
from .linear import (  # noqa: F401  (the linear half of the engine, re-exported: `systems.visitation`, ...)
    DENSE_BLOCK,
    MATCH,
    MAX_DOUBLINGS,
    SIZE_LIMIT,
    below_one,
    blocks,
    by_rule,
    certified_expected_size,
    component_radius,
    component_sizes,
    diagonal_blocks,
    expected_size,
    expected_size_unchecked,
    expected_sizes,
    mean_matrix,
    neumann,
    productions_by_rule,
    resolvent_solve,
    spectral_radius,
    visitation,
)

OVERFLOW = 1e250
MAX_NEWTON_STEPS = 500
RTOL = 1e-14
RESIDUAL = 1e-14
SETTLE = 1.0  # a plain pass from zero moving no log-value by more than this is a good Newton start
START_PASSES = 64  # the most plain passes spent on a start (at least the component's size)
FLOOR = 1e-9  # critical mode: a relative step this small that no longer halves is the floating-point floor


# -- polynomial: the least solution -------------------------------------------------------------------


def monomials(C, x: np.ndarray) -> np.ndarray:
    """`Π_S x_S^{c_p(S)}` for every production (row of `C`, sparse), the product over its stored
    references only: the same factors as the dense product, without the `x^0 = 1` ones."""
    C = sp.csr_matrix(C)
    out = np.ones(C.shape[0])
    if C.nnz:
        with np.errstate(over="ignore", invalid="ignore"):
            factors = np.asarray(x, dtype=float)[C.indices] ** C.data
        filled = np.flatnonzero(np.diff(C.indptr) > 0)
        out[filled] = np.multiply.reduceat(factors, C.indptr[filled])
    return out


def log_row_sum(log_terms: np.ndarray, rule_of: np.ndarray, size: int) -> np.ndarray:
    """`ln Σ_{p∈R} e^{log_terms(p)}` per rule (`-inf` for a rule with every term `-inf`)."""
    top = np.full(size, -np.inf)
    np.maximum.at(top, rule_of, log_terms)
    safe = np.where(np.isfinite(top), top, 0.0)
    with np.errstate(divide="ignore"):
        return safe + np.log(np.bincount(rule_of, np.exp(log_terms - safe[rule_of]), minlength=size))


@dataclass(frozen=True, eq=False)
class Piece:
    """One component of the condensation, sliced out of the references once.

    `rules` and `prods` are its rules and productions (global positions, ascending); `rule_of` the
    local rule of each production; `inside` the references into the component (local columns) and
    `outside` those out of it, all of them to rules below (global columns), both float CSR.
    """

    rules: np.ndarray
    prods: np.ndarray
    rule_of: np.ndarray
    inside: sp.csr_matrix
    outside: sp.csr_matrix
    cyclic: bool


def pieces(grammar: Grammar) -> tuple[Piece, ...]:
    """The components of `grammar` bottom-up as `Piece`s, built in one pass and kept with the grammar."""
    cached = grammar.__dict__.get("_pieces")
    if cached is None:
        cached = _pieces(grammar)
        set_frozen(grammar, _pieces=cached)  # a cache on an immutable value
    return cached


def _pieces(grammar: Grammar) -> tuple[Piece, ...]:
    n_rules = len(grammar.rules)
    comps = grammar.condensation
    comp_of = graph.component_of(comps, n_rules)
    rules_of = [np.sort(np.array(c.rules, dtype=np.int64)) for c in comps]
    local = np.empty(n_rules, dtype=np.int64)
    for r in rules_of:
        local[r] = np.arange(len(r))
    order = np.argsort(comp_of[grammar.prod_rule], kind="stable")  # productions grouped, ascending within
    bounds = np.searchsorted(comp_of[grammar.prod_rule][order], np.arange(len(comps) + 1))
    inside = sp.csr_matrix(grammar.C_cut_sparse[order], dtype=float)
    outside = sp.csr_matrix(grammar.C_sparse[order], dtype=float) - inside
    outside.eliminate_zeros()
    inside.indices = local[inside.indices]  # every in-component column, renumbered within its component
    out = []
    for k, comp in enumerate(comps):
        a, z = bounds[k], bounds[k + 1]
        prods = order[a:z]
        out.append(Piece(rules_of[k], prods, local[grammar.prod_rule[prods]],
                         _rows(inside, a, z, len(rules_of[k])), _rows(outside, a, z, n_rules), comp.cyclic))
    return tuple(out)


def _rows(M: sp.csr_matrix, a: int, z: int, columns: int) -> sp.csr_matrix:
    """Rows `a:z` of a CSR matrix with `columns` columns, from its arrays (no index checks)."""
    lo, hi = M.indptr[a], M.indptr[z]
    return sp.csr_matrix((M.data[lo:hi], M.indices[lo:hi], M.indptr[a:z + 1] - lo), shape=(z - a, columns))


@dataclass(frozen=True, eq=False)
class LeastSolution:
    """A certified least solution (checked under outward rounding): `log` is `ln x` as the floats give it (`+inf` where
    certified infinite — or critical, in margin mode — `-inf` where zero); `upper` and `lower` are
    certified bounds on `ln x` (`+inf` / `-inf` where no bound is known); `radius` is, per rule, a
    certified upper bound on the spectral radius of the system's Jacobian at the solution on the
    rule's component (0 on an acyclic rule, nan where not certified)."""

    log: np.ndarray
    upper: np.ndarray
    lower: np.ndarray
    radius: np.ndarray


def log_least_solution(grammar: Grammar, log_coef: np.ndarray, critical: float = 0.0,
                       strict: bool = False, targets=None) -> np.ndarray:
    """`ln x(R)` for the least solution of `x(R) = Σ_{p∈R} a_p Π_S x(S)^{c_p(S)}`, `ln a_p = log_coef(p)`.

    The log of the sum over the derivations from each rule of the product of the coefficients at
    its nodes: `-inf` where every derivation has a zero coefficient, `+inf` where the sum diverges
    (or, with `critical = ε > 0`, where the component's Jacobian at the solution has `ρ ≥ 1 − ε`;
    with `strict`, `ρ ≥ 1`). Every finite and every infinite value is certified
    (`certified_least_solution`); `Undecided` is raised where neither certifies.
    """
    return certified_least_solution(grammar, log_coef, critical, strict, targets).log


def certified_least_solution(grammar: Grammar, log_coef: np.ndarray, critical: float = 0.0,
                             strict: bool = False, targets=None) -> LeastSolution:
    """The least solution with its certificates, component by component (see `LeastSolution`).

    `log_coef` is finite or `-inf` (a zero coefficient). One component at a time (`pieces`), each
    reading only its own references and the certified brackets of the components below: an acyclic
    rule's bracket is its log-sum-exp's a-priori error bound; a cyclic component's comes from
    `polycert` (a checked supersolution above, a checked subsolution or certified ascent below, a
    growth vector for divergence). With `critical = ε` (or `strict`) a finite verdict also needs
    the certified radius of the Jacobian at the supersolution below `1 − ε` (below 1): the component
    is then strictly on the finite side of its boundary of convergence. With `targets` (rule indices), only the
    components those rules reach are solved; every other value is `nan`.
    """
    log_coef = np.asarray(log_coef, dtype=float)
    if np.any(np.isnan(log_coef) | (log_coef == np.inf)):
        raise InvalidArgument("the log-coefficients of a polynomial system must be finite (or -inf for zero)")
    g = grammar
    n_rules = len(g.rules)
    live = np.isfinite(log_coef)
    zero = np.zeros(n_rules, dtype=bool)
    usable = live
    if not live.all():  # the gate on the productions with a positive coefficient: the rest are zero
        keep = np.flatnonzero(live)
        zero = graph.productivity(g.C_sparse[keep], g.prod_rule[keep], n_rules)[0] < 0
        usable = live & ~(np.asarray(g.C_sparse @ zero.astype(float)).ravel() > 0)
    L = np.full(n_rules, np.nan)
    L[zero] = -np.inf
    known = np.zeros(n_rules)  # ln x of the rules solved so far where finite, 0 elsewhere
    infinite = np.zeros(n_rules)  # 1 at the rules solved so far that are infinite
    w_up = np.zeros(n_rules)  # certified: ln x ≤ L + w_up
    w_dn = np.zeros(n_rules)  # certified: ln x ≥ L − w_dn
    radius = np.full(n_rules, np.nan)
    radius[zero] = 0.0
    needed = None
    if targets is not None:  # the downward closure of the targets, top-down over the condensation
        needed = np.zeros(n_rules, dtype=bool)
        needed[np.atleast_1d(np.asarray(targets, dtype=np.int64))] = True
        for piece in reversed(pieces(g)):
            if needed[piece.rules].any():
                needed[piece.rules] = True
                needed[piece.outside.indices] = True
    for piece in pieces(g):
        if needed is not None and not needed[piece.rules[0]]:
            continue
        ok = ~zero[piece.rules]
        if not ok.any():
            continue
        sel = usable[piece.prods]
        whole = bool(sel.all())
        outside = piece.outside if whole else piece.outside[sel]
        rules = piece.rules if ok.all() else piece.rules[ok]
        if np.any(outside @ infinite):
            L[rules] = np.inf  # a positive term is infinite; in a cycle, every rule reaches it
            infinite[rules] = 1.0
            radius[rules] = np.nan
            continue
        lc = log_coef[piece.prods if whole else piece.prods[sel]]
        log_a = lc + outside @ known
        # the error of ln a_p: its own evaluation, and the brackets of the rules below it
        delta = 2.0 * certify_gamma(np.diff(outside.indptr) + 2) * (np.abs(lc) + outside @ np.abs(known))
        e_up = delta + outside @ w_up
        with np.errstate(invalid="ignore"):
            e_dn = delta + outside @ w_dn
        rule_of = piece.rule_of if whole else piece.rule_of[sel]
        if piece.cyclic:
            inside = piece.inside if whole else piece.inside[sel]
            if not ok.all():  # rules of the component that are zero: no usable production reaches them
                inside = inside[:, ok]
                rule_of = (np.cumsum(ok) - 1)[rule_of]
            verdict = solve_component(log_a, inside, rule_of, len(rules), critical, e_up, e_dn, strict)
            values, up_w, dn_w, rad = verdict.log, verdict.width_up, verdict.width_down, verdict.radius
        else:
            values = log_row_sum(log_a, rule_of, 1)
            slack = _lse_error(len(log_a), values)
            up_w, dn_w = _weighted_widths(log_a, values, e_up, e_dn)
            up_w, dn_w = up_w + slack, dn_w + slack
            rad = 0.0
        L[rules] = values
        known[rules] = np.where(np.isfinite(values), values, 0.0)
        infinite[rules] = np.isposinf(values)
        w_up[rules] = np.where(np.isfinite(values), up_w, 0.0)
        w_dn[rules] = np.where(np.isfinite(values), dn_w, 0.0)
        radius[rules] = np.where(np.isfinite(values), rad, np.nan)
    with np.errstate(invalid="ignore"):
        upper = np.where(np.isfinite(L), L + w_up, L)
        lower = np.where(np.isfinite(L), L - w_dn, L)
    return LeastSolution(L, upper, lower, radius)


def _weighted_widths(log_a: np.ndarray, value, e_up: np.ndarray, e_dn: np.ndarray) -> tuple[float, float]:
    """The bracket of a log-sum-exp from its terms' brackets, weighted by the terms' shares
    `π_p = e^{t_p − value}`: `ln Σ_p e^{t_p + e_p} − value = ln Σ_p π_p e^{e_p}` exactly, and from below
    `ln Σ_p π_p e^{−e_p} ≥ −Σ_p π_p e_p` (Jensen). Weighted, not the largest term's error: brackets do not
    compound by the fan-in of a chain of rules. A small relative pad covers this evaluation's own
    rounding; an infinite term error gives an infinite width."""
    v = float(np.asarray(value).ravel()[0])
    if not np.isfinite(v):
        return 0.0, 0.0
    with np.errstate(over="ignore", invalid="ignore", under="ignore"):
        pi = np.exp(log_a - v)
        up_w = float(np.log1p(np.sum(pi * np.expm1(e_up))))
        dn_w = float(np.sum(pi * e_dn))
    pad = 1.0 + 1e-9
    up_w = up_w * pad if np.isfinite(up_w) else np.inf
    dn_w = dn_w * pad if np.isfinite(dn_w) else np.inf
    return up_w, dn_w


def _lse_error(n, value) -> np.ndarray:
    """An a-priori bound on the absolute error of a float log-sum-exp of `n` terms with result `value`:
    each `exp(t − top) ≤ 1` is off by at most `2u` of the sum (≥ 1), the sum by `γ_n` of itself (≤ n),
    and the logarithm and the final addition by `u` of their sizes; doubled."""
    n = np.asarray(n, dtype=float)
    return 2.0 * (n * (2 * U_ROUND + certify_gamma(n + 1)) + 2 * U_ROUND * (np.abs(value) + np.log(n + 1) + 1.0))


def least_solution(grammar: Grammar, log_coef: np.ndarray, critical: float = 0.0) -> np.ndarray:
    """`x(R) = exp(log_least_solution)`: the sums themselves (`inf` where infinite or past a double)."""
    with np.errstate(over="ignore"):
        return np.exp(log_least_solution(grammar, log_coef, critical))


def _anchor(log_a: np.ndarray, err_dn: np.ndarray, C: sp.csr_matrix, rule_of: np.ndarray,
            size: int) -> tuple[np.ndarray, bool, np.ndarray]:
    """The start `L₀` of a component's solve: Kleene iterates from zero in logs, each rounded DOWN
    (`L ← max(L, f⁻(L))`), so that `x₀ = e^{L₀} ≤ μf` and `f(x₀) ≥ x₀` are certified (`polycert`).

    Passes from zero until every value is positive (one per stage of the productivity gate), then
    more while a pass still moves some value by more than `e^SETTLE` (a start within a few orders of
    `μf` keeps the Newton system in `y = x/x₀` well conditioned). Returns `(L₀, certified, first)`, `first` the
    first rounded-down iterate with every value positive (where the certified ascent starts); when a
    rounded-down pass cannot make every value positive (a coefficient with no lower bound), the plain
    float passes are used and `certified` is False.
    """
    k = np.diff(C.indptr).astype(float)
    n_rule = np.bincount(rule_of, minlength=size)
    usable = np.isfinite(err_dn)
    abs_a = np.abs(log_a)

    def log_f_lo(L: np.ndarray) -> np.ndarray:
        with np.errstate(invalid="ignore"):
            terms = np.where(usable, log_a + C @ L, -np.inf)
            err = 2.0 * certify_gamma(k + 2) * (abs_a + C @ np.where(np.isfinite(L), np.abs(L), 0.0)) + err_dn
        v = log_row_sum(terms, rule_of, size)
        worst = np.zeros(size)
        np.maximum.at(worst, rule_of, np.where(np.isfinite(terms), err, 0.0))
        return v - (worst + _lse_error(n_rule, np.where(np.isfinite(v), v, 0.0)))

    def log_f(L: np.ndarray) -> np.ndarray:
        with np.errstate(invalid="ignore"):
            inner = C @ L
        return log_row_sum(log_a + inner, rule_of, size)

    L0 = np.full(size, -np.inf)
    for _ in range(size + 1):
        L0 = np.maximum(L0, log_f_lo(L0))
        if np.all(np.isfinite(L0)):
            break
    certified = bool(np.all(np.isfinite(L0)))
    first = L0.copy()
    step = (lambda L: np.maximum(L, log_f_lo(L))) if certified else log_f
    if not certified:
        L0 = np.full(size, -np.inf)
        for _ in range(size + 1):
            L0 = log_f(L0)
            if np.all(np.isfinite(L0)):
                break
    for _ in range(max(size, START_PASSES)):
        L1 = step(L0)
        if not np.all(np.isfinite(L1)) or np.max(L1 - L0) <= SETTLE:
            break
        L0 = L1
    return L0, certified, first


@single_threaded
def solve_component(log_a: np.ndarray, C: sp.csr_matrix, rule_of: np.ndarray, size: int, critical: float,
                    err_up: np.ndarray | None = None, err_dn: np.ndarray | None = None, strict: bool = False,
                    certified: bool = True):
    """`ln μf` on one cyclic component with its certificates (`polycert.ComponentVerdict`); with
    `certified=False` the float answer alone (`ln μf`, `+inf` everywhere when the float Newton reads it
    infinite), for `log_resolvent`. Also read by Laps' pair and powered sums (`sweep.laps.forced_pairs`,
    `sweep.laps.forced_powered`).

    `C` holds the productions' references into the component (sparse, local columns); `err_up`,
    `err_dn` bound the error of `log_a` (from the brackets below). The float solve: the certified
    anchor `L₀` (`_anchor`), then Newton's method `y ← y + (I − J)^{-1}(f(y) − y)` in `y = x/x₀`
    from `y = 1`; from such a point the Newton iterates rise monotonically to `μf` (Esparza, Kiefer
    and Luttenberger, J. ACM 2010), and an iterate with `ρ(J) ≥ 1` (read from the step's own
    factorisation: `(I − J) u = 1` has `u > 0` exactly when `ρ(J) < 1`), or past `OVERFLOW`, reads
    infinite (for exact steps the rise and the radius below one are I.34(e) and I.34(d); they do not speak
    of the floating-point iterates). The verdict is then certified (`polycert`): a finite answer by a supersolution (and,
    with `critical` or `strict`, the Jacobian's radius there), an infinite one by the certified ascent.
    """
    C = sp.csr_matrix(C, dtype=float)
    n_prods = len(log_a)
    if err_up is None:
        err_up = np.zeros(n_prods)
    if err_dn is None:
        err_dn = np.zeros(n_prods)
    margin = strict or critical > 0
    L0, anchored, first = _anchor(log_a, err_dn, C, rule_of, size)
    pattern = polycert.JacobianPattern(C, rule_of, size)  # every Jacobian of this component, assembled on it
    status, y, u = _float_newton(log_a, C, rule_of, size, critical, L0, pattern)
    if not certified:
        if status == "infinite":
            return np.full(size, np.inf)
        if status == "stalled" and critical == 0:
            raise SolveFailed(f"Newton on a polynomial system did not settle in {MAX_NEWTON_STEPS} steps")
        return L0 + np.log(y) if status != "stalled" else np.full(size, np.inf)
    ys = _ysystem(log_a, C, rule_of, size, L0, err_up, err_dn, pattern)
    if status != "infinite":
        found = _finite_verdict(ys, y, u, L0, critical, margin, None, (log_a, C, rule_of, err_up, err_dn, strict))
        if found is not None:
            return found
    if not anchored:
        raise polycert.undecided("the start of the solve has no certified lower bound (a coefficient below "
                                 "has none), so divergence cannot be certified")
    # the ascent starts from the first certified iterate with every value positive: later ones may
    # have run far up a divergent system, past what one scale of a double holds
    ys_first = ys if np.array_equal(first, L0) else _ysystem(log_a, C, rule_of, size, first, err_up, err_dn,
                                                             pattern)
    asc = polycert.ascent(ys_first, critical, margin)
    if ys_first is not ys:
        L0, ys = first, ys_first
    if asc.infinite is not None:
        return _infinite_on(asc.infinite, log_a, C, rule_of, size, critical, err_up, err_dn, strict)
    found = _finite_verdict(ys, asc.y, asc.u, L0, critical, margin, asc.y,
                            (log_a, C, rule_of, err_up, err_dn, strict))
    if found is not None:
        return found
    rho = _float_radius(ys, asc.y)
    raise polycert.undecided(
        f"{asc.reason}; no supersolution checks near the float solution (the Jacobian's float radius "
        f"there is {rho:.17g}{', the margin asked is ' + format(1 - critical, '.17g') if margin else ''})",
        None, rho)


def _ysystem(log_a, C, rule_of, size, L0, err_up, err_dn, pattern=None):
    """The component in `y = x/x₀`, `x₀ = e^{L₀}`, with the error bounds of its coefficients."""
    with np.errstate(invalid="ignore"):
        log_at = log_a + C @ L0 - L0[rule_of]
        err_at = 2.0 * certify_gamma(np.diff(C.indptr) + 4) * (np.abs(log_a) + C @ np.abs(L0) + np.abs(L0[rule_of]))
    return polycert.YSystem(log_at, err_up + err_at, err_dn + err_at, C, rule_of, size, pattern)


def _float_radius(ys, y) -> float:
    try:
        return float(component_radius(ys.jacobian(y, 1)))
    except Exception:
        return float("nan")


def _finite_verdict(ys, y, u, L0, critical, margin, lower, system):
    """The finite verdict at a float solution `y` (`polycert`): a checked supersolution `b`, the
    Jacobian's certified radius at `b`, and a certified lower bound (`lower` when given, else a
    checked subsolution below `b`). With `margin`, a radius not certified below `1 − critical` is
    no finite verdict: a certified critical one is returned when the radius is below one and the
    Jacobian at a lower point reaches `1 − critical`; else None (the caller ascends)."""
    if y is None or not polycert.is_positive(y):
        return None
    found = polycert.supersolution(ys, y, u)
    if found is None:
        return None
    b, u_dir = found
    Jb = ys.jacobian(b, 1)
    cert = polycert.decisive(Jb, 0.0, ys.entry, candidates=(u_dir,) if u_dir is not None else ())
    is_below_one = cert is not None and cert.finite
    rad = cert.bound if is_below_one else float("nan")
    z = lower
    if z is None and is_below_one and u_dir is not None:
        z = polycert.subsolution_below(ys, y, u_dir, b)
    if margin and not (is_below_one and rad < 1.0 - critical):
        if critical > 0 and is_below_one and z is not None:  # ρ(J(μ)) ≥ ρ(J(z)) ≥ 1 − ε, certified
            crit = polycert.decisive(ys.jacobian(z, -1), float(np.log1p(-critical)), ys.entry)
            if crit is not None and crit.infinite:
                log_a, C, rule_of, err_up, err_dn, strict = system
                return _infinite_on(np.asarray(crit.rows), log_a, C, rule_of, ys.size, critical, err_up,
                                    err_dn, strict)
        return None
    values = L0 + np.log(y)
    with np.errstate(divide="ignore"):
        lb, ly = np.log(b), np.log(y)
        w_up = up_round(np.maximum(lb - ly, 0.0) * (1 + 4 * U_ROUND)
                        + 4 * U_ROUND * (np.abs(L0) + np.abs(lb) + np.abs(values) + 1.0))
        if z is None:
            w_dn = np.full(ys.size, np.inf)
        else:
            lz = np.log(z)
            w_dn = up_round(np.maximum(ly - lz, 0.0) * (1 + 4 * U_ROUND)
                            + 4 * U_ROUND * (np.abs(L0) + np.abs(lz) + np.abs(values) + 1.0))
    return polycert.ComponentVerdict(values, w_up, w_dn, rad)


def _infinite_on(rows, log_a, C, rule_of, size, critical, err_up, err_dn, strict):
    """`+inf` on the rules that reach the certified rows `rows`; the rest (a sub-system closed under
    its references) solved again on its own."""
    hit = polycert.reaching(C, rule_of, size, rows)
    out_log = np.full(size, np.inf)
    w_up = np.zeros(size)
    w_dn = np.zeros(size)
    if hit.all():
        return polycert.ComponentVerdict(out_log, w_up, w_dn, float("nan"))
    rest = np.flatnonzero(~hit)
    prods = np.flatnonzero(~hit[rule_of])
    local = np.cumsum(~hit) - 1
    sub_C = sp.csr_matrix(C[prods][:, rest])
    sub = solve_component(log_a[prods], sub_C, local[rule_of[prods]], len(rest), critical, err_up[prods],
                          err_dn[prods], strict)
    out_log[rest] = sub.log
    w_up[rest], w_dn[rest] = sub.width_up, sub.width_down
    return polycert.ComponentVerdict(out_log, w_up, w_dn, sub.radius)


def _float_newton(log_a, C, rule_of, size, critical, L0, pattern=None):
    """The float Newton solve from `y = 1` in `y = x/x₀`: `(status, y, u)` with status "finite" (`y`
    the solution, `u = (I − J)^{-1} 1` at the last step), "stalled" (no settling; the last `y`) or
    "infinite" (an iterate past `OVERFLOW`, or `ρ(J) ≥ 1` to the floats)."""
    if pattern is None:
        pattern = polycert.JacobianPattern(C, rule_of, size)
    with np.errstate(invalid="ignore"):
        log_a_y = log_a + C @ L0 - L0[rule_of]  # ln of the coefficients of the system in y = x / x₀

    def jacobian(y: np.ndarray):
        with np.errstate(over="ignore", invalid="ignore", divide="ignore"):
            monomial = np.exp(log_a_y + C @ np.log(y))  # a_p Π y^C, formed in logs
            J = pattern.assemble(monomial)
            J.data *= (1.0 / y)[J.indices]  # ∂/∂y_S of a_p Π y^C is c_p(S) · (a_p Π y^C) / y_S
        return monomial, (J.toarray() if size <= DENSE_BLOCK else J)

    def finite_matrix(J) -> bool:
        return bool(np.all(np.isfinite(J.data if sp.issparse(J) else J)))

    y = np.ones(size)
    ones = np.ones(size)
    u = None
    last = np.inf  # the previous relative step (critical mode: a step that stops shrinking is the floor)
    for _ in range(MAX_NEWTON_STEPS):
        if not np.all(np.isfinite(y)) or y.max() > OVERFLOW:
            return "infinite", None, None
        monomial, J = jacobian(y)
        if not (np.all(np.isfinite(monomial)) and finite_matrix(J)):
            return "infinite", None, None  # a monomial past a double: the system is infinite
        fy = np.bincount(rule_of, monomial, minlength=size)
        if not np.all(np.isfinite(fy)):
            return "infinite", None, None
        try:  # one factorisation: (I − J) u = 1 reads ρ(J) < 1, (I − J) s = f(y) − y is the step
            u, step = resolvent_solve(J, np.column_stack([ones, fy - y])).T
        except np.linalg.LinAlgError:
            return "infinite", None, None  # I − J singular: ρ(J) = 1 to the floats
        if not (np.all(np.isfinite(u)) and np.all(u > 0)):
            return "infinite", None, None  # ρ(J) ≥ 1 at a point below μf: the system reads infinite
        if critical == 0 and np.max(np.abs(fy - y) / y) <= RESIDUAL:
            return "finite", fy, u
        y = y + step
        moved = np.max(np.abs(step) / y)
        if critical > 0 and (moved <= RTOL or (moved <= FLOOR and moved > last / 2)):
            # converged, or at the floating-point floor near a double root
            return ("finite", y, u) if np.all(y > 0) else ("infinite", None, None)
        if moved <= RTOL:
            return "finite", y, u
        last = moved
    return "stalled", y, u


def log_resolvent(grammar: Grammar, log_rows: np.ndarray, log_b: np.ndarray) -> np.ndarray:
    """`ln x` for `x = b + M x`, `M(R, S) = Σ_{p∈R} rows(p) c_p(S)` with `ρ(M) < 1`, from `ln rows` and
    `ln b` (`-inf` for a zero entry): the resolvent `(I − M)^{-1} b` in logarithms, so a solution far
    below the smallest double keeps its digits (`resolvent_solve` is its float form).

    A linear system is the polynomial system whose monomials have degree at most one: per rule the
    constant `b_R` plus what is below (known), and one monomial `rows(p) c_p(S) x_S` per reference
    into the component. So it is solved bottom-up over the condensation by the same component solver
    as `log_least_solution` (plain passes in logs, then Newton in `y = x/x₀`).
    """
    g = grammar
    log_rows = np.asarray(log_rows, dtype=float)
    log_b = np.asarray(log_b, dtype=float)
    L = np.full(len(g.rules), -np.inf)
    for piece in pieces(g):
        size = len(piece.rules)
        rows_here = log_rows[piece.prods]
        const = log_b[piece.rules].copy()
        out = piece.outside.tocoo()
        if out.nnz:
            with np.errstate(divide="ignore"):
                terms = rows_here[out.row] + np.log(out.data) + L[out.col]
            const = np.logaddexp(const, log_row_sum(terms, piece.rule_of[out.row], size))
        if not piece.cyclic or not np.any(np.isfinite(const)):  # no cycle, or nothing to carry round it
            L[piece.rules] = const
            continue
        ins = piece.inside.tocoo()
        with np.errstate(divide="ignore"):
            log_a = np.concatenate([const, rows_here[ins.row] + np.log(ins.data)])
        rule_of = np.concatenate([np.arange(size), piece.rule_of[ins.row]])
        C = sp.csr_matrix((np.ones(ins.nnz), (size + np.arange(ins.nnz), ins.col)), shape=(size + ins.nnz, size))
        values = solve_component(log_a, C, rule_of, size, 0.0, certified=False)
        if not np.all(np.isfinite(values)):
            raise SolveFailed("the resolvent of a mean matrix diverged: the matrix is not subcritical")
        L[piece.rules] = values
    return L


def polynomial(grammar: Grammar, a: np.ndarray, y: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """`F(y)` and its Jacobian `F'(y)` for `F_R(y) = Σ_{p∈R} a_p Π_S y_S^{c_p(S)}`, `y ≥ 0` (the
    Jacobian a sparse matrix at a positive `y`, dense with a zero coordinate)."""
    r, size = grammar.prod_rule, len(grammar.rules)
    a = np.asarray(a, dtype=float)
    y = np.asarray(y, dtype=float)
    if np.all(y > 0):  # sparse: ∂/∂y_S of a_p Π y^c is c_p(S) · (a_p Π y^c) / y_S
        C = sp.csr_matrix(grammar.references(), dtype=float)
        term = a * np.exp(C @ np.log(y))
        F = np.bincount(r, term, minlength=size)
        rows = np.repeat(np.arange(C.shape[0]), np.diff(C.indptr))
        J = sp.csr_matrix((term[rows] * C.data / y[C.indices], (r[rows], C.indices)), shape=(size, size))
        return F, J
    C = grammar.C
    F = np.bincount(r, a * np.prod(y[None, :] ** C, axis=1), minlength=size)
    J = np.zeros((size, size))
    for S in np.flatnonzero(C.any(axis=0)):
        exponents = C.astype(float)
        exponents[:, S] = np.maximum(exponents[:, S] - 1, 0)
        column = a * C[:, S] * np.prod(y[None, :] ** exponents, axis=1)
        J[:, S] = np.bincount(r, column, minlength=size)
    return F, J


def cheapest(grammar: Grammar, charge: np.ndarray) -> np.ndarray:
    """`Γ_min(R) = min_{p∈R} (γ(p) + Σ_S c_p(S) Γ_min(S))` (II.D20), component by component.

    The least accumulated charge of a derivation from each rule. Bottom-up over the condensation:
    an acyclic rule takes its minimum at once; on a cyclic component, value iteration from `∞` with
    the rules below fixed. With nonnegative charges a cheapest derivation repeats no rule along a
    path, so `|component| + 1` rounds reach it.
    """
    charge = np.asarray(charge, dtype=float)
    x = np.full(len(grammar.rules), np.inf)
    known = np.zeros(len(grammar.rules))
    for piece in pieces(grammar):
        base = charge[piece.prods] + piece.outside @ known  # every rule below is finite (productive)
        if not piece.cyclic:
            local = np.full(len(piece.rules), np.inf)
            np.minimum.at(local, piece.rule_of, base)
        else:
            C = piece.inside
            local = np.full(len(piece.rules), np.inf)
            for _ in range(len(piece.rules) + 1):
                stuck = np.asarray(C @ np.isinf(local).astype(float)).ravel() > 0
                through = np.where(stuck, np.inf, base + C @ np.where(np.isinf(local), 0.0, local))
                new = np.full(len(piece.rules), np.inf)
                np.minimum.at(new, piece.rule_of, through)
                if np.array_equal(new, local):
                    break
                local = new
        x[piece.rules] = local
        known[piece.rules] = local
    return x
