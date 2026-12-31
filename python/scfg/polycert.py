"""Certified verdicts for the least solution of a positive polynomial system on one cyclic component.

`systems.log_least_solution` solves `x(R) = Σ_{p∈R} a_p Π_S x(S)^{c_p(S)}` component by component;
this module turns the float answer on a cyclic component into a CHECKED one, under outward rounding. Every
check is an a-priori error bound followed by an outward `nextafter` (the method of `certify`).

The component is read in the coordinates `y = x/x₀` of the solver (`x₀ = e^{L₀}`), where the system
is `y = T(y)`, `T_R(y) = Σ_{p∈R} ã_p Π_S y_S^{c_p(S)}`, `ln ã_p = ln a_p + Σ_S c_p(S) L₀(S) − L₀(R)`.
`ln a_p` carries an error bound from the components below (their certified brackets), and `ln ã_p` one
more from its own evaluation; `YSystem.operator` evaluates `T` with every monomial rounded up (`T⁺`) or
down (`T⁻`), so `T⁻(y) ≤ T(y) ≤ T⁺(y)` for the exact system. The Jacobian `J(y)` is bounded the same
way (`J⁺`, `J⁻`), its entries then boxed by `entry_error` for the radius checks of `certify`.

**Finite: a supersolution.** A `b > 0` with `T⁺(b) ≤ b` gives `μT ≤ b` — the least solution is finite and bounded by
`b` (`PricedGrammars.DerivationLaw.weightedTreeStar_le_of_postfixed`, module
`PricedGrammars.DerivationLaw.Collision.WeightedTreeSystem`: a nonnegative postfixed point of the tree operator at any
nonnegative per-production coefficient bounds its solve; the powered instance is
`PricedGrammars.BatchCollision.poweredSum_le_of_poweredStep_le`, the two-law one
`PricedGrammars.Skeleton.twoLawPoweredSum_le_of_step_le`; III.7(iv), I.30(a)'s route). `b = y + t u` from the float
solution `y` and `u = (I − J(y))⁻¹ 𝟙`, for the smallest `t` on a ladder that checks.

**The margin.** `ρ(J⁺(b)) ≤ c` certified (`certify.certify_radius`) bounds the radius of the
linearisation at the least solution, `ρ(J(μT)) ≤ ρ(J(b)) ≤ c` (`J` is monotone, `μT ≤ b`;
`Matrix.spectralRadius_le_of_entrywise_le`). With `c < 1` the least solution is the only fixed point
in `[0, b]` (a second one `x̂` would give `x̂ − μT ≤ J(x̂)(x̂ − μT)`, so `ρ(J(x̂)) ≥ 1`), so any
`z ≤ b` with `T⁻(z) ≥ z` lies below `μT`: `z = y − t u` is the certified LOWER bound. With
`c < 1 − ε` the component is strictly on the finite side of its boundary of convergence (II.38(b): the
dressed matrix, similar to `J(μT)`, has radius below one exactly above the abscissa of convergence;
I.30(a)'s supersolution route).

**Infinite: a certified ascent and a growth vector.** From `y = 1`, where the anchor `x₀` is the certified Kleene
iterate from zero (`x₀ ≤ μT`, `T(x₀) ≥ x₀`; `systems.solve_component`), Newton steps from below keep `y ≤ μT`: with `d
= μT − y`, `r = T(y) − y ≥ 0`, convexity gives `d ≥ r + J(y) d`, so a step `s ≥ 0` with `s ≤ r⁻ + J⁻ s` (checked under
outward rounding) and `ρ(J⁻) < 1` (certified) has `s ≤ d` (III.7(iii)'s argument in this system; Esparza, Kiefer and
Luttenberger, J. ACM 2010); `T(y') ≥ y'` is kept at every new point by checking `(I − J⁻)(y' − y) ≤ r⁻` (convexity;
else a Kleene step `y' = max(y, T⁻(y))` is taken, which keeps both invariants). At such a `y`, a block `K` with `v >
0`, `J⁻_KK v ≥ g v`, `g > 1` (`certify`; `K` an irreducible class of `J⁻`) and `r⁻ > 0` at some rule of `K` certifies
`μT = ∞` on `K` and on every rule that reaches it: were `d_K` finite, `d ≥ r + J d` and irreducibility give `d_K > 0`,
and `d_K ≥ J_KK d_K` would give `d_K ≥ τ g v` for the largest `τ` with `d_K ≥ τ v`, a contradiction. Past the range of
a double the same check runs on the relative Jacobian `diag(1/T(y)) J diag(y)` (entries at most the largest degree),
whose radius is at most `ρ(J(y))` where `T(y) ≥ y`. The divergence bridge for the general system (`0 ≤ y`, `y ≤ μT`,
`y > 0` on a component and its tree Jacobian's radius `> 1` ⇒ the total is infinite at SOME rule of that component) is
shipped in Lean as `PricedGrammars.TreeSystem.exists_treeTotal_eq_top_of_one_lt_componentRadius` (module
`PricedGrammars.DerivationLaw.Divergence.TreeTotalJacobian`; its contrapositive is
`PricedGrammars.TreeSystem.componentRadius_treeJacobian_le_one`); the spread through `K` and up to every rule reaching
it is the argument above, not that statement. A "finite" verdict rests on
`PricedGrammars.TreeSystem.treeTotal_le_ofReal_of_postfixed` (module
`PricedGrammars.DerivationLaw.BranchingProcess.TreeTotalReal`): a finite real supersolution makes every total finite
and bounded by it (`PricedGrammars.TreeSystem.treeTotal_ne_top_of_postfixed` for finiteness alone). The iteration from
below is the least solution by `PricedGrammars.TreeSystem.treeStep_treeTotal` (the totals are a fixed point of the
step) and `PricedGrammars.TreeSystem.treeTotal_eq_iSup_iterate` (Kleene iteration from zero). The convexity argument
above is a proof of the same bridge, written out here, and not the one in Lean. A special case is
`Skeleton.exists_twoLawPoweredSum_eq_top_of_one_lt_componentRadius` (at `y = 1`, the two-law system).
`PoweredDivergence.poweredSum_eq_top_of_one_le_componentRadius` (radius ≥ 1) is a fact about powered sums only, not
the general bridge: at radius 1 a general system can stay finite (`x = ½ + ½x²`). With `critical = ε`, `ρ(J⁻(y)) ≥ 1 −
ε` at a certified lower `y` certifies `ρ(J(μT)) ≥ 1 − ε` ("critical", read as infinite by the callers that ask for the
margin).

**Undecided.** When none of these checks — the component within rounding of critical, or a
system the floats cannot bound — `Undecided` is raised with the numbers.

## Implements
The certificate checked under outward rounding behind every finite/infinite verdict, for every least
solution of the package, each the tree system of Chapter 1 (I.D19) at one
coefficient table (I.33(f): I.D18, II.11(a), II.28(c), II.D19, II.D20, VII.D8; II.56): the finite/infinite
verdict and its bracket. "Finite" is I.33(c), (d) (a checked real supersolution bounds every total);
the lower end is I.33(b) (the iteration from zero); "infinite" is I.34(a) at the tree Jacobian of
I.D20 (radius `> 1` at a certified point below the totals). At a point strictly below finite
totals on the set the radius is `< 1` (I.34(d)); at the totals themselves it can be `1` (I.34(b), and
the witness I.34(c)). II.38(b) and I.30(a) as the margin's meaning.

## Scope
Floating point with a-priori bounds (`certify`'s method). The ascent is bounded by `MAX_ASCENT` steps;
the supersolution ladder by `LADDER`. A component whose solution leaves the range of a double in the
`y` coordinates is undecided. Cost: a component's Jacobians are assembled on its `JacobianPattern`
(no sparse product per call), and the radius checks of one ascent step share one canonical sparse
matrix and its memo (`certify.certify_radius`), with no dense round trip. The component solve
(`systems.solve_component`, which runs everything here) holds one BLAS thread (`certify.one_math_thread`),
so its float candidates, and with them a verdict at the edge of rounding, do not depend on the
machine's thread count.
"""

from __future__ import annotations

from dataclasses import dataclass

import numpy as np
import scipy.sparse as sp

from .certify import ENTRY_ERROR, SUBNORMAL, U, certify_radius, down, gamma, mulvec_bounds, up
from .errors import Undecided
from .linear import DENSE_BLOCK, resolvent_solve

LADDER = (1e-13, 1e-11, 1e-9, 1e-7, 1e-5, 1e-3, 1e-1)  # the relative steps t/min(y/u) tried for b and z
MAX_ASCENT = 100  # certified steps from below before the verdict is undecided
STEP_FRACTIONS = (1.0, 0.9, 0.5)  # the fractions of a checked Newton step tried before a Kleene step
SETTLED = 4e-16  # a certified ascent whose relative step falls below this has converged (to the floats)


@dataclass(frozen=True, eq=False)
class ComponentVerdict:
    """The certified answer on one cyclic component (local rule order).

    `log`: `ln x` (float; `+inf` on rules certified infinite — or critical, in margin mode).
    `width_up`, `width_down`: certified `ln x ∈ [log − width_down, log + width_up]` (`inf` where no
    bound is known; 0 on infinite rules). `radius`: a certified upper bound on `ρ(J(μT))` on the
    finite rules (nan when not certified).
    """

    log: np.ndarray
    width_up: np.ndarray
    width_down: np.ndarray
    radius: float


class JacobianPattern:
    """The sparsity pattern of `Σ_{p∈R} m_p c_p(S)` (rows: the rules; columns: the references `C`),
    computed once per component, so each Jacobian is one weighted `bincount` instead of a sparse
    product `agg @ C` (a sparse-matrix build and a product per call, the bulk of a small component's
    solve).

    The entries are the doubles the product gives: the same terms `m_p · c_p(S)` added in the same
    order (productions ascending, then `C`'s stored order), from zero; the columns of a row in the
    product's own order (scipy's `csr_matmat`, taken from the product of the pattern itself); an
    entry whose sum is exactly zero dropped, as the product drops it."""

    def __init__(self, C: sp.csr_matrix, rule_of: np.ndarray, size: int):
        n_prods = C.shape[0]
        ones = sp.csr_matrix((np.ones(n_prods), (rule_of, np.arange(n_prods))), shape=(size, n_prods))
        P = (ones @ sp.csr_matrix((np.ones(C.nnz), C.indices, C.indptr), shape=C.shape)).tocsr()
        self.indptr, self.indices, self.size = P.indptr, P.indices, size
        row = np.repeat(np.arange(size), np.diff(P.indptr))
        self.row = row
        prod = np.repeat(np.arange(n_prods), np.diff(C.indptr))  # the production of every stored reference
        key = row.astype(np.int64) * C.shape[1] + P.indices
        order = np.argsort(key, kind="stable")
        want = rule_of[prod].astype(np.int64) * C.shape[1] + C.indices
        self.position = order[np.searchsorted(key, want, sorter=order)]  # where each term is added
        self.prod, self.coef, self.nnz = prod, C.data, P.nnz

    def assemble(self, m: np.ndarray) -> sp.csr_matrix:
        """`Σ_{p∈R} m_p c_p(S)` as the sparse product gives it (before any division by `y`)."""
        with np.errstate(over="ignore", invalid="ignore"):
            data = np.bincount(self.position, m[self.prod] * self.coef, minlength=self.nnz).astype(float, copy=False)
        indptr, indices = self.indptr, self.indices
        zero = data == 0
        if zero.any():  # the product keeps no exact zero
            keep = ~zero
            indptr = np.concatenate([[0], np.cumsum(np.bincount(self.row[keep], minlength=self.size))])
            data, indices = data[keep], indices[keep]
        return sp.csr_matrix((data, indices.copy(), indptr.copy()), shape=(self.size, self.size))


class YSystem:
    """`T` in the coordinates `y = x/x₀` with outward-rounded evaluation (see the module docstring)."""

    def __init__(self, log_at: np.ndarray, err_up: np.ndarray, err_down: np.ndarray, C: sp.csr_matrix,
                 rule_of: np.ndarray, size: int, pattern: JacobianPattern | None = None):
        self.log_at, self.C, self.rule_of, self.size = log_at, sp.csr_matrix(C, dtype=float), rule_of, size
        self._pattern = pattern
        self.err_up, self.err_down = err_up, err_down
        self.k = np.diff(self.C.indptr).astype(float)
        self.n_rule = np.bincount(rule_of, minlength=size).astype(float)
        self.abs_at = np.abs(log_at)
        self.entry = max(ENTRY_ERROR, 2.0 * float(gamma(float(self.n_rule.max(initial=1.0)) + 6)))

    def monomials(self, y: np.ndarray, side: int) -> np.ndarray:
        """`ã_p Π y^{c_p}` rounded up (`side = +1`) or down (`side = −1`), `y > 0`."""
        with np.errstate(divide="ignore", over="ignore", invalid="ignore", under="ignore"):
            ly = np.log(y)
            s = self.log_at + self.C @ ly
            err = 2.0 * gamma(self.k + 4) * (self.abs_at + self.C @ (np.abs(ly) + 1.0)) + 4 * U * (1.0 + np.abs(s))
            if side > 0:
                return up(np.exp(s + self.err_up + err))
            return np.maximum(down(np.exp(s - self.err_down - err)), 0.0)

    def operator(self, y: np.ndarray, side: int, m: np.ndarray | None = None) -> np.ndarray:
        """`T⁺(y)` or `T⁻(y)`."""
        if m is None:
            m = self.monomials(y, side)
        with np.errstate(over="ignore", invalid="ignore"):
            total = np.bincount(self.rule_of, m, minlength=self.size)
            tiny = self.n_rule * SUBNORMAL
            if side > 0:
                return up(up(total + tiny) * up(1.0 + 2.0 * gamma(self.n_rule + 1)))
            return np.maximum(down(down(total - tiny) * down(1.0 - 2.0 * gamma(self.n_rule + 1))), 0.0)

    def relative_jacobian(self, y: np.ndarray) -> tuple[sp.csr_matrix, np.ndarray]:
        """`(K⁻, grows)`: a lower bound of `K = diag(1/T(y)) J(y) diag(y)`, `K(R, S) = Σ_p c_p(S) m_p / T_R(y)`,
        formed in logs (every entry at most the largest degree, whatever the scale of `y`), and per rule
        whether `T⁻(y) > y` (so `r > 0`). Where `T(y) ≥ y`, `K ≤ D_y^{-1} J D_y`, so `ρ(J) ≥ ρ(K)`: a
        growth vector of `K` is one of `J` (`Matrix.spectralRadius_le_of_entrywise_le`)."""
        with np.errstate(divide="ignore", over="ignore", invalid="ignore", under="ignore"):
            ly = np.log(y)
            s = self.log_at + self.C @ ly
            err = 2.0 * gamma(self.k + 4) * (self.abs_at + self.C @ (np.abs(ly) + 1.0)) + 4 * U * (1.0 + np.abs(s))
            lo_m, hi_m = s - self.err_down - err, s + self.err_up + err
            pad = 2.0 * (self.n_rule * (2 * U + gamma(self.n_rule + 1)))
            log_T_hi = _lse(hi_m, self.rule_of, self.size) + pad + 4 * U
            log_T_lo = _lse(lo_m, self.rule_of, self.size) - pad - 4 * U
            log_T_hi = log_T_hi + 4 * U * np.abs(log_T_hi)
            log_T_lo = log_T_lo - 4 * U * np.abs(log_T_lo)
            Cc = self.C.tocoo()
            t = np.exp(lo_m[Cc.row] + np.log(Cc.data) - log_T_hi[self.rule_of[Cc.row]])
        K = sp.csr_matrix((t, (self.rule_of[Cc.row], Cc.col)), shape=(self.size, self.size))
        K.sum_duplicates()
        K.data = np.maximum(down(K.data), 0.0)
        grows = log_T_lo > ly + 4 * U * (np.abs(ly) + 1.0)
        return K, grows

    def jacobian(self, y: np.ndarray, side: int, m: np.ndarray | None = None) -> sp.csr_matrix:
        """`J(y)(R, S) = Σ_p c_p(S) m_p / y_S` from the rounded monomials (boxed by `self.entry`)."""
        if m is None:
            m = self.monomials(y, side)
        if self._pattern is None:
            self._pattern = JacobianPattern(self.C, self.rule_of, self.size)
        J = self._pattern.assemble(m)
        with np.errstate(over="ignore", invalid="ignore"):
            J.data = J.data / y[J.indices]
        return J


def _lse(log_terms: np.ndarray, rule_of: np.ndarray, size: int) -> np.ndarray:
    top = np.full(size, -np.inf)
    np.maximum.at(top, rule_of, log_terms)
    safe = np.where(np.isfinite(top), top, 0.0)
    with np.errstate(divide="ignore", under="ignore"):
        return safe + np.log(np.bincount(rule_of, np.exp(log_terms - safe[rule_of]), minlength=size))


def _canonical(J: sp.csr_matrix) -> sp.csr_matrix:
    """`J` with its column indices sorted (and, within `DENSE_BLOCK` rows, its stored zeros dropped):
    the CSR form `certify` reads off `J` (off its dense array for a small block, so the checks are the
    same without the `n × n` round trip)."""
    C = J.copy()
    C.sum_duplicates()  # sorts the indices
    if C.shape[0] <= DENSE_BLOCK:
        C.eliminate_zeros()
    return C


def decisive(J: sp.csr_matrix, log_scale: float, entry: float, candidates=(), memo: dict | None = None):
    """`certify_radius` on a Jacobian bound; None when it has a non-finite entry. A block within
    `DENSE_BLOCK` rows has its rounding bounds counted as a dense product's (every row `n` terms).
    `memo`: shared by the checks of one matrix (`certify_radius`); the caller passes `_canonical(J)`
    with it, the same matrix every time. Also read by `systems`' finite verdict."""
    if J.nnz and not np.all(np.isfinite(J.data)):
        return None
    if memo is None:
        J = _canonical(J)
    return certify_radius(J, log_scale, entry_error=entry, candidates=candidates,
                          dense=J.shape[0] <= DENSE_BLOCK, memo=memo)


def is_positive(u) -> bool:
    """`u` is given, finite and positive at every coordinate: the points and directions the checks accept
    (here, and in `systems`' finite verdict)."""
    return u is not None and bool(np.all(np.isfinite(u)) and np.all(u > 0))


def _directions(ys: YSystem, y: np.ndarray, u: np.ndarray | None) -> list[np.ndarray]:
    """Directions `d > 0` with `(I − J(y)) d > 0`: `(I − J)^{-1} y` first (it moves every coordinate by
    the same relative amount, whatever their scales), then `u = (I − J)^{-1} 𝟙`."""
    out = []
    J = ys.jacobian(y, 1)
    if J.nnz and not np.all(np.isfinite(J.data)):
        return [u] if is_positive(u) else []
    try:
        A = J.toarray() if J.shape[0] <= DENSE_BLOCK else J
        d = resolvent_solve(A, np.column_stack([y, np.ones(len(y))])).T
        for v in d:
            if is_positive(v):
                out.append(v)
    except np.linalg.LinAlgError:
        pass
    if is_positive(u):
        out.append(u)
    return out


def _newton_bracket(ys: YSystem, y: np.ndarray, side: int, b: np.ndarray | None = None):
    """The tightest bracket: one Newton step on the bounded system, `d = (I − J(y))^{-1} |T^±(y) − y|`,
    taken a little past (`y ± (1 + η) d`, plus a rounding-sized push along `(I − J)^{-1} y`), so the
    bracket's width is the true sensitivity of the solution to the errors of its coefficients — not a
    uniform step, which would compound through a chain of components. `(point, direction)` or None."""
    J = ys.jacobian(y, side)
    if J.nnz and not np.all(np.isfinite(J.data)):
        return None
    T = ys.operator(y, side)
    gap = np.maximum(side * (T - y), 0.0) + 64 * U * y
    try:
        A = J.toarray() if J.shape[0] <= DENSE_BLOCK else J
        d, dy = resolvent_solve(A, np.column_stack([gap, y])).T
    except np.linalg.LinAlgError:
        return None
    if not (is_positive(d) and is_positive(dy)):
        return None
    for eta in (0.05, 0.5, 2.0):
        with np.errstate(over="ignore", invalid="ignore"):
            point = up(y + (1 + eta) * d) if side > 0 else down(y - (1 + eta) * d)
        if not np.all(np.isfinite(point)) or not np.all(point > 0):
            continue
        if side > 0 and np.all(ys.operator(point, 1) <= point):
            return point, dy
        if side < 0 and (b is None or np.all(point <= b)) and np.all(ys.operator(point, -1) >= point):
            return point, dy
    return None


def _ladder(gap: float, base: float):
    """The steps `t` tried along a direction `d` with `(I − J) d = y` (`base = min y/d`): a move of
    `τ = t·base` changes `T(y) − y` by about `−τ y`, so `τ` just above the relative `gap` that has to
    be closed is the tightest bracket that can check (a coarse step would widen every bracket above it
    in a chain of components, compounding); growing by half from there, then the fixed `LADDER`."""
    if base > 0 and 0 < gap < 0.25:
        t = 1.05 * gap / base  # 5 % over the gap: a bracket barely wider than what has to be closed
        for _ in range(16):
            if t * base >= 0.5:
                break
            yield t
            t *= 1.5
    yield from LADDER


def supersolution(ys: YSystem, y: np.ndarray, u: np.ndarray | None) -> tuple[np.ndarray, np.ndarray] | None:
    """`(b, d)`: a `b > 0` with `T⁺(b) ≤ b`, `b = y + t d` from the float solution `y` along a direction
    `d` (`_directions`), the smallest `t` on the ladder that checks; None when none does."""
    if not is_positive(y):
        return None
    found = _newton_bracket(ys, y, +1)
    if found is not None:
        return found
    excess = float(np.max(np.maximum(ys.operator(y, 1) - y, 0.0) / y))  # how far T⁺(y) is above y
    for d in _directions(ys, y, u):
        base = float(np.min(y / d))
        for t in _ladder(excess, base):
            with np.errstate(over="ignore", invalid="ignore"):
                b = up(y + (t * base) * d)
            if not np.all(np.isfinite(b)):
                break
            if np.all(ys.operator(b, 1) <= b):
                return b, d
    return None


def subsolution_below(ys: YSystem, y: np.ndarray, d: np.ndarray, b: np.ndarray) -> np.ndarray | None:
    """A `z ≤ b`, `z > 0`, with `T⁻(z) ≥ z` (below `μT` when `ρ(J(b)) < 1` is certified), or None:
    `z = y − t d` along the supersolution's direction."""
    found = _newton_bracket(ys, y, -1, b)
    if found is not None:
        return found[0]
    short = float(np.max(np.maximum(y - ys.operator(y, -1), 0.0) / y))  # how far T⁻(y) is below y
    base = float(np.min(y / d))
    for t in _ladder(short, base):
        z = down(y - (t * base) * d)
        if not (np.all(z > 0) and np.all(z <= b)):
            continue
        if np.all(ys.operator(z, -1) >= z):
            return z
    return None


@dataclass(eq=False)
class Ascent:
    """The outcome of the certified ascent: `y` certified below `μT` with `T(y) ≥ y`; `infinite` the
    rows certified infinite (or critical) when it ended with a growth vector; `u` the last resolvent."""

    y: np.ndarray
    infinite: np.ndarray | None
    u: np.ndarray | None
    reason: str = ""


def ascent(ys: YSystem, critical: float, margin: bool) -> Ascent:
    """Newton steps from below from `y = 1` (certified: the anchor is the certified Kleene iterate),
    each checked, until a growth vector certifies divergence (or, with `margin`, criticality at
    `1 − critical`) or the iteration settles (see the module docstring). One factorisation per step
    serves both the step and the radius check (`u = (I − J)^{-1} 𝟙` is the candidate for `ρ(J⁻) < 1`);
    the Perron vector of `certify` is only sought when that candidate fails."""
    y = np.ones(ys.size)
    u = None
    log_crit = float(np.log1p(-critical)) if critical > 0 else 0.0
    for _ in range(MAX_ASCENT):
        m_lo = ys.monomials(y, -1)
        t_lo = ys.operator(y, -1, m_lo)
        with np.errstate(invalid="ignore"):
            r = np.maximum(down(t_lo - y), 0.0)
        J = ys.jacobian(y, -1, m_lo)
        finite_J = not (J.nnz and not np.all(np.isfinite(J.data)))
        s = u_try = checked = None
        below = False
        if finite_J:
            if J.shape[0] > DENSE_BLOCK:
                J.sum_duplicates()  # sorted in place, as the radius check of a large block always left it
            Jc, memo = _canonical(J), {}  # every radius check of this step reads the same matrix
            try:
                s, u_try = resolvent_solve(J.toarray() if J.shape[0] <= DENSE_BLOCK else J,
                                           np.column_stack([r, np.ones(len(r))])).T
            except np.linalg.LinAlgError:
                s = u_try = None
            if is_positive(u_try):
                checked = decisive(Jc, 0.0, ys.entry, candidates=(u_try,), memo=memo)
                below = checked is not None and checked.finite
        if not below:  # a growth vector: on J, then on the scale-free relative Jacobian
            # a candidate that did not check leaves the verdict of the plain check: reuse it
            cert = None
            if finite_J:
                cert = checked if checked is not None else decisive(Jc, 0.0, ys.entry, memo=memo)
            if cert is not None and cert.infinite and _grows(J, r, np.asarray(cert.rows), ys.entry):
                return Ascent(y, np.asarray(cert.rows), None)
            K, grows = ys.relative_jacobian(y)
            big = decisive(K, 0.0, ys.entry)
            if big is not None and big.infinite and bool(np.any(grows[np.asarray(big.rows)])):
                return Ascent(y, np.asarray(big.rows), None)
            if not finite_J:
                return Ascent(y, None, u, "the Jacobian left the range of a double without a checked growth vector")
        if margin and critical > 0:
            # only an infinite verdict is read here, and a finite and an infinite certificate of one
            # matrix exclude each other: `u_try` checked first changes no outcome, and spares the
            # solve at the threshold when it checks
            crit = decisive(Jc, log_crit, ys.entry, candidates=(u_try,) if below else (), memo=memo) \
                if finite_J else None
            if crit is not None and crit.infinite:
                return Ascent(y, np.asarray(crit.rows), None)
        step = None
        if below:
            u = u_try
            step = _checked_step(J, r, ys.entry, (s, u_try))
        y_new = None
        if step is not None and np.any(step > 0):
            # a fraction t of the step keeps T(y + ts) − (y + ts) ≥ (1 − t) r (convexity): the full step
            # first, then fractions that leave room for the rounding when the curvature is small
            for t in STEP_FRACTIONS:
                candidate = np.maximum(y, down(y + (step if t == 1.0 else down(t * step))))
                if _keeps_invariant(J, r, y, candidate, ys.entry):
                    y_new = candidate
                    break
        if y_new is None:  # a Kleene step keeps both invariants
            y_new = np.maximum(y, t_lo)
        if not np.all(np.isfinite(y_new)):
            return Ascent(y, None, u, "the ascent left the range of a double")
        moved = float(np.max((y_new - y) / y))
        y = y_new
        if moved <= SETTLED:
            return Ascent(y, None, u, "the certified ascent settled without a growth vector")
    return Ascent(y, None, u, f"the certified ascent did not settle in {MAX_ASCENT} steps")


def _keeps_invariant(J: sp.csr_matrix, r: np.ndarray, y: np.ndarray, y_new: np.ndarray, entry: float) -> bool:
    """`T(y') ≥ y'` for `y' = y + δ`, `δ ≥ 0`, from `(I − J⁻) δ ≤ r⁻` (convexity: `T(y + δ) ≥ T(y) + J(y) δ
    = y + r + J δ ≥ y + δ`), checked with `δ` bracketed outward (`y' − y` need not be exact)."""
    with np.errstate(invalid="ignore", over="ignore"):
        d_lo = np.maximum(down(y_new - y), 0.0)
        d_hi = np.where(y_new > y, up(y_new - y), 0.0)
    lo, _ = mulvec_bounds(J, d_lo, entry)
    total = r + lo
    return bool(np.all(d_hi <= np.where(total > 0, down(total), 0.0)))


@np.errstate(over="ignore")  # past a double: that trial fails its check
def _checked_step(J: sp.csr_matrix, r: np.ndarray, entry: float, solved=None) -> np.ndarray | None:
    """`s ≥ 0` with `s ≤ r + J⁻ s` under outward rounding (so `s ≤ μT − y`), from the float solve of
    `(I − J) s = r` pulled back along `u = (I − J)^{-1} 𝟙`: `s' = max(s − κu, 0)` has
    `(I − J) s' ≤ r − κ𝟙` (clipping only helps), so a `κ` above the rounding leaves room in every
    row; `κ` runs up a ladder from the a-priori rounding size; then the fractions `ts`, whose room is
    `(1 − t) r` (near `ρ(J) = 1`, where `u` is too large to pull back along). None when nothing checks."""
    if solved is not None:
        s, u = solved
    else:
        A = J.toarray() if J.shape[0] <= DENSE_BLOCK else J
        try:
            s, u = resolvent_solve(A, np.column_stack([r, np.ones(len(r))])).T
        except np.linalg.LinAlgError:
            return None
    if not (np.all(np.isfinite(s)) and is_positive(u)):
        return None
    s = np.maximum(s, 0.0)
    _, top = mulvec_bounds(J, s, entry)
    scale = float(np.max(s + top + r, initial=0.0))
    trials = []
    for k in (8.0, 64.0, 1e3, 1e5, 1e7):
        kappa = k * float(gamma(J.shape[0] + 8)) * scale + k * SUBNORMAL
        trials.append(np.maximum(down(s - kappa * u), 0.0))
    trials += [np.maximum(down(t * s), 0.0) for t in (0.9, 0.5)]  # (I − J)(ts) = t r: room (1 − t) r
    for trial in trials:
        if not np.any(trial > 0):
            continue
        lo, _ = mulvec_bounds(J, trial, entry)
        total = r + lo  # both nonnegative: an exact zero stays zero
        if np.all(trial <= np.where(total > 0, down(total), 0.0)):
            return trial
    return None


def _grows(J: sp.csr_matrix, r: np.ndarray, rows: np.ndarray, entry: float) -> bool:
    """`r > 0` somewhere on `rows`: `rows` is an irreducible class of `J⁻` (the classes `certify` checks),
    so `d ≥ r + J d` with `d_i ≥ r_i > 0` makes `d > 0` on the whole class (`d_j ≥ (J^k)_{ji} d_i`)."""
    return bool(np.any(r[np.asarray(rows)] > 0))


def reaching(C: sp.csr_matrix, rule_of: np.ndarray, size: int, rows: np.ndarray) -> np.ndarray:
    """The rules of the component that reach `rows` through its references (`rows` included)."""
    A = sp.csr_matrix((np.ones(C.nnz), (rule_of[np.repeat(np.arange(C.shape[0]), np.diff(C.indptr))], C.indices)),
                      shape=(size, size))
    hit = np.zeros(size, dtype=bool)
    hit[rows] = True
    for _ in range(size):
        new = hit | (np.asarray(A @ hit.astype(float)).ravel() > 0)
        if np.array_equal(new, hit):
            break
        hit = new
    return hit


def undecided(what: str, cert=None, rho: float | None = None) -> Undecided:
    """The `Undecided` error for a component whose finiteness the floats cannot tell."""
    return Undecided(f"the floats cannot tell whether the least solution is finite on a component: {what}",
                     cert, rho)
