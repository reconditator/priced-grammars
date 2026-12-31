"""One finiteness certificate: every "is this spectral radius below the threshold?" verdict as a Collatz–Wielandt vector.

A verdict about a nonnegative square matrix `B` — `ρ(B) < s` ("finite": the resolvent, the expected
sizes, the Neumann series converge) or `ρ(B) > s` ("infinite") — is returned here with the vector
that proves it, checked under outward rounding:

- **finite**: a vector `u > 0` with `B u ≤ c·u`, `c < s`. Then `ρ(B) ≤ c` (Collatz–Wielandt, upper
  bound: `Matrix.spectralRadius_le_of_mulVec_le`, module `PricedGrammars.Classical.NonnegMatrix.SpectralRadius`).
  When `B` is reducible the vector may be given block by block over a partition whose quotient is
  acyclic (the condensation): each diagonal block `B_KK` with its own `u_K > 0`, `B_KK u_K ≤ c u_K`;
  every irreducible class lies inside one block, so `ρ(B) ≤ c`
  (`Matrix.spectralRadius_le_of_forall_isBlockClass`, `Matrix.spectralRadius_le_of_entrywise_le`).
- **infinite**: a block `K` (rows `rows`) and a vector `v > 0` on it with `B_KK v ≥ g·v`, `g > s`.
  Then `ρ(B) ≥ ρ(B_KK) ≥ g` (Collatz–Wielandt, lower bound: `Matrix.le_spectralRadius_of_le_mulVec`;
  `Matrix.spectralRadius_blockOn_le`, module `PricedGrammars.Classical.NonnegMatrix.BlockTriangular`). The Lean
  statement asks `v > 0` on the block, so the vector is strictly positive there.
- **undecided**: neither vector checks — the floats cannot tell the two sides apart (`ρ` within
  rounding of `s`, or a matrix too ill-conditioned for any candidate). The certificate then carries
  the float estimate of the radius and the caller refuses with those numbers; it never guesses.

**Outward rounding (the method).** numpy offers no directed rounding modes, so every bound is an
a-priori error bound followed by `nextafter`. For a row with `k` stored entries, the computed
`fl(Σ_j b_ij v_j)` of nonnegative terms satisfies `|fl − Σ| ≤ γ_k Σ + k·2^-1074`, `γ_k = k u/(1 − k u)`,
`u = 2^-53`, in any summation order and with or without fused multiply-add (Higham, *Accuracy and
Stability of Numerical Algorithms*, 2nd ed., §3.1; the `k·2^-1074` term covers products that fall
into the subnormal range). So the upper bound of `(B v)_i` is `(fl + k·2^-1074)(1 + 2(γ_{k+1} + e))`
and the lower `(fl − k·2^-1074)(1 − 2(γ_{k+1} + e))`, each product then moved one ulp outward
(`numpy.nextafter`), and the ratios `(B v)_i / v_i` one more ulp outward. A dense matrix counts
`k = n` (BLAS blocks the sum). The threshold `s = e^{log_scale}` is bracketed the same way.

**What matrix is certified.** `e = entry_error` (default `ENTRY_ERROR = 2^-47 ≈ 7e-15`) widens every
stored entry to `[b(1 − e), b(1 + e)]`: the certificate holds for every matrix in that box. That
absorbs the rounding of the arithmetic that formed `B` from its inputs (a sum of up to about sixty
products per entry, as a mean matrix `Σ_p P(p|R) c_p(S)` is), so the verdict is about the matrix
meant, not only the one stored. It does not absorb the error of an upstream iterative solve that
produced the inputs: a law is certified as the floats hold it.

`certify_radius` decides and returns a `FinitenessCertificate`; `verify` re-checks a certificate
against a matrix from its vector alone (a forged or stale certificate is rejected). The bounds of a
matrix–vector product (`mulvec_bounds`) and the rounding constants are shared with the polynomial
certificates of `systems.py`.

## Implements
Interface-level: every finite/infinite verdict rests on a certificate checked under outward rounding — the one
finiteness certificate behind every verdict of the package
(singular point, pressure of the counting sequence, discovery exponent, divergence order, the escort's abscissa of
convergence, flat parameter, count system, IMPORT's sign check I.20(a), the subcriticality checks
I.13(c)); VI.13(i) "checked with outward-rounded radii" for the corner matrices
(`estimation/decision.py`, through the corner forms
`PricedGrammars.CertifiedFlag.spectralRadius_le_of_cornerUp_le` and
`PricedGrammars.CertifiedFlag.one_lt_spectralRadius_of_mul_le_mulVec`).

## Scope
A-priori error bounds in float64, not interval arithmetic with switched rounding modes; the bounds
assume IEEE-754 round-to-nearest arithmetic (numpy, scipy.sparse, BLAS) and that `math.exp` and
`math.log` are within one ulp. Candidate vectors: the resolvent solve `(I − B/s) u = 1`, any
candidate the caller passes (the solved charges `Γ̄` of a pricing), and the Perron vector of each
block (dense eigenvectors up to `DENSE_EIG` rows, `inverse_iteration`, Arnoldi from the start `𝟙` or the power method
beyond), smoothed by shifted power steps; when that vector spans more than `RESCALE_SPREAD` and
neither check passes on it, up to `RESCALE_ROUNDS` vectors recomputed after a diagonal rescaling
(`rescaled_perron`), checked the same way. Every candidate is a function of the matrix alone, and
the kernels run with one BLAS thread whatever the environment (`one_math_thread`), so a verdict is
reproducible across runs and machines with the same libraries.
"""

from __future__ import annotations

import functools
import math
import threading
from contextlib import contextmanager
from dataclasses import dataclass
from fractions import Fraction
from typing import Any

import numpy as np
import scipy.sparse as sp
import scipy.sparse.csgraph as csgraph
import scipy.sparse.linalg as spla
from threadpoolctl import ThreadpoolController

from ._frozen import read_only, set_frozen
from .errors import InvalidArgument, Undecided

U = 2.0**-53  # the unit roundoff of float64
SUBNORMAL = 2.0**-1074  # the smallest positive double: a product's absolute error in the subnormal range
ENTRY_ERROR = 2.0**-47  # the relative box around every stored entry the certificate covers (see the docstring)
DENSE_EIG = 200  # a block with more rows has its Perron vector by `inverse_iteration` (cubic dense eig past it)
PERRON_TOL = 1e-10  # the relative gap within which the two bounds of a Perron value are read as one
PERRON_STEPS = 200
DENSE_SOLVE = 500  # a block with more rows is solved by sparse LU
SMOOTHING = 8  # shifted power steps `v ← (B + ρ̂ I) v` applied to a Perron candidate
VERDICTS = ("finite", "infinite", "undecided")
RESCALE_SPREAD = 1e8  # a Perron candidate spanning more decades than this is recomputed after rescaling
RESCALE_ROUNDS = 3  # the rescaled candidates tried on one block (implementation choice)
MATH_THREADS = 1  # BLAS/LAPACK threads inside the certification kernels (implementation choice; below)


# -- one math thread -----------------------------------------------------------------------------------

_POOL = {"controller": None, "limiter": None, "depth": 0}
_POOL_LOCK = threading.Lock()


@contextmanager
def one_math_thread():
    """Run the enclosed numerics with `MATH_THREADS` BLAS/LAPACK threads, whatever the environment.

    A threaded BLAS splits a dense solve or eigenproblem by the thread count, so its last bits — and
    with them a verdict at the edge of rounding, or a candidate vector — depended on the machine. The
    certification kernels (`certify_radius`, `verify`, `perron`, `linear.resolvent_solve`,
    `linear.spectral_radius`, `systems.solve_component`) run inside this, so a verdict is a function of
    its inputs alone. Nested and concurrent entries share one limit: the pools are set on the first
    entry and restored when the last one leaves (process-wide — numerics of other Python threads
    running meanwhile get one thread too). Through `threadpoolctl` on the BLAS libraries loaded."""
    with _POOL_LOCK:
        if _POOL["depth"] == 0:
            if _POOL["controller"] is None:
                _POOL["controller"] = ThreadpoolController()
            _POOL["limiter"] = _POOL["controller"].limit(limits=MATH_THREADS)
        _POOL["depth"] += 1
    try:
        yield
    finally:
        with _POOL_LOCK:
            _POOL["depth"] -= 1
            if _POOL["depth"] == 0:
                _POOL["limiter"].restore_original_limits()
                _POOL["limiter"] = None


def single_threaded(fn):
    """`fn` run inside `one_math_thread` (a decorator for the certification kernels)."""

    @functools.wraps(fn)
    def wrapper(*args, **kwargs):
        with one_math_thread():
            return fn(*args, **kwargs)

    return wrapper


@dataclass(frozen=True, eq=False)
class FinitenessCertificate:
    """A checked verdict on `ρ(B)` against the threshold `s = e^{log_scale}`.

    - `verdict`: "finite" (`ρ(B) ≤ bound < s`), "infinite" (`ρ(B) ≥ bound > s`) or "undecided".
    - `vector`: finite — `u > 0` over every row with `B u ≤ bound·u` (block by block over `blocks`
      when given); infinite — `v > 0` on `rows` with `B_KK v ≥ bound·v`; undecided — None.
    - `bound`: the certified bound (undecided: the float estimate of `ρ(B)`, not certified).
    - `margin`: `1 − bound/s` (finite) or `bound/s − 1` (infinite), the certified relative gap to
      the threshold; nan when undecided.
    - `slack`: the largest relative slack over the checked rows, `max_i |s v_i − (Bv)_i| / (s v_i)`
      (how far the vector is from an eigenvector at the threshold); nan when undecided.
    - `blocks`: the partition the finite vector is checked on (None: the whole matrix at once).
    - `rows`: the block of an infinite certificate.
    - `entry_error`: the relative box around each stored entry the check covered.
    - `reason`: for an undecided verdict, what failed, in words.
    """

    verdict: str
    bound: float
    log_scale: float = 0.0
    vector: np.ndarray | None = None
    margin: float = float("nan")
    slack: float = float("nan")
    blocks: tuple[np.ndarray, ...] | None = None
    rows: np.ndarray | None = None
    entry_error: float = ENTRY_ERROR
    reason: str = ""
    float_estimate: float = float("nan")

    def __post_init__(self) -> None:
        # a certificate keeps the arrays it was checked on, not views a caller can still write to
        set_frozen(self, **{name: read_only(a) for name in ("vector", "rows") if (a := getattr(self, name)) is not None})
        if self.blocks is not None:
            set_frozen(self, blocks=tuple(read_only(b) for b in self.blocks))

    @property
    def finite(self) -> bool:
        """Whether the verdict is "finite"."""
        return self.verdict == "finite"

    @property
    def infinite(self) -> bool:
        """Whether the verdict is "infinite"."""
        return self.verdict == "infinite"

    @property
    def undecided(self) -> bool:
        """Whether the floats could not certify either verdict."""
        return self.verdict == "undecided"

    def describe(self) -> str:
        """The verdict and its numbers in one line (for messages)."""
        s = math.exp(self.log_scale) if abs(self.log_scale) < 700 else float("nan")
        where = f"the threshold {s:.17g}" if self.log_scale else "one"
        if self.finite:
            return f"certified rho <= {self.bound:.17g} < {where} (margin {self.margin:.3g})"
        if self.infinite:
            return f"certified rho >= {self.bound:.17g} > {where} (margin {self.margin:.3g})"
        return (f"undecided against {where}: the float estimate is rho = {self.float_estimate:.17g}; "
                f"{self.reason}")


# -- outward-rounded arithmetic ------------------------------------------------------------------


def gamma(k) -> np.ndarray:
    """`γ_k = k u / (1 − k u)`, the relative error bound of a `k`-term floating-point dot product."""
    k = np.asarray(k, dtype=float)
    return k * U / (1.0 - k * U)


def up(x):
    """The next double above (the outward step of an upper bound)."""
    return np.nextafter(x, np.inf)


def down(x):
    """The next double below (the outward step of a lower bound)."""
    return np.nextafter(x, -np.inf)


def threshold(log_scale: float) -> tuple[float, float]:
    """`(s_lo, s_hi)` with `s_lo ≤ e^{log_scale} ≤ s_hi` in doubles."""
    with np.errstate(over="ignore", under="ignore"):
        s = float(np.exp(log_scale))
    if math.isinf(s):
        return float(np.finfo(float).max), math.inf
    if s == 0.0:
        return 0.0, SUBNORMAL
    return float(down(down(s))), float(up(up(s)))


def mulvec_bounds(B: sp.csr_matrix, v: np.ndarray, entry_error: float = ENTRY_ERROR,
                  dense: bool = False) -> tuple[np.ndarray, np.ndarray]:
    """`(lo, hi)` with `lo ≤ B̃ v ≤ hi` for every `B̃` within `entry_error` of `B` entrywise, `B ≥ 0`, `v ≥ 0`.

    `B` is CSR (`dense=True`: it is the CSR form of a matrix multiplied densely, so every row counts
    `n` terms). The bound is a-priori (see the module docstring), then one ulp outward.
    """
    with np.errstate(over="ignore", invalid="ignore", under="ignore"):
        Bv = np.asarray(B @ v, dtype=float).ravel()
        k = np.full(B.shape[0], B.shape[1], dtype=float) if dense else np.diff(B.indptr).astype(float)
        rel = 2.0 * (gamma(k + 1) + entry_error)
        tiny = k * SUBNORMAL
        hi = up(up(Bv + tiny) * up(1.0 + rel))
        lo = np.maximum(down(down(Bv - tiny) * down(1.0 - rel)), 0.0)
    return lo, hi


def ratio_up(num: np.ndarray, den: np.ndarray) -> np.ndarray:
    """`num / den` rounded up."""
    with np.errstate(over="ignore", divide="ignore", invalid="ignore", under="ignore"):
        return up(num / den)


def ratio_down(num: np.ndarray, den: np.ndarray) -> np.ndarray:
    """`num / den` rounded down, at least zero."""
    with np.errstate(over="ignore", divide="ignore", invalid="ignore", under="ignore"):
        return np.maximum(down(num / den), 0.0)


# -- the checks --------------------------------------------------------------------------------------


def _csr(B) -> sp.csr_matrix:
    S = sp.csr_matrix(B, dtype=float)
    S.sum_duplicates()
    return S


def _validate(S: sp.csr_matrix) -> None:
    if S.shape[0] != S.shape[1]:
        raise InvalidArgument(f"a finiteness certificate is about a square matrix, got shape {S.shape}")
    if S.nnz and not (np.all(np.isfinite(S.data)) and np.all(S.data >= 0)):
        raise InvalidArgument("a finiteness certificate is about a nonnegative matrix with finite entries")


def _upper_ratio(S: sp.csr_matrix, u: np.ndarray, entry_error: float, dense: bool) -> tuple[float, float] | None:
    """`(c, slack)`: the certified `c` with `S u ≤ c u` (rows of `S`), or None when `u` is not positive."""
    if len(u) == 0:
        return 0.0, 0.0
    if not (np.all(np.isfinite(u)) and np.all(u > 0)):
        return None
    lo, hi = mulvec_bounds(S, u, entry_error, dense)
    r = ratio_up(hi, u)
    if not np.all(np.isfinite(r)):
        return None
    c = float(np.max(r))
    low = ratio_down(lo, u)
    return c, float(c - np.min(low)) / c if c > 0 else 0.0


def _lower_ratio(S: sp.csr_matrix, v: np.ndarray, entry_error: float, dense: bool) -> tuple[float, float] | None:
    """`(g, slack)`: the certified `g` with `S v ≥ g v`, or None when `v` is not positive."""
    if not (len(v) and np.all(np.isfinite(v)) and np.all(v > 0)):
        return None
    lo, hi = mulvec_bounds(S, v, entry_error, dense)
    r = ratio_down(lo, v)
    g = float(np.min(r))
    top = ratio_up(hi, v)
    return g, float(np.max(top) - g) / g if g > 0 else math.inf


def _finite(S, u, log_scale, entry_error, dense, blocks=None) -> FinitenessCertificate | None:
    s_lo, _ = threshold(log_scale)
    checked = _upper_ratio(S, u, entry_error, dense)
    if checked is None or not checked[0] < s_lo:
        return None
    c, slack = checked
    return FinitenessCertificate("finite", c, log_scale, np.asarray(u, dtype=float), _margin_finite(c, log_scale),
                                 slack, blocks, None, entry_error)


def _expm1(x: float) -> float:
    return math.inf if x > 700 else math.expm1(x)


def _margin_finite(c: float, log_scale: float) -> float:
    if c == 0:
        return 1.0
    return float(-_expm1(math.log(c) - log_scale))


def _margin_infinite(g: float, log_scale: float) -> float:
    return float(_expm1(math.log(g) - log_scale)) if g > 0 else -1.0


# -- candidates --------------------------------------------------------------------------------------


def _resolvent_candidate(S: sp.csr_matrix, log_scale: float) -> np.ndarray | None:
    """`u` with `(I − S/s) u = 1` (None when singular or `s` is out of range): positive iff `ρ(S) < s`."""
    if abs(log_scale) > 600:
        return None
    n = S.shape[0]
    A = S * math.exp(-log_scale) if log_scale else S
    try:
        with np.errstate(all="ignore"):
            if n <= DENSE_SOLVE:
                u = np.linalg.solve(identity_minus(A), np.ones(n))
            else:
                M = sp.identity(n, format="csc") - sp.csc_matrix(A)
                u = spla.splu(M).solve(np.ones(n))
    except (np.linalg.LinAlgError, RuntimeError):
        return None
    return u if np.all(np.isfinite(u)) else None


def identity_minus(A) -> np.ndarray:
    """`I − A` as a new dense array (`A` sparse or dense, square), entry for entry the doubles of
    `np.eye(n) − A` (`0 − a = −a + 0`, `1 − a` on the diagonal), without a second `n × n` array."""
    D = A.toarray() if sp.issparse(A) else np.array(A, dtype=float)
    diagonal = D.diagonal().copy()
    np.negative(D, out=D)
    D += 0.0  # −0 → +0, as `0 − 0` gives
    idx = np.arange(D.shape[0])
    D[idx, idx] = 1.0 - diagonal
    return D


def inverse_iteration(B: Any) -> tuple[float, np.ndarray] | None:
    """`(ρ, v)` of an irreducible nonnegative block, sparse or dense: its spectral radius and the positive right
    eigenvector, largest entry one (of the transpose, the left one); None where it does not settle (a reducible block, or
    entries hundreds of orders of magnitude apart). Noda's iteration: with `μ = max_i (Bv)_i/v_i`, which is at least
    `ρ`, the next `v` solves `(μI − B) w = v`; `w` is positive, `μ` falls to `ρ` quadratically and
    `min_i (Bv)_i/v_i ≤ ρ ≤ μ` at every step (Collatz–Wielandt), so the two ends say how close it is, where an
    eigensolver on a wide cycle can be off by a hundredth without a sign of it. A period is allowed."""
    B = sp.csc_matrix(B, dtype=float)
    identity = sp.identity(B.shape[0], format="csc")
    v, best = np.ones(B.shape[0]), (np.inf, 0.0, None)
    for _ in range(PERRON_STEPS):
        with np.errstate(over="ignore", under="ignore", divide="ignore", invalid="ignore"):
            rate = (B @ v) / v
        low, high = float(rate.min()), float(rate.max())
        if not (low > 0 and high < np.inf):
            break
        spread = (high - low) / high
        if spread < best[0]:
            best = (spread, low + 0.5 * (high - low), v)
        elif best[0] <= PERRON_TOL:
            break  # rounding is all that is left
        try:  # an M-matrix: eliminated on its diagonal with no loss of the small entries' digits
            w = spla.splu(high * identity - B, permc_spec="MMD_AT_PLUS_A", diag_pivot_thresh=0.0,
                          options={"SymmetricMode": True}).solve(v)
        except RuntimeError:  # exactly singular: `high` is the radius to the last bit
            break
        w = np.abs(w)
        if not (np.all(np.isfinite(w)) and w.min() > 0):
            break
        v = w / w.max()
    return None if best[0] > PERRON_TOL else (best[1], best[2])


@single_threaded
def perron(S: sp.csr_matrix) -> tuple[float, np.ndarray]:
    """`(ρ̂, v)`: the float estimate of the spectral radius of a nonnegative block and a nonnegative
    vector for it (dense eigenvectors up to `DENSE_EIG` rows, `inverse_iteration` beyond, Arnoldi and the power
    method where that does not settle), smoothed by shifted power steps `v ← (S + ρ̂ I) v`, which keep a Perron vector and fill
    its zeros along the block's edges."""
    n = S.shape[0]
    if n == 0:
        return 0.0, np.zeros(0)
    rho, v = None, None
    if n <= DENSE_EIG:
        values, vectors = np.linalg.eig(S.toarray())
        top = int(np.argmax(values.real))
        rho, v = float(values[top].real), np.abs(vectors[:, top].real)
    elif (found := inverse_iteration(S)) is not None:
        rho, v = found
    else:
        try:
            # a fixed start (ARPACK's default is a random one, so the vector, and with it a verdict at
            # the edge of rounding, changed from run to run): the positive `𝟙`, the Perron start
            values, vectors = spla.eigs(S, k=1, which="LR", v0=np.ones(n))
            rho, v = float(values[0].real), np.abs(vectors[:, 0].real)
        except (spla.ArpackNoConvergence, spla.ArpackError, ValueError, TypeError):
            pass
    if v is None or not np.all(np.isfinite(v)) or v.max() <= 0:
        v = np.ones(n)
        for _ in range(200):
            w = S @ v + v
            v = w / w.max()
        rho = float(np.max(S @ v) / np.max(v)) if v.max() > 0 else 0.0
    rho = max(rho, 0.0)
    v = v / v.max()
    if math.isinf(rho):  # entries past the largest double: no power of the matrix is formed
        return rho, v
    shift = rho if rho > 0 else 1.0
    for _ in range(SMOOTHING):
        if np.all(v > 0):
            break
        w = S @ v + shift * v
        v = w / w.max()
    return rho, v


def rescaled_perron(S: sp.csr_matrix, v: np.ndarray):
    """Perron candidates of `S` computed after a diagonal rescaling, one per round (a generator).

    An eigensolver's vector is accurate relative to its LARGEST entry, so on a block whose Perron vector
    spans many decades (`1e-21 … 1` on a real grammar's Jacobian) the small entries carry few correct
    digits and neither ratio check passes although the radius is well away from the threshold. With
    `D = diag(v)`, `D⁻¹ S D` has the same spectrum and the Perron vector `D⁻¹ x`, near `𝟙` when `v` is
    near `x`; its computed vector `w` is accurate entry by entry, and `v ∘ w` is the next candidate
    (repeated up to `RESCALE_ROUNDS` times). Only the candidate changes: the caller checks it as it
    checks every candidate. Stops when a vector is not positive or the rescaled block leaves the
    doubles."""
    for _ in range(RESCALE_ROUNDS):
        if not (np.all(np.isfinite(v)) and np.all(v > 0)):
            return
        rows = np.repeat(np.arange(S.shape[0]), np.diff(S.indptr))
        with np.errstate(over="ignore", under="ignore", invalid="ignore"):
            data = S.data * (v[S.indices] / v[rows])
        if not np.all(np.isfinite(data)):
            return
        _, w = perron(sp.csr_matrix((data, S.indices.copy(), S.indptr.copy()), shape=S.shape))
        with np.errstate(over="ignore", under="ignore", invalid="ignore"):
            v = v * w
            v = v / v.max()
        yield v


def _spread(v: np.ndarray) -> float:
    """`max v / min v` of a positive vector (inf when an entry is not positive)."""
    if not (len(v) and np.all(np.isfinite(v)) and np.all(v > 0)):
        return math.inf
    with np.errstate(over="ignore"):  # inf: wider than the range of a double
        return float(v.max() / v.min())


# -- the verdict -------------------------------------------------------------------------------------


@single_threaded
def certify_radius(B, log_scale: float = 0.0, parts: list[np.ndarray] | None = None,
                   entry_error: float = ENTRY_ERROR, candidates: tuple = (),
                   block_candidate: np.ndarray | None = None, dense: bool | None = None,
                   memo: dict | None = None) -> FinitenessCertificate:
    """The checked verdict on `ρ(B)` against `s = e^{log_scale}` (see the module docstring).

    `B` is a nonnegative square matrix, dense or sparse. `parts`: a partition of its rows whose
    quotient graph is acyclic (the condensation `linear.blocks`); without, the strongly connected
    components of `B` itself. `candidates`: vectors over every row to try first for "finite" (the
    caller's own supersolution, e.g. the solved charges of a pricing). `block_candidate`: a vector
    over every row checked block by block over `parts` (each component's own expected sizes); a `parts`
    that is no such partition is then refused (`InvalidArgument`).
    `dense`: count every row as `n` terms in the rounding bounds (the default for a dense `B`), for a
    caller that holds a dense matrix sparse. `memo`: a dict the caller passes again with the SAME
    matrix (at another threshold, or with other candidates): its irreducible classes, Perron vectors
    and resolvent candidates are kept there, so a second check does not recompute them (the
    verdict is the one a fresh call gives: every value kept is a function of the matrix alone).
    """
    if math.isnan(log_scale):
        raise InvalidArgument("the threshold's logarithm log_scale is NaN")
    if not entry_error >= 0:
        raise InvalidArgument(f"the relative error of the entries, entry_error, is nonnegative, got {entry_error}")
    if dense is None:
        dense = not sp.issparse(B)
    S = _csr(B)
    _validate(S)
    if memo is None:
        memo = {}
    n = S.shape[0]
    if n == 0:
        return FinitenessCertificate("finite", 0.0, log_scale, np.zeros(0), 1.0, 0.0, None, None, entry_error)
    for cand in candidates:
        if cand is None:
            continue
        found = _finite(S, np.asarray(cand, dtype=float), log_scale, entry_error, dense)
        if found is not None:
            return found
    if block_candidate is not None and parts is not None:
        if not _acyclic_partition(S, parts):
            raise InvalidArgument("parts must cover every row once with an acyclic quotient (the condensation, "
                                  "linear.blocks): checked block by block over any other partition, a vector "
                                  "bounds no spectral radius")
        found = _finite_by_blocks(S, np.asarray(block_candidate, dtype=float), parts, log_scale, entry_error, dense)
        if found is not None:
            return found
    u = _memo_resolvent(S, log_scale, memo)
    if u is not None:
        found = _finite(S, u, log_scale, entry_error, dense)
        if found is not None:
            return found
    return _by_blocks(S, log_scale, entry_error, dense, memo)


def _memo_resolvent(S: sp.csr_matrix, log_scale: float, memo: dict) -> np.ndarray | None:
    """`_resolvent_candidate` of the whole matrix, kept in `memo` per threshold."""
    key = ("resolvent", log_scale)
    if key not in memo:
        memo[key] = _resolvent_candidate(S, log_scale)
    return memo[key]


def _memo_rescaled(sub: sp.csr_matrix, v: np.ndarray, key, memo: dict):
    """The candidates of `rescaled_perron(sub, v)`, computed lazily and kept in `memo` (a later check of
    the same matrix at another threshold reads them again; each is a function of the matrix alone)."""
    if key not in memo:
        memo[key] = ([], rescaled_perron(sub, v))
    done, more = memo[key]
    k = 0
    while True:
        if k < len(done):
            yield done[k]
        else:
            w = next(more, None)
            if w is None:
                return
            done.append(w)
            yield w
        k += 1


def strong_components(S: sp.csr_matrix) -> list[np.ndarray]:
    """The strongly connected components of the support of `S` (each a sorted array of rows)."""
    count, labels = csgraph.connected_components(S, directed=True, connection="strong")
    order = np.argsort(labels, kind="stable")
    return np.split(order, np.cumsum(np.bincount(labels, minlength=count))[:-1])


def _block_diagonal(S: sp.csr_matrix, parts) -> sp.csr_matrix:
    """`S` with every entry between two different parts removed."""
    label = np.full(S.shape[0], -1, dtype=np.int64)
    for k, b in enumerate(parts):
        label[np.asarray(b, dtype=np.int64)] = k
    C = S.tocoo()
    keep = label[C.row] == label[C.col]
    D = sp.csr_matrix((C.data[keep], (C.row[keep], C.col[keep])), shape=S.shape)
    D.sum_duplicates()
    return D


def _finite_by_blocks(S, u, parts, log_scale, entry_error, dense) -> FinitenessCertificate | None:
    """A finite certificate from one vector checked on every diagonal block at once (one matvec)."""
    s_lo, _ = threshold(log_scale)
    checked = _upper_ratio(_block_diagonal(S, parts), u, entry_error, dense)
    if checked is None or not checked[0] < s_lo:
        return None
    c, slack = checked
    return FinitenessCertificate("finite", c, log_scale, u, _margin_finite(c, log_scale), slack,
                                 tuple(np.sort(np.asarray(p, dtype=np.int64)) for p in parts if len(p)), None,
                                 entry_error)


def _by_blocks(S, log_scale, entry_error, dense, memo) -> FinitenessCertificate:
    # the irreducible classes of S itself: the finest acyclic partition (a block of the grammar's
    # condensation may be reducible for a sparser matrix, and a Perron vector then has zeros)
    if "components" not in memo:
        memo["components"] = strong_components(S)
    parts = memo["components"]
    n = S.shape[0]
    s_lo, s_hi = threshold(log_scale)
    vector = np.zeros(S.shape[0])
    bound = 0.0
    slack = 0.0
    undecided = []
    single = [b for b in parts if len(b) == 1]
    if single:  # a one-row block is its diagonal entry: checked all at once, with the vector 1
        rows = np.concatenate(single)
        diag = S.diagonal()[rows]
        D = sp.csr_matrix((diag, (np.arange(len(rows)), np.arange(len(rows)))), shape=(len(rows), len(rows)))
        D.eliminate_zeros()
        one = np.ones(len(rows))
        lo, hi = mulvec_bounds(D, one, entry_error)  # the same bounds `verify` recomputes on a 1×1 block
        lo, hi = ratio_down(lo, one), ratio_up(hi, one)
        over = np.flatnonzero(lo > s_hi)
        if len(over):
            r = rows[over[0]]
            full = np.zeros(S.shape[0])
            full[r] = 1.0
            g = float(lo[over[0]])
            return FinitenessCertificate("infinite", g, log_scale, full, _margin_infinite(g, log_scale), 0.0,
                                         None, np.array([r]), entry_error, float_estimate=float(diag[over[0]]))
        fine = hi < s_lo
        vector[rows[fine]] = 1.0
        bound = float(np.max(hi[fine], initial=0.0))
        for k in np.flatnonzero(~fine):
            undecided.append((float(diag[k]), rows[k:k + 1]))
    for block in parts:
        if len(block) <= 1:
            continue
        whole = len(block) == n  # one class: the block is `S` itself, its resolvent already solved
        sub = S if whole else S[block][:, block].tocsr()
        local = None
        u = _memo_resolvent(S, log_scale, memo) if whole else _resolvent_candidate(sub, log_scale)
        if u is not None:
            local = _upper_ratio(sub, u, entry_error, dense)
            if local is not None and not local[0] < s_lo:
                local = None
        rho, v = None, None
        if local is None:
            key = ("perron", int(block[0]), len(block))
            if key not in memo:
                memo[key] = perron(sub)
            rho, v = memo[key]
            local = _upper_ratio(sub, v, entry_error, dense)
            if local is not None and local[0] < s_lo:
                u = v
            else:
                local = None
        if local is not None:
            vector[block] = u
            bound = max(bound, local[0])
            slack = max(slack, local[1])
            continue
        low = _lower_ratio(sub, v, entry_error, dense)
        if low is not None and low[0] > s_hi:
            full = np.zeros(S.shape[0])
            full[block] = v
            return FinitenessCertificate("infinite", low[0], log_scale, full, _margin_infinite(low[0], log_scale),
                                         low[1], None, np.sort(block), entry_error, float_estimate=rho)
        # neither check passes on the Perron vector: when it spans many decades, the candidates of
        # `rescaled_perron` (tried only now, so every verdict the plain vector gives is unchanged)
        settled = False
        if RESCALE_SPREAD < _spread(v) < math.inf:
            for w in _memo_rescaled(sub, v, ("rescaled", int(block[0]), len(block)), memo):
                local = _upper_ratio(sub, w, entry_error, dense)
                if local is not None and local[0] < s_lo:
                    vector[block] = w
                    bound = max(bound, local[0])
                    slack = max(slack, local[1])
                    settled = True
                    break
                low = _lower_ratio(sub, w, entry_error, dense)
                if low is not None and low[0] > s_hi:
                    full = np.zeros(S.shape[0])
                    full[block] = w
                    return FinitenessCertificate("infinite", low[0], log_scale, full,
                                                 _margin_infinite(low[0], log_scale), low[1], None, np.sort(block),
                                                 entry_error, float_estimate=rho)
        if not settled:
            undecided.append((rho, block))
    if undecided:
        rho, block = max(undecided, key=lambda t: t[0])
        return FinitenessCertificate(
            "undecided", rho, log_scale, None, rows=np.sort(block), entry_error=entry_error, float_estimate=rho,
            reason=(f"on a block of {len(block)} row(s) neither a vector u > 0 with Bu <= c u, c below the "
                    "threshold, nor a vector v > 0 with Bv >= g v, g above it, checks under outward rounding"),
        )
    return FinitenessCertificate("finite", bound, log_scale, vector, _margin_finite(bound, log_scale), slack,
                                 tuple(np.sort(p) for p in parts if len(p)), None, entry_error)


@single_threaded
def verify(B, certificate: FinitenessCertificate) -> bool:
    """Re-check a certificate against `B` from its vector alone, under outward rounding.

    True when the certificate's inequalities hold for `B` (with the certificate's `entry_error`, which
    must be nonnegative): the vector is positive where it must be, the bound is on the right side of
    the threshold, a block partition (if any) covers every row once with an acyclic quotient, and the
    block of an infinite certificate names rows of `B`, each once. An undecided certificate verifies
    nothing (False).
    """
    dense = not sp.issparse(B)
    S = _csr(B)
    _validate(S)
    c = certificate
    if c.entry_error < 0 or c.verdict not in ("finite", "infinite") or c.vector is None:
        return False
    v = np.asarray(c.vector, dtype=float)
    if v.shape != (S.shape[0],):
        return False
    s_lo, s_hi = threshold(c.log_scale)
    if c.verdict == "finite":
        if not c.bound < s_lo:
            return False
        if c.blocks is None:
            checked = _upper_ratio(S, v, c.entry_error, dense)
            return checked is not None and checked[0] <= c.bound
        if not _acyclic_partition(S, c.blocks):
            return False
        for block in c.blocks:
            sub = S[block][:, block].tocsr()
            checked = _upper_ratio(sub, v[block], c.entry_error, dense)
            if checked is None or not checked[0] <= c.bound:
                return False
        return True
    if c.rows is None or not c.bound > s_hi or not _distinct_rows(c.rows, S.shape[0]):
        return False
    rows = np.asarray(c.rows, dtype=np.int64)
    sub = S[rows][:, rows].tocsr()
    checked = _lower_ratio(sub, v[rows], c.entry_error, dense)
    return checked is not None and checked[0] >= c.bound


def _distinct_rows(rows, n: int) -> bool:
    """Whether `rows` is a nonempty list of positions `0 … n − 1`, each at most once (a row listed twice would
    be read as two rows, and the radius of that matrix is not the block's)."""
    rows = np.asarray(rows)
    return bool(rows.ndim == 1 and rows.size and np.issubdtype(rows.dtype, np.integer)
                and rows.min() >= 0 and rows.max() < n and len(np.unique(rows)) == rows.size)


def _acyclic_partition(S: sp.csr_matrix, blocks) -> bool:
    n = S.shape[0]
    if not all(_distinct_rows(b, n) for b in blocks if len(b)):
        return False
    label = np.full(n, -1, dtype=np.int64)
    for k, b in enumerate(blocks):
        b = np.asarray(b, dtype=np.int64)
        if np.any(label[b] >= 0):
            return False
        label[b] = k
    if np.any(label < 0):
        return False
    C = S.tocoo()
    off = label[C.row] != label[C.col]
    m = len(blocks)
    Q = sp.csr_matrix((np.ones(int(off.sum())), (label[C.row[off]], label[C.col[off]])), shape=(m, m))
    count, _ = csgraph.connected_components(Q, directed=True, connection="strong")
    return count == m


# -- radii and abscissae of convergence located on certified verdicts ------------------------------


@dataclass(frozen=True)
class ConvergenceBracket:
    """Where a monotone certified verdict turns: every probe at or below `lo` was certified on the
    near side (`beyond` false), every probe at or above `hi` on the far side (`beyond` true), so the
    boundary — a radius or an abscissa of convergence, a singular point — lies in
    `[lo, hi]` (an end that was never probed is the search's own bound, marked by `lo_certified` /
    `hi_certified`). `undecided` lists the probes neither side certified (within
    rounding of the boundary); `value` is the midpoint the callers report. Where the undecided probes left the
    bracket wide (`SETTLED`), it holds the boundary and no one number does: `value` raises `Undecided`."""

    lo: float
    hi: float
    lo_certified: bool
    hi_certified: bool
    undecided: tuple[float, ...] = ()

    @property
    def value(self) -> float:
        """The midpoint of the bracket; raises `Undecided` where undecided probes left the bracket wide."""
        return self.settled((self.lo + self.hi) / 2, max(1.0, abs(self.lo), abs(self.hi)))

    def settled(self, number: float, scale: float) -> float:
        """`number`, read off a bracket no wider than `SETTLED` of `scale`; `Undecided` at a wider one whose
        search met probes it could not decide."""
        if self.undecided and self.hi - self.lo > SETTLED * scale:
            raise Undecided(f"the boundary lies in [{self.lo!r}, {self.hi!r}], and nothing between could be decided: "
                            "read the bracket")
        return number


SETTLED = 1e-2  # the relative width past which a bracket with undecided probes gives no one number
PROBES = (1e-12, 1e-9, 1e-6, 1e-3, 0.25)  # offsets (relative to the bracket) tried around an undecided probe


def bisect_convergence(beyond, lo: float, hi: float, tolerance, steps: int = 400,
                lo_certified: bool = False, hi_certified: bool = False) -> ConvergenceBracket:
    """Bisect `[lo, hi]` on a monotone verdict `beyond(t)` (false below the boundary, true above) that
    may raise `Undecided`. `tolerance(lo, hi)` says when to stop. An undecided probe is never read
    as either side: probes at small offsets around it (`PROBES`, relative to the bracket) are tried
    instead, and the search stops when none of them decides (the undecided band then fills the
    bracket, which is reported with the probes)."""
    undecided: list[float] = []

    def side(t: float) -> bool:  # a probe found undecided is not solved a second time
        if t in undecided:
            raise Undecided(f"the probe at {t!r} was undecided")
        return beyond(t)

    for _ in range(steps):
        if tolerance(lo, hi):
            break
        mid = (lo + hi) / 2
        if not lo < mid < hi:
            break
        try:
            if side(mid):
                hi, hi_certified = mid, True
            else:
                lo, lo_certified = mid, True
            continue
        except Undecided:
            undecided.append(mid)
        moved = False
        width = hi - lo
        for eta in PROBES:
            for p in (mid - eta * width, mid + eta * width):
                if not lo < p < hi:
                    continue
                try:
                    if side(p):
                        hi, hi_certified = p, True
                    else:
                        lo, lo_certified = p, True
                    moved = True
                except Undecided:
                    undecided.append(p)
            if moved:
                break
        if not moved:
            break
    if undecided:  # close in on the undecided band from both sides: an undecided probe bounds the search
        lo, lo_certified = _edge(side, lo, min(undecided), False, tolerance, steps, undecided, lo, lo_certified)
        hi, hi_certified = _edge(side, max(undecided), hi, True, tolerance, steps, undecided, hi, hi_certified)
    return ConvergenceBracket(lo, hi, lo_certified, hi_certified, tuple(dict.fromkeys(undecided)))


def _edge(beyond, a: float, b: float, far: bool, tolerance, steps: int, undecided: list, end: float,
          certified: bool) -> tuple[float, bool]:
    """Move the near end (`far` False: `a`, the certified near-side end, toward the undecided `b`) or the
    far end (`far` True: `b` toward the undecided `a`) by bisection, an undecided probe replacing the
    undecided bound; returns the new end. A probe decided on the other side than expected is kept as
    undecided for this search (it cannot move this end)."""
    for _ in range(steps):
        if tolerance(a, b):
            break
        mid = (a + b) / 2
        if not a < mid < b:
            break
        try:
            side = bool(beyond(mid))
        except Undecided:
            undecided.append(mid)
            side = None
        if far:
            if side is True:
                b, end, certified = mid, mid, True
            else:
                a = mid
        else:
            if side is False:
                a, end, certified = mid, mid, True
            else:
                b = mid
    return end, certified


def decided(verdict, t) -> bool | None:
    """`verdict(t)`, or None when it raises `Undecided` (a search that only moves on, never commits)."""
    try:
        return bool(verdict(t))
    except Undecided:
        return None


# -- exact rational checks (the boundary itself) ------------------------------------------------------


def exact_at_least_one(rows: np.ndarray, cols: np.ndarray, values: list, n: int, limit: int = 64) -> bool:
    """Whether `ρ(B) ≥ 1` is certified in EXACT rational arithmetic for the matrix with entries
    `values` (Python `Fraction`s, summed at repeated positions) at `(rows, cols)`: on some irreducible
    class `K` of at most `limit` rows, a vector `v > 0` (the float Perron vector, or `𝟙`, read as
    rationals) with `B_KK v ≥ v` exactly (`Matrix.le_spectralRadius_of_le_mulVec` at `c = 1`,
    `Matrix.spectralRadius_blockOn_le`). For a verdict that sits exactly on the boundary, where no
    outward-rounded check can decide, when the matrix's entries are known exactly."""
    entries: dict = {}
    for i, j, x in zip(rows.tolist(), cols.tolist(), values):
        entries[(i, j)] = entries.get((i, j), Fraction(0)) + x
    S = sp.csr_matrix(([float(x) for x in entries.values()], ([k[0] for k in entries], [k[1] for k in entries])),
                      shape=(n, n))
    for block in strong_components(S):
        if len(block) > limit:
            continue
        sub = S[block][:, block].tocsr()
        if sub.nnz == 0:
            continue
        _, v = perron(sub)
        index = {int(b): k for k, b in enumerate(block)}
        for cand in (v, np.ones(len(block))):
            if not np.all(cand > 0):
                continue
            q = [Fraction(float(c)) for c in cand]
            total = [Fraction(0)] * len(block)
            for (i, j), x in entries.items():
                if i in index and j in index:
                    total[index[i]] += x * q[index[j]]
            if all(t >= qi for t, qi in zip(total, q)):
                return True
    return False
