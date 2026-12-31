"""Linear systems on a skeleton: the mean matrix and the solves in `I − M`, component by component.

For one value per production `rows(p)` (a law, a pricing output, a weighted row),
`M(R, S) = Σ_{p∈R} rows(p) c_p(S)` (`mean_matrix`; with `cut`, the cut skeleton's in-component blocks).
When `ρ(M) < 1` every expectation over derivations is a solve of `(I − M) x = b` (`resolvent_solve`):
the expected accumulated statistic (`neumann`, II.1(e)), the expected visits (`visitation`, the
transposed system, II.2), the expected size (`expected_size`, which also runs the sign check of
I.20(a): `z ≥ 1`, and each component's own expected size at most `SIZE_LIMIT`).

`M` is block triangular in the condensation (`blocks`, bottom-up), so every solve goes one component
at a time — bottom-up, or top-down for a transposed system — each block from what is already solved:
a dense solve on a small block, sparse LU past `DENSE_BLOCK` rules. A spectral radius is the largest
over the blocks. Every verdict "is `ρ(B)` below the threshold?" — `below_one`, the sign check of
`expected_size` — is a Collatz–Wielandt vector from `certify`: `u > 0` with `B u ≤ c u`, `c < 1`,
or `v > 0` on a component with `B v ≥ g v`, `g > 1`, both under outward rounding
(`Matrix.spectralRadius_le_of_mulVec_le`, `Matrix.le_spectralRadius_of_le_mulVec`); when neither
checks, `Undecided` is raised with the numbers. The candidate `u` of a block is its resolvent
`(I − B) u = 1`, positive exactly when `ρ(B) < 1` (`I − B` a Z-matrix, Berman and Plemmons,
*Nonnegative Matrices in the Mathematical Sciences*, ch. 6, (I27), (K33)); the check is one more
matrix–vector product.

`systems` re-exports everything here; this module holds the linear half of that engine so that
the polynomial half (`systems`) stays one concern.

## Implements
II.1(e), II.2 (the linear solves), I.20(a) (the sign check); I.25(a) (`component_row_sums`); the spectral radius of a mean matrix as
a maximum over the components of the condensation.

## Scope
The solves are floating point; the verdicts are certified (`certify`). Near `ρ = 1`, within rounding,
a verdict is `Undecided` (raised), never guessed. `component_sizes` and `expected_size_unchecked`
are the floats' and decide nothing. `resolvent_solve` and `spectral_radius` run with one BLAS thread
(`certify.one_math_thread`): a threaded dense solve rounds differently per thread count, and its
output is a candidate some verdict checks.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import TYPE_CHECKING, Any

import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as spla

from .certify import FinitenessCertificate, certify_radius, identity_minus, inverse_iteration, single_threaded
from .errors import InvalidArgument, Undecided

if TYPE_CHECKING:  # annotations only: this module sits below `grammar` in the layers
    from .grammar import Grammar

MAX_DOUBLINGS = 64  # the doubling searches for a bracket (a supersolution, a boundary of convergence, a root) stop here
SIZE_LIMIT = 1.0 / (1000 * np.finfo(float).eps)  # ≈ 4.5e12: an expected size beyond is critical to the floats
MATCH = 1e-7  # the largest relative miss of a target (a count, a condition, a solved charge) returned
DENSE_EIG = 200  # a block with more rows has its spectral radius by Arnoldi (cubic dense eigvals past it)
DENSE_BLOCK = 500  # a component with more rules is solved by sparse LU, not a dense solve


def productions_by_rule(grammar: Grammar) -> list[np.ndarray]:
    """The positions of each rule's productions, ascending (one pass over the productions)."""
    order = np.argsort(grammar.prod_rule, kind="stable")
    return np.split(order, np.cumsum(grammar.n)[:-1])


def blocks(grammar: Grammar, keep: np.ndarray | None = None) -> list[np.ndarray]:
    """The rule indices of each component of the condensation, bottom-up: the blocks a matrix on the
    dependency graph is triangular in. With `keep` (a boolean mask over rules), the blocks of the
    sub-matrix on the kept rules, renumbered."""
    out = [np.array(c.rules, dtype=np.int64) for c in grammar.condensation]
    if keep is None:
        return out
    keep = np.asarray(keep, dtype=bool)
    position = np.cumsum(keep) - 1
    return [position[b[keep[b]]] for b in out if keep[b].any()]


def by_rule(grammar: Grammar, values: np.ndarray, columns: sp.spmatrix) -> sp.csr_matrix:
    """`Σ_{p∈R} values(p) columns[p, :]`, sparse: the per-rule aggregate of a per-production matrix."""
    values = np.asarray(values, dtype=float)
    agg = sp.csr_matrix((values, (grammar.prod_rule, np.arange(len(values)))),
                        shape=(len(grammar.rules), len(values)))
    return (agg @ columns).tocsr()


def mean_matrix(grammar: Grammar, rows: np.ndarray, cut: bool = False, sparse: bool = False):
    """`M(R, S) = Σ_{p∈R} rows(p) c_p(S)`; with `cut`, the cut skeleton's (in-component blocks only).

    A CSR matrix with `sparse` — what every solve here uses — aggregated from the sparse references;
    without, the dense `rules × rules` array (the public reading).
    """
    refs = grammar.C_cut_sparse if cut else grammar.C_sparse
    M = by_rule(grammar, rows, refs.astype(float))
    return M if sparse else M.toarray()


def _require_triangular(S: sp.csr_matrix, parts: list[np.ndarray]) -> None:
    """Refuse `parts` in which `S` is not block triangular bottom-up: every row in one part, and no entry
    of a row in a later part. Read block by block over anything else, a radius or a solve is wrong."""
    n = S.shape[0]
    order = np.concatenate(parts) if len(parts) else np.zeros(0, dtype=np.int64)
    covered = np.array_equal(np.sort(order), np.arange(n))
    label = np.zeros(n, dtype=np.int64)
    if covered:
        label[order] = np.repeat(np.arange(len(parts)), [len(b) for b in parts])
    if not covered or np.any(label[S.indices] > np.repeat(label, np.diff(S.indptr))):
        raise InvalidArgument("parts must hold every row once, in an order in which no row has an entry in a later "
                              "part (the condensation bottom-up, linear.blocks)")


@single_threaded
def spectral_radius(M, parts: list[np.ndarray] | None = None) -> float:
    """`ρ(M)`, the largest modulus of an eigenvalue (0 for an empty matrix).

    With `parts` (the condensation `blocks`), the maximum over the diagonal blocks — `M` is block
    triangular in them, else `InvalidArgument` — each read by `component_radius`. Without them the eigenvalues are
    asked for, by the Arnoldi method past `DENSE_EIG` rows. A matrix with a NaN is refused.
    """
    if np.isnan(M.data if sp.issparse(M) else np.asarray(M, dtype=float)).any():
        raise InvalidArgument("spectral_radius: the matrix has a NaN entry")
    if parts is not None:
        S = sp.csr_matrix(M)
        _require_triangular(S, parts)
        single = [b for b in parts if len(b) == 1]  # a one-rule block: its radius is its diagonal entry
        radius = float(np.max(np.abs(S.diagonal()[np.concatenate(single)]), initial=0.0)) if single else 0.0
        wide = [b for b in parts if len(b) > 1]
        return max([radius] + [component_radius(B) for B in diagonal_blocks(S, wide)])
    return _block_radius(M)


def diagonal_blocks(S: sp.csr_matrix, parts: list[np.ndarray]) -> list[sp.csr_matrix]:
    """The diagonal blocks `S[b][:, b]` of a square CSR matrix, in one pass over its entries."""
    n = S.shape[0]
    part_of = np.full(n, -1, dtype=np.int64)  # rules in no part are left out
    local = np.zeros(n, dtype=np.int64)
    for k, b in enumerate(parts):
        part_of[b] = k
        local[b] = np.arange(len(b))
    S = S.tocoo()
    keep = (part_of[S.row] == part_of[S.col]) & (part_of[S.row] >= 0)
    row, col, data = S.row[keep], S.col[keep], S.data[keep]
    order = np.argsort(part_of[row], kind="stable")
    row, col, data = row[order], col[order], data[order]
    bounds = np.searchsorted(part_of[row], np.arange(len(parts) + 1))
    return [sp.csr_matrix((data[a:z], (local[row[a:z]], local[col[a:z]])), shape=(len(b), len(b)))
            for b, a, z in zip(parts, bounds[:-1], bounds[1:])]


def perron(B: Any) -> tuple[float, np.ndarray]:
    """`(ρ, v)` of an irreducible nonnegative block: its spectral radius and the positive right eigenvector, largest
    entry one (`certify.inverse_iteration`; of the transpose, the left one). `Undecided` where the iteration does not settle."""
    found = inverse_iteration(B)
    if found is None:
        raise Undecided("the Perron vector of a cyclic component did not settle in floats: the entries of its mean "
                        "matrix lie too many orders of magnitude apart")
    return found


def component_radius(B: Any) -> float:
    """`ρ(B)` of a diagonal block: `perron`'s, or an eigenvalue where that does not settle or an entry is negative."""
    found = None if sp.csr_matrix(B).data.min(initial=0.0) < 0 else inverse_iteration(B)
    return _block_radius(B) if found is None else found[0]


def _block_radius(M) -> float:
    if sp.issparse(M):
        if M.shape[0] > DENSE_EIG:
            try:
                return float(np.abs(spla.eigs(M.astype(float), k=1, which="LM", return_eigenvectors=False,
                                              v0=np.ones(M.shape[0]))[0]))  # a fixed start: reproducible
            except spla.ArpackNoConvergence:
                pass  # the dense eigenvalues below, cubic but certain
        M = M.toarray()
    return float(np.max(np.abs(np.linalg.eigvals(M)))) if M.size else 0.0


def below_one(B, scale: float = 1.0) -> bool:
    """Whether `ρ(B) < scale` for a nonnegative square matrix `B` (dense or sparse), certified.

    True with a checked `u > 0`, `B u ≤ c u`, `c < scale`; False with a checked `v > 0` on a block,
    `B v ≥ g v`, `g > scale` (`certify.certify_radius`). Raises `Undecided` when neither checks.
    """
    return _decided(certify_radius(B, float(np.log(scale)) if scale != 1.0 else 0.0))


def _decided(cert: FinitenessCertificate) -> bool:
    if cert.undecided:
        raise Undecided(f"the floats cannot tell whether the spectral radius is below the threshold: "
                        f"{cert.describe()}", cert, cert.float_estimate)
    return cert.finite


@single_threaded
def resolvent_solve(M, b: np.ndarray, transpose: bool = False, parts: list[np.ndarray] | None = None) -> np.ndarray:
    """`x` with `(I − M) x = b` (`(I − Mᵀ) x = b` with `transpose`): `Σ_k M^k b` when `ρ(M) < 1`.

    `b` is a vector or a matrix of right-hand sides. With `parts` (the condensation `blocks`, in which
    `M` is block triangular, else `InvalidArgument`), it is solved one component at a time — bottom-up, or top-down for the
    transposed system — each from what is already solved, by a dense solve on a small block and sparse
    LU on a large one. Without, one solve of the whole (for a matrix that is one component, or a test
    oracle). A singular block raises `numpy.linalg.LinAlgError`.
    """
    if parts is not None:
        return _solve_by_blocks(sp.csr_matrix(M, dtype=float), np.asarray(b, dtype=float), transpose, parts)
    if sp.issparse(M):
        if M.shape[0] <= DENSE_BLOCK:
            M = M.toarray()
        else:
            return _sparse_solve(M.T if transpose else M, b)
    return np.linalg.solve(identity_minus(M.T if transpose else M), b)


def _sparse_solve(M, b: np.ndarray) -> np.ndarray:
    A = sp.identity(M.shape[0], format="csc") - sp.csc_matrix(M)
    try:
        with np.errstate(all="ignore"):
            return spla.splu(A).solve(np.asarray(b, dtype=float))
    except RuntimeError as err:  # "Factor is exactly singular"
        raise np.linalg.LinAlgError(str(err)) from err


def _solve_by_blocks(S: sp.csr_matrix, b: np.ndarray, transpose: bool, parts: list[np.ndarray]) -> np.ndarray:
    """Block forward substitution on `S` permuted into the order of `parts` (one pass over its entries)."""
    _require_triangular(S, parts)
    if transpose:
        S = S.T.tocsr()
        parts = parts[::-1]  # top-down: a component reads the visits of the components above it
    parts = [np.sort(p) for p in parts]
    order = np.concatenate(parts) if parts else np.zeros(0, dtype=np.int64)
    position = np.empty_like(order)
    position[order] = np.arange(len(order))
    P = S[order].tocoo()
    P = sp.csr_matrix((P.data, (P.row, position[P.col])), shape=S.shape)  # rows and columns in block order
    indptr, indices, data = P.indptr, P.indices, P.data
    rows = np.repeat(np.arange(P.shape[0]), np.diff(indptr))
    y = np.zeros((len(order),) + b.shape[1:])  # the solution in block order
    bp = b[order]
    start = 0
    for block in parts:
        a, z = start, start + len(block)
        start = z
        seg = slice(indptr[a], indptr[z])
        cols, vals, at = indices[seg], data[seg], rows[seg] - a
        inner = cols >= a  # columns of this block (nothing above it is solved, nothing above is referenced)
        rhs = bp[a:z].copy()
        below = ~inner
        if below.any():
            if b.ndim == 1:
                rhs += np.bincount(at[below], vals[below] * y[cols[below]], minlength=z - a)
            else:
                np.add.at(rhs, at[below], vals[below, None] * y[cols[below]])
        if not inner.any():
            y[a:z] = rhs
            continue
        if z - a == 1:  # one rule with a reference to itself
            with np.errstate(divide="ignore", invalid="ignore"):  # a self-loop of weight one: singular, read by the caller
                y[a:z] = rhs / (1.0 - vals[inner].sum())
        elif z - a <= DENSE_BLOCK:
            A = np.eye(z - a)
            np.add.at(A, (at[inner], cols[inner] - a), -vals[inner])
            y[a:z] = np.linalg.solve(A, rhs)
        else:
            B = sp.csr_matrix((vals[inner], (at[inner], cols[inner] - a)), shape=(z - a, z - a))
            y[a:z] = _sparse_solve(B, rhs)
    x = np.zeros_like(b, dtype=float)
    x[order] = y
    return x


def neumann(grammar: Grammar, rows: np.ndarray, source: np.ndarray, cut: bool = False) -> np.ndarray:
    """`Σ_k M^k source`: the solution of `(I − M) x = source` at `M = mean_matrix(grammar, rows, cut)`,
    component by component bottom-up."""
    return resolvent_solve(mean_matrix(grammar, rows, cut, sparse=True), source, parts=blocks(grammar))


def visitation(grammar: Grammar, rows: np.ndarray, start: int) -> np.ndarray:
    """`v_s = Σ_k (Mᵀ)^k 𝟙_s`: the solution of `v = 𝟙_s + Mᵀ v`, the expected visits per rule (II.2),
    component by component top-down.

    Lean: the expected visits are `PricedGrammars.LawVisitation.visits` (an ENNReal sum over complete
    derivations, true even when infinite); at a subcritical law they are finite
    (`PricedGrammars.LawVisitation.visits_ne_top`) and equal the Neumann series of the mean matrix
    (`PricedGrammars.LawVisitation.toReal_visits`; at a law that finishes with probability one,
    `PricedGrammars.LawVisitation.visits_eq_tsum_pow`). Applications of a production are visits times
    the row (`PricedGrammars.LawVisitation.uses_eq_visits_mul`). The bridges to the shipped readings:
    `PricedGrammars.LawVisitation.toReal_visits_eq_expectedVisits`,
    `PricedGrammars.LawVisitation.toReal_visits_eq_treeLawVisitation`,
    `PricedGrammars.LawVisitation.toReal_visits_eq_drawnTreeLawVisitation`, and at a priced grammar
    `PricedGrammars.LawVisitation.visits_ne_top_and_toReal_eq_priced_expectedVisits`, whose expected
    visits are `meanVisitation`
    (`PricedGrammars.VisitationNeumann.expectedVisits_eq_meanTreeLawVisitation`). The float solve itself is not
    certified here (`measure.visitation.visits_bracket` encloses the exact value)."""
    e = np.zeros(len(grammar.rules))
    e[start] = 1.0
    return resolvent_solve(mean_matrix(grammar, rows, sparse=True), e, transpose=True, parts=blocks(grammar))


def expected_sizes(grammar: Grammar, rows: np.ndarray) -> np.ndarray | None:
    """`(I − M)^{-1} 1` at `M = mean_matrix(grammar, rows)`, unchecked, component by component."""
    return expected_size_unchecked(mean_matrix(grammar, rows, sparse=True), blocks(grammar))


def expected_size(M, parts: list[np.ndarray] | None = None) -> np.ndarray | None:
    """I.20(a): `z = (I − M)^{-1} 1`, the expected size from each rule, when the sign check passes.

    `certified_expected_size` without its certificate: `z`, or None when the law is certified not
    subcritical or is too close to critical for the floats (a component's own expected size above
    `SIZE_LIMIT`); raises `Undecided` when neither side certifies.
    """
    return certified_expected_size(M, parts)[0]


def certified_expected_size(M, parts: list[np.ndarray] | None = None, limit: bool = True
                            ) -> tuple[np.ndarray | None, FinitenessCertificate | None]:
    """I.20(a) with its certificate: `(z, cert)`.

    The sign check passes when `z = (I − M)^{-1} 1` is finite with `z ≥ 1`, no component is critical
    to the floats (the expected size of each component's own walk, `(I − M_CC)^{-1} 1`
    (`component_sizes`), at most `SIZE_LIMIT`), and `ρ(M) < 1` is certified: those component sizes,
    checked block by block, satisfy `M_CC u ≤ c u`, `c < 1`, under outward rounding (`certify`). Then
    `(z, cert)` with the finite certificate. `(None, cert)` with an infinite certificate when the law
    is not subcritical, `(None, None)` when it is too close to critical for the floats (no verdict
    claimed: the caller's refusal says "too close to critical for double precision"); `Undecided`
    is raised when the floats cannot tell either way. (`z` itself may be far larger than the
    component sizes: a long chain of subcritical components multiplies them.) With `limit=False` the
    `SIZE_LIMIT` resolution refusal is not applied (the flat law near its singular point).
    """
    z = expected_size_unchecked(M, parts)
    if z is None or not (np.all(np.isfinite(z)) and np.all(z >= 1 - 1e-12)):
        cert = certify_radius(M, parts=parts)
        if cert.infinite:
            return None, cert
        raise Undecided("the expected-size solve fails although the law is not certified supercritical: "
                        f"{cert.describe()}", cert, cert.float_estimate)
    local = component_sizes(M, parts)
    if local is None or (limit and not np.all(local <= SIZE_LIMIT)):
        return None, None
    cert = certify_radius(M, parts=parts if parts is not None else [np.arange(M.shape[0])],
                          block_candidate=local)
    if cert.finite:
        return z, cert
    if cert.infinite:
        return None, cert
    raise Undecided(f"the sign check passes in the floats but subcriticality does not certify: {cert.describe()}",
                    cert, cert.float_estimate)


def component_sizes(M, parts: list[np.ndarray] | None = None) -> np.ndarray | None:
    """`(I − M_CC)^{-1} 1` on each diagonal block `C` of `parts` (the whole matrix without): how near
    each component is to critical on its own. None when a block of `I − M` is singular."""
    if parts is None:
        return expected_size_unchecked(M)
    S = sp.csr_matrix(M, dtype=float)
    out = np.empty(M.shape[0])
    single = [b for b in parts if len(b) == 1]
    if single:
        k = np.concatenate(single)
        with np.errstate(divide="ignore"):
            out[k] = 1.0 / (1.0 - S.diagonal()[k])  # a one-rule block: 1 / (1 − its self-loop)
        if not np.all(np.isfinite(out[k])):
            return None
    wide = [b for b in parts if len(b) > 1]
    try:
        for b, B in zip(wide, diagonal_blocks(S, wide)):
            out[b] = resolvent_solve(B, np.ones(len(b)))
    except np.linalg.LinAlgError:
        return None
    return out


def expected_size_unchecked(M, parts: list[np.ndarray] | None = None) -> np.ndarray | None:
    """`(I − M)^{-1} 1` as the floats give it (None when a block of `I − M` is singular); no sign check."""
    try:
        return resolvent_solve(M, np.ones(M.shape[0]), parts=parts)
    except np.linalg.LinAlgError:
        return None


# -- in-component row sums (I.25(a)) -------------------------------------------------------


@dataclass(frozen=True, eq=False)
class ComponentRowSums:
    """The in-component row sums of one component of a pricing output (I.25(a)).

    - `rules` names the component's rules; `kind` is "acyclic", "linear" or "branching" (I.D1).
    - `row_sums[i]` is `Σ_{T∈C} M(S, T)` at the `i`-th rule `S`: in a linear component every production
      references the component at most once, so it is the probability of staying in `C`.
    - `has_exit[i]` says whether `S` has an exit (a production referencing nothing in `C`).
    - `radius` is `ρ(M|_C)`, the float radius of the diagonal block, read for comparison only.
    In a linear component every row sum is `≤ 1`, strictly below one at a rule with an exit, and
    `ρ(M|_C) < 1` follows with no fixed point computed (the component has an exit, I.4); in a branching
    component a row sum above one is compatible with safety (I.25(b)).
    """

    rules: tuple[str, ...]
    kind: str
    row_sums: np.ndarray
    has_exit: np.ndarray
    radius: float

    @property
    def linear(self) -> bool:
        """Whether the component is linear."""
        return self.kind == "linear"

    @property
    def stay_bound(self) -> float:
        """`max_{S∈C} Σ_{T∈C} M(S, T)`: at most one in a linear component (0 for an empty row set)."""
        return float(np.max(self.row_sums, initial=0.0))


def component_row_sums(priced: Any) -> tuple[ComponentRowSums, ...]:
    """The in-component row sums of the pricing output, one record per component, bottom-up
    (I.25(a)). Reads the pricing output `P` (a cut pricing's cut law on the full skeleton) and the
    skeleton's references; computes no fixed point beyond the pricing's own. A measurement."""
    from .priced import pricing_of  # upward, inside the function (ARCHITECTURE §3)

    priced = pricing_of(priced, "component_row_sums")
    grammar = priced.grammar
    M = mean_matrix(grammar, np.asarray(priced.probabilities.array, dtype=float), sparse=True)
    refs = grammar.C_sparse
    out = []
    for comp in grammar.condensation:
        rules = np.array(comp.rules, dtype=np.int64)
        inside = np.zeros(len(grammar.rules), dtype=bool)
        inside[rules] = True
        block = M[rules][:, rules]
        sums = np.asarray(block.sum(axis=1)).ravel()
        stays = np.asarray(refs[:, inside].sum(axis=1)).ravel() > 0  # a production that stays in C
        exits = np.bincount(grammar.prod_rule[~stays], minlength=len(grammar.rules))[rules] > 0
        out.append(ComponentRowSums(tuple(grammar.rules[i] for i in rules), comp.kind, sums, exits,
                                    component_radius(block)))
    return tuple(out)
