"""The law of greatest entropy under a whole-grammar radius target `ρ(M) = r < 1` (II.37(f)), searched in log-weight
coordinates.

`max_entropy_at_radius` names its candidate by a log-weight table `θ` (II.53), whose law is the named law of `θ`
(I.35), moves each cyclic piece of the support onto the target along its own size tilt, maximises the entropy
from the start by BFGS (then on the faces `θ = −∞`), and enters the law found on its support by the chart, with
the certificate `RadiusCertificate` (global at `r = 0`, local at `0 < r < 1`). A piece of `measure.maxent`, which
re-exports every name here: the mathematics, the Lean names and the scope are in that module's docstring.
"""

from __future__ import annotations

import itertools
import math
from dataclasses import dataclass
from typing import Any

import numpy as np
import scipy.sparse as sp
from scipy.optimize import brentq, minimize
from scipy.sparse import csgraph

from .. import charge as charges
from .. import graph, named
from ..errors import InvalidArgument, SolveFailed
from ..systems import MAX_DOUBLINGS, log_least_solution
from . import common

# ================================================================================================
# The law of greatest entropy under a whole-grammar radius target (II.37(f)), searched in log-weight coordinates
# (probabilities are output only): the candidate is a log-weight table `θ` (II.53), its law the named law of
# `θ` (I.35), and it enters by the chart; no probability row is formed, scaled or renormalised.

RADIUS_TILT = 1e-7  # how closely a piece's tilt is bracketed before all of them are settled together
SETTLE_STEPS = 40  # the most Newton steps that settling takes
ROUNDINGS = 4  # the roundings of one evaluation of the tree system that the tree totals are solved to
RADIUS_STARTS = 6  # the multi-start search's starting tables (the unit weights, then seeded random tables)
RADIUS_FACES = (1e-2, 1e-4, 1e-7)  # a named-row probability below one of these at a search's optimum: its production
# is tried on the face θ = −∞ (the face is kept when the search there does at least as well)
RADIUS_MATCH = 1e-8  # the largest miss of the radius target returned (absolute)
RADIUS_SPREAD = 2.0  # the random starting tables' log-weights are drawn from N(0, RADIUS_SPREAD²)
RADIUS_GRADIENT = 1e-6  # the local certificate's tolerance on the gradient along the constraint (nats per unit θ),
# relative to the entropy where that is above one
RADIUS_CURVATURE = 1e-7  # the local certificate's tolerance on the reduced Hessian's largest eigenvalue
RADIUS_STEP = 1e-5  # the step of the central differences that read the reduced Hessian
RADIUS_REOPEN = (1e-2, 1e-4, 1e-6)  # the named-row probabilities at which a dropped production is reopened
ZERO_EXHAUSTIVE = 14  # at r = 0 the supports are searched exhaustively up to this many in-component productions,
ZERO_ORDERS = 5040  # or up to this many orders of the rules of the cyclic components (one component of 7 rules)
ZERO_MOVES = 5000  # past both, the most single-rule moves the search tries


@dataclass(frozen=True)
class RadiusCertificate:
    """What the search certifies about the law it returns (`MaxEntropyAtRadius.certificate`; II.37(f)).

    - `kind`: "global" when the maximum is certified over every proper law meeting the target (at `r = 0`, by an
      exhaustive search over the acyclic supports), "local" when only the local conditions below are checked and
      hold, "none" when nothing is certified: the conditions fail or the floats cannot decide them, or, at `r = 0` on a grammar too large for the
      exhaustive search, the law is the best a search found and the fields below are `nan`;
    - `gradient`: the largest entry of the gradient of `H(s)` along the constraint surface `ρ = r` in the free
      log-weights (zero at a stationary point; the gauge and the size tilt are flat directions of it);
    - `curvature`: the largest eigenvalue of the Hessian of `H(s)` on that surface, the flat directions projected
      out (below zero at a strict local maximum on the face; `nan` with no free direction);
    - `reopen_gain`: the largest change of `H(s)` when a dropped production is reopened at the named-row
      probabilities `RADIUS_REOPEN` and the table is moved back onto the target (negative: reopening loses
      entropy; `-inf` when nothing is dropped);
    - `multiplier`: the least multiplier of the pieces' radius constraints `ρ_K = r` (each cyclic piece of the
      support sits at the target; `≥ 0` where raising a piece's radius would raise the entropy, so that its
      constraint binds; `inf` with no piece);
    - `supports`: at `r = 0`, the number of acyclic supports compared, the maximal ones among them, when the
      search is exhaustive (0 otherwise).
    """

    kind: str
    gradient: float
    curvature: float
    reopen_gain: float
    multiplier: float = math.inf
    supports: int = 0


@dataclass(frozen=True, eq=False)
class MaxEntropyAtRadius:
    """The best law a local search found under a whole-grammar radius target (II.37(f)): the law of greatest entropy where
    `certificate.kind` is "global", one that no small change improves where it is "local", and a law met on the way,
    with nothing proved of it, where it is "none".

    `priced` is the law's pricing on its support (the grammar restricted to the productions it uses,
    preconditioned at the start): its pricing output is the law; `entropy` is the derivation entropy `H(s)`;
    `radius` the spectral radius of the law's mean matrix on the full grammar (the target, to `RADIUS_MATCH`);
    `dropped` the productions the law gives zero (empty when it is strictly positive); `kept` the input grammar's
    keys of the support's productions, in the support grammar's order (the support renumbers a rule's
    productions); `starts` the number of starting tables that reached a law meeting the target; `log_weights` the
    log-weight table `θ` whose named law it is (`−inf` on the dropped productions; any table of its gauge orbit
    names the same law, II.53(b)); `certificate` what is certified about the maximum (`RadiusCertificate`).
    """

    priced: Any
    entropy: float
    radius: float
    dropped: tuple
    kept: tuple
    starts: int
    log_weights: np.ndarray | None = None
    certificate: RadiusCertificate | None = None


class _RadiusFrame:
    """The named laws of log-weight tables on one grammar, read for the radius target: the law, the radius of each
    cyclic piece of its support, its entropy from the start and their gradients in the free log-weights; the
    projection onto the target by one size tilt per piece."""

    def __init__(self, g: Any, s: int, r: float):
        self.g, self.s, self.r = g, s, r
        self.n_p, self.n_r = len(g.productions), len(g.rules)
        self.C = np.asarray(g.C_sparse.toarray(), dtype=float)
        self.agg = np.zeros((self.n_r, self.n_p))
        self.agg[g.prod_rule, np.arange(self.n_p)] = 1.0
        self.refs = [np.repeat(np.arange(self.n_r), self.C[p].astype(int)) for p in range(self.n_p)]

    def log_totals(self, theta: np.ndarray, rules: np.ndarray | None = None) -> np.ndarray | None:
        """`ln Z` at every rule (at the rules of the mask `rules`, closed under references, when given; `nan` at the
        others), the least solution of the tree system at the weights `e^θ` (I.33), by Newton's method from zero
        (monotone below the least solution, where the Jacobian's radius stays below one at an interior table): the
        search's float reading. Close to a radius of one the steps settle at the rounding of a sweep times the solve's
        `(I − J)^{-1}`, which is where they stop. None outside the natural domain (a total infinite or zero, a Jacobian of radius one
        on the way, or no convergence); the law returned is read again by the certified solve at install."""
        with np.errstate(over="ignore"):
            w = np.exp(theta)
        if not np.all(np.isfinite(w)):
            return None
        sub = np.arange(self.n_r) if rules is None else np.flatnonzero(rules)
        rule_of = self.g.prod_rule
        Z = np.zeros(self.n_r)
        eye = np.eye(len(sub))
        for _ in range(200):
            mono = np.array([np.prod(Z[sl]) for sl in self.refs]) * w
            F = self.agg @ mono
            J = np.zeros((self.n_r, self.n_r))
            for p, sl in enumerate(self.refs):
                if w[p] == 0.0 or (rules is not None and not rules[rule_of[p]]):
                    continue
                for k, S in enumerate(sl):
                    J[rule_of[p], S] += w[p] * np.prod(np.delete(Z[sl], k))
            Js = J[np.ix_(sub, sub)]
            try:
                step, spread = np.linalg.solve(eye - Js, np.column_stack([F[sub] - Z[sub], F[sub]])).T
            except np.linalg.LinAlgError:
                return None
            noise = ROUNDINGS * np.finfo(float).eps * spread
            if not np.all(np.isfinite(step)) or np.any(spread < 0) or np.any(step < -np.maximum(noise, 1e-300)):
                return None  # past the least solution: the Jacobian's radius reached one (outside, or critical)
            new = Z[sub] + np.maximum(step, 0.0)
            done = np.all(np.abs(step) <= np.maximum(noise, 1e-300))
            Z[sub] = new
            if np.max(new, initial=0.0) > 1e200:
                return None
            if done:
                break
        else:
            return None
        if np.any(Z[sub] <= 0):
            return None
        if len(sub) and not float(np.max(np.abs(np.linalg.eigvals(Js)))) < 1.0:
            return None
        out = np.full(self.n_r, np.nan)
        out[sub] = np.log(Z[sub])
        return out

    def closure(self, theta: np.ndarray, K: np.ndarray) -> np.ndarray:
        """The rules reachable from the piece `K` through the productions of positive weight (`K` included)."""
        live = np.isfinite(theta)
        mask = np.zeros(self.n_r, dtype=bool)
        mask[K] = True
        stack = list(K)
        while stack:
            R = stack.pop()
            for p in np.flatnonzero(live & (self.g.prod_rule == R)):
                for S in self.refs[p]:
                    if not mask[S]:
                        mask[S] = True
                        stack.append(S)
        return mask

    def pieces(self, free: np.ndarray) -> list[np.ndarray]:
        """The cyclic strongly connected pieces of the support (the rules joined by the free productions' references),
        bottom-up: a piece comes after every piece it references."""
        A = (self.agg * free[None, :]) @ self.C > 0
        count, labels = csgraph.connected_components(sp.csr_matrix(A), directed=True, connection="strong")
        below: dict[int, set] = {k: set() for k in range(count)}
        for R, S in zip(*np.nonzero(A)):
            if labels[R] != labels[S]:
                below[int(labels[R])].add(int(labels[S]))
        order, done = [], set()

        def visit(k: int) -> None:
            if k in done:
                return
            done.add(k)
            for j in below[k]:
                visit(j)
            order.append(k)

        for k in range(count):
            visit(k)
        out = []
        for k in order:
            rules = np.flatnonzero(labels == k)
            if len(rules) > 1 or A[rules[0], rules[0]]:
                out.append(rules)
        return out

    def read(self, theta: np.ndarray, pieces: list[np.ndarray], full: bool = True) -> dict | None:
        """The named law of `θ` and what the search reads of it; None outside the natural domain (a tree total
        infinite or zero at some rule) or where a piece is not subcritical. `full=False`: only the pieces' radii, read
        on the rules they reach (the rules above them may still lie outside)."""
        rules = None if full else self.closure(theta, np.concatenate(pieces))
        log_Z = self.log_totals(theta, rules)
        return None if log_Z is None else self.law_of(theta, log_Z, pieces, rules)

    def law_of(self, theta: np.ndarray, log_Z: np.ndarray, pieces: list[np.ndarray], rules: np.ndarray | None = None
               ) -> dict | None:
        """`read` at the tree totals `log_Z` in hand (on the mask `rules`: the pieces' radii alone)."""
        with np.errstate(invalid="ignore"):
            log_Q = named.log_named_rows(self.g, theta, np.where(np.isfinite(log_Z), log_Z, 0.0))
        if rules is not None:
            log_Q = np.where(rules[self.g.prod_rule], log_Q, -np.inf)
        Q = np.where(np.isfinite(log_Q), np.exp(np.where(np.isfinite(log_Q), log_Q, 0.0)), 0.0)
        M = self.agg @ (Q[:, None] * self.C)
        radii = []
        for K in pieces:
            w = np.linalg.eigvals(M[np.ix_(K, K)])
            radii.append(float(np.max(np.abs(w))))
        if any(not rho < 1.0 for rho in radii):
            return None
        if rules is not None:
            return {"radii": radii}
        try:
            V = np.linalg.inv(np.eye(self.n_r) - M)
        except np.linalg.LinAlgError:
            return None
        with np.errstate(divide="ignore", invalid="ignore"):
            plogp = np.where(Q > 0, Q * np.where(Q > 0, log_Q, 0.0), 0.0)
        Hvec = V @ (-(self.agg @ plogp))
        return {"theta": theta, "log_Z": log_Z, "log_Q": log_Q, "Q": Q, "M": M, "V": V, "radii": radii,
                "rho": max(radii, default=0.0), "H": float(Hvec[self.s]), "Hvec": Hvec}

    def gradients(self, law: dict, free: np.ndarray, pieces: list[np.ndarray]) -> tuple[np.ndarray, np.ndarray]:
        """`(∇H(s), [∇ρ_K])` in the free log-weights: `∂ ln Z(R)/∂θ_q = v_R(R_q) Q_q`, so
        `∂ ln Q_p/∂θ_q = [p = q] + Σ_S c_p(S) ∂ln Z(S)/∂θ_q − ∂ ln Z(R_p)/∂θ_q`; `H` and each piece's radius `ρ_K`
        (its Perron vectors) read through the rows."""
        g, Q, V = self.g, law["Q"], law["V"]
        T = V[:, g.prod_rule] * Q[None, :]
        L = np.eye(self.n_p) + self.C @ T - T[g.prod_rule]
        dQ = (Q[:, None] * L)[:, free]
        with np.errstate(invalid="ignore"):
            dH_dQ = np.where(Q > 0, V[self.s][g.prod_rule] * (self.C @ law["Hvec"] - law["log_Q"] - 1.0), 0.0)
        return dH_dQ @ dQ, self.slopes(law["M"], pieces)[1] @ dQ

    def slopes(self, M: np.ndarray, pieces: list[np.ndarray]) -> tuple[np.ndarray, np.ndarray]:
        """The radius `ρ_K` of each piece of the mean matrix `M` and its slopes `∂ρ_K/∂Q_p`, by its Perron vectors."""
        radii, W = np.zeros(len(pieces)), np.zeros((len(pieces), self.n_p))
        for i, K in enumerate(pieces):
            B = M[np.ix_(K, K)]
            w, VR = np.linalg.eig(B)
            x = np.abs(np.real(VR[:, int(np.argmax(np.abs(w)))]))
            wl, VL = np.linalg.eig(B.T)
            y = np.abs(np.real(VL[:, int(np.argmax(np.abs(wl)))]))
            xs, ys = np.zeros(self.n_r), np.zeros(self.n_r)
            xs[K], ys[K] = x, y
            radii[i], denom = float(np.max(np.abs(w))), float(y @ x)
            if denom > 0:
                W[i] = ys[self.g.prod_rule] * (self.C @ xs) / denom
        return radii, W

    def directions(self, free: np.ndarray, pieces: list[np.ndarray]) -> np.ndarray:
        """The size-tilt direction of each piece: one on the free productions of its rules (a column per piece)."""
        D = np.zeros((self.n_p, len(pieces)))
        for i, K in enumerate(pieces):
            D[:, i] = np.isin(self.g.prod_rule, K) & free
        return D

    def project(self, theta: np.ndarray, free: np.ndarray, pieces: list[np.ndarray]) -> dict | None:
        """The table moved onto the target piece by piece, bottom-up, each piece along its own size tilt (which
        changes no row below it): `t_K` by Brent's method on `ρ_K(t) = r`, `ρ_K` read as one beyond the tilt's end
        (where the piece's named law is critical or its total diverges), then all of them together (`settle`). None when
        there is no cyclic piece."""
        if not pieces:
            return None
        D = self.directions(free, pieces)
        theta = theta.copy()
        for i, K in enumerate(pieces):
            one = D[:, i]

            def gap(t: float, K=K, one=one) -> float:
                law = self.read(theta + t * one, [K], full=False)
                return (1.0 if law is None else law["radii"][0]) - self.r

            lo, hi = -1.0, 1.0
            g0 = gap(0.0)
            if g0 == 0.0:
                continue
            if g0 < 0:
                lo = 0.0
                for _ in range(MAX_DOUBLINGS):
                    if gap(hi) > 0:
                        break
                    lo, hi = hi, 2 * hi
                else:
                    return None
            else:
                hi = 0.0
                for _ in range(MAX_DOUBLINGS):
                    if gap(lo) < 0:
                        break
                    hi, lo = lo, 2 * lo
                else:
                    return None
            t, back = brentq(gap, lo, hi, xtol=RADIUS_TILT, maxiter=300), RADIUS_TILT
            while gap(t) >= 1.0 - self.r and back < 1.0:  # just past the tilt's end: back inside
                t, back = t - back, 2 * back
            theta = theta + t * one
        return self.settle(theta, D, pieces)

    def settle(self, theta: np.ndarray, D: np.ndarray, pieces: list[np.ndarray]) -> dict | None:
        """The law on the target near the table `θ`, by Newton's method on the tilts and the tree totals together: the rows
        sum to one and every `ρ_K = r`. Near a radius of one the totals move with the square root of the distance to the
        tilt's end, so a solve at a given tilt has few digits; this system has no such corner, and its solution,
        subcritical, is the least one of the tree system."""
        z = self.log_totals(theta)
        if z is None:
            return None
        n, t = self.n_r, np.zeros(len(pieces))
        L = np.hstack([self.C - self.agg.T, D])  # ln Q_p = θ_p + L_p·(z, t)
        for _ in range(SETTLE_STEPS):
            with np.errstate(over="ignore", invalid="ignore"):
                Q = np.exp(theta + L @ np.concatenate([z, t]))
                sums, dQ = self.agg @ Q, Q[:, None] * L
            if not np.all(np.isfinite(dQ)) or np.any(sums <= 0):
                return None
            radii, W = self.slopes(self.agg @ (Q[:, None] * self.C), pieces)
            try:
                step = np.linalg.solve(np.vstack([(self.agg @ dQ) / sums[:, None], W @ dQ]),
                                       np.concatenate([-np.log(sums), self.r - radii]))
            except np.linalg.LinAlgError:
                return None
            z, t = z + step[:n], t + step[n:]
            if np.max(np.abs(step)) <= 1e-14 * max(1.0, float(np.max(np.abs(z)))):
                break
        return self.law_of(theta + D @ t, z, pieces)

    def reduced(self, law: dict, free: np.ndarray, pieces: list[np.ndarray]) -> tuple[np.ndarray, np.ndarray]:
        """The gradient of `H(s)` along the constraint surface `ρ_K = r` (every piece) and the multipliers: with
        `G` the pieces' radius gradients and `D` their tilt directions, `λ = (G D)^{-T} Dᵀ∇H` and
        `∇H − Gᵀλ` (the implicit function of the tilts, triangular bottom-up). `λ_K ≥ 0`: raising the piece's
        radius would raise the entropy, so its constraint binds."""
        gH, G = self.gradients(law, free, pieces)
        D = self.directions(free, pieces)[free]
        try:
            lam = np.linalg.solve((G @ D).T, D.T @ gH)
        except np.linalg.LinAlgError:
            lam = np.zeros(len(pieces))
        return gH - G.T @ lam, lam

    def objective(self, free: np.ndarray, base: np.ndarray, pieces: list[np.ndarray]):
        """`−H(s)` at the projection of the table (free entries `x`, the rest of `base`) and minus its gradient along
        the constraint surface."""
        cache: dict = {}

        def f(x: np.ndarray):
            theta = base.copy()
            theta[free] = x
            law = self.project(theta, free, pieces)
            if law is None:
                return 1e6, np.zeros_like(x)
            grad, lam = self.reduced(law, free, pieces)
            cache["law"], cache["lam"] = law, lam
            return -law["H"], -grad

        return f, cache


def max_entropy_at_radius(grammar: Any, radius: float, start: str | None = None, charge: Any = None,
                          seed: int = 0, starts: int = RADIUS_STARTS) -> MaxEntropyAtRadius:
    """A law of greatest entropy from `start` among the proper laws whose mean matrix has spectral radius
    `radius < 1` (II.37(f)), searched for from several starts and entering on its support by the chart. What is proved
    of the law returned is `certificate.kind`: "global" at `radius = 0` on small grammars, "local" elsewhere where
    the local conditions hold, else "none".

    II.37(f) proves that such a law exists when some proper law meets the target, that it need not be strictly
    positive (at `r = 0` every reachable cycle loses a production), and claims neither uniqueness nor strict
    positivity at `0 < r < 1`. The search is in LOG-WEIGHT coordinates (II.53, `scfg.domain`): the candidate is a
    table `θ`, its law the named law of `θ` (I.35: the rows of the named law of the weights `e^θ`), and every
    proper subcritical law strictly positive on a support is the named law of its own logarithm, so the tables
    reach every law the target admits on that support. No probability row is formed or edited (probabilities are
    output only): each cyclic piece of the support (a strongly connected set of rules on the productions of positive weight)
    is moved onto the target along its own size tilt (`θ + t_K·𝟙` on the productions of its rules; bottom-up, a tilt
    changes no row below its piece; Brent's method on the piece's radius), and `H(s)` is maximised over the tables
    by BFGS with the gradient along that constraint surface (analytic, through `∂ ln Z/∂θ`), from `starts` tables
    (the unit weights, then tables drawn with `seed`). The productions whose named-row probability falls below a
    threshold of `RADIUS_FACES` are moved to the face `θ = −∞` and the search is repeated on that face; the better
    law is kept. Holding every piece at `r` reads the reducible faces where several pieces tie at the target (the
    book's illustration); a law with a piece strictly below `r` is not searched, and the certificate's multipliers
    say whether lowering a piece would gain. At `r = 0` the law is the uniform law on the derivations of
    an acyclic support (the named law of the unit weights there), the support of most derivations: searched
    EXHAUSTIVELY over the maximal acyclic productive supports when at most `ZERO_EXHAUSTIVE` productions reference
    their own component or the rules of the cyclic components have at most `ZERO_ORDERS` orders (the certificate is
    then GLOBAL); otherwise by a greedy search and moves of single rules, whose certificate is "none".

    The certificate at `0 < r < 1` is LOCAL (`RadiusCertificate`): stationarity and a negative reduced Hessian
    along the constraint surface on the law's face, nonnegative multipliers of the pieces' constraints, and no gain
    from reopening a dropped production at small probabilities. It does not certify the global maximum: the problem is not concave in the rows nor in the
    log-weights, and the book's own illustration has two laws of greatest entropy tied at `r* = 0.73426…`. The
    law found enters as a named law on its support through the chart (`named.install_named_law`, I.35(e)) at
    `charge` (default the step charge), so its shares are those of the support skeleton, never a zero share — the
    full grammar's charge prices it only when nothing is dropped. Refused when `radius ∉ [0, 1)`, when a positive
    target meets an acyclic grammar (no law meets it), and when no start reaches a law meeting the target.
    """
    r_target = common.number(radius, "radius")
    if not 0 <= r_target < 1:
        raise InvalidArgument(f"the radius target must lie in [0, 1), got {radius!r}")
    g = grammar
    s = common.start_index(g, start)
    resolved = charges.require_data(charge, g, "max_entropy_at_radius",
                                    remedy="the radius target's law is read at a data charge (a family or fixed "
                                           "values)")
    cyclic = [c for c in g.condensation if c.cyclic]
    if r_target > 0 and not cyclic:
        raise InvalidArgument(f"no proper law meets the radius {r_target!r}: the grammar has no cyclic component, "
                              "so every mean matrix is nilpotent")
    n_p = len(g.productions)
    if r_target == 0.0:
        theta, H, supports = _radius_zero(g, s)
        certificate = (RadiusCertificate("global", 0.0, math.nan, -math.inf, math.inf, supports) if supports
                       else RadiusCertificate("none", math.nan, math.nan, math.nan, math.nan))
        return _install(g, s, resolved, theta, H, 0.0, 1, certificate, r_target)
    frame = _RadiusFrame(g, s, r_target)
    rng = np.random.default_rng([common.whole(seed, "seed"), 3717])
    best = None
    reached = 0

    def search(theta0: np.ndarray, free: np.ndarray):
        f, cache = frame.objective(free, theta0, frame.pieces(free))
        res = minimize(f, theta0[free], jac=True, method="BFGS", options={"gtol": 1e-11, "maxiter": 500})
        f(res.x)
        return cache.get("law")

    for k in range(common.whole(starts, "starts", 1)):
        theta0 = np.zeros(n_p) if k == 0 else rng.normal(0.0, RADIUS_SPREAD, n_p)
        free = np.ones(n_p, dtype=bool)
        law = search(theta0, free)
        for _ in range(n_p):  # the faces: put the vanishing productions at θ = −∞, search again there
            if law is None:
                break
            moved = False
            for threshold in RADIUS_FACES:
                small = (law["Q"] < threshold) & free
                if not np.any(small):
                    continue
                theta = law["theta"].copy()
                theta[small] = -np.inf
                face_free = free & ~small
                if frame.project(theta, face_free, frame.pieces(face_free)) is None:
                    continue  # the face cannot meet the target (or names no law)
                on_face = search(theta, face_free)
                if on_face is not None and on_face["H"] > law["H"] - 1e-12:
                    law, free, moved = on_face, face_free, True
                    break
            if not moved:
                break
        if law is None or abs(law["rho"] - r_target) > RADIUS_MATCH:
            continue
        reached += 1
        if best is None or law["H"] > best[0]["H"] + 1e-12:
            best = (law, free)
    if best is None:
        raise SolveFailed(f"no start reached a proper law of spectral radius {r_target!r}: the target may be met "
                          "by no proper law of this grammar, or the search failed from every start")
    law, free = best
    certificate = _local_certificate(frame, law, free)
    return _install(g, s, resolved, law["theta"], law["H"], law["rho"], reached, certificate, r_target, law["log_Q"])


def _install(g: Any, s: int, resolved: Any, theta: np.ndarray, H: float, rho: float, reached: int,
             certificate: RadiusCertificate, r_target: float, log_rows: np.ndarray | None = None) -> MaxEntropyAtRadius:
    """The named law of `θ` entered on its support by the chart (I.35(e)) and priced at the data charge: read off its
    rows `log_rows` where they are in hand (near a radius of one the table names them to fewer digits)."""
    from .. import chart
    from ..priced import price

    gamma = resolved.values
    if log_rows is None:
        installed = named.install_named_law(g, theta, gamma, what=f"the maximum-entropy law at radius {r_target!r}")
        support, kept, log_shares = installed.grammar, installed.kept, installed.log_shares
    else:
        support, kept = g.restricted(np.isfinite(theta))
        log_shares = chart.log_read_off(support, log_rows[kept], gamma[kept])
    fixed = gamma if kept is None else gamma[kept]
    family = resolved.family
    priced = price(support, family if family is not None else fixed, log_shares=log_shares)
    dropped = tuple(g.productions[p].key for p in np.flatnonzero(~np.isfinite(theta)))
    positions = np.arange(len(g.productions)) if kept is None else np.asarray(kept)
    return MaxEntropyAtRadius(priced, float(H), float(rho), dropped,
                              tuple(g.productions[int(p)].key for p in positions), reached,
                              np.array(theta, dtype=float), certificate)


def _local_certificate(frame: _RadiusFrame, law: dict, free: np.ndarray) -> RadiusCertificate:
    """The local conditions of a maximum on the law's face (`RadiusCertificate`): the gradient along the constraint
    surface and the multipliers of the pieces' radius constraints, the reduced Hessian (central differences of that
    gradient, the gauge `domain.potential_shift` and the pieces' size tilts projected out), and the change of
    `H(s)` when each dropped production is reopened."""
    from .. import domain  # the log-weight domain sits above the measure modules in the import order

    g = frame.g
    theta = law["theta"]
    pieces = frame.pieces(free)
    f, cache = frame.objective(free, theta, pieces)
    x0 = theta[free]
    _, grad0 = f(x0)
    lam = cache.get("lam", np.zeros(0))
    gradient = float(np.max(np.abs(grad0))) if len(grad0) else 0.0
    flat = [domain.potential_shift(g, np.eye(frame.n_r)[R])[free] for R in range(frame.n_r)]
    flat += list(frame.directions(free, pieces)[free].T)
    N = np.array(flat).T
    U, sv, _ = np.linalg.svd(N, full_matrices=True)
    rank = int(np.sum(sv > 1e-9 * max(float(sv.max(initial=0.0)), 1.0)))
    B = U[:, rank:]
    curvature = math.nan
    if B.shape[1]:
        step = RADIUS_STEP
        cols = []
        for j in range(B.shape[1]):
            _, gp = f(x0 + step * B[:, j])
            _, gm = f(x0 - step * B[:, j])
            cols.append((gm - gp) / (2 * step))  # f is −H: the Hessian of H is minus the derivative of ∇f
        Hred = B.T @ np.array(cols).T
        curvature = float(np.max(np.linalg.eigvalsh((Hred + Hred.T) / 2)))
    gain = -math.inf
    for p in np.flatnonzero(~free):
        R = g.prod_rule[p]
        opened = free | (np.arange(frame.n_p) == p)
        for w in RADIUS_REOPEN:
            trial = theta.copy()
            trial[p] = math.log(w) + law["log_Z"][R] - float(frame.C[p] @ law["log_Z"])
            moved = frame.project(trial, opened, frame.pieces(opened))
            if moved is not None:
                gain = max(gain, moved["H"] - law["H"])
    multiplier = float(np.min(lam)) if len(lam) else math.inf
    # the entropy and the multipliers grow without bound as the target nears one: the gradient is read on the scale of
    # the entropy, and a curvature within the rounding of the differences (terms of the multipliers' size over the
    # step) has no sign
    tolerance = RADIUS_GRADIENT * max(1.0, law["H"])
    noise = np.finfo(float).eps * float(np.max(np.abs(lam), initial=0.0)) / RADIUS_STEP
    concave = not curvature > (RADIUS_CURVATURE if noise <= RADIUS_CURVATURE else -noise)
    holds = gradient <= tolerance and concave and not gain > 0 and multiplier >= -tolerance
    return RadiusCertificate("local" if holds else "none", gradient, curvature, gain, multiplier)


def _acyclic_supports(g: Any, kids: list, inside: np.ndarray, limit: int):
    """The maximal sets of in-component productions whose kept references leave the skeleton acyclic (the
    productions referencing only other components are always kept), by a depth-first search; None past
    `limit` in-component productions."""
    cand = [int(p) for p in np.flatnonzero(inside)]
    if len(cand) > limit:
        return None
    comp = np.asarray(g.component_of)
    edges: dict[int, set] = {}

    def reaches(a: int, b: int) -> bool:
        seen, stack = {a}, [a]
        while stack:
            x = stack.pop()
            if x == b:
                return True
            for y in edges.get(x, ()):
                if y not in seen:
                    seen.add(y)
                    stack.append(y)
        return False

    def creates_cycle(p: int) -> bool:
        R = int(g.prod_rule[p])
        return any(int(k) == R or reaches(int(k), R) for k in kids[p] if comp[int(k)] == comp[R])

    def add(p: int) -> list:
        R = int(g.prod_rule[p])
        added = []
        for k in kids[p]:
            k = int(k)
            if comp[k] == comp[R] and k not in edges.setdefault(R, set()):
                edges[R].add(k)
                added.append((R, k))
        return added

    out = []

    def dfs(i: int, chosen: list) -> None:
        if i == len(cand):
            if all(p in chosen or creates_cycle(p) for p in cand):
                out.append(list(chosen))
            return
        p = cand[i]
        if not creates_cycle(p):
            added = add(p)
            dfs(i + 1, chosen + [p])
            for R, k in added:
                edges[R].discard(k)
        dfs(i + 1, chosen)

    dfs(0, [])
    return out


def _orders(components: list[tuple[int, ...]], limit: int):
    """Every way to put the rules of each cyclic component in an order, as one position per rule; None when there
    are more than `limit`."""
    if math.prod(math.factorial(len(rules)) for rules in components) > limit:
        return None
    return itertools.product(*(itertools.permutations(rules) for rules in components))


def _radius_zero(g: Any, s: int) -> tuple[np.ndarray, float, int]:
    """`(θ, H(s), supports)` at the target `r = 0` (II.37(f), Lean `PricedGrammars.Book.ChapterII.exists_eq_zero_of_realRadius_eq_zero`): a proper law of
    spectral radius zero has a nilpotent mean matrix, so its support is acyclic, `Der(s)` on it is finite, and the
    entropy is at most `ln Z(s)`, `Z` the number of derivations on the support — attained by the uniform law on
    them, the named law of the unit weights there (`θ = 0` on the support, `−∞` off it). Adding a production to an
    acyclic support never lowers `Z`, so the maximum is over the maximal acyclic supports on which every rule is
    productive. An acyclic support puts the rules of each component in an order, each production referencing only
    earlier ones, and the maximal supports are among those that keep every production an order allows.

    The supports are compared EXHAUSTIVELY, and `supports` counts them, when the components have at most
    `ZERO_ORDERS` orders or at most `ZERO_EXHAUSTIVE` productions reference their own component. Beyond that a
    search returns `supports = 0` and claims nothing: greedily from the productions that lower the productive
    depth, adding the production that keeps the support acyclic and raises `ln Z(s)` most, then moving one rule at
    a time to another place in its component's order while that raises `ln Z(s)`, `ZERO_MOVES` trials at most."""
    n_p, n_r = len(g.productions), len(g.rules)
    C = g.C_sparse.tocsr()
    kids = [C.indices[C.indptr[p]:C.indptr[p + 1]] for p in range(n_p)]
    comp = np.asarray(g.component_of)
    inside = np.array([any(comp[int(k)] == comp[g.prod_rule[p]] for k in kids[p]) for p in range(n_p)])
    components = [tuple(int(r) for r in c.rules) for c in g.condensation if c.cyclic]
    within = [(p, int(k)) for p in np.flatnonzero(inside) for k in kids[p] if comp[int(k)] == comp[g.prod_rule[p]]]

    def log_Z(mask: np.ndarray) -> float:
        """`ln Z(s)` on a support, `−∞` when some rule is not productive there."""
        L = log_least_solution(g, np.where(mask, 0.0, -np.inf))
        return float(L[s]) if np.all(np.isfinite(L)) else -math.inf

    def allowed(orders) -> np.ndarray:
        """The support that keeps every production whose references into its component come earlier."""
        place = np.zeros(n_r, dtype=int)
        for order in orders:
            place[list(order)] = np.arange(len(order))
        mask = np.ones(n_p, dtype=bool)
        for p, k in within:
            mask[p] &= place[k] < place[g.prod_rule[p]]
        return mask

    if (orders := _orders(components, ZERO_ORDERS)) is not None:
        masks = {mask.tobytes(): mask for mask in map(allowed, orders)}
        supports = list(masks.values())
    elif (chosen_sets := _acyclic_supports(g, kids, inside, ZERO_EXHAUSTIVE)) is not None:
        supports = []
        for chosen in chosen_sets:
            mask = ~inside
            mask[chosen] = True
            supports.append(mask)
    else:
        supports = []
    best, best_mask = -math.inf, None
    for mask in supports:
        value = log_Z(mask)
        if value > best + 1e-12:
            best, best_mask = value, mask
    if best_mask is not None:
        return np.where(best_mask, 0.0, -np.inf), max(best, 0.0), len(supports)
    depth = graph.productivity(C, g.prod_rule, n_r)[0]
    keep = np.array([all(depth[k] < depth[g.prod_rule[p]] for k in kids[p]) for p in range(n_p)])

    def reaches(mask, a, b):  # does a reach b on the kept references?
        seen, stack = {a}, [a]
        while stack:
            x = stack.pop()
            if x == b:
                return True
            for p in np.flatnonzero(mask & (g.prod_rule == x)):
                for k in kids[p]:
                    if int(k) not in seen:
                        seen.add(int(k))
                        stack.append(int(k))
        return False

    current = log_Z(keep)
    while True:
        gain, pick = 0.0, None
        for p in np.flatnonzero(~keep):
            R = int(g.prod_rule[p])
            if any(reaches(keep, int(k), R) for k in kids[p]):
                continue
            trial = keep.copy()
            trial[p] = True
            value = log_Z(trial)
            if value > current + 1e-12 and value - current > gain:
                gain, pick = value - current, p
        if pick is None:
            break
        keep[pick] = True
        current += gain
    # an order of each component the greedy support respects: by the longest chain of kept references below a rule
    height = np.zeros(n_r, dtype=int)
    for _ in range(n_r):
        for p, k in within:
            if keep[p]:
                height[g.prod_rule[p]] = max(height[g.prod_rule[p]], height[k] + 1)
    orders = [sorted(rules, key=lambda r: height[r]) for rules in components]
    keep = allowed(orders)
    current = log_Z(keep)
    trials, improved = 0, True
    while improved and trials < ZERO_MOVES:
        improved = False
        for i, order in enumerate(orders):
            for rule, at in itertools.product(tuple(order), range(len(order))):
                rest = [r for r in orders[i] if r != rule]
                moved = [*orders[:i], [*rest[:at], rule, *rest[at:]], *orders[i + 1:]]
                mask = allowed(moved)
                if trials >= ZERO_MOVES or np.array_equal(mask, keep):
                    continue
                trials += 1
                value = log_Z(mask)
                if value > current + 1e-12:
                    orders, keep, current, improved = moved, mask, value, True
    return np.where(keep, 0.0, -np.inf), max(current, 0.0), 0
