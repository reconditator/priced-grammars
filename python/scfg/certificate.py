"""The certificates of a priced grammar: `Certificate` and `certify`.

`PricedGrammar.certificate()` returns `certify(self)`: the spectral radius and the cheap bound that
majorises it (I.13(c)), the solve's residual, whether `Γ̄` is a supersolution and what that certifies
(I.9(c), I.11(a)), the I.D7 stopping rule from zero (I.10(d)), the solve's checked bracket
`Γ̄^lo ≤ Γ̄ ≤ Γ̄^hi` (I.11) with the row bounds it gives (II.34(c), `bracket.row_bounds`), and the
Collatz–Wielandt vector for subcriticality read on the upper rows (II.44(a)). `priced` re-exports both names.
A certificate always FORCES the solve's lazy bracket (`solve.SolveResult`): the bracket and the
subcriticality read on its upper rows are the checked claims a certificate exists to make.

**Subcriticality on the upper rows.** `subcriticality` is a vector `u > 0` with `M_hi u ≤ c·u`,
`c < 1`, checked under outward rounding (`certify.certify_radius`), where `M_hi` is the mean matrix of
the upper row bounds `P_hi` rounded up, with every reference of the skeleton (at a cut pricing, the
cut bracket's upper rows read on the full skeleton, II.44(f)). Since `P ≤ P_hi` entrywise for the
EXACT pricing output, `ρ(M) ≤ ρ(M_hi) ≤ c` (Lean `PricedGrammars.Skeleton.spectralRadius_meanMatrix_mono`): the certificate is
about the true law, not the float one. The vector may be checked block by block over the
condensation (`certify`: each diagonal block `B_KK u_K ≤ c u_K`); `M_hi` is block triangular there,
so `ρ(M_hi) ≤ c` (`Matrix.spectralRadius_le_of_forall_isBlockClass`), and a matrix of radius below one
has a vector `z ≥ 1` with `M_hi z = z − 1` (`Matrix.exists_one_le_mulVec_eq`, the step inside
`exists_eventually_mulVec_le`), so `M_hi z ≤ ϑ z` over the whole matrix with `ϑ = 1 − 1/(2Σz)`: the
global Collatz–Wielandt vector II.44(a) asks for exists, though it is not formed (the readers of `bracket`
use the affine checks instead, which need none). When the solve found no checked
supersolution, `subcriticality` falls back to the float law (an underflowed probability raised to the
smallest normal double) and `subcriticality_of` says so.

**The frame of bounded depth** (III.D10): `depth_test` reads, at a state `x` against `Γ̄`, the profile `Ψ_2`,
the depth-one defect, the truncated sums and the depth-`K` test, and `DepthTest` carries them; no bounded
depth certifies the one-bit target on every admissible grammar (III.14).

## Implements
III.D10, III.13, III.14 (`depth_test`); I.9(c), I.10(d), I.11(a), (b), I.13(c); II.34(c) (the row bounds),
II.44(a), (f) (subcriticality read on the upper rows; at a cut pricing on its cut law's rows); III.18(d)
(`charge_error`, `row_error_factor`, and the bracket of a supplied charge widened by its band); IV.21
(at the Diversity family the band is its certified charge interval).

## Scope
`spectral_radius`, `subcriticality_bound`, `residual` and `supersolution` are float readings of the solved
`Γ̄`; `upper_bound_factor` is checked under outward rounding, for the stored charge and shares. `bracket`,
`output_lo`, `output_hi` and `subcriticality` are checked under outward rounding for the stored shares and for the charge `charge_certified` names: the stored
charge (`"exact"`: it is the charge; `"stored"`: a supplied charge with no certified band), or every
charge in the certified band of a supplied charge (`"band"`: the law at the exact supplied charge,
III.18(d), IV.21). The band's row bounds are `cut.band_row_bounds`.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any

import numpy as np

from . import solve
from ._frozen import set_frozen
from .bracket import entry_error, row_bounds
from .certify import ENTRY_ERROR, U, certify_radius, down, up
from .errors import InvalidArgument, Undecided
from .linear import resolvent_solve
from .logsolve import LogSystem
from .maps import float_array, refuse_nan
from .systems import blocks, mean_matrix, pieces

ROOM = 2.0**-40  # the relative room the subcriticality certificate leaves for the stored law's own rounding
STOPPING_EPOCHS = 10_000  # how long the stopping rule is run when the caller does not say (implementation choice)


@dataclass(frozen=True, eq=False)
class Certificate:
    """The certificates of a priced grammar, as the floats show them.

    - `spectral_radius` is `ρ(M)`; `subcriticality_bound` is `1 − min_R d(R)/Γ̄(R)`, which bounds it
      (I.13(c)).
    - `residual` is `max_R |Φ(Γ̄)(R) − Γ̄(R)| / Γ̄(R)`.
    - `supersolution` says whether `Φ(Γ̄) ≤ (1 + 1e-12)·Γ̄` in the floats. With that slack it bounds
      nothing by itself; `upper_bound_factor` is what `Γ̄` does certify, checked under outward
      rounding: the exact fixed point at the stored charge and shares is at most
      `upper_bound_factor · Γ̄` (concavity, I.9(c), and I.11(a)). It is a few roundings above one at a
      solved `Γ̄`, and inf when the measured excess certifies no bound. Where a cut pricing's `Γ̄` lies below the
      smallest normal double its float has lost digits (or is 0) and the product bounds nothing: read `bracket`.
    - `stopping_epochs` is the epoch (III.D7) at which the I.D7 stopping rule, run from zero at tolerance
      `stopping_tolerance = c/2`, halted; halting certifies that the skeleton is productive
      (I.10(d)) and nothing about the distance to `Γ̄`. None when it did not halt within the cap, which
      certifies nothing either way (every `Grammar` passed the gate, so its skeleton is productive).
      At a cut pricing whose charge is held in logs the rule runs on every component at half that
      component's OWN least charge: `stopping_epochs` is the epoch by which all had halted, and
      `stopping_tolerance` the least of their tolerances.
    - `least_charge` is `γ_min = min γ`; `log_least_charge` is its logarithm, which keeps its digits where
      the least charge lies below the smallest double and `least_charge`, `stopping_tolerance` show 0.
    - `subcriticality` is the Collatz–Wielandt-vector certificate of `ρ(M) < 1` (`certify.FinitenessCertificate`):
      `u > 0` with `M_hi u ≤ bound·u` under outward rounding, `M_hi` the mean matrix of the
      upper row bounds (the solved charges `Γ̄` are the first candidate, I.13(c));
      `subcriticality.bound` is a certified upper bound on `ρ(M)` of the exact law, and
      `certify.verify(priced.mean_matrix(), subcriticality)` re-checks the vector on the stored one.
      `subcriticality_of` is `"upper"`, or `"float law"` when no bracket was found (the module docstring).
    - `bracket` is `(Γ̄^lo, Γ̄^hi)`, the solve's checked subsolution and supersolution. At a cut pricing each end
      holds its logarithms as `.log`, and its floats are rounded outward: a solved charge below the smallest double
      lies between 0 and that double, and `.log` has its digits. `output_lo`, `output_hi` the row bounds `P_lo ≤ P ≤ P_hi`
      read from charge, shares and bracket (II.34(c)), never installed; `width` is
      `max_R (Γ̄^hi(R)/Γ̄^lo(R) − 1)` and `output_width` `max_p (P_hi(p) − P_lo(p))`. None (and nan) when the
      solve found no checked supersolution.
    - `charge_certified` says WHICH charge those checked claims are about: `"exact"` — the stored charge
      is the charge (a data family, a fixed or re-charged positive charge); `"band"` — a supplied charge
      (a family that reads the solution below) whose exact value is enclosed by a certified band (the
      Diversity family's IV.21 interval): `bracket`, `output_lo`, `output_hi` and `subcriticality` are
      then about the law at the EXACT supplied charge, every end widened by the band (III.18(d),
      IV.21(b), (c)); `"stored"` — a supplied charge with no certified band: they are about the stored
      float charge only.
    - `charge_error` is III.18(d)'s `ε` (`cut.supplied_charge_error`): `(1 − ε)γ ≤ γ̂ ≤ (1 + ε)γ` for the
      stored `γ̂` against every charge of the band; 0 when exact, None when `"stored"`.
      `row_error_factor` is `(1 + ε)/(1 − ε)`: the stored charge's rows lie within it of the exact rows.
    """

    spectral_radius: float
    subcriticality_bound: float
    residual: float
    supersolution: bool
    least_charge: float
    upper_bound_factor: float = 1.0
    stopping_epochs: int | None = None
    stopping_tolerance: float = 0.0
    subcriticality: Any = None
    subcriticality_of: str = "upper"
    bracket: tuple[Any, Any] | None = None
    output_lo: Any = None
    output_hi: Any = None
    width: float = float("nan")
    output_width: float = float("nan")
    charge_certified: str = "exact"
    charge_error: float | None = 0.0
    log_least_charge: float = float("nan")

    @property
    def row_error_factor(self) -> float | None:
        """III.18(d)'s factor `(1 + ε)/(1 − ε)` within which the stored charge's rows lie of the exact
        supplied charge's rows (None when `charge_error` is None or not below one)."""
        e = self.charge_error
        if e is None or not e < 1.0:
            return None
        return 1.0 if e == 0.0 else float(up(up(1.0 + e) / down(1.0 - e)))


def certify(priced: Any, max_epochs: int = STOPPING_EPOCHS) -> Certificate:
    """The certificates of a pricing (see `Certificate`); `max_epochs` caps the stopping rule, which takes long
    where the charges are uneven and feeds no other field."""
    from .priced import pricing_of  # upward, inside the function (ARCHITECTURE §3)

    priced = pricing_of(priced, "certify")
    if priced.cut and priced.solution.log_anchor is not None:
        return certify_cut(priced, max_epochs)
    g, gamma = priced.grammar, priced.charge.array
    solved_charge, m = priced.solved_charge.array, priced.shares.array
    system = solve.global_system(g, gamma, m, priced.cut)
    c = float(gamma.min())
    found = _bracket(priced)
    return Certificate(
        spectral_radius=priced.spectral_radius(),
        subcriticality_bound=solve.subcriticality_bound(g, gamma, priced.probabilities.array, solved_charge),
        residual=priced.solution.residual,
        supersolution=solve.is_supersolution(system, solved_charge),
        least_charge=c,
        upper_bound_factor=solve.upper_bound_factor(system, solved_charge),
        stopping_epochs=solve.stopping_rule(system, c / 2, max_epochs),
        stopping_tolerance=c / 2,
        log_least_charge=float(np.log(c)),
        **found,
        **_subcriticality(priced, solved_charge, found.get("output_hi")),
    )


def certify_cut(priced: Any, max_epochs: int = STOPPING_EPOCHS) -> Certificate:
    """The certificates of a cut pricing (II.D13), read component by component in the solve's anchored
    logs (`logsolve`): each component's system is independent on the cut, so its supersolution test,
    its upper-bound factor and its stopping rule are its own, and nothing is formed outside the range
    of a double. The stopping rule runs on all components at once, on each at the tolerance `c_C/2`, `c_C`
    that component's least charge (the I.D7 rule of the priced-in system, I.10(d)).
    """
    from .priced import cut_subcriticality_bound, pricing_of  # the reading of the anchored logs lives with the pricing

    priced = pricing_of(priced, "certify_cut")
    g, sol = priced.grammar, priced.solution
    if sol.log_anchor is None:
        raise InvalidArgument("certify_cut reads a cut pricing; `certify` reads any")
    rel, v, sigma = sol.log_charge, sol.log_solved_charge, sol.log_anchor
    log_m = priced.shares.log
    supersolution, factor = True, 1.0
    for piece in pieces(g):
        sys = LogSystem(rel[piece.prods], piece.inside, log_m[piece.prods], g.n[piece.rules], piece.rule_of)
        vv = v[piece.rules]
        supersolution &= sys.is_supersolution(vv)
        factor = max(factor, _upper_bound_factor(sys, vv))
    # the factor multiplies `Γ̄` as the pricing shows it: a float off `exp(s_C + σ + v)` by the roundings of the sum
    sizes = (np.abs(sol.log_scale) + np.abs(sigma) + np.abs(v))[priced.solved_charge.array >= np.finfo(float).tiny]
    factor = float(up(factor * up(np.exp(4 * U * (1.0 + np.max(sizes, initial=0.0))))))
    whole = LogSystem(rel, g.references(cut=True), log_m, g.n, g.prod_rule, sigma=sigma)
    c = float(priced.charge.array.min())
    found = _bracket(priced)
    return Certificate(
        spectral_radius=priced.spectral_radius(),
        subcriticality_bound=cut_subcriticality_bound(g, priced.probabilities.log, rel, sigma, v),
        residual=sol.residual,
        supersolution=bool(supersolution),
        least_charge=c,
        upper_bound_factor=factor,
        stopping_epochs=_stopping_rule(whole, g.component_of, max_epochs),
        stopping_tolerance=c / 2,
        log_least_charge=float(np.min(priced.charge.log)),
        **found,
        **_subcriticality(priced, None, found.get("output_hi")),
    )


def _bracket(priced: Any) -> dict:
    """The solve's checked bracket and its row bounds as `Certificate` fields (only the charge fields
    when there is no bracket). At a cut pricing whose supplied charge carries a certified band, the row
    bounds are the band's (`cut.band_row_bounds`): of the law at the EXACT supplied charge."""
    from .cut import supplied_charge_error  # the cut arm sits above this module

    error = supplied_charge_error(priced)
    charge = "exact" if error == 0.0 and (not priced.cut or priced.solution.charge_band is None) else \
        ("band" if error is not None else "stored")
    found = {"charge_certified": charge, "charge_error": error}
    try:
        rows = row_bounds(priced)  # reads the band itself when the charge is certified to a band
    except Undecided:
        return found
    g, sol = priced.grammar, priced.solution
    if priced.cut and sol.log_solved_charge_lo is not None:
        with np.errstate(over="ignore"):  # inf: the ends are further apart than a double spans
            width = float(np.expm1(np.max(sol.log_solved_charge_hi - sol.log_solved_charge_lo)))
        log_lo, log_hi = solve.absolute_ends(sol.log_anchor, sol.log_scale, sol.log_solved_charge_lo, sol.log_solved_charge_hi)
        ends = g.log_rule_map(log_lo, rows.solved_charge_lo), g.log_rule_map(log_hi, rows.solved_charge_hi)
    else:
        with np.errstate(divide="ignore", invalid="ignore"):
            width = float(np.max(rows.solved_charge_hi / rows.solved_charge_lo - 1.0))
        ends = g.rule_map(rows.solved_charge_lo), g.rule_map(rows.solved_charge_hi)
    return {
        **found,
        "bracket": ends,
        "output_lo": g.production_map(rows.lo),
        "output_hi": g.production_map(rows.hi),
        "width": width,
        "output_width": float(np.max(rows.hi - rows.lo, initial=0.0)),
    }


def _subcriticality(priced: Any, solved_charge: np.ndarray | None, upper: Any = None) -> dict:
    """The Collatz–Wielandt vector for `ρ(M) < 1`, read on the mean matrix of the upper row bounds (with the
    entry box of `bracket.entry_error`); without them, on the float law (an underflowed probability
    raised to the smallest normal double). `Γ̄` is the first candidate when given.

    The matrix is checked raised by `ROOM`, with the roundings of a dense product counted, so that the
    vector and its bound re-check (`certify.verify`) on the law's own `mean_matrix()`, whose float entries
    may lie a rounding above the upper rows'; a law too close to critical for that room is checked without."""
    g = priced.grammar
    if upper is not None:
        rows, box, of = upper.array, entry_error(g), "upper"
    else:
        P = priced.probabilities.array
        tiny = float(np.finfo(float).tiny)
        # raised to the smallest normal: a dominating matrix to certify, never installed or drawn
        rows, box, of = np.where(P > 0, np.maximum(P, tiny), tiny), ENTRY_ERROR, "float law"
    M = mean_matrix(g, rows, sparse=True)
    candidates = (solved_charge,) if solved_charge is not None else ()
    cert = certify_radius(M * (1.0 + ROOM), parts=blocks(g), candidates=candidates, entry_error=box, dense=True)
    if not cert.finite:
        cert = certify_radius(M, parts=blocks(g), candidates=candidates, entry_error=box)
    return {"subcriticality": cert, "subcriticality_of": of}


def _upper_bound_factor(sys: LogSystem, v: np.ndarray) -> float:
    """`operator.upper_bound_factor` on one component, in anchored logs (`LogSystem.phi_bounds`): with
    `s = max(0, max_R (Φ(y)/y − 1))`, `κ = 1/(1 − s·max_R y(R)/Φ(0)(R))`, rounded up (each exponential
    within one ulp, as in `certify`)."""
    phi = sys.phi_bounds(v)[1]
    if np.all(phi <= v):
        return 1.0
    phi0 = sys.phi_bounds(np.full(sys.size, -np.inf))[0]
    with np.errstate(over="ignore"):
        return solve.concavity_factor(float(up(up(np.expm1(np.max(up(phi - v)))))),
                                      float(up(up(np.exp(np.max(up(v - phi0)))))))


def _stopping_rule(sys: LogSystem, component: np.ndarray, max_epochs: int) -> int | None:
    """The I.D7 rule from zero on every component of the cut (`component`, per rule) at its tolerance `c_C/2`:
    the epoch by which each has had one in which no value of it moved by more, read in logs
    (`ln|e^a − e^b| = max(a, b) + ln(1 − e^{−|a−b|})`). The components do not read one another, so one
    iteration of the whole cut is one of each; those that halted are left out as the run gets longer."""
    least = np.full(int(component.max()) + 1, np.inf)
    np.minimum.at(least, component[sys.rule_of], sys.log_gamma)
    running = np.ones(len(least), dtype=bool)
    x = np.full(sys.size, -np.inf)  # ln x, relative to the scale (σ + v)
    epoch, until = 0, 64
    while epoch < max_epochs:
        log_half = np.log(0.5) + least[component]  # ln(c_C / 2) on each component's scale
        while epoch < min(until, max_epochs):
            epoch += 1
            new = sys.sigma + sys.phi(x - sys.sigma)
            top, gap = np.maximum(new, x), np.abs(new - x)
            with np.errstate(divide="ignore", invalid="ignore"):
                moved = np.where(np.isinf(x), new, top + np.log(-np.expm1(-gap)))
            x = new
            running &= np.bincount(component, moved > log_half, minlength=len(least)) > 0
            if not running.any():
                return epoch
        rules, until = running[component], 2 * until
        sys, x, component = sys.on(rules), x[rules], component[rules]
    return None


# -- the certificate frame of bounded depth (III.D10, III.13, III.14) ----------------------


@dataclass(frozen=True, eq=False)
class DepthTest:
    """The certificate frame at a state `x` against the fixed point `Γ̄` (III.D10; III.13, III.14).

    - `error` is `ξ = x − Γ̄`, `error_norm` is `ξ^rel_∞ = max_R |ξ(R)|/Γ̄(R)`; `residual` is
      `e_x = x − Φ(x)`; `tangent_x` is `D_x`, `tangent_fixed` is `J = D_Γ̄` (dense arrays).
    - `profile` is `Ψ_2 = max(ξ − ξ^rel_∞ Γ̄/2, ξ − Jξ, 0)`; `defect` is the depth-one defect
      `Ψ_def = Ψ_2 − e_x − D_x Ψ_2`.
    - `newton` is the Newton–policy step `x⁺ = x − (I − D_x)^{-1} e_x`, and `target` is
      `x − x⁺ = ξ − (x⁺ − Γ̄)`, the least fixed point of the profile system `Ψ ↦ e_x + D_x Ψ`: every
      feasible profile (`feasible`) lies below it (III.13(a)).
    - `depth` is `K`; `slack` is the depth-`K` slack `𝒮_K e_x + D_x^K Ψ_2 − Ψ_2`
      (`𝒮_K = Σ_{k<K} D_x^k`), and `holds[R]` is the depth-`K` test at `R` (`slack ≥ 0`), equivalently
      `(𝒮_K Ψ_def)(R) ≤ 0` (`truncated_defect`, III.13(c)). At a supersolution `x` and a depth `K ≥ 1`, a test
      that holds at every rule certifies the one-bit target `2(x⁺ − Γ̄) ≤ ξ^rel_∞ Γ̄` (III.13(b), (e)).
    - `total` is `tot = (I − D_x)^{-1} 𝟙`, the weights in which every mixed-depth operator contracts by
      `max_R (1 − 1/tot(R)) < 1` (III.13(e)).
    Float readings of a theorem's frame: nothing is installed.
    """

    depth: int
    solved_charge: np.ndarray
    state: np.ndarray
    error: np.ndarray
    error_norm: float
    residual: np.ndarray
    tangent_x: np.ndarray
    tangent_fixed: np.ndarray
    profile: np.ndarray
    defect: np.ndarray
    newton: np.ndarray
    target: np.ndarray
    total: np.ndarray
    slack: np.ndarray
    truncated_defect: np.ndarray

    @property
    def holds(self) -> np.ndarray:
        """The depth-`K` test at every rule: `Ψ_2(R) ≤ (𝒮_K e_x + D_x^K Ψ_2)(R)`."""
        return self.slack >= 0

    @property
    def certifies(self) -> bool:
        """Whether the depth-`K` test holds at every rule, at a depth `K ≥ 1` (at `K = 0` it reads
        `Ψ_2 ≤ Ψ_2` and says nothing). At a supersolution `x` of the system, `2(x⁺ − Γ̄) ≤ ξ^rel_∞ Γ̄` then
        follows (III.13(e)); whether `x` is one is not tested here (`solve.is_checked_supersolution`)."""
        return self.depth >= 1 and bool(np.all(self.holds))

    def truncated_sum(self, v: np.ndarray, depth: int | None = None) -> np.ndarray:
        """`𝒮_K v = Σ_{k<K} D_x^k v` (at `depth`, else at `K`)."""
        out = np.zeros_like(np.asarray(v, dtype=float))
        term = np.asarray(v, dtype=float)
        for _ in range(self.depth if depth is None else _depth(depth)):
            out = out + term
            term = self.tangent_x @ term
        return out

    def power(self, v: np.ndarray, depth: int) -> np.ndarray:
        """`D_x^K v`."""
        out = np.asarray(v, dtype=float)
        for _ in range(_depth(depth)):
            out = self.tangent_x @ out
        return out

    def operator(self, depths: Any, psi: np.ndarray) -> np.ndarray:
        """The mixed-depth operator `Ψ ↦ (𝒮_{dep(R)} e_x + D_x^{dep(R)} Ψ)(R)` at a depth assignment
        `dep ≥ 1` (a number for one depth everywhere); III.13(e)."""
        dep = np.broadcast_to(np.asarray(depths), self.state.shape)
        out = np.empty(len(self.state))
        for d in np.unique(dep):
            value = self.truncated_sum(self.residual, d) + self.power(psi, d)
            out[dep == d] = value[dep == d]
        return out

    def slack_at(self, depth: int) -> np.ndarray:
        """The depth-`K` slack `𝒮_K e_x + D_x^K Ψ_2 − Ψ_2` at another depth."""
        return self.operator(depth, self.profile) - self.profile

    def feasible(self, psi: np.ndarray, tolerance: float = 0.0) -> bool:
        """Whether `Ψ` is a feasible profile: `Ψ ≥ 0` and `Ψ ≤ e_x + D_x Ψ` (III.D10)."""
        psi = np.asarray(psi, dtype=float)
        scale = tolerance * self.solved_charge
        return bool(np.all(psi >= -scale) and np.all(psi <= self.residual + self.tangent_x @ psi + scale))


def depth_test(sys: Any, x: np.ndarray, solved_charge: np.ndarray, depth: int = 1) -> DepthTest:
    """The certificate frame of depth `depth` at the state `x` of the system `sys` against its fixed
    point `Γ̄ = solved_charge` (III.D10; III.13(a)–(f), III.14(a)–(c)): `Ψ_2`, `𝒮_K`, `Ψ_def`, the
    profile system's least fixed point and the depth-`K` slack (see `DepthTest`). No bounded depth
    certifies the one-bit target on every admissible grammar (III.14(a)); the test reads it at one
    state, and its conclusion is about a supersolution `x` (III.13(e)). Dense: for systems of modest size.
    """
    depth = _depth(depth)
    x, gbar = float_array(x, "the state"), float_array(solved_charge, "the solved charges")  # the frame's own copies
    refuse_nan(x, "the state")
    refuse_nan(gbar, "the solved charges")
    Dx = _dense(solve.tangent(sys, x)[0])
    J = _dense(solve.tangent(sys, gbar)[0])
    xi = x - gbar
    mu = float(np.max(np.abs(xi) / gbar)) if len(gbar) else 0.0
    e = x - solve.operator(sys, x)
    psi = np.maximum(np.maximum(xi - mu * gbar / 2.0, xi - J @ xi), 0.0)
    defect = psi - e - Dx @ psi
    target = resolvent_solve(Dx, e)
    total = resolvent_solve(Dx, np.ones(len(x)))
    frame = DepthTest(depth, gbar, x, xi, mu, e, Dx, J, psi, defect, x - target, target, total,
                      np.zeros(len(x)), np.zeros(len(x)))
    set_frozen(frame, slack=frame.slack_at(depth))
    set_frozen(frame, truncated_defect=frame.truncated_sum(defect))
    return frame


def _depth(depth: Any) -> int:
    from .measure.common import whole  # upward, inside the function (ARCHITECTURE §3)

    return whole(depth, "the depth K")


def _dense(M: Any) -> np.ndarray:
    return M.toarray() if hasattr(M, "toarray") else np.asarray(M, dtype=float)
