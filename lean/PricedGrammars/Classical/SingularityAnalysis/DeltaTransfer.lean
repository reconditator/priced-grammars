/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Calculus.DiffContOnCl
public import PricedGrammars.Classical.ContourIntegral.DeltaContour
public import PricedGrammars.Classical.SingularityAnalysis.CauchyProduct
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import PricedGrammars.Classical.ContourIntegral.HankelEstimate
import PricedGrammars.Classical.SingularityAnalysis.CauchyBound

/-!
# The `O`-transfer: a growth bound near the singularity bounds the coefficients

A function holomorphic on a disc of radius `R₂ > 1` with the ray `[1, ∞)` removed, and
bounded there by `C ‖1 − z‖ ^ (−α)` with `α ≥ 0`, has power-series coefficients at the
origin bounded by `K n ^ (α − 1)` with an explicit `K`.  This is the `O`-half of the transfer
theorem of singularity analysis, on the slit disc: a *local* growth estimate at the dominant
singularity `z = 1` becomes a *global* estimate on the coefficient sequence, with the polynomial
correction `n ^ (α − 1)` that the standard function scale of
`PricedGrammars.Classical.SingularityAnalysis.StandardScale` also produces.

## Main definitions

* `Complex.coeffIntegrand` — the integrand `z ↦ f z / z ^ (n + 1)` of Cauchy's coefficient
  integral.
* `Complex.slitTransferConst` — the explicit constant of the transfer.

The Δ-domain itself is `Complex.deltaDomain` of
`PricedGrammars.Classical.ContourIntegral.DeltaContour`, reused rather than redefined.

## Main results

* `Complex.seriesCoeff_eq_contourIntegral` — Cauchy's coefficient formula in contour form, for `f`
  holomorphic on a disc and continuous up to its boundary.
* `Complex.contourIntegral_arc_eq_of_slitDisc` — the keyhole deformation applied to the
  coefficient integrand on the slit disc, whose pole at the origin is excluded by the inner radius.
* `Complex.norm_contourIntegral_arc_le_of_angle`,
  `Complex.norm_contourIntegral_segment_decay_le` — the two shapes of piece estimate.
* `Real.outerArc_bound_le` — the outer-arc bound in the `n ^ (α − 1)` scale.
* `Complex.norm_contourIntegral_circle_le_pieces` — the five pieces, with the deformation as
  a hypothesis so that the estimates serve both domains.
* `Complex.norm_seriesCoeff_le_of_keyhole` — the transfer on any domain `S` that contains the
  keyhole and carries the keyhole deformation as a hypothesis, for `n ≥ 2`.
* `Complex.norm_seriesCoeff_le_of_slitDisc`, `Complex.exists_norm_seriesCoeff_le_of_slitDisc`
  — the headline on the slit disc, for `1 < R < R₂`, `α ≥ 0`: with the explicit constant
  for `n ≥ 2`, and in `∃ K` form for `n ≥ 1`.
* `Complex.norm_seriesCoeff_le_of_keyholeDeform` — a Δ-domain version, with the keyhole
  deformation as a hypothesis and the half-angle constrained by `φ < 1/n`.

## Modeling decisions

* **The domain** is the slit disc `ball 0 R₂ \ slitRay`, the slit `slitRay` being `[1, ∞)`; the
  singularity is normalised to `z = 1`, the classical reduction by rescaling.
* **The exponent is real and `Real.rpow` carries it.**  `α` is an arbitrary nonnegative real;
  `‖1 − z‖ ^ (−α)` is `Real.rpow`, so the statement covers non-integer exponents such as the
  square-root scale as well as poles.  Nonnegativity of `α` is used: it is what makes
  `x ↦ x ^ (−α)` antitone and `1 / n ≤ n ^ (α − 1)`.
* **The coefficient** is `seriesCoeff f 0 n`, the power-series coefficient at the origin.
* **The target is a general complex Banach space.**  The argument uses no multiplication in the
  target, so `f : ℂ → E` throughout, with `CompleteSpace E` where Cauchy's formula is used.
* **Junk value at `R = 1`.** The outer-arc term of `slitTransferConst` degenerates at `R = 1`
  under `Real.rpow`'s convention at `0`; the hypothesis `1 < R` excludes it.

## Scope

* **Only an `O`-bound.** The conclusion is a one-sided upper bound with an explicit, non-optimal
  constant; no asymptotic equivalence and no lower bound is stated.
* **The slit disc, not a fixed Δ-domain.** `Complex.norm_seriesCoeff_le_of_slitDisc` needs `f`
  holomorphic on the whole slit disc, with the growth bound there. The Δ-domain statement here,
  `Complex.norm_seriesCoeff_le_of_keyholeDeform`, takes the keyhole deformation as a hypothesis and
  needs `φ < 1/n`, so at a fixed half-angle it applies to finitely many `n` only. The keyhole
  deformation on a Δ-domain is not proved in this file. The transfer on a Δ-domain at a fixed
  half-angle is proved with a different contour in
  `PricedGrammars.Classical.SingularityAnalysis.DeltaEstimate` (for `α < 1`) and
  `PricedGrammars.Classical.SingularityAnalysis.DeltaTransferGeneral` (for `α ≥ 0`).
* **Index range.** The explicit-constant statements hold for `n ≥ 2`; `n = 0` is not covered.
* **Logarithmic factors** are not part of the growth hypothesis; such a factor is covered only
  after it is absorbed into a slightly larger exponent.

## Implementation notes

* **The index range is `n ≥ 2`.**  The contour's inner radius `1 − 1/n` is positive only
  then.  `Complex.exists_norm_seriesCoeff_le_of_slitDisc` absorbs `n = 1` into the constant.
* **The constant is explicit, not optimal.**  `slitTransferConst C α R` is
  `C ((R − 1) ^ (−α−1) + 8 π ^ α + 8)`; the `8`s come from the crude bounds
  `(1 − 1/n) ^ (−n) ≤ 8` and `1 / π ≤ 1`.

### The contour

The coefficient is Cauchy's integral `[z ^ n] f = (2πi)⁻¹ ∮ f z / z ^ (n+1) dz` around a
circle inside the unit disc.  The keyhole deformation of
`PricedGrammars.Classical.ContourIntegral.Keyhole` moves the part of that circle away from
the slit out to a fixed radius `R > 1`, at the cost of two radial segments. The contour used here is
```
   inner radius r = 1 − 1/n,   outer radius R ∈ (1, R₂),   gap angle δ = 1/n
```
and the five resulting pieces are estimated separately:

* the two **short arcs** at radius `1 − 1/n` spanning the gap: they run at distance at least `1/n`
  from the singularity, so `‖f‖ ≤ C n ^ α` there, and have length at most `1/n`, while
  `(1 − 1/n) ^ (−n) ≤ 8`; each contributes `O(n ^ (α − 1))`;
* the **outer arc** at radius `R`: the distance to the singularity is at least `R − 1` and
  `R ^ (−n) ≤ 1 / (n (R − 1))` by Bernoulli, so it contributes `O(1/n)`;
* the two **radial segments** at angles `± 1/n`: the distance to the singularity is at least
  `ρ sin δ ≥ 1/(π n)`, and — crucially — the decay `ρ ^ (−n−1)` is *integrated* along the
  segment rather than bounded by its supremum, which contributes the factor `1 / n` that
  turns `n ^ α` into `n ^ (α − 1)`.

Bounding the segments by a plain `ML`-estimate would lose that factor and give only
`O(n ^ α)`; `Real.integral_inv_pow_le` is where it is recovered.

### The Δ-domain geometry

The Δ-domain `{‖z‖ < R₂, z ≠ 1, φ < |arg (z − 1)|}` is `Complex.deltaDomain`; its openness,
star-shapedness about the origin and inclusion in the slit disc are in
`PricedGrammars.Classical.ContourIntegral.DeltaContour`. This file adds that it contains the open
unit disc for `R₂ ≥ 1` and `φ < π/2` (`Complex.ball_subset_deltaDomain`) and that the keyhole's
whole sector of gap angle `δ`, at radii below `R₂`, lies in every Δ-domain of half-angle `φ < δ`
(`Complex.circleMap_mem_deltaDomain`). `Complex.contourIntegral_keyholePath_eq_zero` is stated on a
slit annulus, whose convex sector-neighbourhood system does not restrict to a Δ-domain; this is why
the keyhole Δ-domain statement carries the deformation as a hypothesis.

## References

* P. Flajolet and A. Odlyzko, *Singularity analysis of generating functions*, SIAM J. Discrete
  Math. 3 (1990), Theorem 1.
* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Chapter VI.

## Tags

singularity analysis, transfer theorem, Delta-domain, keyhole contour, asymptotics
-/

@[expose] public section

open Filter Topology Set Metric

noncomputable section

/-! ### Two elementary lemmas, in the namespaces of their statements -/

/-- The algebra of the four-piece sector identity: from `A + B − C + D = 0`, the inner arc `C`
is the sum of the other three pieces.  The head symbol of the statement is an additive
group's addition, so the declaration lives in the root namespace. -/
theorem eq_add_add_of_add_sub_add_eq_zero {G : Type*} [AddCommGroup G] {A B C D : G}
    (h : A + B - C + D = 0) : C = A + B + D := by
  have h2 : C - (A + B + D) = -(A + B - C + D) := by abel
  rw [h, neg_zero, sub_eq_zero] at h2
  exact h2

namespace Real

/-- The integral of `ρ ^ (−n−1)` over `[r, R]`, with `0 < r ≤ R` and `n ≥ 1`, is at most
`1 / (n · r ^ n)`: the antiderivative is `ρ ^ (−n) / (−n)`, and the value at `R` is dropped. This is
the one place the transfer gains a factor `1 / n` over a bare `ML`-bound. The statement is purely
real, so it lives in the `Real` namespace. -/
theorem integral_inv_pow_le {r R : ℝ} {n : ℕ} (h0r : 0 < r) (hrR : r ≤ R) (hn : 0 < n) :
    (∫ x in r..R, (x ^ (n + 1))⁻¹) ≤ 1 / ((n : ℝ) * r ^ n) := by
  have hrw : ∀ x : ℝ, (x ^ (n + 1))⁻¹ = x ^ (-((n : ℤ) + 1)) := by
    intro x
    rw [zpow_neg, ← zpow_natCast x (n + 1)]
    norm_cast
  have hmem : (0 : ℝ) ∉ Set.uIcc r R := by
    rw [Set.uIcc_of_le hrR]
    exact fun h => absurd h.1 (not_le.2 h0r)
  have hne : -((n : ℤ) + 1) ≠ -1 := by
    have : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
    omega
  rw [intervalIntegral.integral_congr (g := fun x : ℝ => x ^ (-((n : ℤ) + 1)))
      fun x _ => hrw x, integral_zpow (Or.inr ⟨hne, hmem⟩)]
  have hexp : -((n : ℤ) + 1) + 1 = -(n : ℤ) := by ring
  have hden : (((-((n : ℤ) + 1) : ℤ)) : ℝ) + 1 = -(n : ℝ) := by push_cast; ring
  rw [hexp, hden, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  have h0R : (0 : ℝ) < R := lt_of_lt_of_le h0r hrR
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hRn : (0 : ℝ) < R ^ n := by positivity
  have hrn : (0 : ℝ) < r ^ n := by positivity
  calc ((R ^ n)⁻¹ - (r ^ n)⁻¹) / (-(n : ℝ))
      = ((r ^ n)⁻¹ - (R ^ n)⁻¹) / (n : ℝ) := by field_simp; ring
    _ ≤ (r ^ n)⁻¹ / (n : ℝ) := by
        have hR' : (0 : ℝ) ≤ (R ^ n)⁻¹ := by positivity
        gcongr
        linarith
    _ = 1 / ((n : ℝ) * r ^ n) := by field_simp

end Real

namespace Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-! ## The Δ-domain -/

/-- The open unit disc lies in every Δ-domain of outer radius `R₂ ≥ 1` and half-angle `φ < π / 2`:
at a point of norm `< 1` the vector `z - 1` has negative real part. -/
theorem ball_subset_deltaDomain {R₂ φ : ℝ} (hR₂ : 1 ≤ R₂) (hφ : φ < Real.pi / 2) :
    ball (0 : ℂ) 1 ⊆ deltaDomain R₂ φ := by
  intro z hz
  have hz1 : ‖z‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hz
  have hne : z ≠ 1 := fun h => by simp [h] at hz1
  refine ⟨lt_of_lt_of_le hz1 hR₂, hne, lt_of_lt_of_le hφ ?_⟩
  by_contra hlt
  push Not at hlt
  have hre : 0 < (z - 1).re ∨ z - 1 = 0 := abs_arg_lt_pi_div_two_iff.1 hlt
  rcases hre with hre | hre
  · have : z.re ≤ ‖z‖ := re_le_norm z
    simp only [sub_re, one_re] at hre
    linarith
  · exact hne (by linear_combination hre)

/-- The open unit disc misses the slit `[1, ∞)` and lies in the slit disc of radius `R₂ ≥ 1`: a
point of the slit has norm at least `1`. -/
theorem ball_one_subset_slitDisc {R₂ : ℝ} (hR₂ : 1 ≤ R₂) :
    ball (0 : ℂ) 1 ⊆ ball (0 : ℂ) R₂ \ slitRay := by
  intro z hz
  have hz1 : ‖z‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hz
  refine ⟨by simp only [mem_ball, dist_zero_right]; linarith, fun hslit => ?_⟩
  have hre : 1 ≤ z.re := hslit.2
  have : z.re ≤ ‖z‖ := re_le_norm z
  linarith

/-- The closed disc of radius `r < 1` misses the slit `[1, ∞)` and lies in the slit disc of radius
`R₂ ≥ 1`. -/
theorem closedBall_subset_slitDisc {R₂ r : ℝ} (hR₂ : 1 ≤ R₂) (hr : r < 1) :
    closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) R₂ \ slitRay := by
  refine (fun z hz => ball_one_subset_slitDisc hR₂ ?_)
  have : ‖z‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hz
  simpa [mem_ball, dist_eq_norm] using lt_of_le_of_lt this hr

/-! ## Cauchy's coefficient integral as a contour integral -/

/-- The integrand of Cauchy's coefficient integral at the origin: `z ↦ f z / z ^ (n + 1)`. JUNK
VALUE: `0` at `z = 0`. -/
def coeffIntegrand (f : ℂ → E) (n : ℕ) (z : ℂ) : E := (z ^ (n + 1))⁻¹ • f z

/-- The integrand in the shape Mathlib's `cauchyPowerSeries` uses. -/
theorem coeffIntegrand_eq (f : ℂ → E) (n : ℕ) (z : ℂ) :
    coeffIntegrand f n z = z⁻¹ ^ n • z⁻¹ • f z := by
  rw [coeffIntegrand, smul_smul, ← inv_pow, ← pow_succ]

/-- The norm of the coefficient integrand. -/
theorem norm_coeffIntegrand (f : ℂ → E) (n : ℕ) (z : ℂ) :
    ‖coeffIntegrand f n z‖ = ‖f z‖ / ‖z‖ ^ (n + 1) := by
  rw [coeffIntegrand, norm_smul, norm_inv, norm_pow, div_eq_inv_mul]

/-- The coefficient integrand is holomorphic wherever `f` is, away from the origin. -/
theorem differentiableOn_coeffIntegrand {f : ℂ → E} {n : ℕ} {s : Set ℂ}
    (hf : DifferentiableOn ℂ f s) (h0 : (0 : ℂ) ∉ s) :
    DifferentiableOn ℂ (coeffIntegrand f n) s := by
  intro z hz
  have hz0 : z ≠ 0 := fun h => h0 (h ▸ hz)
  have hpow : DifferentiableAt ℂ (fun w : ℂ => (w ^ (n + 1))⁻¹) z :=
    ((differentiable_pow (n + 1)).differentiableAt).inv (pow_ne_zero _ hz0)
  exact (hpow.differentiableWithinAt.smul (hf z hz))

variable [CompleteSpace E]

/-- **Cauchy's coefficient formula, in contour form.** For `f` holomorphic on the open disc of
radius `r > 0` and continuous up to its boundary, the `n`-th power-series coefficient at the origin
is `(2πi)⁻¹` times the contour integral of `f z / z ^ (n + 1)` around the circle of radius `r`. -/
theorem seriesCoeff_eq_contourIntegral {f : ℂ → E} {r : ℝ} (hr : 0 < r)
    (hf : DiffContOnCl ℂ f (ball 0 r)) (n : ℕ) :
    seriesCoeff f 0 n
      = (2 * Real.pi * Complex.I : ℂ)⁻¹ •
          contourIntegral (Path.circle 0 r) (coeffIntegrand f n) := by
  rw [seriesCoeff_eq (DiffContOnCl.hasFPowerSeriesAt_cauchyPowerSeries hr hf) n,
      contourIntegral_circle]
  simp only [cauchyPowerSeries, FormalMultilinearSeries.coeff,
    ContinuousMultilinearMap.mkPiRing_apply, sub_zero, ← coeffIntegrand_eq]
  simp

/-! ## The circle split into three arcs -/

omit [CompleteSpace E] in
/-- The angle integrand of a circle integral is continuous once `f` is continuous on the
circle it runs along. -/
theorem continuous_deriv_circleMap_smul {c : ℂ} {R : ℝ} {f : ℂ → E}
    (hf : ContinuousOn f (sphere c |R|)) :
    Continuous fun θ : ℝ => deriv (circleMap c R) θ • f (circleMap c R θ) := by
  have h1 : Continuous fun θ : ℝ => deriv (circleMap c R) θ := by
    simp only [deriv_circleMap]
    exact (continuous_circleMap 0 R).mul continuous_const
  have h2 : Continuous fun θ : ℝ => f (circleMap c R θ) :=
    hf.comp_continuous (continuous_circleMap c R) fun θ => circleMap_mem_sphere' c R θ
  exact h1.smul h2

omit [CompleteSpace E] in
/-- **The circle as three arcs.** For `f` continuous on the circle and any gap angle `δ`, the
integral over the full circle splits into the arc from `0` to `δ`, the arc from `δ` to `2π − δ` —
the one the keyhole deforms — and the arc from `2π − δ` back to `2π`. -/
theorem contourIntegral_circle_eq_add_arcs {c : ℂ} {R : ℝ} {f : ℂ → E} (δ : ℝ)
    (hf : ContinuousOn f (sphere c |R|)) :
    contourIntegral (Path.circle c R) f
      = contourIntegral (Path.arc c R 0 δ) f
        + contourIntegral (Path.arc c R δ (2 * Real.pi - δ)) f
        + contourIntegral (Path.arc c R (2 * Real.pi - δ) (2 * Real.pi)) f := by
  have hc := continuous_deriv_circleMap_smul hf
  rw [contourIntegral_circle, circleIntegral, contourIntegral_arc, contourIntegral_arc,
    contourIntegral_arc,
    intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _),
    intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]

/-! ## The keyhole deformation of the coefficient integral -/

/-- **The keyhole deformation of the coefficient integral.** For `f` holomorphic on the slit disc
`ball 0 R₂ ∖ [1, ∞)` with radii `0 ≤ r₂ < r ≤ R < R₂` and a gap angle `0 < δ < π`, the arc of the
circle of radius `r` between the gap angles is the corresponding arc at the larger radius `R` plus
the two radial segments. The origin, where `f z / z ^ (n + 1)` has its pole, is excluded because the
slit annulus of inner radius `r₂` requires `r₂ < ‖z‖`, which already rules out `z = 0` at `r₂ = 0`.
-/
theorem contourIntegral_arc_eq_of_slitDisc {f : ℂ → E} {n : ℕ} {r₂ r R R₂ δ : ℝ}
    (hr₂ : 0 ≤ r₂) (h₂r : r₂ < r) (hrR : r ≤ R) (hR₂ : R < R₂) (hδ : 0 < δ)
    (hδπ : δ < Real.pi) (hf : DifferentiableOn ℂ f (ball 0 R₂ \ slitRay)) :
    contourIntegral (Path.arc 0 r δ (2 * Real.pi - δ)) (coeffIntegrand f n)
      = contourIntegral (Path.arc 0 R δ (2 * Real.pi - δ)) (coeffIntegrand f n)
        + contourIntegral
            (Path.segment (circleMap 0 R (2 * Real.pi - δ)) (circleMap 0 r (2 * Real.pi - δ)))
            (coeffIntegrand f n)
        + contourIntegral (Path.segment (circleMap 0 r δ) (circleMap 0 R δ))
            (coeffIntegrand f n) := by
  have hsub : slitAnnulus r₂ R₂ ⊆ ball (0 : ℂ) R₂ \ slitRay := fun z hz => ⟨hz.1.2, hz.2⟩
  have h0 : (0 : ℂ) ∉ slitAnnulus r₂ R₂ := by
    intro h
    have h' : r₂ < ‖(0 : ℂ)‖ := h.1.1
    rw [norm_zero] at h'
    linarith
  have hg : DifferentiableOn ℂ (coeffIntegrand f n) (slitAnnulus r₂ R₂) :=
    differentiableOn_coeffIntegrand (hf.mono hsub) h0
  have hzero := contourIntegral_keyholePath_eq_zero hr₂ h₂r hrR hR₂ hδ hδπ hg
  have hαβ : δ ≤ 2 * Real.pi - δ := by linarith
  have hVmem : ∀ ρ ∈ Icc r R, ∀ φ ∈ Icc δ (2 * Real.pi - δ),
      circleMap 0 ρ φ ∈ slitAnnulus r₂ R₂ := fun ρ hρ φ hφ =>
    circleMap_mem_slitAnnulus hr₂ (lt_of_lt_of_le h₂r hρ.1) (lt_of_le_of_lt hρ.2 hR₂) hδ
      hφ.1 hφ.2
  rw [keyholePath, contourIntegral_sectorPath hrR hαβ hg.continuousOn hVmem] at hzero
  exact eq_add_add_of_add_sub_add_eq_zero hzero

/-! ## Distance to the singularity along the contour -/

/-- Inside the unit disc the distance to `1` is at least `1 − ‖z‖`. -/
theorem one_sub_norm_le_norm_one_sub (z : ℂ) : 1 - ‖z‖ ≤ ‖1 - z‖ := by
  simpa using norm_sub_norm_le (1 : ℂ) z

/-- Outside the unit disc the distance to `1` is at least `‖z‖ − 1`. -/
theorem norm_sub_one_le_norm_one_sub (z : ℂ) : ‖z‖ - 1 ≤ ‖1 - z‖ := by
  rw [norm_sub_rev]
  simpa using norm_sub_norm_le z (1 : ℂ)

/-- Along a ray of angle `θ` from the origin the distance to `1` is at least the distance
to the real axis, `ρ · |sin θ|`.  This is the bound the radial pieces of the keyhole use. -/
theorem mul_abs_sin_le_norm_one_sub_circleMap {ρ θ : ℝ} (hρ : 0 ≤ ρ) :
    ρ * |Real.sin θ| ≤ ‖1 - circleMap 0 ρ θ‖ := by
  have h := abs_im_le_norm (1 - circleMap 0 ρ θ)
  have him : (1 - circleMap 0 ρ θ).im = -(ρ * Real.sin θ) := by
    simp [circleMap_zero_im]
  rw [him, abs_neg, abs_mul, abs_of_nonneg hρ] at h
  exact h

/-! ## The `ML`-bound on an arc -/

omit [CompleteSpace E] in
/-- The `ML`-bound on a circular arc, in the angle-indexed form the piece estimates consume.
`PricedGrammars.Classical.ContourIntegral.HankelEstimate` proves the bound with the sup
taken over the path's range; `Path.range_arc_subset` is what converts a bound indexed by the angle.
-/
theorem norm_contourIntegral_arc_le_of_angle {c : ℂ} {R θ₀ θ₁ M : ℝ} {f : ℂ → E}
    (h : θ₀ ≤ θ₁) (hM : ∀ θ ∈ Icc θ₀ θ₁, ‖f (circleMap c R θ)‖ ≤ M) :
    ‖contourIntegral (Path.arc c R θ₀ θ₁) f‖ ≤ M * ((θ₁ - θ₀) * |R|) := by
  have hr : ∀ z ∈ range (Path.arc c R θ₀ θ₁), ‖f z‖ ≤ M := by
    intro z hz
    obtain ⟨θ, hθ, rfl⟩ := Path.range_arc_subset c R h hz
    exact hM θ hθ
  have hb := norm_contourIntegral_arc_le (f := f) hr
  rwa [abs_of_nonneg (sub_nonneg.2 h)] at hb

/-! ## The radial-segment bound -/

/-- The straight segment between two points of the same ray from the origin is the radial
parametrisation of that ray. -/
theorem lineMap_circleMap (r R δ t : ℝ) :
    AffineMap.lineMap (circleMap 0 r δ) (circleMap 0 R δ) t
      = circleMap 0 ((R - r) * t + r) δ := by
  rw [AffineMap.lineMap_apply_module']
  simp only [circleMap, zero_add, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_mul]
  ring

omit [CompleteSpace E] in
/-- **The radial-segment bound.** If `‖f‖` is at most `B / ρ ^ (n + 1)` along the ray of angle `δ`
between the radii `r` and `R`, with `0 < r ≤ R`, `n ≥ 1` and `B ≥ 0`, then the integral along that
segment is at most `B / (n · r ^ n)`. The decay of `ρ ^ (−n−1)` is *integrated*, not merely bounded
by its supremum, and that is what supplies the factor `1 / n` a plain `ML`-bound would lose. -/
theorem norm_contourIntegral_segment_decay_le {δ r R B : ℝ} {n : ℕ} {f : ℂ → E}
    (h0r : 0 < r) (hrR : r ≤ R) (hn : 0 < n) (hB : 0 ≤ B)
    (hf : ∀ ρ ∈ Icc r R, ‖f (circleMap 0 ρ δ)‖ ≤ B / ρ ^ (n + 1)) :
    ‖contourIntegral (Path.segment (circleMap 0 r δ) (circleMap 0 R δ)) f‖
      ≤ B / ((n : ℝ) * r ^ n) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hbound : (0 : ℝ) ≤ B / ((n : ℝ) * r ^ n) := by positivity
  rcases eq_or_lt_of_le hrR with rfl | hRr
  · rw [contourIntegral_segment]
    simp only [sub_self, zero_smul, intervalIntegral.integral_zero, norm_zero]
    exact hbound
  · have hd0 : (0 : ℝ) < R - r := by linarith
    have hdiff : circleMap 0 R δ - circleMap 0 r δ
        = ((R - r : ℝ) : ℂ) * Complex.exp (δ * Complex.I) := by
      simp only [circleMap, zero_add]
      push_cast
      ring
    have hnormd : ‖circleMap 0 R δ - circleMap 0 r δ‖ = R - r := by
      rw [hdiff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hd0]
    have hkey : ∀ t ∈ Ioc (0 : ℝ) 1,
        ‖(circleMap 0 R δ - circleMap 0 r δ) •
            f (AffineMap.lineMap (circleMap 0 r δ) (circleMap 0 R δ) t)‖
          ≤ (R - r) * (B / ((R - r) * t + r) ^ (n + 1)) := by
      intro t ht
      rw [norm_smul, hnormd, lineMap_circleMap]
      exact mul_le_mul_of_nonneg_left
        (hf _ ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩) hd0.le
    have hcont : ContinuousOn (fun t : ℝ => (R - r) * (B / ((R - r) * t + r) ^ (n + 1)))
        (Set.uIcc 0 1) := by
      refine continuousOn_const.mul (continuousOn_const.div (by fun_prop) fun t ht => ?_)
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hpos : 0 < (R - r) * t + r := by nlinarith [ht.1, ht.2]
      positivity
    rw [contourIntegral_segment]
    refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Filter.Eventually.of_forall hkey) hcont.intervalIntegrable).trans ?_
    have hfun : (fun t : ℝ => (R - r) * (B / ((R - r) * t + r) ^ (n + 1)))
        = fun t : ℝ => ((R - r) * B) * (((R - r) * t + r) ^ (n + 1))⁻¹ := by
      funext t; rw [div_eq_mul_inv]; ring
    rw [hfun, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_add (fun x : ℝ => (x ^ (n + 1))⁻¹) (ne_of_gt hd0) r]
    simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul]
    rw [show ∀ X : ℝ, (R - r) * B * ((R - r)⁻¹ * X) = B * X from fun X => by
      field_simp]
    calc B * ∫ x in r..R, (x ^ (n + 1))⁻¹
        ≤ B * (1 / ((n : ℝ) * r ^ n)) :=
          mul_le_mul_of_nonneg_left (Real.integral_inv_pow_le h0r hrR hn) hB
      _ = B / ((n : ℝ) * r ^ n) := by ring

/-! ## The three kinds of piece -/

omit [NormedSpace ℂ E] [CompleteSpace E] in
/-- A bound `‖f z‖ ≤ C ‖1 − z‖ ^ (−α)` that holds at the origin has `C ≥ 0`. -/
theorem nonneg_of_norm_zero_le {f : ℂ → E} {C α : ℝ}
    (h : ‖f 0‖ ≤ C * ‖(1 : ℂ) - 0‖ ^ (-α)) : 0 ≤ C :=
  (norm_nonneg _).trans (by simpa using h)

/-- Every point of the keyhole's sector, `ρ e ^ (iφ)` with `0 < ρ < R₂`, `δ > 0` and
`δ ≤ φ ≤ 2π − δ`, lies in the slit disc of radius `R₂`. -/
theorem circleMap_mem_slitDisc {R₂ ρ φ δ : ℝ} (hρ : 0 < ρ) (hR : ρ < R₂) (hδ : 0 < δ)
    (h₁ : δ ≤ φ) (h₂ : φ ≤ 2 * Real.pi - δ) :
    circleMap 0 ρ φ ∈ ball (0 : ℂ) R₂ \ slitRay := by
  have h := circleMap_mem_slitAnnulus (r₂ := ρ / 2) (by positivity) (by linarith) hR hδ h₁ h₂
  exact ⟨h.1.2, h.2⟩

omit [CompleteSpace E] in
/-- **The outer arc.** On the circle of radius `R > 1` the distance to the singularity is at least
`R − 1`, and the factor `R ^ (−n−1)` is exponentially small. Here `0 < δ ≤ π` is the gap angle, and
`‖f z‖ ≤ C ‖1 − z‖ ^ (−α)`, with `C ≥ 0` and `α ≥ 0`, on a set `S` that contains the arc. -/
theorem norm_contourIntegral_arc_outer_le {f : ℂ → E} {S : Set ℂ} {R C α δ : ℝ} {n : ℕ}
    (hR : 1 < R) (hC : 0 ≤ C) (hα : 0 ≤ α) (hδ : 0 < δ) (hδπ : δ ≤ Real.pi)
    (hmem : ∀ θ ∈ Icc δ (2 * Real.pi - δ), circleMap 0 R θ ∈ S)
    (hbd : ∀ z ∈ S, ‖f z‖ ≤ C * ‖1 - z‖ ^ (-α)) :
    ‖contourIntegral (Path.arc 0 R δ (2 * Real.pi - δ)) (coeffIntegrand f n)‖
      ≤ C * (R - 1) ^ (-α) / R ^ (n + 1) * (2 * Real.pi * R) := by
  have h0R : (0 : ℝ) < R := by linarith
  have hM : (0 : ℝ) ≤ C * (R - 1) ^ (-α) / R ^ (n + 1) := by positivity
  refine (norm_contourIntegral_arc_le_of_angle (M := C * (R - 1) ^ (-α) / R ^ (n + 1))
    (by linarith) fun θ hθ => ?_).trans ?_
  · rw [norm_coeffIntegrand, norm_circleMap_zero, abs_of_pos h0R]
    have h2 : R - 1 ≤ ‖1 - circleMap 0 R θ‖ := by
      have h := norm_sub_one_le_norm_one_sub (circleMap 0 R θ)
      rwa [norm_circleMap_zero, abs_of_pos h0R] at h
    have h3 : ‖1 - circleMap 0 R θ‖ ^ (-α) ≤ (R - 1) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) h2 (by linarith)
    have h1 := hbd _ (hmem θ hθ)
    have h4 : ‖f (circleMap 0 R θ)‖ ≤ C * (R - 1) ^ (-α) := h1.trans (by gcongr)
    gcongr
  · rw [abs_of_pos h0R]
    have : (2 * Real.pi - δ - δ) * R ≤ 2 * Real.pi * R := by nlinarith [hδ, h0R]
    exact mul_le_mul_of_nonneg_left this hM

omit [CompleteSpace E] in
/-- **An arc just inside the unit circle.** At radius `r < 1` the distance to the singularity is at
least `1 − r`, and the factor `r ^ (−n−1)` is bounded because `r` is close to `1`. Here `0 < r < 1`,
`θ₀ ≤ θ₁`, and `‖f z‖ ≤ C ‖1 − z‖ ^ (−α)`, with `C ≥ 0` and `α ≥ 0`, on a set `S` that contains the
closed disc of radius `r`. -/
theorem norm_contourIntegral_arc_inner_le {f : ℂ → E} {S : Set ℂ} {r C α θ₀ θ₁ : ℝ} {n : ℕ}
    (h0r : 0 < r) (hr1 : r < 1) (hC : 0 ≤ C) (hα : 0 ≤ α) (hθ : θ₀ ≤ θ₁)
    (hS : closedBall (0 : ℂ) r ⊆ S)
    (hbd : ∀ z ∈ S, ‖f z‖ ≤ C * ‖1 - z‖ ^ (-α)) :
    ‖contourIntegral (Path.arc 0 r θ₀ θ₁) (coeffIntegrand f n)‖
      ≤ C * (1 - r) ^ (-α) / r ^ (n + 1) * ((θ₁ - θ₀) * r) := by
  have hM : (0 : ℝ) ≤ C * (1 - r) ^ (-α) / r ^ (n + 1) := by positivity
  refine (norm_contourIntegral_arc_le_of_angle (M := C * (1 - r) ^ (-α) / r ^ (n + 1))
    hθ fun θ _ => ?_).trans ?_
  · rw [norm_coeffIntegrand, norm_circleMap_zero, abs_of_pos h0r]
    have hmem : circleMap 0 r θ ∈ S := by
      refine hS ?_
      simp [mem_closedBall, dist_eq_norm, norm_circleMap_zero, abs_of_pos h0r]
    have h2 : 1 - r ≤ ‖1 - circleMap 0 r θ‖ := by
      have h := one_sub_norm_le_norm_one_sub (circleMap 0 r θ)
      rwa [norm_circleMap_zero, abs_of_pos h0r] at h
    have h3 : ‖1 - circleMap 0 r θ‖ ^ (-α) ≤ (1 - r) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) h2 (by linarith)
    have h4 : ‖f (circleMap 0 r θ)‖ ≤ C * (1 - r) ^ (-α) := (hbd _ hmem).trans (by gcongr)
    gcongr
  · rw [abs_of_pos h0r]

omit [CompleteSpace E] in
/-- **A radial segment.** Along the ray of angle `θ` the distance to the singularity is at least
`ρ · |sin θ|`, uniformly at least `r · s`; combined with the integrated decay of `ρ ^ (−n−1)` this
is the piece that carries the factor `1 / n`. Here `0 < r ≤ R`, `n ≥ 1`, `0 < s ≤ |sin θ|`, and
`‖f z‖ ≤ C ‖1 − z‖ ^ (−α)`, with `C ≥ 0` and `α ≥ 0`, on a set `S` that contains the segment. -/
theorem norm_contourIntegral_segment_radial_le {f : ℂ → E} {S : Set ℂ} {r R C α θ s : ℝ}
    {n : ℕ} (h0r : 0 < r) (hrR : r ≤ R) (hn : 0 < n) (hC : 0 ≤ C) (hα : 0 ≤ α)
    (hs : 0 < s) (hsle : s ≤ |Real.sin θ|)
    (hmem : ∀ ρ ∈ Icc r R, circleMap 0 ρ θ ∈ S)
    (hbd : ∀ z ∈ S, ‖f z‖ ≤ C * ‖1 - z‖ ^ (-α)) :
    ‖contourIntegral (Path.segment (circleMap 0 r θ) (circleMap 0 R θ)) (coeffIntegrand f n)‖
      ≤ C * (r * s) ^ (-α) / ((n : ℝ) * r ^ n) := by
  refine norm_contourIntegral_segment_decay_le h0r hrR hn (by positivity) fun ρ hρ => ?_
  have h0ρ : (0 : ℝ) < ρ := lt_of_lt_of_le h0r hρ.1
  rw [norm_coeffIntegrand, norm_circleMap_zero, abs_of_pos h0ρ]
  have h2 : r * s ≤ ‖1 - circleMap 0 ρ θ‖ :=
    le_trans (by nlinarith [hρ.1, hs, h0r]) (mul_abs_sin_le_norm_one_sub_circleMap h0ρ.le)
  have h3 : ‖1 - circleMap 0 ρ θ‖ ^ (-α) ≤ (r * s) ^ (-α) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) h2 (by linarith)
  have h4 : ‖f (circleMap 0 ρ θ)‖ ≤ C * (r * s) ^ (-α) :=
    (hbd _ (hmem ρ hρ)).trans (by gcongr)
  gcongr

/-! ## The deformed coefficient integral, piece by piece -/

/-- The coefficient's norm is the contour integral's norm divided by `2π`. Here the integral is that
of `f z / z ^ (n + 1)` around the circle of radius `r > 0`, and `f` is holomorphic on the open disc
of that radius and continuous up to its boundary. -/
theorem norm_seriesCoeff_eq_norm_contourIntegral {f : ℂ → E} {r : ℝ} (hr : 0 < r)
    (hf : DiffContOnCl ℂ f (ball 0 r)) (n : ℕ) :
    ‖seriesCoeff f 0 n‖
      = ‖contourIntegral (Path.circle 0 r) (coeffIntegrand f n)‖ / (2 * Real.pi) := by
  rw [seriesCoeff_eq_contourIntegral hr hf n, norm_smul]
  have h : ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv]
    congr 1
    simp [abs_of_pos Real.pi_pos]
  rw [h, div_eq_inv_mul]

omit [CompleteSpace E] in
/-- **The five pieces.** Given the keyhole deformation identity `hkey` on a domain `S` that contains
the closed disc of radius `r` and the whole keyhole sector, and the growth bound on `S`, the
coefficient integral around the circle of radius `r < 1` splits into two short arcs at radius `r`,
the outer arc at radius `R > 1` and two radial segments, each bounded by its own geometry. Here `f`
is holomorphic on `S`, the growth bound has `C ≥ 0` and `α ≥ 0`, `n ≥ 1`, `r > 0` and the gap angle
`δ` satisfies `0 < δ ≤ 1`.

The deformation is a *hypothesis* here so that the same estimates serve both the slit disc,
where `Complex.contourIntegral_arc_eq_of_slitDisc` supplies it, and a Δ-domain, where this
library does not prove it for the keyhole. -/
theorem norm_contourIntegral_circle_le_pieces {f : ℂ → E} {S : Set ℂ} {R C α r δ : ℝ} {n : ℕ}
    (hR : 1 < R) (hC : 0 ≤ C) (hα : 0 ≤ α) (hn : 0 < n)
    (h0r : 0 < r) (hr1 : r < 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hf : DifferentiableOn ℂ f S)
    (hball : closedBall (0 : ℂ) r ⊆ S)
    (hsector : ∀ ρ ∈ Icc r R, ∀ θ ∈ Icc δ (2 * Real.pi - δ), circleMap 0 ρ θ ∈ S)
    (hbd : ∀ z ∈ S, ‖f z‖ ≤ C * ‖1 - z‖ ^ (-α))
    (hkey : contourIntegral (Path.arc 0 r δ (2 * Real.pi - δ)) (coeffIntegrand f n)
      = contourIntegral (Path.arc 0 R δ (2 * Real.pi - δ)) (coeffIntegrand f n)
        + contourIntegral
            (Path.segment (circleMap 0 R (2 * Real.pi - δ))
              (circleMap 0 r (2 * Real.pi - δ))) (coeffIntegrand f n)
        + contourIntegral (Path.segment (circleMap 0 r δ) (circleMap 0 R δ))
            (coeffIntegrand f n)) :
    ‖contourIntegral (Path.circle 0 r) (coeffIntegrand f n)‖
      ≤ 2 * (C * (1 - r) ^ (-α) / r ^ (n + 1) * (δ * r))
        + C * (R - 1) ^ (-α) / R ^ (n + 1) * (2 * Real.pi * R)
        + 2 * (C * (r * Real.sin δ) ^ (-α) / ((n : ℝ) * r ^ n)) := by
  have hπ := Real.pi_gt_three
  have hrR : r ≤ R := by linarith
  have hδπ : δ < Real.pi := by linarith
  have hδ2 : δ ≤ 2 * Real.pi - δ := by linarith
  have hsin0 : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 hδπ
  have hsph : sphere (0 : ℂ) |r| ⊆ S := by
    intro z hz
    rw [mem_sphere_iff_norm, sub_zero] at hz
    exact hball (by simp [mem_closedBall, dist_eq_norm, hz, abs_of_pos h0r])
  have h0sph : (0 : ℂ) ∉ sphere (0 : ℂ) |r| := by
    simp only [mem_sphere_iff_norm, sub_zero, norm_zero]
    intro h
    exact absurd h.symm (ne_of_gt (abs_pos.2 (ne_of_gt h0r)))
  have hcont : ContinuousOn (coeffIntegrand f n) (sphere (0 : ℂ) |r|) :=
    (differentiableOn_coeffIntegrand (hf.mono hsph) h0sph).continuousOn
  have hsplit := contourIntegral_circle_eq_add_arcs (c := (0 : ℂ)) (R := r)
    (f := coeffIntegrand f n) δ hcont
  -- the two short arcs at radius `r`
  have hA0 : ‖contourIntegral (Path.arc 0 r 0 δ) (coeffIntegrand f n)‖
      ≤ C * (1 - r) ^ (-α) / r ^ (n + 1) * (δ * r) := by
    simpa using norm_contourIntegral_arc_inner_le (S := S) (n := n) (θ₀ := 0) (θ₁ := δ)
      h0r hr1 hC hα hδ0.le hball hbd
  have hA1 : ‖contourIntegral (Path.arc 0 r (2 * Real.pi - δ) (2 * Real.pi))
      (coeffIntegrand f n)‖ ≤ C * (1 - r) ^ (-α) / r ^ (n + 1) * (δ * r) := by
    have h := norm_contourIntegral_arc_inner_le (S := S) (n := n) (θ₀ := 2 * Real.pi - δ)
      (θ₁ := 2 * Real.pi) h0r hr1 hC hα (by linarith) hball hbd
    have hrw : 2 * Real.pi - (2 * Real.pi - δ) = δ := by ring
    rwa [hrw] at h
  -- the outer arc
  have hAR : ‖contourIntegral (Path.arc 0 R δ (2 * Real.pi - δ)) (coeffIntegrand f n)‖
      ≤ C * (R - 1) ^ (-α) / R ^ (n + 1) * (2 * Real.pi * R) :=
    norm_contourIntegral_arc_outer_le hR hC hα hδ0 hδπ.le
      (fun θ hθ => hsector R ⟨hrR, le_rfl⟩ θ hθ) hbd
  -- the two radial segments
  have hmem1 : ∀ ρ ∈ Icc r R, circleMap 0 ρ δ ∈ S := fun ρ hρ =>
    hsector ρ hρ δ ⟨le_rfl, hδ2⟩
  have hmem2 : ∀ ρ ∈ Icc r R, circleMap 0 ρ (2 * Real.pi - δ) ∈ S := fun ρ hρ =>
    hsector ρ hρ (2 * Real.pi - δ) ⟨hδ2, le_rfl⟩
  have hS1 : ‖contourIntegral (Path.segment (circleMap 0 r δ) (circleMap 0 R δ))
      (coeffIntegrand f n)‖ ≤ C * (r * Real.sin δ) ^ (-α) / ((n : ℝ) * r ^ n) :=
    norm_contourIntegral_segment_radial_le h0r hrR hn hC hα hsin0 (le_abs_self _) hmem1 hbd
  have hsinabs : Real.sin δ ≤ |Real.sin (2 * Real.pi - δ)| := by
    rw [Real.sin_sub, Real.sin_two_pi, Real.cos_two_pi]
    simp [abs_of_pos hsin0]
  have hS2 : ‖contourIntegral (Path.segment (circleMap 0 R (2 * Real.pi - δ))
      (circleMap 0 r (2 * Real.pi - δ))) (coeffIntegrand f n)‖
      ≤ C * (r * Real.sin δ) ^ (-α) / ((n : ℝ) * r ^ n) := by
    rw [← Path.segment_symm, contourIntegral_symm, norm_neg]
    exact norm_contourIntegral_segment_radial_le h0r hrR hn hC hα hsin0 hsinabs hmem2 hbd
  rw [hsplit, hkey]
  set A0 := contourIntegral (Path.arc 0 r 0 δ) (coeffIntegrand f n)
  set AR := contourIntegral (Path.arc 0 R δ (2 * Real.pi - δ)) (coeffIntegrand f n)
  set S2 := contourIntegral (Path.segment (circleMap 0 R (2 * Real.pi - δ))
    (circleMap 0 r (2 * Real.pi - δ))) (coeffIntegrand f n)
  set S1 := contourIntegral (Path.segment (circleMap 0 r δ) (circleMap 0 R δ))
    (coeffIntegrand f n)
  set A1 := contourIntegral (Path.arc 0 r (2 * Real.pi - δ) (2 * Real.pi)) (coeffIntegrand f n)
  have t1 := norm_add_le (A0 + (AR + S2 + S1)) A1
  have t2 := norm_add_le A0 (AR + S2 + S1)
  have t3 := norm_add_le (AR + S2) S1
  have t4 := norm_add_le AR S2
  linarith

end Complex

/-! ## Elementary real inequalities used by the transfer -/

namespace Real

/-- `(1 / m) ^ (-α) = m ^ α` for `m > 0`. -/
theorem one_div_rpow_neg_eq_rpow {m α : ℝ} (hm : 0 < m) : (1 / m) ^ (-α) = m ^ α := by
  rw [one_div, Real.inv_rpow hm.le, Real.rpow_neg hm.le, inv_inv]

/-- `m ^ α / m = m ^ (α - 1)` for `m > 0`. -/
theorem rpow_div_self_eq_rpow_sub_one {m α : ℝ} (hm : 0 < m) : m ^ α / m = m ^ (α - 1) := by
  rw [Real.rpow_sub hm, Real.rpow_one]

/-- For `1 ≤ m` and `0 ≤ α`, the scale `m ^ (α - 1)` dominates `1 / m`. -/
theorem one_div_le_rpow_sub_one {m α : ℝ} (hm : 1 ≤ m) (hα : 0 ≤ α) : 1 / m ≤ m ^ (α - 1) := by
  have hm0 : (0 : ℝ) < m := by linarith
  rw [← rpow_div_self_eq_rpow_sub_one hm0]
  have h1 : (1 : ℝ) ≤ m ^ α := Real.one_le_rpow hm hα
  gcongr

/-- `(1 - 1 / n) ^ (-n) ≤ 8` for `n ≥ 2`; the smaller constant `4` also holds
(`Real.inv_pow_one_sub_one_div_le_four`). -/
theorem inv_pow_one_sub_one_div_le_eight {n : ℕ} (hn : 2 ≤ n) : ((1 - 1 / (n : ℝ)) ^ n)⁻¹ ≤ 8 := by
  have hm : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm0 : (0 : ℝ) < (n : ℝ) := by linarith
  have h1 : (0 : ℝ) < 1 - 1 / (n : ℝ) := by
    rw [sub_pos, div_lt_one hm0]; linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by intro h; linarith [h]
  have h3 : (1 - 1 / (n : ℝ))⁻¹ = 1 + 1 / ((n : ℝ) - 1) := by
    rw [inv_eq_iff_eq_inv]
    field_simp
    rw [sub_add_cancel, div_self (by linarith : (n : ℝ) ≠ 0)]
  have h2 : (1 - 1 / (n : ℝ))⁻¹ ≤ Real.exp (1 / ((n : ℝ) - 1)) := by
    rw [h3]
    have h := Real.add_one_le_exp (1 / ((n : ℝ) - 1))
    linarith
  rw [← inv_pow]
  calc ((1 - 1 / (n : ℝ))⁻¹) ^ n
      ≤ Real.exp (1 / ((n : ℝ) - 1)) ^ n := by
        exact pow_le_pow_left₀ (by positivity) h2 n
    _ = Real.exp ((n : ℝ) / ((n : ℝ) - 1)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        field_simp
    _ ≤ Real.exp 2 := by
        refine Real.exp_le_exp.2 ?_
        rw [div_le_iff₀ (by linarith)]
        linarith
    _ ≤ 8 := by
        have hexp : Real.exp 2 = Real.exp 1 ^ 2 := by
          rw [← Real.exp_nat_mul]; norm_num
        have h9 := Real.exp_one_lt_d9
        rw [hexp]
        nlinarith [Real.exp_pos 1]

/-- Bernoulli's inequality in the form the outer arc needs: `n · (R - 1) ≤ R ^ n` for `R ≥ 1`. -/
theorem natCast_mul_sub_one_le_pow {R : ℝ} (hR : 1 ≤ R) (n : ℕ) : (n : ℝ) * (R - 1) ≤ R ^ n := by
  have h := one_add_mul_le_pow (a := R - 1) (by linarith) n
  simpa using le_trans (by linarith) h

/-- For `n ≥ 2`, `δ = 1/n`, `r = 1 − δ`, `C ≥ 0` and `α ≥ 0`:
`C (r sin δ) ^ (−α) / (n r ^ n) ≤ 8C π ^ α · n ^ (α − 1)`. -/
private theorem radialSegment_majorant_le_rpow_sub_one {C α : ℝ} {n : ℕ} (hC : 0 ≤ C)
    (hα : 0 ≤ α) (hn : 2 ≤ n) :
    C * ((1 - 1 / (n : ℝ)) * Real.sin (1 / (n : ℝ))) ^ (-α)
        / ((n : ℝ) * (1 - 1 / (n : ℝ)) ^ n)
      ≤ 8 * C * Real.pi ^ α * (n : ℝ) ^ (α - 1) := by
  have hπ3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hπ0 : (0 : ℝ) < Real.pi := Real.pi_pos
  have hrpow : ((1 - 1 / (n : ℝ)) ^ n)⁻¹ ≤ 8 := Real.inv_pow_one_sub_one_div_le_eight hn
  set m : ℝ := (n : ℝ) with hmdef
  have hm2 : (2 : ℝ) ≤ m := by rw [hmdef]; exact_mod_cast hn
  have hm0 : (0 : ℝ) < m := by linarith
  set δ : ℝ := 1 / m with hδdef
  set r : ℝ := 1 - δ with hrdef
  have hδ0 : (0 : ℝ) < δ := by rw [hδdef]; positivity
  have hδ1 : δ ≤ 1 / 2 := by
    rw [hδdef, div_le_div_iff₀ hm0 (by norm_num)]
    linarith
  have hr0 : (0 : ℝ) < r := by rw [hrdef]; linarith
  have hrhalf : (1 : ℝ) / 2 ≤ r := by rw [hrdef]; linarith
  have hsinlb : 2 / Real.pi * δ ≤ Real.sin δ :=
    Real.mul_le_sin hδ0.le (by linarith)
  have hs0 : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith)
  have hgeo : 1 / (Real.pi * m) ≤ r * Real.sin δ := by
    have h1 : 2 / Real.pi * δ = 2 / (Real.pi * m) := by rw [hδdef]; field_simp
    have h2 : (2 : ℝ) / (Real.pi * m) ≤ Real.sin δ := by rw [← h1]; exact hsinlb
    have h4 : (1 : ℝ) / 2 * (2 / (Real.pi * m)) ≤ r * Real.sin δ :=
      mul_le_mul hrhalf h2 (by positivity) (by linarith)
    have h5 : (1 : ℝ) / 2 * (2 / (Real.pi * m)) = 1 / (Real.pi * m) := by field_simp
    rw [← h5]
    exact h4
  have hup : (r * Real.sin δ) ^ (-α) ≤ Real.pi ^ α * m ^ α := by
    have h5 : (0 : ℝ) < 1 / (Real.pi * m) := by positivity
    have h6 := Real.rpow_le_rpow_of_nonpos h5 hgeo (by linarith : -α ≤ 0)
    rw [Real.one_div_rpow_neg_eq_rpow (by positivity : (0:ℝ) < Real.pi * m),
      Real.mul_rpow hπ0.le hm0.le] at h6
    exact h6
  have hB : (0 : ℝ) ≤ C * (r * Real.sin δ) ^ (-α) * (1 / m) := by positivity
  have hstep : C * (r * Real.sin δ) ^ (-α) * (1 / m)
      ≤ C * (Real.pi ^ α * m ^ α) * (1 / m) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hup hC) (by positivity)
  calc C * (r * Real.sin δ) ^ (-α) / (m * r ^ n)
      = C * (r * Real.sin δ) ^ (-α) * (1 / m) * (r ^ n)⁻¹ := by field_simp
    _ ≤ C * (r * Real.sin δ) ^ (-α) * (1 / m) * 8 := mul_le_mul_of_nonneg_left hrpow hB
    _ ≤ C * (Real.pi ^ α * m ^ α) * (1 / m) * 8 :=
        mul_le_mul_of_nonneg_right hstep (by norm_num)
    _ = 8 * C * Real.pi ^ α * (m ^ α / m) := by field_simp
    _ = 8 * C * Real.pi ^ α * m ^ (α - 1) := by rw [Real.rpow_div_self_eq_rpow_sub_one hm0]

/-- The outer-arc bound, in the `n ^ (α - 1)` scale: the arithmetic of the outer arc, common to the
keyhole contour and the Δ-Hankel contour. Here `R > 1`, `C ≥ 0`, `α ≥ 0` and `n ≥ 1`. -/
theorem outerArc_bound_le {R C α : ℝ} {n : ℕ} (hR : 1 < R) (hC : 0 ≤ C) (hα : 0 ≤ α)
    (hn : 1 ≤ n) :
    C * (R - 1) ^ (-α) / R ^ (n + 1) * (2 * Real.pi * R)
      ≤ 2 * Real.pi * (C * (R - 1) ^ (-α - 1)) * (n : ℝ) ^ (α - 1) := by
  have hR0 : (0 : ℝ) < R := by linarith
  have hR1 : (0 : ℝ) < R - 1 := by linarith
  have hm1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hRn0 : (0 : ℝ) < R ^ n := by positivity
  have hber : (n : ℝ) * (R - 1) ≤ R ^ n := Real.natCast_mul_sub_one_le_pow hR.le n
  have hsplit : (R - 1) ^ (-α - 1) = (R - 1) ^ (-α) * (R - 1)⁻¹ := by
    rw [show -α - 1 = -α + -1 by ring, Real.rpow_add hR1, Real.rpow_neg_one]
  have hposα : (0 : ℝ) ≤ (R - 1) ^ (-α) := Real.rpow_nonneg hR1.le _
  have he : C * (R - 1) ^ (-α) / R ^ (n + 1) * (2 * Real.pi * R)
      = 2 * Real.pi * C * (R - 1) ^ (-α) * (R ^ n)⁻¹ := by
    rw [pow_succ]; field_simp
  have hinv : (R ^ n)⁻¹ ≤ 1 / ((n : ℝ) * (R - 1)) := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by positivity) hber
  have hpos : (0 : ℝ) ≤ 2 * Real.pi * C * (R - 1) ^ (-α) := by
    have := Real.pi_pos; positivity
  rw [he]
  calc 2 * Real.pi * C * (R - 1) ^ (-α) * (R ^ n)⁻¹
      ≤ 2 * Real.pi * C * (R - 1) ^ (-α) * (1 / ((n : ℝ) * (R - 1))) := by nlinarith
    _ = 2 * Real.pi * (C * ((R - 1) ^ (-α) * (R - 1)⁻¹)) * (1 / (n : ℝ)) := by
        field_simp
    _ = 2 * Real.pi * (C * (R - 1) ^ (-α - 1)) * (1 / (n : ℝ)) := by rw [hsplit]
    _ ≤ 2 * Real.pi * (C * (R - 1) ^ (-α - 1)) * (n : ℝ) ^ (α - 1) := by
        have h1 : 1 / (n : ℝ) ≤ (n : ℝ) ^ (α - 1) := Real.one_div_le_rpow_sub_one hm1 hα
        have h2 : (0 : ℝ) ≤ 2 * Real.pi * (C * (R - 1) ^ (-α - 1)) := by
          have := Real.pi_pos
          have : (0 : ℝ) ≤ (R - 1) ^ (-α - 1) := Real.rpow_nonneg hR1.le _
          positivity
        nlinarith

end Real

/-! ## The transfer -/

namespace Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- The explicit constant of the slit-disc `O`-transfer: it depends only on the growth constant `C`,
the exponent `α`, and the radius `R` of the outer arc. At `R = 1` and `α ≠ −1` the term
`(R − 1) ^ (−α−1)` is `0` by the convention of `Real.rpow`. -/
def slitTransferConst (C α R : ℝ) : ℝ := C * ((R - 1) ^ (-α - 1) + 8 * Real.pi ^ α + 8)

/-- The transfer constant is nonnegative for `C ≥ 0` and `R > 1`. -/
theorem slitTransferConst_nonneg {C α R : ℝ} (hC : 0 ≤ C) (hR : 1 < R) :
    0 ≤ slitTransferConst C α R := by
  have h1 : (0 : ℝ) ≤ (R - 1) ^ (-α - 1) := Real.rpow_nonneg (by linarith) _
  have h2 : (0 : ℝ) ≤ Real.pi ^ α := Real.rpow_nonneg Real.pi_pos.le _
  have : (0 : ℝ) ≤ (R - 1) ^ (-α - 1) + 8 * Real.pi ^ α + 8 := by linarith
  exact mul_nonneg hC this

/-- **The `O`-transfer on any domain carrying the keyhole deformation.**  If `f` is holomorphic
on a set `S` that contains the closed disc of radius `1 − 1/n` and the keyhole sector between the
radii `1 − 1/n` and `R > 1`, satisfies `‖f z‖ ≤ C ‖1 − z‖ ^ (−α)` on `S` with `C, α ≥ 0`, and the
keyhole deformation identity `hkey` holds, then
`‖[z ^ n] f‖ ≤ slitTransferConst C α R · n ^ (α − 1)` for `n ≥ 2`.
`Complex.norm_seriesCoeff_le_of_slitDisc` is the slit-disc instance.

The contour is the keyhole of inner radius `1 − 1/n`, outer radius `R` and gap angle `1/n`:
the two short arcs at radius `1 − 1/n` pass at distance `1/n` from the singularity while
`(1 − 1/n) ^ (−n)` stays bounded, the outer arc is exponentially damped by `R ^ (−n)`, and
each radial segment integrates the decay of `ρ ^ (−n−1)`, which is what produces the factor
`1 / n` that turns `n ^ α` into `n ^ (α − 1)`. -/
theorem norm_seriesCoeff_le_of_keyhole {f : ℂ → E} {S : Set ℂ} {R C α : ℝ} {n : ℕ}
    (hR : 1 < R) (hC : 0 ≤ C) (hα : 0 ≤ α) (hn : 2 ≤ n)
    (hf : DifferentiableOn ℂ f S)
    (hball : closedBall (0 : ℂ) (1 - 1 / (n : ℝ)) ⊆ S)
    (hsector : ∀ ρ ∈ Icc (1 - 1 / (n : ℝ)) R, ∀ θ ∈ Icc (1 / (n : ℝ))
      (2 * Real.pi - 1 / (n : ℝ)), circleMap 0 ρ θ ∈ S)
    (hbd : ∀ z ∈ S, ‖f z‖ ≤ C * ‖1 - z‖ ^ (-α))
    (hkey : contourIntegral (Path.arc 0 (1 - 1 / (n : ℝ)) (1 / (n : ℝ))
        (2 * Real.pi - 1 / (n : ℝ))) (coeffIntegrand f n)
      = contourIntegral (Path.arc 0 R (1 / (n : ℝ)) (2 * Real.pi - 1 / (n : ℝ)))
          (coeffIntegrand f n)
        + contourIntegral
            (Path.segment (circleMap 0 R (2 * Real.pi - 1 / (n : ℝ)))
              (circleMap 0 (1 - 1 / (n : ℝ)) (2 * Real.pi - 1 / (n : ℝ))))
            (coeffIntegrand f n)
        + contourIntegral (Path.segment (circleMap 0 (1 - 1 / (n : ℝ)) (1 / (n : ℝ)))
            (circleMap 0 R (1 / (n : ℝ)))) (coeffIntegrand f n)) :
    ‖seriesCoeff f 0 n‖ ≤ slitTransferConst C α R * (n : ℝ) ^ (α - 1) := by
  have hn0 : 0 < n := by omega
  have hπ3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hπ0 : (0 : ℝ) < Real.pi := Real.pi_pos
  set m : ℝ := (n : ℝ) with hmdef
  have hm2 : (2 : ℝ) ≤ m := by rw [hmdef]; exact_mod_cast hn
  have hm0 : (0 : ℝ) < m := by linarith
  set δ : ℝ := 1 / m with hδdef
  set r : ℝ := 1 - δ with hrdef
  have hδ0 : (0 : ℝ) < δ := by rw [hδdef]; positivity
  have hδ1 : δ ≤ 1 / 2 := by
    rw [hδdef, div_le_div_iff₀ hm0 (by norm_num)]
    linarith
  have hr0 : (0 : ℝ) < r := by rw [hrdef]; linarith
  have hr1 : r < 1 := by rw [hrdef]; linarith
  have h1r : 1 - r = δ := by rw [hrdef]; ring
  have hrn0 : (0 : ℝ) < r ^ n := by positivity
  have hrpow : (r ^ n)⁻¹ ≤ 8 := by
    rw [hrdef, hδdef, hmdef]
    exact Real.inv_pow_one_sub_one_div_le_eight hn
  have hmα1 : (0 : ℝ) ≤ m ^ (α - 1) := Real.rpow_nonneg hm0.le _
  have hπα : (0 : ℝ) ≤ Real.pi ^ α := Real.rpow_nonneg hπ0.le α
  -- the coefficient integral and its five pieces
  have hballr : closedBall (0 : ℂ) r ⊆ S := by rw [hrdef, hδdef, hmdef]; exact hball
  have hdcc : DiffContOnCl ℂ f (ball 0 r) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ (ne_of_gt hr0)]
    exact hf.mono hballr
  have hsec : ∀ ρ ∈ Icc r R, ∀ θ ∈ Icc δ (2 * Real.pi - δ), circleMap 0 ρ θ ∈ S := by
    rw [hrdef, hδdef, hmdef]; exact hsector
  have hkey' : contourIntegral (Path.arc 0 r δ (2 * Real.pi - δ)) (coeffIntegrand f n)
      = contourIntegral (Path.arc 0 R δ (2 * Real.pi - δ)) (coeffIntegrand f n)
        + contourIntegral
            (Path.segment (circleMap 0 R (2 * Real.pi - δ))
              (circleMap 0 r (2 * Real.pi - δ))) (coeffIntegrand f n)
        + contourIntegral (Path.segment (circleMap 0 r δ) (circleMap 0 R δ))
            (coeffIntegrand f n) := by
    rw [hrdef, hδdef, hmdef]; exact hkey
  rw [norm_seriesCoeff_eq_norm_contourIntegral hr0 hdcc n,
    div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]
  refine le_trans (norm_contourIntegral_circle_le_pieces hR hC hα hn0 hr0 hr1 hδ0
    (by linarith) hf hballr hsec hbd hkey') ?_
  rw [← hmdef]
  -- the two short arcs
  have hT1 : C * (1 - r) ^ (-α) / r ^ (n + 1) * (δ * r) ≤ 8 * C * m ^ (α - 1) := by
    have he : C * (1 - r) ^ (-α) / r ^ (n + 1) * (δ * r) = C * m ^ α * δ * (r ^ n)⁻¹ := by
      rw [h1r, hδdef, Real.one_div_rpow_neg_eq_rpow hm0, pow_succ]
      field_simp
    rw [he]
    have hpos : (0 : ℝ) ≤ C * m ^ α * δ := by positivity
    calc C * m ^ α * δ * (r ^ n)⁻¹ ≤ C * m ^ α * δ * 8 :=
          mul_le_mul_of_nonneg_left hrpow hpos
      _ = 8 * C * (m ^ α / m) := by rw [hδdef]; field_simp
      _ = 8 * C * m ^ (α - 1) := by rw [Real.rpow_div_self_eq_rpow_sub_one hm0]
  -- the outer arc
  have hT2 : C * (R - 1) ^ (-α) / R ^ (n + 1) * (2 * Real.pi * R)
      ≤ 2 * Real.pi * C * (R - 1) ^ (-α - 1) * m ^ (α - 1) :=
    (Real.outerArc_bound_le hR hC hα (by omega : 1 ≤ n)).trans_eq (by rw [hmdef]; ring)
  -- the two radial segments
  have hT3 : C * (r * Real.sin δ) ^ (-α) / (m * r ^ n) ≤ 8 * C * Real.pi ^ α * m ^ (α - 1) :=
    Real.radialSegment_majorant_le_rpow_sub_one hC hα hn
  -- assemble
  have hkey : 16 * C + 2 * Real.pi * C * (R - 1) ^ (-α - 1) + 16 * C * Real.pi ^ α
      ≤ slitTransferConst C α R * (2 * Real.pi) := by
    have e1 : 16 * C ≤ 16 * Real.pi * C := by
      linarith [mul_nonneg hC (by linarith : (0 : ℝ) ≤ Real.pi - 1)]
    have e2 : 16 * C * Real.pi ^ α ≤ 16 * Real.pi * C * Real.pi ^ α :=
      mul_le_mul_of_nonneg_right e1 hπα
    have hexp : slitTransferConst C α R * (2 * Real.pi)
        = 2 * Real.pi * C * (R - 1) ^ (-α - 1) + 16 * Real.pi * C * Real.pi ^ α
          + 16 * Real.pi * C := by rw [slitTransferConst]; ring
    rw [hexp]
    linarith
  have hfinal : (16 * C + 2 * Real.pi * C * (R - 1) ^ (-α - 1) + 16 * C * Real.pi ^ α)
      * m ^ (α - 1) ≤ slitTransferConst C α R * m ^ (α - 1) * (2 * Real.pi) := by
    calc (16 * C + 2 * Real.pi * C * (R - 1) ^ (-α - 1) + 16 * C * Real.pi ^ α) * m ^ (α - 1)
        ≤ slitTransferConst C α R * (2 * Real.pi) * m ^ (α - 1) :=
          mul_le_mul_of_nonneg_right hkey hmα1
      _ = slitTransferConst C α R * m ^ (α - 1) * (2 * Real.pi) := by ring
  linarith [hT1, hT2, hT3, hfinal]

/-- **The `O`-transfer on the slit disc** — the `O`-version of the Flajolet–Odlyzko transfer
theorem, with the Δ-domain replaced by the whole slit disc. If `f` is holomorphic on
`ball 0 R₂ ∖ [1, ∞)` for some `R₂ > 1` and satisfies `‖f z‖ ≤ C ‖1 − z‖ ^ (−α)` there, with
`α ≥ 0`, then its power-series coefficients at the origin obey `‖[z ^ n] f‖ ≤ K n ^ (α − 1)` for
`n ≥ 2`, with the explicit constant `K = slitTransferConst C α R` for any `1 < R < R₂`.

The contour is the keyhole of inner radius `1 − 1/n`, outer radius `R` and gap angle `1/n`:
the two short arcs at radius `1 − 1/n` pass at distance `1/n` from the singularity while
`(1 − 1/n) ^ (−n)` stays bounded, the outer arc is exponentially damped by `R ^ (−n)`, and
each radial segment integrates the decay of `ρ ^ (−n−1)`, which is what produces the factor
`1 / n` that turns `n ^ α` into `n ^ (α − 1)`. -/
theorem norm_seriesCoeff_le_of_slitDisc {f : ℂ → E} {R₂ R C α : ℝ} {n : ℕ}
    (hR : 1 < R) (hRR₂ : R < R₂) (hα : 0 ≤ α) (hn : 2 ≤ n)
    (hf : DifferentiableOn ℂ f (ball 0 R₂ \ slitRay))
    (hbd : ∀ z ∈ ball (0 : ℂ) R₂ \ slitRay, ‖f z‖ ≤ C * ‖1 - z‖ ^ (-α)) :
    ‖seriesCoeff f 0 n‖ ≤ slitTransferConst C α R * (n : ℝ) ^ (α - 1) := by
  have hC : 0 ≤ C := nonneg_of_norm_zero_le (f := f) (α := α)
    (hbd 0 (closedBall_subset_slitDisc (r := 0) (by linarith) one_pos (by simp)))
  have hm2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hδ0 : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  have hδ1 : 1 / (n : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hm0 (by norm_num)]; linarith
  have hr0 : (0 : ℝ) < 1 - 1 / (n : ℝ) := by linarith
  have hr1 : 1 - 1 / (n : ℝ) < 1 := by linarith
  have hR₂1 : (1 : ℝ) ≤ R₂ := by linarith
  have hδπ : 1 / (n : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  refine norm_seriesCoeff_le_of_keyhole hR hC hα hn hf
    (closedBall_subset_slitDisc hR₂1 hr1) (fun ρ hρ θ hθ => ?_) hbd ?_
  · exact circleMap_mem_slitDisc (lt_of_lt_of_le hr0 hρ.1)
      (lt_of_le_of_lt hρ.2 hRR₂) hδ0 hθ.1 hθ.2
  · exact contourIntegral_arc_eq_of_slitDisc (r₂ := (1 - 1 / (n : ℝ)) / 2) (by positivity)
      (by linarith) (by linarith) hRR₂ hδ0 hδπ hf

/-- The transfer with the constant existentially quantified and the index range `n ≥ 1`. Here `f` is
holomorphic on `ball 0 R₂ \ slitRay` and `‖f z‖ ≤ C ‖1 − z‖ ^ (−α)` there, with `α ≥ 0` and
`1 < R < R₂`. -/
theorem exists_norm_seriesCoeff_le_of_slitDisc {f : ℂ → E} {R₂ R C α : ℝ}
    (hR : 1 < R) (hRR₂ : R < R₂) (hα : 0 ≤ α)
    (hf : DifferentiableOn ℂ f (ball 0 R₂ \ slitRay))
    (hbd : ∀ z ∈ ball (0 : ℂ) R₂ \ slitRay, ‖f z‖ ≤ C * ‖1 - z‖ ^ (-α)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 1 ≤ n → ‖seriesCoeff f 0 n‖ ≤ K * (n : ℝ) ^ (α - 1) := by
  have hC : 0 ≤ C := nonneg_of_norm_zero_le (f := f) (α := α)
    (hbd 0 (closedBall_subset_slitDisc (r := 0) (by linarith) one_pos (by simp)))
  refine ⟨max (slitTransferConst C α R) ‖seriesCoeff f 0 1‖,
    le_max_of_le_left (slitTransferConst_nonneg hC hR), fun n hn => ?_⟩
  rcases eq_or_lt_of_le hn with h1 | h2
  · rw [← h1]
    simp
  · have hn2 : 2 ≤ n := h2
    have hpow : (0 : ℝ) ≤ (n : ℝ) ^ (α - 1) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    exact (norm_seriesCoeff_le_of_slitDisc hR hRR₂ hα hn2 hf hbd).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow)

/-! ## The Δ-domain: geometry, and the transfer conditional on a deformation -/

end Complex

namespace Real

/-- The polynomial core of the Δ-domain geometry. If `ρ > 0` and `N ≥ 0` with
`N ^ 2 = ρ ^ 2 − 2ρc + 1` — the squared distance from `1` to `ρ e ^ (iθ)`, where `c = cos θ` — and
`c ≤ d` with `−1 ≤ d ≤ 1`, then `ρ c − 1 ≤ N d`. Read through `Complex.cos_arg` this says that the
angle a point of the sector subtends at `1` is at least the angle it subtends at the origin. -/
theorem re_le_norm_mul_cos {ρ c d N : ℝ} (hρ : 0 < ρ) (hcd : c ≤ d) (hd1 : d ≤ 1)
    (hd1' : -1 ≤ d) (hN : 0 ≤ N) (hN2 : N ^ 2 = ρ ^ 2 - 2 * ρ * c + 1) :
    ρ * c - 1 ≤ N * d := by
  rcases le_or_gt (ρ * c - 1) 0 with h | h
  · rcases le_or_gt 0 d with hd | hd
    · nlinarith [mul_nonneg hN hd]
    · have hc : c < 0 := lt_of_le_of_lt hcd hd
      have e1 : (0 : ℝ) ≤ (1 - d ^ 2) * (1 - 2 * ρ * c) :=
        mul_nonneg (by nlinarith) (by nlinarith)
      have e2 : (0 : ℝ) ≤ ρ ^ 2 * ((d - c) * (-c - d)) :=
        mul_nonneg (sq_nonneg ρ) (mul_nonneg (by linarith) (by linarith))
      have key : N ^ 2 * d ^ 2 ≤ (1 - ρ * c) ^ 2 := by rw [hN2]; nlinarith [e1, e2]
      nlinarith [key, mul_nonneg hN (le_of_lt (neg_pos.2 hd))]
  · have hc0 : 0 < c := by nlinarith
    have hd0 : 0 < d := lt_of_lt_of_le hc0 hcd
    have e1 : (0 : ℝ) ≤ (1 - d ^ 2) * (2 * ρ * c - 1) :=
      mul_nonneg (by nlinarith) (by linarith)
    have e2 : (0 : ℝ) ≤ ρ ^ 2 * ((d - c) * (c + d)) :=
      mul_nonneg (sq_nonneg ρ) (mul_nonneg (by linarith) (by linarith))
    have key : (ρ * c - 1) ^ 2 ≤ N ^ 2 * d ^ 2 := by rw [hN2]; nlinarith [e1, e2]
    nlinarith [key, mul_nonneg hN hd0.le]

end Real

namespace Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- A lower bound for `|arg w|` from an upper bound on the real part: if `w ≠ 0`,
`0 ≤ ψ ≤ π` and `w.re ≤ ‖w‖ · cos ψ`, then `ψ ≤ |arg w|`.  Both `|arg w|` and `ψ` lie in
`[0, π]`, where `cos` is strictly decreasing. -/
theorem le_abs_arg_of_re_le {w : ℂ} {ψ : ℝ} (hw : w ≠ 0) (hψπ : ψ ≤ Real.pi)
    (h : w.re ≤ ‖w‖ * Real.cos ψ) : ψ ≤ |w.arg| := by
  by_contra hlt
  push Not at hlt
  have hcos : Real.cos ψ < Real.cos |w.arg| :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) hψπ hlt
  rw [Real.cos_abs, cos_arg hw] at hcos
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  rw [lt_div_iff₀ hn] at hcos
  nlinarith [h, hcos]

/-- **The keyhole's sector lies in every Δ-domain of smaller half-angle.** A point `ρ e ^ (iθ)` with
`0 < ρ < R₂`, `0 < δ ≤ π` and `δ ≤ θ ≤ 2π − δ` satisfies `δ ≤ |arg (z − 1)|`; hence it lies in
`deltaDomain R₂ φ` for every `φ < δ`.

This is the geometric half of a Δ-domain transfer: the contour of
`Complex.norm_seriesCoeff_le_of_keyhole`, whose gap angle is `1 / n`, lies inside every Δ-domain of
outer radius above the contour's and half-angle `φ < 1 / n`. -/
theorem circleMap_mem_deltaDomain {R₂ ρ θ δ φ : ℝ} (hρ : 0 < ρ) (hR : ρ < R₂)
    (hδ0 : 0 < δ) (hδπ : δ ≤ Real.pi) (hφδ : φ < δ) (h₁ : δ ≤ θ)
    (h₂ : θ ≤ 2 * Real.pi - δ) : circleMap 0 ρ θ ∈ deltaDomain R₂ φ := by
  have hmemS : circleMap 0 ρ θ ∈ ball (0 : ℂ) R₂ \ slitRay :=
    circleMap_mem_slitDisc hρ hR hδ0 h₁ h₂
  have hne : circleMap 0 ρ θ ≠ 1 := by
    intro h
    exact hmemS.2 (by rw [h]; exact ⟨by simp, by simp⟩)
  refine ⟨by simpa [mem_ball, dist_eq_norm] using hmemS.1, hne, ?_⟩
  have hcosle : Real.cos θ ≤ Real.cos δ := by
    rcases le_or_gt θ Real.pi with hle | hgt
    · exact Real.cos_le_cos_of_nonneg_of_le_pi hδ0.le hle h₁
    · have hrw : Real.cos θ = Real.cos (2 * Real.pi - θ) := by
        rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi]; ring
      rw [hrw]
      exact Real.cos_le_cos_of_nonneg_of_le_pi hδ0.le (by linarith) (by linarith)
  have hw : circleMap 0 ρ θ - 1 ≠ 0 := sub_ne_zero.2 hne
  have hre : (circleMap 0 ρ θ - 1).re = ρ * Real.cos θ - 1 := by
    simp [sub_re, circleMap_zero_re]
  have him : (circleMap 0 ρ θ - 1).im = ρ * Real.sin θ := by
    simp [sub_im, circleMap_zero_im]
  have hN2 : ‖circleMap 0 ρ θ - 1‖ ^ 2 = ρ ^ 2 - 2 * ρ * Real.cos θ + 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hkey : (circleMap 0 ρ θ - 1).re ≤ ‖circleMap 0 ρ θ - 1‖ * Real.cos δ := by
    rw [hre]
    exact Real.re_le_norm_mul_cos hρ hcosle (Real.cos_le_one δ) (Real.neg_one_le_cos δ)
      (norm_nonneg _) hN2
  exact lt_of_lt_of_le hφδ (le_abs_arg_of_re_le hw hδπ hkey)

/-- **A Δ-domain `O`-transfer, conditional on a keyhole deformation over the Δ-domain.**
Besides holomorphy and the growth bound on `deltaDomain R₂ φ`, the one further assumption `hkey`
is the deformation identity that `Complex.contourIntegral_keyholePath_eq_zero` supplies on a slit
*annulus*; this library does not prove it on a Δ-domain.

The Δ-domain's half-angle `φ` must be smaller than the contour's gap angle `1 / n`, so at a fixed
`φ` the statement applies to finitely many `n` only. Here `1 < R < R₂`, `α ≥ 0` and
`n ≥ 2`. The fixed-`φ` transfer uses a contour whose radial pieces emanate from `1`:
`Complex.norm_seriesCoeff_le_of_deltaDomain_of_lt_one` and
`Complex.norm_seriesCoeff_le_of_deltaDomain`. -/
theorem norm_seriesCoeff_le_of_keyholeDeform {f : ℂ → E} {R₂ R C α φ : ℝ} {n : ℕ}
    (hR : 1 < R) (hRR₂ : R < R₂) (hα : 0 ≤ α) (hn : 2 ≤ n)
    (hφn : φ < 1 / (n : ℝ))
    (hf : DifferentiableOn ℂ f (deltaDomain R₂ φ))
    (hbd : ∀ z ∈ deltaDomain R₂ φ, ‖f z‖ ≤ C * ‖1 - z‖ ^ (-α))
    (hkey : contourIntegral (Path.arc 0 (1 - 1 / (n : ℝ)) (1 / (n : ℝ))
        (2 * Real.pi - 1 / (n : ℝ))) (coeffIntegrand f n)
      = contourIntegral (Path.arc 0 R (1 / (n : ℝ)) (2 * Real.pi - 1 / (n : ℝ)))
          (coeffIntegrand f n)
        + contourIntegral
            (Path.segment (circleMap 0 R (2 * Real.pi - 1 / (n : ℝ)))
              (circleMap 0 (1 - 1 / (n : ℝ)) (2 * Real.pi - 1 / (n : ℝ))))
            (coeffIntegrand f n)
        + contourIntegral (Path.segment (circleMap 0 (1 - 1 / (n : ℝ)) (1 / (n : ℝ)))
            (circleMap 0 R (1 / (n : ℝ)))) (coeffIntegrand f n)) :
    ‖seriesCoeff f 0 n‖ ≤ slitTransferConst C α R * (n : ℝ) ^ (α - 1) := by
  have hπ3 := Real.pi_gt_three
  have hm2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hδ0 : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  have hδ1 : 1 / (n : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hm0 (by norm_num)]; linarith
  have hr0 : (0 : ℝ) < 1 - 1 / (n : ℝ) := by linarith
  have hφπ : φ < Real.pi / 2 := by linarith
  have hR₂1 : (1 : ℝ) ≤ R₂ := by linarith
  have hC : 0 ≤ C := nonneg_of_norm_zero_le (f := f) (α := α)
    (hbd 0 (zero_mem_deltaDomain (by linarith) (by linarith [Real.pi_pos])))
  refine norm_seriesCoeff_le_of_keyhole hR hC hα hn hf (fun z hz => ?_)
    (fun ρ hρ θ hθ => ?_) hbd hkey
  · refine ball_subset_deltaDomain hR₂1 hφπ ?_
    have hz' : ‖z‖ ≤ 1 - 1 / (n : ℝ) := by
      simpa [mem_closedBall, dist_eq_norm] using hz
    simp only [mem_ball, dist_eq_norm, sub_zero]
    linarith
  · exact circleMap_mem_deltaDomain (lt_of_lt_of_le hr0 hρ.1) (lt_of_le_of_lt hρ.2 hRR₂)
      hδ0 (by linarith) hφn hθ.1 hθ.2

end Complex
