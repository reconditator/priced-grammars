/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.ContourIntegral.DeltaContour
public import PricedGrammars.Classical.ContourIntegral.FTC
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.ContourIntegral.HankelLimit
import PricedGrammars.Classical.ContourIntegral.Winding

/-!
# Witnesses: controls, sharpness, and refutations

The statements in this file are computations about the contour-integral library. A
**control** checks that a definition gives the classical value (the unit circle, the straight
segment); a **sharpness** statement shows a bound is attained; a **refutation** concerns a
hypothesis of a named theorem. Some refutations exhibit an instance in which the hypothesis
fails and the conclusion fails with it (for example
`Counterexample.cauchy_fails_without_starConvex`,
`Counterexample.sector_identity_fails_when_center_in_sector`). Others show only that the hypothesis
fails in a degenerate configuration — a point lands on the slit, in the notch or outside a disc
— and do not show the conclusion false: `Counterexample.circleMap_zero_mem_slitRay`,
`Counterexample.circleMap_one_zero_mem_slitRay`, `Counterexample.smallCircle_escapes_of_le`,
`Counterexample.circleMap_notMem_deltaDomain_of_eq`,
`Counterexample.rayPoint_notMem_deltaDomain_of_le`,
`Counterexample.coefficientCircle_meets_notch`,
`Counterexample.smallCircle_enters_coefficientCircle`.

The central computation is

`∫_{|z| = 1} z⁻¹ dz = 2πi ≠ 0`,

and most of the refutations rest on it: `z⁻¹` has **no primitive** on the punctured plane
(`Counterexample.not_isExactOn_inv_compl_zero`), so Cauchy's theorem needs its star-shapedness
hypothesis, and the fundamental theorem needs the primitive to be defined at *every* point of
the path — `Complex.log` is a primitive of `z⁻¹` on the slit plane and its endpoint difference
around the unit circle is `0`, not `2πi`.

## Main results

* Controls: `Counterexample.contourIntegral_circle_inv`, `contourIntegral_circle_id`,
  `windingNumber_circle_zero`, `contourIntegral_segment_one`, `contourIntegral_trans_one`,
  `c1Length_circle_one`.
* Sharpness: `Counterexample.contourIntegral_circle_zpow_neg_one_ne_zero` (the exponent hypothesis
  of
  `Complex.contourIntegral_sub_zpow_loop`), `Counterexample.smallCircle_bound_sharp` (the
  small-circle
  `ML`-bound is attained by `(z − 1)⁻¹`).
* Refutations for Cauchy's theorem and the fundamental theorem:
  `Counterexample.not_isExactOn_inv_compl_zero`, `Counterexample.not_starConvex_compl_zero`,
  `Counterexample.cauchy_fails_without_starConvex`, `Counterexample.ftc_fails_off_slit_plane`.
* Winding-number witnesses: `Counterexample.windingNumber_fails_without_notMem`,
  `Counterexample.windingNumber_trans_circle` (control: winding number `2`),
  `Counterexample.local_constancy_fails_on_the_path`,
  `Counterexample.homotopy_invariance_fails_through_the_center`,
  `Counterexample.unboundedness_needed_for_vanishing`.
* Sector and keyhole witnesses: `Counterexample.annulus_subdivision_control` (the subdivision proof
  gives `2πi` on `|z| = 2` and `|z| = 1`),
  `Counterexample.sector_identity_fails_when_center_in_sector`,
  `Counterexample.sector_width_pi_escapes_halfPlane`, `Counterexample.circleMap_zero_mem_slitRay`.
* Hankel and affine witnesses: `Counterexample.circleMap_one_zero_mem_slitRay`,
  `Counterexample.affine_factor_needed`, `Counterexample.contourIntegral_smallCircle_inv`.
* Hankel-estimate witnesses: `Counterexample.smallCircle_bound_needs_full_sup`,
  `Counterexample.smallCircle_escapes_of_le`, `Counterexample.radial_jump_zero_of_continuous`,
  `Counterexample.jump_zero_but_outer_circle_nonzero`.
* Arc-limit and Δ-domain witnesses: `Counterexample.intervalIntegrable_step_control`,
  `Counterexample.arc_overshoots_of_neg`, `Counterexample.circleMap_notMem_deltaDomain_of_eq`,
  `Counterexample.deltaDomain_strictly_inside_slitDisc`.
* Δ-deformation witnesses: `Counterexample.smallCircle_enters_coefficientCircle` and
  `Counterexample.coefficientCircle_meets_notch` (what fails when `r + ε < 1` or `r < 1` is
  dropped),
  `Counterexample.rayPoint_notMem_deltaDomain_of_le`.
* Cone-lemma witnesses: `Counterexample.not_starConvex_slitDisc_apex` (the star centre may not be
  the
  apex) and `Counterexample.not_starConvex_slitDisc_off_axis` (it may not be off the cone's axis).

## Modeling decisions

* Most witnesses are statements about a specific function (`z⁻¹`, `(z − 1)⁻¹`, a step
  function) on a specific contour (mostly the unit circle), or about a specific point lying in
  or out of a specific set, possibly for a range of parameters. The exceptions are
  `Counterexample.tendsto_boundary_of_continuous` and
  `Counterexample.radial_jump_zero_of_continuous`,
  stated for every continuous (and, for the second, bounded) `g : ℂ → ℂ`.
* The link from a refutation to the hypothesis it concerns is the reading given in its
  docstring; the type states only the failing instance. Several refutations state the values
  only and do not construct the object that violates the hypothesis: for instance
  `Counterexample.homotopy_invariance_fails_through_the_center` gives the two winding numbers but
  not
  the homotopy, and the jump conjunct of `Counterexample.jump_zero_but_outer_circle_nonzero` is the
  difference of the function's values on the real axis, not a statement about one-sided
  limits.
* Two witnesses are stated beside the theorem they concern rather than here: the open-path
  integrality failure in `Winding` (`Complex.contourIntegral_upperSemicircle_inv` with
  `Complex.half_ne_intCast`), and the non-convexity of the Δ-domain, an unnamed `example` in
  `DeltaContour`.

## Scope

* Most refutations are single instances; some are stated for a range of parameters
  (`Counterexample.not_starConvex_compl_zero` for every centre,
  `Counterexample.smallCircle_bound_needs_full_sup`
  for every `ε > 0` and `M < ε⁻¹`, `Counterexample.arc_overshoots_of_neg` for every `R > 0` and
  `δ < 0`, `Counterexample.sector_width_pi_escapes_halfPlane` for every level `r₂ ≥ 0`). Either way
  a
  refutation shows that a hypothesis cannot be dropped in the form stated, not that every
  weakening of it fails, and none characterises when the conclusion holds.
* The refutations listed above that exhibit only the failing hypothesis do not show that the
  conclusion of the theorem concerned fails.
* The controls, and the statements for an arbitrary continuous `g`
  (`Counterexample.tendsto_boundary_of_continuous`,
  `Counterexample.radial_jump_zero_of_continuous`), are not
  refutations: they show no hypothesis to be necessary. The controls confirm particular values
  and are not a substitute for the general theorems they exercise.

## References

* L. V. Ahlfors, *Complex Analysis*, 3rd ed., Chapter 4 §2.

## Tags

witness, counterexample, sharpness, contour integral, winding number

-/

@[expose] public section

open Set MeasureTheory Metric
open scoped Topology

noncomputable section

namespace Counterexample
open Complex

/-! ### The unit circle -/

/-- The unit circle stays away from the origin. -/
theorem circle_ne_zero (t : unitInterval) : Path.circle (0 : ℂ) 1 t ≠ 0 := by
  intro h
  have : ‖Path.circle (0 : ℂ) 1 t‖ = 1 := by
    rw [Path.circle_apply]
    simp
  rw [h] at this
  simp at this

/-- The unit circle stays inside the disc of radius `2`. -/
theorem circle_mem_ball_two (t : unitInterval) : Path.circle (0 : ℂ) 1 t ∈ ball (0 : ℂ) 2 := by
  have : ‖Path.circle (0 : ℂ) 1 t‖ = 1 := by
    rw [Path.circle_apply]
    simp
  simp [mem_ball, dist_eq_norm, this]

/-- **The basic computation.** `∫_{|z| = 1} z⁻¹ dz = 2πi`. -/
theorem contourIntegral_circle_inv :
    contourIntegral (Path.circle (0 : ℂ) 1) (fun z : ℂ ↦ z⁻¹) = 2 * Real.pi * Complex.I := by
  rw [contourIntegral_circle]
  simpa using circleIntegral.integral_sub_center_inv (0 : ℂ) (R := 1) one_ne_zero

/-- Control: `∫_{|z| = 1} z dz = 0`, the case `n = 1` of the power rule. -/
theorem contourIntegral_circle_id :
    contourIntegral (Path.circle (0 : ℂ) 1) (fun z : ℂ ↦ z) = 0 := by
  simpa using contourIntegral_sub_pow_loop 1 (0 : ℂ) (γ := Path.circle (0 : ℂ) 1)
    (Path.isPwC1_circle 0 1)

/-- Control: the winding number of the unit circle about the origin is `1`. -/
theorem windingNumber_circle_zero : windingNumber (Path.circle (0 : ℂ) 1) 0 = 1 :=
  windingNumber_circle (by simp)

/-- Control: reversing the circle negates the integral. -/
theorem contourIntegral_circle_symm_inv :
    contourIntegral (Path.circle (0 : ℂ) 1).symm (fun z : ℂ ↦ z⁻¹)
      = -(2 * Real.pi * Complex.I) := by
  rw [contourIntegral_symm, contourIntegral_circle_inv]

/-- Control: the unit circle has length `2π`. -/
theorem c1Length_circle_one : (Path.circle (0 : ℂ) 1).c1Length = 2 * Real.pi := by
  simp

/-! ### The straight segment and concatenation -/

/-- Control: `∫_{[a,b]} 1 dz = b − a`. -/
theorem contourIntegral_segment_one (a b : ℂ) :
    contourIntegral (Path.segment a b) (fun _ : ℂ ↦ (1 : ℂ)) = b - a := by
  rw [contourIntegral_segment]
  simp

/-- Control: concatenation telescopes, `∫_{[a,b] ∗ [b,c]} 1 dz = c − a`. -/
theorem contourIntegral_trans_one (a b c : ℂ) :
    contourIntegral ((Path.segment a b).trans (Path.segment b c)) (fun _ : ℂ ↦ (1 : ℂ))
      = c - a := by
  have h₁ : ContourIntegrable (Path.segment a b) (fun _ : ℂ ↦ (1 : ℂ)) :=
    ContourIntegrable.of_continuousOn (s := univ) continuousOn_const (Path.isC1_segment a b)
      fun _ ↦ mem_univ _
  have h₂ : ContourIntegrable (Path.segment b c) (fun _ : ℂ ↦ (1 : ℂ)) :=
    ContourIntegrable.of_continuousOn (s := univ) continuousOn_const (Path.isC1_segment b c)
      fun _ ↦ mem_univ _
  rw [contourIntegral_trans h₁ h₂, contourIntegral_segment_one, contourIntegral_segment_one]
  ring

/-! ### Sharpness -/

/-- **Sharpness of `Complex.contourIntegral_sub_zpow_loop`.** The hypothesis `n ≤ -2` cannot
be relaxed to `n ≠ 0`: at `n = -1` the integral around the unit circle is `2πi ≠ 0`. -/
theorem contourIntegral_circle_zpow_neg_one_ne_zero :
    contourIntegral (Path.circle (0 : ℂ) 1) (fun z : ℂ ↦ z ^ (-1 : ℤ)) ≠ 0 := by
  have h : contourIntegral (Path.circle (0 : ℂ) 1) (fun z : ℂ ↦ z ^ (-1 : ℤ))
      = 2 * Real.pi * Complex.I := by
    simpa [zpow_neg_one] using contourIntegral_circle_inv
  rw [h]
  exact two_pi_I_ne_zero

/-! ### Refutations -/

/-- **The punctured plane is star-shaped about no point.** For `p ≠ 0` the segment from `p`
to `−p` runs through the origin; for `p = 0` the centre itself is missing. -/
theorem not_starConvex_compl_zero (p : ℂ) : ¬StarConvex ℝ p {z : ℂ | z ≠ 0} := by
  intro h
  rcases eq_or_ne p 0 with rfl | hp
  · have := h (y := (1 : ℂ)) one_ne_zero (a := 1) (b := 0) zero_le_one le_rfl (by ring)
    simp at this
  · have := h (y := -p) (neg_ne_zero.mpr hp) (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num)
      (by norm_num)
    apply this
    module

/-- **`z⁻¹` has no primitive on the punctured plane.** If it had one, the fundamental theorem
would force `∫_{|z| = 1} z⁻¹ dz = 0`, and that integral is `2πi`.

So it is *not* enough for a function to be holomorphic on an open set — Cauchy's theorem
needs the set to be star-shaped
(or otherwise simply connected), and the punctured plane is not
(`Counterexample.not_starConvex_compl_zero`). -/
theorem not_isExactOn_inv_compl_zero : ¬IsExactOn (fun z : ℂ ↦ z⁻¹) {z : ℂ | z ≠ 0} := by
  intro h
  have hcont : ContinuousOn (fun z : ℂ ↦ z⁻¹) {z : ℂ | z ≠ 0} :=
    ContinuousOn.inv₀ continuousOn_id fun z hz ↦ hz
  have hzero := contourIntegral_eq_zero_of_isExactOn (γ := Path.circle (0 : ℂ) 1) hcont h
    (Path.isPwC1_circle 0 1) circle_ne_zero
  rw [contourIntegral_circle_inv] at hzero
  exact two_pi_I_ne_zero hzero

/-- **Cauchy's theorem fails without star-shapedness.** `z⁻¹` is holomorphic on the open
punctured plane and the unit circle is a closed piecewise `C¹` path inside it, yet the
integral is `2πi ≠ 0`. Dropping `StarConvex` from
`Complex.contourIntegral_eq_zero_of_starConvex` therefore makes it false. -/
theorem cauchy_fails_without_starConvex :
    IsOpen {z : ℂ | z ≠ 0} ∧ DifferentiableOn ℂ (fun z : ℂ ↦ z⁻¹) {z : ℂ | z ≠ 0} ∧
      (Path.circle (0 : ℂ) 1).IsPwC1 ∧ (∀ t, Path.circle (0 : ℂ) 1 t ∈ {z : ℂ | z ≠ 0}) ∧
      contourIntegral (Path.circle (0 : ℂ) 1) (fun z : ℂ ↦ z⁻¹) ≠ 0 := by
  refine ⟨isOpen_compl_singleton, fun z hz ↦ ?_, Path.isPwC1_circle 0 1, circle_ne_zero, ?_⟩
  · have hz' : z ≠ 0 := hz
    exact (differentiableAt_id.inv hz').differentiableWithinAt
  · rw [contourIntegral_circle_inv]
    exact two_pi_I_ne_zero

/-- **The fundamental theorem fails when the path leaves the domain of the primitive.**
`Complex.log` is a primitive of `z⁻¹` on the slit plane, and the unit circle starts and ends
at `1`, so the endpoint difference `log(1) − log(1)` is `0` — but the integral is `2πi`. The
hypothesis "`F` is a primitive at *every* point of the path" in
`Complex.contourIntegral_eq_sub` is therefore not removable. -/
theorem ftc_fails_off_slit_plane :
    Complex.log ((Path.circle (0 : ℂ) 1).extend 1) - Complex.log ((Path.circle (0 : ℂ) 1).extend 0)
        = 0 ∧
      contourIntegral (Path.circle (0 : ℂ) 1) (fun z : ℂ ↦ z⁻¹) ≠ 0 := by
  refine ⟨by rw [Path.extend_zero, Path.extend_one, sub_self], ?_⟩
  rw [contourIntegral_circle_inv]
  exact two_pi_I_ne_zero

/-- **`Complex.windingNumber_eq_zero_of_notMem` needs its hypothesis.** The unit circle lies
in `ball 0 2` and the origin lies in `ball 0 2` too; the winding number is `1`, not `0`. -/
theorem windingNumber_fails_without_notMem :
    (∀ t, Path.circle (0 : ℂ) 1 t ∈ ball (0 : ℂ) 2) ∧ (0 : ℂ) ∈ ball (0 : ℂ) 2 ∧
      windingNumber (Path.circle (0 : ℂ) 1) 0 ≠ 0 := by
  refine ⟨circle_mem_ball_two, by simp, ?_⟩
  rw [windingNumber_circle_zero]
  exact one_ne_zero

/-! ### Winding-number witnesses -/

/-- Control: going twice round the unit circle gives winding number `2`. This exercises both
`Complex.windingNumber_trans` and integrality on a genuinely piecewise `C¹` loop. -/
theorem windingNumber_trans_circle :
    windingNumber ((Path.circle (0 : ℂ) 1).trans (Path.circle (0 : ℂ) 1)) 0 = 2 := by
  rw [windingNumber_trans (Path.isPwC1_circle 0 1) (Path.isPwC1_circle 0 1)
    circle_ne_zero circle_ne_zero, windingNumber_circle_zero]
  norm_num

/-- **Local constancy fails on the path.** Every neighbourhood of the point `1`, which lies
*on* the unit circle, contains two points with different winding numbers. So
`Complex.eventually_windingNumber_eq` needs `c₀ ∉ range γ`. -/
theorem local_constancy_fails_on_the_path (ε : ℝ) (hε : 0 < ε) :
    ∃ c₁ c₂ : ℂ, dist c₁ 1 < ε ∧ dist c₂ 1 < ε ∧
      windingNumber (Path.circle (0 : ℂ) 1) c₁ ≠ windingNumber (Path.circle (0 : ℂ) 1) c₂ := by
  set δ : ℝ := min ε 1 / 2 with hδ
  have hmin : 0 < min ε 1 := lt_min hε one_pos
  have hδpos : 0 < δ := by rw [hδ]; linarith
  have hδε : δ < ε := by
    have h1 : min ε 1 ≤ ε := min_le_left _ _
    rw [hδ]; linarith
  have hδ1 : δ ≤ 1 / 2 := by
    have h1 : min ε 1 ≤ 1 := min_le_right _ _
    rw [hδ]; linarith
  refine ⟨((1 - δ : ℝ) : ℂ), ((1 + δ : ℝ) : ℂ), ?_, ?_, ?_⟩
  · have he : ((1 - δ : ℝ) : ℂ) - 1 = ((-δ : ℝ) : ℂ) := by push_cast; ring
    rw [dist_eq_norm, he, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hδpos]
    exact hδε
  · have he : ((1 + δ : ℝ) : ℂ) - 1 = ((δ : ℝ) : ℂ) := by push_cast; ring
    rw [dist_eq_norm, he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδpos]
    exact hδε
  · have hin : windingNumber (Path.circle (0 : ℂ) 1) ((1 - δ : ℝ) : ℂ) = 1 := by
      refine windingNumber_circle ?_
      rw [mem_ball, dist_eq_norm, sub_zero, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
      linarith
    have hout : windingNumber (Path.circle (0 : ℂ) 1) ((1 + δ : ℝ) : ℂ) = 0 := by
      refine windingNumber_eq_zero_of_notMem (p := (0 : ℂ)) (r := 1 + δ / 2)
        (Path.isPwC1_circle 0 1) (fun t ↦ ?_) ?_
      · have hn : ‖Path.circle (0 : ℂ) 1 t‖ = 1 := by rw [Path.circle_apply]; simp
        rw [mem_ball, dist_eq_norm, sub_zero, hn]
        linarith
      · simp only [mem_ball, dist_eq_norm, sub_zero, not_lt, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (show (0:ℝ) < 1 + δ by linarith)]
        linarith
    rw [hin, hout]
    exact one_ne_zero

/-- **Homotopy invariance needs the homotopy to avoid `c`.** The unit circle and the constant
loop at `1` have winding numbers `1` and `0` about `0`. The affine homotopy joining them sweeps
the closed unit disc and so passes through `0`; that homotopy is not constructed in this
statement, which records the two winding numbers. It illustrates why the hypothesis
`range φ ⊆ s` with `c ∉ s` of `Complex.windingNumber_eq_of_homotopy` is there. -/
theorem homotopy_invariance_fails_through_the_center :
    windingNumber (Path.circle (0 : ℂ) 1) 0 = 1 ∧
      windingNumber (Path.refl ((0 : ℂ) + ((1 : ℝ) : ℂ))) (0 : ℂ) = 0 ∧ (1 : ℂ) ≠ 0 :=
  ⟨windingNumber_circle_zero, windingNumber_refl _ _, one_ne_zero⟩

/-- **Vanishing needs unboundedness.** The open unit disc is preconnected and avoids the unit
circle, but the winding number on it is `1`, not `0`. So the `¬IsBounded U` hypothesis of
`Complex.windingNumber_eq_zero_of_unbounded` is load bearing. -/
theorem unboundedness_needed_for_vanishing :
    IsPreconnected (ball (0 : ℂ) 1) ∧
      (∀ c ∈ ball (0 : ℂ) 1, c ∉ range (Path.circle (0 : ℂ) 1)) ∧
      windingNumber (Path.circle (0 : ℂ) 1) 0 ≠ 0 := by
  refine ⟨(convex_ball (0 : ℂ) 1).isPreconnected, fun c hc hmem ↦ ?_, ?_⟩
  · obtain ⟨t, rfl⟩ := hmem
    have hn : ‖Path.circle (0 : ℂ) 1 t‖ = 1 := by rw [Path.circle_apply]; simp
    rw [mem_ball, dist_eq_norm, sub_zero, hn] at hc
    exact absurd hc (lt_irrefl 1)
  · rw [windingNumber_circle_zero]
    exact one_ne_zero

/-! ### Sector and keyhole witnesses -/

/-- **Control on the subdivision proof.** The subdivision proof of the concentric-circle
deformation (`Complex.contourIntegral_circle_eq_of_annulus'`) gives the classical value: the
integral of `z⁻¹` is the same on `|z| = 2` and on `|z| = 1`, and it is `2πi`. -/
theorem annulus_subdivision_control :
    (∮ z in C((0 : ℂ), 2), z⁻¹) = ∮ z in C((0 : ℂ), 1), z⁻¹ ∧
      (∮ z in C((0 : ℂ), 1), z⁻¹) = 2 * Real.pi * Complex.I := by
  constructor
  · refine contourIntegral_circle_eq_of_annulus' (r₂ := 0) (R₂ := 3) le_rfl one_pos (by norm_num)
      (by norm_num) ?_
    rintro z ⟨hz₁, -⟩
    have hz0 : z ≠ 0 := by
      have h : (0 : ℝ) < ‖z - 0‖ := hz₁
      rw [sub_zero] at h
      exact norm_pos_iff.mp h
    exact (differentiableAt_id.inv hz0).differentiableWithinAt
  · simpa using circleIntegral.integral_sub_center_inv (0 : ℂ) (R := 1) one_ne_zero

/-- **The sector identity fails when the sector reaches the centre.** Take the degenerate
sector of inner radius `0`: its inner "arc" is the constant path at the origin, its two radial
segments are reverses of each other and cancel, and the outer arc contributes
`∮_{|z| = 1} z⁻¹ = 2πi`. So the four-term sum is `2πi ≠ 0`.

The hypothesis of `Complex.sector_identity` that fails is `hmem`: no set `V` can contain the
point `circleMap 0 0 φ = 0` of the closed sector and carry a holomorphic `z⁻¹`. -/
theorem sector_identity_fails_when_center_in_sector :
    contourIntegral (Path.arc (0 : ℂ) 1 0 (2 * Real.pi)) (fun z : ℂ ↦ z⁻¹)
        + contourIntegral (Path.segment (circleMap (0 : ℂ) 1 (2 * Real.pi))
            (circleMap (0 : ℂ) 0 (2 * Real.pi))) (fun z : ℂ ↦ z⁻¹)
        - contourIntegral (Path.arc (0 : ℂ) 0 0 (2 * Real.pi)) (fun z : ℂ ↦ z⁻¹)
        + contourIntegral (Path.segment (circleMap (0 : ℂ) 0 0)
            (circleMap (0 : ℂ) 1 0)) (fun z : ℂ ↦ z⁻¹)
      = 2 * Real.pi * Complex.I ∧ (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
  have hper : ∀ ρ : ℝ, circleMap (0 : ℂ) ρ (2 * Real.pi) = circleMap 0 ρ 0 := by
    intro ρ
    simpa using (periodic_circleMap 0 ρ) 0
  have hseg : contourIntegral (Path.segment (circleMap (0 : ℂ) 1 (2 * Real.pi))
      (circleMap (0 : ℂ) 0 (2 * Real.pi))) (fun z : ℂ ↦ z⁻¹)
      = -contourIntegral (Path.segment (circleMap (0 : ℂ) 0 0)
          (circleMap (0 : ℂ) 1 0)) (fun z : ℂ ↦ z⁻¹) := by
    rw [← Path.cast_segment (hper 1) (hper 0)]
    simp only [contourIntegral]
    rw [curveIntegral_cast, ← Path.segment_symm, curveIntegral_symm]
  have hconst : contourIntegral (Path.arc (0 : ℂ) 0 0 (2 * Real.pi)) (fun z : ℂ ↦ z⁻¹) = 0 := by
    refine contourIntegral_eq_zero_of_const (fun t ↦ ?_) _
    rw [Path.arc_apply]
    simp [circleMap]
  have houter : contourIntegral (Path.arc (0 : ℂ) 1 0 (2 * Real.pi)) (fun z : ℂ ↦ z⁻¹)
      = 2 * Real.pi * Complex.I := by
    rw [contourIntegral_arc_full]
    simpa using circleIntegral.integral_sub_center_inv (0 : ℂ) (R := 1) one_ne_zero
  refine ⟨?_, two_pi_I_ne_zero⟩
  rw [hseg, hconst, houter]
  abel

/-- **A sector of angular width `π` no longer fits in the half-plane at its mid-angle.** The
point at angular distance `π/2` from the mid-angle has inner product `0` with the normal, so it
misses every half-plane at a non-negative level. This is why
`Complex.circleMap_mem_sectorNbhd` needs a sub-sector strictly narrower than `π`, and hence why
the deformation is proved by subdivision rather than in one step. -/
theorem sector_width_pi_escapes_halfPlane {r₂ : ℝ} (hr₂ : 0 ≤ r₂) :
    circleMap (0 : ℂ) 1 (Real.pi / 2) ∉ halfPlane 0 (circleMap 0 1 0) r₂ := by
  intro h
  have hv : r₂ < (circleMap (0 : ℂ) 1 0).re * (circleMap (0 : ℂ) 1 (Real.pi / 2) - 0).re
      + (circleMap (0 : ℂ) 1 0).im * (circleMap (0 : ℂ) 1 (Real.pi / 2) - 0).im := h
  rw [sub_zero, _root_.circleMap_zero_re, _root_.circleMap_zero_im, _root_.circleMap_zero_re,
      _root_.circleMap_zero_im,
    Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two] at hv
  linarith

/-- **The keyhole needs its opening angle `δ` to be positive.** At angle `0` every point of the
contour at radius at least `1` lies on the slit, so the sector would leave the domain and
`Complex.contourIntegral_keyholePath_eq_zero`'s hypothesis `0 < δ` is not removable. -/
theorem circleMap_zero_mem_slitRay {ρ : ℝ} (h : 1 ≤ ρ) : circleMap (0 : ℂ) ρ 0 ∈ slitRay := by
  constructor
  · rw [_root_.circleMap_zero_im, Real.sin_zero, mul_zero]
  · rw [_root_.circleMap_zero_re, Real.cos_zero, mul_one]
    exact h

/-! ### Hankel and affine witnesses -/

/-- **The Hankel contour needs a small circle of positive radius.** At `ε = 0` the "small
circle" collapses onto the singularity `1`, which lies *on* the slit. So the `0 < ε`
hypothesis of `Complex.contourIntegral_hankelPath_eq_zero` is not removable. -/
theorem circleMap_one_zero_mem_slitRay (ψ : ℝ) : circleMap (1 : ℂ) 0 ψ ∈ slitRay := by
  constructor
  · rw [circleMap_im]
    simp
  · rw [circleMap_re]
    simp

/-- **The substitution rule needs its factor `a`.** Along the unit circle, the factored
precomposition `z ↦ 2 • (2z)⁻¹` — which `Complex.contourIntegral_comp_affine` equates with
the integral of `z⁻¹` along the circle pushed forward by `z ↦ 2 z` — integrates to `2πi`, while
the *unfactored* precomposition `z ↦ (2z)⁻¹` integrates to only `πi`. Dropping the `a •` from
`Complex.contourIntegral_comp_affine` would therefore assert `2πi = πi`. -/
theorem affine_factor_needed :
    contourIntegral (Path.circle (0 : ℂ) 1) (fun z : ℂ ↦ (2 * z)⁻¹) = (Real.pi : ℂ) * Complex.I ∧
      contourIntegral (Path.circle (0 : ℂ) 1) (fun z : ℂ ↦ (2 : ℂ) • (2 * z)⁻¹)
        = 2 * (Real.pi : ℂ) * Complex.I := by
  have hfun : (fun z : ℂ ↦ (2 * z)⁻¹) = (2 : ℂ)⁻¹ • fun z : ℂ ↦ z⁻¹ := by
    funext z
    simp [mul_comm]
  have hbase : contourIntegral (Path.circle (0 : ℂ) 1) (fun z : ℂ ↦ (2 * z)⁻¹)
      = (2 : ℂ)⁻¹ * (2 * (Real.pi : ℂ) * Complex.I) := by
    rw [hfun, contourIntegral_smul, contourIntegral_circle_inv, smul_eq_mul]
  refine ⟨by rw [hbase]; ring, ?_⟩
  rw [contourIntegral_fun_smul, hbase]
  ring

/-! ### Hankel-estimate witnesses -/

/-- The value of `∫ (z − 1)⁻¹` around the small circle about the singularity is `2πi`, at every
radius `ε > 0`. -/
theorem contourIntegral_smallCircle_inv {ε : ℝ} (hε : 0 < ε) :
    contourIntegral (Path.circle (1 : ℂ) ε) (fun z : ℂ ↦ (z - 1)⁻¹)
      = 2 * Real.pi * Complex.I := by
  rw [contourIntegral_circle]
  exact circleIntegral.integral_sub_center_inv (1 : ℂ) hε.ne'

/-- **The small-circle bound is sharp.** For `f = (z − 1)⁻¹` the norm on `|z − 1| = ε` is at most
`ε⁻¹`, and the `ML`-bound, `ε⁻¹` times the length of the circle, is *attained* by the norm of the
integral, whose value is `contourIntegral_smallCircle_inv`. Here `0 < ε`. -/
theorem smallCircle_bound_sharp {ε : ℝ} (hε : 0 < ε) :
    (∀ z ∈ range (Path.circle (1 : ℂ) ε), ‖(z - 1)⁻¹‖ ≤ ε⁻¹) ∧
      ‖contourIntegral (Path.circle (1 : ℂ) ε) (fun z : ℂ ↦ (z - 1)⁻¹)‖
        = ε⁻¹ * (Path.circle (1 : ℂ) ε).c1Length := by
  constructor
  · rintro z ⟨t, rfl⟩
    rw [Path.circle_apply, circleMap_sub_center, norm_inv, norm_circleMap_zero,
      abs_of_pos hε]
  · rw [contourIntegral_smallCircle_inv hε, Path.c1Length_circle, abs_of_pos hε]
    have hn : ‖(2 * (Real.pi : ℂ) * Complex.I)‖ = 2 * Real.pi := by
      simp [abs_of_nonneg Real.pi_nonneg]
    rw [hn]
    field_simp

/-- **The `ML`-bound needs the sup over the whole path.** Any `M` below `ε⁻¹` makes the bound false
for `(z − 1)⁻¹` on the circle `|z − 1| = ε`: it would assert `2π ≤ 2πMε < 2π`. Here `0 < ε`. -/
theorem smallCircle_bound_needs_full_sup {ε M : ℝ} (hε : 0 < ε) (hM : M < ε⁻¹) :
    ¬‖contourIntegral (Path.circle (1 : ℂ) ε) (fun z : ℂ ↦ (z - 1)⁻¹)‖
      ≤ M * (Path.circle (1 : ℂ) ε).c1Length := by
  rw [contourIntegral_smallCircle_inv hε, Path.c1Length_circle, abs_of_pos hε]
  have hn : ‖(2 * (Real.pi : ℂ) * Complex.I)‖ = 2 * Real.pi := by
    simp [abs_of_nonneg Real.pi_nonneg]
  rw [hn, not_le]
  have hMε : M * ε < 1 := by
    have h := mul_lt_mul_of_pos_right hM hε
    rwa [inv_mul_cancel₀ hε.ne'] at h
  nlinarith [Real.pi_pos]

/-- **The Hankel contour needs `1 + ε < R`.** Otherwise the small circle about the singularity is
not inside the outer circle: its angle-`0` point already has modulus `1 + ε`. Here `0 ≤ ε`. -/
theorem smallCircle_escapes_of_le {ε R : ℝ} (hε : 0 ≤ ε) (h : R ≤ 1 + ε) :
    circleMap (1 : ℂ) ε 0 ∉ ball (0 : ℂ) R := by
  simp only [mem_ball, dist_eq_norm, sub_zero, not_lt]
  rw [circleMap_angle_zero]
  have he : (1 : ℂ) + (ε : ℂ) = (((1 + ε : ℝ)) : ℂ) := by push_cast; ring
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  exact h

/-- A continuous function has the same boundary value from either side. -/
theorem tendsto_boundary_of_continuous {g : ℂ → ℂ} (hg : Continuous g) (S : Set ℂ) (x : ℝ) :
    Filter.Tendsto g (𝓝[S] ((x : ℝ) : ℂ)) (𝓝 (g ((x : ℝ) : ℂ))) :=
  hg.continuousAt.continuousWithinAt

/-- **Control: a function with no jump contributes nothing.** If `g` is continuous and bounded on
`ℂ`, its upper and lower boundary values on the slit coincide, so the two radial pieces of the
Hankel contour cancel in the limit `δ → 0⁺`, as `Complex.tendsto_radial_jump` predicts. Here `0 < ε`
and `0 < R`. -/
theorem radial_jump_zero_of_continuous {g : ℂ → ℂ} {ε R M : ℝ} (hε : 0 < ε) (hR : 0 < R)
    (hg : Continuous g) (hbound : ∀ z : ℂ, ‖g z‖ ≤ M) :
    Filter.Tendsto
      (fun δ : ℝ ↦ contourIntegral (Path.segment (circleMap 0 R (2 * Real.pi - δ))
          (circleMap 1 ε (2 * Real.pi - δ))) g
        + contourIntegral (Path.segment (circleMap 1 ε δ) (circleMap 0 R δ)) g)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h := tendsto_radial_jump (f := g) (M := M) (fp := fun x : ℝ ↦ g ((x : ℝ) : ℂ))
    (fm := fun x : ℝ ↦ g ((x : ℝ) : ℂ)) hε hR hg.continuousOn (fun z _ ↦ hbound z)
    (fun x ↦ tendsto_boundary_of_continuous hg _ x) hg.continuousOn (fun z _ ↦ hbound z)
    (fun x ↦ tendsto_boundary_of_continuous hg _ x)
  have hz : (∫ x in (1 + ε)..R, g ((x : ℝ) : ℂ))
      - ∫ x in (1 + ε)..R, g ((x : ℝ) : ℂ) = 0 := sub_self _
  rwa [hz] at h

/-- **The jump does not see the residue.** `(z − 1)⁻¹` is holomorphic off `1`, in particular across
the open slit `(1, ∞)`, so its boundary values from above and below are its values on the real axis
and the jump `f⁺ − f⁻` vanishes — yet the outer circle integrates it to `2πi`. So "outer circle =
jump integral" is **false**: the small circle about the singularity carries the whole value. The
statement records the circle integral and the vanishing of the pointwise difference of real-axis
values; the one-sided limits are not part of it. Here the outer circle has radius `R > 1`. -/
theorem jump_zero_but_outer_circle_nonzero {R : ℝ} (hR : 1 < R) :
    contourIntegral (Path.circle (0 : ℂ) R) (fun z : ℂ ↦ (z - 1)⁻¹)
        = 2 * Real.pi * Complex.I ∧
      (∀ x : ℝ, (((x : ℂ) - 1)⁻¹ - ((x : ℂ) - 1)⁻¹ : ℂ) = 0) ∧
      (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
  refine ⟨?_, fun x ↦ sub_self _, two_pi_I_ne_zero⟩
  rw [contourIntegral_circle]
  refine circleIntegral.integral_sub_inv_of_mem_ball ?_
  rw [mem_ball, dist_eq_norm, sub_zero, norm_one]
  exact hR

/-! ### Arc-limit and Δ-domain witnesses -/

/-- **Control on the integrability lemma.** A step function is discontinuous at the
left endpoint, so `ContinuousOn.intervalIntegrable` does not apply to it — but it is bounded
and continuous on the *open* interval, which is all
`Complex.intervalIntegrable_of_bounded_of_continuousOn_Ioo` needs. -/
theorem intervalIntegrable_step_control :
    IntervalIntegrable (fun t : ℝ ↦ if t ≤ 0 then (37 : ℝ) else 1) volume 0 1 := by
  refine intervalIntegrable_of_bounded_of_continuousOn_Ioo (C := 37) zero_le_one ?_ ?_
  · refine ContinuousOn.congr (f := fun _ : ℝ ↦ (1 : ℝ)) continuousOn_const fun t ht ↦ ?_
    simp only [if_neg (not_le.mpr ht.1)]
  · intro t ht
    rcases le_or_gt t 0 with h | h
    · simp only [if_pos h]
      rw [Real.norm_eq_abs]
      norm_num
    · simp only [if_neg (not_le.mpr h)]
      rw [Real.norm_eq_abs]
      norm_num

/-- **The arc limit needs the gap to close from above.** For a negative gap angle the "arc" from `δ`
to `2π − δ` is longer than the whole circle, so it is not an approximation to it. Here `0 < R`. -/
theorem arc_overshoots_of_neg {R δ : ℝ} (hR : 0 < R) (hδ : δ < 0) :
    2 * Real.pi * R < (Path.arc 0 R δ (2 * Real.pi - δ)).c1Length := by
  rw [c1Length_arc, abs_of_nonneg (by linarith [Real.pi_pos] :
    (0:ℝ) ≤ 2 * Real.pi - δ - δ), abs_of_nonneg hR.le]
  nlinarith

/-- **The Δ-contour needs `φ < φ'`: a ray at the notch's own half-angle lies in the notch.** So the
hypothesis `φ < φ'` of `Complex.deltaHankelPath_mem` is not removable. Here `0 < φ < π/2` and
`0 < t`. -/
theorem circleMap_notMem_deltaDomain_of_eq {R₂ φ t : ℝ} (hφ0 : 0 < φ) (hφ2 : φ < Real.pi / 2)
    (ht : 0 < t) : circleMap 1 t φ ∉ deltaDomain R₂ φ := by
  have hφπ : φ < Real.pi := by linarith [Real.pi_pos]
  rw [mem_deltaDomain_iff hφ0 hφπ]
  rintro ⟨-, hcone⟩
  rw [re_circleMap_one_sub, norm_circleMap_one_sub, abs_of_pos ht] at hcone
  linarith

/-- **The notch is a genuine restriction.** A point just inside the notch, at angle `φ/2` from the
singularity, lies in the slit disc but **not** in the Δ-domain — so
`Complex.deltaDomain_subset_slitDisc` is a strict inclusion, and the Δ-domain results are not
consequences of the slit-disc ones. Here `0 < φ < π/2`, `0 < t` and the point has modulus below
`R₂`. -/
theorem deltaDomain_strictly_inside_slitDisc {R₂ φ t : ℝ} (hφ0 : 0 < φ) (hφ2 : φ < Real.pi / 2)
    (ht : 0 < t) (hn : ‖circleMap 1 t (φ / 2)‖ < R₂) :
    circleMap 1 t (φ / 2) ∈ ball (0 : ℂ) R₂ \ slitRay ∧
      circleMap 1 t (φ / 2) ∉ deltaDomain R₂ φ := by
  have hφπ : φ < Real.pi := by linarith [Real.pi_pos]
  have hsin : 0 < Real.sin (φ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  constructor
  · refine ⟨by rwa [mem_ball, dist_eq_norm, sub_zero], ?_⟩
    rintro ⟨him, -⟩
    rw [circleMap_im] at him
    simp only [Complex.one_im, zero_add] at him
    nlinarith [mul_pos ht hsin]
  · rw [mem_deltaDomain_iff hφ0 hφπ]
    rintro ⟨-, hcone⟩
    rw [re_circleMap_one_sub, norm_circleMap_one_sub, abs_of_pos ht] at hcone
    have hmono : Real.cos φ ≤ Real.cos (φ / 2) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]) (by linarith)
    nlinarith

/-- **Dropping `r + ε < 1` lets the two circles cross.** If `r + ε > 1`, the Δ-contour's small
circle about the singularity reaches inside the coefficient circle: the point `1 − ε` has modulus
below `r`. The two circles are those of `Complex.contourIntegral_circle_eq_deltaHankel`. Here
`ε < 1`. -/
theorem smallCircle_enters_coefficientCircle {r ε : ℝ} (hε1 : ε < 1) (hrε : 1 < r + ε) :
    ‖circleMap 1 ε Real.pi‖ < r := by
  have h : circleMap 1 ε Real.pi = ((1 - ε : ℝ) : ℂ) := by
    rw [circleMap, Complex.exp_pi_mul_I]
    push_cast
    ring
  rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  linarith

/-- **Dropping `r < 1` puts the coefficient circle into the notch.** At `r ≥ 1` the point `r` on the
positive real axis is inside the removed cone (at `r = 1` it is the singularity itself), so the
circle `|z| = r` is not contained in the Δ-domain and the deformation has no starting contour. Here
`0 < φ < π/2`. -/
theorem coefficientCircle_meets_notch {R₂ φ r : ℝ} (hφ0 : 0 < φ) (hφ2 : φ < Real.pi / 2)
    (hr : 1 ≤ r) : circleMap 0 r 0 ∉ deltaDomain R₂ φ := by
  have hφπ : φ < Real.pi := by linarith [Real.pi_pos]
  have hcos1 : Real.cos φ < 1 := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl (0 : ℝ))
      (by linarith [Real.pi_pos] : φ ≤ Real.pi) hφ0
    simpa using h
  rw [mem_deltaDomain_iff hφ0 hφπ]
  rintro ⟨-, hcone⟩
  have hre : (circleMap 0 r 0 - 1).re = r - 1 := by
    rw [Complex.sub_re, Complex.one_re, _root_.circleMap_zero_re, Real.cos_zero, mul_one]
  have him : (circleMap 0 r 0 - 1).im = 0 := by
    rw [Complex.sub_im, Complex.one_im, _root_.circleMap_zero_im, Real.sin_zero, mul_zero, sub_zero]
  have hn : ‖circleMap 0 r 0 - 1‖ = r - 1 := by
    have h := sq_norm_eq_re_sq_add_im_sq (circleMap 0 r 0 - 1)
    rw [hre, him] at h
    nlinarith [norm_nonneg (circleMap 0 r 0 - 1)]
  rw [hre, hn] at hcone
  nlinarith

/-- **The Δ-contour needs `φ < φ'` strictly.** For `φ' ≤ φ` every point of the notch's edge ray at
angle `φ'` is *inside* the removed cone, so the Δ-contour's radial segments leave the domain of
holomorphy. This strengthens `Counterexample.circleMap_notMem_deltaDomain_of_eq` from `φ' = φ` to
`φ' ≤ φ`, which is the hypothesis `Complex.contourIntegral_circle_eq_deltaHankel` actually uses.
Here `0 < φ'`, `φ < π/2` and `0 < t`. -/
theorem rayPoint_notMem_deltaDomain_of_le {R₂ φ φ' t : ℝ} (hφ'0 : 0 < φ') (hφ'φ : φ' ≤ φ)
    (hφ2 : φ < Real.pi / 2) (ht : 0 < t) : circleMap 1 t φ' ∉ deltaDomain R₂ φ := by
  have hφ0 : 0 < φ := lt_of_lt_of_le hφ'0 hφ'φ
  have hφπ : φ < Real.pi := by linarith [Real.pi_pos]
  have hmono : Real.cos φ ≤ Real.cos φ' :=
    Real.cos_le_cos_of_nonneg_of_le_pi hφ'0.le (by linarith [Real.pi_pos]) hφ'φ
  rw [mem_deltaDomain_iff hφ0 hφπ]
  rintro ⟨-, hcone⟩
  rw [re_circleMap_one_sub, norm_circleMap_one_sub, abs_of_pos ht] at hcone
  nlinarith

/-- **Dropping `0 < s` fails: the star centre may not be the apex itself.** The apex belongs
to the cone, hence not to `ball c R \ K`, and a star centre of a non-empty set is in the set.
So `Complex.starConvex_ball_diff_coneAt` cannot be run with `s = 0`. -/
theorem not_starConvex_slitDisc_apex :
    ¬ StarConvex ℝ (1 : ℂ) (ball (0 : ℂ) 10 \ slitRay) := by
  intro h
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 10 \ slitRay := by
    refine ⟨by rw [mem_ball, dist_self]; norm_num, ?_⟩
    rintro ⟨-, hre⟩
    rw [Complex.zero_re] at hre
    linarith
  have h1 := h h0 (a := (1:ℝ)) (b := (0:ℝ)) zero_le_one le_rfl (by norm_num)
  rw [show ((1 : ℝ) • (1 : ℂ) + (0 : ℝ) • (0 : ℂ)) = 1 by
    rw [Complex.real_smul, Complex.real_smul]; push_cast; ring] at h1
  exact h1.2 ⟨Complex.one_im, by rw [Complex.one_re]⟩

/-- **The star centre must lie on the cone's axis behind the apex.** From `2i` — in the slit
disc, but off the real axis — the segment to `2 − 2i` runs through the apex `1`, which is on
the slit. So the hypothesis `p = a − s • u` of `Complex.starConvex_ball_diff_coneAt` is not
removable: "some point outside the cone" is not enough. -/
theorem not_starConvex_slitDisc_off_axis :
    ¬ StarConvex ℝ (2 * Complex.I) (ball (0 : ℂ) 10 \ slitRay) := by
  intro h
  have hz : (2 - 2 * Complex.I : ℂ) ∈ ball (0 : ℂ) 10 \ slitRay := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, sub_zero]
      have hsq := sq_norm_eq_re_sq_add_im_sq (2 - 2 * Complex.I : ℂ)
      have hre : (2 - 2 * Complex.I : ℂ).re = 2 := by simp
      have him : (2 - 2 * Complex.I : ℂ).im = -2 := by simp
      rw [hre, him] at hsq
      nlinarith [norm_nonneg (2 - 2 * Complex.I : ℂ)]
    · rintro ⟨him, -⟩
      rw [show (2 - 2 * Complex.I : ℂ).im = -2 by simp] at him
      norm_num at him
  have h1 := h hz (a := (1:ℝ) / 2) (b := (1:ℝ) / 2) (by norm_num) (by norm_num)
    (by norm_num)
  rw [show (((1:ℝ) / 2) • (2 * Complex.I) + ((1:ℝ) / 2) • (2 - 2 * Complex.I : ℂ)) = 1 by
    rw [Complex.real_smul, Complex.real_smul]; push_cast; ring] at h1
  exact h1.2 ⟨Complex.one_im, by rw [Complex.one_re]⟩

end Counterexample
