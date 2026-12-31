/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.ContourIntegral.Keyhole
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.ContourIntegral.Cauchy

/-!
# The Hankel contour

`Keyhole` deforms across a slit **annulus**, whose inner boundary is an arc about the
centre. The classical Hankel contour of singularity analysis instead runs the small circle
about the **singularity** `1`: an outer arc of radius `R` from angle `δ` to `2π − δ`, a radial
segment down to the small circle `|z − 1| = ε`, that circle traversed clockwise from angle
`2π − δ'` back to `δ'`, and a segment back out. This file proves that, for `0 < ε`,
`1 + ε < R < R₂` and gap angles `δ, δ' ∈ (0, π)`, a function holomorphic on the slit disc
`ball 0 R₂ ∖ [1, ∞)` integrates to zero around this contour.

## Main definitions

* `Complex.hankelPath R ε δ δ'` — the Hankel contour.

## Main results

* `Complex.starConvex_slitDisc` — for every `R₂`, the slit disc `ball 0 R₂ ∖ [1, ∞)` is
  star-shaped about the origin.
* `Complex.hankelPath_mem` — for `0 < R < R₂`, `0 < ε`, `1 + ε < R` and `δ, δ' ∈ (0, π)`,
  every point of the Hankel contour lies in the slit disc.
* `Complex.contourIntegral_hankelPath_eq_zero` — under the same hypotheses on the parameters,
  the Hankel contour integrates to zero every `f` holomorphic on the slit disc (values in a
  complete normed `ℂ`-space).
* `Complex.contourIntegral_hankelPath` — the same contour integral unwound into its four pieces,
  under the same hypotheses on the parameters and for `f` only continuous on the slit disc; the
  clockwise small circle carries a minus sign.

## Modeling decisions

* The slit is `Complex.slitRay = {z : z.im = 0 ∧ 1 ≤ z.re}` (defined in `Keyhole`), the
  ray `[1, ∞)`; the domain is the slit disc `ball 0 R₂ ∖ slitRay`, with the singularity placed
  at `1`. The Hankel contour at a general centre and direction is obtained by affine transport
  in `HankelEstimate` (`Complex.hankelPathFrom`).
* Star-shapedness, not subdivision. A slit *annulus* is not star-shaped about any point (a
  classical remark, not proved in this library), which is why `Keyhole` subdivides into
  sectors. The slit **disc** is star-shaped about `0` (`Complex.starConvex_slitDisc`): for
  `z` in it the segment `[0, z]` meets the positive real axis only at points of modulus `< 1`.
  So `Complex.contourIntegral_eq_zero_of_starConvex` applies directly, and the content of this
  file is the geometry — that each of the four pieces of the contour stays in the slit disc.
  The two radial segments join points whose imaginary parts have the same sign, and such a
  segment never meets the real axis (`Complex.segment_subset_slitDisc`).
* A cast-free chain. The four pieces are indexed by the formulas for their endpoints
  (`circleMap 0 R θ` for the outer arc, `circleMap 1 ε ψ` for the inner one), so consecutive
  endpoints agree syntactically and the `Path.trans` chain needs no `Path.cast`. The clockwise
  inner circle is `(Path.arc 1 ε δ' (2π − δ')).symm`, which makes the sign in
  `Complex.contourIntegral_hankelPath` explicit.
* The gap angle `δ` of the outer arc and the gap angle `δ'` of the small circle are independent
  parameters.

## Scope

* The function is holomorphic on the whole slit disc, so its only possible singularities lie
  on the ray `[1, ∞)` or outside the disc. A function with a pole inside the disc off the slit
  (for instance at the origin) is not covered by `Complex.contourIntegral_hankelPath_eq_zero`.
* The membership theorems for the whole contour and its four pieces (`Complex.hankelPath_mem`,
  `Complex.hankelPath_pieces_mem`) carry `0 < ε`, `1 + ε < R < R₂` and `δ, δ' ∈ (0, π)`; the
  degenerate cases are not covered. `ContourIntegralWitness` records two geometric facts about them:
  at `ε = 0` the small circle collapses to the point `1`, which is on the slit
  (`Counterexample.circleMap_one_zero_mem_slitRay`), and at `R ≤ 1 + ε` the point `1 + ε` (the small
  circle's point at angle `0`) lies outside the open disc of radius `R`
  (`Counterexample.smallCircle_escapes_of_le`). Neither is a counterexample to the theorem; the
  second point is not even on `hankelPath`, whose small circle runs over the angles in
  `[δ', 2π − δ']` only.
* Only the vanishing at fixed positive gap angles is proved here. No bound on the pieces and no
  limit `δ → 0` appear in this file; those are in `HankelEstimate` and `HankelLimit`.
* The singularity is at `1` and the slit lies along the positive real axis; other positions are
  reached only through the affine transport of `HankelEstimate`.

## References

* P. Flajolet and A. Odlyzko, *Singularity analysis of generating functions* (1990), §3.
* P. Flajolet and R. Sedgewick, *Analytic Combinatorics* (2009), Chapter VI.

## Tags

Hankel contour, slit disc, contour integral, singularity analysis

-/

@[expose] public section

open Set MeasureTheory Metric
open scoped Topology

noncomputable section

namespace Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-! ### The slit disc -/

/-- The real part of a point of a circle. -/
theorem circleMap_re (c : ℂ) (ρ φ : ℝ) : (circleMap c ρ φ).re = c.re + ρ * Real.cos φ := by
  simp [circleMap, Complex.add_re, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

/-- The imaginary part of a point of a circle. -/
theorem circleMap_im (c : ℂ) (ρ φ : ℝ) : (circleMap c ρ φ).im = c.im + ρ * Real.sin φ := by
  simp [circleMap, Complex.add_im, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

/-- The slit is closed. -/
theorem isClosed_slitRay : IsClosed slitRay := by
  have h : slitRay = {z : ℂ | z.im = 0} ∩ {z : ℂ | 1 ≤ z.re} := rfl
  rw [h]
  exact (isClosed_eq Complex.continuous_im continuous_const).inter
    (isClosed_le continuous_const Complex.continuous_re)

/-- The slit disc `ball 0 R₂ ∖ [1, ∞)` is open. -/
theorem isOpen_slitDisc (R₂ : ℝ) : IsOpen (ball (0 : ℂ) R₂ \ slitRay) :=
  isOpen_ball.sdiff isClosed_slitRay

/-- **The slit disc is star-shaped about the origin.** For `z` in it, every point `t z` of the
segment `[0, z]` has either a nonzero imaginary part or a real part below `1`. -/
theorem starConvex_slitDisc (R₂ : ℝ) : StarConvex ℝ 0 (ball (0 : ℂ) R₂ \ slitRay) := by
  rintro y ⟨hy₁, hy₂⟩ a b ha hb hab
  have hval : a • (0 : ℂ) + b • y = (b : ℂ) * y := by
    simp [Complex.real_smul]
  rw [hval]
  constructor
  · rw [mem_ball, dist_eq_norm, sub_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hb]
    rw [mem_ball, dist_eq_norm, sub_zero] at hy₁
    nlinarith [norm_nonneg y, hy₁]
  · rintro ⟨him, hre⟩
    rw [Complex.mul_im] at him
    rw [Complex.mul_re] at hre
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero] at him hre
    rcases mul_eq_zero.mp him with hb0 | hyim
    · rw [hb0] at hre
      simp at hre
      linarith
    · refine hy₂ ⟨hyim, ?_⟩
      have hb1 : b ≤ 1 := by linarith
      have hyre : 0 < y.re := by nlinarith
      nlinarith

/-! ### The Hankel contour -/

/-- **The Hankel contour**: the outer arc of radius `R` from angle `δ` to `2π − δ`, a radial
segment down to the circle `|z − 1| = ε`, that circle traversed clockwise from `2π − δ'` to
`δ'`, and a segment back out. -/
def hankelPath (R ε δ δ' : ℝ) : Path (circleMap 0 R δ) (circleMap 0 R δ) :=
  ((Path.arc 0 R δ (2 * Real.pi - δ)).trans
      (Path.segment (circleMap 0 R (2 * Real.pi - δ)) (circleMap 1 ε (2 * Real.pi - δ')))).trans
    ((Path.arc 1 ε δ' (2 * Real.pi - δ')).symm.trans
      (Path.segment (circleMap 1 ε δ') (circleMap 0 R δ)))

/-- The Hankel contour is a closed piecewise `C¹` path. -/
theorem isPwC1_hankelPath (R ε δ δ' : ℝ) : (hankelPath R ε δ δ').IsPwC1 :=
  ((Path.isPwC1_arc 0 R δ (2 * Real.pi - δ)).trans (Path.isPwC1_segment _ _)).trans
    (((Path.isC1_arc 1 ε δ' (2 * Real.pi - δ')).symm).isPwC1.trans (Path.isPwC1_segment _ _))

/-- A segment between two points of the disc whose imaginary parts have the same sign stays in
the slit disc: it never meets the real axis. -/
theorem segment_subset_slitDisc {R₂ : ℝ} {x y : ℂ} (hx : x ∈ ball (0 : ℂ) R₂)
    (hy : y ∈ ball (0 : ℂ) R₂) (hs : (x.im < 0 ∧ y.im < 0) ∨ (0 < x.im ∧ 0 < y.im)) :
    segment ℝ x y ⊆ ball (0 : ℂ) R₂ \ slitRay := by
  rintro z ⟨u, v, hu, hv, huv, rfl⟩
  refine ⟨(convex_ball (0 : ℂ) R₂) hx hy hu hv huv, ?_⟩
  rintro ⟨him, -⟩
  have himz : (u • x + v • y).im = u * x.im + v * y.im := by
    simp [Complex.add_im]
  rw [himz] at him
  rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h3 : u * x.im ≤ 0 := by nlinarith
    have h4 : v * y.im ≤ 0 := by nlinarith
    have h5 : u = 0 := by
      rcases mul_eq_zero.mp (le_antisymm h3 (by linarith)) with h | h
      · exact h
      · exact absurd h h1.ne
    have h6 : v = 0 := by
      rcases mul_eq_zero.mp (le_antisymm h4 (by linarith)) with h | h
      · exact h
      · exact absurd h h2.ne
    rw [h5, h6] at huv
    norm_num at huv
  · have h3 : 0 ≤ u * x.im := by nlinarith
    have h4 : 0 ≤ v * y.im := by nlinarith
    have h5 : u = 0 := by
      rcases mul_eq_zero.mp (le_antisymm (by linarith) h3) with h | h
      · exact h
      · exact absurd h h1.ne'
    have h6 : v = 0 := by
      rcases mul_eq_zero.mp (le_antisymm (by linarith) h4) with h | h
      · exact h
      · exact absurd h h2.ne'
    rw [h5, h6] at huv
    norm_num at huv

/-- Points of the small circle about `1`, at angles bounded away from `0` and `2π`, lie in the slit
disc: the only such angle with zero sine is `π`, and there the real part is `1 − ε < 1`. Here
`0 < ε`, `1 + ε < R₂` and the angle `ψ` satisfies `0 < δ' ≤ ψ ≤ 2π − δ'`. -/
theorem circleMap_one_mem_slitDisc {R₂ ε ψ δ' : ℝ} (hε : 0 < ε) (hεR : 1 + ε < R₂)
    (hδ' : 0 < δ') (h₁ : δ' ≤ ψ) (h₂ : ψ ≤ 2 * Real.pi - δ') :
    circleMap 1 ε ψ ∈ ball (0 : ℂ) R₂ \ slitRay := by
  constructor
  · rw [mem_ball, dist_eq_norm, sub_zero]
    have hc : (1 : ℂ) + circleMap 0 ε ψ = circleMap 1 ε ψ := by simp [circleMap]
    have hb : ‖circleMap 1 ε ψ‖ ≤ 1 + ε := by
      have h1 := norm_add_le (1 : ℂ) (circleMap 0 ε ψ)
      rw [hc, norm_one, norm_circleMap_zero, abs_of_pos hε] at h1
      exact h1
    linarith
  · rintro ⟨him, hre⟩
    rw [circleMap_im] at him
    simp only [Complex.one_im, zero_add] at him
    have hsin : Real.sin ψ = 0 := by
      rcases mul_eq_zero.mp him with h | h
      · exact absurd h hε.ne'
      · exact h
    have hshift : Real.sin (ψ - Real.pi) = 0 := by rw [Real.sin_sub_pi, hsin, neg_zero]
    have hψπ : ψ - Real.pi = 0 :=
      (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).mp hshift
    have hψ : ψ = Real.pi := by linarith
    rw [circleMap_re, hψ, Real.cos_pi] at hre
    simp only [Complex.one_re] at hre
    linarith

/-- The four pieces of the Hankel contour all lie in the slit disc. Here `0 < ε`, `1 + ε < R < R₂`
and `δ, δ' ∈ (0, π)`. -/
theorem hankelPath_pieces_mem {R₂ R ε δ δ' : ℝ} (hR : 0 < R) (hRR₂ : R < R₂) (hε : 0 < ε)
    (hε1 : 1 + ε < R) (hδ : 0 < δ) (hδπ : δ < Real.pi) (hδ' : 0 < δ') (hδ'π : δ' < Real.pi) :
    (∀ t, Path.arc 0 R δ (2 * Real.pi - δ) t ∈ ball (0 : ℂ) R₂ \ slitRay) ∧
      (∀ t, Path.segment (circleMap 0 R (2 * Real.pi - δ))
        (circleMap 1 ε (2 * Real.pi - δ')) t ∈ ball (0 : ℂ) R₂ \ slitRay) ∧
      (∀ t, Path.arc 1 ε δ' (2 * Real.pi - δ') t ∈ ball (0 : ℂ) R₂ \ slitRay) ∧
      (∀ t, Path.segment (circleMap 1 ε δ') (circleMap 0 R δ) t
        ∈ ball (0 : ℂ) R₂ \ slitRay) := by
  have hδle : δ ≤ 2 * Real.pi - δ := by linarith
  have hδ'le : δ' ≤ 2 * Real.pi - δ' := by linarith
  have hA : ∀ t, Path.arc 0 R δ (2 * Real.pi - δ) t ∈ ball (0 : ℂ) R₂ \ slitRay := by
    intro t
    obtain ⟨φ, hφ, hz⟩ := Path.range_arc_subset 0 R hδle (mem_range_self t)
    rw [← hz]
    obtain ⟨⟨-, hb⟩, hs⟩ := circleMap_mem_slitAnnulus (r₂ := 0) le_rfl hR hRR₂ hδ hφ.1 hφ.2
    exact ⟨hb, hs⟩
  have hC : ∀ t, Path.arc 1 ε δ' (2 * Real.pi - δ') t ∈ ball (0 : ℂ) R₂ \ slitRay := by
    intro t
    obtain ⟨ψ, hψ, hz⟩ := Path.range_arc_subset 1 ε hδ'le (mem_range_self t)
    rw [← hz]
    exact circleMap_one_mem_slitDisc hε (by linarith) hδ' hψ.1 hψ.2
  have hlow₁ : (circleMap 0 R (2 * Real.pi - δ)).im < 0 := by
    rw [circleMap_im, Real.sin_sub, Real.sin_two_pi, Real.cos_two_pi]
    simp only [Complex.zero_im, zero_add, zero_mul, one_mul, zero_sub]
    nlinarith [Real.sin_pos_of_pos_of_lt_pi hδ hδπ]
  have hlow₂ : (circleMap 1 ε (2 * Real.pi - δ')).im < 0 := by
    rw [circleMap_im, Real.sin_sub, Real.sin_two_pi, Real.cos_two_pi]
    simp only [Complex.one_im, zero_add, zero_mul, one_mul, zero_sub]
    nlinarith [Real.sin_pos_of_pos_of_lt_pi hδ' hδ'π]
  have hup₁ : 0 < (circleMap 1 ε δ').im := by
    rw [circleMap_im]
    simp only [Complex.one_im, zero_add]
    exact mul_pos hε (Real.sin_pos_of_pos_of_lt_pi hδ' hδ'π)
  have hup₂ : 0 < (circleMap 0 R δ).im := by
    rw [circleMap_im]
    simp only [Complex.zero_im, zero_add]
    exact mul_pos hR (Real.sin_pos_of_pos_of_lt_pi hδ hδπ)
  have hballR : ∀ φ : ℝ, circleMap 0 R φ ∈ ball (0 : ℂ) R₂ := by
    intro φ
    rw [mem_ball, dist_eq_norm, sub_zero, norm_circleMap_zero, abs_of_pos hR]
    exact hRR₂
  have hballε : ∀ ψ : ℝ, circleMap 1 ε ψ ∈ ball (0 : ℂ) R₂ := by
    intro ψ
    rw [mem_ball, dist_eq_norm, sub_zero]
    have hc : (1 : ℂ) + circleMap 0 ε ψ = circleMap 1 ε ψ := by simp [circleMap]
    have hb : ‖circleMap 1 ε ψ‖ ≤ 1 + ε := by
      have h1 := norm_add_le (1 : ℂ) (circleMap 0 ε ψ)
      rw [hc, norm_one, norm_circleMap_zero, abs_of_pos hε] at h1
      exact h1
    linarith
  refine ⟨hA, ?_, hC, ?_⟩
  · intro t
    refine segment_subset_slitDisc (hballR _) (hballε _) (Or.inl ⟨hlow₁, hlow₂⟩) ?_
    rw [← Path.range_segment]
    exact mem_range_self t
  · intro t
    refine segment_subset_slitDisc (hballε _) (hballR _) (Or.inr ⟨hup₁, hup₂⟩) ?_
    rw [← Path.range_segment]
    exact mem_range_self t

/-- Every point of the Hankel contour lies in the slit disc. Here `0 < ε`, `1 + ε < R < R₂` and
`δ, δ' ∈ (0, π)`. -/
theorem hankelPath_mem {R₂ R ε δ δ' : ℝ} (hR : 0 < R) (hRR₂ : R < R₂) (hε : 0 < ε)
    (hε1 : 1 + ε < R) (hδ : 0 < δ) (hδπ : δ < Real.pi) (hδ' : 0 < δ') (hδ'π : δ' < Real.pi) :
    ∀ t, hankelPath R ε δ δ' t ∈ ball (0 : ℂ) R₂ \ slitRay := by
  obtain ⟨hA, hB, hC, hD⟩ :=
    hankelPath_pieces_mem (R₂ := R₂) hR hRR₂ hε hε1 hδ hδπ hδ' hδ'π
  intro t
  have hmemr : hankelPath R ε δ δ' t ∈
      (range (Path.arc 0 R δ (2 * Real.pi - δ)) ∪
        range (Path.segment (circleMap 0 R (2 * Real.pi - δ))
          (circleMap 1 ε (2 * Real.pi - δ')))) ∪
      (range (Path.arc 1 ε δ' (2 * Real.pi - δ')).symm ∪
        range (Path.segment (circleMap 1 ε δ') (circleMap 0 R δ))) := by
    rw [← Path.trans_range, ← Path.trans_range, ← Path.trans_range]
    exact mem_range_self t
  rcases hmemr with (⟨s, hs⟩ | ⟨s, hs⟩) | (⟨s, hs⟩ | ⟨s, hs⟩)
  · rw [← hs]; exact hA s
  · rw [← hs]; exact hB s
  · rw [← hs]
    have hm : (Path.arc 1 ε δ' (2 * Real.pi - δ')).symm s
        ∈ range (Path.arc 1 ε δ' (2 * Real.pi - δ')).symm := mem_range_self s
    rw [Path.symm_range] at hm
    obtain ⟨s', hs'⟩ := hm
    rw [← hs']
    exact hC s'
  · rw [← hs]; exact hD s

/-- **The Hankel deformation.** If `f` is holomorphic on the slit disc `ball 0 R₂ ∖ [1, ∞)` — no
inner disc removed, the only singularity being on the slit — then its integral around the Hankel
contour vanishes. Here `0 < ε`, `1 + ε < R < R₂` and `δ, δ' ∈ (0, π)`. -/
theorem contourIntegral_hankelPath_eq_zero {R₂ R ε δ δ' : ℝ} {f : ℂ → E} (hR : 0 < R)
    (hRR₂ : R < R₂) (hε : 0 < ε) (hε1 : 1 + ε < R) (hδ : 0 < δ) (hδπ : δ < Real.pi)
    (hδ' : 0 < δ') (hδ'π : δ' < Real.pi)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) R₂ \ slitRay)) :
    contourIntegral (hankelPath R ε δ δ') f = 0 :=
  contourIntegral_eq_zero_of_starConvex (starConvex_slitDisc R₂) (isOpen_slitDisc R₂) hf
    (isPwC1_hankelPath R ε δ δ') (hankelPath_mem hR hRR₂ hε hε1 hδ hδπ hδ' hδ'π)

omit [CompleteSpace E] in
/-- **The Hankel contour, unwound.** For `f` continuous on the slit disc, the four pieces, with the
clockwise small circle carrying a minus sign. Together with
`Complex.contourIntegral_hankelPath_eq_zero` this says that the outer arc equals the small circle
about the singularity, corrected by the two radial segments — the identity used in a Δ-domain
transfer. -/
theorem contourIntegral_hankelPath {R₂ R ε δ δ' : ℝ} {f : ℂ → E} (hR : 0 < R)
    (hRR₂ : R < R₂) (hε : 0 < ε) (hε1 : 1 + ε < R) (hδ : 0 < δ) (hδπ : δ < Real.pi)
    (hδ' : 0 < δ') (hδ'π : δ' < Real.pi)
    (hf : ContinuousOn f (ball (0 : ℂ) R₂ \ slitRay)) :
    contourIntegral (hankelPath R ε δ δ') f
      = contourIntegral (Path.arc 0 R δ (2 * Real.pi - δ)) f
        + contourIntegral (Path.segment (circleMap 0 R (2 * Real.pi - δ))
            (circleMap 1 ε (2 * Real.pi - δ'))) f
        - contourIntegral (Path.arc 1 ε δ' (2 * Real.pi - δ')) f
        + contourIntegral (Path.segment (circleMap 1 ε δ') (circleMap 0 R δ)) f := by
  obtain ⟨hA, hB, hC, hD⟩ :=
    hankelPath_pieces_mem (R₂ := R₂) hR hRR₂ hε hε1 hδ hδπ hδ' hδ'π
  have hiA : ContourIntegrable (Path.arc 0 R δ (2 * Real.pi - δ)) f :=
    ContourIntegrable.of_isPwC1 hf (Path.isPwC1_arc _ _ _ _) hA
  have hiB : ContourIntegrable (Path.segment (circleMap 0 R (2 * Real.pi - δ))
      (circleMap 1 ε (2 * Real.pi - δ'))) f :=
    ContourIntegrable.of_isPwC1 hf (Path.isPwC1_segment _ _) hB
  have hiC : ContourIntegrable (Path.arc 1 ε δ' (2 * Real.pi - δ')) f :=
    ContourIntegrable.of_isPwC1 hf (Path.isPwC1_arc _ _ _ _) hC
  have hiD : ContourIntegrable (Path.segment (circleMap 1 ε δ') (circleMap 0 R δ)) f :=
    ContourIntegrable.of_isPwC1 hf (Path.isPwC1_segment _ _) hD
  rw [hankelPath, contourIntegral_trans (hiA.trans hiB) (hiC.symm.trans hiD),
    contourIntegral_trans hiA hiB, contourIntegral_trans hiC.symm hiD, contourIntegral_symm]
  abel

end Complex
