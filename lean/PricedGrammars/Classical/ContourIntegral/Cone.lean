/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.ContourIntegral.DeltaContour
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import PricedGrammars.Classical.ContourIntegral.DeltaDeform

/-!
# A disc minus a cone is star-shaped

Two domains of this library are shown star-shaped by the same argument: the slit disc of
`PricedGrammars.Classical.ContourIntegral.Hankel` (`Complex.starConvex_slitDisc`) and the
Δ-domain of `PricedGrammars.Classical.ContourIntegral.DeltaDeform`
(`Complex.starConvex_deltaDomain_real`). Both are a ball with a **closed cone** removed,
and in both the star centre lies on the cone's axis behind its apex.

This file states that argument once. `Complex.coneAt a u ψ` is the closed cone with apex `a`,
axis `u` and half-angle `ψ`, written by the `arg`-free inequality `‖z − a‖ cos ψ ≤ ⟪u, z − a⟫`;
`Complex.starConvex_ball_diff_coneAt` is the star-shapedness of `ball c R \ coneAt a u ψ` about
any point `p = a − s • u` with `s > 0` that lies in the ball. The two identifications
`Complex.slitRay_eq_coneAt` and `Complex.deltaDomain_eq_ball_diff_coneAt` express the slit and
the Δ-domain in this form.

The last section checks, on `z⁻¹`, that the integral along a circle about `0` is `2πi`; its
transport to the Δ-contour of `DeltaDeform` is not stated here.

## Main definitions

* `Complex.coneAt a u ψ` — the closed cone with apex `a`, axis `u` and half-angle `ψ`
  (classically convex for `0 ≤ ψ ≤ π/2`; no convexity statement is proved here).

## Main results

* `Complex.starConvex_ball_diff_coneAt` — for `‖u‖ = 1`, `0 ≤ ψ < π/2`, `s > 0`,
  `p = a − s • u` and `p ∈ ball c R`, the set `ball c R \ coneAt a u ψ` is star-shaped about `p`.
* `Complex.slitRay_eq_coneAt` — `slitRay = coneAt 1 1 0`.
* `Complex.deltaDomain_eq_ball_diff_coneAt` — for `0 < φ < π`,
  `deltaDomain R₂ φ = ball 0 R₂ \ coneAt 1 1 φ`.
* `Complex.contourIntegral_circle_inv_of_pos` — for `0 < r`, the circle of radius `r` about `0`
  carries `∫ z⁻¹ dz = 2πi`.

## Modeling decisions

* `coneAt a u ψ = {z | ‖z − a‖ cos ψ ≤ u.re (z − a).re + u.im (z − a).im}`: no `arg`, no `tan`,
  and the apex is a member for every `ψ`. The angular reading (angle at most `ψ` with the axis)
  needs `‖u‖ = 1`; the star-shapedness theorem assumes it and `0 ≤ ψ < π/2`.
* The slit is the half-angle-`0` cone at apex `1` with axis `1`; the Δ-domain's notch is the
  half-angle-`φ` cone at the same apex.
* `inner_le_norm_mul`, `cone_pt_norm_pos` and `cone_norm_sq` are real-arithmetic lemmas for the
  main theorem.

## Scope

* Only the star-shapedness about points on the axis behind the apex is proved; other star
  centres are not treated, and half-angles `ψ ≥ π/2` are excluded.
* The identifications are stated; `Complex.starConvex_slitDisc` and
  `Complex.starConvex_deltaDomain_real` are proved in their own modules and are not re-derived
  from `Complex.starConvex_ball_diff_coneAt` here.
* The residue check is for the one function `z⁻¹`, on circles about `0` only.

## References

* L. V. Ahlfors, *Complex Analysis*, 3rd ed., Chapter 4 §2.

## Tags

star-shaped, convex cone, slit disc, Delta-domain, residue

-/

@[expose] public section

open Set MeasureTheory Metric
open scoped Topology

noncomputable section

namespace Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-! ### The cone -/

/-- The closed cone with apex `a`, unit axis `u` and half-angle `ψ` (defined for every real `ψ`;
classically convex for `0 ≤ ψ ≤ π/2`, which is not proved here): the points `z` whose displacement
`z − a` makes an angle at most `ψ` with `u`, for `0 ≤ ψ ≤ π`. Writing the condition as
`‖z − a‖ cos ψ ≤ ⟪u, z − a⟫` keeps it free of `arg` and of `tan`, and makes the apex itself a member
for every `ψ ≥ 0`. -/
def coneAt (a u : ℂ) (ψ : ℝ) : Set ℂ :=
  {z : ℂ | ‖z - a‖ * Real.cos ψ ≤ u.re * (z - a).re + u.im * (z - a).im}

/-- Cauchy–Schwarz in the form this file uses. -/
theorem inner_le_norm_mul (u x : ℂ) : u.re * x.re + u.im * x.im ≤ ‖u‖ * ‖x‖ := by
  have h1 : u.re * x.re + u.im * x.im = ((starRingEnd ℂ) u * x).re := by
    simp [Complex.mul_re]
  have h2 : ((starRingEnd ℂ) u * x).re ≤ ‖(starRingEnd ℂ) u * x‖ := Complex.re_le_norm _
  rw [norm_mul, Complex.norm_conj] at h2
  rw [h1]
  exact h2

/-- The moving point never reaches the apex. Pure real arithmetic for
`Complex.starConvex_ball_diff_coneAt`. Here `c ≤ 1`, `A` and `B` are nonnegative with `0 < A + B`,
`nw ≥ 0` has square `wre² + wim²`, and `wre < nw·c`; then `(B·wre − A)² + (B·wim)²` is positive. -/
theorem cone_pt_norm_pos {wre wim nw c A B : ℝ} (hc : c ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hAB : 0 < A + B) (hnw : 0 ≤ nw) (hnw2 : nw ^ 2 = wre ^ 2 + wim ^ 2)
    (hw : wre < nw * c) : 0 < (B * wre - A) ^ 2 + (B * wim) ^ 2 := by
  rcases eq_or_lt_of_le hB with hB0 | hB0
  · have hA0 : 0 < A := by rw [← hB0] at hAB; linarith
    rw [← hB0, show (0 * wre - A) ^ 2 + (0 * wim) ^ 2 = A ^ 2 by ring]
    exact pow_pos hA0 2
  · rcases lt_or_ge 0 ((B * wre - A) ^ 2 + (B * wim) ^ 2) with h | h
    · exact h
    · exfalso
      have h1 : (B * wre - A) ^ 2 = 0 :=
        le_antisymm (by nlinarith [sq_nonneg (B * wim)]) (sq_nonneg _)
      have h2 : (B * wim) ^ 2 = 0 :=
        le_antisymm (by nlinarith [sq_nonneg (B * wre - A)]) (sq_nonneg _)
      have h3 : B * wre = A := by
        have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1
        linarith
      have h4 : wim = 0 := by
        have h5 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
        rcases mul_eq_zero.mp h5 with h | h
        · exact absurd h hB0.ne'
        · exact h
      rw [h4] at hnw2
      have h5 : nw = |wre| := by
        rw [← Real.sqrt_sq hnw, hnw2]
        simp [Real.sqrt_sq_eq_abs]
      rcases le_or_gt 0 wre with h6 | h6
      · rw [abs_of_nonneg h6] at h5
        rw [h5] at hw
        nlinarith
      · nlinarith [mul_neg_of_pos_of_neg hB0 h6]

/-- The squared distance from the moving point to the apex, in the axis-adapted coordinates. Pure
real arithmetic, for `Complex.starConvex_ball_diff_coneAt`. Here `ure² + uim² = 1`,
`wre = ure·wre' + uim·wim'`, `wim² = wre'² + wim'² − wre²` and
`N = (−A·ure + B·wre')² + (−A·uim + B·wim')²`; then `N = (B·wre − A)² + (B·wim)²`. -/
theorem cone_norm_sq {ure uim wre' wim' wre wim A B N : ℝ}
    (hu2 : ure ^ 2 + uim ^ 2 = 1) (hwre : wre = ure * wre' + uim * wim')
    (hwim : wim ^ 2 = wre' ^ 2 + wim' ^ 2 - wre ^ 2)
    (hN : N = (-A * ure + B * wre') ^ 2 + (-A * uim + B * wim') ^ 2) :
    N = (B * wre - A) ^ 2 + (B * wim) ^ 2 := by
  subst hwre
  subst hN
  linear_combination A ^ 2 * hu2 - B ^ 2 * hwim

/-- **A ball minus a closed cone of half-angle below `π/2` is star-shaped about any point of the
ball on the cone's axis behind the apex.** Seen from behind along the axis, every segment from the
centre to a point outside the cone stays outside the cone. Here the axis `u` has norm one and
`0 ≤ ψ < π/2`. -/
theorem starConvex_ball_diff_coneAt {c a u p : ℂ} {R ψ s : ℝ} (hu : ‖u‖ = 1) (hψ0 : 0 ≤ ψ)
    (hψ2 : ψ < Real.pi / 2) (hs : 0 < s) (hp : p = a - s • u) (hpc : p ∈ ball c R) :
    StarConvex ℝ p (ball c R \ coneAt a u ψ) := by
  have hcos : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hψ2⟩
  have hcos1 : Real.cos ψ ≤ 1 := Real.cos_le_one ψ
  have hs2 : Real.sin ψ ^ 2 = 1 - Real.cos ψ ^ 2 := by
    have := Real.sin_sq_add_cos_sq ψ
    linarith
  have hu2 : u.re ^ 2 + u.im ^ 2 = 1 := by
    have h := sq_norm_eq_re_sq_add_im_sq u
    rw [hu] at h
    linarith
  intro z hz t₁ t₂ ht₁ ht₂ ht
  refine ⟨convex_ball c R hpc hz.1 ht₁ ht₂ ht, ?_⟩
  intro hcon
  set w : ℂ := z - a with hwdef
  set wre : ℝ := u.re * w.re + u.im * w.im with hwre
  have hcs : |wre| ≤ ‖w‖ := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · have h := inner_le_norm_mul (-u) w
      rw [norm_neg, hu, one_mul] at h
      simp only [Complex.neg_re, Complex.neg_im] at h
      rw [hwre]
      linarith
    · have h := inner_le_norm_mul u w
      rw [hu, one_mul] at h
      rw [hwre]
      exact h
  set wim : ℝ := Real.sqrt (‖w‖ ^ 2 - wre ^ 2) with hwimdef
  have hwim2 : wim ^ 2 = ‖w‖ ^ 2 - wre ^ 2 := by
    refine Real.sq_sqrt ?_
    nlinarith [abs_le.mp hcs, norm_nonneg w, abs_nonneg wre, sq_abs wre]
  set A : ℝ := t₁ * s with hAdef
  have hA0 : 0 ≤ A := mul_nonneg ht₁ hs.le
  have hAB : 0 < A + t₂ := by
    rcases eq_or_lt_of_le ht₂ with h | h
    · have ht1 : t₁ = 1 := by linarith
      rw [hAdef, ht1, one_mul, ← h]
      linarith
    · linarith
  set pt : ℂ := t₁ • p + t₂ • z with hptdef
  have hptre : (pt - a).re = -A * u.re + t₂ * w.re := by
    rw [hptdef, hp, hwdef, hAdef]
    simp only [Complex.sub_re, Complex.add_re, Complex.smul_re, smul_eq_mul]
    linear_combination a.re * ht
  have hptim : (pt - a).im = -A * u.im + t₂ * w.im := by
    rw [hptdef, hp, hwdef, hAdef]
    simp only [Complex.sub_im, Complex.add_im, Complex.smul_im, smul_eq_mul]
    linear_combination a.im * ht
  have hzc : wre < ‖w‖ * Real.cos ψ := not_le.mp hz.2
  have hnpt2 : ‖pt - a‖ ^ 2 = (t₂ * wre - A) ^ 2 + (t₂ * wim) ^ 2 :=
    cone_norm_sq hu2 hwre (by rw [hwim2, sq_norm_eq_re_sq_add_im_sq w])
      (by rw [sq_norm_eq_re_sq_add_im_sq, hptre, hptim])
  have hnpt : 0 < ‖pt - a‖ := by
    have hpos : 0 < (t₂ * wre - A) ^ 2 + (t₂ * wim) ^ 2 :=
      cone_pt_norm_pos hcos1 hA0 ht₂ hAB (norm_nonneg w) (by linarith) hzc
    nlinarith [norm_nonneg (pt - a), hnpt2]
  have hkey : t₂ * wre - A < ‖pt - a‖ * Real.cos ψ :=
    cone_pt_lt hcos hs2 hA0 ht₂ (by rw [hwim2]; ring) hzc hnpt hnpt2
  have hinner : u.re * (pt - a).re + u.im * (pt - a).im = t₂ * wre - A := by
    rw [hptre, hptim, hwre]
    linear_combination (-A) * hu2
  have hcon' : ‖pt - a‖ * Real.cos ψ ≤ u.re * (pt - a).re + u.im * (pt - a).im := hcon
  rw [hinner] at hcon'
  linarith

/-! ### The two special cases -/

/-- **The slit is the degenerate cone of half-angle `0`**, with apex `1` and axis `1`. -/
theorem slitRay_eq_coneAt : slitRay = coneAt 1 1 0 := by
  ext z
  constructor
  · rintro ⟨him, hre⟩
    have h1 : (z - 1).im = 0 := by rw [Complex.sub_im, Complex.one_im, him, sub_zero]
    have h2 : (z - 1).re = z.re - 1 := by rw [Complex.sub_re, Complex.one_re]
    have h3 : ‖z - 1‖ = z.re - 1 := by
      have h := sq_norm_eq_re_sq_add_im_sq (z - 1)
      rw [h1, h2] at h
      nlinarith [norm_nonneg (z - 1)]
    change ‖z - 1‖ * Real.cos 0 ≤ (1 : ℂ).re * (z - 1).re + (1 : ℂ).im * (z - 1).im
    rw [Real.cos_zero, Complex.one_re, Complex.one_im, h1, h2, h3]
    ring_nf
    linarith
  · intro h
    have h' : ‖z - 1‖ * Real.cos 0 ≤ (1 : ℂ).re * (z - 1).re + (1 : ℂ).im * (z - 1).im := h
    rw [Real.cos_zero, Complex.one_re, Complex.one_im, mul_one, one_mul, zero_mul,
      add_zero] at h'
    have hle : (z - 1).re ≤ ‖z - 1‖ := Complex.re_le_norm _
    have heq : (z - 1).re = ‖z - 1‖ := le_antisymm hle h'
    have hsq := sq_norm_eq_re_sq_add_im_sq (z - 1)
    rw [← heq] at hsq
    have him : (z - 1).im = 0 := by nlinarith [sq_nonneg (z - 1).im]
    refine ⟨?_, ?_⟩
    · rw [Complex.sub_im, Complex.one_im, sub_zero] at him
      exact him
    · have h2 : (z - 1).re = z.re - 1 := by rw [Complex.sub_re, Complex.one_re]
      rw [h2] at heq
      nlinarith [norm_nonneg (z - 1)]

/-- **The Δ-domain is a disc minus the notch's cone.** Here `0 < φ < π`; the disc has centre `0` and
radius `R₂`, and the cone has apex `1`, axis `1` and half-angle `φ`. -/
theorem deltaDomain_eq_ball_diff_coneAt {R₂ φ : ℝ} (hφ0 : 0 < φ) (hφπ : φ < Real.pi) :
    deltaDomain R₂ φ = ball (0 : ℂ) R₂ \ coneAt 1 1 φ := by
  ext z
  rw [mem_deltaDomain_iff hφ0 hφπ, mem_sdiff, mem_ball, dist_eq_norm, sub_zero]
  constructor
  · rintro ⟨hn, hc⟩
    refine ⟨hn, ?_⟩
    intro hcon
    have h : ‖z - 1‖ * Real.cos φ ≤ (1 : ℂ).re * (z - 1).re + (1 : ℂ).im * (z - 1).im := hcon
    rw [Complex.one_re, Complex.one_im, one_mul, zero_mul, add_zero] at h
    linarith
  · rintro ⟨hn, hc⟩
    refine ⟨hn, ?_⟩
    by_contra hcon
    refine hc ?_
    change ‖z - 1‖ * Real.cos φ ≤ (1 : ℂ).re * (z - 1).re + (1 : ℂ).im * (z - 1).im
    rw [Complex.one_re, Complex.one_im, one_mul, zero_mul, add_zero]
    linarith [not_lt.mp hcon]

/-! ### The residue control -/

/-- The integral of `z⁻¹` along the circle of radius `r > 0` about the origin is `2πi`. -/
theorem contourIntegral_circle_inv_of_pos {r : ℝ} (hr : 0 < r) :
    contourIntegral (Path.circle 0 r) (fun z : ℂ ↦ z⁻¹) = 2 * Real.pi * Complex.I := by
  rw [contourIntegral_circle]
  simpa using
    circleIntegral.integral_sub_inv_of_mem_ball (c := (0 : ℂ)) (w := 0) (R := r)
      (Metric.mem_ball_self hr)

end Complex
