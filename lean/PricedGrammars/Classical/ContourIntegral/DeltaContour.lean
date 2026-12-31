/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.ContourIntegral.Hankel
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.ContourIntegral.Cauchy

/-!
# The Δ-domain and its Hankel contour

A **Δ-domain** is a disc with a *notch* removed at the singularity `1`: a closed wedge of
half-angle `φ` about the ray `[1, ∞)`. It is the domain on which Flajolet–Odlyzko singularity
analysis takes place. For `0 < φ < π/2` it is contained in the slit disc of the same radius
(`Complex.deltaDomain_subset_slitDisc`); the slit is the degenerate notch `φ = 0`.

This file defines the Δ-domain, proves it open and star-shaped about `0`, hence Cauchy's theorem
on it, and builds the Δ-contour: the Hankel contour of
`PricedGrammars.Classical.ContourIntegral.Hankel` whose radial pieces run along the
notch edges `1 + t e^{±iφ'}`, and proves that it lies in the Δ-domain.

## Main definitions

* `Complex.deltaDomain R₂ φ` — `{z : ‖z‖ < R₂, z ≠ 1, φ < |arg (z − 1)|}`.
* `Complex.deltaRadius R φ'` — the radius `t₊` at which the ray `1 + t e^{iφ'}` meets
  `|z| = R`; `Complex.deltaAngle R φ'` — the argument of that intersection point.
* `Complex.deltaHankelPath R ε φ'` — the Δ-contour: outer arc of radius `R`, notch edge in,
  small circle of radius `ε` about `1` traversed backwards, notch edge out.

## Main results

* `Complex.mem_deltaDomain_iff` — for `0 < φ < π`, membership is
  `‖z‖ < R₂ ∧ (z − 1).re < ‖z − 1‖ · cos φ`.
* `Complex.isOpen_deltaDomain` (for `0 < φ < π`), `Complex.deltaDomain_subset_slitDisc`
  (for `0 < φ < π/2`).
* `Complex.starConvex_deltaDomain` — for `0 < φ < π/2`, the Δ-domain is star-shaped about `0`.
* `Complex.contourIntegral_eq_zero_of_deltaDomain` — Cauchy's theorem on a Δ-domain, for
  `0 < φ < π/2`, `f` complex-differentiable on it and closed piecewise `C¹` paths inside it.
* `Complex.deltaHankelPath_mem`, `Complex.contourIntegral_deltaHankelPath_eq_zero` — for
  `1 < R < R₂`, `0 < ε`, `1 + ε < R` and `0 < φ < φ' < π/2`, the Δ-contour lies in
  `deltaDomain R₂ φ` and integrates every `f` complex-differentiable there to `0`.
* `Complex.contourIntegral_deltaHankelPath` — under the same geometric hypotheses and `f`
  continuous on the Δ-domain, the Δ-contour integral is the signed sum of its four pieces
  (outer arc + lower edge − small circle + upper edge).

## Modeling decisions

* `deltaDomain` is defined with `Complex.arg`, as the mathematics is usually written; every
  statement about it goes through `Complex.mem_deltaDomain_iff`, which restates the notch
  condition as `(z − 1).re < ‖z − 1‖ · cos φ`: `z − 1` lies outside the closed cone of
  half-angle `φ` about the positive real direction. That form has no branch cut and excludes
  `z = 1` by itself.
* The notch half-angle `φ` of the domain and the angle `φ'` of the contour's edges are separate,
  with `φ < φ'`, so the contour stays strictly inside the domain.
* `deltaRadius R φ' = −cos φ' + √(R² − sin² φ')` is the positive root of `|1 + t e^{iφ'}| = R`;
  `Complex.deltaRadius_pos` and the contour lemmas assume `1 < R`.
* The radius `R₂` of the domain is any real; the contour statements take `1 < R < R₂`.

## Scope

* The Δ-domain is not convex: an unnamed `example` shows, for `R₂ > 2` and `0 < φ < π/2`, that
  `1 ± i/2` lie in it while their midpoint `1` does not. Star-shapedness is proved about `0` here
  (and about real points below `1` in
  `PricedGrammars.Classical.ContourIntegral.DeltaDeform`); other star centres are not
  treated.
* The notch half-angles are restricted to `0 < φ < π/2` for star-shapedness and the contour.
* Only vanishing of the contour integral and its decomposition into pieces are proved here; no
  estimate of the pieces or limit in `ε`, `R` is taken in this file.

## References

* P. Flajolet and A. Odlyzko, *Singularity analysis of generating functions* (1990), §2.
* P. Flajolet and R. Sedgewick, *Analytic Combinatorics* (2009), Definition VI.1.

## Tags

Delta-domain, notch, Hankel contour, singularity analysis, star-shaped

-/

@[expose] public section

open Set MeasureTheory Metric
open scoped Topology

noncomputable section

namespace Real

/-- On the interval `[a, 2π − a]`, with `0 ≤ a`, `cos θ` is at most `cos a`. -/
theorem cos_le_cos_of_le_of_le_two_pi_sub {a θ : ℝ} (ha0 : 0 ≤ a) (h1 : a ≤ θ)
    (h2 : θ ≤ 2 * Real.pi - a) : Real.cos θ ≤ Real.cos a := by
  rcases le_or_gt θ Real.pi with h | h
  · exact Real.cos_le_cos_of_nonneg_of_le_pi ha0 h h1
  · have hsym : Real.cos θ = Real.cos (2 * Real.pi - θ) := by
      rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi]
      ring
    rw [hsym]
    exact Real.cos_le_cos_of_nonneg_of_le_pi ha0 (by linarith) (by linarith)

end Real

namespace Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable {f : ℂ → E}

/-! ### The Δ-domain -/

/-- `‖z‖²` in coordinates. -/
theorem sq_norm_eq_re_sq_add_im_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- **The Δ-domain**: the disc of radius `R₂` with the closed notch of half-angle `φ` about
the ray `[1, ∞)` removed. -/
def deltaDomain (R₂ φ : ℝ) : Set ℂ :=
  {z : ℂ | ‖z‖ < R₂ ∧ z ≠ 1 ∧ φ < |Complex.arg (z - 1)|}

/-- The origin lies in the Δ-domain of radius `R₂ > 0` and half-angle `φ < π`. -/
theorem zero_mem_deltaDomain {R₂ φ : ℝ} (hR₂ : 0 < R₂) (hφ : φ < Real.pi) :
    (0 : ℂ) ∈ deltaDomain R₂ φ :=
  ⟨by simpa using hR₂, zero_ne_one, by
    rwa [zero_sub, Complex.arg_neg_one, abs_of_pos Real.pi_pos]⟩

/-- **The cone characterisation of the notch.** `z` lies in the Δ-domain exactly when `‖z‖ < R₂` and
`z − 1` lies outside the closed cone of half-angle `φ` about the positive real direction. Here
`0 < φ < π`. -/
theorem mem_deltaDomain_iff {R₂ φ : ℝ} (hφ0 : 0 < φ) (hφπ : φ < Real.pi) {z : ℂ} :
    z ∈ deltaDomain R₂ φ ↔ ‖z‖ < R₂ ∧ (z - 1).re < ‖z - 1‖ * Real.cos φ := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_⟩
    have hw : z - 1 ≠ 0 := sub_ne_zero.mpr h2
    have hn : 0 < ‖z - 1‖ := norm_pos_iff.mpr hw
    have hcos : Real.cos |Complex.arg (z - 1)| = (z - 1).re / ‖z - 1‖ := by
      rw [Real.cos_abs]
      exact Complex.cos_arg hw
    have hlt : Real.cos |Complex.arg (z - 1)| < Real.cos φ :=
      Real.cos_lt_cos_of_nonneg_of_le_pi hφ0.le (Complex.abs_arg_le_pi (z - 1)) h3
    rw [hcos, div_lt_iff₀ hn] at hlt
    linarith [hlt]
  · rintro ⟨h1, h2⟩
    have hw : z - 1 ≠ 0 := by
      intro hz
      rw [hz] at h2
      simp at h2
    have hn : 0 < ‖z - 1‖ := norm_pos_iff.mpr hw
    refine ⟨h1, sub_ne_zero.mp hw, ?_⟩
    by_contra hcon
    rw [not_lt] at hcon
    have hcos : Real.cos |Complex.arg (z - 1)| = (z - 1).re / ‖z - 1‖ := by
      rw [Real.cos_abs]
      exact Complex.cos_arg hw
    have hmono : Real.cos φ ≤ Real.cos |Complex.arg (z - 1)| :=
      Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hφπ.le hcon
    rw [hcos, le_div_iff₀ hn] at hmono
    nlinarith [h2, hmono]

/-- The Δ-domain is open. -/
theorem isOpen_deltaDomain {R₂ φ : ℝ} (hφ0 : 0 < φ) (hφπ : φ < Real.pi) :
    IsOpen (deltaDomain R₂ φ) := by
  have hset : deltaDomain R₂ φ
      = {z : ℂ | ‖z‖ < R₂} ∩ {z : ℂ | (z - 1).re < ‖z - 1‖ * Real.cos φ} := by
    ext z
    simpa using mem_deltaDomain_iff hφ0 hφπ (z := z)
  rw [hset]
  exact (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) (by fun_prop))

/-- The Δ-domain sits inside the slit disc: the slit is the notch's axis. Here `0 < φ < π/2`. -/
theorem deltaDomain_subset_slitDisc {R₂ φ : ℝ} (hφ0 : 0 < φ) (hφ2 : φ < Real.pi / 2) :
    deltaDomain R₂ φ ⊆ ball (0 : ℂ) R₂ \ slitRay := by
  have hφπ : φ < Real.pi := by linarith [Real.pi_pos]
  have hcosφ : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ2⟩
  intro z hz
  rw [mem_deltaDomain_iff hφ0 hφπ] at hz
  obtain ⟨h1, h2⟩ := hz
  refine ⟨by rwa [mem_ball, dist_eq_norm, sub_zero], ?_⟩
  rintro ⟨him, hre⟩
  have hw : (z - 1).im = 0 := by simp [him]
  have hwre : 0 ≤ (z - 1).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
  have hnw : ‖z - 1‖ = (z - 1).re := by
    have := sq_norm_eq_re_sq_add_im_sq (z - 1)
    rw [hw] at this
    have h0 : ‖z - 1‖ ^ 2 = (z - 1).re ^ 2 := by rw [this]; ring
    nlinarith [norm_nonneg (z - 1), hwre, h0]
  rw [hnw] at h2
  have hcos1 : Real.cos φ < 1 := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl (0 : ℝ))
      (by linarith [Real.pi_pos] : φ ≤ Real.pi) hφ0
    simpa using h
  nlinarith

/-! ### Star-shapedness -/

/-- A step towards the star-shapedness of the Δ-domain: if `(p, q)` lies strictly outside the cone
of slope `s / c` then so does `(B p − A, B q)` for `B > 0`, `A ≥ 0`. Here `s² = 1 − c²`,
`0 < B p − A`, and strictly outside means `p² s² < q² c²`. -/
theorem cone_sq_step {p q s c A B : ℝ} (hB : 0 < B) (hA : 0 ≤ A)
    (hs : s ^ 2 = 1 - c ^ 2) (hcone : p ^ 2 * s ^ 2 < q ^ 2 * c ^ 2) (hX : 0 < B * p - A) :
    (B * p - A) ^ 2 < ((B * p - A) ^ 2 + (B * q) ^ 2) * c ^ 2 := by
  have hXle : B * p - A ≤ B * p := by linarith
  have hX2 : (B * p - A) ^ 2 ≤ B ^ 2 * p ^ 2 := by nlinarith [hX, hXle]
  have hB2 : (0 : ℝ) < B ^ 2 := by positivity
  have hstep1 : (B * p - A) ^ 2 * s ^ 2 ≤ B ^ 2 * p ^ 2 * s ^ 2 :=
    mul_le_mul_of_nonneg_right hX2 (sq_nonneg _)
  have hstep2 : B ^ 2 * (p ^ 2 * s ^ 2) < B ^ 2 * (q ^ 2 * c ^ 2) :=
    mul_lt_mul_of_pos_left hcone hB2
  have hcomb : (B * p - A) ^ 2 * s ^ 2 < (B * q) ^ 2 * c ^ 2 := by nlinarith [hstep1, hstep2]
  rw [hs] at hcomb
  nlinarith [hcomb]

/-- **The Δ-domain is star-shaped about the origin.** For `z` in it and `s ∈ [0, 1]`, the point
`s z − 1` is the convex combination `s (z − 1) + (1 − s)(−1)`, and a segment from a point outside
the notch cone to `−1` never enters the cone. Here `0 < φ < π/2`. -/
theorem starConvex_deltaDomain {R₂ φ : ℝ} (hφ0 : 0 < φ) (hφ2 : φ < Real.pi / 2) :
    StarConvex ℝ 0 (deltaDomain R₂ φ) := by
  have hφπ : φ < Real.pi := by linarith [Real.pi_pos]
  have hcosφ : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ2⟩
  have hcos1 : Real.cos φ < 1 := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl (0 : ℝ))
      (by linarith [Real.pi_pos] : φ ≤ Real.pi) hφ0
    simpa using h
  have hsin : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  rintro z hz a b ha hb hab
  rw [mem_deltaDomain_iff hφ0 hφπ] at hz ⊢
  obtain ⟨hz₁, hz₂⟩ := hz
  have hval : a • (0 : ℂ) + b • z = (b : ℂ) * z := by simp [Complex.real_smul]
  rw [hval]
  set w : ℂ := z - 1 with hwdef
  have hptre : ((b : ℂ) * z - 1).re = b * w.re - a := by
    simp only [hwdef, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_re, zero_mul, sub_zero]
    linarith
  have hptim : ((b : ℂ) * z - 1).im = b * w.im := by
    simp only [hwdef, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_im, zero_mul, add_zero, sub_zero]
  constructor
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb]
    nlinarith [norm_nonneg z, hz₁]
  · -- the cone condition
    set X : ℝ := b * w.re - a with hX
    set Y : ℝ := b * w.im with hY
    have hnormpt : ‖(b : ℂ) * z - 1‖ ^ 2 = X ^ 2 + Y ^ 2 := by
      rw [sq_norm_eq_re_sq_add_im_sq, hptre, hptim]
    have hnn : 0 ≤ ‖(b : ℂ) * z - 1‖ := norm_nonneg _
    rw [hptre]
    rcases le_or_gt X 0 with hXle | hXpos
    · -- the point is on the far side of the cone's axis
      have hne : (b : ℂ) * z - 1 ≠ 0 := by
        intro h0
        have hX0 : X = 0 := by rw [← hptre, h0]; simp
        have hY0 : Y = 0 := by rw [← hptim, h0]; simp
        rcases eq_or_lt_of_le hb with hb0 | hb0
        · rw [← hb0] at hX; simp only [zero_mul, zero_sub] at hX
          have : a = 1 := by linarith
          rw [this] at hX
          linarith [hX0, hX]
        · have hwim : w.im = 0 := by
            have : b * w.im = 0 := hY0
            rcases mul_eq_zero.mp this with h | h
            · exact absurd h hb0.ne'
            · exact h
          have hwre : 0 ≤ w.re := by nlinarith [hX0, hX]
          have hnw : ‖w‖ = w.re := by
            have h1 := sq_norm_eq_re_sq_add_im_sq w
            rw [hwim] at h1
            nlinarith [norm_nonneg w, h1, hwre]
          rw [hnw] at hz₂
          nlinarith
      have hpos : 0 < ‖(b : ℂ) * z - 1‖ := norm_pos_iff.mpr hne
      nlinarith
    · -- the point is on the cone's side; compare slopes
      have hXval : X = b * w.re - a := hX
      have hbpos : 0 < b := by
        rcases eq_or_lt_of_le hb with hb0 | hb0
        · exfalso
          have hXa : X = -a := by rw [hXval, ← hb0]; ring
          linarith
        · exact hb0
      have hwre : 0 < w.re := by
        by_contra hcon
        rw [not_lt] at hcon
        have hle : X ≤ 0 := by
          rw [hXval]
          nlinarith [mul_nonpos_of_nonneg_of_nonpos hb hcon]
        linarith
      have hnw : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := sq_norm_eq_re_sq_add_im_sq w
      have hK0 : 0 < ‖w‖ * Real.cos φ := by nlinarith [hwre, hz₂]
      have hsq0 : w.re ^ 2 < (‖w‖ * Real.cos φ) ^ 2 :=
        by nlinarith [hz₂, hwre, hK0]
      have hcone : w.re ^ 2 * Real.sin φ ^ 2 < w.im ^ 2 * Real.cos φ ^ 2 := by
        have hs2 : Real.sin φ ^ 2 = 1 - Real.cos φ ^ 2 := by linarith
        rw [hs2]
        nlinarith [hsq0, hnw]
      have hs2 : Real.sin φ ^ 2 = 1 - Real.cos φ ^ 2 := by linarith
      have hkeysq := cone_sq_step (p := w.re) (q := w.im) (s := Real.sin φ)
        (c := Real.cos φ) (A := a) (B := b) hbpos ha hs2 hcone (hXval ▸ hXpos)
      have hkey : X ^ 2 < (‖(b : ℂ) * z - 1‖ * Real.cos φ) ^ 2 := by
        rw [mul_pow, hnormpt, hXval]
        exact hkeysq
      exact lt_of_pow_lt_pow_left₀ 2 (mul_nonneg hnn hcosφ.le) hkey

/-- **The Δ-domain is not convex**, so the deformation cannot be run with Cauchy's theorem on
a convex set: `1 + i/2` and `1 − i/2` both avoid the notch, and their midpoint is the
singularity itself. Star-shapedness about `0` (`Complex.starConvex_deltaDomain`) is used
instead. -/
example {R₂ φ : ℝ} (hφ0 : 0 < φ) (hφ2 : φ < Real.pi / 2)
    (hR₂ : 2 < R₂) : ¬ Convex ℝ (deltaDomain R₂ φ) := by
  intro hconv
  have hφπ : φ < Real.pi := by linarith [Real.pi_pos]
  have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ2⟩
  have hnI : ‖(Complex.I / 2 : ℂ)‖ = 1 / 2 := by
    rw [norm_div, Complex.norm_I]
    norm_num
  have hmem : ∀ u : ℂ, u.re = 1 → |u.im| = 1 / 2 → (u - 1).re = 0 →
      ‖u - 1‖ = 1 / 2 → u ∈ deltaDomain R₂ φ := by
    intro u hre him hsre hsn
    rw [mem_deltaDomain_iff hφ0 hφπ]
    refine ⟨?_, ?_⟩
    · have h := sq_norm_eq_re_sq_add_im_sq u
      rw [hre] at h
      nlinarith [norm_nonneg u, sq_abs u.im, him]
    · rw [hsre, hsn]
      linarith
  have hz1 : (1 + Complex.I / 2 : ℂ) ∈ deltaDomain R₂ φ := by
    refine hmem _ (by simp) (by simp) (by simp) ?_
    rw [show (1 + Complex.I / 2 - 1 : ℂ) = Complex.I / 2 by ring, hnI]
  have hz2 : (1 - Complex.I / 2 : ℂ) ∈ deltaDomain R₂ φ := by
    refine hmem _ (by simp) (by simp) (by simp) ?_
    rw [show (1 - Complex.I / 2 - 1 : ℂ) = -(Complex.I / 2) by ring, norm_neg, hnI]
  have hmid := hconv hz1 hz2 (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num : (0:ℝ) ≤ 1 / 2)
    (by norm_num)
  rw [show ((1:ℝ) / 2) • (1 + Complex.I / 2 : ℂ) + ((1:ℝ) / 2) • (1 - Complex.I / 2 : ℂ)
      = 1 by push_cast [Complex.real_smul]; ring,
    mem_deltaDomain_iff hφ0 hφπ] at hmid
  obtain ⟨-, hcone⟩ := hmid
  simp only [sub_self, Complex.zero_re, norm_zero, zero_mul] at hcone
  exact lt_irrefl 0 hcone

/-- **Cauchy's theorem on a Δ-domain.** Every closed piecewise `C¹` contour in a Δ-domain
integrates a holomorphic function to zero (for `0 < φ < π/2`). -/
theorem contourIntegral_eq_zero_of_deltaDomain {R₂ φ : ℝ} (hφ0 : 0 < φ) (hφ2 : φ < Real.pi / 2)
    {a : ℂ} {γ : Path a a} (hγ : γ.IsPwC1) (hγs : ∀ t, γ t ∈ deltaDomain R₂ φ)
    (hf : DifferentiableOn ℂ f (deltaDomain R₂ φ)) : contourIntegral γ f = 0 :=
  contourIntegral_eq_zero_of_starConvex (starConvex_deltaDomain hφ0 hφ2)
    (isOpen_deltaDomain hφ0 (by linarith [Real.pi_pos])) hf hγ hγs

/-! ### The intersection of the notch ray with the outer circle -/

/-- `‖1 + t e^{iθ}‖²` in closed form. -/
theorem norm_circleMap_one_sq (t θ : ℝ) :
    ‖circleMap 1 t θ‖ ^ 2 = 1 + 2 * t * Real.cos θ + t ^ 2 := by
  rw [sq_norm_eq_re_sq_add_im_sq, circleMap_re, circleMap_im]
  simp only [Complex.one_re, Complex.one_im, zero_add]
  nlinarith [Real.sin_sq_add_cos_sq θ]

/-- The real part of `1 + t e^{iθ}` minus `1`. -/
theorem re_circleMap_one_sub (t θ : ℝ) :
    (circleMap 1 t θ - 1).re = t * Real.cos θ := by
  simp only [Complex.sub_re, Complex.one_re, circleMap_re, Complex.one_re]
  ring

/-- The distance from `1 + t e^{iθ}` to `1`. -/
theorem norm_circleMap_one_sub (t θ : ℝ) : ‖circleMap 1 t θ - 1‖ = |t| := by
  rw [circleMap_sub_center, norm_circleMap_zero]

/-- **The radius at which the notch ray meets the outer circle.** Solving `|1 + t e^{iφ'}| = R`
gives `t₊ = −cos φ' + √(R² − sin² φ')`. The square root of a negative number is `0` here, so for
`R² < sin² φ'` the value is `−cos φ'`. -/
def deltaRadius (R φ' : ℝ) : ℝ := -Real.cos φ' + Real.sqrt (R ^ 2 - Real.sin φ' ^ 2)

/-- The intersection radius is positive, for `1 < R` and `0 < φ' < π/2`. -/
theorem deltaRadius_pos {R φ' : ℝ} (hR : 1 < R) (hφ'0 : 0 < φ') (hφ'2 : φ' < Real.pi / 2) :
    0 < deltaRadius R φ' := by
  have hc : 0 < Real.cos φ' := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ'2⟩
  have hs : Real.sin φ' ^ 2 + Real.cos φ' ^ 2 = 1 := Real.sin_sq_add_cos_sq φ'
  have hnn : 0 ≤ R ^ 2 - Real.sin φ' ^ 2 := by nlinarith
  have hgt : Real.cos φ' ^ 2 < R ^ 2 - Real.sin φ' ^ 2 := by nlinarith
  have := Real.lt_sqrt (le_of_lt hc) |>.mpr hgt
  rw [deltaRadius]
  linarith

/-- **The point at the intersection radius has norm `R`**: `‖1 + t₊ e^{iφ'}‖ = R` with
`t₊ = deltaRadius R φ'`, for `1 < R`. -/
theorem norm_circleMap_deltaRadius {R φ' : ℝ} (hR : 1 < R) :
    ‖circleMap 1 (deltaRadius R φ') φ'‖ = R := by
  have hs : Real.sin φ' ^ 2 + Real.cos φ' ^ 2 = 1 := Real.sin_sq_add_cos_sq φ'
  have hnn : 0 ≤ R ^ 2 - Real.sin φ' ^ 2 := by nlinarith
  have hsq : Real.sqrt (R ^ 2 - Real.sin φ' ^ 2) ^ 2 = R ^ 2 - Real.sin φ' ^ 2 :=
    Real.sq_sqrt hnn
  have h2 : ‖circleMap 1 (deltaRadius R φ') φ'‖ ^ 2 = R ^ 2 := by
    rw [norm_circleMap_one_sq, deltaRadius]
    nlinarith [hsq, hs]
  have hRpos : 0 < R := by linarith
  nlinarith [norm_nonneg (circleMap 1 (deltaRadius R φ') φ'), h2, hRpos]

/-- **The angle at which the notch ray meets the outer circle.** -/
def deltaAngle (R φ' : ℝ) : ℝ := Complex.arg (circleMap 1 (deltaRadius R φ') φ')

/-- The intersection point, written on the outer circle. Here `1 < R`. -/
theorem circleMap_deltaAngle {R φ' : ℝ} (hR : 1 < R) :
    circleMap 0 R (deltaAngle R φ') = circleMap 1 (deltaRadius R φ') φ' := by
  have hn := norm_circleMap_deltaRadius (φ' := φ') hR
  have h := Complex.norm_mul_exp_arg_mul_I (circleMap 1 (deltaRadius R φ') φ')
  rw [hn] at h
  rw [circleMap, deltaAngle]
  simpa using h

/-- The intersection angle lies strictly between `0` and `π`, for `1 < R` and `0 < φ' < π/2`. -/
theorem deltaAngle_mem {R φ' : ℝ} (hR : 1 < R) (hφ'0 : 0 < φ') (hφ'2 : φ' < Real.pi / 2) :
    0 < deltaAngle R φ' ∧ deltaAngle R φ' < Real.pi := by
  have ht := deltaRadius_pos hR hφ'0 hφ'2
  have hsin : 0 < Real.sin φ' :=
    Real.sin_pos_of_pos_of_lt_pi hφ'0 (by linarith [Real.pi_pos])
  have him : 0 < (circleMap 1 (deltaRadius R φ') φ').im := by
    rw [circleMap_im]
    simpa using mul_pos ht hsin
  constructor
  · rcases lt_or_eq_of_le (Complex.arg_nonneg_iff.mpr him.le) with h | h
    · exact h
    · exfalso
      have := Complex.arg_eq_zero_iff.mp h.symm
      linarith [this.2, him]
  · exact Complex.arg_lt_pi_iff.mpr (Or.inr him.ne')

/-! ### The Δ-domain Hankel contour -/

/-- **The Δ-domain Hankel contour.** It is the Hankel contour `hankelPath` with the outer gap angle
chosen so that the two radial pieces run exactly along the edges of the notch: for `1 < R`, at
`δ = deltaAngle R φ'` the segment from `circleMap 0 R δ` to `circleMap 1 ε φ'` is the piece of the
ray `1 + t e^{iφ'}` between radii `ε` and `deltaRadius R φ'`. -/
def deltaHankelPath (R ε φ' : ℝ) :
    Path (circleMap 0 R (deltaAngle R φ')) (circleMap 0 R (deltaAngle R φ')) :=
  hankelPath R ε (deltaAngle R φ') φ'

/-- The Δ-contour is a closed piecewise `C¹` path. -/
theorem isPwC1_deltaHankelPath (R ε φ' : ℝ) : (deltaHankelPath R ε φ').IsPwC1 :=
  isPwC1_hankelPath R ε (deltaAngle R φ') φ'

/-! ### The contour lies in the Δ-domain -/

/-- Reflecting a circle about a real centre in the real axis. -/
theorem conj_circleMap_real {c : ℂ} (hc : c.im = 0) (ρ θ : ℝ) :
    (starRingEnd ℂ) (circleMap c ρ θ) = circleMap c ρ (2 * Real.pi - θ) := by
  apply Complex.ext
  · simp only [Complex.conj_re, circleMap_re]
    rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi]
    ring
  · simp only [Complex.conj_im, circleMap_im, hc]
    rw [Real.sin_sub, Real.cos_two_pi, Real.sin_two_pi]
    ring

/-- The lower intersection point, written on the outer circle. Here `1 < R`. -/
theorem circleMap_deltaAngle_conj {R φ' : ℝ} (hR : 1 < R) :
    circleMap 0 R (2 * Real.pi - deltaAngle R φ')
      = circleMap 1 (deltaRadius R φ') (2 * Real.pi - φ') := by
  have h := circleMap_deltaAngle (φ' := φ') hR
  have hc := congrArg (starRingEnd ℂ) h
  rwa [conj_circleMap_real (c := (0 : ℂ)) (by simp) R (deltaAngle R φ'),
    conj_circleMap_real (c := (1 : ℂ)) (by simp) (deltaRadius R φ') φ'] at hc

/-- **Points off the notch lie in the Δ-domain**: `1 + t e^{iθ}` lies in `deltaDomain R₂ φ` when
`t > 0`, `cos θ ≤ cos φ'`, `‖1 + t e^{iθ}‖ < R₂` and `0 < φ < φ' < π/2`; the notch's edge rays
`θ = ±φ'` are the case of equality. -/
theorem circleMap_one_mem_deltaDomain {R₂ φ φ' t θ : ℝ} (hφ0 : 0 < φ) (hφφ' : φ < φ')
    (hφ'2 : φ' < Real.pi / 2) (ht : 0 < t) (hcos : Real.cos θ ≤ Real.cos φ')
    (hn : ‖circleMap 1 t θ‖ < R₂) : circleMap 1 t θ ∈ deltaDomain R₂ φ := by
  have hφπ : φ < Real.pi := by linarith [Real.pi_pos]
  have hcosmono : Real.cos φ' < Real.cos φ :=
    Real.cos_lt_cos_of_nonneg_of_le_pi hφ0.le (by linarith [Real.pi_pos]) hφφ'
  rw [mem_deltaDomain_iff hφ0 hφπ]
  refine ⟨hn, ?_⟩
  rw [re_circleMap_one_sub, norm_circleMap_one_sub, abs_of_pos ht]
  nlinarith [hcos, hcosmono, ht]

/-- **Points of the outer arc lie in the Δ-domain.** For `|z| = R` and `arg z` between the two
intersection angles, `z` is at least `t₊` from `1` while its real part is at most `1 + t₊ cos φ'`,
so it is outside the notch. Here `1 < R < R₂` and `0 < φ < φ' < π/2`. -/
theorem circleMap_outer_mem_deltaDomain {R₂ R φ φ' θ : ℝ} (hR : 1 < R) (hRR₂ : R < R₂)
    (hφ0 : 0 < φ) (hφφ' : φ < φ') (hφ'2 : φ' < Real.pi / 2)
    (h1 : deltaAngle R φ' ≤ θ) (h2 : θ ≤ 2 * Real.pi - deltaAngle R φ') :
    circleMap 0 R θ ∈ deltaDomain R₂ φ := by
  have hφ'0 : 0 < φ' := hφ0.trans hφφ'
  have hφπ : φ < Real.pi := by linarith [Real.pi_pos]
  have hRpos : (0:ℝ) < R := by linarith
  have ht := deltaRadius_pos hR hφ'0 hφ'2
  have hcosφ : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos], by linarith⟩
  have hcosmono : Real.cos φ' < Real.cos φ :=
    Real.cos_lt_cos_of_nonneg_of_le_pi hφ0.le (by linarith [Real.pi_pos]) hφφ'
  obtain ⟨hθ0, hθπ⟩ := deltaAngle_mem hR hφ'0 hφ'2
  -- the intersection identity, in real parts and in modulus
  have hpt := circleMap_deltaAngle (φ' := φ') hR
  have hre : R * Real.cos (deltaAngle R φ') = 1 + deltaRadius R φ' * Real.cos φ' := by
    have := congrArg Complex.re hpt
    rwa [circleMap_re, circleMap_re, Complex.zero_re, Complex.one_re, zero_add] at this
  -- the general point
  have hcosle : Real.cos θ ≤ Real.cos (deltaAngle R φ') :=
    Real.cos_le_cos_of_le_of_le_two_pi_sub hθ0.le h1 h2
  have hnormsq : ‖circleMap 0 R θ - 1‖ ^ 2 = R ^ 2 - 2 * R * Real.cos θ + 1 := by
    rw [sq_norm_eq_re_sq_add_im_sq]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, circleMap_re,
      circleMap_im, Complex.zero_re, Complex.zero_im, zero_add, sub_zero]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hge : deltaRadius R φ' ≤ ‖circleMap 0 R θ - 1‖ := by
    have hb : deltaRadius R φ' ^ 2 ≤ ‖circleMap 0 R θ - 1‖ ^ 2 := by
      rw [hnormsq]
      have hd : ‖circleMap 1 (deltaRadius R φ') φ' - 1‖ = deltaRadius R φ' := by
        rw [norm_circleMap_one_sub, abs_of_pos ht]
      have hd2 : ‖circleMap 0 R (deltaAngle R φ') - 1‖ ^ 2
          = R ^ 2 - 2 * R * Real.cos (deltaAngle R φ') + 1 := by
        rw [sq_norm_eq_re_sq_add_im_sq]
        simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, circleMap_re,
          circleMap_im, Complex.zero_re, Complex.zero_im, zero_add, sub_zero]
        nlinarith [Real.sin_sq_add_cos_sq (deltaAngle R φ')]
      rw [hpt, hd] at hd2
      nlinarith [hcosle, hRpos, hd2]
    nlinarith [norm_nonneg (circleMap 0 R θ - 1), ht, hb]
  rw [mem_deltaDomain_iff hφ0 hφπ]
  constructor
  · rw [norm_circleMap_zero, abs_of_pos hRpos]
    exact hRR₂
  · have hrez : (circleMap 0 R θ - 1).re = R * Real.cos θ - 1 := by
      simp only [Complex.sub_re, Complex.one_re, circleMap_re, Complex.zero_re, zero_add]
    rw [hrez]
    nlinarith [hcosle, hre, hRpos, hge, hcosmono, hcosφ, ht]

/-! ### The assembled contour -/

/-- `‖1 + t e^{iθ}‖ ≤ 1 + t` for `t ≥ 0`. -/
theorem norm_circleMap_one_le {t θ : ℝ} (ht : 0 ≤ t) : ‖circleMap 1 t θ‖ ≤ 1 + t := by
  have h := norm_circleMap_one_sq t θ
  nlinarith [norm_nonneg (circleMap 1 t θ), Real.cos_le_one θ, h, ht]

/-- Points of the notch's edge ray, out to the intersection radius, stay inside `|z| ≤ R`. Here
`1 < R` and `0 < φ' < π/2`. -/
theorem norm_circleMap_ray_le {R φ' t θ : ℝ} (hR : 1 < R) (hφ'0 : 0 < φ')
    (hφ'2 : φ' < Real.pi / 2) (ht0 : 0 ≤ t) (htle : t ≤ deltaRadius R φ')
    (hcosθ : Real.cos θ = Real.cos φ') : ‖circleMap 1 t θ‖ ≤ R := by
  have hc : 0 < Real.cos φ' := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ'2⟩
  have hn := norm_circleMap_deltaRadius (φ' := φ') hR
  have hbig := norm_circleMap_one_sq (deltaRadius R φ') φ'
  rw [hn] at hbig
  have h := norm_circleMap_one_sq t θ
  rw [hcosθ] at h
  nlinarith [norm_nonneg (circleMap 1 t θ), h, hbig, ht0, htle, hc]

/-- The small circle's radius `ε` is at most the intersection radius, for `1 < R`, `0 < ε`,
`1 + ε < R` and `0 < φ' < π/2`. -/
theorem le_deltaRadius {R ε φ' : ℝ} (hR : 1 < R) (hε : 0 < ε) (hε1 : 1 + ε < R)
    (hφ'0 : 0 < φ') (hφ'2 : φ' < Real.pi / 2) : ε ≤ deltaRadius R φ' := by
  have hc : 0 < Real.cos φ' := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ'2⟩
  have hc1 : Real.cos φ' ≤ 1 := Real.cos_le_one φ'
  have ht := deltaRadius_pos hR hφ'0 hφ'2
  have hn := norm_circleMap_deltaRadius (φ' := φ') hR
  have hbig := norm_circleMap_one_sq (deltaRadius R φ') φ'
  rw [hn] at hbig
  nlinarith [hbig, ht, hε, hε1, hc, hc1]

/-- **The four pieces of the Δ-contour lie in the Δ-domain.** Here `1 < R < R₂`, `0 < ε`,
`1 + ε < R` and `0 < φ < φ' < π/2`. -/
theorem deltaHankelPath_pieces_mem {R₂ R ε φ φ' : ℝ} (hR : 1 < R) (hRR₂ : R < R₂) (hε : 0 < ε)
    (hε1 : 1 + ε < R) (hφ0 : 0 < φ) (hφφ' : φ < φ') (hφ'2 : φ' < Real.pi / 2) :
    (∀ s, Path.arc 0 R (deltaAngle R φ') (2 * Real.pi - deltaAngle R φ') s
        ∈ deltaDomain R₂ φ) ∧
      (∀ s, Path.segment (circleMap 0 R (2 * Real.pi - deltaAngle R φ'))
        (circleMap 1 ε (2 * Real.pi - φ')) s ∈ deltaDomain R₂ φ) ∧
      (∀ s, Path.arc 1 ε φ' (2 * Real.pi - φ') s ∈ deltaDomain R₂ φ) ∧
      (∀ s, Path.segment (circleMap 1 ε φ') (circleMap 0 R (deltaAngle R φ')) s
        ∈ deltaDomain R₂ φ) := by
  have hφ'0 : 0 < φ' := hφ0.trans hφφ'
  have ht := deltaRadius_pos hR hφ'0 hφ'2
  have hεt := le_deltaRadius hR hε hε1 hφ'0 hφ'2
  have hφ'π : φ' ≤ Real.pi := by linarith [Real.pi_pos]
  have hφ'le : φ' ≤ 2 * Real.pi - φ' := by linarith [Real.pi_pos]
  obtain ⟨hθ0, hθπ⟩ := deltaAngle_mem hR hφ'0 hφ'2
  have hθle : deltaAngle R φ' ≤ 2 * Real.pi - deltaAngle R φ' := by linarith [Real.pi_pos]
  have hcos2 : Real.cos (2 * Real.pi - φ') = Real.cos φ' := by
    rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi]; ring
  -- the four pieces
  have hA : ∀ s, Path.arc 0 R (deltaAngle R φ') (2 * Real.pi - deltaAngle R φ') s
      ∈ deltaDomain R₂ φ := by
    intro s
    obtain ⟨θ, hθ, hz⟩ := Path.range_arc_subset 0 R hθle (mem_range_self s)
    rw [← hz]
    exact circleMap_outer_mem_deltaDomain hR hRR₂ hφ0 hφφ' hφ'2 hθ.1 hθ.2
  have hC : ∀ s, Path.arc 1 ε φ' (2 * Real.pi - φ') s ∈ deltaDomain R₂ φ := by
    intro s
    obtain ⟨ψ, hψ, hz⟩ := Path.range_arc_subset 1 ε hφ'le (mem_range_self s)
    rw [← hz]
    refine circleMap_one_mem_deltaDomain hφ0 hφφ' hφ'2 hε
      (Real.cos_le_cos_of_le_of_le_two_pi_sub hφ'0.le hψ.1 hψ.2) ?_
    exact lt_of_le_of_lt (norm_circleMap_one_le hε.le) (by linarith)
  have hray : ∀ {θ : ℝ}, Real.cos θ = Real.cos φ' →
      ∀ z ∈ segment ℝ (circleMap 1 (deltaRadius R φ') θ) (circleMap 1 ε θ),
        z ∈ deltaDomain R₂ φ := by
    intro θ hcosθ z hz
    obtain ⟨t, htmem, rfl⟩ := exists_circleMap_of_mem_segment hεt hz
    refine circleMap_one_mem_deltaDomain hφ0 hφφ' hφ'2 (lt_of_lt_of_le hε htmem.1) ?_ ?_
    · rw [hcosθ]
    · exact lt_of_le_of_lt
        (norm_circleMap_ray_le hR hφ'0 hφ'2 (by linarith [htmem.1]) htmem.2 hcosθ) hRR₂
  have hB : ∀ s, Path.segment (circleMap 0 R (2 * Real.pi - deltaAngle R φ'))
      (circleMap 1 ε (2 * Real.pi - φ')) s ∈ deltaDomain R₂ φ := by
    intro s
    refine hray hcos2 _ ?_
    rw [← circleMap_deltaAngle_conj hR, ← Path.range_segment]
    exact mem_range_self s
  have hD : ∀ s, Path.segment (circleMap 1 ε φ') (circleMap 0 R (deltaAngle R φ')) s
      ∈ deltaDomain R₂ φ := by
    intro s
    refine hray rfl _ ?_
    rw [← circleMap_deltaAngle hR, segment_symm, ← Path.range_segment]
    exact mem_range_self s
  exact ⟨hA, hB, hC, hD⟩

/-- **Every point of the Δ-contour lies in the Δ-domain.** Here `1 < R < R₂`, `0 < ε`, `1 + ε < R`
and `0 < φ < φ' < π/2`. -/
theorem deltaHankelPath_mem {R₂ R ε φ φ' : ℝ} (hR : 1 < R) (hRR₂ : R < R₂) (hε : 0 < ε)
    (hε1 : 1 + ε < R) (hφ0 : 0 < φ) (hφφ' : φ < φ') (hφ'2 : φ' < Real.pi / 2) :
    ∀ t, deltaHankelPath R ε φ' t ∈ deltaDomain R₂ φ := by
  obtain ⟨hA, hB, hC, hD⟩ := deltaHankelPath_pieces_mem hR hRR₂ hε hε1 hφ0 hφφ' hφ'2
  intro s
  have hmemr : deltaHankelPath R ε φ' s ∈
      (range (Path.arc 0 R (deltaAngle R φ') (2 * Real.pi - deltaAngle R φ')) ∪
        range (Path.segment (circleMap 0 R (2 * Real.pi - deltaAngle R φ'))
          (circleMap 1 ε (2 * Real.pi - φ')))) ∪
      (range (Path.arc 1 ε φ' (2 * Real.pi - φ')).symm ∪
        range (Path.segment (circleMap 1 ε φ') (circleMap 0 R (deltaAngle R φ')))) := by
    rw [← Path.trans_range, ← Path.trans_range, ← Path.trans_range]
    exact mem_range_self s
  rcases hmemr with (⟨u, hu⟩ | ⟨u, hu⟩) | (⟨u, hu⟩ | ⟨u, hu⟩)
  · rw [← hu]; exact hA u
  · rw [← hu]; exact hB u
  · rw [← hu]
    have hm : (Path.arc 1 ε φ' (2 * Real.pi - φ')).symm u
        ∈ range (Path.arc 1 ε φ' (2 * Real.pi - φ')).symm := mem_range_self u
    rw [Path.symm_range] at hm
    obtain ⟨u', hu'⟩ := hm
    rw [← hu']
    exact hC u'
  · rw [← hu]; exact hD u

/-- **The Δ-contour integrates a holomorphic function to zero.** Here `f` is holomorphic on
`deltaDomain R₂ φ`, `1 < R < R₂`, `0 < ε`, `1 + ε < R` and `0 < φ < φ' < π/2`. -/
theorem contourIntegral_deltaHankelPath_eq_zero {R₂ R ε φ φ' : ℝ} (hR : 1 < R) (hRR₂ : R < R₂)
    (hε : 0 < ε) (hε1 : 1 + ε < R) (hφ0 : 0 < φ) (hφφ' : φ < φ')
    (hφ'2 : φ' < Real.pi / 2) (hf : DifferentiableOn ℂ f (deltaDomain R₂ φ)) :
    contourIntegral (deltaHankelPath R ε φ') f = 0 :=
  contourIntegral_eq_zero_of_deltaDomain hφ0 (by linarith) (isPwC1_deltaHankelPath R ε φ')
    (deltaHankelPath_mem hR hRR₂ hε hε1 hφ0 hφφ' hφ'2) hf

omit [CompleteSpace E] in
/-- **The Δ-contour, unwound into its four pieces**: the outer arc, the lower notch edge, the small
circle about the singularity (clockwise, hence the minus sign), and the upper notch edge. Here `f`
is continuous on `deltaDomain R₂ φ`, `1 < R < R₂`, `0 < ε`, `1 + ε < R` and `0 < φ < φ' < π/2`. -/
theorem contourIntegral_deltaHankelPath {R₂ R ε φ φ' : ℝ} (hR : 1 < R) (hRR₂ : R < R₂)
    (hε : 0 < ε) (hε1 : 1 + ε < R) (hφ0 : 0 < φ) (hφφ' : φ < φ')
    (hφ'2 : φ' < Real.pi / 2) (hf : ContinuousOn f (deltaDomain R₂ φ)) :
    contourIntegral (deltaHankelPath R ε φ') f
      = contourIntegral (Path.arc 0 R (deltaAngle R φ') (2 * Real.pi - deltaAngle R φ')) f
        + contourIntegral (Path.segment (circleMap 0 R (2 * Real.pi - deltaAngle R φ'))
            (circleMap 1 ε (2 * Real.pi - φ'))) f
        - contourIntegral (Path.arc 1 ε φ' (2 * Real.pi - φ')) f
        + contourIntegral (Path.segment (circleMap 1 ε φ')
            (circleMap 0 R (deltaAngle R φ'))) f := by
  obtain ⟨hA, hB, hC, hD⟩ := deltaHankelPath_pieces_mem hR hRR₂ hε hε1 hφ0 hφφ' hφ'2
  have hiA : ContourIntegrable (Path.arc 0 R (deltaAngle R φ')
      (2 * Real.pi - deltaAngle R φ')) f :=
    ContourIntegrable.of_isPwC1 hf (Path.isPwC1_arc _ _ _ _) hA
  have hiB : ContourIntegrable (Path.segment (circleMap 0 R (2 * Real.pi - deltaAngle R φ'))
      (circleMap 1 ε (2 * Real.pi - φ'))) f :=
    ContourIntegrable.of_isPwC1 hf (Path.isPwC1_segment _ _) hB
  have hiC : ContourIntegrable (Path.arc 1 ε φ' (2 * Real.pi - φ')) f :=
    ContourIntegrable.of_isPwC1 hf (Path.isPwC1_arc _ _ _ _) hC
  have hiD : ContourIntegrable (Path.segment (circleMap 1 ε φ')
      (circleMap 0 R (deltaAngle R φ'))) f :=
    ContourIntegrable.of_isPwC1 hf (Path.isPwC1_segment _ _) hD
  rw [deltaHankelPath, hankelPath, contourIntegral_trans (hiA.trans hiB) (hiC.symm.trans hiD),
    contourIntegral_trans hiA hiB, contourIntegral_trans hiC.symm hiD, contourIntegral_symm]
  abel

end Complex
