/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.ContourIntegral.DeltaContour
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.ContourIntegral.Cauchy

/-!
# The Δ-domain deformation

`PricedGrammars.Classical.ContourIntegral.DeltaContour` proves that a Δ-domain is
star-shaped about the origin, which closes every contour in it. Deforming the coefficient circle
`|z| = r` onto the Δ-contour needs more, because the integrand may have a pole at the origin:
the region between the two contours excludes `0` and is not star-shaped about it.

This file proves that deformation (`Complex.contourIntegral_circle_eq_deltaHankel`). The region
between the circle and the Δ-contour is split along the notch edges into two parts:

* **the Δ-keyhole** (`Complex.contourIntegral_keyholePath_eq_zero_of_delta`): the keyhole contour
  of `PricedGrammars.Classical.ContourIntegral.Keyhole` with gap angle `δ > φ` lies in
  the Δ-annulus, and its sub-sectors lie in convex neighbourhoods inside the Δ-annulus, so its
  integral vanishes;
* **the near-notch leftover** (`Complex.contourIntegral_notchLeftoverPath_eq_zero`): it lies in the
  Δ-domain cut down to a half-plane `{c < Re z}` with `c ≥ 0`, which misses the origin and is
  star-shaped about any real point `p ∈ (c, 1)` with `|p| < R₂` (`Complex.starConvex_notchRegion`),
  resting on star-shapedness of the Δ-domain about every real point below `1` of modulus less than
  `R₂` (`Complex.starConvex_deltaDomain_real`).

## Main definitions

* `Complex.notchRegion R₂ φ c` — the Δ-domain intersected with `{c < Re z}`.
* `Complex.deltaAnnulus r₂ R₂ φ` — the Δ-domain with the closed disc `‖z‖ ≤ r₂` removed.
* `Complex.notchAngle`, `Complex.notchNbhd` — the clamped normal angle and the convex
  neighbourhood (the sector neighbourhood `Complex.sectorNbhd` of
  `PricedGrammars.Classical.ContourIntegral.Keyhole` cut by a half-plane) of the `k`-th
  sub-sector of the
  Δ-keyhole.
* `Complex.notchLeftoverPath r R ε φ'` — the eight-piece leftover contour.

## Main results

* `Complex.contourIntegral_circle_eq_deltaHankel` — **the Δ-domain deformation**: for
  `0 < r < 1`, `0 < ε`, `1 + ε < R < R₂`, `r + ε < 1`, `0 < φ < φ' < π/2` and `f`
  complex-differentiable on `deltaDomain R₂ φ \ {0}`, the circle `|z| = r` and
  `deltaHankelPath R ε φ'` carry the same integral.
* `Complex.starConvex_deltaDomain_real` — for `0 < φ < π/2` and real `p < 1` with `|p| < R₂`, the
  Δ-domain is star-shaped about `p`.
* `Complex.starConvex_notchRegion`, `Complex.contourIntegral_eq_zero_of_notchRegion` — the notch
  region is star-shaped about `p`, and Cauchy's theorem holds on it, for `0 < φ < π/2` and real
  `c < p < 1` with `|p| < R₂`; `Complex.zero_notMem_notchRegion`: for `0 ≤ c` it misses the origin.
* `Complex.circleMap_zero_mem_deltaDomain` — for `0 < φ < π/2`, `0 < ρ < R₂` and
  `φ < θ < 2π − φ`, the point `ρ e^{iθ}` lies in the Δ-domain;
  `Complex.circleMap_mem_deltaAnnulus` is the closed-sector version in the Δ-annulus.
* `Complex.contourIntegral_keyholePath_eq_zero_of_delta` — for `0 ≤ r₂ < r ≤ R < R₂`,
  `0 < φ < π/2`, `φ < δ < π` and `f` complex-differentiable on the Δ-annulus, the keyhole
  integral vanishes.
* `Complex.contourIntegral_circle_split`, `Complex.contourIntegral_notchLeftoverPath`,
  `Complex.contourIntegral_deltaHankelPath_of_mem` — the circle, the leftover contour and the
  Δ-contour written as sums of their pieces, for `f` continuous on a set containing them.

## Modeling decisions

* The integrand's only allowed singularity is at the origin: the deformation's hypothesis is
  complex differentiability on `deltaDomain R₂ φ \ {0}`, which a coefficient integrand
  `g(z) / z^(n+1)` with `g` complex-differentiable on the Δ-domain satisfies.
* The notch half-angle `φ` of the domain and the edge angle `φ'` of the contour are separate,
  with `φ < φ'`; the keyhole's gap angle is taken to be `φ'`.
* One cut `c` serves the whole leftover contour; it must lie below `r cos φ'` (reached on the
  inner arc) and below `1 − ε` (reached on the small circle), which `r + ε < 1` makes possible.
* Each keyhole sub-sector is placed in `notchNbhd`: its sector neighbourhood `sectorNbhd`
  (a disc cut by a half-plane) cut by a second half-plane whose normal angle is clamped to
  `[π/2 + φ, 3π/2 − φ]` (`notchAngle`); this convex set lies in the Δ-annulus
  (`notchNbhd_subset`).

## Scope

* The deformation is an equality of two contour integrals for fixed `r, R, ε, φ, φ'`; no
  estimate of the Δ-contour's pieces and no limit in `ε` or `R` is taken here.
* The singularity allowed besides the notch is the single point `0`; other punctures are not
  treated.
* All notch angles are below `π/2`; the statements need `R > 1` and `r < 1`.
* Star-shapedness is proved about real points below `1` only.

## References

* P. Flajolet and A. Odlyzko, *Singularity analysis of generating functions* (1990), §2.

## Tags

Delta-domain, deformation, keyhole, notch, singularity analysis

-/

@[expose] public section

open Set MeasureTheory Metric
open scoped Topology

noncomputable section

namespace Real

/-! ### Cosine on symmetric and shifted intervals -/

/-- `cos` is at least `cos ψ` on `[−ψ, ψ]`, for `ψ ≤ π`. -/
theorem cos_le_cos_of_abs_le {θ ψ : ℝ} (hψ : ψ ≤ Real.pi) (h : |θ| ≤ ψ) :
    Real.cos ψ ≤ Real.cos θ := by
  rw [← Real.cos_abs θ]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) hψ h

end Real

namespace Path

/-! ### Membership along concatenations and reversals -/

/-- Membership in a set is inherited by a concatenation. -/
theorem forall_mem_trans {a b d : ℂ} {γ₁ : Path a b} {γ₂ : Path b d} {V : Set ℂ}
    (h1 : ∀ t, γ₁ t ∈ V) (h2 : ∀ t, γ₂ t ∈ V) : ∀ t, (γ₁.trans γ₂) t ∈ V := by
  intro t
  have hm : (γ₁.trans γ₂) t ∈ range γ₁ ∪ range γ₂ := by
    rw [← Path.trans_range]
    exact mem_range_self t
  rcases hm with ⟨u, hu⟩ | ⟨u, hu⟩
  · rw [← hu]; exact h1 u
  · rw [← hu]; exact h2 u

/-- Membership in a set is inherited by reversal. -/
theorem forall_mem_symm {a b : ℂ} {γ : Path a b} {V : Set ℂ} (h : ∀ t, γ t ∈ V) :
    ∀ t, γ.symm t ∈ V := by
  intro t
  have hm : γ.symm t ∈ range γ.symm := mem_range_self t
  rw [Path.symm_range] at hm
  obtain ⟨u, hu⟩ := hm
  rw [← hu]
  exact h u

/-- Membership in a set is inherited by the first half of a concatenation. -/
theorem forall_mem_of_trans_left {a b d : ℂ} {γ₁ : Path a b} {γ₂ : Path b d} {V : Set ℂ}
    (h : ∀ t, (γ₁.trans γ₂) t ∈ V) : ∀ t, γ₁ t ∈ V := by
  intro t
  have hm : γ₁ t ∈ range (γ₁.trans γ₂) := by
    rw [Path.trans_range]
    exact Or.inl (mem_range_self t)
  obtain ⟨u, hu⟩ := hm
  rw [← hu]
  exact h u

/-- Membership in a set is inherited by the second half of a concatenation. -/
theorem forall_mem_of_trans_right {a b d : ℂ} {γ₁ : Path a b} {γ₂ : Path b d} {V : Set ℂ}
    (h : ∀ t, (γ₁.trans γ₂) t ∈ V) : ∀ t, γ₂ t ∈ V := by
  intro t
  have hm : γ₂ t ∈ range (γ₁.trans γ₂) := by
    rw [Path.trans_range]
    exact Or.inr (mem_range_self t)
  obtain ⟨u, hu⟩ := hm
  rw [← hu]
  exact h u

/-- Membership in a set passes from a reversed path back to the path. -/
theorem forall_mem_of_symm {a b : ℂ} {γ : Path a b} {V : Set ℂ} (h : ∀ t, γ.symm t ∈ V) :
    ∀ t, γ t ∈ V := by
  intro t
  have hm : γ t ∈ range γ := mem_range_self t
  rw [← Path.symm_range] at hm
  obtain ⟨u, hu⟩ := hm
  rw [← hu]
  exact h u

end Path

namespace Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable {f : ℂ → E}

/-! ### A movable star centre -/

/-- **The notch condition along a segment, in coordinates.** `nw` is `‖z − 1‖`, `npt` is the
distance from the moving point to the apex, `(wre, wim)` are the coordinates of `z − 1`, and
`(c, s)` are `cos φ` and `sin φ`. Here `0 < c`, `s² = 1 − c²`, `A` and `B` are nonnegative,
`0 < npt`, the moving point has coordinates `(B·wre − A, B·wim)` and `wre < nw·c`; then
`B·wre − A < npt·c`. -/
theorem cone_pt_lt {wre wim nw npt c s A B : ℝ} (hc : 0 < c) (hs : s ^ 2 = 1 - c ^ 2)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hnw2 : nw ^ 2 = wre ^ 2 + wim ^ 2)
    (hw : wre < nw * c) (hnpt : 0 < npt)
    (hnpt2 : npt ^ 2 = (B * wre - A) ^ 2 + (B * wim) ^ 2) :
    B * wre - A < npt * c := by
  rcases le_or_gt (B * wre - A) 0 with hle | hpos
  · nlinarith
  · have hBpos : 0 < B := by
      rcases eq_or_lt_of_le hB with hB0 | hB0
      · rw [← hB0] at hpos
        simp only [zero_mul, zero_sub] at hpos
        linarith
      · exact hB0
    have hwre : 0 < wre := by nlinarith
    have hK0 : 0 < nw * c := by linarith
    have hsq0 : wre ^ 2 < (nw * c) ^ 2 := by nlinarith
    have hcone : wre ^ 2 * s ^ 2 < wim ^ 2 * c ^ 2 := by
      rw [hs]
      nlinarith [hsq0, hnw2]
    have hkeysq := cone_sq_step hBpos hA hs hcone hpos
    have hkey : (B * wre - A) ^ 2 < (npt * c) ^ 2 := by
      rw [mul_pow, hnpt2]
      exact hkeysq
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hkey

/-- **The Δ-domain is star-shaped about every real point `p < 1` with `|p| < R₂`**, for
`0 < φ < π/2`. The notch is a convex cone with apex `1`; for a real base point `p < 1` the vector
`p − 1` points along the cone's axis *away* from it, which is all the cone argument of
`Complex.starConvex_deltaDomain` uses. -/
theorem starConvex_deltaDomain_real {R₂ φ p : ℝ} (hφ0 : 0 < φ) (hφ2 : φ < Real.pi / 2)
    (hp1 : p < 1) (hpR : |p| < R₂) : StarConvex ℝ ((p : ℝ) : ℂ) (deltaDomain R₂ φ) := by
  have hφπ : φ < Real.pi := by linarith [Real.pi_pos]
  have hcosφ : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ2⟩
  have hcos1 : Real.cos φ < 1 := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl (0 : ℝ))
      (by linarith [Real.pi_pos] : φ ≤ Real.pi) hφ0
    simpa using h
  have hs2 : Real.sin φ ^ 2 = 1 - Real.cos φ ^ 2 := by
    have := Real.sin_sq_add_cos_sq φ
    linarith
  rintro z hz a b ha hb hab
  rw [mem_deltaDomain_iff hφ0 hφπ] at hz ⊢
  obtain ⟨hz₁, hz₂⟩ := hz
  set pt : ℂ := a • ((p : ℝ) : ℂ) + b • z with hptdef
  set w : ℂ := z - 1 with hwdef
  set A : ℝ := a * (1 - p) with hAdef
  have hA0 : 0 ≤ A := mul_nonneg ha (by linarith)
  have hptre : (pt - 1).re = b * w.re - A := by
    simp only [hptdef, hwdef, hAdef, Complex.sub_re, Complex.add_re, Complex.smul_re,
      Complex.ofReal_re, Complex.one_re, smul_eq_mul]
    nlinarith [hab]
  have hptim : (pt - 1).im = b * w.im := by
    simp only [hptdef, hwdef, Complex.sub_im, Complex.add_im, Complex.smul_im,
      Complex.ofReal_im, Complex.one_im, smul_eq_mul, mul_zero, zero_add, sub_zero]
  constructor
  · -- the disc
    have h1 : ‖pt‖ ≤ a * |p| + b * ‖z‖ := by
      rw [hptdef]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha,
        abs_of_nonneg hb, Complex.norm_real, Real.norm_eq_abs]
    have hsum : a * R₂ + b * R₂ = R₂ := by rw [← add_mul, hab, one_mul]
    have h2 : a * |p| + b * ‖z‖ < R₂ := by
      rcases eq_or_lt_of_le ha with ha0 | ha0
      · have hb1 : b = 1 := by linarith
        rw [← ha0, hb1]
        simpa using hz₁
      · have e1 : a * |p| < a * R₂ := mul_lt_mul_of_pos_left hpR ha0
        have e2 : b * ‖z‖ ≤ b * R₂ := mul_le_mul_of_nonneg_left hz₁.le hb
        linarith
    linarith
  · -- the notch
    have hne : pt - 1 ≠ 0 := by
      intro h0
      have him : b * w.im = 0 := by rw [← hptim, h0]; simp
      have hre : b * w.re - A = 0 := by rw [← hptre, h0]; simp
      rcases eq_or_lt_of_le hb with hb0 | hb0
      · have ha1 : a = 1 := by linarith
        rw [hAdef, ha1, one_mul, ← hb0] at hre
        simp only [zero_mul, zero_sub, neg_eq_zero] at hre
        linarith
      · have hwim : w.im = 0 := by
          rcases mul_eq_zero.mp him with h | h
          · exact absurd h hb0.ne'
          · exact h
        have hnw : ‖w‖ = |w.re| := by
          have h1 := sq_norm_eq_re_sq_add_im_sq w
          rw [hwim] at h1
          nlinarith [norm_nonneg w, abs_nonneg w.re, sq_abs w.re, h1]
        rw [hnw] at hz₂
        have hwneg : w.re < 0 := by
          by_contra hcon
          rw [not_lt] at hcon
          rw [abs_of_nonneg hcon] at hz₂
          nlinarith
        nlinarith [mul_neg_of_pos_of_neg hb0 hwneg]
    have hpos : 0 < ‖pt - 1‖ := norm_pos_iff.mpr hne
    rw [hptre]
    exact cone_pt_lt hcosφ hs2 hA0 hb (sq_norm_eq_re_sq_add_im_sq w) hz₂ hpos
      (by rw [sq_norm_eq_re_sq_add_im_sq, hptre, hptim])

/-! ### A star-shaped region that misses the origin -/

/-- The part of the Δ-domain strictly to the right of the vertical line `Re z = c`. -/
def notchRegion (R₂ φ c : ℝ) : Set ℂ := {z : ℂ | c < z.re} ∩ deltaDomain R₂ φ

/-- The region is open, for `0 < φ < π`. -/
theorem isOpen_notchRegion {R₂ φ c : ℝ} (hφ0 : 0 < φ) (hφπ : φ < Real.pi) :
    IsOpen (notchRegion R₂ φ c) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_deltaDomain hφ0 hφπ)

/-- For a non-negative cut `c`, the region misses the origin. -/
theorem zero_notMem_notchRegion {R₂ φ c : ℝ} (hc : 0 ≤ c) : (0 : ℂ) ∉ notchRegion R₂ φ c := by
  rintro ⟨h, -⟩
  simp only [Set.mem_ofPred_eq, Complex.zero_re] at h
  linarith

/-- **The region is star-shaped about any real point of it.** It is the intersection of a convex
half-plane containing `p` with a set star-shaped about `p`. Here `0 < φ < π/2`, `c < p < 1` and
`|p| < R₂`. -/
theorem starConvex_notchRegion {R₂ φ c p : ℝ} (hφ0 : 0 < φ) (hφ2 : φ < Real.pi / 2)
    (hcp : c < p) (hp1 : p < 1) (hpR : |p| < R₂) :
    StarConvex ℝ ((p : ℝ) : ℂ) (notchRegion R₂ φ c) := by
  refine StarConvex.inter ?_ (starConvex_deltaDomain_real hφ0 hφ2 hp1 hpR)
  refine Convex.starConvex ?_ ?_
  · exact convex_halfSpace_re_gt c
  · change c < ((p : ℝ) : ℂ).re
    rwa [Complex.ofReal_re]

/-- **Cauchy's theorem on the near-notch region.** A closed piecewise `C¹` contour lying to the
right of `Re z = c` and inside the Δ-domain integrates a function holomorphic on that part of the
Δ-domain to zero; for `0 ≤ c` the function may have a pole at the origin, because the origin is not
in the region. Here `0 < φ < π/2`, and `p` is a real number with `c < p < 1` and `|p| < R₂`. -/
theorem contourIntegral_eq_zero_of_notchRegion {R₂ φ c p : ℝ} (hφ0 : 0 < φ)
    (hφ2 : φ < Real.pi / 2) (hcp : c < p) (hp1 : p < 1) (hpR : |p| < R₂) {a : ℂ}
    {γ : Path a a} (hγ : γ.IsPwC1) (hγs : ∀ t, γ t ∈ notchRegion R₂ φ c)
    (hf : DifferentiableOn ℂ f (notchRegion R₂ φ c)) : contourIntegral γ f = 0 :=
  contourIntegral_eq_zero_of_starConvex (starConvex_notchRegion hφ0 hφ2 hcp hp1 hpR)
    (isOpen_notchRegion hφ0 (by linarith [Real.pi_pos])) hf hγ hγs

/-! ### The Δ-annulus -/

/-- The **Δ-annulus** `{r₂ < |z|} ∩ Δ(R₂, φ)`: the Δ-domain with a closed disc about the
origin removed. It is the region on which the integrand of a coefficient integral —
holomorphic on the Δ-domain except for a pole at the origin — is holomorphic. -/
def deltaAnnulus (r₂ R₂ φ : ℝ) : Set ℂ := {z : ℂ | r₂ < ‖z‖} ∩ deltaDomain R₂ φ

/-- **The cone criterion in coordinates.** If the angle of `(x, y)` to the positive real axis
exceeds `φ` — written as `x sin φ < |y| cos φ`, which is `tan`-free and covers `x ≤ 0` — then
`x < ‖(x, y)‖ cos φ`. Here `cos φ` and `sin φ` are positive. -/
theorem lt_norm_mul_cos {x y N c s : ℝ} (hc : 0 < c) (hs : 0 < s) (hs2 : s ^ 2 = 1 - c ^ 2)
    (hN : 0 ≤ N) (hN2 : N ^ 2 = x ^ 2 + y ^ 2) (h : x * s < |y| * c) : x < N * c := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · exact lt_of_lt_of_le hx (by positivity)
  · rw [hx, zero_mul] at h
    have hy0 : 0 < |y| := by nlinarith [abs_nonneg y]
    have hN0 : 0 < N := by nlinarith [sq_abs y, sq_nonneg x]
    rw [hx]
    exact mul_pos hN0 hc
  · have h1 : x ^ 2 * s ^ 2 < y ^ 2 * c ^ 2 := by
      nlinarith [mul_pos hx hs, sq_abs y, abs_nonneg y]
    have h2 : x ^ 2 < (N * c) ^ 2 := by
      rw [mul_pow, hN2]
      nlinarith [h1, hs2]
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) h2

/-- **Points of modulus `ρ` at an angle bounded away from the notch's axis lie in the Δ-domain.**
The notch is a convex cone with apex `1` about the positive real axis, and `1` lies on that axis, so
the cone is contained in the sector `|arg z| ≤ φ` seen from the origin. Here `0 < φ < π/2`,
`0 < ρ < R₂` and `φ < θ < 2π − φ`. -/
theorem circleMap_zero_mem_deltaDomain {R₂ φ ρ θ : ℝ} (hφ0 : 0 < φ) (hφ2 : φ < Real.pi / 2)
    (hρ : 0 < ρ) (hρR : ρ < R₂) (h1 : φ < θ) (h2 : θ < 2 * Real.pi - φ) :
    circleMap 0 ρ θ ∈ deltaDomain R₂ φ := by
  have hφπ : φ < Real.pi := by linarith [Real.pi_pos]
  have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ2⟩
  have hsin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 hφπ
  have hs2 : Real.sin φ ^ 2 = 1 - Real.cos φ ^ 2 := by
    have := Real.sin_sq_add_cos_sq φ
    linarith
  have hnorm : ‖circleMap 0 ρ θ‖ = ρ := by
    rw [norm_circleMap_zero, abs_of_pos hρ]
  have hre : (circleMap 0 ρ θ - 1).re = ρ * Real.cos θ - 1 := by
    rw [Complex.sub_re, Complex.one_re, circleMap_zero_re]
  have him : (circleMap 0 ρ θ - 1).im = ρ * Real.sin θ := by
    rw [Complex.sub_im, Complex.one_im, circleMap_zero_im, sub_zero]
  rw [mem_deltaDomain_iff hφ0 hφπ]
  refine ⟨by rw [hnorm]; exact hρR, ?_⟩
  rw [hre]
  refine lt_norm_mul_cos (y := ρ * Real.sin θ) hcos hsin hs2 (norm_nonneg _) ?_ ?_
  · rw [sq_norm_eq_re_sq_add_im_sq, hre, him]
  · rcases le_or_gt θ Real.pi with hcase | hcase
    · have hsinθ : 0 ≤ Real.sin θ :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hcase
      have habs : |ρ * Real.sin θ| = ρ * Real.sin θ :=
        abs_of_nonneg (mul_nonneg hρ.le hsinθ)
      have hd : 0 ≤ Real.sin (θ - φ) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      rw [Real.sin_sub] at hd
      rw [habs]
      nlinarith [mul_nonneg hρ.le hd, hsin]
    · have hs0 : 0 ≤ Real.sin (θ - Real.pi) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      rw [Real.sin_sub_pi] at hs0
      have hsinθ : Real.sin θ ≤ 0 := by linarith
      have habs : |ρ * Real.sin θ| = -(ρ * Real.sin θ) :=
        abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hρ.le hsinθ)
      have hd : 0 ≤ Real.sin (θ + φ - Real.pi) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      rw [Real.sin_sub_pi, Real.sin_add] at hd
      rw [habs]
      nlinarith [mul_le_mul_of_nonneg_left hd hρ.le, hsin]

/-- **The closed annular sector of angles `[δ, 2π − δ]` lies in the Δ-annulus**, as soon as the gap
angle `δ` exceeds the notch's half-angle `φ`. Here `0 < φ < π/2` and the radius `ρ` satisfies
`0 ≤ r₂ < ρ < R₂`. -/
theorem circleMap_mem_deltaAnnulus {r₂ R₂ φ δ ρ θ : ℝ} (hφ0 : 0 < φ) (hφ2 : φ < Real.pi / 2)
    (hφδ : φ < δ) (hr₂ : 0 ≤ r₂) (hr : r₂ < ρ) (hR : ρ < R₂) (h1 : δ ≤ θ)
    (h2 : θ ≤ 2 * Real.pi - δ) : circleMap 0 ρ θ ∈ deltaAnnulus r₂ R₂ φ := by
  have hρ0 : 0 < ρ := lt_of_le_of_lt hr₂ hr
  refine ⟨?_, circleMap_zero_mem_deltaDomain hφ0 hφ2 hρ0 hR (by linarith) (by linarith)⟩
  change r₂ < ‖circleMap 0 ρ θ‖
  rw [norm_circleMap_zero, abs_of_pos hρ0]
  exact hr

/-! ### The keyhole with the notch clamp -/

/-- The angle of the extra half-plane used to keep the `k`-th sub-sector of the Δ-keyhole off the
**notch**: the mid-angle, clamped into `[π/2 + φ, 3π/2 − φ]`. The clamp is narrower than
`Complex.keyAngle`'s `[π/2, 3π/2]` by exactly the notch's half-angle at each end; that is what makes
the half-plane miss the whole cone rather than only the slit. -/
def notchAngle (φ δ : ℝ) (n k : ℕ) : ℝ :=
  max (Real.pi / 2 + φ) (min (3 * Real.pi / 2 - φ)
    ((subAngle δ (2 * Real.pi - δ) n k + subAngle δ (2 * Real.pi - δ) n (k + 1)) / 2))

/-- The clamped angle lies in `[π/2 + φ, 3π/2 − φ]`, for `φ < π/2`. -/
theorem notchAngle_mem {φ : ℝ} (hφ2 : φ < Real.pi / 2) (δ : ℝ) (n k : ℕ) :
    Real.pi / 2 + φ ≤ notchAngle φ δ n k ∧ notchAngle φ δ n k ≤ 3 * Real.pi / 2 - φ :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- The neighbourhood of the `k`-th sub-sector of the Δ-keyhole. -/
def notchNbhd (r₂ R₂ φ δ : ℝ) (n k : ℕ) : Set ℂ :=
  sectorNbhd 0 r₂ R₂ δ (2 * Real.pi - δ) n k ∩
    halfPlane 0 (circleMap 0 1 (notchAngle φ δ n k)) 0

/-- The neighbourhood is open. -/
theorem isOpen_notchNbhd (r₂ R₂ φ δ : ℝ) (n k : ℕ) : IsOpen (notchNbhd r₂ R₂ φ δ n k) :=
  (isOpen_sectorNbhd _ _ _ _ _ _ _).inter (isOpen_halfPlane _ _ _)

/-- The neighbourhood is convex. -/
theorem convex_notchNbhd (r₂ R₂ φ δ : ℝ) (n k : ℕ) : Convex ℝ (notchNbhd r₂ R₂ φ δ n k) :=
  (convex_sectorNbhd _ _ _ _ _ _ _).inter (convex_halfPlane _ _ _)

/-- **The neighbourhood misses the notch.** Its normal makes an angle of at least `π/2 + φ`
with the positive real axis, so the half-plane it cuts out is contained in the sector
`φ < arg z < 2π − φ`, which the notch's cone never meets. -/
theorem notchNbhd_subset {r₂ R₂ φ : ℝ} (hφ0 : 0 < φ) (hφ2 : φ < Real.pi / 2) (δ : ℝ)
    (n k : ℕ) : notchNbhd r₂ R₂ φ δ n k ⊆ deltaAnnulus r₂ R₂ φ := by
  rintro z ⟨hz₁, hz₂⟩
  have hφπ : φ < Real.pi := by linarith [Real.pi_pos]
  have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ2⟩
  have hsin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 hφπ
  have hs2 : Real.sin φ ^ 2 = 1 - Real.cos φ ^ 2 := by
    have := Real.sin_sq_add_cos_sq φ
    linarith
  have hsec := sectorNbhd_subset 0 r₂ R₂ δ (2 * Real.pi - δ) n k hz₁
  simp only [sub_zero] at hsec
  obtain ⟨hnorm, hball⟩ := hsec
  have hR₂ : ‖z‖ < R₂ := by
    rw [mem_ball, dist_eq_norm, sub_zero] at hball
    exact hball
  refine ⟨hnorm, ?_⟩
  rw [mem_deltaDomain_iff hφ0 hφπ]
  refine ⟨hR₂, ?_⟩
  set a : ℝ := notchAngle φ δ n k with ha
  obtain ⟨ha1, ha2⟩ := notchAngle_mem hφ2 δ n k
  set b : ℝ := a - Real.pi / 2 with hb
  have hab : a = b + Real.pi / 2 := by rw [hb]; ring
  have hb1 : φ ≤ b := by rw [hb]; linarith
  have hb2 : b ≤ Real.pi - φ := by rw [hb]; linarith
  have hca : Real.cos a = -Real.sin b := by
    rw [hab, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
  have hsa : Real.sin a = Real.cos b := by
    rw [hab, Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
  have hlt : 0 < (circleMap 0 1 a).re * (z - 0).re + (circleMap 0 1 a).im * (z - 0).im := hz₂
  have hcr : (circleMap 0 1 a).re = Real.cos a := by rw [circleMap_zero_re]; ring
  have hci : (circleMap 0 1 a).im = Real.sin a := by rw [circleMap_zero_im]; ring
  rw [hcr, hci, sub_zero, hca, hsa] at hlt
  have hsb : Real.sin φ ≤ Real.sin b := by
    have h1 : Real.sin b = Real.cos (b - Real.pi / 2) := by
      rw [Real.cos_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
    have h2 : Real.sin φ = Real.cos (Real.pi / 2 - φ) := (Real.cos_pi_div_two_sub φ).symm
    rw [h1, h2, ← Real.cos_abs (b - Real.pi / 2)]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) ?_
    rw [abs_le]
    constructor <;> linarith
  have hcb : |Real.cos b| ≤ Real.cos φ := by
    have h1 : Real.cos b ≤ Real.cos φ :=
      Real.cos_le_cos_of_nonneg_of_le_pi hφ0.le (by linarith) hb1
    have h2 : Real.cos (Real.pi - b) ≤ Real.cos φ :=
      Real.cos_le_cos_of_nonneg_of_le_pi hφ0.le (by linarith) (by linarith)
    rw [Real.cos_pi_sub] at h2
    rw [abs_le]
    constructor <;> linarith
  have hre : (z - 1).re = z.re - 1 := by rw [Complex.sub_re, Complex.one_re]
  have him : (z - 1).im = z.im := by rw [Complex.sub_im, Complex.one_im, sub_zero]
  rw [hre]
  refine lt_norm_mul_cos (y := z.im) hcos hsin hs2 (norm_nonneg _) ?_ ?_
  · rw [sq_norm_eq_re_sq_add_im_sq, hre, him]
  · have h3 : Real.cos b * z.im ≤ |Real.cos b| * |z.im| :=
      (le_abs_self _).trans (le_of_eq (abs_mul _ _))
    have h4 : |Real.cos b| * |z.im| ≤ Real.cos φ * |z.im| :=
      mul_le_mul_of_nonneg_right hcb (abs_nonneg _)
    have hkey : z.re * Real.sin φ ≤ |z.im| * Real.cos φ := by
      rcases le_or_gt 0 z.re with hre0 | hre0
      · nlinarith [mul_le_mul_of_nonneg_right hsb hre0]
      · nlinarith [mul_neg_of_neg_of_pos hre0 hsin, mul_nonneg (abs_nonneg z.im) hcos.le]
    nlinarith [hkey, hsin]

/-- **Membership of the `k`-th Δ-keyhole sub-sector in its convex neighbourhood.** The three cases
are the sub-sector lying above the notch, straddling the angle `π`, and lying below the notch; the
two clamped cases are where the extra half-plane's narrower angle is used. Here `0 < n`, `0 ≤ r₂`,
`0 < r`, `R < R₂`, `0 < φ < π/2`, `φ < δ < π`, the half-width `(π − δ)/n` is at most `π/3`, and
`r₂ < r·cos((π − δ)/n)`. -/
theorem circleMap_mem_notchNbhd {r₂ R₂ r R φ δ : ℝ} {n : ℕ} (hn : 0 < n) (hr₂ : 0 ≤ r₂)
    (h0r : 0 < r) (hR₂ : R < R₂) (hφ0 : 0 < φ) (hφ2 : φ < Real.pi / 2) (hφδ : φ < δ)
    (hδπ : δ < Real.pi) (hhwsmall : (Real.pi - δ) / n ≤ Real.pi / 3)
    (hcos' : r₂ < r * Real.cos ((Real.pi - δ) / n)) :
    ∀ k < n, ∀ ρ ∈ Icc r R, ∀ θ ∈ Icc (subAngle δ (2 * Real.pi - δ) n k)
      (subAngle δ (2 * Real.pi - δ) n (k + 1)), circleMap 0 ρ θ ∈ notchNbhd r₂ R₂ φ δ n k := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hhw : (2 * Real.pi - δ - δ) / (2 * n) = (Real.pi - δ) / n := by field_simp; ring
  have hhwpi : (Real.pi - δ) / n ≤ Real.pi := hhwsmall.trans (by linarith [Real.pi_pos])
  intro k _ ρ hρ θ hθ
  have hρ0 : 0 < ρ := lt_of_lt_of_le h0r hρ.1
  have hsector : circleMap 0 ρ θ ∈ sectorNbhd 0 r₂ R₂ δ (2 * Real.pi - δ) n k := by
    refine circleMap_mem_sectorNbhd hr₂ h0r hρ.1 (lt_of_le_of_lt hρ.2 hR₂) hθ ?_ ?_
    · rw [hhw]; exact hhwpi
    · rw [hhw]; exact hcos'
  refine ⟨hsector, ?_⟩
  set m : ℝ := (subAngle δ (2 * Real.pi - δ) n k + subAngle δ (2 * Real.pi - δ) n (k + 1)) / 2
    with hm
  set d : ℝ := (2 * Real.pi - δ - δ) / n with hdef
  have hsk : subAngle δ (2 * Real.pi - δ) n k = δ + (k : ℝ) * d := rfl
  have hsk1 : subAngle δ (2 * Real.pi - δ) n (k + 1) = δ + (k : ℝ) * d + d := by
    simp only [subAngle, hdef]; push_cast; ring
  have hmv : m = δ + (k : ℝ) * d + d / 2 := by rw [hm, hsk, hsk1]; ring
  have hd2 : d / 2 = (Real.pi - δ) / n := by rw [hdef]; field_simp; ring
  have h1 : δ + (k : ℝ) * d ≤ θ := hsk ▸ hθ.1
  have h2 : θ ≤ δ + (k : ℝ) * d + d := hsk1 ▸ hθ.2
  have habs : |θ - m| ≤ (Real.pi - δ) / n := by
    rw [abs_le, hmv, ← hd2]
    constructor <;> linarith
  have habs' := abs_le.mp habs
  have hd0 : (0 : ℝ) ≤ d := by
    rw [hdef]
    exact div_nonneg (by linarith) hnR.le
  have hθlo : δ ≤ θ := by
    have hkd : (0 : ℝ) ≤ (k : ℝ) * d := mul_nonneg (Nat.cast_nonneg k) hd0
    linarith
  have hθhi : θ ≤ 2 * Real.pi - δ := by
    have hkn : ((k : ℝ) + 1) * d ≤ (n : ℝ) * d := by
      have hk : ((k : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt ‹k < n›
      nlinarith
    have hnd : (n : ℝ) * d = 2 * Real.pi - δ - δ := by rw [hdef]; field_simp
    nlinarith
  have hkey : 0 < ρ * Real.cos (θ - notchAngle φ δ n k) := by
    rcases lt_or_ge m (Real.pi / 2 + φ) with hcase | hcase
    · have hw : notchAngle φ δ n k = Real.pi / 2 + φ := by
        rw [notchAngle, ← hm, min_eq_right (by linarith : m ≤ 3 * Real.pi / 2 - φ),
          max_eq_left hcase.le]
      rw [hw]
      refine mul_pos hρ0 (Real.cos_pos_of_mem_Ioo ⟨by linarith, ?_⟩)
      linarith [Real.pi_pos, habs'.2, hhwsmall]
    · rcases le_or_gt m (3 * Real.pi / 2 - φ) with hcase2 | hcase2
      · have hw : notchAngle φ δ n k = m := by
          rw [notchAngle, ← hm, min_eq_right hcase2, max_eq_right hcase]
        rw [hw]
        have hval : r₂ < ρ * Real.cos (θ - m) := by
          have hmm : (subAngle δ (2 * Real.pi - δ) n k
            + subAngle δ (2 * Real.pi - δ) n (k + 1)) / 2 = m := hm.symm
          have hcrit := hsector.1
          rw [halfPlane, mem_ofPred_eq] at hcrit
          have hre : (circleMap 0 1 ((subAngle δ (2 * Real.pi - δ) n k
              + subAngle δ (2 * Real.pi - δ) n (k + 1)) / 2)).re = Real.cos m := by
            rw [circleMap_zero_re, hmm]; ring
          have him : (circleMap 0 1 ((subAngle δ (2 * Real.pi - δ) n k
              + subAngle δ (2 * Real.pi - δ) n (k + 1)) / 2)).im = Real.sin m := by
            rw [circleMap_zero_im, hmm]; ring
          rw [hre, him, sub_zero, circleMap_zero_re, circleMap_zero_im] at hcrit
          have hexp : Real.cos m * (ρ * Real.cos θ) + Real.sin m * (ρ * Real.sin θ)
              = ρ * Real.cos (θ - m) := by rw [Real.cos_sub]; ring
          rw [hexp] at hcrit
          exact hcrit
        linarith
      · have hw : notchAngle φ δ n k = 3 * Real.pi / 2 - φ := by
          rw [notchAngle, ← hm, min_eq_left hcase2.le, max_eq_right (by linarith)]
        rw [hw]
        refine mul_pos hρ0 (Real.cos_pos_of_mem_Ioo ⟨?_, by linarith⟩)
        linarith [Real.pi_pos, habs'.1, hhwsmall]
  exact circleMap_mem_halfPlane hkey

/-- **The Δ-keyhole deformation.** If `f` is holomorphic on the Δ-annulus and the keyhole's gap
angle `δ` exceeds the notch's half-angle `φ`, its integral around the keyhole contour vanishes. This
is `Complex.contourIntegral_keyholePath_eq_zero` with the slit replaced by the whole notch, at the
cost of the narrower clamp. Here `0 ≤ r₂ < r ≤ R < R₂`, `0 < φ < π/2` and `δ < π`. -/
theorem contourIntegral_keyholePath_eq_zero_of_delta {r R r₂ R₂ φ δ : ℝ} (hr₂ : 0 ≤ r₂)
    (h₂r : r₂ < r) (hrR : r ≤ R) (hR₂ : R < R₂) (hφ0 : 0 < φ) (hφ2 : φ < Real.pi / 2)
    (hφδ : φ < δ) (hδπ : δ < Real.pi)
    (hf : DifferentiableOn ℂ f (deltaAnnulus r₂ R₂ φ)) :
    contourIntegral (keyholePath r R δ) f = 0 := by
  have h0r : 0 < r := lt_of_le_of_lt hr₂ h₂r
  have hδ : 0 < δ := lt_trans hφ0 hφδ
  have hαβ : δ ≤ 2 * Real.pi - δ := by linarith
  obtain ⟨n, hn3, hcos⟩ := exists_fine_subdivision h₂r
  have hn : 0 < n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn3R : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have hhwle : (Real.pi - δ) / n ≤ Real.pi / n := by
    gcongr
    linarith
  have hhw0 : 0 ≤ (Real.pi - δ) / n := by positivity
  have hhwsmall : (Real.pi - δ) / n ≤ Real.pi / 3 := by
    rw [div_le_div_iff₀ hnR (by norm_num : (0:ℝ) < 3)]
    nlinarith [Real.pi_pos]
  have hcos' : r₂ < r * Real.cos ((Real.pi - δ) / n) := by
    have hmono : Real.cos (Real.pi / n) ≤ Real.cos ((Real.pi - δ) / n) := by
      refine Real.cos_le_cos_of_nonneg_of_le_pi hhw0 ?_ hhwle
      rw [div_le_iff₀ hnR]; nlinarith [Real.pi_pos]
    nlinarith [hcos, h0r, hmono]
  have hVmem : ∀ ρ ∈ Icc r R, ∀ θ ∈ Icc δ (2 * Real.pi - δ),
      circleMap 0 ρ θ ∈ deltaAnnulus r₂ R₂ φ := fun ρ hρ θ hθ ↦
    circleMap_mem_deltaAnnulus hφ0 hφ2 hφδ hr₂ (lt_of_lt_of_le h₂r hρ.1)
      (lt_of_le_of_lt hρ.2 hR₂) hθ.1 hθ.2
  have hmem := circleMap_mem_notchNbhd (φ := φ) hn hr₂ h0r hR₂ hφ0 hφ2 hφδ hδπ hhwsmall
    hcos'
  have hmain := contourIntegral_arc_sub_arc (c := (0 : ℂ)) (r := r) (R := R) (f := f) hn hrR hαβ
    (notchNbhd r₂ R₂ φ δ n) (fun k ↦ convex_notchNbhd _ _ _ _ _ _)
    (fun k ↦ isOpen_notchNbhd _ _ _ _ _ _)
    (fun k ↦ hf.mono (notchNbhd_subset hφ0 hφ2 _ _ _)) hmem
  have hdec := contourIntegral_sectorPath (c := (0 : ℂ)) (f := f) hrR hαβ hf.continuousOn
    hVmem
  have hrev : contourIntegral (Path.segment (circleMap 0 r δ) (circleMap 0 R δ)) f
      = -contourIntegral (Path.segment (circleMap 0 R δ) (circleMap 0 r δ)) f := by
    rw [← Path.segment_symm, contourIntegral_symm]
  rw [keyholePath, hdec, hrev]
  rw [sub_eq_iff_eq_add] at hmain
  rw [hmain]
  abel

/-! ### Splitting arcs and circles -/

omit [CompleteSpace E] in
/-- The contour integral over a segment depends only on its endpoints, so a segment written
with a `2π`-shifted angle may be traded for the unshifted one. -/
theorem contourIntegral_segment_congr {x y x' y' : ℂ} (hx : x = x') (hy : y = y')
    (f : ℂ → E) : contourIntegral (Path.segment x y) f
      = contourIntegral (Path.segment x' y') f := by
  subst hx
  subst hy
  rfl

omit [CompleteSpace E] in
/-- The integrand of an arc integral is continuous, hence interval integrable, when `f` is
continuous on a set containing the arc. -/
theorem intervalIntegrable_circleMap {c : ℂ} {ρ a b : ℝ} {V : Set ℂ} {f : ℂ → E}
    (hf : ContinuousOn f V) (hmem : ∀ θ ∈ uIcc a b, circleMap c ρ θ ∈ V) :
    IntervalIntegrable (fun θ ↦ deriv (circleMap c ρ) θ • f (circleMap c ρ θ)) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  simp only [deriv_circleMap]
  refine ContinuousOn.smul (Continuous.continuousOn ?_)
    (hf.comp (continuous_circleMap c ρ).continuousOn hmem)
  unfold circleMap
  fun_prop

omit [CompleteSpace E] in
/-- Adjacent arcs of the same centre and radius add, when `f` is continuous on a set containing
both. -/
theorem contourIntegral_arc_add {c : ℂ} {ρ α β γ : ℝ} {V : Set ℂ} {f : ℂ → E}
    (hf : ContinuousOn f V) (h1 : ∀ θ ∈ uIcc α β, circleMap c ρ θ ∈ V)
    (h2 : ∀ θ ∈ uIcc β γ, circleMap c ρ θ ∈ V) :
    contourIntegral (Path.arc c ρ α β) f + contourIntegral (Path.arc c ρ β γ) f
      = contourIntegral (Path.arc c ρ α γ) f := by
  rw [contourIntegral_arc, contourIntegral_arc, contourIntegral_arc]
  exact intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_circleMap hf h1) (intervalIntegrable_circleMap hf h2)

omit [CompleteSpace E] in
/-- **The circle splits at the angles `±ψ`**, for `f` continuous on a set that holds the circle. The
second arc crosses the angle `2π`, which is where the `2π`-periodicity of `circleMap` is used. -/
theorem contourIntegral_circle_split {ρ ψ : ℝ} {V : Set ℂ} {f : ℂ → E} (hf : ContinuousOn f V)
    (hmem : ∀ θ : ℝ, circleMap 0 ρ θ ∈ V) :
    contourIntegral (Path.circle 0 ρ) f
      = contourIntegral (Path.arc 0 ρ ψ (2 * Real.pi - ψ)) f
        + contourIntegral (Path.arc 0 ρ (2 * Real.pi - ψ) (2 * Real.pi + ψ)) f := by
  have hI : ∀ a b : ℝ, IntervalIntegrable
      (fun θ ↦ deriv (circleMap 0 ρ) θ • f (circleMap 0 ρ θ)) volume a b :=
    fun a b ↦ intervalIntegrable_circleMap hf (fun θ _ ↦ hmem θ)
  have hper : Function.Periodic
      (fun θ ↦ deriv (circleMap 0 ρ) θ • f (circleMap 0 ρ θ)) (2 * Real.pi) := by
    intro θ
    simp only [deriv_circleMap]
    rw [periodic_circleMap 0 ρ θ]
  rw [contourIntegral_circle, ← contourIntegral_arc_full, contourIntegral_arc,
    contourIntegral_arc, contourIntegral_arc,
    intervalIntegral.integral_add_adjacent_intervals (hI ψ (2 * Real.pi - ψ))
      (hI (2 * Real.pi - ψ) (2 * Real.pi + ψ))]
  have hsh : (2 : ℝ) * Real.pi + ψ = ψ + 2 * Real.pi := by ring
  rw [hsh, hper.intervalIntegral_add_eq ψ 0]
  norm_num

/-- **Points of the open unit disc lie in the Δ-domain** (for `0 < φ < π/2`, and when also
`‖z‖ < R₂`): their real part is below `1`, while the notch's points have real part at least
`1`. -/
theorem mem_deltaDomain_of_norm_lt_one {R₂ φ : ℝ} (hφ0 : 0 < φ) (hφ2 : φ < Real.pi / 2)
    {z : ℂ} (h1 : ‖z‖ < 1) (h2 : ‖z‖ < R₂) : z ∈ deltaDomain R₂ φ := by
  have hφπ : φ < Real.pi := by linarith [Real.pi_pos]
  have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ2⟩
  rw [mem_deltaDomain_iff hφ0 hφπ]
  refine ⟨h2, ?_⟩
  have hre : (z - 1).re = z.re - 1 := by rw [Complex.sub_re, Complex.one_re]
  have h3 : z.re ≤ ‖z‖ := Complex.re_le_norm z
  rw [hre]
  nlinarith [norm_nonneg (z - 1), hcos]

/-- A segment whose endpoints have real part above `c` stays in that half-plane. -/
theorem segment_mem_re_gt {x y : ℂ} {c : ℝ} (hx : c < x.re) (hy : c < y.re) :
    ∀ t, Path.segment x y t ∈ {z : ℂ | c < z.re} := by
  intro t
  refine (convex_halfSpace_re_gt c).segment_subset hx hy ?_
  rw [← Path.range_segment]
  exact mem_range_self t

/-! ### The near-notch leftover contour -/

/-- **The intersection angle is at most the edge angle `φ'`.** The edge ray leaves `1` at angle
`φ'`, and `1` is on the far side of the origin, so the ray is seen from the origin under an angle no
larger. Here `1 < R` and `0 < φ' < π/2`. -/
theorem deltaAngle_le {R φ' : ℝ} (hR : 1 < R) (hφ'0 : 0 < φ') (hφ'2 : φ' < Real.pi / 2) :
    deltaAngle R φ' ≤ φ' := by
  have hRpos : (0 : ℝ) < R := by linarith
  have ht := deltaRadius_pos hR hφ'0 hφ'2
  have hkey := circleMap_deltaAngle (φ' := φ') hR
  have hre : R * Real.cos (deltaAngle R φ') = 1 + deltaRadius R φ' * Real.cos φ' := by
    have h := congrArg Complex.re hkey
    rwa [circleMap_zero_re, circleMap_re, Complex.one_re] at h
  have him : R * Real.sin (deltaAngle R φ') = deltaRadius R φ' * Real.sin φ' := by
    have h := congrArg Complex.im hkey
    rwa [circleMap_zero_im, circleMap_im, Complex.one_im, zero_add] at h
  have hsφ : 0 < Real.sin φ' := Real.sin_pos_of_pos_of_lt_pi hφ'0 (by linarith [Real.pi_pos])
  have hpos : 0 < Real.sin (φ' - deltaAngle R φ') := by
    have hs : Real.sin (φ' - deltaAngle R φ')
        = (Real.sin φ' * (R * Real.cos (deltaAngle R φ'))
          - Real.cos φ' * (R * Real.sin (deltaAngle R φ'))) / R := by
      rw [Real.sin_sub]; field_simp
    rw [hs, hre, him]
    have hnum : Real.sin φ' * (1 + deltaRadius R φ' * Real.cos φ')
        - Real.cos φ' * (deltaRadius R φ' * Real.sin φ') = Real.sin φ' := by ring
    rw [hnum]
    positivity
  by_contra hcon
  rw [not_le] at hcon
  have hδπ := (deltaAngle_mem hR hφ'0 hφ'2).2
  have h3 : 0 ≤ Real.sin (deltaAngle R φ' - φ') :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  rw [show deltaAngle R φ' - φ' = -(φ' - deltaAngle R φ') by ring, Real.sin_neg] at h3
  linarith

/-- **The near-notch leftover contour.** It is the boundary of the region left over when the
Δ-keyhole of gap angle `φ'` is removed from the region between the coefficient circle and the
Δ-contour: the two outer arcs between the intersection angle and `±φ'`, the two radial
segments at `±φ'`, the short inner arc across the positive real axis, and the Δ-contour's own
notch-edge segments and small circle. -/
def notchLeftoverPath (r R ε φ' : ℝ) :
    Path (circleMap 0 R (deltaAngle R φ')) (circleMap 0 R (deltaAngle R φ')) :=
  ((((((Path.arc 0 R (deltaAngle R φ') φ').trans
    (Path.segment (circleMap 0 R φ') (circleMap 0 r (2 * Real.pi + φ')))).trans
    (Path.arc 0 r (2 * Real.pi - φ') (2 * Real.pi + φ')).symm).trans
    (Path.segment (circleMap 0 r (2 * Real.pi - φ'))
      (circleMap 0 R (2 * Real.pi - φ')))).trans
    (Path.arc 0 R (2 * Real.pi - φ') (2 * Real.pi - deltaAngle R φ'))).trans
    (Path.segment (circleMap 0 R (2 * Real.pi - deltaAngle R φ'))
      (circleMap 1 ε (2 * Real.pi - φ')))).trans
    ((Path.arc 1 ε φ' (2 * Real.pi - φ')).symm.trans
      (Path.segment (circleMap 1 ε φ') (circleMap 0 R (deltaAngle R φ'))))

/-- The leftover contour is a closed piecewise `C¹` path. -/
theorem isPwC1_notchLeftoverPath (r R ε φ' : ℝ) : (notchLeftoverPath r R ε φ').IsPwC1 :=
  ((((((Path.isPwC1_arc _ _ _ _).trans (Path.isPwC1_segment _ _)).trans
    ((Path.isC1_arc _ _ _ _).symm).isPwC1).trans (Path.isPwC1_segment _ _)).trans
    (Path.isPwC1_arc _ _ _ _)).trans (Path.isPwC1_segment _ _)).trans
    (((Path.isC1_arc _ _ _ _).symm).isPwC1.trans (Path.isPwC1_segment _ _))

/-- **Every point of the leftover contour lies in the notch region** of a cut `c` with
`c < r cos φ'` (the inner arc) and `c < 1 − ε` (the small circle); for `0 ≤ c` that region misses
the origin (`Complex.zero_notMem_notchRegion`). Here `1 < R < R₂`, `0 < ε`, `1 + ε < R`, `0 < r < 1`
and `0 < φ < φ' < π/2`. -/
theorem notchLeftoverPath_mem {R₂ R r ε φ φ' c : ℝ} (hR : 1 < R) (hRR₂ : R < R₂) (hε : 0 < ε)
    (hε1 : 1 + ε < R) (hr0 : 0 < r) (hr1 : r < 1) (hφ0 : 0 < φ)
    (hφφ' : φ < φ') (hφ'2 : φ' < Real.pi / 2) (hcr : c < r * Real.cos φ') (hcε : c < 1 - ε) :
    ∀ t, notchLeftoverPath r R ε φ' t ∈ notchRegion R₂ φ c := by
  have hrR : r ≤ R := hr1.le.trans hR.le
  have hφ'0 : 0 < φ' := lt_trans hφ0 hφφ'
  have hφ'π : φ' ≤ Real.pi := by linarith [Real.pi_pos]
  have hφ2 : φ < Real.pi / 2 := by linarith
  have hcosφ' : 0 < Real.cos φ' := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ'2⟩
  have hcos1 : Real.cos φ' ≤ 1 := Real.cos_le_one φ'
  have hδ0 := (deltaAngle_mem hR hφ'0 hφ'2).1
  have hδφ' := deltaAngle_le hR hφ'0 hφ'2
  have hRc : c < R * Real.cos φ' := by nlinarith
  have hc1 : c < 1 := by nlinarith
  have hle : φ' ≤ 2 * Real.pi - φ' := by linarith [Real.pi_pos]
  have hpieces := deltaHankelPath_pieces_mem (R₂ := R₂) hR hRR₂ hε hε1 hφ0 hφφ' hφ'2
  have hmemD : ∀ ρ ∈ Icc r R, ∀ ψ ∈ Icc φ' (2 * Real.pi - φ'),
      circleMap 0 ρ ψ ∈ deltaDomain R₂ φ := by
    intro ρ hρ ψ hψ
    exact circleMap_zero_mem_deltaDomain hφ0 hφ2 (lt_of_lt_of_le hr0 hρ.1)
      (lt_of_le_of_lt hρ.2 hRR₂) (by linarith [hψ.1]) (by linarith [hψ.2])
  -- the outer arc from the intersection angle up to the notch edge
  have hA : ∀ t, Path.arc 0 R (deltaAngle R φ') φ' t ∈ notchRegion R₂ φ c := by
    intro t
    obtain ⟨θ, hθ, hz⟩ := Path.range_arc_subset 0 R hδφ' (mem_range_self t)
    rw [← hz]
    have hcosθ : Real.cos φ' ≤ Real.cos θ :=
      Real.cos_le_cos_of_abs_le hφ'π (abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩)
    refine ⟨?_, circleMap_outer_mem_deltaDomain hR hRR₂ hφ0 hφφ' hφ'2 hθ.1
      (by linarith [hθ.2, Real.pi_pos])⟩
    change c < (circleMap 0 R θ).re
    rw [circleMap_zero_re]
    nlinarith
  -- the radial segment at angle φ', written with a 2π-shifted inner endpoint
  have hshift : circleMap 0 r (2 * Real.pi + φ') = circleMap 0 r φ' := by
    rw [show 2 * Real.pi + φ' = φ' + 2 * Real.pi by ring]
    exact periodic_circleMap 0 r φ'
  have hB' : ∀ t, Path.segment (circleMap 0 R φ') (circleMap 0 r φ') t
      ∈ notchRegion R₂ φ c := by
    intro t
    refine ⟨segment_mem_re_gt ?_ ?_ t, (seg_mem_of_mem hrR ⟨le_rfl, hle⟩ hmemD).1 t⟩
    · show c < (circleMap 0 R φ').re
      rw [circleMap_zero_re]
      exact hRc
    · show c < (circleMap 0 r φ').re
      rw [circleMap_zero_re]
      exact hcr
  have hB : ∀ t, Path.segment (circleMap 0 R φ') (circleMap 0 r (2 * Real.pi + φ')) t
      ∈ notchRegion R₂ φ c := by rw [hshift]; exact hB'
  -- the short inner arc across the positive real axis
  have hCarc : ∀ t, Path.arc 0 r (2 * Real.pi - φ') (2 * Real.pi + φ') t
      ∈ notchRegion R₂ φ c := by
    intro t
    obtain ⟨θ, hθ, hz⟩ := Path.range_arc_subset (θ₀ := 2 * Real.pi - φ')
      (θ₁ := 2 * Real.pi + φ') 0 r (by linarith) (mem_range_self t)
    rw [← hz]
    have hcosθ : Real.cos φ' ≤ Real.cos θ := by
      have h : Real.cos φ' ≤ Real.cos (θ - 2 * Real.pi) :=
        Real.cos_le_cos_of_abs_le hφ'π (abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
      rwa [Real.cos_sub_two_pi] at h
    refine ⟨?_, ?_⟩
    · change c < (circleMap 0 r θ).re
      rw [circleMap_zero_re]
      nlinarith
    · refine mem_deltaDomain_of_norm_lt_one hφ0 hφ2 ?_ ?_ <;>
        rw [norm_circleMap_zero, abs_of_pos hr0]
      · exact hr1
      · linarith
  have hC := Path.forall_mem_symm hCarc
  -- the radial segment at angle 2π − φ'
  have hD : ∀ t, Path.segment (circleMap 0 r (2 * Real.pi - φ'))
      (circleMap 0 R (2 * Real.pi - φ')) t ∈ notchRegion R₂ φ c := by
    intro t
    refine ⟨segment_mem_re_gt ?_ ?_ t, (seg_mem_of_mem hrR ⟨hle, le_rfl⟩ hmemD).2 t⟩
    · show c < (circleMap 0 r (2 * Real.pi - φ')).re
      rw [circleMap_zero_re, Real.cos_two_pi_sub]
      exact hcr
    · show c < (circleMap 0 R (2 * Real.pi - φ')).re
      rw [circleMap_zero_re, Real.cos_two_pi_sub]
      exact hRc
  -- the outer arc from the notch edge down to the intersection angle
  have hE : ∀ t, Path.arc 0 R (2 * Real.pi - φ') (2 * Real.pi - deltaAngle R φ') t
      ∈ notchRegion R₂ φ c := by
    intro t
    obtain ⟨θ, hθ, hz⟩ := Path.range_arc_subset (θ₀ := 2 * Real.pi - φ')
      (θ₁ := 2 * Real.pi - deltaAngle R φ') 0 R (by linarith) (mem_range_self t)
    rw [← hz]
    have hcosθ : Real.cos φ' ≤ Real.cos θ := by
      have h : Real.cos φ' ≤ Real.cos (θ - 2 * Real.pi) :=
        Real.cos_le_cos_of_abs_le hφ'π (abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
      rwa [Real.cos_sub_two_pi] at h
    refine ⟨?_, circleMap_outer_mem_deltaDomain hR hRR₂ hφ0 hφφ' hφ'2
      (by linarith [hθ.1, Real.pi_pos]) hθ.2⟩
    change c < (circleMap 0 R θ).re
    rw [circleMap_zero_re]
    nlinarith
  -- the Δ-contour's lower notch edge
  have hF : ∀ t, Path.segment (circleMap 0 R (2 * Real.pi - deltaAngle R φ'))
      (circleMap 1 ε (2 * Real.pi - φ')) t ∈ notchRegion R₂ φ c := by
    intro t
    refine ⟨segment_mem_re_gt ?_ ?_ t, hpieces.2.1 t⟩
    · show c < (circleMap 0 R (2 * Real.pi - deltaAngle R φ')).re
      rw [circleMap_zero_re, Real.cos_two_pi_sub]
      have := Real.cos_le_cos_of_abs_le hφ'π (abs_le.mpr ⟨by linarith, hδφ'⟩ :
        |deltaAngle R φ'| ≤ φ')
      nlinarith
    · show c < (circleMap 1 ε (2 * Real.pi - φ')).re
      rw [circleMap_re, Complex.one_re, Real.cos_two_pi_sub]
      nlinarith
  -- the Δ-contour's small circle
  have hGarc : ∀ t, Path.arc 1 ε φ' (2 * Real.pi - φ') t ∈ notchRegion R₂ φ c := by
    intro t
    refine ⟨?_, hpieces.2.2.1 t⟩
    obtain ⟨θ, hθ, hz⟩ := Path.range_arc_subset 1 ε hle (mem_range_self t)
    rw [← hz]
    change c < (circleMap 1 ε θ).re
    rw [circleMap_re, Complex.one_re]
    nlinarith [Real.neg_one_le_cos θ]
  have hG := Path.forall_mem_symm hGarc
  -- the Δ-contour's upper notch edge
  have hH : ∀ t, Path.segment (circleMap 1 ε φ')
      (circleMap 0 R (deltaAngle R φ')) t ∈ notchRegion R₂ φ c := by
    intro t
    refine ⟨segment_mem_re_gt ?_ ?_ t, hpieces.2.2.2 t⟩
    · show c < (circleMap 1 ε φ').re
      rw [circleMap_re, Complex.one_re]
      nlinarith
    · show c < (circleMap 0 R (deltaAngle R φ')).re
      rw [circleMap_zero_re]
      have := Real.cos_le_cos_of_abs_le hφ'π (abs_le.mpr ⟨by linarith, hδφ'⟩ :
        |deltaAngle R φ'| ≤ φ')
      nlinarith
  exact Path.forall_mem_trans (Path.forall_mem_trans (Path.forall_mem_trans (Path.forall_mem_trans
    (Path.forall_mem_trans (Path.forall_mem_trans hA hB) hC) hD) hE) hF)
    (Path.forall_mem_trans hG hH)

omit [CompleteSpace E] in
/-- **The eight pieces of the leftover contour**, as an identity between contour integrals.
Only continuity of `f` on a set containing the contour is needed. -/
theorem contourIntegral_notchLeftoverPath {r R ε φ' : ℝ} {V : Set ℂ} {f : ℂ → E}
    (hmem : ∀ t, notchLeftoverPath r R ε φ' t ∈ V) (hf : ContinuousOn f V) :
    contourIntegral (notchLeftoverPath r R ε φ') f
      = contourIntegral (Path.arc 0 R (deltaAngle R φ') φ') f
        + contourIntegral (Path.segment (circleMap 0 R φ')
            (circleMap 0 r (2 * Real.pi + φ'))) f
        - contourIntegral (Path.arc 0 r (2 * Real.pi - φ') (2 * Real.pi + φ')) f
        + contourIntegral (Path.segment (circleMap 0 r (2 * Real.pi - φ'))
            (circleMap 0 R (2 * Real.pi - φ'))) f
        + contourIntegral (Path.arc 0 R (2 * Real.pi - φ')
            (2 * Real.pi - deltaAngle R φ')) f
        + contourIntegral (Path.segment (circleMap 0 R (2 * Real.pi - deltaAngle R φ'))
            (circleMap 1 ε (2 * Real.pi - φ'))) f
        - contourIntegral (Path.arc 1 ε φ' (2 * Real.pi - φ')) f
        + contourIntegral (Path.segment (circleMap 1 ε φ')
            (circleMap 0 R (deltaAngle R φ'))) f := by
  rw [notchLeftoverPath] at hmem
  have h1 := Path.forall_mem_of_trans_left hmem
  have hGH := Path.forall_mem_of_trans_right hmem
  have h2 := Path.forall_mem_of_trans_left h1
  have hF := Path.forall_mem_of_trans_right h1
  have h3 := Path.forall_mem_of_trans_left h2
  have hE := Path.forall_mem_of_trans_right h2
  have h4 := Path.forall_mem_of_trans_left h3
  have hD := Path.forall_mem_of_trans_right h3
  have h5 := Path.forall_mem_of_trans_left h4
  have hC := Path.forall_mem_of_symm (Path.forall_mem_of_trans_right h4)
  have hA := Path.forall_mem_of_trans_left h5
  have hB := Path.forall_mem_of_trans_right h5
  have hG := Path.forall_mem_of_symm (Path.forall_mem_of_trans_left hGH)
  have hH := Path.forall_mem_of_trans_right hGH
  have iA := ContourIntegrable.of_isPwC1 hf (Path.isPwC1_arc _ _ _ _) hA
  have iB := ContourIntegrable.of_isPwC1 hf (Path.isPwC1_segment _ _) hB
  have iC := ContourIntegrable.of_isPwC1 hf (Path.isPwC1_arc _ _ _ _) hC
  have iD := ContourIntegrable.of_isPwC1 hf (Path.isPwC1_segment _ _) hD
  have iE := ContourIntegrable.of_isPwC1 hf (Path.isPwC1_arc _ _ _ _) hE
  have iF := ContourIntegrable.of_isPwC1 hf (Path.isPwC1_segment _ _) hF
  have iG := ContourIntegrable.of_isPwC1 hf (Path.isPwC1_arc _ _ _ _) hG
  have iH := ContourIntegrable.of_isPwC1 hf (Path.isPwC1_segment _ _) hH
  rw [notchLeftoverPath,
    contourIntegral_trans (((((iA.trans iB).trans iC.symm).trans iD).trans iE).trans iF)
      (iG.symm.trans iH),
    contourIntegral_trans ((((iA.trans iB).trans iC.symm).trans iD).trans iE) iF,
    contourIntegral_trans (((iA.trans iB).trans iC.symm).trans iD) iE,
    contourIntegral_trans ((iA.trans iB).trans iC.symm) iD,
    contourIntegral_trans (iA.trans iB) iC.symm,
    contourIntegral_trans iA iB, contourIntegral_trans iG.symm iH,
    contourIntegral_symm, contourIntegral_symm]
  abel

/-- **The leftover contour integrates a holomorphic function to zero**, because the notch region it
lies in is star-shaped about any real point between the cut and `1`. Here `f` is holomorphic on the
notch region of cut `c`, which contains the contour, `0 < φ < π/2`, and `p` is a real number with
`c < p < 1` and `|p| < R₂`. -/
theorem contourIntegral_notchLeftoverPath_eq_zero {R₂ R r ε φ φ' c p : ℝ} (hφ0 : 0 < φ)
    (hφ2 : φ < Real.pi / 2) (hcp : c < p) (hp1 : p < 1) (hpR : |p| < R₂)
    (hmem : ∀ t, notchLeftoverPath r R ε φ' t ∈ notchRegion R₂ φ c)
    (hf : DifferentiableOn ℂ f (notchRegion R₂ φ c)) :
    contourIntegral (notchLeftoverPath r R ε φ') f = 0 :=
  contourIntegral_eq_zero_of_notchRegion hφ0 hφ2 hcp hp1 hpR
    (isPwC1_notchLeftoverPath r R ε φ') hmem hf

omit [CompleteSpace E] in
/-- **The Δ-contour, unwound into its four pieces**, on any set containing them. This is
`Complex.contourIntegral_deltaHankelPath` with the Δ-domain replaced by an arbitrary set, which is
what a *punctured* Δ-domain needs. Here `f` is continuous on the set. -/
theorem contourIntegral_deltaHankelPath_of_mem {R ε φ' : ℝ} {V : Set ℂ} {f : ℂ → E}
    (hf : ContinuousOn f V)
    (hA : ∀ s, Path.arc 0 R (deltaAngle R φ') (2 * Real.pi - deltaAngle R φ') s ∈ V)
    (hB : ∀ s, Path.segment (circleMap 0 R (2 * Real.pi - deltaAngle R φ'))
      (circleMap 1 ε (2 * Real.pi - φ')) s ∈ V)
    (hC : ∀ s, Path.arc 1 ε φ' (2 * Real.pi - φ') s ∈ V)
    (hD : ∀ s, Path.segment (circleMap 1 ε φ') (circleMap 0 R (deltaAngle R φ')) s ∈ V) :
    contourIntegral (deltaHankelPath R ε φ') f
      = contourIntegral (Path.arc 0 R (deltaAngle R φ') (2 * Real.pi - deltaAngle R φ')) f
        + contourIntegral (Path.segment (circleMap 0 R (2 * Real.pi - deltaAngle R φ'))
            (circleMap 1 ε (2 * Real.pi - φ'))) f
        - contourIntegral (Path.arc 1 ε φ' (2 * Real.pi - φ')) f
        + contourIntegral (Path.segment (circleMap 1 ε φ')
            (circleMap 0 R (deltaAngle R φ'))) f := by
  have hiA := ContourIntegrable.of_isPwC1 hf (Path.isPwC1_arc _ _ _ _) hA
  have hiB := ContourIntegrable.of_isPwC1 hf (Path.isPwC1_segment _ _) hB
  have hiC := ContourIntegrable.of_isPwC1 hf (Path.isPwC1_arc _ _ _ _) hC
  have hiD := ContourIntegrable.of_isPwC1 hf (Path.isPwC1_segment _ _) hD
  rw [deltaHankelPath, hankelPath, contourIntegral_trans (hiA.trans hiB) (hiC.symm.trans hiD),
    contourIntegral_trans hiA hiB, contourIntegral_trans hiC.symm hiD, contourIntegral_symm]
  abel

/-! ### The deformation -/

/-- **The Δ-domain deformation.** If `f` is holomorphic on a Δ-domain punctured at the origin, the
coefficient circle `|z| = r` and the Δ-contour carry the same integral. Here `0 < r < 1`, `0 < ε`,
`r + ε < 1`, `1 + ε < R < R₂` and `0 < φ < φ' < π/2`.


The proof splits the region between the two contours along the notch's edge rays. Outside them it is
the Δ-keyhole of `Complex.contourIntegral_keyholePath_eq_zero_of_delta`, an annular sector whose
sub-sectors lie in convex neighbourhoods; between them it is the leftover contour of
`Complex.contourIntegral_notchLeftoverPath_eq_zero`, which lies in a notch region that is
star-shaped about a real point and misses the origin. With `r + ε < 1` one cut `c` serves both: it
must be below `r cos φ'`, reached on the inner arc, and below `1 − ε`, reached on the Δ-contour's
small circle. -/
theorem contourIntegral_circle_eq_deltaHankel {R₂ R r ε φ φ' : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hε : 0 < ε) (hε1 : 1 + ε < R) (hRR₂ : R < R₂) (hrε : r + ε < 1) (hφ0 : 0 < φ)
    (hφφ' : φ < φ') (hφ'2 : φ' < Real.pi / 2)
    (hf : DifferentiableOn ℂ f (deltaDomain R₂ φ \ {0})) :
    contourIntegral (Path.circle 0 r) f = contourIntegral (deltaHankelPath R ε φ') f := by
  have hR : 1 < R := by linarith
  have hrR : r ≤ R := by linarith
  have hφ'0 : 0 < φ' := lt_trans hφ0 hφφ'
  have hφ2 : φ < Real.pi / 2 := by linarith
  have hcosφ' : 0 < Real.cos φ' := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ'2⟩
  have hcos1 : Real.cos φ' ≤ 1 := Real.cos_le_one φ'
  have hle : φ' ≤ 2 * Real.pi - φ' := by linarith [Real.pi_pos]
  have hδφ' := deltaAngle_le hR hφ'0 hφ'2
  have hδ0 := (deltaAngle_mem hR hφ'0 hφ'2).1
  have hpieces := deltaHankelPath_pieces_mem (R₂ := R₂) hR hRR₂ hε hε1 hφ0 hφφ' hφ'2
  set c : ℝ := r * Real.cos φ' / 2 with hcdef
  have hc0 : 0 < c := by rw [hcdef]; positivity
  have hcr : c < r * Real.cos φ' := by rw [hcdef]; nlinarith
  have hcε : c < 1 - ε := by rw [hcdef]; nlinarith
  -- the two regions the deformation uses
  have hsubN : notchRegion R₂ φ c ⊆ deltaDomain R₂ φ \ {0} := by
    rintro z ⟨hre, hd⟩
    refine ⟨hd, ?_⟩
    simp only [mem_singleton_iff]
    intro h0
    rw [h0] at hre
    simp only [mem_ofPred_eq, Complex.zero_re] at hre
    linarith
  have hgN : DifferentiableOn ℂ f (notchRegion R₂ φ c) := hf.mono hsubN
  have hsubA : deltaAnnulus (r / 2) R₂ φ ⊆ deltaDomain R₂ φ \ {0} := by
    rintro z ⟨hn, hd⟩
    refine ⟨hd, ?_⟩
    simp only [mem_singleton_iff]
    intro h0
    rw [h0] at hn
    simp only [mem_ofPred_eq, norm_zero] at hn
    linarith
  have hgA : DifferentiableOn ℂ f (deltaAnnulus (r / 2) R₂ φ) := hf.mono hsubA
  -- the Δ-keyhole, unwound
  have hVmem : ∀ ρ ∈ Icc r R, ∀ θ ∈ Icc φ' (2 * Real.pi - φ'),
      circleMap 0 ρ θ ∈ deltaAnnulus (r / 2) R₂ φ := fun ρ hρ θ hθ ↦
    circleMap_mem_deltaAnnulus hφ0 hφ2 hφφ' (by positivity) (by linarith [hρ.1])
      (lt_of_le_of_lt hρ.2 hRR₂) hθ.1 hθ.2
  have hkey0 := contourIntegral_keyholePath_eq_zero_of_delta (r₂ := r / 2) (r := r) (R := R)
    (f := f) (by positivity) (by linarith) hrR hRR₂ hφ0 hφ2 hφφ' (by linarith [Real.pi_pos])
    hgA
  rw [keyholePath, contourIntegral_sectorPath (c := (0 : ℂ)) (f := f) hrR hle
    hgA.continuousOn hVmem] at hkey0
  -- the leftover contour, unwound
  have hLmem := notchLeftoverPath_mem (R₂ := R₂) (φ := φ) hR hRR₂ hε hε1 hr0 hr1 hφ0 hφφ'
    hφ'2 hcr hcε
  have hL0 := contourIntegral_notchLeftoverPath_eq_zero (p := r * Real.cos φ') hφ0 hφ2 hcr
    (by nlinarith) (by rw [abs_of_pos (by positivity : (0:ℝ) < r * Real.cos φ')]; nlinarith)
    hLmem hgN
  rw [contourIntegral_notchLeftoverPath hLmem hgN.continuousOn] at hL0
  -- the Δ-contour, unwound
  have hLmem' := hLmem
  rw [notchLeftoverPath] at hLmem'
  have hFm := Path.forall_mem_of_trans_right (Path.forall_mem_of_trans_left hLmem')
  have hGHm := Path.forall_mem_of_trans_right hLmem'
  have hGm := Path.forall_mem_of_symm (Path.forall_mem_of_trans_left hGHm)
  have hHm := Path.forall_mem_of_trans_right hGHm
  have hA0 : ∀ s, Path.arc 0 R (deltaAngle R φ') (2 * Real.pi - deltaAngle R φ') s
      ∈ deltaDomain R₂ φ \ {0} := by
    intro s
    refine ⟨hpieces.1 s, ?_⟩
    simp only [Path.arc_apply, mem_singleton_iff]
    intro h0
    have h := congrArg norm h0
    rw [norm_circleMap_zero, norm_zero, abs_of_pos (by linarith : (0:ℝ) < R)] at h
    linarith
  have hdeltadec := contourIntegral_deltaHankelPath_of_mem (f := f) hf.continuousOn hA0
    (fun s ↦ hsubN (hFm s)) (fun s ↦ hsubN (hGm s)) (fun s ↦ hsubN (hHm s))
  -- the circle and the outer arc, split at the notch's edge rays
  have hcircmem : ∀ θ : ℝ, circleMap 0 r θ ∈ deltaAnnulus (r / 2) R₂ φ := by
    intro θ
    have hn : ‖circleMap 0 r θ‖ = r := by rw [norm_circleMap_zero, abs_of_pos hr0]
    refine ⟨?_, mem_deltaDomain_of_norm_lt_one hφ0 hφ2 (by rw [hn]; exact hr1)
      (by rw [hn]; linarith)⟩
    change r / 2 < ‖circleMap 0 r θ‖
    rw [hn]
    linarith
  have hcircsplit := contourIntegral_circle_split (ψ := φ') hgA.continuousOn hcircmem
  have houter : ∀ θ : ℝ, deltaAngle R φ' ≤ θ → θ ≤ 2 * Real.pi - deltaAngle R φ' →
      circleMap 0 R θ ∈ deltaAnnulus (r / 2) R₂ φ := by
    intro θ h1 h2
    refine ⟨?_, circleMap_outer_mem_deltaDomain hR hRR₂ hφ0 hφφ' hφ'2 h1 h2⟩
    change r / 2 < ‖circleMap 0 R θ‖
    rw [norm_circleMap_zero, abs_of_pos (by linarith : (0:ℝ) < R)]
    linarith
  have hu1 : ∀ θ ∈ uIcc (deltaAngle R φ') φ',
      circleMap 0 R θ ∈ deltaAnnulus (r / 2) R₂ φ := by
    intro θ hθ
    rw [uIcc_of_le hδφ'] at hθ
    exact houter θ hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hu2 : ∀ θ ∈ uIcc φ' (2 * Real.pi - φ'),
      circleMap 0 R θ ∈ deltaAnnulus (r / 2) R₂ φ := by
    intro θ hθ
    rw [uIcc_of_le hle] at hθ
    exact houter θ (by linarith [hθ.1]) (by linarith [hθ.2])
  have hu3 : ∀ θ ∈ uIcc (deltaAngle R φ') (2 * Real.pi - φ'),
      circleMap 0 R θ ∈ deltaAnnulus (r / 2) R₂ φ := by
    intro θ hθ
    rw [uIcc_of_le (by linarith [Real.pi_pos])] at hθ
    exact houter θ hθ.1 (by linarith [hθ.2])
  have hu4 : ∀ θ ∈ uIcc (2 * Real.pi - φ') (2 * Real.pi - deltaAngle R φ'),
      circleMap 0 R θ ∈ deltaAnnulus (r / 2) R₂ φ := by
    intro θ hθ
    rw [uIcc_of_le (by linarith)] at hθ
    exact houter θ (by linarith [hθ.1]) hθ.2
  have hsplit1 := contourIntegral_arc_add (f := f) hgA.continuousOn hu1 hu2
  have hsplit2 := contourIntegral_arc_add (f := f) hgA.continuousOn hu3 hu4
  -- the two radial segments are shared, with opposite orientations
  have hshift : circleMap 0 r (2 * Real.pi + φ') = circleMap 0 r φ' := by
    rw [show 2 * Real.pi + φ' = φ' + 2 * Real.pi by ring]
    exact periodic_circleMap 0 r φ'
  have hS2eq : contourIntegral (Path.segment (circleMap 0 R φ')
      (circleMap 0 r (2 * Real.pi + φ'))) f
      = -contourIntegral (Path.segment (circleMap 0 r φ') (circleMap 0 R φ')) f := by
    rw [contourIntegral_segment_congr rfl hshift, ← Path.segment_symm, contourIntegral_symm]
  have hS4eq : contourIntegral (Path.segment (circleMap 0 r (2 * Real.pi - φ'))
      (circleMap 0 R (2 * Real.pi - φ'))) f
      = -contourIntegral (Path.segment (circleMap 0 R (2 * Real.pi - φ'))
          (circleMap 0 r (2 * Real.pi - φ'))) f := by
    rw [← Path.segment_symm, contourIntegral_symm]
  rw [hS2eq, hS4eq] at hL0
  rw [hcircsplit, hdeltadec, ← hsplit2, ← hsplit1]
  have hsum := congrArg₂ (fun x y : E ↦ x + y) hkey0 hL0
  simp only [add_zero] at hsum
  refine (sub_eq_zero.mp ?_).symm
  rw [← hsum]
  abel

end Complex
