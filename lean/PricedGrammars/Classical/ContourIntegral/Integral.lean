/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Basic
public import PricedGrammars.Classical.ContourIntegral.Path
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# The complex contour integral `∫_γ f(z) dz`

This file defines the contour integral of a *function* `f : ℂ → E` along a path in `ℂ`, and
proves the API a complex analysis text uses: linearity, additivity under concatenation, the
sign change under reversal, invariance under a `C¹` reparametrisation, the `ML`-bound for a
`C¹` path, and the identification of the integral over `Path.circle` with Mathlib's
`circleIntegral`.

## Main definitions

* `Complex.contourForm f` — the 1-form `f(z) dz`.
* `Complex.contourIntegral γ f` — the contour integral `∫_γ f(z) dz`.
* `Complex.ContourIntegrable γ f` — the predicate that the integral converges.

## Main results

* `Complex.contourIntegral_eq` — the defining formula `∫₀¹ γ'(t) · f(γ(t)) dt`, for every path.
* `Complex.ContourIntegrable.of_isPwC1` — a function continuous on a set containing the image
  of a piecewise `C¹` path is contour integrable along it.
* `Complex.contourIntegral_add`, `contourIntegral_sub` (both summands contour integrable),
  `contourIntegral_smul` — linearity.
* `Complex.contourIntegral_symm` — reversal; `Complex.contourIntegral_trans` — concatenation,
  for `f` contour integrable along both pieces.
* `Complex.contourIntegral_reparam` — invariance under a reparametrisation `φ` with a
  continuous derivative `φ'` (a two-sided derivative at every point of `[0, 1]`, endpoints
  included), `φ 0 = 0`, `φ 1 = 1` and `φ [0, 1] ⊆ [0, 1]`, for a `C¹` path `γ`, `f` continuous
  on its image, `δ.extend = γ.extend ∘ φ` on `[0, 1]` and the velocity chain rule
  `δ' t = φ' t • γ' (φ t)` on `[0, 1]` (no monotonicity of `φ` is assumed).
* `Complex.norm_contourIntegral_le` — the `ML`-bound `‖∫_γ f‖ ≤ M · length γ` for a `C¹` path.
* `Complex.contourIntegral_circle` — `∫_{Path.circle c R} f = ∮ z in C(c, R), f z`, for every
  `f`.

## Modeling decisions

* A wrapper on Mathlib's `curveIntegral`, not a new integral. Mathlib integrates a **1-form**
  `ω : E → E →L[𝕜] F` along a path (`curveIntegral`). What complex analysis writes as
  `∫_γ f(z) dz` is the curve integral of the 1-form `z ↦ (w ↦ w • f z)`; that form is
  `Complex.contourForm f`, and `Complex.contourIntegral` is the corresponding wrapper.
  Linearity, `curveIntegral_symm`, `curveIntegral_trans` and the segment formula are
  transported from Mathlib; this file adds the function-valued form, the bridge to
  `circleIntegral`, the reparametrisation theorem, and the `ML`-bound in terms of
  `Path.c1Length`.
* The name. "Path integral" commonly denotes a Feynman-style integral over a space of paths,
  and Mathlib calls the general operation a *curve* integral. The classical name for the
  complex case is the **contour integral**, so that is the name used here; `contourIntegral γ f`
  reads `∫_γ f(z) dz`.
* The definition is total: it assumes no smoothness of `γ`. As with `curveIntegral`, its value
  is the intended integral when `γ` is piecewise `C¹` (and `f` is integrable along it), and a
  junk value of the interval integral otherwise.
* `E` is a normed `ℂ`-space; completeness is not assumed in this file. In a non-complete `E`
  Mathlib's integral is defined to be `0`.
* `Path.circle c R` is the positively oriented circle, a loop at `c + R`.

## Scope

* The `ML`-bound here is for `C¹` paths only; the piecewise `C¹` version, with an integrability
  hypothesis, is `Complex.norm_contourIntegral_le_of_isPwC1` in `Winding`.
* Additivity in the integrand and under concatenation carry integrability hypotheses.
* The reparametrisation theorem is proved for a `C¹` path only, not for a piecewise `C¹` one.
* Change of variables under a holomorphic map is not proved here; the affine case is
  `Complex.contourIntegral_comp_affine` in `Affine`.

## References

* L. V. Ahlfors, *Complex Analysis*, 3rd ed., Chapter 4 §1.
* E. M. Stein and R. Shakarchi, *Complex Analysis*, Chapter 2 §1.

## Tags

contour integral, curve integral, line integral, complex analysis

-/

@[expose] public section

open Set MeasureTheory Metric intervalIntegral
open scoped Topology

noncomputable section

namespace Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {a b c : ℂ} {f g : ℂ → E}

/-- The complex 1-form `f(z) dz`: at the point `z` it is the `ℂ`-linear map `w ↦ w • f z`.

This is the object Mathlib's `curveIntegral` integrates; `Complex.contourIntegral` is the
curve integral of this form. -/
def contourForm (f : ℂ → E) (z : ℂ) : ℂ →L[ℂ] E :=
  ContinuousLinearMap.smulRightL ℂ ℂ E 1 (f z)

/-- The 1-form `f(z) dz` sends `w` to `w • f z`. -/
@[simp]
theorem contourForm_apply (f : ℂ → E) (z w : ℂ) : contourForm f z w = w • f z := by
  simp [contourForm]

/-- The contour integral `∫_γ f(z) dz` of a function `f : ℂ → E` along a path `γ`.

It is the curve integral of the 1-form `f(z) dz`, i.e. `∫₀¹ γ'(t) · f(γ(t)) dt` with
`γ' t = derivWithin γ.extend [0,1] t`. No smoothness is assumed in the definition: as with
Mathlib's `curveIntegral`, the value is the intended integral when `γ` is piecewise `C¹` (and
`f` is integrable along it); for other paths it is whatever the interval integral returns. -/
def contourIntegral (γ : Path a b) (f : ℂ → E) : E := curveIntegral (contourForm f) γ

/-- `f` is *contour integrable* along `γ` when the defining interval integral converges. -/
def ContourIntegrable (γ : Path a b) (f : ℂ → E) : Prop := CurveIntegrable (contourForm f) γ

/-- Unfolding lemma for `Complex.ContourIntegrable`. -/
theorem contourIntegrable_iff (γ : Path a b) (f : ℂ → E) :
    ContourIntegrable γ f ↔ CurveIntegrable (contourForm f) γ := Iff.rfl

/-- The defining formula of the contour integral: `∫_γ f(z) dz = ∫₀¹ γ'(t) · f(γ(t)) dt`. -/
theorem contourIntegral_eq (γ : Path a b) (f : ℂ → E) :
    contourIntegral γ f = ∫ t in (0 : ℝ)..1, γ.velocity t • f (γ.extend t) := by
  rw [contourIntegral, curveIntegral_def]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [curveIntegralFun_def]
  simp [Path.velocity_def]

/-- The integrand of the contour integral, as a function of the parameter. -/
theorem curveIntegralFun_contourForm (γ : Path a b) (f : ℂ → E) (t : ℝ) :
    curveIntegralFun (contourForm f) γ t = γ.velocity t • f (γ.extend t) := by
  rw [curveIntegralFun_def]
  simp [Path.velocity_def]

/-! ### Integrability -/

/-- A function continuous on a set containing the image of a `C¹` path is contour integrable
along it. -/
theorem ContourIntegrable.of_continuousOn {s : Set ℂ} {γ : Path a b} (hf : ContinuousOn f s)
    (hγ : γ.IsC1) (hγs : ∀ t, γ t ∈ s) : ContourIntegrable γ f :=
  ContinuousOn.curveIntegrable_of_contDiffOn
    ((ContinuousLinearMap.smulRightL ℂ ℂ E 1).continuous.comp_continuousOn hf) hγ hγs

/-- A function continuous on a set containing the image of a piecewise `C¹` path is contour
integrable along it. -/
theorem ContourIntegrable.of_isPwC1 {s : Set ℂ} (hf : ContinuousOn f s) :
    ∀ {a b : ℂ} {γ : Path a b}, γ.IsPwC1 → (∀ t, γ t ∈ s) → ContourIntegrable γ f := by
  intro a b γ hγ
  induction hγ with
  | of_isC1 h => exact fun hγs ↦ .of_continuousOn hf h hγs
  | @trans a b c γ₁ γ₂ _ _ ih₁ ih₂ =>
      intro hγs
      have hsub : range γ₁ ∪ range γ₂ ⊆ s := by
        rw [← Path.trans_range]
        rintro x ⟨t, rfl⟩
        exact hγs t
      exact (ih₁ fun t ↦ hsub (Or.inl ⟨t, rfl⟩)).trans (ih₂ fun t ↦ hsub (Or.inr ⟨t, rfl⟩))

/-! ### Algebraic properties -/

/-- The 1-form of a sum is the sum of the 1-forms. -/
theorem contourForm_add (f g : ℂ → E) : contourForm (f + g) = contourForm f + contourForm g := by
  funext z
  refine ContinuousLinearMap.ext fun w ↦ ?_
  simp

/-- The 1-form of a scalar multiple is the scalar multiple of the 1-form. -/
theorem contourForm_smul (c : ℂ) (f : ℂ → E) : contourForm (c • f) = c • contourForm f := by
  funext z
  refine ContinuousLinearMap.ext fun w ↦ ?_
  simp only [contourForm_apply, Pi.smul_apply, smul_apply]
  exact smul_comm w c (f z)

/-- The 1-form of a negation is the negation of the 1-form. -/
theorem contourForm_neg (f : ℂ → E) : contourForm (-f) = -contourForm f := by
  funext z
  refine ContinuousLinearMap.ext fun w ↦ ?_
  simp

/-- The contour integral of the zero function vanishes. -/
@[simp]
theorem contourIntegral_zero (γ : Path a b) : contourIntegral γ (0 : ℂ → E) = 0 := by
  have : contourForm (0 : ℂ → E) = 0 := by funext z; exact ContinuousLinearMap.ext fun w ↦ by simp
  rw [contourIntegral, this, curveIntegral_zero]

/-- The contour integral is additive in the integrand, for `f` and `g` contour integrable along `γ`.
-/
theorem contourIntegral_add {γ : Path a b} (h₁ : ContourIntegrable γ f)
    (h₂ : ContourIntegrable γ g) :
    contourIntegral γ (f + g) = contourIntegral γ f + contourIntegral γ g := by
  rw [contourIntegral, contourForm_add, curveIntegral_add h₁ h₂, contourIntegral, contourIntegral]

/-- The contour integral is additive in the integrand, pointwise form, for `f` and `g` contour
integrable along `γ`. -/
theorem contourIntegral_fun_add {γ : Path a b} (h₁ : ContourIntegrable γ f)
    (h₂ : ContourIntegrable γ g) :
    contourIntegral γ (fun z ↦ f z + g z) = contourIntegral γ f + contourIntegral γ g :=
  contourIntegral_add h₁ h₂

/-- The contour integral is homogeneous in the integrand. -/
@[simp]
theorem contourIntegral_smul (γ : Path a b) (c : ℂ) (f : ℂ → E) :
    contourIntegral γ (c • f) = c • contourIntegral γ f := by
  rw [contourIntegral, contourForm_smul, curveIntegral_smul, contourIntegral]

/-- The contour integral is homogeneous in the integrand, pointwise form. -/
theorem contourIntegral_fun_smul (γ : Path a b) (c : ℂ) (f : ℂ → E) :
    contourIntegral γ (fun z ↦ c • f z) = c • contourIntegral γ f :=
  contourIntegral_smul γ c f

/-- The contour integral of a negation. -/
@[simp]
theorem contourIntegral_neg (γ : Path a b) (f : ℂ → E) :
    contourIntegral γ (-f) = -contourIntegral γ f := by
  rw [contourIntegral, contourForm_neg, curveIntegral_neg, contourIntegral]

/-- The contour integral of a difference, for `f` and `g` contour integrable along `γ`. -/
theorem contourIntegral_sub {γ : Path a b} (h₁ : ContourIntegrable γ f)
    (h₂ : ContourIntegrable γ g) :
    contourIntegral γ (f - g) = contourIntegral γ f - contourIntegral γ g := by
  have hneg : ContourIntegrable γ (-g) := by
    rw [contourIntegrable_iff, contourForm_neg]
    exact h₂.neg
  rw [sub_eq_add_neg, sub_eq_add_neg, contourIntegral_add h₁ hneg, contourIntegral_neg]

/-- Two integrands agreeing on the image of the path have the same contour integral. -/
theorem contourIntegral_congr {γ : Path a b} (h : EqOn f g (range γ)) :
    contourIntegral γ f = contourIntegral γ g := by
  rw [contourIntegral_eq, contourIntegral_eq]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht
  rw [h ⟨⟨t, ht⟩, (Path.extend_apply γ ht).symm⟩]

/-! ### Operations on the path -/

/-- The contour integral along a constant path vanishes. -/
@[simp]
theorem contourIntegral_refl (a : ℂ) (f : ℂ → E) : contourIntegral (Path.refl a) f = 0 :=
  curveIntegral_refl _ _

/-- Reversing the path changes the sign of the contour integral. -/
@[simp]
theorem contourIntegral_symm (γ : Path a b) (f : ℂ → E) :
    contourIntegral γ.symm f = -contourIntegral γ f :=
  curveIntegral_symm _ _

/-- Reversing the path preserves contour integrability. -/
theorem ContourIntegrable.symm {γ : Path a b} (h : ContourIntegrable γ f) :
    ContourIntegrable γ.symm f := CurveIntegrable.symm h

/-- The contour integral is additive under concatenation of paths, for `f` contour integrable along
both. -/
theorem contourIntegral_trans {γ₁ : Path a b} {γ₂ : Path b c} (h₁ : ContourIntegrable γ₁ f)
    (h₂ : ContourIntegrable γ₂ f) :
    contourIntegral (γ₁.trans γ₂) f = contourIntegral γ₁ f + contourIntegral γ₂ f :=
  curveIntegral_trans h₁ h₂

/-- Concatenation preserves contour integrability. -/
theorem ContourIntegrable.trans {γ₁ : Path a b} {γ₂ : Path b c} (h₁ : ContourIntegrable γ₁ f)
    (h₂ : ContourIntegrable γ₂ f) : ContourIntegrable (γ₁.trans γ₂) f :=
  CurveIntegrable.trans h₁ h₂

/-- The contour integral along a straight segment. -/
theorem contourIntegral_segment (a b : ℂ) (f : ℂ → E) :
    contourIntegral (Path.segment a b) f =
      ∫ t in (0 : ℝ)..1, (b - a) • f (AffineMap.lineMap a b t) := by
  rw [contourIntegral, curveIntegral_segment]
  exact intervalIntegral.integral_congr fun t _ ↦ by simp

/-! ### The `ML`-bound -/

/-- The `ML`-bound: if `‖f‖ ≤ M` on the image of a `C¹` path `γ`, then
`‖∫_γ f(z) dz‖ ≤ M · length γ`. -/
theorem norm_contourIntegral_le {γ : Path a b} {M : ℝ} (hγ : γ.IsC1)
    (hf : ∀ t ∈ unitInterval, ‖f (γ.extend t)‖ ≤ M) :
    ‖contourIntegral γ f‖ ≤ M * γ.c1Length := by
  have hM : 0 ≤ M := le_trans (norm_nonneg _) (hf 0 ⟨le_rfl, zero_le_one⟩)
  have hbound : IntervalIntegrable (fun t ↦ M * ‖γ.velocity t‖) volume 0 1 :=
    (hγ.intervalIntegrable_velocity.norm).const_mul M
  rw [contourIntegral_eq]
  refine le_trans (intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_ hbound) ?_
  · filter_upwards with t ht
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hf t (Ioc_subset_Icc_self ht))
      (norm_nonneg (γ.velocity t))
  · rw [intervalIntegral.integral_const_mul, Path.c1Length_def]

/-- The `ML`-bound with the length replaced by a bound `L` on the speed of a `C¹` path `γ`:
`‖∫_γ f‖ ≤ M · L` when `‖f‖ ≤ M` on its image. -/
theorem norm_contourIntegral_le_mul {γ : Path a b} {M L : ℝ} (hγ : γ.IsC1)
    (hf : ∀ t ∈ unitInterval, ‖f (γ.extend t)‖ ≤ M)
    (hv : ∀ t ∈ unitInterval, ‖γ.velocity t‖ ≤ L) : ‖contourIntegral γ f‖ ≤ M * L := by
  have hM : 0 ≤ M := le_trans (norm_nonneg _) (hf 0 ⟨le_rfl, zero_le_one⟩)
  refine (norm_contourIntegral_le hγ hf).trans (mul_le_mul_of_nonneg_left ?_ hM)
  have hmono : (∫ t in (0 : ℝ)..1, ‖γ.velocity t‖) ≤ ∫ _t in (0 : ℝ)..1, L :=
    intervalIntegral.integral_mono_on zero_le_one hγ.intervalIntegrable_velocity.norm
      intervalIntegrable_const fun t ht ↦ hv t ht
  rw [Path.c1Length_def]
  simpa using hmono

/-! ### The circle -/

/-- The contour integral over `Path.circle c R` is Mathlib's `circleIntegral`. -/
theorem contourIntegral_circle (c : ℂ) (R : ℝ) (f : ℂ → E) :
    contourIntegral (Path.circle c R) f = ∮ z in C(c, R), f z := by
  set g : ℝ → E := fun θ ↦ deriv (circleMap c R) θ • f (circleMap c R θ) with hgdef
  have key : ∀ t ∈ uIcc (0 : ℝ) 1,
      (Path.circle c R).velocity t • f ((Path.circle c R).extend t)
        = (2 * Real.pi : ℝ) • g (2 * Real.pi * t) := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    rw [Path.velocity_circle c R ht, Path.eqOn_extend_circle c R ht]
    simp only [hgdef, deriv_circleMap, smul_assoc]
  rw [contourIntegral_eq, intervalIntegral.integral_congr key, intervalIntegral.integral_smul,
    intervalIntegral.smul_integral_comp_mul_left, circleIntegral]
  norm_num [hgdef, deriv_circleMap]

/-! ### Reparametrisation -/

/-- **Invariance under a `C¹` reparametrisation fixing the endpoints.** If two paths are
related by `δ.extend = γ.extend ∘ φ` on `[0, 1]`, where `φ` is `C¹` on `[0, 1]` with
`φ 0 = 0` and `φ 1 = 1` and maps `[0, 1]` into itself (no monotonicity is assumed), `γ` is
`C¹`, `f` is continuous on the image of `γ`, and the velocities satisfy the chain rule
`δ' t = φ' t • γ' (φ t)` on `[0, 1]`, then their contour integrals agree. The derivative of `φ`
is asked two-sided at every point of `[0, 1]`, endpoints included.

The hypotheses are stated on `φ` and on the two paths rather than through Mathlib's
`Path.reparam` (which takes a map `I → I`) so that the statement can be applied to any
concrete pair of parametrisations, `Path.reparam` included. -/
theorem contourIntegral_reparam {γ δ : Path a b} {φ φ' : ℝ → ℝ} (hγ : γ.IsC1)
    (hf : ContinuousOn f (range γ))
    (hφ : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt φ (φ' t) t)
    (hφ' : ContinuousOn φ' (uIcc (0 : ℝ) 1)) (hmaps : MapsTo φ unitInterval unitInterval)
    (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 1)
    (hδ : EqOn δ.extend (γ.extend ∘ φ) unitInterval)
    (hδ' : ∀ t ∈ unitInterval, δ.velocity t = φ' t • γ.velocity (φ t)) :
    contourIntegral δ f = contourIntegral γ f := by
  set g : ℝ → E := fun u ↦ γ.velocity u • f (γ.extend u) with hgdef
  have hgcont : ContinuousOn g unitInterval := by
    refine hγ.continuousOn_velocity.smul (hf.comp ?_ ?_)
    · exact (Path.continuous_extend γ).continuousOn
    · intro t ht
      exact ⟨⟨t, ht⟩, (Path.extend_apply γ ht).symm⟩
  have himg : φ '' uIcc (0 : ℝ) 1 ⊆ unitInterval := by
    rw [uIcc_of_le zero_le_one]
    exact fun x ⟨t, ht, hx⟩ ↦ hx ▸ hmaps ht
  have hstep : ∀ t ∈ uIcc (0 : ℝ) 1, δ.velocity t • f (δ.extend t) = φ' t • (g ∘ φ) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    rw [hδ' t ht, hδ ht, hgdef, smul_assoc]
    rfl
  rw [contourIntegral_eq, contourIntegral_eq, intervalIntegral.integral_congr hstep,
    intervalIntegral.integral_deriv_smul_comp' hφ hφ' (hgcont.mono himg), hφ0, hφ1]

end Complex
