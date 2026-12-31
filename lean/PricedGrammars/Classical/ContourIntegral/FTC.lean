/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Complex.HasPrimitives
public import PricedGrammars.Classical.ContourIntegral.Integral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The fundamental theorem of contour integration, and the winding number

If `F` is a primitive of `f` along a piecewise `C¹` path `γ` — that is, `HasDerivAt F (f z) z`
at every point `z` of a set containing the path, with `f` continuous there — then
`∫_γ f(z) dz = F(γ(1)) − F(γ(0))`. The rest of the file consists of consequences: the integral
of a function with a primitive around a *closed* path vanishes, the integrals of `(z − c)^n` for
`n ≥ 0` and (around loops avoiding `c`) for `n ≤ −2`, the primitive `log (z − c)` of `(z − c)⁻¹`
on a slit plane, and the **winding number**

`windingNumber γ c = (2πi)⁻¹ ∫_γ (z − c)⁻¹ dz`,

which is `1` on a positively oriented circle about an interior point and `0` about a point
outside a disc containing the loop.

## Main definitions

* `Complex.windingNumber γ c` — the winding number of a loop `γ` about a point `c`, a complex
  number.

## Main results

* `Complex.contourIntegral_eq_sub_of_isC1`, `Complex.contourIntegral_eq_sub` — the
  fundamental theorem, for a `C¹` and for a piecewise `C¹` path.
* `Complex.contourIntegral_eq_zero_of_hasDerivAt`, `Complex.contourIntegral_eq_zero_of_isExactOn`
  — a continuous function with a primitive on `s` integrates to zero around every closed
  piecewise `C¹` path in `s`.
* `Complex.contourIntegral_sub_pow`, `Complex.contourIntegral_sub_pow_loop` — the integral of
  `(z − c)^n`, `n : ℕ`, along any piecewise `C¹` path, and its vanishing around loops.
* `Complex.contourIntegral_sub_zpow_loop` — for an integer `n ≤ −2`, `∫_γ (z − c)^n dz = 0`
  around a piecewise `C¹` loop avoiding `c`.
* `Complex.contourIntegral_sub_inv_slitPlane` — `∫_γ (z − c)⁻¹ dz = log (b − c) − log (a − c)`
  for a piecewise `C¹` path with `γ t − c` in the slit plane.
* `Complex.windingNumber_circle`, `Complex.windingNumber_circle_center` (for `R ≠ 0`),
  `Complex.windingNumber_eq_zero_of_notMem` — the values `1` and `0`;
  `Complex.windingNumber_symm` — reversal negates it.

## Modeling decisions

* `contourIntegral γ f` is the curve integral of the form `f(z) dz` along a Mathlib `Path`,
  computed from the one-sided derivative of the extended path on `[0, 1]`; it is meaningful when
  the path is piecewise `C¹` (`Path.IsPwC1`). The theorems on general paths assume `IsPwC1`
  (`contourIntegral_eq_sub_of_isC1` assumes `IsC1`); `windingNumber_def`, `windingNumber_symm`
  and the circle values concern every loop or the circle `Path.circle`, with no such
  hypothesis.
* A primitive is a function `F` with `HasDerivAt F (f z) z` on a set containing the path
  (complex derivative), matching Mathlib's `Complex.IsExactOn`.
* `windingNumber` is defined for every loop and valued in `ℂ`; for loops that are not piecewise
  `C¹` it is a junk value.
* `log` is Mathlib's principal branch, holomorphic on `slitPlane`.

## Scope

* In this file the winding number is not proved to be an integer, nor homotopy invariant; only
  its values on circles (`1` inside), outside a disc containing the loop (`0`), and its sign
  under reversal are proved here. Integrality (`Complex.exists_windingNumber_eq_intCast`) and
  invariance under a `C²` homotopy of loops (`Complex.windingNumber_eq_of_homotopy`) are proved
  in `PricedGrammars.Classical.ContourIntegral.Winding`.
* The power integrals cover `n ≥ 0` and `n ≤ −2`; the case `n = −1` is handled only through the
  slit-plane logarithm and the winding number.

## References

* L. V. Ahlfors, *Complex Analysis*, 3rd ed., Chapter 4 §2.
* J. B. Conway, *Functions of One Complex Variable I*, Chapter IV §§1–4.

## Tags

contour integral, fundamental theorem of calculus, winding number

-/

@[expose] public section

open Set MeasureTheory Metric intervalIntegral
open scoped Topology

noncomputable section

namespace Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable {a b c : ℂ} {f F : ℂ → E}

/-! ### The fundamental theorem -/

/-- **The fundamental theorem of contour integration for a `C¹` path.** If `F` is a primitive of `f`
at every point of a `C¹` path `γ` and `f` is continuous on the path, then
`∫_γ f(z) dz = F(b) − F(a)`. -/
theorem contourIntegral_eq_sub_of_isC1 {γ : Path a b} (hγ : γ.IsC1)
    (hF : ∀ t ∈ unitInterval, HasDerivAt F (f (γ.extend t)) (γ.extend t))
    (hf : ContinuousOn f (range γ)) : contourIntegral γ f = F b - F a := by
  have hmem : ∀ t ∈ unitInterval, γ.extend t ∈ range γ := fun t ht ↦
    ⟨⟨t, ht⟩, (Path.extend_apply γ ht).symm⟩
  have hint : ContourIntegrable γ f :=
    ContourIntegrable.of_continuousOn hf hγ fun t ↦ mem_range_self t
  have hcont : ContinuousOn (fun t ↦ F (γ.extend t)) (Icc (0 : ℝ) 1) := fun t ht ↦
    ((hF t ht).continuousAt.comp (Path.continuous_extend γ).continuousAt).continuousWithinAt
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun s ↦ F (γ.extend s)) (γ.velocity t • f (γ.extend t)) t := fun t ht ↦
    (hF t (Ioo_subset_Icc_self ht)).scomp t (hγ.hasDerivAt ht)
  have hii : IntervalIntegrable (fun t ↦ γ.velocity t • f (γ.extend t)) volume 0 1 := by
    have h0 : IntervalIntegrable (curveIntegralFun (contourForm f) γ) volume 0 1 := hint
    rwa [funext (curveIntegralFun_contourForm γ f)] at h0
  rw [contourIntegral_eq,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv hii,
    Path.extend_zero, Path.extend_one]

/-- **The fundamental theorem of contour integration.** If `F` is a primitive of `f` on a set `s`
containing a piecewise `C¹` path `γ` and `f` is continuous on `s`, then `∫_γ f(z) dz = F(b) − F(a)`.
-/
theorem contourIntegral_eq_sub {s : Set ℂ} (hf : ContinuousOn f s)
    (hF : ∀ z ∈ s, HasDerivAt F (f z) z) :
    ∀ {a b : ℂ} {γ : Path a b}, γ.IsPwC1 → (∀ t, γ t ∈ s) → contourIntegral γ f = F b - F a := by
  intro a b γ hγ
  induction hγ with
  | @of_isC1 a b γ h =>
      intro hγs
      have hsub : range γ ⊆ s := by rintro x ⟨t, rfl⟩; exact hγs t
      refine contourIntegral_eq_sub_of_isC1 h (fun t ht ↦ hF _ (hsub ?_)) (hf.mono hsub)
      exact ⟨⟨t, ht⟩, (Path.extend_apply γ ht).symm⟩
  | @trans a b c γ₁ γ₂ h₁ h₂ ih₁ ih₂ =>
      intro hγs
      have hsub : range γ₁ ∪ range γ₂ ⊆ s := by
        rw [← Path.trans_range]
        rintro x ⟨t, rfl⟩
        exact hγs t
      have hs₁ : ∀ t, γ₁ t ∈ s := fun t ↦ hsub (Or.inl ⟨t, rfl⟩)
      have hs₂ : ∀ t, γ₂ t ∈ s := fun t ↦ hsub (Or.inr ⟨t, rfl⟩)
      rw [contourIntegral_trans (ContourIntegrable.of_isPwC1 hf h₁ hs₁)
        (ContourIntegrable.of_isPwC1 hf h₂ hs₂), ih₁ hs₁, ih₂ hs₂]
      abel

/-- A function that is continuous on a set and has a primitive there integrates to zero around every
closed piecewise `C¹` path in the set. -/
theorem contourIntegral_eq_zero_of_hasDerivAt {s : Set ℂ} {γ : Path a a} (hf : ContinuousOn f s)
    (hF : ∀ z ∈ s, HasDerivAt F (f z) z) (hγ : γ.IsPwC1) (hγs : ∀ t, γ t ∈ s) :
    contourIntegral γ f = 0 := by
  rw [contourIntegral_eq_sub hf hF hγ hγs, sub_self]

/-- A function that is continuous and exact on a set integrates to zero around every closed
piecewise `C¹` path in that set. This is the form Mathlib's `Complex.IsExactOn` is stated in. -/
theorem contourIntegral_eq_zero_of_isExactOn {s : Set ℂ} {γ : Path a a}
    (hf : ContinuousOn f s) (hfe : IsExactOn f s) (hγ : γ.IsPwC1) (hγs : ∀ t, γ t ∈ s) :
    contourIntegral γ f = 0 := by
  obtain ⟨F, hF⟩ := hfe
  exact contourIntegral_eq_zero_of_hasDerivAt (F := F) hf hF hγ hγs

/-! ### Powers -/

/-- `∫_γ (z − c)^n dz = ((b − c)^{n+1} − (a − c)^{n+1}) / (n + 1)` for `n : ℕ` and a piecewise `C¹`
path `γ` from `a` to `b`. -/
theorem contourIntegral_sub_pow (n : ℕ) (c : ℂ) {a b : ℂ} {γ : Path a b} (hγ : γ.IsPwC1) :
    contourIntegral γ (fun z ↦ (z - c) ^ n) =
      ((b - c) ^ (n + 1) - (a - c) ^ (n + 1)) / (n + 1) := by
  have hn : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
  have hF : ∀ z : ℂ, z ∈ (univ : Set ℂ) →
      HasDerivAt (fun w : ℂ ↦ (w - c) ^ (n + 1) / (n + 1)) ((z - c) ^ n) z := by
    intro z _
    have h2 := (((hasDerivAt_id z).sub_const c).pow (n + 1)).div_const ((n : ℂ) + 1)
    have hcast : ((n + 1 : ℕ) : ℂ) = (n : ℂ) + 1 := by push_cast; ring
    rw [hcast] at h2
    simpa [mul_comm, mul_div_assoc, div_self hn] using h2
  rw [contourIntegral_eq_sub (F := fun w : ℂ ↦ (w - c) ^ (n + 1) / (n + 1))
    (by fun_prop) hF hγ fun _ ↦ mem_univ _, div_sub_div_same]

/-- `∫_γ (z − c)^n dz = 0` for `n : ℕ` around a closed piecewise `C¹` path. -/
theorem contourIntegral_sub_pow_loop (n : ℕ) (c : ℂ) {a : ℂ} {γ : Path a a} (hγ : γ.IsPwC1) :
    contourIntegral γ (fun z ↦ (z - c) ^ n) = 0 := by
  rw [contourIntegral_sub_pow n c hγ, sub_self, zero_div]

/-- `∫_γ (z − c)^n dz = 0` for an integer `n ≤ -2` around a closed piecewise `C¹` path avoiding `c`.
-/
theorem contourIntegral_sub_zpow_loop {n : ℤ} (hn : n ≤ -2) (c : ℂ) {a : ℂ} {γ : Path a a}
    (hγ : γ.IsPwC1) (hγc : ∀ t, γ t ≠ c) :
    contourIntegral γ (fun z ↦ (z - c) ^ n) = 0 := by
  have hn1 : (n : ℂ) + 1 ≠ 0 := by
    have : n + 1 ≠ 0 := by omega
    exact_mod_cast fun h ↦ this (by exact_mod_cast h)
  set s : Set ℂ := {z : ℂ | z ≠ c} with hs
  have hF : ∀ z ∈ s, HasDerivAt (fun w : ℂ ↦ (w - c) ^ (n + 1) / (n + 1)) ((z - c) ^ n) z := by
    intro z hz
    have hz0 : z - c ≠ 0 := sub_ne_zero.mpr hz
    have h := (hasDerivAt_zpow (n + 1) (z - c) (Or.inl hz0)).comp z ((hasDerivAt_id z).sub_const c)
    have h2 := h.div_const ((n : ℂ) + 1)
    have hcast : ((n + 1 : ℤ) : ℂ) = (n : ℂ) + 1 := by push_cast; ring
    simp only [Function.comp_def, mul_one, add_sub_cancel_right, hcast] at h2
    simpa [mul_comm, mul_div_assoc, div_self hn1] using h2
  have hcont : ContinuousOn (fun z : ℂ ↦ (z - c) ^ n) s := by
    refine ContinuousOn.zpow₀ (by fun_prop) n fun z hz ↦ Or.inl (sub_ne_zero.mpr hz)
  rw [contourIntegral_eq_sub (F := fun w : ℂ ↦ (w - c) ^ (n + 1) / (n + 1)) hcont hF hγ
    fun t ↦ hγc t, sub_self]

/-! ### The primitive of `(z − c)⁻¹` on a slit plane -/

/-- On the plane slit from `c` along the ray in the negative real direction, `log (z − c)` is a
primitive of `(z − c)⁻¹`, so the contour integral of `(z − c)⁻¹` along a piecewise `C¹` path
avoiding the slit is a difference of logarithms. -/
theorem contourIntegral_sub_inv_slitPlane {a b c : ℂ} {γ : Path a b} (hγ : γ.IsPwC1)
    (hγs : ∀ t, γ t - c ∈ slitPlane) :
    contourIntegral γ (fun z ↦ (z - c)⁻¹) = log (b - c) - log (a - c) := by
  set s : Set ℂ := {z : ℂ | z - c ∈ slitPlane} with hs
  have hF : ∀ z ∈ s, HasDerivAt (fun w : ℂ ↦ log (w - c)) ((z - c)⁻¹) z := by
    intro z hz
    simpa using ((hasDerivAt_id z).sub_const c).clog hz
  have hcont : ContinuousOn (fun z : ℂ ↦ (z - c)⁻¹) s := by
    refine ContinuousOn.inv₀ (by fun_prop) fun z hz ↦ slitPlane_ne_zero hz
  exact contourIntegral_eq_sub (F := fun w : ℂ ↦ log (w - c)) hcont hF hγ hγs

/-! ### The winding number -/

/-- The **winding number** of a closed path `γ` about a point `c`:

`windingNumber γ c = (2πi)⁻¹ ∫_γ (z − c)⁻¹ dz`.

For a piecewise `C¹` loop avoiding `c` it is the number of times `γ` turns around `c` (integrality
is `Complex.exists_windingNumber_eq_intCast`, in a later module); where the integrand is not
integrable along `γ`, as it can be when `γ` meets `c`, the integral is `0` and so is this number. -/
def windingNumber {a : ℂ} (γ : Path a a) (c : ℂ) : ℂ :=
  (2 * Real.pi * Complex.I)⁻¹ * contourIntegral γ fun z ↦ (z - c)⁻¹

/-- Unfolding lemma for `Complex.windingNumber`. -/
theorem windingNumber_def {a : ℂ} (γ : Path a a) (c : ℂ) :
    windingNumber γ c = (2 * Real.pi * Complex.I)⁻¹ * contourIntegral γ fun z ↦ (z - c)⁻¹ := rfl

/-- Reversing a loop negates its winding number. -/
theorem windingNumber_symm {a : ℂ} (γ : Path a a) (c : ℂ) :
    windingNumber γ.symm c = -windingNumber γ c := by
  rw [windingNumber_def, windingNumber_def, contourIntegral_symm, mul_neg]

/-- **The positively oriented circle winds once about every interior point.** -/
theorem windingNumber_circle {c w : ℂ} {R : ℝ} (hw : w ∈ ball c R) :
    windingNumber (Path.circle c R) w = 1 := by
  rw [windingNumber_def, contourIntegral_circle, circleIntegral.integral_sub_inv_of_mem_ball hw,
    inv_mul_cancel₀ two_pi_I_ne_zero]

/-- The positively oriented circle winds once about its own centre, for `R ≠ 0`. -/
theorem windingNumber_circle_center (c : ℂ) {R : ℝ} (hR : R ≠ 0) :
    windingNumber (Path.circle c R) c = 1 := by
  rw [windingNumber_def, contourIntegral_circle, circleIntegral.integral_sub_center_inv c hR,
    inv_mul_cancel₀ two_pi_I_ne_zero]

/-- **A point outside a disc containing the loop is not wound around.** If a piecewise `C¹`
loop lies in the disc `ball p r` and `w` is outside that disc, then `windingNumber γ w = 0`.

`(z − w)⁻¹` is holomorphic on the disc, hence has a primitive there
(`DifferentiableOn.isExactOn_ball`), and the fundamental theorem applies. -/
theorem windingNumber_eq_zero_of_notMem {a p w : ℂ} {r : ℝ} {γ : Path a a} (hγ : γ.IsPwC1)
    (hγs : ∀ t, γ t ∈ ball p r) (hw : w ∉ ball p r) : windingNumber γ w = 0 := by
  have hne : ∀ z ∈ ball p r, z - w ≠ 0 := by
    intro z hz h
    exact hw (by rwa [sub_eq_zero.mp h] at hz)
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ (z - w)⁻¹) (ball p r) := fun z hz ↦
    (((differentiableAt_id.sub_const w).inv (hne z hz)).differentiableWithinAt)
  rw [windingNumber_def,
    contourIntegral_eq_zero_of_isExactOn hdiff.continuousOn hdiff.isExactOn_ball hγ hγs, mul_zero]

end Complex
