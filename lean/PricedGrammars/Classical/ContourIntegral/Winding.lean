/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Topology.Homotopy.Path
public import PricedGrammars.Classical.ContourIntegral.FTC
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-!
# The winding number: integrality, local constancy, and homotopy invariance

`Complex.windingNumber γ c = (2πi)⁻¹ ∫_γ (z − c)⁻¹ dz` is defined in `FTC`. This file proves the
facts that make it a *topological* invariant rather than an integral: it is an integer on a closed
piecewise `C¹` path avoiding `c`, it is locally constant in `c` off the path, it vanishes on
unbounded preconnected sets avoiding the path, and it is invariant under `C²` homotopies avoiding
`c` that fix the base point.

The route to integrality is the multiplicative form of the fundamental theorem,
`exp (∫_γ (z − c)⁻¹ dz) = (b − c) / (a − c)` for every piecewise `C¹` path from `a` to `b`
avoiding `c`, followed by `Complex.exp_eq_one_iff` on a closed path.

## Main definitions

* `Complex.upperSemicircle` — the half-turn `t ↦ e^{iπt}` from `1` to `−1`, the path on which
  integrality fails.

## Main results

* `Complex.exp_contourIntegral_sub_inv` — the multiplicative fundamental theorem, for every
  piecewise `C¹` path avoiding `c`.
* `Complex.windingNumber_intCast`, `Complex.exists_windingNumber_eq_intCast` —
  **integrality**: the winding number of a closed piecewise `C¹` path about a point it avoids
  is an integer.
* `Complex.eventually_windingNumber_eq`, `Complex.continuousAt_windingNumber` —
  **local constancy** in `c` at every point off the image of a closed piecewise `C¹` path.
* `Complex.windingNumber_eq_of_isPreconnected`, `Complex.windingNumber_eq_zero_of_unbounded` —
  constancy on a preconnected set avoiding a closed piecewise `C¹` path, and **vanishing on an
  unbounded preconnected set** avoiding it.
* `Complex.norm_contourIntegral_le_of_isPwC1` — the `ML`-bound for a piecewise `C¹` path.
* `Complex.contourIntegral_add_eq_of_homotopy` — for a homotopy between two paths whose
  extension to `[0, 1]²` is `C²`, with image in an open set where `f` is holomorphic, the two
  contour integrals differ by the integrals along the paths traced by the endpoints; obtained
  from Mathlib's Poincaré lemma.
* `Complex.windingNumber_eq_of_homotopy` — two loops at the same base point, joined by such a
  `C²` homotopy fixing the base point with image in an open set not containing `c`, have the
  same winding number about `c`.
* `Complex.windingNumber_refl`, `Complex.windingNumber_trans` (piecewise `C¹` loops avoiding `c`) —
  the groupoid identities, with the reversal identity `Complex.windingNumber_symm` of
  `PricedGrammars.Classical.ContourIntegral.FTC`.

## Modeling decisions

* `Complex.windingNumber` is `ℂ`-valued and defined for every loop and every point; its value
  is meaningful when the loop is piecewise `C¹` and avoids the point. The `ℤ`-valued version is
  `Complex.windingNumberInt` in `WindingInt`.
* The multiplicative form is chosen because it is multiplicative along concatenation, so it
  extends from `C¹` paths to piecewise `C¹` paths by induction on `Path.IsPwC1`; a purely
  additive statement about `∫_γ (z − c)⁻¹` does not.
* Homotopies are Mathlib's `ContinuousMap.Homotopy` between the two paths viewed as maps on the
  unit interval, with the extra hypothesis that the extension to `[0, 1]²` is `C²`; this is the
  regularity Mathlib's Poincaré lemma is stated under.
* `Complex.upperSemicircle` is a witness: an open `C¹` path along which `(2πi)⁻¹ ∫ z⁻¹ dz` is
  `1/2`: `Complex.contourIntegral_upperSemicircle_inv` gives `∫ z⁻¹ dz = πi` along it, and
  `Complex.half_ne_intCast` shows `1/2` is no integer.

## Scope

* Homotopy invariance is proved for `C²` homotopies only, not for continuous ones; this is a
  scope decision inherited from the form of Mathlib's Poincaré lemma. For winding numbers the
  homotopy must fix the base point.
* Integrality needs a closed path; the two `upperSemicircle` theorems show it fails otherwise.
* Local constancy and the vanishing results hold off the image of the path only; that the
  unbounded component of the complement is an unbounded preconnected set is not stated here.
* No Jordan-curve statement (winding number `±1` inside a simple closed curve), argument
  principle or residue theorem is proved in this file.

## References

* L. V. Ahlfors, *Complex Analysis*, 3rd ed., Chapter 4 §2.1.
* J. B. Conway, *Functions of One Complex Variable I*, Chapter IV §4.

## Tags

winding number, index, homotopy invariance, complex analysis

-/

@[expose] public section

open Set MeasureTheory Metric Filter
open scoped Topology

noncomputable section

namespace Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable {a b c : ℂ} {f : ℂ → E}

/-! ### A constant path integrates to zero -/

/-- A path with constant value has zero velocity. -/
theorem velocity_eq_zero_of_const {a' b' : ℂ} {δ : Path a' b'} (h : ∀ t, δ t = a') :
    δ.velocity = 0 := by
  have hext : (δ.extend : ℝ → ℂ) = fun _ ↦ a' := by
    funext t
    exact h _
  funext t
  rw [Path.velocity_def, hext]
  simp

omit [CompleteSpace E] in
/-- The contour integral along a constant path vanishes. -/
theorem contourIntegral_eq_zero_of_const {a' b' : ℂ} {δ : Path a' b'} (h : ∀ t, δ t = a')
    (f : ℂ → E) : contourIntegral δ f = 0 := by
  rw [contourIntegral_eq, velocity_eq_zero_of_const h]
  simp

/-! ### The multiplicative fundamental theorem -/

/-- The multiplicative fundamental theorem for a `C¹` path: if `γ` runs from `a` to `b` and
avoids `c`, then `exp (∫_γ (z − c)⁻¹ dz) = (b − c) / (a − c)`.

By the classical integrating-factor argument: `exp(−∫₀ᵗ γ'/(γ − c)) · (γ t − c)` is constant
in `t`. -/
theorem exp_contourIntegral_sub_inv_of_isC1 {γ : Path a b} (hγ : γ.IsC1)
    (hc : ∀ t, γ t ≠ c) :
    Complex.exp (contourIntegral γ fun z ↦ (z - c)⁻¹) = (b - c) / (a - c) := by
  have hne : ∀ t : ℝ, γ.extend t - c ≠ 0 := by
    intro t
    have : γ.extend t ∈ range γ := by
      rw [← Path.extend_range]
      exact mem_range_self t
    obtain ⟨s, hs⟩ := this
    rw [sub_ne_zero, ← hs]
    exact hc s
  -- a globally continuous extension of the velocity
  set v : ℝ → ℂ := Set.IccExtend zero_le_one ((Icc (0 : ℝ) 1).domRestrict γ.velocity) with hv
  have hvcont : Continuous v :=
    Continuous.Icc_extend' (continuousOn_iff_continuous_domRestrict.mp hγ.continuousOn_velocity)
  have hveq : ∀ t ∈ unitInterval, v t = γ.velocity t := fun t ht ↦
    Set.IccExtend_of_mem zero_le_one _ ht
  set ψ : ℝ → ℂ := fun t ↦ v t * (γ.extend t - c)⁻¹ with hψ
  have hψcont : Continuous ψ :=
    hvcont.mul (((Path.continuous_extend γ).sub continuous_const).inv₀ hne)
  set F : ℝ → ℂ := fun t ↦ ∫ s in (0 : ℝ)..t, ψ s with hF
  have hFderiv : ∀ t : ℝ, HasDerivAt F (ψ t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hψcont.intervalIntegrable 0 t)
      (hψcont.stronglyMeasurable.stronglyMeasurableAtFilter) hψcont.continuousAt
  have hFcont : Continuous F := continuous_iff_continuousAt.mpr fun t ↦ (hFderiv t).continuousAt
  set u : ℝ → ℂ := fun t ↦ Complex.exp (-F t) * (γ.extend t - c) with hu
  have hucont : Continuous u :=
    (hFcont.neg.cexp).mul ((Path.continuous_extend γ).sub continuous_const)
  have huderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt u 0 t := by
    intro t ht
    have h1 : HasDerivAt (fun s ↦ Complex.exp (-F s)) (Complex.exp (-F t) * (-ψ t)) t :=
      ((hFderiv t).neg).cexp
    have h2 := h1.mul ((hγ.hasDerivAt ht).sub_const c)
    have hvt : v t = γ.velocity t := hveq t (Ioo_subset_Icc_self ht)
    have h0 : γ.extend t - c ≠ 0 := hne t
    have : Complex.exp (-F t) * (-ψ t) * (γ.extend t - c)
        + Complex.exp (-F t) * γ.velocity t = 0 := by
      simp only [hψ]
      rw [hvt]
      field_simp
      ring
    rw [← this]
    exact h2
  have hconst : u 1 - u 0 = 0 := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      hucont.continuousOn huderiv intervalIntegrable_const
    simpa using this.symm
  have hI : F 1 = contourIntegral γ fun z ↦ (z - c)⁻¹ := by
    rw [hF, contourIntegral_eq]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    simp only [hψ]
    rw [hveq t ht, smul_eq_mul]
  have hF0 : F 0 = 0 := by simp [hF]
  have hu0 : u 0 = a - c := by simp only [hu]; simp [hF0]
  have hu1 : u 1 = Complex.exp (-(contourIntegral γ fun z ↦ (z - c)⁻¹)) * (b - c) := by
    simp only [hu]
    rw [hI, Path.extend_one]
  rw [sub_eq_zero, hu0, hu1] at hconst
  have hane : a - c ≠ 0 := by simpa [Path.extend_zero] using hne 0
  have hbne : b - c ≠ 0 := by simpa [Path.extend_one] using hne 1
  rw [Complex.exp_neg] at hconst
  field_simp at hconst ⊢
  rw [← hconst]

/-- **The multiplicative fundamental theorem.** For every piecewise `C¹` path from `a` to `b`
avoiding `c`, `exp (∫_γ (z − c)⁻¹ dz) = (b − c) / (a − c)`.

The multiplicative shape is what makes the induction over `Path.IsPwC1` go through:
concatenation turns into multiplication and the intermediate point cancels. -/
theorem exp_contourIntegral_sub_inv (c : ℂ) :
    ∀ {a b : ℂ} {γ : Path a b}, γ.IsPwC1 → (∀ t, γ t ≠ c) →
      Complex.exp (contourIntegral γ fun z ↦ (z - c)⁻¹) = (b - c) / (a - c) := by
  have hcont : ContinuousOn (fun z : ℂ ↦ (z - c)⁻¹) {z : ℂ | z ≠ c} := by
    refine ContinuousOn.inv₀ (by fun_prop) fun z hz ↦ sub_ne_zero.mpr hz
  intro a b γ hγ
  induction hγ with
  | @of_isC1 a b γ h => exact fun hc ↦ exp_contourIntegral_sub_inv_of_isC1 h hc
  | @trans a b d γ₁ γ₂ h₁ h₂ ih₁ ih₂ =>
      intro hc
      have hsub : range γ₁ ∪ range γ₂ ⊆ {z : ℂ | z ≠ c} := by
        rw [← Path.trans_range]
        rintro x ⟨t, rfl⟩
        exact hc t
      have hs₁ : ∀ t, γ₁ t ∈ {z : ℂ | z ≠ c} := fun t ↦ hsub (Or.inl ⟨t, rfl⟩)
      have hs₂ : ∀ t, γ₂ t ∈ {z : ℂ | z ≠ c} := fun t ↦ hsub (Or.inr ⟨t, rfl⟩)
      have hbne : b - c ≠ 0 := sub_ne_zero.mpr (by simpa using hs₁ 1)
      have hane : a - c ≠ 0 := sub_ne_zero.mpr (by simpa using hs₁ 0)
      rw [contourIntegral_trans (ContourIntegrable.of_isPwC1 hcont h₁ hs₁)
        (ContourIntegrable.of_isPwC1 hcont h₂ hs₂), Complex.exp_add, ih₁ hs₁, ih₂ hs₂]
      field_simp

/-- **`exp` of the loop integral is `1`.** Here the integrand is `(z − c)⁻¹` and the loop is
piecewise `C¹` and avoids `c`. -/
theorem exp_contourIntegral_sub_inv_loop {γ : Path a a} (hγ : γ.IsPwC1) (hc : ∀ t, γ t ≠ c) :
    Complex.exp (contourIntegral γ fun z ↦ (z - c)⁻¹) = 1 := by
  have hane : a - c ≠ 0 := sub_ne_zero.mpr (by simpa using hc 0)
  rw [exp_contourIntegral_sub_inv c hγ hc, div_self hane]

/-- **Integrality of the winding number.** The winding number of a closed piecewise `C¹` path
about a point it avoids is an integer. -/
theorem exists_windingNumber_eq_intCast {γ : Path a a} (hγ : γ.IsPwC1) (hc : ∀ t, γ t ≠ c) :
    ∃ n : ℤ, windingNumber γ c = (n : ℂ) := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (exp_contourIntegral_sub_inv_loop hγ hc)
  refine ⟨n, ?_⟩
  rw [windingNumber_def, hn, mul_left_comm, inv_mul_cancel₀ two_pi_I_ne_zero, mul_one]

/-- The upper unit semicircle `t ↦ e^{πit}`, a `C¹` path from `1` to `−1`. It is **not**
closed, and it is the witness that integrality fails without closedness. -/
protected def upperSemicircle : Path (1 : ℂ) (-1) where
  toFun t := circleMap 0 1 (Real.pi * t)
  continuous_toFun := by unfold circleMap; fun_prop
  source' := by simp [circleMap]
  target' := by simp [circleMap, Complex.exp_pi_mul_I]

/-- On `[0, 1]` the extension of the semicircle is the rescaled `circleMap`. -/
theorem eqOn_extend_upperSemicircle :
    EqOn Complex.upperSemicircle.extend (fun t : ℝ ↦ circleMap 0 1 (Real.pi * t)) unitInterval :=
  fun _ ht ↦ Path.extend_apply _ ht

/-- The semicircle is a `C¹` path. -/
theorem isC1_upperSemicircle : Complex.upperSemicircle.IsC1 := by
  refine ContDiffOn.congr (f := fun t : ℝ ↦ circleMap 0 1 (Real.pi * t)) ?_
    eqOn_extend_upperSemicircle
  exact ((contDiff_circleMap 0 1).comp
    (by fun_prop : ContDiff ℝ 1 fun t : ℝ ↦ Real.pi * t)).contDiffOn

/-- The velocity of the semicircle: `γ' t = πi e^{πit}` for `t ∈ [0, 1]`. -/
theorem velocity_upperSemicircle {t : ℝ} (ht : t ∈ unitInterval) :
    Complex.upperSemicircle.velocity t
      = (Real.pi : ℝ) • (circleMap 0 1 (Real.pi * t) * Complex.I) := by
  have h := eqOn_extend_upperSemicircle
  have hd : HasDerivAt (fun t : ℝ ↦ circleMap 0 1 (Real.pi * t))
      ((Real.pi : ℝ) • (circleMap 0 1 (Real.pi * t) * Complex.I)) t := by
    have h1 : HasDerivAt (circleMap 0 1) (circleMap 0 1 (Real.pi * t) * Complex.I)
        (Real.pi * t) := by
      simpa [deriv_circleMap] using (differentiable_circleMap 0 1 (Real.pi * t)).hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.pi * t) Real.pi t := by
      simpa using (hasDerivAt_id t).const_mul Real.pi
    simpa [Function.comp_def, smul_eq_mul, mul_comm] using h1.scomp t h2
  rw [Path.velocity_def, derivWithin_congr h (h ht),
    hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one t ht)]

/-- `∫ z⁻¹ dz` along the upper unit semicircle from `1` to `−1` is `πi` — half a turn. -/
theorem contourIntegral_upperSemicircle_inv :
    contourIntegral Complex.upperSemicircle (fun z : ℂ ↦ z⁻¹) = (Real.pi : ℂ) * Complex.I := by
  have key : ∀ t ∈ uIcc (0 : ℝ) 1,
      Complex.upperSemicircle.velocity t • (Complex.upperSemicircle.extend t)⁻¹
        = (Real.pi : ℂ) * Complex.I := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hne : circleMap 0 1 (Real.pi * t) ≠ 0 := by
      intro hz
      have hn := norm_circleMap_zero 1 (Real.pi * t)
      rw [hz] at hn
      simp at hn
    rw [velocity_upperSemicircle ht, eqOn_extend_upperSemicircle ht]
    simp only [Complex.real_smul, smul_eq_mul]
    field_simp
  rw [contourIntegral_eq, intervalIntegral.integral_congr key]
  simp

/-- The half `1/2` is no integer. -/
theorem half_ne_intCast (n : ℤ) : (1 / 2 : ℂ) ≠ (n : ℂ) := by
  intro h
  have h1 : ((1 : ℤ) : ℂ) = ((2 * n : ℤ) : ℂ) := by
    push_cast
    linear_combination 2 * h
  have h2 : (1 : ℤ) = 2 * n := by exact_mod_cast h1
  omega

/-- Integrality of the winding number of a closed piecewise `C¹` path about a point it avoids, in
the form that names the integer. -/
theorem windingNumber_intCast {γ : Path a a} (hγ : γ.IsPwC1) (hc : ∀ t, γ t ≠ c) :
    windingNumber γ c = ((Classical.choose (exists_windingNumber_eq_intCast hγ hc) : ℤ) : ℂ) :=
  Classical.choose_spec (exists_windingNumber_eq_intCast hγ hc)

/-! ### The groupoid identities -/

/-- A constant loop winds around nothing. -/
@[simp]
theorem windingNumber_refl (a c : ℂ) : windingNumber (Path.refl a) c = 0 := by
  rw [windingNumber_def, contourIntegral_eq_zero_of_const (fun _ ↦ rfl), mul_zero]

/-- The winding number about `c` of a concatenation of two piecewise `C¹` loops avoiding `c` is the
sum of their winding numbers. -/
theorem windingNumber_trans {γ₁ γ₂ : Path a a} (h₁ : γ₁.IsPwC1) (h₂ : γ₂.IsPwC1)
    (hc₁ : ∀ t, γ₁ t ≠ c) (hc₂ : ∀ t, γ₂ t ≠ c) :
    windingNumber (γ₁.trans γ₂) c = windingNumber γ₁ c + windingNumber γ₂ c := by
  have hcont : ContinuousOn (fun z : ℂ ↦ (z - c)⁻¹) {z : ℂ | z ≠ c} :=
    ContinuousOn.inv₀ (by fun_prop) fun z hz ↦ sub_ne_zero.mpr hz
  rw [windingNumber_def, windingNumber_def, windingNumber_def,
    contourIntegral_trans (ContourIntegrable.of_isPwC1 hcont h₁ hc₁)
      (ContourIntegrable.of_isPwC1 hcont h₂ hc₂), mul_add]

/-! ### An `ML`-bound for piecewise `C¹` paths -/

/-- The velocity of a piecewise `C¹` path is interval integrable on `[0, 1]`.

This is the `f = 1` case of contour integrability, and it is what upgrades the `ML`-bound of
`Integral` from `C¹` to piecewise `C¹` paths. -/
theorem intervalIntegrable_velocity_of_isPwC1 {γ : Path a b} (hγ : γ.IsPwC1) :
    IntervalIntegrable γ.velocity volume 0 1 := by
  have h : ContourIntegrable γ (fun _ : ℂ ↦ (1 : ℂ)) :=
    ContourIntegrable.of_isPwC1 (s := univ) continuousOn_const hγ fun _ ↦ mem_univ _
  have h0 : IntervalIntegrable (curveIntegralFun (contourForm (fun _ : ℂ ↦ (1 : ℂ))) γ)
      volume 0 1 := h
  have hfun : curveIntegralFun (contourForm (fun _ : ℂ ↦ (1 : ℂ))) γ = γ.velocity := by
    funext t
    rw [curveIntegralFun_contourForm]
    simp
  rwa [hfun] at h0

omit [CompleteSpace E] in
/-- **The `ML`-bound for a piecewise `C¹` path**: if `‖f‖ ≤ M` along the path, the contour integral
has norm at most `M` times the length of the path; the integral of a function that is not integrable
along the path is `0`. -/
theorem norm_contourIntegral_le_of_isPwC1 {γ : Path a b} {M : ℝ} (hγ : γ.IsPwC1)
    (hf : ∀ t ∈ unitInterval, ‖f (γ.extend t)‖ ≤ M) :
    ‖contourIntegral γ f‖ ≤ M * γ.c1Length := by
  have hM : 0 ≤ M := le_trans (norm_nonneg _) (hf 0 ⟨le_rfl, zero_le_one⟩)
  have hbound : IntervalIntegrable (fun t ↦ M * ‖γ.velocity t‖) volume 0 1 :=
    ((intervalIntegrable_velocity_of_isPwC1 hγ).norm).const_mul M
  rw [contourIntegral_eq]
  refine le_trans (intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_ hbound) ?_
  · filter_upwards with t ht
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hf t (Ioc_subset_Icc_self ht))
      (norm_nonneg (γ.velocity t))
  · rw [intervalIntegral.integral_const_mul, Path.c1Length_def]

/-! ### Local constancy in the point -/

/-- Two integers whose complex distance is less than `1` are equal. -/
theorem intCast_eq_of_norm_sub_lt_one {n m : ℤ} (h : ‖((n : ℂ) - (m : ℂ))‖ < 1) :
    n = m := by
  have hcast : ((n - m : ℤ) : ℂ) = (n : ℂ) - (m : ℂ) := by push_cast; ring
  rw [← hcast, Complex.norm_intCast] at h
  by_contra hne
  have h1 : (1 : ℤ) ≤ |n - m| := Int.one_le_abs (by omega)
  have h2 : (1 : ℝ) ≤ |((n - m : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast h1
  linarith

/-- **The winding number is locally constant in `c`.** Off the image of a piecewise `C¹` loop, `c`
has a neighbourhood on which `windingNumber γ ·` is constant.

By the `ML`-bound and integrality: nearby winding numbers differ by less than `1`, and two
integers that differ by less than `1` are equal. -/
theorem eventually_windingNumber_eq {γ : Path a a} (hγ : γ.IsPwC1) {c₀ : ℂ}
    (hc₀ : c₀ ∉ range γ) : ∀ᶠ c in 𝓝 c₀, windingNumber γ c = windingNumber γ c₀ := by
  have hclosed : IsClosed (range γ) := (isCompact_range γ.continuous).isClosed
  have hnonempty : (range γ).Nonempty := ⟨γ 0, mem_range_self 0⟩
  set d : ℝ := Metric.infDist c₀ (range γ) with hd
  have hdpos : 0 < d := (hclosed.notMem_iff_infDist_pos hnonempty).mp hc₀
  have hmem : ∀ t : ℝ, γ.extend t ∈ range γ := by
    intro t
    rw [← Path.extend_range]
    exact mem_range_self t
  have hd0 : ∀ t : ℝ, d ≤ ‖γ.extend t - c₀‖ := by
    intro t
    rw [← dist_eq_norm, dist_comm]
    exact Metric.infDist_le_dist_of_mem (hmem t)
  set L : ℝ := γ.c1Length with hL
  have hLnonneg : 0 ≤ L := Path.c1Length_nonneg γ
  set ε : ℝ := min (d / 2) (Real.pi * d ^ 2 / (L + 1)) with hε
  have hεpos : 0 < ε := lt_min (by linarith) (by positivity)
  filter_upwards [Metric.ball_mem_nhds c₀ hεpos] with c hc
  have hcc₀ : ‖c - c₀‖ < ε := by rwa [mem_ball, dist_eq_norm] at hc
  have hdc : ∀ t : ℝ, d / 2 ≤ ‖γ.extend t - c‖ := by
    intro t
    have h1 : ‖γ.extend t - c₀‖ ≤ ‖γ.extend t - c‖ + ‖c - c₀‖ := by
      simpa using norm_sub_le_norm_sub_add_norm_sub (γ.extend t) c c₀
    have h2 : ‖c - c₀‖ ≤ d / 2 := le_trans hcc₀.le (min_le_left _ _)
    linarith [hd0 t]
  have hcne : ∀ t, γ t ≠ c := by
    intro t hh
    have := hdc t
    rw [Path.extend_apply γ t.2] at this
    simp only [Subtype.coe_eta, hh, sub_self, norm_zero] at this
    linarith
  have hc₀ne : ∀ t, γ t ≠ c₀ := by
    intro t hh
    exact hc₀ ⟨t, hh⟩
  -- both winding numbers are integers
  obtain ⟨n, hn⟩ := exists_windingNumber_eq_intCast hγ hcne
  obtain ⟨m, hm⟩ := exists_windingNumber_eq_intCast hγ hc₀ne
  -- the two integrands are contour integrable
  have hcont₁ : ContinuousOn (fun z : ℂ ↦ (z - c)⁻¹) (range γ) := by
    refine ContinuousOn.inv₀ (by fun_prop) fun z hz ↦ ?_
    obtain ⟨t, rfl⟩ := hz
    exact sub_ne_zero.mpr (hcne t)
  have hcont₂ : ContinuousOn (fun z : ℂ ↦ (z - c₀)⁻¹) (range γ) := by
    refine ContinuousOn.inv₀ (by fun_prop) fun z hz ↦ ?_
    obtain ⟨t, rfl⟩ := hz
    exact sub_ne_zero.mpr (hc₀ne t)
  have hi₁ : ContourIntegrable γ (fun z : ℂ ↦ (z - c)⁻¹) :=
    ContourIntegrable.of_isPwC1 hcont₁ hγ fun t ↦ mem_range_self t
  have hi₂ : ContourIntegrable γ (fun z : ℂ ↦ (z - c₀)⁻¹) :=
    ContourIntegrable.of_isPwC1 hcont₂ hγ fun t ↦ mem_range_self t
  have hform : contourForm (fun z : ℂ ↦ (z - c)⁻¹ - (z - c₀)⁻¹)
      = contourForm (fun z : ℂ ↦ (z - c)⁻¹) - contourForm (fun z : ℂ ↦ (z - c₀)⁻¹) := by
    funext z
    refine ContinuousLinearMap.ext fun w ↦ ?_
    simp
    ring
  -- the pointwise bound on the difference of integrands
  set M : ℝ := ‖c - c₀‖ / (d / 2 * d) with hM
  have hpoint : ∀ t ∈ unitInterval,
      ‖(γ.extend t - c)⁻¹ - (γ.extend t - c₀)⁻¹‖ ≤ M := by
    intro t _
    have h1 : γ.extend t - c ≠ 0 := by
      intro hz
      have := hdc t
      rw [hz, norm_zero] at this
      linarith
    have h2 : γ.extend t - c₀ ≠ 0 := by
      intro hz
      have := hd0 t
      rw [hz, norm_zero] at this
      linarith
    have key : (γ.extend t - c)⁻¹ - (γ.extend t - c₀)⁻¹
        = (c - c₀) / ((γ.extend t - c) * (γ.extend t - c₀)) := by
      field_simp
      ring
    rw [key, norm_div, norm_mul, hM]
    have hp1 : 0 < ‖γ.extend t - c‖ := norm_pos_iff.mpr h1
    have hp2 : 0 < ‖γ.extend t - c₀‖ := norm_pos_iff.mpr h2
    apply div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
    exact mul_le_mul (hdc t) (hd0 t) (by linarith) (by linarith)
  -- the ML bound on the difference of integrals
  have hdiff : ‖contourIntegral γ (fun z : ℂ ↦ (z - c)⁻¹)
      - contourIntegral γ (fun z : ℂ ↦ (z - c₀)⁻¹)‖ ≤ M * L := by
    rw [← contourIntegral_sub hi₁ hi₂]
    exact norm_contourIntegral_le_of_isPwC1 hγ hpoint
  -- turn it into a bound on the winding numbers
  have hwd : ‖windingNumber γ c - windingNumber γ c₀‖ ≤ (2 * Real.pi)⁻¹ * (M * L) := by
    rw [windingNumber_def, windingNumber_def, ← mul_sub, norm_mul, norm_inv]
    have hnorm : ‖(2 * (Real.pi : ℂ) * Complex.I)‖ = 2 * Real.pi := by
      simp [abs_of_nonneg Real.pi_nonneg]
    rw [hnorm]
    exact mul_le_mul_of_nonneg_left hdiff (by positivity)
  have hpid : (0 : ℝ) < Real.pi * d ^ 2 := by positivity
  have hXL : ‖c - c₀‖ * L < Real.pi * d ^ 2 := by
    have h1 : ‖c - c₀‖ < Real.pi * d ^ 2 / (L + 1) := lt_of_lt_of_le hcc₀ (min_le_right _ _)
    rcases eq_or_lt_of_le hLnonneg with h | h
    · rw [← h, mul_zero]; exact hpid
    · refine lt_of_lt_of_le (mul_lt_mul_of_pos_right h1 h) ?_
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith
  have hML : M * L < 2 * Real.pi := by
    have hd2 : (0 : ℝ) < d / 2 * d := by positivity
    rw [hM, div_mul_eq_mul_div, div_lt_iff₀ hd2]
    have hrw : 2 * Real.pi * (d / 2 * d) = Real.pi * d ^ 2 := by ring
    rw [hrw]
    exact hXL
  have hlt : ‖windingNumber γ c - windingNumber γ c₀‖ < 1 := by
    calc ‖windingNumber γ c - windingNumber γ c₀‖ ≤ (2 * Real.pi)⁻¹ * (M * L) := hwd
      _ < (2 * Real.pi)⁻¹ * (2 * Real.pi) :=
          mul_lt_mul_of_pos_left hML (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  rw [hn, hm] at hlt
  have := intCast_eq_of_norm_sub_lt_one hlt
  rw [hn, hm, this]

/-- The winding number is continuous in `c` off the image of a piecewise `C¹` loop. -/
theorem continuousAt_windingNumber {γ : Path a a} (hγ : γ.IsPwC1) {c₀ : ℂ}
    (hc₀ : c₀ ∉ range γ) : ContinuousAt (windingNumber γ) c₀ := by
  have h : windingNumber γ =ᶠ[𝓝 c₀] fun _ ↦ windingNumber γ c₀ :=
    eventually_windingNumber_eq hγ hc₀
  exact ContinuousAt.congr continuousAt_const h.symm

/-! ### Constancy on a connected set, and the unbounded component -/

/-- **The winding number is constant on a preconnected set avoiding a piecewise `C¹` loop**, by
local constancy. -/
theorem windingNumber_eq_of_isPreconnected {γ : Path a a} (hγ : γ.IsPwC1) {U : Set ℂ}
    (hU : IsPreconnected U) (hUs : ∀ c ∈ U, c ∉ range γ) {c₁ c₂ : ℂ} (h₁ : c₁ ∈ U)
    (h₂ : c₂ ∈ U) : windingNumber γ c₁ = windingNumber γ c₂ := by
  set k : ℂ := windingNumber γ c₁ with hk
  set A : Set ℂ := interior {c : ℂ | windingNumber γ c = k} with hA
  set B : Set ℂ := interior {c : ℂ | windingNumber γ c ≠ k} with hB
  have hcover : U ⊆ A ∪ B := by
    intro z hz
    have hev := eventually_windingNumber_eq hγ (hUs z hz)
    rcases eq_or_ne (windingNumber γ z) k with hck | hck
    · refine Or.inl (mem_interior_iff_mem_nhds.mpr ?_)
      filter_upwards [hev] with x hx
      show windingNumber γ x = k
      rw [hx]
      exact hck
    · refine Or.inr (mem_interior_iff_mem_nhds.mpr ?_)
      filter_upwards [hev] with x hx
      show windingNumber γ x ≠ k
      rw [hx]
      exact hck
  have hdisj : ∀ x, x ∈ U ∩ (A ∩ B) → False := by
    intro x hx
    have e1 : x ∈ {z : ℂ | windingNumber γ z = k} := interior_subset hx.2.1
    have e2 : x ∈ {z : ℂ | windingNumber γ z ≠ k} := interior_subset hx.2.2
    exact e2 e1
  have hAne : (U ∩ A).Nonempty := by
    refine ⟨c₁, h₁, ?_⟩
    have hev := eventually_windingNumber_eq hγ (hUs c₁ h₁)
    refine mem_interior_iff_mem_nhds.mpr ?_
    filter_upwards [hev] with x hx
    show windingNumber γ x = k
    rw [hx]
  by_contra hne
  have hBne : (U ∩ B).Nonempty := by
    refine ⟨c₂, h₂, ?_⟩
    have hev := eventually_windingNumber_eq hγ (hUs c₂ h₂)
    refine mem_interior_iff_mem_nhds.mpr ?_
    filter_upwards [hev] with x hx
    show windingNumber γ x ≠ k
    rw [hx]
    exact fun hcc ↦ hne hcc.symm
  obtain ⟨x, hx⟩ := hU A B isOpen_interior isOpen_interior hcover hAne hBne
  exact hdisj x hx

/-- The winding number of a piecewise `C¹` loop vanishes at every point of large norm. -/
theorem exists_windingNumber_eq_zero_of_norm_le {γ : Path a a} (hγ : γ.IsPwC1) :
    ∃ r : ℝ, 0 < r ∧ ∀ c : ℂ, r ≤ ‖c‖ → windingNumber γ c = 0 := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mp
    (isCompact_range γ.continuous).isBounded
  refine ⟨max R 0 + 1, by positivity, fun c hc ↦ ?_⟩
  have hball : ∀ t, γ t ∈ ball (0 : ℂ) (max R 0 + 1) := by
    intro t
    have : γ t ∈ closedBall (0 : ℂ) R := hR (mem_range_self t)
    rw [mem_closedBall, dist_eq_norm, sub_zero] at this
    rw [mem_ball, dist_eq_norm, sub_zero]
    have : ‖γ t‖ ≤ max R 0 := le_trans this (le_max_left _ _)
    linarith
  refine windingNumber_eq_zero_of_notMem hγ hball ?_
  rw [mem_ball, dist_eq_norm, sub_zero]
  linarith

/-- **Vanishing on the unbounded component.** The winding number of a piecewise `C¹` loop is zero at
every point of an unbounded preconnected set that avoids the loop. -/
theorem windingNumber_eq_zero_of_unbounded {γ : Path a a} (hγ : γ.IsPwC1) {U : Set ℂ}
    (hU : IsPreconnected U) (hUs : ∀ c ∈ U, c ∉ range γ) (hub : ¬Bornology.IsBounded U)
    {c : ℂ} (hc : c ∈ U) : windingNumber γ c = 0 := by
  obtain ⟨r, _, hr⟩ := exists_windingNumber_eq_zero_of_norm_le hγ
  obtain ⟨c', hc', hc'r⟩ : ∃ c' ∈ U, r ≤ ‖c'‖ := by
    by_contra hcon
    refine hub (isBounded_iff_forall_norm_le.mpr ⟨r, fun x hx ↦ ?_⟩)
    by_contra hx2
    exact hcon ⟨x, hx, le_of_not_ge hx2⟩
  rw [windingNumber_eq_of_isPreconnected hγ hU hUs hc hc']
  exact hr c' hc'r

/-! ### Homotopy invariance -/

omit [CompleteSpace E] in
/-- **Homotopy invariance of the contour integral**, transported from Mathlib's Poincaré
lemma. If two paths are joined by a `C²` homotopy whose image lies in an open set on which
`f` is holomorphic, then the two contour integrals differ by the integrals along the two
paths traced by the endpoints. -/
theorem contourIntegral_add_eq_of_homotopy {a₁ b₁ a₂ b₂ : ℂ} {γ₁ : Path a₁ b₁} {γ₂ : Path a₂ b₂}
    {s : Set ℂ} (φ : (γ₁ : C(unitInterval, ℂ)).Homotopy γ₂) (hso : IsOpen s)
    (hf : DifferentiableOn ℂ f s) (hsub : range φ ⊆ s)
    (hcd : ContDiffOn ℝ 2
      (fun xy : ℝ × ℝ ↦ Set.IccExtend zero_le_one (φ.extend xy.1) xy.2) (Icc 0 1)) :
    contourIntegral γ₁ f + contourIntegral (φ.evalAt 1) f
      = contourIntegral γ₂ f + contourIntegral (φ.evalAt 0) f := by
  set ω : ℂ → ℂ →L[ℂ] E := contourForm f with hωdef
  set dω : ℂ → ℂ →L[ℝ] ℂ →L[ℂ] E := fun x ↦
    (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
      (ContinuousLinearMap.smulRightL ℂ ℂ E 1 (deriv f x))).restrictScalars ℝ with hdωdef
  have hωs : ∀ x ∈ s, HasFDerivWithinAt ω (dω x) s x := by
    intro x hx
    have hd : HasDerivAt f (deriv f x) x := (hf.differentiableAt (hso.mem_nhds hx)).hasDerivAt
    have h2 : HasDerivAt ω (ContinuousLinearMap.smulRightL ℂ ℂ E 1 (deriv f x)) x :=
      (ContinuousLinearMap.smulRightL ℂ ℂ E 1).hasFDerivAt.comp_hasDerivAt x hd
    exact (h2.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have hval : ∀ x u v : ℂ, dω x u v = u • v • deriv f x := by
    intro x u v
    simp [hdωdef]
  have hmain := φ.curveIntegral_add_curveIntegral_eq_of_hasFDerivWithinAt (t := range φ)
    (ω := ω) (dω := dω) (fun _ _ _ _ ↦ mem_range_self _)
    (fun x hx ↦ (hωs x (hsub hx)).mono hsub)
    (by
      rw [(isCompact_range <| map_continuous _).isClosed.closure_eq]
      exact fun x hx ↦ (hωs x (hsub hx)).continuousWithinAt.mono hsub)
    (by intro x _ u _ v _; rw [hval, hval, smul_comm]) hcd
  simpa only [contourIntegral, hωdef] using hmain

/-- **Homotopy invariance of the winding number.** Two loops at the same base point joined by
a `C²` homotopy through loops fixing the base point, whose image avoids `c`, have the same
winding number about `c`. -/
theorem windingNumber_eq_of_homotopy {a : ℂ} {γ₁ γ₂ : Path a a} {s : Set ℂ}
    (φ : (γ₁ : C(unitInterval, ℂ)).Homotopy γ₂) (hso : IsOpen s) (hsub : range φ ⊆ s)
    (hcs : c ∉ s)
    (hcd : ContDiffOn ℝ 2
      (fun xy : ℝ × ℝ ↦ Set.IccExtend zero_le_one (φ.extend xy.1) xy.2) (Icc 0 1))
    (hfix₀ : ∀ u : unitInterval, φ (u, 0) = a) (hfix₁ : ∀ u : unitInterval, φ (u, 1) = a) :
    windingNumber γ₁ c = windingNumber γ₂ c := by
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ (z - c)⁻¹) s := by
    intro z hz
    have : z - c ≠ 0 := sub_ne_zero.mpr fun h ↦ hcs (h ▸ hz)
    exact ((differentiableAt_id.sub_const c).inv this).differentiableWithinAt
  have hmain := contourIntegral_add_eq_of_homotopy (f := fun z : ℂ ↦ (z - c)⁻¹) φ hso hdiff hsub hcd
  have hev1 : ∀ t : unitInterval, (φ.evalAt (1 : unitInterval)) t = γ₁ 1 := by
    intro t
    change φ (t, 1) = γ₁ 1
    rw [hfix₁ t, γ₁.target]
  have hev0 : ∀ t : unitInterval, (φ.evalAt (0 : unitInterval)) t = γ₁ 0 := by
    intro t
    change φ (t, 0) = γ₁ 0
    rw [hfix₀ t, γ₁.source]
  have h1 : contourIntegral (φ.evalAt (1 : unitInterval)) (fun z : ℂ ↦ (z - c)⁻¹) = 0 :=
    contourIntegral_eq_zero_of_const hev1 _
  have h0 : contourIntegral (φ.evalAt (0 : unitInterval)) (fun z : ℂ ↦ (z - c)⁻¹) = 0 :=
    contourIntegral_eq_zero_of_const hev0 _
  rw [h1, h0, add_zero, add_zero] at hmain
  rw [windingNumber_def, windingNumber_def, hmain]

end Complex
