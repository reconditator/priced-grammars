/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# Piecewise `C¹` paths and their velocity

A contour integral is an integral along a path that is smooth enough for its velocity to
exist. This file supplies that regularity layer on top of Mathlib's `Path`: the velocity
`Path.velocity`, the predicate `Path.IsC1` for a continuously differentiable path, the
predicate `Path.IsPwC1` for a piecewise `C¹` path, and the two concrete contours every text
starts from — the straight segment (Mathlib's `Path.segment`) and the positively oriented
circle `Path.circle`.

## Main definitions

* `Path.velocity γ` — the velocity `γ'` of a path, as a function `ℝ → E`.
* `Path.IsC1 γ` — `γ.extend` is continuously differentiable on `[0, 1]`.
* `Path.IsPwC1 γ` — `γ` is a finite concatenation of `C¹` paths.
* `Path.circle c R` — the positively oriented circle `t ↦ c + R e^{2πit}` of centre `c` and
  radius `R`, as a loop at `c + R`.
* `Path.c1Length γ` — the quantity `∫₀¹ ‖γ' t‖ dt`, the length of a `C¹` path.

## Main results

* `Path.IsC1.hasDerivWithinAt`, `Path.IsC1.hasDerivAt` — the defining derivative of a `C¹`
  path, on `[0, 1]` (one-sided at the endpoints) and at an interior point.
* `Path.velocity_segment`, `Path.velocity_circle` — the two velocities in closed form, at
  times in `[0, 1]`.
* `Path.IsC1.symm`, `Path.IsPwC1.symm`, `Path.IsPwC1.trans` — the closure properties
  (`Path.IsPwC1.trans` is the constructor of the inductive predicate).
* `Path.c1Length_segment`, `Path.c1Length_circle` — the sizes `‖b − a‖` and `2π|R|`.

## Modeling decisions

* Mathlib's `Path`, not a bare function on `[a, b]`. Two shapes are possible for "the path one
  integrates along": a structure bundling `a ≤ b`, a function `γ : ℝ → ℂ` and
  `ContDiffOn ℝ 1 γ (Icc a b)`; or Mathlib's `Path x y` — a bundled continuous map on the unit
  interval with fixed endpoints — carrying smoothness as a *side condition*. This file takes
  the second, because Mathlib integrates a `1`-form along a `Path` (`curveIntegral`), with
  concatenation (`curveIntegral_trans`) and reversal (`curveIntegral_symm`), and states its
  Poincaré lemma for a convex set in the same terms; a separate structure would not connect to
  these. The cost of `Path` is the fixed parameter interval `[0, 1]`, paid once in
  `Path.circle`; the endpoints being type indices makes "the end of `γ₁` is the start of `γ₂`"
  a typing condition rather than a hypothesis.
* `IsC1` and `IsPwC1` are predicates. `Path.trans` of two `C¹` paths is *not* `C¹`: the
  velocity generally jumps at the join. So smoothness cannot be a field of a structure closed
  under concatenation. Instead `IsC1` is a predicate and `IsPwC1` is its closure under
  `Path.trans`, defined as an inductive predicate; statements needing a derivative are proved
  for `IsC1` and extended along that induction. Reversal `Path.symm` preserves both.
* The velocity is `derivWithin γ.extend unitInterval t`, matching Mathlib's `curveIntegralFun`:
  `Path.extend` because calculus wants a globally defined function, and `derivWithin` on the
  unit interval so that the endpoints `t = 0` and `t = 1` get the one-sided values rather than
  junk. Outside `[0, 1]` the velocity is a junk value.
* `Path.c1Length` is defined for every path; it is the arc length when the path is `C¹`.

## Scope

* `IsPwC1` recognises a path only as a `Path.trans` chain of `C¹` paths, with the parameter
  split `Path.trans` uses. A path that is piecewise `C¹` with respect to some other partition of
  `[0, 1]` is not shown to satisfy `IsPwC1`.
* `IsC1` asks for no regularity beyond `C¹` up to the endpoints: the velocity may vanish.
  Rectifiable paths that are not piecewise `C¹` are not treated.
* Additivity of `Path.c1Length` under `Path.trans` is not proved here.

## References

* L. V. Ahlfors, *Complex Analysis*, 3rd ed., Chapter 4 §1.
* J. B. Conway, *Functions of One Complex Variable I*, Chapter IV §1.

## Tags

path, curve, velocity, piecewise C1, circle, arc length

-/

@[expose] public section

open Set MeasureTheory Metric intervalIntegral
open scoped Topology Pointwise

noncomputable section

namespace unitInterval

/-- Reflecting the unit interval in `1/2` maps it onto itself. -/
theorem one_vadd_neg : (1 : ℝ) +ᵥ -unitInterval = unitInterval := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [Set.mem_neg] at hy
    obtain ⟨h0, h1⟩ := hy
    exact ⟨by simp only [vadd_eq_add]; linarith, by simp only [vadd_eq_add]; linarith⟩
  · rintro ⟨h0, h1⟩
    refine ⟨x - 1, ?_, by simp⟩
    rw [Set.mem_neg]
    exact ⟨by simp; linarith, by simp; linarith⟩

end unitInterval

namespace Path

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b c : E}

/-- The velocity of a path, `γ' t = derivWithin γ.extend [0,1] t`.

`Path.extend` is used because Mathlib's calculus expects globally defined functions, and
`derivWithin` on the unit interval rather than `deriv` so that the value at the endpoints
`t = 0` and `t = 1` is the one-sided derivative instead of junk. This is exactly the
derivative appearing in Mathlib's `curveIntegralFun`. -/
def velocity (γ : Path a b) : ℝ → E := derivWithin γ.extend unitInterval

/-- Unfolding lemma for `Path.velocity`. -/
theorem velocity_def (γ : Path a b) (t : ℝ) :
    γ.velocity t = derivWithin γ.extend unitInterval t := rfl

/-- A path is `C¹` when its extension to `ℝ` is continuously differentiable on `[0, 1]`.

This is the regularity Mathlib's `ContinuousOn.curveIntegrable_of_contDiffOn` asks for, and
it is the standard hypothesis in the definition of a contour integral. -/
def IsC1 (γ : Path a b) : Prop := ContDiffOn ℝ 1 γ.extend unitInterval

/-- Unfolding lemma for `Path.IsC1`. -/
theorem isC1_iff (γ : Path a b) : γ.IsC1 ↔ ContDiffOn ℝ 1 γ.extend unitInterval := Iff.rfl

/-- A `C¹` path is differentiable on `[0, 1]`. -/
theorem IsC1.differentiableOn {γ : Path a b} (h : γ.IsC1) :
    DifferentiableOn ℝ γ.extend unitInterval :=
  ContDiffOn.differentiableOn h one_ne_zero

/-- The defining derivative of a `C¹` path, one-sided at the endpoints. -/
theorem IsC1.hasDerivWithinAt {γ : Path a b} (h : γ.IsC1) {t : ℝ} (ht : t ∈ unitInterval) :
    HasDerivWithinAt γ.extend (γ.velocity t) unitInterval t :=
  (h.differentiableOn t ht).hasDerivWithinAt

/-- At an interior time a `C¹` path is differentiable in the two-sided sense. -/
theorem IsC1.hasDerivAt {γ : Path a b} (h : γ.IsC1) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt γ.extend (γ.velocity t) t :=
  (h.hasDerivWithinAt (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- The velocity of a `C¹` path is continuous on `[0, 1]`. -/
theorem IsC1.continuousOn_velocity {γ : Path a b} (h : γ.IsC1) :
    ContinuousOn γ.velocity unitInterval :=
  h.continuousOn_derivWithin uniqueDiffOn_Icc_zero_one le_rfl

/-- The velocity of a `C¹` path is interval integrable on `[0, 1]`. -/
theorem IsC1.intervalIntegrable_velocity {γ : Path a b} (h : γ.IsC1) :
    IntervalIntegrable γ.velocity volume 0 1 :=
  h.continuousOn_velocity.intervalIntegrable_of_Icc zero_le_one

/-! ### The constant path -/

/-- The constant path is `C¹`. -/
theorem isC1_refl (a : E) : (Path.refl a).IsC1 := by
  refine ContDiffOn.congr (f := fun _ : ℝ ↦ a) contDiff_const.contDiffOn fun t _ ↦ ?_
  simp [Path.refl_extend]

/-- The constant path has zero velocity. -/
@[simp]
theorem velocity_refl (a : E) : (Path.refl a).velocity = 0 := by
  ext t
  rw [velocity_def, derivWithin_congr (f := fun _ : ℝ ↦ a) (fun s _ ↦ by simp [Path.refl_extend])
      (by simp [Path.refl_extend])]
  simp

/-! ### The straight segment -/

/-- The straight segment is a `C¹` path. -/
theorem isC1_segment (a b : E) : (Path.segment a b).IsC1 := by
  refine ContDiffOn.congr (f := fun t : ℝ ↦ t • (b - a) + a) (by fun_prop) fun t ht ↦ ?_
  rw [Path.eqOn_extend_segment a b ht, AffineMap.lineMap_apply_module']

/-- The velocity of the straight segment from `a` to `b` is the constant `b - a` on `[0, 1]`. -/
theorem velocity_segment (a b : E) {t : ℝ} (ht : t ∈ unitInterval) :
    (Path.segment a b).velocity t = b - a := by
  have h := Path.eqOn_extend_segment a b
  have hd : HasDerivWithinAt (AffineMap.lineMap a b : ℝ → E) (b - a) unitInterval t :=
    AffineMap.hasDerivWithinAt_lineMap
  rw [velocity_def, derivWithin_congr h (h ht), hd.derivWithin (uniqueDiffOn_Icc_zero_one t ht)]

/-! ### Reversal -/

/-- The reverse of a `C¹` path is `C¹`. -/
theorem IsC1.symm {γ : Path a b} (h : γ.IsC1) : γ.symm.IsC1 := by
  have hsub : MapsTo (fun t : ℝ ↦ 1 - t) unitInterval unitInterval := fun t ht ↦ by
    constructor <;> [linarith [ht.2]; linarith [ht.1]]
  refine ContDiffOn.congr (f := fun t : ℝ ↦ γ.extend (1 - t))
    (h.comp (by fun_prop) hsub) fun t _ ↦ ?_
  rw [γ.extend_symm]

/-- The velocity of the reverse path is minus the velocity, read backwards. -/
theorem velocity_symm {γ : Path a b} (t : ℝ) :
    γ.symm.velocity t = -γ.velocity (1 - t) := by
  rw [velocity_def, velocity_def, γ.extend_symm, derivWithin_comp_const_sub,
    unitInterval.one_vadd_neg]

/-! ### The positively oriented circle -/

/-- The positively oriented circle of centre `c` and radius `R`, as a loop at `c + R`:
`t ↦ c + R e^{2πit}` for `t ∈ [0, 1]`.

Mathlib parametrises the circle by `circleMap c R θ = c + R e^{iθ}` on `[0, 2π]`; a `Path`
must live on `[0, 1]`, so the angle is scaled. `Complex.contourIntegral_circle` identifies the
resulting contour integral with Mathlib's `circleIntegral`. -/
protected def circle (c : ℂ) (R : ℝ) : Path (c + R) (c + R) where
  toFun t := circleMap c R (2 * Real.pi * t)
  continuous_toFun := by unfold circleMap; fun_prop
  source' := by simp [circleMap]
  target' := by simp [circleMap, mul_comm (2 * Real.pi : ℝ)]

/-- Values of `Path.circle`. -/
@[simp]
theorem circle_apply (c : ℂ) (R : ℝ) (t : unitInterval) :
    Path.circle c R t = circleMap c R (2 * Real.pi * t) := rfl

/-- On `[0, 1]` the extension of `Path.circle` is the rescaled `circleMap`. -/
theorem eqOn_extend_circle (c : ℂ) (R : ℝ) :
    EqOn (Path.circle c R).extend (fun t : ℝ ↦ circleMap c R (2 * Real.pi * t)) unitInterval :=
  fun _ ht ↦ Path.extend_apply _ ht

/-- The circle is a `C¹` path. -/
theorem isC1_circle (c : ℂ) (R : ℝ) : (Path.circle c R).IsC1 := by
  refine ContDiffOn.congr (f := fun t : ℝ ↦ circleMap c R (2 * Real.pi * t)) ?_
    (eqOn_extend_circle c R)
  exact ((contDiff_circleMap c R).comp
    (by fun_prop : ContDiff ℝ 1 fun t : ℝ ↦ 2 * Real.pi * t)).contDiffOn

/-- The velocity of the positively oriented circle: `γ' t = 2πi R e^{2πit}` for `t ∈ [0, 1]`. -/
theorem velocity_circle (c : ℂ) (R : ℝ) {t : ℝ} (ht : t ∈ unitInterval) :
    (Path.circle c R).velocity t =
      (2 * Real.pi : ℝ) • (circleMap 0 R (2 * Real.pi * t) * Complex.I) := by
  have h := eqOn_extend_circle c R
  have hd : HasDerivAt (fun t : ℝ ↦ circleMap c R (2 * Real.pi * t))
      ((2 * Real.pi : ℝ) • (circleMap 0 R (2 * Real.pi * t) * Complex.I)) t := by
    have h1 : HasDerivAt (circleMap c R) (circleMap 0 R (2 * Real.pi * t) * Complex.I)
        (2 * Real.pi * t) := by
      simpa [deriv_circleMap] using (differentiable_circleMap c R (2 * Real.pi * t)).hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * t) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    simpa [Function.comp_def, smul_eq_mul, mul_comm] using h1.scomp t h2
  rw [velocity_def, derivWithin_congr h (h ht),
    hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one t ht)]

/-! ### Piecewise `C¹` paths -/

/-- A path is *piecewise `C¹`* when it is a finite concatenation of `C¹` paths.

`Path.trans` of two `C¹` paths need not be `C¹` — the velocity can jump at the join — so this cannot
be a structure field; it is the inductive closure of `Path.IsC1` under `Path.trans`. A contour built
by concatenating `C¹` pieces (segments, arcs) is of this shape. -/
inductive IsPwC1 : ∀ {a b : E}, Path a b → Prop
  /-- A `C¹` path is piecewise `C¹`. -/
  | of_isC1 {a b : E} {γ : Path a b} (h : γ.IsC1) : IsPwC1 γ
  /-- A concatenation of piecewise `C¹` paths is piecewise `C¹`. -/
  | trans {a b c : E} {γ₁ : Path a b} {γ₂ : Path b c} (h₁ : IsPwC1 γ₁) (h₂ : IsPwC1 γ₂) :
      IsPwC1 (γ₁.trans γ₂)

/-- A `C¹` path is piecewise `C¹`. -/
theorem IsC1.isPwC1 {γ : Path a b} (h : γ.IsC1) : γ.IsPwC1 := IsPwC1.of_isC1 h

/-- The straight segment is piecewise `C¹`. -/
theorem isPwC1_segment (a b : E) : (Path.segment a b).IsPwC1 := (isC1_segment a b).isPwC1

/-- The circle is piecewise `C¹`. -/
theorem isPwC1_circle (c : ℂ) (R : ℝ) : (Path.circle c R).IsPwC1 := (isC1_circle c R).isPwC1

/-- The reverse of a piecewise `C¹` path is piecewise `C¹`. -/
theorem IsPwC1.symm {γ : Path a b} (h : γ.IsPwC1) : γ.symm.IsPwC1 := by
  induction h with
  | of_isC1 h => exact (h.symm).isPwC1
  | trans _ _ ih₁ ih₂ => rw [Path.trans_symm]; exact ih₂.trans ih₁

/-! ### Length -/

/-- The length of a `C¹` path, `∫₀¹ ‖γ' t‖ dt`.

The quantity is defined for every path; it is the arc length when the path is `C¹`. The
`ML`-bound `Complex.norm_contourIntegral_le` is stated for `C¹` paths, and
`Complex.norm_contourIntegral_le_of_isPwC1` states it for piecewise `C¹` paths with this same
quantity. -/
def c1Length (γ : Path a b) : ℝ := ∫ t in (0 : ℝ)..1, ‖γ.velocity t‖

/-- Unfolding lemma for `Path.c1Length`. -/
theorem c1Length_def (γ : Path a b) : γ.c1Length = ∫ t in (0 : ℝ)..1, ‖γ.velocity t‖ := rfl

/-- The length `Path.c1Length γ` is nonnegative, for every path `γ`. -/
theorem c1Length_nonneg (γ : Path a b) : 0 ≤ γ.c1Length :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ norm_nonneg _

/-- The length of the straight segment from `a` to `b` is `‖b - a‖`. -/
@[simp]
theorem c1Length_segment (a b : E) : (Path.segment a b).c1Length = ‖b - a‖ := by
  rw [c1Length_def, intervalIntegral.integral_congr (g := fun _ ↦ ‖b - a‖) fun t ht ↦ ?_]
  · simp
  · rw [uIcc_of_le zero_le_one] at ht
    rw [velocity_segment a b ht]

/-- The length of the circle of centre `c` and radius `R` is `2π|R|`. -/
@[simp]
theorem c1Length_circle (c : ℂ) (R : ℝ) : (Path.circle c R).c1Length = 2 * Real.pi * |R| := by
  rw [c1Length_def, intervalIntegral.integral_congr (g := fun _ ↦ 2 * Real.pi * |R|) fun t ht ↦ ?_]
  · simp [mul_comm]
  · rw [uIcc_of_le zero_le_one] at ht
    rw [velocity_circle c R ht]
    simp [abs_of_nonneg Real.pi_nonneg]

end Path
