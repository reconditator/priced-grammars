/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.SingularityAnalysis.TreeSystemPuiseuxCoordinates
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailClassBlock
public import PricedGrammars.DerivationLaw.SizeLaw.SeriesAtOne
import PricedGrammars.Classical.Calculus.BorderedSquareRootBranch
import PricedGrammars.Classical.PolynomialSystem.MarkedSeries
import PricedGrammars.DerivationLaw.Census.SizeLawReducible

/-!
# The form at `z = 1` on a critical class

Let `C` be a critical class of height `k ≥ 1` of a polynomial system that finishes, and suppose that
every rule of smaller height has the form at one. In the variable `t = (1 − z) ^ (2^{−k})` the rules
below `C` are `1 + t² ω(t)` with `ω` analytic, so they enter the equations of `C` at the order of
the quadratic term of the class. The equations then have an analytic branch through `−c` on `C`, `c`
the size constant, and that branch is the tree function.

## Main definitions

* `MonotonePolySystem.classPoint` — the point `κ(t, ξ)`: `ξ` on `C`, `t ω_S(t)` off `C`.
* `MonotonePolySystem.classRemainder` — `Φ(t, ξ)`, with which the equations of `C` read
  `ξ = M_C ξ + t Φ(t, ξ)`, `M_C` the block of the mean matrix on `C`.

## Main results

All for a system that finishes (`leastSolution = 1`), with a Perron pair at every critical class and
`c` a solution of the recursion of the size constant.

* `MonotonePolySystem.exists_class_branch` — the analytic branch on `C`, for any analytic data `ω`
  with `ω(0) = −c` at the rules of height `k − 1` and `ω(0) = 0` at the lower ones.
* `MonotonePolySystem.hasSeriesAtOne_of_mem_class` — the form at one on `C`, from the form at every
  rule of smaller height.

## Modeling decisions

* The branch is a function `ξ` into `ℂ^V` of which only the coordinates in `C` are constrained; at a
  rule `S` off `C` the equation reads `t ω_S(t)`.
* `classRemainder` is written with a number `m`, for `1 − z = t ^ (m + 2)`, and read at
  `m + 2 = 2ᵏ`; so `m = 0` exactly at height one.
* `ω` is given at every rule. Its value at `0` is asked only at rules of height below that of `C`;
  a rule off `C` referenced from `C` is one of them
  (`PricedGrammars.DepthTail.ruleHeight_add_one_le_classHeight_of_exit`).

## Scope

* The rules in no critical class are not treated here.

## Tags

critical class, square-root singularity, tree function, height, Perron vector
-/

@[expose] public section

open Filter Matrix PricedGrammars PricedGrammars.DepthTail
open scoped Topology

noncomputable section

namespace MonotonePolySystem

/-! ### The equations of a class as one equation in `(t, ξ)` -/

section ClassEquation

variable {V : Type*} [Fintype V]

open scoped Classical in
/-- The point `κ(t, ξ)`: `ξ` on `C` and `t ω_S(t)` at a rule `S` off `C`. -/
def classPoint (C : Set V) (ω : V → ℂ → ℂ) (p : ℂ × (C → ℂ)) (S : V) : ℂ :=
  if h : S ∈ C then p.2 ⟨S, h⟩ else p.1 * ω S p.1

open scoped Classical in
/-- The right-hand side `Φ_R(t, ξ) = Σ_{S ∉ C} M(R, S) ω_S(t) + T_R(t, κ) −
t ^ m (1 + t (M κ)_R + t² T_R(t, κ))` of the equations of `C`, with `κ = κ(t, ξ)`, `M` the mean
matrix, `T` the second Taylor remainder at `𝟙` and `m` the number with `1 − z = t ^ (m + 2)`. -/
def classRemainder (F : MonotonePolySystem V) (C : Set V) (ω : V → ℂ → ℂ) (m : ℕ)
    (p : ℂ × (C → ℂ)) (R : C) : ℂ :=
  (∑ S, if S ∈ C then 0 else (F.meanMatrix R S : ℂ) * ω S p.1) +
    F.taylorRemainder 1 p.1 (classPoint C ω p) R -
      p.1 ^ m * (1 + p.1 * ∑ S, (F.meanMatrix R S : ℂ) * classPoint C ω p S +
        p.1 ^ 2 * F.taylorRemainder 1 p.1 (classPoint C ω p) R)

variable {F : MonotonePolySystem V} {C : Set V} {ω : V → ℂ → ℂ}

open scoped Classical in
/-- If every `ω_S` is analytic at `0`, the point `κ(t, ξ)` is analytic at `t = 0`. -/
theorem analyticAt_classPoint (hω : ∀ S, AnalyticAt ℂ (ω S) 0) (ξ : C → ℂ) :
    AnalyticAt ℂ (classPoint C ω) (0, ξ) := by
  refine analyticAt_pi_iff.2 fun S => ?_
  by_cases hS : S ∈ C
  · simp only [classPoint, dif_pos hS]
    exact analyticAt_pi_iff.1 analyticAt_snd _
  · simp only [classPoint, dif_neg hS]
    exact analyticAt_fst.mul ((hω S).comp_of_eq analyticAt_fst rfl)

open scoped Classical in
/-- If every `ω_S` is analytic at `0`, the right-hand side of the equations of a class is analytic
at `t = 0`. -/
theorem analyticAt_classRemainder (hω : ∀ S, AnalyticAt ℂ (ω S) 0) (m : ℕ)
    (ξ : C → ℂ) : AnalyticAt ℂ (F.classRemainder C ω m) (0, ξ) := by
  have hκ := analyticAt_classPoint hω ξ
  refine analyticAt_pi_iff.2 fun R => ?_
  have hT : AnalyticAt ℂ (fun p => F.taylorRemainder 1 p.1 (classPoint C ω p) R) (0, ξ) :=
    (F.analyticAt_taylorRemainder 1 R _).comp (analyticAt_fst.prod hκ)
  have hM : AnalyticAt ℂ (fun p => ∑ S, (F.meanMatrix R S : ℂ) * classPoint C ω p S) (0, ξ) :=
    Finset.analyticAt_fun_sum _ fun S _ => analyticAt_const.mul (analyticAt_pi_iff.1 hκ S)
  have hO : AnalyticAt ℂ (fun p : ℂ × (C → ℂ) =>
      ∑ S, if S ∈ C then 0 else (F.meanMatrix R S : ℂ) * ω S p.1) (0, ξ) :=
    Finset.analyticAt_fun_sum _ fun S _ => by
      by_cases hS : S ∈ C
      · simpa only [if_pos hS] using analyticAt_const
      · simp only [if_neg hS]
        exact analyticAt_const.mul ((hω S).comp_of_eq analyticAt_fst rfl)
  exact (hO.add hT).sub ((analyticAt_fst.pow m).mul
    ((analyticAt_const.add (analyticAt_fst.mul hM)).add ((analyticAt_fst.pow 2).mul hT)))

open scoped Classical in
/-- `(M κ)_R = (M_C ξ)_R + t Σ_{S ∉ C} M(R, S) ω_S(t)` at a rule `R` of `C`. Here `M` is the mean
matrix, `M_C` its block on `C` and `κ = κ(t, ξ)` the point of the class. -/
theorem sum_meanMatrix_mul_classPoint (p : ℂ × (C → ℂ)) (R : C) :
    ∑ S, (F.meanMatrix R S : ℂ) * classPoint C ω p S =
      ((restrictSystem F C).meanMatrix.map Complex.ofReal *ᵥ p.2) R +
        p.1 * ∑ S, if S ∈ C then 0 else (F.meanMatrix R S : ℂ) * ω S p.1 := by
  rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ C) (fun S => (F.meanMatrix R S : ℂ) * _),
    ← Fintype.sum_subtype_add_sum_subtype (· ∈ C) (fun S => if S ∈ C then _ else _)]
  congr 1
  · refine Finset.sum_congr rfl fun S _ => ?_
    simp only [classPoint, dif_pos S.2]
    rfl
  · rw [Finset.sum_eq_zero (fun (S : {S // S ∈ C}) _ => if_pos S.2), zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [classPoint, dif_neg S.2, if_neg S.2]
    ring

open scoped Classical in
/-- A solution of `ξ = M_C ξ + t Φ(t, ξ)` solves the equations of the class,
`1 + t ξ_R = (1 − t ^ (m + 2)) 𝔉_R(𝟙 + t κ(t, ξ))`, for a probabilistic system. Here `M_C` is the
block of the mean matrix on `C`, `Φ` the right-hand side of the equations of `C` and `κ` the point
of the class. -/
theorem one_add_mul_eq_of_eq_classRemainder (hF : F.IsProbabilistic) {m : ℕ}
    {t : ℂ} {ξ : C → ℂ} {R : C}
    (h : ξ R = ((restrictSystem F C).meanMatrix.map Complex.ofReal *ᵥ ξ) R +
      t * F.classRemainder C ω m (t, ξ) R) :
    1 + t * ξ R = (1 - t ^ (m + 2)) *
      F.evalComplex (fun S => 1 + t * classPoint C ω (t, ξ) S) R := by
  have hE := F.evalComplex_add_mul_eq (τ := 1) (fun _ => one_ne_zero) t (classPoint C ω (t, ξ)) R
  rw [show F.evalReal 1 = 1 from hF, jacobian_one] at hE
  simp only [Pi.one_apply, Complex.ofReal_one] at hE
  have hS := sum_meanMatrix_mul_classPoint (F := F) (ω := ω) (t, ξ) R
  rw [classRemainder, hS] at h
  rw [hE, hS]
  linear_combination t * h

open scoped Classical in
/-- For `v` vanishing off `C`, at `t = 0` and `ξ = b v` the right-hand side is
`½ b² 𝔉″(𝟙)[v, v] + Σ_{S ∉ C} M(R, S) ω_S(0)`, less one when `m = 0`. Here `M` is the mean matrix.
-/
theorem classRemainder_zero_smul {v : V → ℝ} (hv : ∀ S, S ∉ C → v S = 0) (m : ℕ)
    (b : ℂ) (R : C) : F.classRemainder C ω m (0, b • fun S : C => (v S : ℂ)) R =
      b ^ 2 * F.hessianOne v R / 2 +
        (∑ S, if S ∈ C then 0 else (F.meanMatrix R S : ℂ) * ω S 0) - if m = 0 then 1 else 0 := by
  have hκ : classPoint C ω (0, b • fun S : C => (v S : ℂ)) = b • fun S => (v S : ℂ) := by
    funext S
    by_cases hS : S ∈ C
    · simp [classPoint, hS]
    · simp [classPoint, hS, hv S hS]
  have hT := taylorRemainder_zero_smul (F := F) (τ := 1) (fun _ => one_ne_zero) b v R
  rw [hessian_one_eq] at hT
  rcases eq_or_ne m 0 with rfl | hm
  · simp only [classRemainder, hκ, hT, if_true]
    ring
  · simp only [classRemainder, hκ, hT, zero_pow hm, if_neg hm]
    ring

end ClassEquation

variable {V : Type*} [Fintype V] [DecidableEq V] {F : MonotonePolySystem V}
  (hF : F.leastSolution = 1) {u v : Set V → V → ℝ} (huv : IsPerronFamily F.meanMatrix u v)
  {c : V → ℝ} (hc : IsSizeConstant F u v c) {C : Set V} (hC : IsCriticalClass F.meanMatrix C)
include hF huv hc hC

/-- In a system that finishes, with a Perron pair at every critical class and `c` a solution of the
recursion of the size constant, the forcing vector `f` of a critical class at `c` is positive
against the left Perron vector of the class: `u · f > 0`. -/
theorem dotProduct_classForcing_pos : 0 < u C ⬝ᵥ classForcing F C c := by
  obtain ⟨R, hR⟩ := hC.1.nonempty
  have hB := classConstant_pos_of_leastSolution_eq_one hF hC (huv C hC)
  have h := hc.on_class C hC R hR ▸ hc.pos hF huv R
  have hs := Real.sqrt_pos.1 (pos_of_mul_pos_right h ((huv C hC).1 R hR).2.le)
  exact (div_pos_iff_of_pos_right hB).1 hs

omit hF huv hc in
open scoped Classical in
/-- At `t = 0` the lower rules enter the equations of a critical class as minus the forcing:
`Σ_{S ∉ C} M(R, S) ω_S(0) − [k = 1] = −f_R` at a rule `R` of a critical class `C` of height `k`,
when `ω_S(0) = −c_S` at the rules of height `k − 1` and `ω_S(0) = 0` at the lower ones; `f` is the
forcing vector of `C` at `c` and `M` the mean matrix. -/
theorem sum_mul_sub_eq_neg_classForcing {ω : V → ℂ → ℂ}
    (hω0 : ∀ S, ruleHeight F.meanMatrix S < classHeight F.meanMatrix C → ω S 0 =
      if ruleHeight F.meanMatrix S + 1 = classHeight F.meanMatrix C then -(c S : ℂ) else 0)
    {R : V} (hR : R ∈ C) :
    (∑ S, if S ∈ C then 0 else (F.meanMatrix R S : ℂ) * ω S 0) -
      (if classHeight F.meanMatrix C = 1 then 1 else 0) = -(classForcing F C c R : ℂ) := by
  have h : ∀ S, (if S ∈ C then 0 else (F.meanMatrix R S : ℂ) * ω S 0) =
      -(((if S ∉ C ∧ ruleHeight F.meanMatrix S + 1 = classHeight F.meanMatrix C then
        F.meanMatrix R S * c S else 0 : ℝ)) : ℂ) := fun S => by
    by_cases hS : S ∈ C
    · simp [hS]
    rcases (F.meanMatrix_nonneg R S).eq_or_lt with h0 | h0
    · simp [← h0]
    have hlt := ruleHeight_add_one_le_classHeight_of_exit F.meanMatrix_nonneg hC hR hS h0
    rw [hω0 S (by omega)]
    by_cases hk : ruleHeight F.meanMatrix S + 1 = classHeight F.meanMatrix C <;> simp [hS, hk]
  rw [Finset.sum_congr rfl fun S _ => h S, Finset.sum_neg_distrib, classForcing]
  split_ifs <;> push_cast <;> ring

omit hF hc in
open scoped Classical in
/-- The quadratic identity of a critical class `C` of a system `𝔉` with a family of Perron pairs,
one for every critical class, `(u, v)` the pair of `C`: `u · Φ(0, b v) = H b² / 2 − u · f` with
`H = u · 𝔉″(𝟙)[v, v]` and `f` the forcing vector of `C` at a vector `c` on the rules, when
`ω_S(0) = −c_S` at the rules one below the height of `C`, `ω_S(0) = 0` at the lower ones, and
`m = 0` exactly when `C` has height one. Here `Φ` is the remainder in the equations of `C`, formed
with `ω` and `m`, and `b` is a complex number. -/
theorem dotProduct_classRemainder_zero_smul {ω : V → ℂ → ℂ}
    (hω0 : ∀ S, ruleHeight F.meanMatrix S < classHeight F.meanMatrix C → ω S 0 =
      if ruleHeight F.meanMatrix S + 1 = classHeight F.meanMatrix C then -(c S : ℂ) else 0)
    {m : ℕ} (hm : m = 0 ↔ classHeight F.meanMatrix C = 1) (b : ℂ) :
    (fun S : C => (u C S : ℂ)) ⬝ᵥ F.classRemainder C ω m (0, b • fun S : C => (v C S : ℂ)) =
      ((u C ⬝ᵥ F.hessianOne (v C) : ℝ) : ℂ) * b ^ 2 / 2 -
        ((u C ⬝ᵥ classForcing F C c : ℝ) : ℂ) := by
  have hP := (huv C hC).2.1
  have hu : ∀ S, S ∉ C → u C S = 0 := fun S hS => (hP S hS).1
  have hrow : ∀ R : C, F.classRemainder C ω m (0, b • fun S : C => (v C S : ℂ)) R =
      b ^ 2 * F.hessianOne (v C) R / 2 - (classForcing F C c R : ℂ) := fun R => by
    have h := sum_mul_sub_eq_neg_classForcing hC hω0 R.2
    rw [classRemainder_zero_smul fun S hS => (hP S hS).2]
    simp only [hm]
    linear_combination h
  rw [← dotProduct_restrict C hu, ← dotProduct_restrict C hu]
  simp only [dotProduct, hrow]
  push_cast
  rw [Finset.sum_mul, Finset.sum_div, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun R _ => by ring

open scoped Classical in
/-- **The branch on a critical class.** In a system `𝔉` that finishes, with a Perron pair at every
critical class and `c` the size constant, let `C` be a critical class of height `k` and let `ω_S` be
analytic at `0`, with `ω_S(0) = −c_S` at the rules of height `k − 1` and `ω_S(0) = 0` at the lower
ones. Then there is `ξ`, analytic at `0` with `ξ(0) = −c` on `C`, such that for `t` near `0` and `R`
in `C` `1 + t ξ_R(t) = (1 − t^(2ᵏ)) 𝔉_R(𝟙 + t κ(t))`, `κ = ξ` on `C` and `κ_S = t ω_S(t)` off `C`.
-/
theorem exists_class_branch {ω : V → ℂ → ℂ} (hω : ∀ S, AnalyticAt ℂ (ω S) 0)
    (hω0 : ∀ S, ruleHeight F.meanMatrix S < classHeight F.meanMatrix C → ω S 0 =
      if ruleHeight F.meanMatrix S + 1 = classHeight F.meanMatrix C then -(c S : ℂ) else 0) :
    ∃ ξ : ℂ → V → ℂ, AnalyticAt ℂ ξ 0 ∧ (∀ R ∈ C, ξ 0 R = -(c R : ℂ)) ∧
      ∀ᶠ t in 𝓝 (0 : ℂ), ∀ R ∈ C, 1 + t * ξ t R = (1 - t ^ 2 ^ classHeight F.meanMatrix C) *
        F.evalComplex (fun S => 1 + t * if S ∈ C then ξ t S else t * ω S t) R := by
  have hP := huv C hC
  have hv0 : ∀ S, S ∉ C → v C S = 0 := fun S hS => (hP.2.1 S hS).2
  have hu0 : ∀ S, S ∉ C → u C S = 0 := fun S hS => (hP.2.1 S hS).1
  have hB : 0 < u C ⬝ᵥ F.hessianOne (v C) := by
    have := classConstant_pos_of_leastSolution_eq_one hF hC hP
    rw [classConstant] at this
    linarith
  have hk := one_le_classHeight F.meanMatrix_nonneg hC
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ classHeight F.meanMatrix C = m + 2 :=
    Nat.exists_eq_add_of_le' (Nat.pow_le_pow_right two_pos hk)
  have hm1 : m = 0 ↔ classHeight F.meanMatrix C = 1 := by
    refine ⟨fun h => ?_, fun h => by rw [h] at hm; omega⟩
    exact Nat.pow_right_injective le_rfl (by simpa [h] using hm)
  have hℓA := vecMul_restrict F C hP.2.2.1
  have hAv := mulVec_restrict F C hv0 hP.2.2.2.1
  obtain ⟨ξ, hξ, hξ0, hsol⟩ := Matrix.exists_analyticAt_eq_mulVec_add_smul hℓA hAv
    (by rw [dotProduct_restrict C hu0, hP.2.2.2.2]; exact one_ne_zero)
    (fun w hw => Matrix.eq_zero_of_sub_mulVec_add_smul_eq_zero (isIrreducible_restrict F C hC.1)
      (fun S => (hP.1 S S.2).1) (fun S => (hP.1 S S.2).2) hℓA hAv hw)
    hB (dotProduct_classForcing_pos hF huv hc hC) (analyticAt_classRemainder hω m _)
    (dotProduct_classRemainder_zero_smul huv hC hω0 hm1)
  refine ⟨fun t S => if h : S ∈ C then ξ t ⟨S, h⟩ else 0, analyticAt_pi_iff.2 fun S => ?_,
    fun R hR => ?_, hsol.mono fun t ht R hR => ?_⟩
  · by_cases hS : S ∈ C
    · simpa only [dif_pos hS] using analyticAt_pi_iff.1 hξ ⟨S, hS⟩
    · simpa only [dif_neg hS] using analyticAt_const
  · simp only [dif_pos hR, hξ0, hc.on_class C hC R hR, classConstant]
    rw [div_div_eq_mul_div, mul_comm (u C ⬝ᵥ _) 2]
    push_cast
    ring
  · have h := one_add_mul_eq_of_eq_classRemainder
      (isProbabilistic_of_leastSolution_eq_one F hF) (R := ⟨R, hR⟩) (congrFun ht ⟨R, hR⟩)
    rw [hm]
    beta_reduce
    rw [dif_pos hR, h]
    congr 2
    funext S
    by_cases hS : S ∈ C <;> simp [classPoint, hS]

/-- **The form at one on a critical class.** In a system that finishes, with a Perron pair at every
critical class and `c` the size constant, let `C` be a critical class and suppose that every rule of
height below that of `C` has the form at one with `c`. Then every rule of `C` has it. -/
theorem hasSeriesAtOne_of_mem_class
    (IH : ∀ S, ruleHeight F.meanMatrix S < classHeight F.meanMatrix C → F.HasSeriesAtOne c S)
    {R : V} (hR : R ∈ C) : F.HasSeriesAtOne c R := by
  classical
  set k := classHeight F.meanMatrix C with hk
  have hM := F.meanMatrix_nonneg
  have hdata : ∀ S, ∃ ω : ℂ → ℂ, AnalyticAt ℂ ω 0 ∧ (ruleHeight F.meanMatrix S < k →
      ω 0 = if ruleHeight F.meanMatrix S + 1 = k then -(c S : ℂ) else 0) ∧
      ∃ ε > 0, ∀ z : ℂ, ‖z‖ ≤ 1 → ‖1 - z‖ < ε → ruleHeight F.meanMatrix S < k →
        F.treeFunction z S =
          1 + Complex.dyadicRoot k (1 - z) ^ 2 * ω (Complex.dyadicRoot k (1 - z)) := fun S => by
    by_cases hS : ruleHeight F.meanMatrix S < k
    · obtain ⟨ω, h1, h2, ε, hε, h3⟩ := (IH S hS).exists_lower hS
      exact ⟨ω, h1, fun _ => h2, ε, hε, fun z hz hz' _ => h3 z hz hz'⟩
    · exact ⟨0, analyticAt_const, fun h => absurd h hS, 1, one_pos, fun _ _ _ h => absurd h hS⟩
  choose ω hω hω0 ε hε hlow using hdata
  obtain ⟨ξ, hξ, hξ0, hbr⟩ := exists_class_branch hF huv hc hC hω hω0
  obtain ⟨S₀, -, hS₀⟩ := Finset.exists_min_image Finset.univ ε ⟨R, Finset.mem_univ R⟩
  obtain ⟨δ, hδ, h⟩ := exists_treeFunction_eq_of_branch hF (Or.inl hC) (one_le_classHeight hM hC)
    (κ := fun t S => if S ∈ C then ξ t S else t * ω S t) (c := c)
    (fun T hT => by simpa only [if_pos hT] using analyticAt_pi_iff.1 hξ T)
    (fun T _ => hc.pos hF huv T) (fun T hT => by simpa only [if_pos hT] using hξ0 T hT)
    (hbr.mono fun t ht T hT => by simpa only [if_pos hT] using ht T hT)
    ⟨ε S₀, hε S₀, fun z hz hz' S hS hTS => by
      obtain ⟨T, hT, hTS⟩ := hTS
      have hlt := ruleHeight_add_one_le_classHeight_of_exit hM hC hT hS hTS
      rw [hlow S z hz (hz'.trans_le (hS₀ S (Finset.mem_univ S))) (by omega)]
      simp only [if_neg hS]
      ring⟩
  refine ⟨fun t => ξ t R, analyticAt_pi_iff.1 hξ R, hξ0 R hR, δ, hδ, fun z hz hz' => ?_⟩
  rw [ruleHeight_eq_classHeight hM hC hR]
  simpa only [if_pos hR] using h z hz hz' R hR

end MonotonePolySystem
