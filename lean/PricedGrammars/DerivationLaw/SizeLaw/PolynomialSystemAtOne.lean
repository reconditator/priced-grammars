/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.SingularityAnalysis.TreeSystemFunction
public import PricedGrammars.Classical.SingularityAnalysis.TreeSystemPuiseuxCoordinates
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailReducible
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.PolynomialSystem.PolynomialSystemSizes
import PricedGrammars.DerivationLaw.Census.SizeLawReducible
import PricedGrammars.DerivationLaw.Census.SizeTailReducible
import PricedGrammars.DerivationLaw.SizeLaw.CriticalClassBranching

/-!
# A polynomial system near `𝟙`: Taylor expansion, and comparison in the unit polydisc

Let `𝔉` be a monotone polynomial system on a finite set `V` with mean matrix `M`. This module states
the second-order expansion at the point `𝟙` of a probabilistic system, bounds the variation of `𝔉`
on the closed unit polydisc by `M`, and shows that in a system that finishes a point of the polydisc
which solves `Y = z 𝔉(Y)` on a set `N` and agrees with the tree function off `N` is the value of the
tree function at `z`: for `|z| ≤ 1` when `N` meets no critical class, and for `|z| < 1` when `N`
is a critical class.

## Main results

* `MonotonePolySystem.evalComplex_one_add_mul` — `𝔉_R(𝟙 + t κ) = 1 + t (M κ)_R + t² T_R(t, κ)`, for
  a probabilistic system.
* `MonotonePolySystem.norm_evalComplex_sub_le` — `|𝔉_R(a) − 𝔉_R(b)| ≤ Σ_S M(R, S) |a_S − b_S|` in
  the closed unit polydisc, for every system.
* `MonotonePolySystem.eq_treeFunction_of_forall_notMem` — uniqueness on a set of rules meeting no
  critical class, for `|z| ≤ 1`, in a system that finishes (`leastSolution = 1`).
* `MonotonePolySystem.eq_treeFunction_of_isCriticalClass` — uniqueness on a critical class, for
  `|z| < 1`, in such a system.

## Modeling decisions

* The remainder `T` is `MonotonePolySystem.taylorRemainder` at the point `𝟙`; it is analytic at
  every `(t, κ)` by `MonotonePolySystem.analyticAt_taylorRemainder`.
* Points of the polydisc are functions `V → ℂ` with `‖Y R‖ ≤ 1` at every rule.

## Scope

* On a critical class the uniqueness is stated in the open disc only.

## Tags

polynomial system, Taylor expansion, tree function, comparison, critical class
-/

@[expose] public section

open Matrix PricedGrammars PricedGrammars.DepthTail

noncomputable section

namespace Finset

/-- For numbers of modulus at most one the distance of two finite products is at most the sum of the
distances of their factors. -/
theorem norm_prod_sub_prod_le_sum_norm_sub {ι : Type*} (s : Finset ι) {f g : ι → ℂ}
    (hf : ∀ i, ‖f i‖ ≤ 1) (hg : ∀ i, ‖g i‖ ≤ 1) :
    ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ ≤ ∑ i ∈ s, ‖f i - g i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have hs : ‖∏ i ∈ s, f i‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one (fun i _ => norm_nonneg _) fun i _ => hf i
    calc ‖f j * ∏ i ∈ s, f i - g j * ∏ i ∈ s, g i‖
        = ‖(f j - g j) * ∏ i ∈ s, f i + g j * (∏ i ∈ s, f i - ∏ i ∈ s, g i)‖ := by
          congr 1; ring
      _ ≤ ‖f j - g j‖ * ‖∏ i ∈ s, f i‖ + ‖g j‖ * ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ := by
          rw [← norm_mul, ← norm_mul]; exact norm_add_le _ _
      _ ≤ ‖f j - g j‖ + ∑ i ∈ s, ‖f i - g i‖ :=
          add_le_add (mul_le_of_le_one_right (norm_nonneg _) hs)
            ((mul_le_of_le_one_left (norm_nonneg _) (hg j)).trans ih)

end Finset

namespace MonotonePolySystem

variable {V : Type*} [Fintype V] {F : MonotonePolySystem V}

/-! ### The expansion at `𝟙` -/

/-- **Taylor at `𝟙`.** For a probabilistic system `𝔉_R(𝟙 + t κ) = 1 + t (M κ)_R + t² T_R(t, κ)`, `M`
the mean matrix and `T` the Taylor remainder at `𝟙`. -/
theorem evalComplex_one_add_mul (hF : F.IsProbabilistic) (t : ℂ) (κ : V → ℂ)
    (R : V) : F.evalComplex (fun S => 1 + t * κ S) R =
      1 + t * ∑ S, (F.meanMatrix R S : ℂ) * κ S + t ^ 2 * F.taylorRemainder 1 t κ R := by
  classical
  have h := evalComplex_add_mul_eq (F := F) (τ := 1) (fun _ => one_ne_zero) t κ R
  have h1 : F.evalReal 1 R = 1 := congrFun hF R
  rw [h1, jacobian_one] at h
  simp only [Pi.one_apply, Complex.ofReal_one] at h
  rw [h]
  ring

/-- At `t = 0` along a real direction the Taylor remainder at `𝟙` is half the second derivative:
`T_R(0, b w) = b² 𝔉″_R(𝟙)[w, w] / 2`. -/
theorem taylorRemainder_one_zero_smul (b : ℂ) (w : V → ℝ) (R : V) :
    F.taylorRemainder 1 0 (b • fun S => (w S : ℂ)) R = b ^ 2 * F.hessianOne w R / 2 := by
  rw [← hessian_one_eq]
  exact taylorRemainder_zero_smul (fun _ => one_ne_zero) b w R

/-! ### Comparison in the closed unit polydisc -/

/-- **Comparison.** For `a`, `b` in the closed unit polydisc,
`|𝔉_R(a) − 𝔉_R(b)| ≤ Σ_S M(R, S) |a_S − b_S|`. Here `M` is the mean matrix of the system. -/
theorem norm_evalComplex_sub_le {a b : V → ℂ} (ha : ∀ S, ‖a S‖ ≤ 1) (hb : ∀ S, ‖b S‖ ≤ 1) (R : V) :
    ‖F.evalComplex a R - F.evalComplex b R‖ ≤ ∑ S, F.meanMatrix R S * ‖a S - b S‖ := by
  have hk : ∀ k : F.Monomial R, ‖∏ S, a S ^ F.exponent R k S - ∏ S, b S ^ F.exponent R k S‖ ≤
      ∑ S, (F.exponent R k S : ℝ) * ‖a S - b S‖ := fun k => by
    rw [F.prod_pow_exponent_eq_prod_slot, F.prod_pow_exponent_eq_prod_slot]
    refine (Finset.norm_prod_sub_prod_le_sum_norm_sub Finset.univ
      (f := fun z : F.Slot R k => a z.1) (g := fun z : F.Slot R k => b z.1)
      (fun z => ha z.1) fun z => hb z.1).trans ?_
    simp [Fintype.sum_sigma]
  calc ‖F.evalComplex a R - F.evalComplex b R‖
      = ‖∑ k, (F.coeff R k : ℂ) *
          (∏ S, a S ^ F.exponent R k S - ∏ S, b S ^ F.exponent R k S)‖ := by
        simp only [evalComplex, mul_sub, Finset.sum_sub_distrib]
    _ ≤ ∑ k, F.coeff R k * ∑ S, (F.exponent R k S : ℝ) * ‖a S - b S‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (F.coeff_nonneg R k)]
        exact mul_le_mul_of_nonneg_left (hk k) (F.coeff_nonneg R k)
    _ = ∑ S, F.meanMatrix R S * ‖a S - b S‖ := by
        simp only [meanMatrix, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun k _ => by ring

/-- In a system that finishes let `‖z‖ ≤ 1` and let `Y` agree with the tree function off `N`, and on
`N` have modulus at most one and solve `Y_R = z 𝔉_R(Y)`. Then the distance `d` of `Y` to the tree
function satisfies `d_R ≤ ‖z‖ (M d)_R` on `N`. Here `M` is the mean matrix of the system. -/
theorem norm_sub_treeFunction_le (hF : F.leastSolution = 1) {N : Set V} {z : ℂ} (hz : ‖z‖ ≤ 1)
    {Y : V → ℂ} (hoff : ∀ S, S ∉ N → Y S = F.treeFunction z S) (hY : ∀ R ∈ N, ‖Y R‖ ≤ 1)
    (heq : ∀ R ∈ N, Y R = z * F.evalComplex Y R) {R : V} (hR : R ∈ N) :
    ‖Y R - F.treeFunction z R‖ ≤
      ‖z‖ * (F.meanMatrix *ᵥ fun S => ‖Y S - F.treeFunction z S‖) R := by
  obtain ⟨hfix, hle⟩ := treeFunction_eq_and_norm_le_one hF hz
  have hY1 : ∀ S, ‖Y S‖ ≤ 1 := fun S => by
    by_cases hS : S ∈ N
    · exact hY S hS
    · rw [hoff S hS]; exact hle S
  have hfixR : F.treeFunction z R = z * F.evalComplex (F.treeFunction z) R := congrFun hfix R
  calc ‖Y R - F.treeFunction z R‖
      = ‖z‖ * ‖F.evalComplex Y R - F.evalComplex (F.treeFunction z) R‖ := by
        rw [← norm_mul, mul_sub, ← heq R hR, ← hfixR]
    _ ≤ _ := mul_le_mul_of_nonneg_left (norm_evalComplex_sub_le hY1 hle R) (norm_nonneg z)

variable [DecidableEq V]

/-- **Uniqueness off the critical classes.** In a system that finishes let `N` be a set of rules
meeting no critical class and `‖z‖ ≤ 1`. A point `Y` that agrees with the tree function off `N`, and
on `N` has modulus at most one and solves `Y_R = z 𝔉_R(Y)`, is the value of the tree function at
`z`. -/
theorem eq_treeFunction_of_forall_notMem (hF : F.leastSolution = 1) {N : Set V}
    (hN : ∀ C, IsCriticalClass F.meanMatrix C → ∀ c ∈ C, c ∉ N) {z : ℂ} (hz : ‖z‖ ≤ 1) {Y : V → ℂ}
    (hoff : ∀ S, S ∉ N → Y S = F.treeFunction z S) (hY : ∀ R ∈ N, ‖Y R‖ ≤ 1)
    (heq : ∀ R ∈ N, Y R = z * F.evalComplex Y R) : Y = F.treeFunction z := by
  have hd0 := eq_zero_of_le_mulVec_of_finishing hF hN
    (d := fun S => ‖Y S - F.treeFunction z S‖) (fun _ => norm_nonneg _)
    (fun S hS => by rw [hoff S hS, sub_self, norm_zero]) fun R hR =>
      (norm_sub_treeFunction_le hF hz hoff hY heq hR).trans (mul_le_of_le_one_left
        (Finset.sum_nonneg fun S _ => mul_nonneg (F.meanMatrix_nonneg R S) (norm_nonneg _)) hz)
  exact funext fun S => sub_eq_zero.1 (norm_eq_zero.1 (congrFun hd0 S))

/-- **Uniqueness on a critical class, inside the disc.** In a system that finishes let `C` be a
critical class and `‖z‖ < 1`. A point `Y` that agrees with the tree function off `C`, and on `C` has
modulus at most one and solves `Y_R = z 𝔉_R(Y)`, is the value of the tree function at `z`. -/
theorem eq_treeFunction_of_isCriticalClass (hF : F.leastSolution = 1) {C : Set V}
    (hC : IsCriticalClass F.meanMatrix C) {z : ℂ} (hz : ‖z‖ < 1) {Y : V → ℂ}
    (hoff : ∀ S, S ∉ C → Y S = F.treeFunction z S) (hY : ∀ R ∈ C, ‖Y R‖ ≤ 1)
    (heq : ∀ R ∈ C, Y R = z * F.evalComplex Y R) : Y = F.treeFunction z := by
  obtain ⟨u, v, hpos, hzero, hu, -, -⟩ := Skeleton.exists_isClassPerronPair F.meanMatrix_nonneg hC
  have hu0 : ∀ R, 0 ≤ u R := fun R => by
    by_cases h : R ∈ C
    · exact (hpos R h).1.le
    · exact (hzero R h).1.ge
  set d : V → ℝ := fun S => ‖Y S - F.treeFunction z S‖ with hd
  have hdoff : ∀ S, S ∉ C → d S = 0 := fun S hS => by simp [hd, hoff S hS]
  have hd0 : ∀ S, 0 ≤ d S := fun _ => norm_nonneg _
  have hblock : ∀ R ∈ C, (F.meanMatrix *ᵥ d) R = (blockOn F.meanMatrix C *ᵥ d) R := fun R hR =>
    Finset.sum_congr rfl fun S _ => by
      by_cases hS : S ∈ C
      · exact congrArg (· * d S) (blockOn_of_mem hR hS).symm
      · rw [hdoff S hS, mul_zero, mul_zero]
  have hle : u ⬝ᵥ d ≤ ‖z‖ * (u ⬝ᵥ d) := calc
    u ⬝ᵥ d ≤ u ⬝ᵥ (‖z‖ • (blockOn F.meanMatrix C *ᵥ d)) :=
        Finset.sum_le_sum fun R _ => by
          by_cases hR : R ∈ C
          · refine mul_le_mul_of_nonneg_left ?_ (hu0 R)
            rw [Pi.smul_apply, smul_eq_mul, ← hblock R hR]
            exact norm_sub_treeFunction_le hF hz.le hoff hY heq hR
          · rw [(hzero R hR).1, zero_mul, zero_mul]
    _ = ‖z‖ * (u ⬝ᵥ d) := by rw [dotProduct_smul, dotProduct_mulVec, hu, smul_eq_mul]
  have hnn : ∀ S ∈ Finset.univ, 0 ≤ u S * d S := fun S _ => mul_nonneg (hu0 S) (hd0 S)
  have h0 : ∑ S, u S * d S = 0 := by
    have h1 : 0 ≤ u ⬝ᵥ d := Finset.sum_nonneg hnn
    have h2 : u ⬝ᵥ d = 0 := by nlinarith
    exact h2
  refine funext fun S => ?_
  by_cases hS : S ∈ C
  · have h1 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0 S (Finset.mem_univ S)
    exact sub_eq_zero.1 (norm_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (hpos S hS).1.ne'))
  · exact hoff S hS

end MonotonePolySystem
