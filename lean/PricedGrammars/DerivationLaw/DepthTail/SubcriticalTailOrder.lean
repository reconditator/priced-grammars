/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.NearLinearOrbit
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailReducible
import PricedGrammars.Classical.NonnegMatrix.ClassBlockDual
import PricedGrammars.Classical.NonnegMatrix.ClassBlockRoot
import PricedGrammars.Classical.NonnegMatrix.ReachabilityByPowers
import PricedGrammars.Classical.PolynomialSystem.ExtinctionCriterion
import PricedGrammars.Classical.PolynomialSystem.LeastSolution
import PricedGrammars.Classical.PolynomialSystem.RowSupportRemainder
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.SubcriticalSurvival
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailClassBlock

/-!
# The order of the depth tail at a subcritical law

Two inputs for the exact order of the survival probabilities of a probabilistic polynomial system:
the depth tail on a critical class of `ρ⁻¹ M` is at least of order `ρ ^ n`, and the depth tail over
`ρ ^ n` follows the linear recursion of `ρ⁻¹ M` up to a geometric defect. Here `0 < ρ < 1`.

## Main results

* `IsCriticalClass.exists_left_perron_of_inv_smul`: a critical class of `ρ⁻¹ M` is a class of `M`
  with a left Perron vector at `ρ`.
* `exists_pos_le_one_sub_iterate_div_pow`: the depth tail on such a class is at least of order
  `ρ ^ n`.
* `isNearLinearOrbit_depthTail_div_pow`: the depth tail over `ρ ^ n` is a near-linear orbit.

## Modeling decisions

* The depth tail is `1 - 𝔉^n(0)`, `𝔉` the map of the system.

## Scope

* The exact order is not derived here.

## Tags

subcritical branching, depth tail, critical class
-/

@[expose] public section

open Matrix Filter MonotonePolySystem

namespace PricedGrammars.DepthTail

variable {V : Type*} [Fintype V] {F : MonotonePolySystem V} [DecidableEq V]

/-- A critical class of `ρ⁻¹ M` is a class of `M` with a vector positive on it, zero outside it,
fixed up to `ρ` by the block from the left. Here `M` is nonnegative and `ρ > 0`. -/
theorem IsCriticalClass.exists_left_perron_of_inv_smul {M : Matrix V V ℝ} (hMnn : ∀ i j, 0 ≤ M i j)
    {ρ : ℝ} (hρ : 0 < ρ)
    {C : Set V} (hC : DepthTail.IsCriticalClass (ρ⁻¹ • M) C) :
    M.IsClass C ∧ ∃ u : V → ℝ, (∀ i ∈ C, 0 < u i) ∧ (∀ i, i ∉ C → u i = 0) ∧
      u ᵥ* M.blockOn C = ρ • u := by
  have hi : 0 < ρ⁻¹ := inv_pos.2 hρ
  have hM'nn : ∀ i j, 0 ≤ (ρ⁻¹ • M) i j := fun i j => by
    rw [Matrix.smul_apply, smul_eq_mul]; exact mul_nonneg hi.le (hMnn i j)
  obtain ⟨x, hx⟩ := hC.1.nonempty
  have : Nonempty V := ⟨x⟩
  obtain ⟨u, v, rho, hrho, hu, hv, hu0, hv0, hum, hvm, huv⟩ :=
    Matrix.exists_class_perron_pair hM'nn hC.1
  have h1 := Matrix.spectralRadius_blockOn_class hM'nn hC.1.nonempty hrho hu hu0 hum
  rw [hC.2] at h1
  have hrho1 : rho = 1 := ENNReal.ofReal_eq_one.1 h1.symm
  subst hrho1
  rw [one_smul, blockOn_smul, Matrix.vecMul_smul] at hum
  refine ⟨IsClass.of_smul hi hC.1, u, hu, hu0, ?_⟩
  have h2 := congrArg (fun z : V → ℝ => ρ • z) hum
  simp only [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul] at h2
  exact h2

open scoped Classical in
/-- **The depth tail on a class of radius `ρ < 1` is at least of order `ρ ^ n`**: where the class
block has a positive left eigenvector at `ρ > 0`, at each rule of the class `(1 - F^n 0) / ρ ^ n`
stays above a positive number. Here the system is probabilistic. -/
theorem exists_pos_le_one_sub_iterate_div_pow (hF : F.IsProbabilistic) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) {C : Set V}
    (hcl : F.meanMatrix.IsClass C) {u : V → ℝ} (hu : ∀ i ∈ C, 0 < u i)
    (hu0 : ∀ i, i ∉ C → u i = 0) (hum : u ᵥ* F.meanMatrix.blockOn C = ρ • u) {c : V}
    (hc : c ∈ C) : ∃ δ : ℝ, 0 < δ ∧ ∀ n, δ ≤ (1 - F.evalReal^[n] 0 c) / ρ ^ n := by
  obtain ⟨G, hG⟩ : ∃ G : MonotonePolySystem C, G = DepthTail.restrictSystem F C := ⟨_, rfl⟩
  have hGp : G.IsProbabilistic := by
    rw [hG]; exact DepthTail.restrictSystem_isProbabilistic F C hF
  have hirr : G.meanMatrix.IsIrreducible := by
    rw [hG]; exact DepthTail.isIrreducible_restrict F C hcl
  have split : ∀ g : V → ℝ, (∀ R, R ∉ C → g R = 0) → ∑ R, g R = ∑ R : C, g R := fun g hg => by
    rw [← Finset.sum_subtype (Finset.univ.filter (· ∈ C)) (by simp) g]
    exact (Finset.sum_filter_of_ne fun R _ h => by_contra fun h' => h (hg R h')).symm
  have hGu : (fun R : C => u R) ᵥ* G.meanMatrix = ρ • fun R : C => u R := by
    funext T
    have e := congrFun hum T
    simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul] at e ⊢
    rw [← e, split _ fun R h => by rw [hu0 R h, zero_mul], hG,
      DepthTail.restrictSystem_meanMatrix]
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [Matrix.submatrix_apply, Matrix.blockOn_of_mem R.2 T.2]
  have hle1 : ∀ n R, F.evalReal^[n] 0 R ≤ 1 := F.iterate_evalReal_le_one hF
  have h0 : ∀ n R, 0 ≤ F.evalReal^[n] 0 R := F.iterate_evalReal_nonneg
  have hcmp : ∀ n (R : C), F.evalReal^[n] 0 R ≤ G.evalReal^[n] 0 R := fun n => by
    induction n with
    | zero => exact fun _ => le_rfl
    | succ n ih =>
      intro R
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hG,
        DepthTail.restrictSystem_evalReal]
      refine MonotonePolySystem.evalReal_le_evalReal (h0 n) (fun T => ?_) R
      by_cases hT : T ∈ C
      · exact (ih ⟨T, hT⟩).trans_eq (by rw [hG]; exact (DepthTail.extendOne_mem C _ ⟨T, hT⟩).symm)
      · rw [DepthTail.extendOne_notMem C _ hT]; exact hle1 n T
  have hθ := G.isTheta_one_sub_iterate_evalReal_apply hGp hirr (fun R : C => hu R R.2) hGu hρ0
    hρ1 ⟨c, hc⟩
  obtain ⟨c₀, hc₀, hev⟩ := hθ.2.exists_pos
  rw [Asymptotics.isBigOWith_iff] at hev
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hyG : ∀ n, N ≤ n → ρ ^ n / c₀ ≤ 1 - G.evalReal^[n] 0 ⟨c, hc⟩ := fun n hn => by
    have h1 := hN n hn
    have h2 : (0 : ℝ) ≤ (1 - G.evalReal^[n] 0) ⟨c, hc⟩ :=
      sub_nonneg.2 (G.iterate_evalReal_le_one hGp n _)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hρ0 n), abs_of_nonneg h2] at h1
    rw [div_le_iff₀ hc₀]
    simp only [Pi.sub_apply, Pi.one_apply] at h1
    linarith
  have hyF : ∀ n, N ≤ n → ρ ^ n / c₀ ≤ 1 - F.evalReal^[n] 0 c := fun n hn => by
    have := hcmp n ⟨c, hc⟩
    linarith [hyG n hn]
  have hanti := F.antitone_one_sub_iterate_evalReal c
  have hρN : ρ ^ N ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
  refine ⟨ρ ^ N / c₀, div_pos (pow_pos hρ0 N) hc₀, fun n => ?_⟩
  rw [le_div_iff₀ (pow_pos hρ0 n)]
  have hρn : ρ ^ n ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
  have hq : 0 ≤ ρ ^ N / c₀ := (div_pos (pow_pos hρ0 N) hc₀).le
  rcases le_total N n with hn | hn
  · have h1 := hyF n hn
    have h2 : ρ ^ N / c₀ * ρ ^ n ≤ ρ ^ n / c₀ := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hc₀]
      calc ρ ^ N * ρ ^ n ≤ 1 * ρ ^ n := mul_le_mul_of_nonneg_right hρN (pow_nonneg hρ0.le n)
        _ = ρ ^ n := one_mul _
    linarith
  · have h1 := hyF N le_rfl
    have h2 : (1 - F.evalReal^[N] 0) c ≤ (1 - F.evalReal^[n] 0) c := hanti hn
    simp only [Pi.sub_apply, Pi.one_apply] at h2
    have h3 : ρ ^ N / c₀ * ρ ^ n ≤ ρ ^ N / c₀ := mul_le_of_le_one_right hq hρn
    linarith

omit [DecidableEq V] in
/-- **The depth tail over `ρ ^ n` follows `ρ⁻¹ M`** up to a geometric defect, for a
probabilistic system and `0 < ρ < 1`. -/
theorem isNearLinearOrbit_depthTail_div_pow (hF : F.IsProbabilistic) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) :
    ∃ K : ℝ, IsNearLinearOrbit (ρ⁻¹ • F.meanMatrix) (fun n R => (1 - F.evalReal^[n] 0 R) / ρ ^ n) K
      ρ := by
  obtain ⟨K, hK0, hK⟩ := F.exists_mulVec_sub_one_sub_evalReal_le_rowSupportSum hF
  have hi : 0 < ρ⁻¹ := inv_pos.2 hρ0
  have hy0 : ∀ n S, 0 ≤ 1 - F.evalReal^[n] 0 S := fun n S =>
    sub_nonneg.2 (F.iterate_evalReal_le_one hF n S)
  have hy1 : ∀ n S, 1 - F.evalReal^[n] 0 S ≤ 1 := fun n S => by
    linarith [F.iterate_evalReal_nonneg n S]
  have e : ∀ n R, ((ρ⁻¹ • F.meanMatrix) *ᵥ fun S => (1 - F.evalReal^[n] 0 S) / ρ ^ n) R =
      (F.meanMatrix *ᵥ (1 - F.evalReal^[n] 0)) R / ρ ^ (n + 1) := fun n R => by
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Pi.sub_apply,
      Pi.one_apply, Finset.sum_div]
    refine Finset.sum_congr rfl fun S _ => ?_
    have := (pow_pos hρ0 n).ne'
    rw [pow_succ]
    field_simp
  refine ⟨K / ρ, ⟨fun i j => ?_, fun n S => div_nonneg (hy0 n S) (pow_nonneg hρ0.le n),
    fun n R => ?_, div_nonneg hK0 hρ0.le, hρ0, hρ1, fun n R => ?_⟩⟩
  · rw [Matrix.smul_apply, smul_eq_mul]; exact mul_nonneg hi.le (F.meanMatrix_nonneg i j)
  · have h1 := F.one_sub_evalReal_le hF (y := F.evalReal^[n] 0) (F.iterate_evalReal_nonneg n)
      (F.iterate_evalReal_le_one hF n) R
    change (1 - F.evalReal^[n + 1] 0 R) / ρ ^ (n + 1) ≤ _
    rw [e, Function.iterate_succ_apply']
    exact div_le_div_of_nonneg_right h1 (pow_nonneg hρ0.le _)
  · show ((ρ⁻¹ • F.meanMatrix) *ᵥ fun S => (1 - F.evalReal^[n] 0 S) / ρ ^ n) R -
      (1 - F.evalReal^[n + 1] 0 R) / ρ ^ (n + 1) ≤ K / ρ * ρ ^ n *
        rowSupportSum (ρ⁻¹ • F.meanMatrix) (fun S => (1 - F.evalReal^[n] 0 S) / ρ ^ n) R ^ 2
    have h1 := hK (1 - F.evalReal^[n] 0) (hy0 n) (hy1 n) R
    have h3 : (1 - (1 - F.evalReal^[n] 0) : V → ℝ) = F.evalReal^[n] 0 := sub_sub_cancel _ _
    have h4 : rowSupportSum F.meanMatrix (1 - F.evalReal^[n] 0) R = ρ ^ n *
        rowSupportSum (ρ⁻¹ • F.meanMatrix) (fun S => (1 - F.evalReal^[n] 0 S) / ρ ^ n) R := by
      rw [rowSupportSum, rowSupportSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Matrix.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.one_apply]
      have := (pow_pos hρ0 n).ne'
      by_cases hM0 : F.meanMatrix R S = 0
      · rw [if_pos hM0, hM0, mul_zero, if_pos rfl, mul_zero]
      · rw [if_neg hM0, if_neg (mul_ne_zero hi.ne' hM0)]
        field_simp
    rw [h3, h4] at h1
    rw [e, Function.iterate_succ_apply', ← sub_div, div_le_iff₀ (pow_pos hρ0 (n + 1))]
    have e2 : ∀ rs : ℝ, K / ρ * ρ ^ n * rs ^ 2 * ρ ^ (n + 1) = K * (ρ ^ n * rs) ^ 2 :=
      fun rs => by
        have := hρ0.ne'
        rw [pow_succ ρ n]
        field_simp
    rw [e2]
    linarith

end PricedGrammars.DepthTail
