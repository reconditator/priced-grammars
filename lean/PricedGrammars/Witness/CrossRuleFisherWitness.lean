/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Estimation.ShareScore
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Prod
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Estimation.ShareFisherInformation
import PricedGrammars.Pricing.ChargedSolveAnalytic
import PricedGrammars.Pricing.DrawnChartSafety
import PricedGrammars.Solver.SolveSensitivity

/-!
# Witness: the pulled-back Fisher information couples rules

The output Fisher information of the derivation law is block-diagonal over rules, but its
pullback `Dχᵀ·F_out·Dχ` to the local coordinates of the shares is not block-diagonal in general:
the chart solves the pricing equation again from zero, and the solved charges of mutually recursive
rules move together. This file exhibits a labelled witness. On the swap pair `R₁ → ⟨R₂,R₂⟩ | ⟨⟩`,
`R₂ → ⟨R₁,R₁⟩ | ⟨⟩` at the unit charge and the equal shares, from `R₁`, on the full arm, the entry
of `Dχᵀ·F_out·Dχ` between the local coordinate of `R₁` and that of `R₂` is negative.

It guards `Skeleton.dotProduct_outputLawFisher_mulVec` (the output Fisher information is
block-diagonal over rules) against a reading in share coordinates: the Fisher information of the
shares is the pullback (`Skeleton.fisherInfo_eq_chartCoordJacobian`), and the block
structure does not survive it.

## Main results

* `CrossRuleFisherWitness.swapPair_isAdmissibleGrammar` — the swap pair is an admissible grammar at
  its first rule and the unit charge.
* `CrossRuleFisherWitness.chargedLfp_equalShares` — at the equal shares both solved
  charges are the golden ratio `φ`.
* `CrossRuleFisherWitness.hasDerivAt_chargedLfp_line`,
  `CrossRuleFisherWitness.hasDerivAt_chart_line` — the derivatives of the solved charges and of
  the drawn rows along the direction of a rule.
* `CrossRuleFisherWitness.chartCoordJacobian_eq` — the chart differential in local coordinates.
* `CrossRuleFisherWitness.cross_entry_neg`, `CrossRuleFisherWitness.exists_cross_entry_ne_zero` —
  the cross-rule entry is negative, hence nonzero.

## Modeling decisions

* **Derivatives from the solver sensitivity.** The derivative of the solved charges in the
  shares is the resolvent applied to the multiplier differential; here the solver Jacobian is
  `k = φ²/(1 + 2φ)²` off the diagonal, and the resolvent solve is checked by multiplying back.
* **The pivot is not computed.** The pivot of each rule is a classical choice; the local coordinate
  of a rule moves the shares along `±` the fixed direction of the rule, and the sign cancels in the
  entry.
* **Pricing coordinates.** The drawn rows are the pricing output at the shares with the pricing
  equation solved again from zero.

## Scope

A single witness skeleton, charge and share vector, on the full arm, used to show that the
pullback is not block-diagonal in general. Nothing is claimed about other skeletons, where the
pullback may or may not be block-diagonal (it is for a single rule).

## Tags

witness
-/

@[expose] public section

open Matrix Real
open scoped BigOperators

namespace PricedGrammars

namespace CrossRuleFisherWitness

open Skeleton

/-- **The swap pair skeleton** `R₁ → ⟨R₂,R₂⟩ | ⟨⟩`, `R₂ → ⟨R₁,R₁⟩ | ⟨⟩` on `Fin 2`: production
`true` references the other rule twice, production `false` is terminal. -/
abbrev swapPair : Skeleton (Fin 2) where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := cond (show Bool from p) (if S = R then 0 else 2) 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- Every rule of the swap pair has two productions. -/
theorem swapPair_n (R : Fin 2) : swapPair.n R = 2 := rfl

/-- Every rule of the swap pair is productive (its terminal production). -/
theorem swapPair_productive : swapPair.Productive := fun _ =>
  IsProductive.step (false : Bool) fun _ hS => absurd rfl hS

/-- Every rule of the swap pair is reachable from the first. -/
theorem swapPair_isPreconditioned : swapPair.IsPreconditioned 0 := by
  intro R
  fin_cases R
  · exact CountFlow.UsedReaches.refl
  · exact reach_of_reach_of_mult_ne_zero swapPair CountFlow.UsedReaches.refl (true : Bool)
      (by simp)

/-- **The swap pair is an admissible grammar** at its first rule and the unit charge. -/
theorem swapPair_isAdmissibleGrammar : swapPair.IsAdmissibleGrammar 0 swapPair.unitCharge where
  preconditioned := swapPair_isPreconditioned
  productive := swapPair_productive
  activeCharge := fun _ _ _ => one_pos

/-- The unit charge of the swap pair is positive. -/
theorem unitCharge_pos : swapPair.IsPositiveCharge swapPair.unitCharge := fun _ _ => one_pos

/-- The production charges of the swap pair at the unit charge, at the referencing
production. -/
theorem prodCharge_true (x : Fin 2 → ℝ) (R : Fin 2) :
    swapPair.prodCharge swapPair.unitCharge x (R := R) (true : Bool) = 1 + 2 * x (1 - R) := by
  fin_cases R <;> simp [prodCharge, unitCharge, Fin.sum_univ_two]

/-- The production charges of the swap pair at the unit charge, at the terminal
production. -/
theorem prodCharge_false (x : Fin 2 → ℝ) (R : Fin 2) :
    swapPair.prodCharge swapPair.unitCharge x (R := R) (false : Bool) = 1 := by
  simp [prodCharge, unitCharge]

/-- **At the equal shares the solved charges are the golden ratio** at both rules. Here the grammar
is the swap pair and the charge the unit charge. -/
theorem chargedLfp_equalShares :
    swapPair.chargedLfp swapPair.unitCharge swapPair.equalShares = fun _ =>
        Real.goldenRatio := by
  refine ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint
      unitCharge_pos
    (isShareVector_equalShares (G := swapPair)).1 ⟨fun _ => Real.goldenRatio_pos.le, fun R => ?_⟩
  rw [chargedPhiAtShares, swapPair_n, Fintype.sum_bool, prodCharge_true,
      prodCharge_false]
  have hφ := Real.goldenRatio_pos
  have hsq := Real.goldenRatio_sq
  simp only [equalShares, unitCharge, one_mul, inv_one]
  generalize Real.goldenRatio = x at hφ hsq ⊢
  push_cast
  field_simp
  nlinarith

/-- The charged operator at the equal shares returns the golden ratio at the golden state. Here the
grammar is the swap pair and the charge the unit charge. -/
theorem chargedPhiAtShares_golden (R : Fin 2) :
    swapPair.chargedPhiAtShares swapPair.unitCharge swapPair.equalShares (fun _ =>
        Real.goldenRatio) R =
      Real.goldenRatio := by
  have h := congrFun chargedLfp_equalShares R
  have hW :=
      ChargedLfp.isNonnegFixedPoint_chargedLfp unitCharge_pos
    (isShareVector_equalShares (G := swapPair)).1 swapPair_productive
  rw [chargedLfp_equalShares] at hW
  exact hW.2 R

/-- The off-diagonal entry `k = φ²/(1 + 2φ)²` of the solver Jacobian at the equal shares, for the
swap pair at the unit charge, with `φ` the golden ratio. -/
noncomputable def jacOff : ℝ := Real.goldenRatio ^ 2 / (1 + 2 * Real.goldenRatio) ^ 2

/-- The multiplier differential `c = φ²/2 − φ²/(2(1 + 2φ))` along a rule's direction, of the swap
pair at the unit charge and the equal shares, with `φ` the golden ratio. -/
noncomputable def srcOwn : ℝ :=
  Real.goldenRatio ^ 2 / 2 - Real.goldenRatio ^ 2 / (2 * (1 + 2 * Real.goldenRatio))

/-- The solver Jacobian at the equal shares: `J(R, S) = k` off the diagonal, `0` on it. Here the
grammar is the swap pair, the charge the unit charge, `k = φ²/(1 + 2φ)²` and `φ` the golden ratio.
-/
theorem solverJacobian_equalShares (R S : Fin 2) :
    swapPair.solverJacobian swapPair.unitCharge swapPair.equalShares R S =
      if S = R then 0 else jacOff := by
  rw [solverJacobian_eq, chargedLfp_equalShares,
      tangentMap_apply, chargedPhiAtShares_golden,
    Fintype.sum_bool, prodCharge_true, prodCharge_false, swapPair_n, jacOff]
  fin_cases R <;> fin_cases S <;> simp [equalShares, unitCharge] <;> ring

/-- The direction of a rule of the swap pair in the shares: `+1` at its referencing production, `−1`
at its terminal production, `0` at the other rule. -/
noncomputable def dir (R : Fin 2) : swapPair.ProdFun :=
  fun T p => if T = R then (if (show Bool from p) then 1 else -1) else 0

/-- The multiplier differential of the charged operator along the direction of a rule. Here the
grammar is the swap pair, the charge the unit charge and the shares the equal shares. -/
theorem shareDifferential_dir (R T : Fin 2) :
    swapPair.shareDifferential swapPair.unitCharge swapPair.equalShares
        (swapPair.chargedLfp swapPair.unitCharge swapPair.equalShares) (dir R) T =
      if T = R then srcOwn else 0 := by
  rw [shareDifferential_apply, chargedLfp_equalShares,
      Fintype.sum_bool, sharePartial_apply,
    sharePartial_apply, chargedPhiAtShares_golden, prodCharge_true, prodCharge_false, swapPair_n]
  by_cases h : T = R
  · simp only [dir, h, srcOwn, Bool.false_eq_true, ↓reduceIte, Nat.cast_ofNat]
    ring
  · simp only [dir, h, if_false, mul_zero, add_zero]

/-- The off-diagonal entry of the solver Jacobian is positive. Here the grammar is the swap pair,
the charge the unit charge and the shares the equal shares. -/
theorem jacOff_pos : 0 < jacOff := by
  have := Real.goldenRatio_pos
  unfold jacOff
  positivity

/-- The off-diagonal entry of the solver Jacobian is less than one. Here the grammar is the swap
pair, the charge the unit charge and the shares the equal shares. -/
theorem jacOff_lt_one : jacOff < 1 := by
  have hφ := Real.goldenRatio_pos
  unfold jacOff
  rw [div_lt_one (by positivity)]
  nlinarith

/-- The multiplier differential along a rule's direction is positive. Here the grammar is the swap
pair, the charge the unit charge and the shares the equal shares. -/
theorem srcOwn_pos : 0 < srcOwn := by
  have hφ := Real.goldenRatio_pos
  unfold srcOwn
  generalize Real.goldenRatio = x at hφ ⊢
  rw [sub_pos]
  exact div_lt_div_of_pos_left (by positivity) (by norm_num) (by nlinarith)

/-- The derivative of the solved charges along the direction of a rule `R`: `c/(1 − k²)` at `R` and
`k·c/(1 − k²)` at the other rule, of the swap pair at the unit charge and the equal shares, with `c`
the multiplier differential along the direction and `k` the off-diagonal entry of the solver
Jacobian. -/
noncomputable def solvedChargeTangent (R : Fin 2) : Fin 2 → ℝ :=
  fun T => if T = R then srcOwn / (1 - jacOff ^ 2) else jacOff * srcOwn / (1 - jacOff ^ 2)

/-- **The resolvent solve** along the direction of a rule. Here the grammar is the swap pair, the
charge the unit charge and the shares the equal shares. -/
theorem inv_mulVec_shareDifferential_dir (R : Fin 2) :
    (1 - swapPair.solverJacobian swapPair.unitCharge swapPair.equalShares)⁻¹ *ᵥ
        swapPair.shareDifferential swapPair.unitCharge swapPair.equalShares
          (swapPair.chargedLfp swapPair.unitCharge swapPair.equalShares) (dir R) =
      solvedChargeTangent R := by
  have hk0 := jacOff_pos
  have hk1 := jacOff_lt_one
  have hne : 1 - jacOff ^ 2 ≠ 0 := by nlinarith
  have hdet :
      IsUnit (1 - swapPair.solverJacobian swapPair.unitCharge swapPair.equalShares).det := by
    rw [isUnit_iff_ne_zero, det_fin_two]
    simp only [Matrix.sub_apply, Matrix.one_apply, solverJacobian_equalShares]
    simp
    nlinarith
  have hmul : (1 - swapPair.solverJacobian swapPair.unitCharge swapPair.equalShares) *ᵥ
      solvedChargeTangent R = swapPair.shareDifferential swapPair.unitCharge swapPair.equalShares
        (swapPair.chargedLfp swapPair.unitCharge swapPair.equalShares) (dir R) := by
    funext T
    rw [shareDifferential_dir]
    simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply,
      solverJacobian_equalShares, solvedChargeTangent]
    fin_cases R <;> fin_cases T <;> simp <;> field_simp <;> ring
  rw [← hmul, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]

/-- **The solved charges are differentiable in the shares** at the equal shares. Here the grammar is
the swap pair and the charge the unit charge. -/
theorem hasFDerivAt_chargedLfp_equalShares :
    HasFDerivAt (fun m : swapPair.ProdFun => swapPair.chargedLfp swapPair.unitCharge m)
      ((fderiv ℝ (fun q : swapPair.ProdFun × swapPair.ProdFun =>
          swapPair.chargedLfp q.1 q.2)
          (swapPair.unitCharge, swapPair.equalShares)).comp
        ((0 : swapPair.ProdFun →L[ℝ] swapPair.ProdFun).prod
          (ContinuousLinearMap.id ℝ swapPair.ProdFun))) swapPair.equalShares := by
  have hS :=
      (ChargedSolveAnalytic.analyticAt_chargedLfp swapPair_productive
    unitCharge_pos (isShareVector_equalShares (G := swapPair)).1).differentiableAt
  exact hS.hasFDerivAt.comp swapPair.equalShares
    ((hasFDerivAt_const swapPair.unitCharge swapPair.equalShares).prodMk
      (hasFDerivAt_id swapPair.equalShares))

/-- **The derivative of the solved charges along the line** through the equal shares in the
direction of a rule `R`. Here the grammar is the swap pair and the charge the unit charge. -/
theorem hasDerivAt_chargedLfp_line (R T : Fin 2) :
    HasDerivAt (fun t : ℝ => swapPair.chargedLfp swapPair.unitCharge
        (swapPair.equalShares + t • dir R) T) (solvedChargeTangent R T) 0 := by
  have hl : HasDerivAt (fun t : ℝ => swapPair.equalShares + t • dir R) (dir R) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (dir R)).const_add swapPair.equalShares
  have h := hasFDerivAt_chargedLfp_equalShares.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  have hv : ((fderiv ℝ (fun q : swapPair.ProdFun × swapPair.ProdFun =>
      swapPair.chargedLfp q.1 q.2) (swapPair.unitCharge, swapPair.equalShares)).comp
        ((0 : swapPair.ProdFun →L[ℝ] swapPair.ProdFun).prod
          (ContinuousLinearMap.id ℝ swapPair.ProdFun))) (dir R) = solvedChargeTangent R := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, _root_.zero_apply,
      ContinuousLinearMap.id_apply,
      SolveSensitivity.fderiv_chargedLfp_share
          swapPair_productive unitCharge_pos
        (isShareVector_equalShares (G := swapPair)).1, inv_mulVec_shareDifferential_dir]
  rw [hv] at h
  exact hasDerivAt_pi.1 h T

/-- The derivative of the drawn rows of a rule `T` along the direction of a rule `R`, at the equal
shares of the swap pair at the unit charge, with `Γ̄` the golden ratio: at the referencing
production (the solved charge through it, `1 + 2Γ̄`) and at the terminal production (the solved
charge through it, `1`). -/
noncomputable def chartTangent (R T : Fin 2) : Bool → ℝ
  | true => ((dir R T (true : Bool) * Real.goldenRatio + solvedChargeTangent R T) *
        (2 * (1 + 2 * Real.goldenRatio)) -
      Real.goldenRatio * (2 * (2 * solvedChargeTangent R (1 - T)))) /
        (2 * (1 + 2 * Real.goldenRatio)) ^ 2
  | false => (dir R T (false : Bool) * Real.goldenRatio + solvedChargeTangent R T) / 2

/-- **The derivative of the drawn rows along the line** through the equal shares in the direction of
a rule `R`. Here the grammar is the swap pair and the charge the unit charge. -/
theorem hasDerivAt_chart_line (R T : Fin 2) (p : Bool) :
    HasDerivAt (fun t : ℝ => swapPair.chart swapPair.unitCharge
        (swapPair.equalShares + t • dir R) T p) (chartTangent R T p) 0 := by
  have hW0 : ∀ S, swapPair.chargedLfp swapPair.unitCharge
      (swapPair.equalShares + (0 : ℝ) • dir R) S = Real.goldenRatio := fun S => by
    rw [zero_smul, add_zero, chargedLfp_equalShares]
  have hm : HasDerivAt (fun t : ℝ => (swapPair.equalShares + t • dir R) T p) (dir R T p) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (dir R T p)).const_add
      (swapPair.equalShares T p)
  have hφ := Real.goldenRatio_pos
  cases p
  · have hden : HasDerivAt (fun _ : ℝ => (swapPair.n T : ℝ) * 1) 0 0 := hasDerivAt_const _ _
    have h :=
        (hm.mul (hasDerivAt_chargedLfp_line R T)).div hden (by rw [swapPair_n]; norm_num)
    have hfun : (fun t : ℝ => swapPair.chart swapPair.unitCharge
        (swapPair.equalShares + t • dir R) T (false : Bool)) = fun t : ℝ =>
          (swapPair.equalShares + t • dir R) T (false : Bool) *
            swapPair.chargedLfp swapPair.unitCharge (swapPair.equalShares + t • dir R) T /
              ((swapPair.n T : ℝ) * 1) := by
      funext t
      rw [chart_eq, pricingOutput_apply, prodCharge_false]
    rw [hfun]
    refine h.congr_deriv ?_
    simp only [Pi.mul_apply, zero_smul, add_zero]
    rw [chargedLfp_equalShares, swapPair_n]
    simp only [chartTangent, equalShares, unitCharge]
    push_cast
    field_simp
    ring
  · have hden : HasDerivAt (fun t : ℝ => (swapPair.n T : ℝ) * (1 + 2 *
        swapPair.chargedLfp swapPair.unitCharge (swapPair.equalShares + t
            • dir R) (1 - T)))
        ((swapPair.n T : ℝ) * (2 * solvedChargeTangent R (1 - T))) 0 :=
      (((hasDerivAt_chargedLfp_line R (1 - T)).const_mul 2).const_add 1).const_mul _
    have hne : (swapPair.n T : ℝ) * (1 + 2 * swapPair.chargedLfp swapPair.unitCharge
        (swapPair.equalShares + (0 : ℝ) • dir R) (1 - T)) ≠ 0 := by
      rw [hW0, swapPair_n]; positivity
    have h := (hm.mul (hasDerivAt_chargedLfp_line R T)).div hden hne
    have hfun : (fun t : ℝ => swapPair.chart swapPair.unitCharge
        (swapPair.equalShares + t • dir R) T (true : Bool)) = fun t : ℝ =>
          (swapPair.equalShares + t • dir R) T (true : Bool) *
            swapPair.chargedLfp swapPair.unitCharge (swapPair.equalShares + t • dir R) T /
              ((swapPair.n T : ℝ) * (1 + 2 * swapPair.chargedLfp swapPair.unitCharge
                (swapPair.equalShares + t • dir R) (1 - T))) := by
      funext t
      rw [chart_eq, pricingOutput_apply, prodCharge_true]
    rw [hfun]
    refine h.congr_deriv ?_
    simp only [Pi.mul_apply, zero_smul, add_zero]
    rw [chargedLfp_equalShares, swapPair_n]
    simp only [chartTangent, equalShares, unitCharge]
    push_cast
    ring

/-- The multiplier differential along a rule's direction is exactly one (`φ³ = 1 + 2φ`). Here the
grammar is the swap pair, the charge the unit charge, the shares the equal shares and `φ` the golden
ratio. -/
theorem srcOwn_eq_one : srcOwn = 1 := by
  have hφ := Real.goldenRatio_pos
  have hsq := Real.goldenRatio_sq
  unfold srcOwn
  generalize Real.goldenRatio = x at hφ hsq ⊢
  field_simp
  linear_combination (2 * x + 2) * hsq

/-- The own-rule solved-charge derivative `A = c/(1 − k²)` is positive and below `φ`. Here `c` and
`k` are the multiplier differential and the off-diagonal Jacobian entry of the swap pair at the unit
charge and the equal shares, and `φ` is the golden ratio. -/
theorem solvedChargeTangent_own (R : Fin 2) :
    0 < solvedChargeTangent R R ∧ solvedChargeTangent R R < Real.goldenRatio := by
  have hφ := Real.goldenRatio_pos
  have hφ1 := Real.one_lt_goldenRatio
  have hsq := Real.goldenRatio_sq
  have hk0 := jacOff_pos
  have hk1 := jacOff_lt_one
  have hk4 : jacOff < 1 / 4 := by
    unfold jacOff
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hden : 0 < 1 - jacOff ^ 2 := by nlinarith
  have hφ16 : 1.6 < Real.goldenRatio := by nlinarith
  have hk2 : jacOff ^ 2 < 1 / 16 := by nlinarith
  simp only [solvedChargeTangent, if_true, srcOwn_eq_one]
  refine ⟨by positivity, ?_⟩
  rw [div_lt_iff₀ hden]
  nlinarith

/-- The cross-rule solved-charge derivative `B = k·c/(1 − k²)` is positive. Here `c` and `k` are the
multiplier differential and the off-diagonal Jacobian entry of the swap pair at the unit charge and
the equal shares. -/
theorem solvedChargeTangent_cross_pos {R T : Fin 2} (h : T ≠ R) : 0
    < solvedChargeTangent R T := by
  have hk0 := jacOff_pos
  have hk1 := jacOff_lt_one
  have hden : 0 < 1 - jacOff ^ 2 := by nlinarith
  simp only [solvedChargeTangent, if_neg h]
  exact div_pos (mul_pos hk0 srcOwn_pos) hden

/-- The cross-rule solved-charge derivative is `k` times the own-rule one. Here `k` is the
off-diagonal Jacobian entry of the swap pair at the unit charge and the equal shares. -/
theorem solvedChargeTangent_cross_eq {R T : Fin 2} (h : T ≠ R) :
    solvedChargeTangent R T = jacOff * solvedChargeTangent R R := by
  simp only [solvedChargeTangent, if_neg h, if_true]
  ring

/-- In `Fin 2`, the other rule of `T` is not `T`. -/
theorem one_sub_ne (T : Fin 2) : 1 - T ≠ T := by
  fin_cases T <;> decide

/-- In `Fin 2`, a rule other than `T` is `1 − T`. -/
theorem one_sub_eq_of_ne {R T : Fin 2} (h : T ≠ R) : 1 - T = R := by
  fin_cases R <;> fin_cases T <;> first | rfl | exact absurd rfl h

/-- The own-rule derivative of the referencing production is positive. Here the grammar is the swap
pair, the charge the unit charge and the shares the equal shares. -/
theorem chartTangent_own_true (R : Fin 2) : 0 < chartTangent R R true := by
  have hφ := Real.goldenRatio_pos
  have hk1 := jacOff_lt_one
  have hk0 := jacOff_pos
  obtain ⟨hA, -⟩ := solvedChargeTangent_own R
  have hB := solvedChargeTangent_cross_eq (one_sub_ne R)
  simp only [chartTangent, dir, ↓reduceIte, one_mul]
  rw [hB]
  apply div_pos _ (by positivity)
  nlinarith [mul_pos hk0 hA, mul_pos hφ hA]

/-- The cross-rule derivative of the referencing production is negative. Here the grammar is the
swap pair, the charge the unit charge and the shares the equal shares. -/
theorem chartTangent_cross_true {R T : Fin 2} (h : T ≠ R) : chartTangent R T true < 0 := by
  have hφ := Real.goldenRatio_pos
  have hk0 := jacOff_pos
  obtain ⟨hA, -⟩ := solvedChargeTangent_own R
  have hwk : (1 + 2 * Real.goldenRatio) * jacOff < 2 * Real.goldenRatio := by
    unfold jacOff
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  simp only [chartTangent, dir, if_neg h, zero_mul, zero_add]
  rw [solvedChargeTangent_cross_eq h, one_sub_eq_of_ne h]
  apply div_neg_of_neg_of_pos _ (by positivity)
  nlinarith [mul_lt_mul_of_pos_right hwk hA]

/-- The own-rule derivative of the terminal production is negative. Here the grammar is the swap
pair, the charge the unit charge and the shares the equal shares. -/
theorem chartTangent_own_false (R : Fin 2) : chartTangent R R false < 0 := by
  obtain ⟨-, hA⟩ := solvedChargeTangent_own R
  simp only [chartTangent, dir, Bool.false_eq_true, ↓reduceIte]
  linarith

/-- The cross-rule derivative of the terminal production is positive. Here the grammar is the swap
pair, the charge the unit charge and the shares the equal shares. -/
theorem chartTangent_cross_false {R T : Fin 2} (h : T ≠ R) : 0 < chartTangent R T false := by
  have hB := solvedChargeTangent_cross_pos h
  simp only [chartTangent, dir, if_neg h, zero_mul, zero_add]
  linarith

/-- **The two rule directions move every drawn row in opposite senses**: at every production the
derivatives along the directions of the two rules have product negative. Here the grammar is the
swap pair, the charge the unit charge and the shares the equal shares. -/
theorem chartTangent_mul_neg (T : Fin 2) (p : Bool) :
    chartTangent 0 T p * chartTangent 1 T p < 0 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  fin_cases T <;> cases p
  · exact mul_neg_of_neg_of_pos (chartTangent_own_false 0) (chartTangent_cross_false h01)
  · exact mul_neg_of_pos_of_neg (chartTangent_own_true 0) (chartTangent_cross_true h01)
  · exact mul_neg_of_pos_of_neg (chartTangent_cross_false h01.symm) (chartTangent_own_false 1)
  · exact mul_neg_of_neg_of_pos (chartTangent_cross_true h01.symm) (chartTangent_own_true 1)

/-- The pivot production of every rule of the swap pair (the classical choice of a production). -/
noncomputable def pivotProd : Bool := Classical.choice ⟨true⟩

/-- A production of the swap pair is the pivot of its rule exactly when it is `pivotProd`. -/
theorem isPivot_iff {T : Fin 2} (p : swapPair.Production T) : swapPair.IsPivot p ↔ p = pivotProd :=
  Iff.rfl

/-- The sign relating the local coordinate of a rule of the swap pair to its direction: `+1` when
the pivot is the terminal production, `−1` when it is the referencing one. -/
noncomputable def pivSign : ℝ := if pivotProd then -1 else 1

/-- The sign `pivSign` of the swap pair squares to one. -/
theorem pivSign_mul_self : pivSign * pivSign = 1 := by
  unfold pivSign; split_ifs <;> norm_num

/-- **The shares along a coordinate line** through the equal shares are the line in the direction of
the coordinate's rule, scaled by the sign. Here the grammar is the swap pair. -/
theorem coordShares_line [DecidableEq swapPair.CoordIdx] (a : swapPair.CoordIdx) (t : ℝ) :
    swapPair.coordShares (swapPair.simplexCoords swapPair.equalShares + t • Pi.single a 1) =
      swapPair.equalShares + (pivSign * t) • dir a.1.1 := by
  obtain ⟨⟨R, q⟩, hq⟩ := a
  have hq' : q ≠ pivotProd := fun h => hq ((isPivot_iff q).2 h)
  set ϑ := swapPair.simplexCoords swapPair.equalShares + t • Pi.single ⟨⟨R, q⟩, hq⟩ 1 with hϑ
  have hval : ∀ (T : Fin 2) (r : swapPair.Production T) (hr : ¬ swapPair.IsPivot r),
      ϑ ⟨⟨T, r⟩, hr⟩ = 1 + t * (if T = R then 1 else 0) := by
    intro T r hr
    have hr' : r ≠ pivotProd := fun h => hr ((isPivot_iff r).2 h)
    rw [hϑ]
    change swapPair.simplexCoords swapPair.equalShares ⟨⟨T, r⟩, hr⟩ +
      t * ((Pi.single (⟨⟨R, q⟩, hq⟩ : swapPair.CoordIdx) (1 : ℝ) : swapPair.CoordIdx → ℝ)
        ⟨⟨T, r⟩, hr⟩) = _
    change (1 : ℝ) + t * _ = _
    by_cases hT : T = R
    · subst hT
      have hrq : r = q := by
        revert hr' hq'
        cases r <;> cases q <;> cases pivotProd <;> simp
      subst hrq
      have h1 : (Pi.single (⟨⟨T, r⟩, hq⟩ : swapPair.CoordIdx) (1 : ℝ) : swapPair.CoordIdx → ℝ)
          ⟨⟨T, r⟩, hr⟩ = 1 := Pi.single_eq_same _ _
      rw [h1, if_pos rfl]
    · have hne : (⟨⟨T, r⟩, hr⟩ : swapPair.CoordIdx) ≠ ⟨⟨R, q⟩, hq⟩ :=
        fun h => hT (congrArg (fun x : swapPair.CoordIdx => x.1.1) h)
      have h0 : (Pi.single (⟨⟨R, q⟩, hq⟩ : swapPair.CoordIdx) (1 : ℝ) : swapPair.CoordIdx → ℝ)
          ⟨⟨T, r⟩, hr⟩ = 0 := Pi.single_eq_of_ne (ι := swapPair.CoordIdx) (M := fun _ => ℝ) hne _
      rw [h0, if_neg hT]
  funext T p
  by_cases hp : swapPair.IsPivot p
  · have hpv := (isPivot_iff p).1 hp
    have hp' : ¬ swapPair.IsPivot (R := T) (!p : Bool) := by
      rw [isPivot_iff, hpv]; cases pivotProd <;> simp
    have hsum := sum_coordShares ϑ (R := T)
    rw [Fintype.sum_bool, swapPair_n] at hsum
    have h2 : swapPair.coordShares ϑ T p = 2 - swapPair.coordShares ϑ T (!p : Bool) := by
      cases p <;> simp only [Bool.not_false, Bool.not_true] <;> push_cast at hsum <;> linarith
    rw [h2, swapPair.coordShares_of_not_isPivot ϑ hp', hval]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, equalShares, unitCharge, dir, pivSign,
      hpv]
    split_ifs <;> simp_all <;> ring
  · have hpv : p ≠ pivotProd := fun h => hp ((isPivot_iff p).2 h)
    rw [swapPair.coordShares_of_not_isPivot ϑ hp, hval]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, equalShares, unitCharge, dir, pivSign]
    revert hpv
    cases p <;> cases pivotProd <;> split_ifs <;> simp_all

/-- **The chart differential along a local coordinate**, entrywise: the derivative of the drawn rows
along the coordinate of a rule `R` is the sign times their derivative along the direction of `R`.
Here the grammar is the swap pair, on its full arm, at the unit charge and the equal shares. -/
theorem fderiv_drawnChart_coordShares_apply [DecidableEq swapPair.CoordIdx]
    (c : Σ R : Fin 2, swapPair.Production R) (a : swapPair.CoordIdx) :
    fderiv ℝ (fun ϑ => swapPair.drawnChart false swapPair.unitCharge (swapPair.coordShares ϑ))
        (swapPair.simplexCoords swapPair.equalShares) (Pi.single a 1) c.1 c.2 =
      pivSign * chartTangent a.1.1 c.1 c.2 := by
  have hF := differentiableAt_drawnChart_coordShares swapPair_isAdmissibleGrammar false
    (isShareVector_equalShares (G := swapPair))
  have hl : HasDerivAt (fun t : ℝ => swapPair.simplexCoords swapPair.equalShares +
      t • (Pi.single a 1 : swapPair.CoordIdx → ℝ)) (Pi.single a 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (Pi.single a 1 : swapPair.CoordIdx → ℝ)).const_add
        (swapPair.simplexCoords swapPair.equalShares)
  have h1 := hF.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  have h2 := hasDerivAt_pi.1 (hasDerivAt_pi.1 h1 c.1) c.2
  have hs : HasDerivAt (fun t : ℝ => pivSign * t) pivSign 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul pivSign
  have hg : HasDerivAt (fun t : ℝ => swapPair.chart swapPair.unitCharge
      (swapPair.equalShares + t • dir a.1.1) c.1 c.2) (chartTangent a.1.1 c.1 c.2)
      (pivSign * 0) := by
    rw [mul_zero]; exact hasDerivAt_chart_line a.1.1 c.1 c.2
  have h3 := (hg.comp (0 : ℝ) hs).congr_of_eventuallyEq (f₁ := fun t : ℝ =>
      swapPair.drawnChart false swapPair.unitCharge (swapPair.coordShares
        (swapPair.simplexCoords swapPair.equalShares + t • (Pi.single a 1 : swapPair.CoordIdx → ℝ)))
        c.1 c.2) (Filter.Eventually.of_forall fun t => by
      simp only [Function.comp_apply, coordShares_line, drawnChart_eq, cutIf_false])
  rw [h2.unique h3, mul_comm]

/-- **The chart differential of the swap pair** at the unit charge and the equal shares, on the full
arm, entrywise: the sign times the derivative of the drawn rows along the direction of the
coordinate's rule. -/
theorem chartCoordJacobian_eq (c : Σ R : Fin 2, swapPair.Production R) (a : swapPair.CoordIdx) :
    swapPair.chartCoordJacobian false swapPair.unitCharge swapPair.equalShares c a =
      pivSign * chartTangent a.1.1 c.1 c.2 := by
  rw [chartCoordJacobian_apply]
  exact fderiv_drawnChart_coordShares_apply c a

/-- **The cross entry is negative**: between a local coordinate of the first rule and one of the
second, the entry of `Dχᵀ·F_out·Dχ` of the swap pair at the unit charge and the equal shares, from
the first rule, on the full arm, with `Dχ` the chart differential and `F_out` the output Fisher
information, is negative. -/
theorem cross_entry_neg (a b : swapPair.CoordIdx) (ha : a.1.1 = 0) (hb : b.1.1 = 1) :
    ((swapPair.chartCoordJacobian false swapPair.unitCharge swapPair.equalShares)ᵀ *
        swapPair.outputFisher false swapPair.unitCharge swapPair.equalShares 0 *
        swapPair.chartCoordJacobian false swapPair.unitCharge swapPair.equalShares) a b < 0 := by
  have hadm := swapPair_isAdmissibleGrammar
  have hm := isShareVector_equalShares (G := swapPair)
  have hd : ∀ c : Σ R : Fin 2, swapPair.Production R,
      0 < swapPair.drawnTreeLawVisitation false swapPair.unitCharge swapPair.equalShares 0 c.1 /
        swapPair.drawnChart false swapPair.unitCharge swapPair.equalShares c.1 c.2 := fun c =>
    div_pos (drawnTreeLawVisitation_pos hadm false hm c.1) ((drawnChart_safe hadm false hm).2.1 c.1
        c.2)
  rw [Matrix.mul_apply]
  simp only [outputFisher_eq, Matrix.mul_diagonal, Matrix.transpose_apply, chartCoordJacobian_eq,
    ha, hb]
  calc _ < ∑ _c : Σ R : Fin 2, swapPair.Production R, (0 : ℝ) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun c _ => by
          have hneg := mul_neg_of_pos_of_neg (hd c) (chartTangent_mul_neg c.1 c.2)
          calc _ = (pivSign * pivSign) * (swapPair.drawnTreeLawVisitation false swapPair.unitCharge
                  swapPair.equalShares 0 c.1 / swapPair.drawnChart false swapPair.unitCharge
                    swapPair.equalShares c.1 c.2 * (chartTangent 0 c.1 c.2 *
                      chartTangent 1 c.1 c.2)) := by ring
            _ < 0 := by rw [pivSign_mul_self, one_mul]; exact hneg
    _ = 0 := Finset.sum_const_zero

/-- **The pulled-back Fisher information couples the two rules.** On the swap pair
`R₁ → ⟨R₂,R₂⟩ | ⟨⟩`, `R₂ → ⟨R₁,R₁⟩ | ⟨⟩`, at the unit charge and the equal shares, from the first
rule, on the full arm, `Dχᵀ·F_out·Dχ`, with `Dχ` the chart differential and `F_out` the output
Fisher information, has a nonzero entry between the local coordinate of the first rule and that of
the second. -/
theorem exists_cross_entry_ne_zero :
    ∃ a b : swapPair.CoordIdx, a.1.1 ≠ b.1.1 ∧
      ((swapPair.chartCoordJacobian false swapPair.unitCharge swapPair.equalShares)ᵀ *
          swapPair.outputFisher false swapPair.unitCharge swapPair.equalShares 0 *
          swapPair.chartCoordJacobian false swapPair.unitCharge swapPair.equalShares) a b ≠ 0 := by
  have hq : ∀ R : Fin 2, ¬ swapPair.IsPivot (R := R) (!pivotProd : Bool) := fun R => by
    rw [isPivot_iff]; cases pivotProd <;> simp
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  exact ⟨⟨⟨0, !pivotProd⟩, hq 0⟩, ⟨⟨1, !pivotProd⟩, hq 1⟩, h01,
    (cross_entry_neg _ _ rfl rfl).ne⟩

end CrossRuleFisherWitness

end PricedGrammars
