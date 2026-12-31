/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Classical.NonnegMatrix.RealRadius
public import PricedGrammars.DerivationLaw.BranchingProcess.TiltOperator
public import PricedGrammars.DerivationLaw.Census.CensusPressure
public import PricedGrammars.Witness.Branch2GrammarWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedSolveDynamics
import PricedGrammars.Classical.Calculus.ERealExpLog
import PricedGrammars.DerivationLaw.Census.DressedCensusRadius
import PricedGrammars.DerivationLaw.Census.SizeTilt
import PricedGrammars.Skeleton.ReachAcyclicDerivations

/-!
# The census gap takes both signs on a branching reducible grammar

On the two-rule grammar `CensusGapPositive.branch2`, `A → ⟨A⟩⟨B⟩ | ε`, `B → ⟨B⟩ | ε`, the gap
`𝒫(β) − ln ρ(M_β)` between the pressure from `A` and the logarithm of the powered transfer radius is
bounded through the powered census system: writing `A₁ = P(A → ⟨A⟩⟨B⟩)^β`, `B₁ = P(B → ⟨B⟩)^β`,
`B₂ = P(B → ε)^β`, the system has a nonnegative post-fixed point at `z > 0` exactly when
`A₁B₂z² + B₁z < 1`, so two points `z` on either side of that condition enclose `e^{−𝒫(β)}`, while
the transfer matrix is upper triangular with diagonal `(A₁, B₁)`. This is a witness grammar: it
shows that the gap has no fixed sign on branching reducible grammars, and that at the unit charge
equal shares keep it positive on this grammar. Below, "the witness grammar" is
`CensusGapPositive.branch2`, defined in `CensusGapPositive`.

## Main definitions

* `CensusGapSigns.witnessPricing` — the pricing of the witness grammar at the unit charge by the
  share vector `(128/65, 2/65; 3/2, 1/2)`, with solved charges `(13, 2)`; its output is
  `(4/5, 1/5; 1/2, 1/2)`.

## Main results

* `CensusGapSigns.branch2_isAdmissibleGrammar` — the witness grammar is admissible at `A` under
  the unit charge.
* `CensusGapSigns.lt_one_of_tiltOp_le`, `CensusGapSigns.exists_tiltOp_le` — at strictly positive
  coefficients and `z > 0`, the census system of the witness grammar has a nonnegative post-fixed
  point exactly when `A₁B₂z² + B₁z < 1`.
* `CensusGapSigns.realPressure_mem` — at strictly positive rows and `β ≥ 0`, two points `z` on
  either side of that condition enclose the real pressure from `A`.
* `CensusGapSigns.not_isIrreducible_meanMat` — the mean matrix of every pricing of the witness
  grammar is reducible.
* `CensusGapSigns.witnessPricing_gap_one_pos`, `CensusGapSigns.witnessPricing_gap_two_neg` — the
  witness pricing has a positive gap at order one and a negative gap at order two.
* `CensusGapSigns.gap_pos_of_equalShares` — every pricing at the unit charge and equal shares has
  a positive gap at every order `β ≥ 0`.
* `CensusGapSigns.census_gap_both_signs` — the assembled statement.

## Modeling decisions

* The gap of a priced grammar `P` is
  `P.realPressure 0 β − Real.log (realRadius (P.poweredMatrix β))`: the pressure is read
  through `EReal.toReal`, finite here because it is enclosed between two real bounds, and the
  radius is positive because it dominates the diagonal entry `A₁ > 0`.
* The witness pricing is installed by its share vector at the unit charge; its output is read off
  the pricing formula, never set.
* The gap signs are certified by rational points `z` (`27/25` and `183/100`) and rational radius
  bounds, not by the decimal values `+0.151` and `−0.162`.

## Scope

* Every statement here is about the one witness grammar `CensusGapPositive.branch2`.
* At general shares the sign of the gap is not decided; only the witness pricing and the
  equal-share pricings are treated.
* The pressure is not computed in closed form here; it is enclosed between two points `z`, which
  suffices for the signs. The closed forms are `CensusGapSigns.census_gap_values`.

## Tags

witness
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace PricedGrammars

namespace CensusGapSigns

open Skeleton BranchingGap CensusGapPositive

/-- The census system of `branch2` at rule `A`:
`T_z(Z)(A) = a(A → ⟨A⟩⟨B⟩)·z·Z_A·Z_B + a(A → ε)·z`. -/
theorem branch2_tiltOp_zero (a : branch2.ProdFun) (z : ℝ) (Z : Fin 2 → ℝ) :
    branch2.tiltOp a z Z 0 =
      a 0 (branch2E 0 0) * z * (Z 0 * Z 1) + a 0 (branch2E 0 1) * z := by
  rw [tiltOp, branch2_sum_production, prod_mult_zero_stay,
    prod_mult_zero_exit, mul_one]

/-- The census system of `branch2` at rule `B`: `T_z(Z)(B) = a(B → ⟨B⟩)·z·Z_B + a(B → ε)·z`. -/
theorem branch2_tiltOp_one (a : branch2.ProdFun) (z : ℝ) (Z : Fin 2 → ℝ) :
    branch2.tiltOp a z Z 1 = a 1 (branch2E 1 0) * z * Z 1 + a 1 (branch2E 1 1) * z := by
  rw [tiltOp, branch2_sum_production, prod_mult_one_stay,
    prod_mult_one_exit, mul_one]

/-- `branch2` is productive and is preconditioned at `A`. -/
theorem branch2_admissible : branch2.Productive ∧ branch2.IsPreconditioned 0 := by
  refine ⟨fun R => IsProductive.step (branch2E R 1) fun S h => ?_,
    fun R => ?_⟩
  · exfalso
    fin_cases R <;> fin_cases S <;> exact h rfl
  · fin_cases R
    · exact (reach_iff_eq_or_reach branch2).2 (Or.inl rfl)
    · exact (reach_iff_eq_or_reach branch2).2
        (Or.inr (Relation.TransGen.single ⟨branch2E 0 0, by decide⟩))

/-- `branch2` is admissible at `A` under the unit charge. -/
theorem branch2_isAdmissibleGrammar : branch2.IsAdmissibleGrammar 0 branch2.unitCharge :=
  ⟨branch2_admissible.2, branch2_admissible.1,
    IsPositiveCharge.isActiveCharge (fun _ _ => one_pos) 0⟩

/-- A nonnegative post-fixed point of the census system of `branch2` at `z > 0`, with positive
coefficients, forces `a(A → ⟨A⟩⟨B⟩)·a(B → ε)·z² + a(B → ⟨B⟩)·z < 1`. -/
theorem lt_one_of_tiltOp_le {a : branch2.ProdFun} (ha : ∀ R p, 0 < a R p) {z : ℝ} (hz : 0 < z)
    {Z : Fin 2 → ℝ} (hZ0 : ∀ S, 0 ≤ Z S) (hZ : ∀ R, branch2.tiltOp a z Z R ≤ Z R) :
    a 0 (branch2E 0 0) * a 1 (branch2E 1 1) * z ^ 2 + a 1 (branch2E 1 0) * z < 1 := by
  have h0 := hZ 0
  have h1 := hZ 1
  rw [branch2_tiltOp_zero] at h0
  rw [branch2_tiltOp_one] at h1
  have hA1 := ha 0 (branch2E 0 0)
  have hA2 := ha 0 (branch2E 0 1)
  have hB1 := ha 1 (branch2E 1 0)
  have hB2 := ha 1 (branch2E 1 1)
  have hZ0' := hZ0 0
  have hZ1' := hZ0 1
  have hz1 : 0 < Z 1 := by nlinarith [mul_pos hB2 hz, mul_nonneg (mul_nonneg hB1.le hz.le) hZ1']
  have hz0 : 0 < Z 0 := by
    nlinarith [mul_pos hA2 hz, mul_nonneg (mul_nonneg hA1.le hz.le) (mul_nonneg hZ0' hZ1')]
  have hc : a 0 (branch2E 0 0) * z * Z 1 < 1 := by
    by_contra hc
    push Not at hc
    nlinarith [mul_pos hA2 hz]
  have hd : 0 < 1 - a 1 (branch2E 1 0) * z := by
    by_contra hd
    push Not at hd
    nlinarith [mul_pos hB2 hz]
  nlinarith [mul_pos (mul_pos hA1 hz) hz1, mul_pos hB2 hz]

/-- Conversely, where `a(A → ⟨A⟩⟨B⟩)·a(B → ε)·z² + a(B → ⟨B⟩)·z < 1` at `z > 0` and positive
coefficients, the census system of `branch2` has a nonnegative post-fixed point. -/
theorem exists_tiltOp_le {a : branch2.ProdFun} (ha : ∀ R p, 0 < a R p) {z : ℝ} (hz : 0 < z)
    (h : a 0 (branch2E 0 0) * a 1 (branch2E 1 1) * z ^ 2 + a 1 (branch2E 1 0) * z < 1) :
    ∃ Z : Fin 2 → ℝ, (∀ S, 0 ≤ Z S) ∧ ∀ R, branch2.tiltOp a z Z R ≤ Z R := by
  have hA1 := ha 0 (branch2E 0 0)
  have hA2 := ha 0 (branch2E 0 1)
  have hB1 := ha 1 (branch2E 1 0)
  have hB2 := ha 1 (branch2E 1 1)
  set c := 1 - a 1 (branch2E 1 0) * z with hc
  have hcpos : 0 < c := by nlinarith [mul_pos (mul_pos hA1 hB2) (pow_pos hz 2)]
  set Z1 := a 1 (branch2E 1 1) * z / c with hZ1
  have hZ1pos : 0 < Z1 := div_pos (mul_pos hB2 hz) hcpos
  set d := 1 - a 0 (branch2E 0 0) * z * Z1 with hd
  have hdpos : 0 < d := by
    rw [hd, hZ1, sub_pos, mul_div_assoc', div_lt_one hcpos]
    nlinarith
  set Z0 := a 0 (branch2E 0 1) * z / d with hZ0
  have hZ0pos : 0 < Z0 := div_pos (mul_pos hA2 hz) hdpos
  have hrow1 : a 1 (branch2E 1 0) * z * Z1 + a 1 (branch2E 1 1) * z = Z1 := by
    rw [hZ1]
    field_simp
    rw [hc]
    ring
  have hrow0 : a 0 (branch2E 0 0) * z * (Z0 * Z1) + a 0 (branch2E 0 1) * z = Z0 := by
    rw [hZ0]
    field_simp
    rw [hd]
    ring
  refine ⟨![Z0, Z1], Fin.forall_fin_two.2 ⟨hZ0pos.le, hZ1pos.le⟩,
    Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · rw [branch2_tiltOp_zero]
    exact hrow0.le
  · rw [branch2_tiltOp_one]
    exact hrow1.le

/-- **The pressure of `branch2` between two points.** At strictly positive rows `Q` and an
order `β ≥ 0`, write `A₁ = Q(A → ⟨A⟩⟨B⟩)^β`, `B₁ = Q(B → ⟨B⟩)^β`, `B₂ = Q(B → ε)^β`. A point
`z₀ > 0` with `A₁B₂z₀² + B₁z₀ < 1` and a point `z₁ > 0` with `A₁B₂z₁² + B₁z₁ ≥ 1` enclose the real
pressure from `A`: `−log z₁ ≤ 𝒫(β) ≤ −log z₀`. -/
theorem realPressure_mem {Q : branch2.ProdFun} (hQ : ∀ R p, 0 < Q R p) {β : ℝ} (hβ : 0 ≤ β)
    {z₀ z₁ : ℝ} (hz₀ : 0 < z₀)
    (h₀ : Q 0 (branch2E 0 0) ^ β * Q 1 (branch2E 1 1) ^ β * z₀ ^ 2 +
      Q 1 (branch2E 1 0) ^ β * z₀ < 1) (hz₁ : 0 < z₁)
    (h₁ : 1 ≤ Q 0 (branch2E 0 0) ^ β * Q 1 (branch2E 1 1) ^ β * z₁ ^ 2 +
      Q 1 (branch2E 1 0) ^ β * z₁) :
    -Real.log z₁ ≤ branch2.realPressure Q 0 β ∧ branch2.realPressure Q 0 β ≤ -Real.log z₀ := by
  have hQ0 : ∀ R p, 0 ≤ Q R p := fun R p => (hQ R p).le
  have ha : ∀ R (p : branch2.Production R), 0 < Q R p ^ β := fun R p => Real.rpow_pos_of_pos (hQ R
      p) β
  have ha0 : ∀ R (p : branch2.Production R), 0 ≤ Q R p ^ β := fun R p => (ha R p).le
  obtain ⟨Z, hZ0, hZ⟩ := exists_tiltOp_le (a := fun R p => Q R p ^ β) ha hz₀ h₀
  have hl := ofReal_le_exp_neg_pressure_of_postfixed hQ0 hβ hz₀ hZ0 hZ 0
  have hu : EReal.exp (-branch2.pressure Q 0 β) ≤ ENNReal.ofReal z₁ := by
    by_contra h
    rw [not_le] at h
    have hfin := sizeTransform_ne_top_of_start branch2_admissible.1
      branch2_admissible.2 (Q := fun R p => Q R p ^ β) ha hz₁
      (sizeTransform_ne_top_of_lt_exp_neg_pressure hQ0 hβ hz₁ h)
    have h2 := lt_one_of_tiltOp_le (a := fun R p => Q R p ^ β) ha hz₁
      (fun S => ENNReal.toReal_nonneg)
      (fun R => (tiltOp_toReal_sizeTransform ha0 hz₁.le hfin R).le)
    exact absurd h₁ (not_le.2 h2)
  exact EReal.neg_log_le_toReal_and_toReal_le_neg_log hz₀ hl hu

/-- The powered transfer matrix of `branch2`, entry `(A, A)`. -/
theorem branch2_poweredMatrix_zero_zero (Q : branch2.ProdFun) (β : ℝ) :
    branch2.poweredMatrix Q β 0 0 = Q 0 (branch2E 0 0) ^ β := by
  rw [poweredMatrix_apply, branch2_sum_production, branch2Mult_apply_zero_zero_zero,
    branch2Mult_apply_zero_one_zero]
  simp

/-- The powered transfer matrix of `branch2`, entry `(A, B)`. -/
theorem branch2_poweredMatrix_zero_one (Q : branch2.ProdFun) (β : ℝ) :
    branch2.poweredMatrix Q β 0 1 = Q 0 (branch2E 0 0) ^ β := by
  rw [poweredMatrix_apply, branch2_sum_production, branch2Mult_apply_zero_zero_one,
    branch2Mult_apply_zero_one_one]
  simp

/-- The powered transfer matrix of `branch2`, entry `(B, A)`: `B` never produces `A`. -/
theorem branch2_poweredMatrix_one_zero (Q : branch2.ProdFun) (β : ℝ) :
    branch2.poweredMatrix Q β 1 0 = 0 := by
  rw [poweredMatrix_apply, branch2_sum_production, branch2Mult_apply_one_zero_zero,
    branch2Mult_apply_one_one_zero]
  simp

/-- The powered transfer matrix of `branch2`, entry `(B, B)`. -/
theorem branch2_poweredMatrix_one_one (Q : branch2.ProdFun) (β : ℝ) :
    branch2.poweredMatrix Q β 1 1 = Q 1 (branch2E 1 0) ^ β := by
  rw [poweredMatrix_apply, branch2_sum_production, branch2Mult_apply_one_zero_one,
    branch2Mult_apply_one_one_one]
  simp

/-- The powered transfer matrix of `branch2` at nonnegative rows has nonnegative entries. -/
theorem branch2_poweredMatrix_nonneg {Q : branch2.ProdFun} (hQ : ∀ R p, 0 ≤ Q R p) (β : ℝ)
    (R S : Fin 2) : 0 ≤ branch2.poweredMatrix Q β R S := by
  rw [poweredMatrix_apply]
  exact Finset.sum_nonneg fun p _ =>
    mul_nonneg (Real.rpow_nonneg (hQ R p) β) (Nat.cast_nonneg _)

/-- The radius of the powered transfer matrix of `branch2` is at least `Q(A → ⟨A⟩⟨B⟩)^β` at
nonnegative rows. -/
theorem le_realRadius_branch2_poweredMatrix {Q : branch2.ProdFun} (hQ : ∀ R p, 0 ≤ Q R p)
    (β : ℝ) : Q 0 (branch2E 0 0) ^ β ≤ Matrix.realRadius (branch2.poweredMatrix Q β) := by
  have h := Matrix.le_spectralRadius_apply_diag (branch2_poweredMatrix_nonneg hQ β) 0
  rw [branch2_poweredMatrix_zero_zero] at h
  have h2 := ENNReal.toReal_mono (Matrix.spectralRadius_map_ofReal_ne_top _) h
  rwa [ENNReal.toReal_ofReal (Real.rpow_nonneg (hQ _ _) β)] at h2

/-- The radius of the powered transfer matrix of `branch2` is at most any `c` with
`Q(A → ⟨A⟩⟨B⟩)^β < c` and `Q(B → ⟨B⟩)^β ≤ c`, at strictly positive rows. -/
theorem realRadius_branch2_poweredMatrix_le {Q : branch2.ProdFun} (hQ : ∀ R p, 0 < Q R p)
    (β : ℝ) {c : ℝ} (hA : Q 0 (branch2E 0 0) ^ β < c) (hB : Q 1 (branch2E 1 0) ^ β ≤ c) :
    Matrix.realRadius (branch2.poweredMatrix Q β) ≤ c := by
  have hA1 := Real.rpow_pos_of_pos (hQ 0 (branch2E 0 0)) β
  set t := (c - Q 0 (branch2E 0 0) ^ β) / Q 0 (branch2E 0 0) ^ β with ht
  have htpos : 0 < t := div_pos (by linarith) hA1
  refine Matrix.realRadius_le_of_mulVec_le (v := ![1, t])
    (branch2_poweredMatrix_nonneg (fun R p => (hQ R p).le) β)
    (Fin.forall_fin_two.2 ⟨one_pos, htpos⟩) (hA1.le.trans hA.le) (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
    simp only [branch2_poweredMatrix_zero_zero, branch2_poweredMatrix_zero_one,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [ht]
    field_simp
    ring_nf
    rfl
  · rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
    simp only [branch2_poweredMatrix_one_zero, branch2_poweredMatrix_one_one,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith

/-- **The mean matrix of a pricing of `branch2` is reducible**: `B` never produces `A`, so no
power of the mean matrix has a positive `(B, A)` entry. -/
theorem not_isIrreducible_meanMat (P : branch2.PricedGrammar) : ¬ P.meanMat.IsIrreducible := by
  intro h
  have hM10 : P.meanMat 1 0 = 0 := by
    rw [PricedGrammar.meanMat_eq, meanMat_apply, branch2_sum_production,
      branch2Mult_apply_one_zero_zero, branch2Mult_apply_one_one_zero]
    simp
  have hpow : ∀ k : ℕ, (P.meanMat ^ k) 1 0 = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, ih, hM10]
      simp
  obtain ⟨k, -, hk⟩ := (Matrix.isIrreducible_iff_exists_pow_pos h.nonneg).1 h 1 0
  rw [hpow k] at hk
  exact lt_irrefl 0 hk

/-- The production charge of `A → ⟨A⟩⟨B⟩` at a charge `γ` and a state `x`. -/
theorem branch2_prodCharge_zero_zero (γ : branch2.ProdFun) (x : Fin 2 → ℝ) :
    branch2.prodCharge γ x (branch2E 0 0) = γ 0 (branch2E 0 0) + x 0 + x 1 := by
  rw [prodCharge, Fin.sum_univ_two, branch2Mult_apply_zero_zero_zero,
    branch2Mult_apply_zero_zero_one]
  push_cast
  ring

/-- The production charge of `A → ε` is its charge. -/
theorem branch2_prodCharge_zero_one (γ : branch2.ProdFun) (x : Fin 2 → ℝ) :
    branch2.prodCharge γ x (branch2E 0 1) = γ 0 (branch2E 0 1) := by
  rw [prodCharge, Fin.sum_univ_two, branch2Mult_apply_zero_one_zero,
    branch2Mult_apply_zero_one_one]
  push_cast
  ring

/-- The production charge of `B → ⟨B⟩` at a charge `γ` and a state `x`. -/
theorem branch2_prodCharge_one_zero (γ : branch2.ProdFun) (x : Fin 2 → ℝ) :
    branch2.prodCharge γ x (branch2E 1 0) = γ 1 (branch2E 1 0) + x 1 := by
  rw [prodCharge, Fin.sum_univ_two, branch2Mult_apply_one_zero_zero,
    branch2Mult_apply_one_zero_one]
  push_cast
  ring

/-- The production charge of `B → ε` is its charge. -/
theorem branch2_prodCharge_one_one (γ : branch2.ProdFun) (x : Fin 2 → ℝ) :
    branch2.prodCharge γ x (branch2E 1 1) = γ 1 (branch2E 1 1) := by
  rw [prodCharge, Fin.sum_univ_two, branch2Mult_apply_one_one_zero,
    branch2Mult_apply_one_one_one]
  push_cast
  ring

/-- **The witness pricing of `branch2`**: the unit charge, the share vector
`(128/65, 2/65; 3/2, 1/2)` and its solved charges `Γ̄ = (13, 2)`. -/
noncomputable def witnessPricing : branch2.PricedGrammar where
  charge := branch2.unitCharge
  shares := fun R p => (![![128 / 65, 2 / 65], ![3 / 2, 1 / 2]] : Fin 2 → Fin 2 → ℝ) R p
  solvedCharge := ![13, 2]
  charge_pos := fun _ _ => one_pos
  isShareVector := by
    refine ⟨fun R p => ?_, fun R => ?_⟩
    · fin_cases R <;> fin_cases p <;> simp
    · rw [branch2_sum_production, branch2_n]
      fin_cases R <;> simp [branch2E] <;> norm_num
  isFixedPoint := by
    refine ⟨Fin.forall_fin_two.2 ⟨by norm_num, by norm_num⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · rw [chargedPhiAtShares, branch2_sum_production,
        branch2_prodCharge_zero_zero, branch2_prodCharge_zero_one, branch2_n]
      simp [branch2E, unitCharge]
      norm_num
    · rw [chargedPhiAtShares, branch2_sum_production,
        branch2_prodCharge_one_zero, branch2_prodCharge_one_one, branch2_n]
      simp [branch2E, unitCharge]
      norm_num

/-- The witness pricing of `branch2` draws `A → ⟨A⟩⟨B⟩` with probability `4/5`. -/
theorem witnessPricing_output_zero_zero : witnessPricing.output 0 (branch2E 0 0) = 4 / 5 := by
  rw [PricedGrammar.output_eq, pricingOutput_apply, branch2_prodCharge_zero_zero, branch2_n]
  simp [witnessPricing, branch2E, unitCharge]
  norm_num

/-- The witness pricing of `branch2` draws `A → ε` with probability `1/5`. -/
theorem witnessPricing_output_zero_one : witnessPricing.output 0 (branch2E 0 1) = 1 / 5 := by
  rw [PricedGrammar.output_eq, pricingOutput_apply, branch2_prodCharge_zero_one, branch2_n]
  simp [witnessPricing, branch2E, unitCharge]
  norm_num

/-- The witness pricing of `branch2` draws both productions of `B` with probability `1/2`. -/
theorem witnessPricing_output_one (p : branch2.Production 1) : witnessPricing.output 1 p = 1 / 2
    := by
  fin_cases p
  · change witnessPricing.output 1 (branch2E 1 0) = 1 / 2
    rw [PricedGrammar.output_eq, pricingOutput_apply, branch2_prodCharge_one_zero, branch2_n]
    simp [witnessPricing, branch2E, unitCharge]
    norm_num
  · change witnessPricing.output 1 (branch2E 1 1) = 1 / 2
    rw [PricedGrammar.output_eq, pricingOutput_apply, branch2_prodCharge_one_one, branch2_n]
    simp [witnessPricing, branch2E, unitCharge]

/-- At order one the witness pricing of `branch2` has a positive gap. -/
theorem witnessPricing_gap_one_pos :
    0 < witnessPricing.realPressure 0 1 -
      Real.log (Matrix.realRadius (witnessPricing.poweredMatrix 1)) := by
  have hQ : ∀ R p, 0 < witnessPricing.output R p :=
    witnessPricing.output_pos
  have hQ0 : ∀ R p, 0 ≤ witnessPricing.output R p := fun R p => (hQ R p).le
  obtain ⟨h1, -⟩ := realPressure_mem hQ zero_le_one (z₀ := 1) (z₁ := 27 / 25) one_pos
    (by simp only [Real.rpow_one, witnessPricing_output_zero_zero, witnessPricing_output_one]
        norm_num) (by norm_num)
    (by simp only [Real.rpow_one, witnessPricing_output_zero_zero, witnessPricing_output_one]
        norm_num)
  have hle := realRadius_branch2_poweredMatrix_le hQ 1 (c := 81 / 100)
    (by simp only [Real.rpow_one, witnessPricing_output_zero_zero]; norm_num)
    (by simp only [Real.rpow_one, witnessPricing_output_one]; norm_num)
  have hge := le_realRadius_branch2_poweredMatrix hQ0 1
  rw [Real.rpow_one, witnessPricing_output_zero_zero] at hge
  rw [PricedGrammar.poweredMatrix_eq, PricedGrammar.realPressure_eq]
  have hlog := Real.log_le_log (by linarith) hle
  have hneg : Real.log (27 / 25) + Real.log (81 / 100) < 0 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    exact Real.log_neg (by norm_num) (by norm_num)
  linarith

/-- At order two the witness pricing of `branch2` has a negative gap. -/
theorem witnessPricing_gap_two_neg :
    witnessPricing.realPressure 0 2 -
      Real.log (Matrix.realRadius (witnessPricing.poweredMatrix 2)) < 0 := by
  have hQ : ∀ R p, 0 < witnessPricing.output R p :=
    witnessPricing.output_pos
  have hQ0 : ∀ R p, 0 ≤ witnessPricing.output R p := fun R p => (hQ R p).le
  obtain ⟨-, h2⟩ := realPressure_mem hQ zero_le_two (z₀ := 183 / 100) (z₁ := 2) (by norm_num)
    (by simp only [Real.rpow_two, witnessPricing_output_zero_zero, witnessPricing_output_one]
        norm_num) two_pos
    (by simp only [Real.rpow_two, witnessPricing_output_zero_zero, witnessPricing_output_one]
        norm_num)
  have hge := le_realRadius_branch2_poweredMatrix hQ0 2
  rw [Real.rpow_two, witnessPricing_output_zero_zero] at hge
  rw [PricedGrammar.poweredMatrix_eq, PricedGrammar.realPressure_eq]
  have hlog := Real.log_le_log (by norm_num) hge
  have hpos : 0 < Real.log (183 / 100) + Real.log ((4 / 5) ^ 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    exact Real.log_pos (by norm_num)
  linarith

/-- **At the unit charge and equal shares on `branch2`, `B → ⟨B⟩` is drawn at least as often as
`A → ⟨A⟩⟨B⟩`.** The fixed-point equations give `Γ̄(B)² = 2` and `Γ̄(A) ≤ 2`, so
`Γ̄(A) ≤ Γ̄(B) + Γ̄(B)²`. -/
theorem output_zero_zero_le_output_one_zero (P : branch2.PricedGrammar)
    (hc : P.charge = branch2.unitCharge) (hs : P.shares = branch2.equalShares) :
    P.output 0 (branch2E 0 0) ≤ P.output 1 (branch2E 1 0) := by
  have h0 := P.chargedPhiAtShares_solvedCharge 0
  have h1 := P.chargedPhiAtShares_solvedCharge 1
  have hW0 := P.solvedCharge_nonneg 0
  have hW1 := P.solvedCharge_nonneg 1
  rw [hc, hs, chargedPhiAtShares, branch2_sum_production,
    branch2_prodCharge_zero_zero, branch2_prodCharge_zero_one, branch2_n] at h0
  rw [hc, hs, chargedPhiAtShares, branch2_sum_production,
    branch2_prodCharge_one_zero, branch2_prodCharge_one_one, branch2_n] at h1
  simp only [equalShares, unitCharge, one_mul, inv_one, Nat.cast_ofNat] at h0 h1
  rw [PricedGrammar.output_eq, pricingOutput_apply, pricingOutput_apply,
    branch2_prodCharge_zero_zero, branch2_prodCharge_one_zero, branch2_n, branch2_n, hc, hs]
  simp only [equalShares, unitCharge, one_mul, Nat.cast_ofNat]
  have ha : (0 : ℝ) < 1 + P.solvedCharge 0 + P.solvedCharge 1 := by linarith
  have hb : (0 : ℝ) < 1 + P.solvedCharge 1 := by linarith
  rw [div_eq_iff (by positivity)] at h0 h1
  field_simp at h0 h1
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- **At the unit charge and equal shares on `branch2` the gap `𝒫(β) − ln ρ(M_β)` between the
pressure from `A` and the logarithm of the powered transfer radius is positive at every order
`β ≥ 0`.** Write `A₁`, `B₁`, `B₂` for the output at `A → ⟨A⟩⟨B⟩`, `B → ⟨B⟩`, `B → ε`, each to the
power `β`. The census radius `z*` solves `A₁B₂z² + B₁z = 1`, so `B₁z* < 1`, and `A₁ ≤ B₁` bounds the
transfer radius by any `c` between `B₁` and `1/z*`. -/
theorem gap_pos_of_equalShares (P : branch2.PricedGrammar) (hc : P.charge = branch2.unitCharge)
    (hs : P.shares = branch2.equalShares) {β : ℝ} (hβ : 0 ≤ β) :
    0 < P.realPressure 0 β - Real.log (Matrix.realRadius (P.poweredMatrix β)) := by
  have hQ : ∀ R p, 0 < P.output R p := P.output_pos
  have hQ0 : ∀ R p, 0 ≤ P.output R p := fun R p => (hQ R p).le
  set A₁ := P.output 0 (branch2E 0 0) ^ β with hA₁
  set B₁ := P.output 1 (branch2E 1 0) ^ β with hB₁
  set B₂ := P.output 1 (branch2E 1 1) ^ β with hB₂
  have hA₁p : 0 < A₁ := Real.rpow_pos_of_pos (hQ _ _) β
  have hB₁p : 0 < B₁ := Real.rpow_pos_of_pos (hQ _ _) β
  have hB₂p : 0 < B₂ := Real.rpow_pos_of_pos (hQ _ _) β
  have hAB : A₁ ≤ B₁ :=
    Real.rpow_le_rpow (hQ0 _ _) (output_zero_zero_le_output_one_zero P hc hs) hβ
  set S := Real.sqrt (B₁ ^ 2 + 4 * A₁ * B₂) with hS
  have hS2 : S ^ 2 = B₁ ^ 2 + 4 * A₁ * B₂ := Real.sq_sqrt (by positivity)
  have hSB : B₁ < S := by
    rw [hS]
    exact Real.lt_sqrt_of_sq_lt (by nlinarith [mul_pos hA₁p hB₂p])
  set zs := 2 / (B₁ + S) with hzs
  have hzs0 : 0 < zs := div_pos two_pos (by linarith)
  have hroot : A₁ * B₂ * zs ^ 2 + B₁ * zs = 1 := by
    have hne : B₁ + S ≠ 0 := by linarith
    rw [hzs]
    field_simp
    linear_combination (-1 : ℝ) * hS2
  have hBz : B₁ * zs < 1 := by nlinarith [mul_pos (mul_pos hA₁p hB₂p) (pow_pos hzs0 2)]
  obtain ⟨hlow, -⟩ := realPressure_mem hQ hβ (z₀ := zs / 2) (z₁ := zs) (by positivity)
    (by nlinarith [mul_pos (mul_pos hA₁p hB₂p) (pow_pos hzs0 2)]) hzs0 hroot.ge
  set c := (B₁ + 1 / zs) / 2 with hcdef
  have hinv : B₁ < 1 / zs := by rw [lt_div_iff₀ hzs0]; exact hBz
  have hle := realRadius_branch2_poweredMatrix_le hQ β (c := c) (by linarith) (by linarith)
  have hge := le_realRadius_branch2_poweredMatrix hQ0 β
  have hlog := Real.log_le_log (hA₁p.trans_le hge) hle
  have hzc : zs * c < 1 := by
    rw [hcdef]
    field_simp
    nlinarith
  have hneg : Real.log zs + Real.log c < 0 := by
    rw [← Real.log_mul hzs0.ne' (by positivity)]
    exact Real.log_neg (by positivity) hzc
  rw [PricedGrammar.poweredMatrix_eq, PricedGrammar.realPressure_eq]
  linarith

/-- **The gap `𝒫(β) − ln ρ(M_β)` takes both signs on a branching reducible grammar.** The
grammar `A → ⟨A⟩⟨B⟩ | ε`, `B → ⟨B⟩ | ε` is admissible at `A` under the unit charge, has a production
with two references, and at the unit charge carries a pricing whose output is
`(4/5, 1/5; 1/2, 1/2)`; its mean matrix is reducible, its gap is positive at order one and negative
at order two. At the unit charge and equal shares a pricing exists, and every such pricing has a
positive gap at every order `β ≥ 0`. -/
theorem census_gap_both_signs :
    CensusGapPositive.branch2.IsAdmissibleGrammar 0 CensusGapPositive.branch2.unitCharge ∧
    (∃ (R : Fin 2) (p : CensusGapPositive.branch2.Production R),
      2 ≤ ∑ S : Fin 2, CensusGapPositive.branch2.mult R p S) ∧
    (∃ P : CensusGapPositive.branch2.PricedGrammar,
      P.charge = CensusGapPositive.branch2.unitCharge ∧
      P.output 0 (CensusGapPositive.branch2E 0 0) = 4 / 5 ∧
      P.output 0 (CensusGapPositive.branch2E 0 1) = 1 / 5 ∧
      (∀ p : CensusGapPositive.branch2.Production 1, P.output 1 p = 1 / 2) ∧
      ¬ P.meanMat.IsIrreducible ∧
      0 < P.realPressure 0 1 - Real.log (Matrix.realRadius (P.poweredMatrix 1)) ∧
      P.realPressure 0 2 - Real.log (Matrix.realRadius (P.poweredMatrix 2)) < 0) ∧
    (∃ P : CensusGapPositive.branch2.PricedGrammar,
      P.charge = CensusGapPositive.branch2.unitCharge ∧
      P.shares = CensusGapPositive.branch2.equalShares) ∧
    ∀ P : CensusGapPositive.branch2.PricedGrammar,
      P.charge = CensusGapPositive.branch2.unitCharge →
      P.shares = CensusGapPositive.branch2.equalShares →
      ∀ β : ℝ, 0 ≤ β →
        0 < P.realPressure 0 β - Real.log (Matrix.realRadius (P.poweredMatrix β)) := by
  obtain ⟨Γ, hΓ⟩ := ChargedSolveDynamics.exists_isNonnegFixedPoint (G := branch2)
    (γ := branch2.unitCharge) (m := branch2.equalShares) (fun _ _ => one_pos)
    isShareVector_equalShares.1 branch2_admissible.1
  refine ⟨branch2_isAdmissibleGrammar, ⟨0, branch2E 0 0, by decide⟩,
    ⟨witnessPricing, rfl, witnessPricing_output_zero_zero, witnessPricing_output_zero_one,
      witnessPricing_output_one, not_isIrreducible_meanMat _, witnessPricing_gap_one_pos,
      witnessPricing_gap_two_neg⟩,
    ⟨⟨branch2.unitCharge, branch2.equalShares, Γ, fun _ _ => one_pos,
      isShareVector_equalShares, hΓ⟩, rfl, rfl⟩,
    fun P hc hs β hβ => gap_pos_of_equalShares P hc hs hβ⟩

end CensusGapSigns

end PricedGrammars
