/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.CensusPressure
public import PricedGrammars.Witness.Branch2GrammarWitness
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import PricedGrammars.Witness.CensusGapBothSignsWitness
import PricedGrammars.Witness.CensusGapValuesWitness

/-!
# The census gap at equal shares in closed form

On `CensusGapPositive.branch2`, `A → ⟨A⟩⟨B⟩ | ε`, `B → ⟨B⟩ | ε`, at the unit charge and equal
shares, the solved charges are `Γ̄(B) = √2` and `Γ̄(A) = (√(10 + 8√2) − √2)/2`. There the
self-reference of `B` is the more probable one, so the radius of the powered matrix is
`Q(B → ⟨B⟩)^β`, and the gap between the pressure and the logarithm of that radius is
`log((1 + √(1 + 4c^β))/2)` with `c = (4 + 3√2)(4 + √2 − √(10 + 8√2))/4`, at every order `β ≥ 0`. It
is at least `0.62` at order one.

## Main results

* `CensusGapSigns.solvedCharge_of_equalShares`, `CensusGapSigns.output_of_equalShares` — the solved
  charges and the output.
* `CensusGapSigns.gap_eq_of_output_le` — the gap in closed form, at every order `β ≥ 0` and every
  table of strictly positive rows with `Q(A → ⟨A⟩⟨B⟩) ≤ Q(B → ⟨B⟩)`.
* `CensusGapSigns.gap_eq_of_equalShares` — the gap at the unit charge and equal shares, at every
  order `β ≥ 0`.
* `CensusGapSigns.le_gap_one_of_equalShares` — it is at least `0.62` at order one.

## Modeling decisions

* The pressure is read in `ℝ` (`Skeleton.realPressure`); a cyclic component is reachable, so it is
  the value of the extended pressure.
* The statements hold at every `Skeleton.PricedGrammar` with these charges and shares; that one
  exists is a clause of `CensusGapSigns.census_gap_both_signs`.

## Scope

One skeleton and orders `β ≥ 0`. Rows with `Q(B → ⟨B⟩) < Q(A → ⟨A⟩⟨B⟩)` are not treated here;
one such output is in `CensusGapSigns.census_gap_values`.

## Tags

witness, pressure, powered matrix, census, equal shares
-/

@[expose] public section

namespace PricedGrammars

namespace CensusGapSigns

open Skeleton BranchingGap CensusGapPositive

/-- **The solved charges of `branch2` at the unit charge and equal shares**: `Γ̄(B) = √2` and
`Γ̄(A) = (√(10 + 8√2) − √2)/2`. -/
theorem solvedCharge_of_equalShares (P : branch2.PricedGrammar) (hc : P.charge = branch2.unitCharge)
    (hs : P.shares = branch2.equalShares) :
    P.solvedCharge 0 = (√(10 + 8 * √2) - √2) / 2 ∧ P.solvedCharge 1 = √2 := by
  have h0 := P.chargedPhiAtShares_solvedCharge 0
  have h1 := P.chargedPhiAtShares_solvedCharge 1
  have hW0 := P.solvedCharge_pos 0
  have hW1 := P.solvedCharge_pos 1
  rw [hc, hs, chargedPhiAtShares, branch2_sum_production,
    branch2_prodCharge_zero_zero, branch2_prodCharge_zero_one, branch2_n] at h0
  rw [hc, hs, chargedPhiAtShares, branch2_sum_production,
    branch2_prodCharge_one_zero, branch2_prodCharge_one_one, branch2_n] at h1
  simp only [equalShares, unitCharge, one_mul, inv_one, Nat.cast_ofNat] at h0 h1
  rw [div_eq_iff (by positivity)] at h0 h1
  field_simp at h0 h1
  have hB : P.solvedCharge 1 = √2 := by
    rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq two_pos.le hW1.le]
    linarith
  refine ⟨?_, hB⟩
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hroot : √(10 + 8 * √2) = 2 * P.solvedCharge 0 + √2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    rw [hB] at h0
    linear_combination 4 * h0 - h2
  rw [hroot]
  ring

/-- **The output at the unit charge and equal shares**: `P(A → ⟨A⟩⟨B⟩) = (4 + √2 − √(10 + 8√2))/4`,
`P(B → ⟨B⟩) = 1 − √2/2` and `P(B → ε) = √2/2`. -/
theorem output_of_equalShares (P : branch2.PricedGrammar) (hc : P.charge = branch2.unitCharge)
    (hs : P.shares = branch2.equalShares) :
    P.output 0 (branch2E 0 0) = (4 + √2 - √(10 + 8 * √2)) / 4 ∧
    P.output 1 (branch2E 1 0) = 1 - √2 / 2 ∧ P.output 1 (branch2E 1 1) = √2 / 2 := by
  obtain ⟨hA, hB⟩ := solvedCharge_of_equalShares P hc hs
  have e0 : P.output 0 (branch2E 0 1) = P.solvedCharge 0 / 2 := by
    rw [PricedGrammar.output_eq, pricingOutput_apply, branch2_prodCharge_zero_one, branch2_n, hc,
      hs]
    simp [equalShares, unitCharge]
  have e1 : P.output 1 (branch2E 1 1) = P.solvedCharge 1 / 2 := by
    rw [PricedGrammar.output_eq, pricingOutput_apply, branch2_prodCharge_one_one, branch2_n, hc, hs]
    simp [equalShares, unitCharge]
  have s0 := P.output_isProperLaw.2 0
  have s1 := P.output_isProperLaw.2 1
  rw [branch2_sum_production] at s0 s1
  rw [hA] at e0
  rw [hB] at e1
  exact ⟨by linarith, by linarith, e1⟩

/-- **The gap in closed form** where `Q(A → ⟨A⟩⟨B⟩) ≤ Q(B → ⟨B⟩)`: at strictly positive rows and
`β ≥ 0`, `𝒫(β) − log ρ(M_β) = log((1 + √(1 + 4c^β))/2)` with
`c = Q(A → ⟨A⟩⟨B⟩)·Q(B → ε)/Q(B → ⟨B⟩)²`. -/
theorem gap_eq_of_output_le {Q : branch2.ProdFun} (hQ : ∀ R p, 0 < Q R p)
    (hle : Q 0 (branch2E 0 0) ≤ Q 1 (branch2E 1 0)) {β : ℝ} (hβ : 0 ≤ β) :
    branch2.realPressure Q 0 β - Real.log (Matrix.realRadius (branch2.poweredMatrix Q β)) =
      Real.log ((1 + √(1 + 4 * (Q 0 (branch2E 0 0) * Q 1 (branch2E 1 1) /
        Q 1 (branch2E 1 0) ^ 2) ^ β)) / 2) := by
  have hQ0 : ∀ R p, 0 ≤ Q R p := fun R p => (hQ R p).le
  have ha := Real.rpow_pos_of_pos (hQ 0 (branch2E 0 0)) β
  have hb := Real.rpow_pos_of_pos (hQ 1 (branch2E 1 0)) β
  have he := Real.rpow_pos_of_pos (hQ 1 (branch2E 1 1)) β
  have hab := Real.rpow_le_rpow (hQ0 _ _) hle hβ
  have hrad : Matrix.realRadius (branch2.poweredMatrix Q β) = Q 1 (branch2E 1 0) ^ β := by
    refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun c hc =>
      realRadius_branch2_poweredMatrix_le hQ β (hab.trans_lt hc) hc.le) ?_
    have h := Matrix.le_spectralRadius_apply_diag (branch2_poweredMatrix_nonneg hQ0 β) 1
    rw [branch2_poweredMatrix_one_one] at h
    have h2 := ENNReal.toReal_mono (Matrix.spectralRadius_map_ofReal_ne_top _) h
    rwa [ENNReal.toReal_ofReal hb.le] at h2
  have hcβ : (Q 0 (branch2E 0 0) * Q 1 (branch2E 1 1) / Q 1 (branch2E 1 0) ^ 2) ^ β =
      Q 0 (branch2E 0 0) ^ β * Q 1 (branch2E 1 1) ^ β / (Q 1 (branch2E 1 0) ^ β) ^ 2 := by
    rw [Real.div_rpow (mul_nonneg (hQ0 _ _) (hQ0 _ _)) (sq_nonneg _),
      Real.mul_rpow (hQ0 _ _) (hQ0 _ _), ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul (hQ0 _ _), ← Real.rpow_mul (hQ0 _ _), mul_comm β]
  rw [hcβ, hrad]
  set a := Q 0 (branch2E 0 0) ^ β
  set b := Q 1 (branch2E 1 0) ^ β
  set e := Q 1 (branch2E 1 1) ^ β
  set r := √(1 + 4 * (a * e / b ^ 2)) with hr
  have hr2 : r * r = 1 + 4 * (a * e / b ^ 2) := Real.mul_self_sqrt (by positivity)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hae : 4 * (a * e) = (r * r - 1) * b ^ 2 := by
    rw [hr2]
    field_simp
    ring
  rw [realPressure_eq_neg_log hQ hβ (z := 2 / (b * (1 + r))) (by positivity) (by
    change a * e * (2 / (b * (1 + r))) ^ 2 + b * (2 / (b * (1 + r))) = 1
    have h1 : 1 + r ≠ 0 := by positivity
    field_simp
    linear_combination hae), ← Real.log_inv, ← Real.log_div (by positivity) hb.ne']
  congr 1
  field_simp

/-- **The gap of `branch2` between the pressure from `A` and the logarithm of the powered transfer
radius, at the unit charge and equal shares**: at every order `β ≥ 0` it is
`log((1 + √(1 + 4c^β))/2)` with `c = (4 + 3√2)(4 + √2 − √(10 + 8√2))/4`. -/
theorem gap_eq_of_equalShares (P : branch2.PricedGrammar) (hc : P.charge = branch2.unitCharge)
    (hs : P.shares = branch2.equalShares) {β : ℝ} (hβ : 0 ≤ β) :
    P.realPressure 0 β - Real.log (Matrix.realRadius (P.poweredMatrix β)) =
      Real.log ((1 + √(1 + 4 * ((4 + 3 * √2) * (4 + √2 - √(10 + 8 * √2)) / 4) ^ β)) / 2) := by
  have h := gap_eq_of_output_le P.output_pos (output_zero_zero_le_output_one_zero P hc hs) hβ
  obtain ⟨hA, hB, hE⟩ := output_of_equalShares P hc hs
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : (1 - √2 / 2) ^ 2 ≠ 0 := by
    rw [← hB]
    exact (pow_pos (P.output_pos 1 _) 2).ne'
  rw [hA, hB, hE, show (4 + √2 - √(10 + 8 * √2)) / 4 * (√2 / 2) / (1 - √2 / 2) ^ 2 =
      (4 + 3 * √2) * (4 + √2 - √(10 + 8 * √2)) / 4 by
    rw [div_eq_iff hne]
    linear_combination (4 + √2 - √(10 + 8 * √2)) / 4 * (2 - 3 / 4 * √2) * h2] at h
  exact h

/-- **At order one the gap of `branch2` between the pressure from `A` and the logarithm of the
powered transfer radius at the unit charge and equal shares is at least `0.62`.** -/
theorem le_gap_one_of_equalShares (P : branch2.PricedGrammar) (hc : P.charge = branch2.unitCharge)
    (hs : P.shares = branch2.equalShares) :
    0.62 ≤ P.realPressure 0 1 - Real.log (Matrix.realRadius (P.poweredMatrix 1)) := by
  rw [gap_eq_of_equalShares P hc hs zero_le_one, Real.rpow_one]
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hl : (1.4142 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hu : √2 ≤ 1.4143 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hx : √(10 + 8 * √2) ≤ 4.6168 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  have hc1 : (1.6 : ℝ) ≤ (4 + 3 * √2) * (4 + √2 - √(10 + 8 * √2)) / 4 := by nlinarith
  have hr : (2.72 : ℝ) ≤ √(1 + 4 * ((4 + 3 * √2) * (4 + √2 - √(10 + 8 * √2)) / 4)) :=
    Real.le_sqrt_of_sq_le (by linarith)
  rw [Real.le_log_iff_exp_le (by positivity)]
  refine le_trans ?_ (show (1.86 : ℝ) ≤ _ by linarith)
  refine le_of_pow_le_pow_left₀ (n := 50) (by norm_num) (by norm_num) ?_
  calc Real.exp 0.62 ^ 50 = Real.exp 1 ^ 31 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
    _ ≤ 2.7182818286 ^ 31 := by gcongr; exact Real.exp_one_lt_d9.le
    _ ≤ 1.86 ^ 50 := by norm_num

end CensusGapSigns

end PricedGrammars
