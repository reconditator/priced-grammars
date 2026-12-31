/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Collision.InferenceLawWitness
public import PricedGrammars.Pricing.GeometricMixture
public import PricedGrammars.StructureChange.SharePolicy
import PricedGrammars.DerivationLaw.Collision.SelfLoopPoweredSumsWitness
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.GeometricMixtureRows

/-!
# A witness: the rows of the geometric mixture are not the row-wise geometric mean

On the one-rule cyclic component `S → ⟨S⟩ | a` (`RigidSelfLoopWitness.skeleton`, stay `true`, exit
`false`) with the stay-exit laws `(p, 1 − p)` and `(q, 1 − q)` (`StayExitInference.law`),
`0 < p, q < 1`, the two-law powered sum, the rows of the geometric mixture and the row-wise
normalised mixture weights have closed forms, and at `p = 1/5`, `q = 4/5`, `α = 1/2` the rows give
the stay `2/5` while the row-wise normalisation gives `1/2`.

## Main results

* `RigidSelfLoopWitness.geometricMixture_law_closedForm` — at `α ∈ [0, 1]`:
  `Z^{(α)} = (1−p)^α(1−q)^{1−α}/(1 − p^α q^{1−α})`, `Q_α(stay) = p^α q^{1−α}`, and the row-wise
  normalised weight of the stay is `p^α q^{1−α}/(p^α q^{1−α} + (1−p)^α(1−q)^{1−α})`.
* `RigidSelfLoopWitness.lawShares_unitCharge_law_two_fifths` — the law `(2/5, 3/5)` has the shares
  `(32/25, 18/25)` at the unit charge.
* `RigidSelfLoopWitness.geometricMixture_selfLoop_witness` — both laws are priced-grammar outputs at
  every positive charge; the closed forms; and at `p = 1/5`, `q = 4/5`, `α = 1/2`: `Z_{1/2} = 2/3`,
  `Q_{1/2}(stay) = 2/5 ≠ 1/2`, and the shares of `Q_{1/2}` at the unit charge are
  `(32/25, 18/25)`.
* `RigidSelfLoopWitness.rpow_half_mul_rpow_one_sub_half`, `RigidSelfLoopWitness.law_weight_lt_one` —
  the arithmetic used: `a^{1/2} b^{1−1/2} = √(ab)`, and `p^α q^{1−α} < 1`.

## Modeling decisions

* The skeleton and the laws are the `RigidSelfLoopWitness.skeleton` and
  `StayExitInference.law`; the row-wise normalised geometric mean is written out as the mixture
  weight of a production divided by the sum of the mixture weights over its row. It is named only
  to be compared with the rows of the geometric mixture; it is not a pricing operation.
* The two-law powered sum is stated in `[0, ∞]`, as `ENNReal.ofReal` of the closed form.

## Scope

A witness grammar: one skeleton with two specific families of laws; the numerical clauses are
at `p = 1/5`, `q = 4/5`, `α = 1/2` only. It shows that the rows of the geometric mixture differ from
the row-wise normalised geometric mean in general, not how far apart they are elsewhere.

## Tags

geometric mixture, witness, one-rule cyclic component, share vector
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace PricedGrammars

namespace RigidSelfLoopWitness

open Skeleton StayExitInference

/-- At a power one half, `a^{1/2}·b^{1 − 1/2} = √(a·b)` for nonnegative `a`, `b`. -/
theorem rpow_half_mul_rpow_one_sub_half {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ (1 / 2 : ℝ) * b ^ (1 - 1 / 2 : ℝ) = Real.sqrt (a * b) := by
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← Real.mul_rpow ha hb, Real.sqrt_eq_rpow]

/-- The stay weight of the mixture of two stay-exit laws is below one:
`p^α q^{1−α} < 1` at `0 < p, q < 1` and `α ∈ [0, 1]`. -/
theorem law_weight_lt_one {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) : p ^ α * q ^ (1 - α) < 1 := by
  have h := Real.geom_mean_le_arith_mean2_weighted hα.1 (sub_nonneg.2 hα.2) hp0.le hq0.le
    (by ring : α + (1 - α) = 1)
  refine h.trans_lt ?_
  obtain ⟨h0, h1⟩ := hα
  rcases h0.eq_or_lt with rfl | h0
  · linarith
  · nlinarith [mul_pos h0 (sub_pos.2 hp1), mul_nonneg (sub_nonneg.2 h1) (sub_pos.2 hq1).le]

/-- **The geometric mixture of two stay-exit laws on the one-rule cyclic component**, in closed
form: at `0 < p, q < 1` and `α ∈ [0, 1]`, `Z^{(α)} = (1−p)^α(1−q)^{1−α}/(1 − p^α q^{1−α})`, the
mixture rows give the stay `p^α q^{1−α}`, and the row-wise normalised mixture weights give the stay
`p^α q^{1−α}/(p^α q^{1−α} + (1−p)^α(1−q)^{1−α})`. -/
theorem geometricMixture_law_closedForm {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q)
    (hq1 : q < 1) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    skeleton.twoLawPoweredSum (law p) (law q) α () =
        ENNReal.ofReal ((1 - p) ^ α * (1 - q) ^ (1 - α) / (1 - p ^ α * q ^ (1 - α))) ∧
      skeleton.geometricMixtureRows (law p) (law q) α () true = p ^ α * q ^ (1 - α) ∧
      skeleton.geometricMixtureWeights (law p) (law q) α () true /
          ∑ b : Bool, skeleton.geometricMixtureWeights (law p) (law q) α () b =
        p ^ α * q ^ (1 - α) / (p ^ α * q ^ (1 - α) + (1 - p) ^ α * (1 - q) ^ (1 - α)) := by
  have law_true : ∀ (r : ℝ) (R : Unit), law r R true = r := fun _ _ => rfl
  have law_false : ∀ (r : ℝ) (R : Unit), law r R false = 1 - r := fun _ _ => rfl
  have hlt := law_weight_lt_one hp0 hp1 hq0 hq1 hα
  have hZ : skeleton.twoLawPoweredSum (law p) (law q) α () =
      ENNReal.ofReal ((1 - p) ^ α * (1 - q) ^ (1 - α) / (1 - p ^ α * q ^ (1 - α))) :=
    twoLawPoweredSum_eq_geometric (law p) (law q) (fun b => law_isPositiveLaw hp0 hp1 () b)
      (fun b => law_isPositiveLaw hq0 hq1 () b) α hlt
  have hZpos : 0 < (skeleton.twoLawPoweredSum (law p) (law q) α ()).toReal := by
    rw [hZ, ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _)
      (Real.rpow_nonneg (by linarith) _)) (by linarith))]
    exact div_pos (mul_pos (Real.rpow_pos_of_pos (by linarith) _)
      (Real.rpow_pos_of_pos (by linarith) _)) (by linarith)
  have hp1' : 0 < 1 - p := by linarith
  refine ⟨hZ, ?_, ?_⟩
  · rw [geometricMixtureRows_apply, geometricMixtureWeights_apply, law_true, law_true,
      if_pos hp0, Finset.univ_unique, Finset.prod_singleton, mult_true, if_pos rfl, pow_one,
      mul_div_assoc, div_self hZpos.ne', mul_one]
  · rw [Fintype.sum_bool, geometricMixtureWeights_apply, geometricMixtureWeights_apply,
      law_true, law_true, law_false, law_false, if_pos hp0, if_pos hp1']

/-- **The shares of the stay-exit law `(2/5, 3/5)` at the unit charge** are `(32/25, 18/25)`:
the law's expected charge is `Γ̄ = 5/3`, the production charges at it
are `8/3` (stay) and `1` (exit). -/
theorem lawShares_unitCharge_law_two_fifths :
    skeleton.lawShares skeleton.unitCharge (law (2 / 5)) () true = 32 / 25 ∧
      skeleton.lawShares skeleton.unitCharge (law (2 / 5)) () false = 18 / 25 := by
  have law_true : ∀ (r : ℝ) (R : Unit), law r R true = r := fun _ _ => rfl
  have law_false : ∀ (r : ℝ) (R : Unit), law r R false = 1 - r := fun _ _ => rfl
  have hsub := law_isSubcriticalLaw (q := 2 / 5) (by norm_num) (by norm_num)
  have hΓ :=
      congrFun (ChargedChartBijection.expectedCharge_eq_affine hsub skeleton.unitCharge) ()
  set Γ := skeleton.expectedCharge skeleton.unitCharge (law (2 / 5)) with hΓdef
  have hΓ' : Γ () = 5 / 3 := by
    simp only [Pi.add_apply, chargePerNode_apply, Matrix.mulVec, dotProduct, meanMatrix_apply,
      Fintype.sum_bool, Fintype.sum_unique, law_true, law_false, unitCharge] at hΓ
    norm_num at hΓ
    linarith
  rw [lawShares_eq_chartInv, chartInv_apply, chartInv_apply,
      skeleton_n, prodChargeAtExpected_apply,
    prodChargeAtExpected_apply, ← hΓdef, Finset.univ_unique, Finset.sum_singleton,
    Finset.sum_singleton, mult_true, mult_false, if_pos rfl, hΓ', law_true, law_false]
  simp only [unitCharge]
  norm_num

/-- **The rows of the geometric mixture are not the row-wise geometric mean.** On the
one-rule cyclic component with stay-exit laws `(p, 1 − p)` and `(q, 1 − q)`, `0 < p, q < 1`: both
laws are the pricing output of a priced grammar at every positive charge; at every `α ∈ [0, 1]` the
closed forms of `geometricMixture_law_closedForm` hold; and at `p = 1/5`, `q = 4/5`, `α = 1/2`:
`Z_{1/2} = 2/3`, the mixture rows give the stay `2/5`, the row-wise normalised mixture weights
give it `1/2`, and the shares of the mixture rows at the unit charge are `(32/25, 18/25)`. A
witness grammar. -/
theorem geometricMixture_selfLoop_witness (p q : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q)
    (hq1 : q < 1) :
    (∀ γ : skeleton.ProdFun, skeleton.IsPositiveCharge γ →
      (∃ P : skeleton.PricedGrammar, P.charge = γ ∧ P.output = law p) ∧
      ∃ P : skeleton.PricedGrammar, P.charge = γ ∧ P.output = law q) ∧
    (∀ α ∈ Set.Icc (0 : ℝ) 1,
      skeleton.twoLawPoweredSum (law p) (law q) α () =
          ENNReal.ofReal ((1 - p) ^ α * (1 - q) ^ (1 - α) / (1 - p ^ α * q ^ (1 - α))) ∧
        skeleton.geometricMixtureRows (law p) (law q) α () true = p ^ α * q ^ (1 - α) ∧
        skeleton.geometricMixtureWeights (law p) (law q) α () true /
            ∑ b : Bool, skeleton.geometricMixtureWeights (law p) (law q) α () b =
          p ^ α * q ^ (1 - α) / (p ^ α * q ^ (1 - α) + (1 - p) ^ α * (1 - q) ^ (1 - α))) ∧
    skeleton.twoLawPoweredSum (law (1 / 5)) (law (4 / 5)) (1 / 2) () = 2 / 3 ∧
    skeleton.geometricMixtureRows (law (1 / 5)) (law (4 / 5)) (1 / 2) () true = 2 / 5 ∧
    skeleton.geometricMixtureWeights (law (1 / 5)) (law (4 / 5)) (1 / 2) () true /
      ∑ b : Bool, skeleton.geometricMixtureWeights (law (1 / 5)) (law (4 / 5)) (1 / 2) () b
        = 1 / 2 ∧
    skeleton.geometricMixtureRows (law (1 / 5)) (law (4 / 5)) (1 / 2) () true ≠
      skeleton.geometricMixtureWeights (law (1 / 5)) (law (4 / 5)) (1 / 2) () true /
      ∑ b : Bool, skeleton.geometricMixtureWeights (law (1 / 5)) (law (4 / 5)) (1 / 2) () b ∧
    skeleton.lawShares skeleton.unitCharge
        (skeleton.geometricMixtureRows (law (1 / 5)) (law (4 / 5)) (1 / 2)) () true = 32 / 25 ∧
    skeleton.lawShares skeleton.unitCharge
        (skeleton.geometricMixtureRows (law (1 / 5)) (law (4 / 5)) (1 / 2)) () false
      = 18 / 25 := by
  have law_true : ∀ (r : ℝ) (R : Unit), law r R true = r := fun _ _ => rfl
  have law_false : ∀ (r : ℝ) (R : Unit), law r R false = 1 - r := fun _ _ => rfl
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hs : (1 / 5 : ℝ) ^ (1 / 2 : ℝ) * (4 / 5 : ℝ) ^ (1 - 1 / 2 : ℝ) = 2 / 5 := by
    rw [rpow_half_mul_rpow_one_sub_half (by norm_num) (by norm_num),
      show (1 / 5 * (4 / 5) : ℝ) = (2 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have he : (1 - 1 / 5 : ℝ) ^ (1 / 2 : ℝ) * (1 - 4 / 5 : ℝ) ^ (1 - 1 / 2 : ℝ) = 2 / 5 := by
    rw [rpow_half_mul_rpow_one_sub_half (by norm_num) (by norm_num),
      show ((1 - 1 / 5) * (1 - 4 / 5) : ℝ) = (2 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  obtain ⟨hZ, hrow, hwise⟩ :=
    geometricMixture_law_closedForm (p := 1 / 5) (q := 4 / 5) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hhalf
  rw [hs, he] at hZ hwise
  rw [hs] at hrow
  have hwise' : (2 / 5 : ℝ) / (2 / 5 + 2 / 5) = 1 / 2 := by norm_num
  rw [hwise'] at hwise
  have hrows : skeleton.geometricMixtureRows (law (1 / 5)) (law (4 / 5)) (1 / 2) = law (2 / 5) := by
    have hprop := (isProperLaw_geometricMixtureRows
      (law_isProperLaw (q := 1 / 5) (by norm_num) (by norm_num))
      (law_isSubcriticalLaw (by norm_num) (by norm_num))
      (law_isProperLaw (q := 4 / 5) (by norm_num) (by norm_num))
      (law_isSubcriticalLaw (by norm_num) (by norm_num))
      (law_isPositiveLaw (by norm_num) (by norm_num)) hhalf).2 ()
    rw [Fintype.sum_bool, hrow] at hprop
    funext R b
    cases b
    · rw [law_false]
      linarith
    · rw [law_true, hrow]
  refine ⟨fun γ hγ => ⟨exists_pricedGrammar_charge_output skeleton_productive hγ
      (law_isProperLaw hp0 hp1) (law_isPositiveLaw hp0 hp1) (law_isSubcriticalLaw hp0 hp1),
    exists_pricedGrammar_charge_output skeleton_productive hγ
      (law_isProperLaw hq0 hq1) (law_isPositiveLaw hq0 hq1) (law_isSubcriticalLaw hq0 hq1)⟩,
    fun α hα => geometricMixture_law_closedForm hp0 hp1 hq0 hq1 hα, ?_, hrow, hwise, ?_, ?_⟩
  · rw [hZ, show (2 / 5 : ℝ) / (1 - 2 / 5) = 2 / 3 by norm_num,
      ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  · rw [hrow, hwise]
    norm_num
  · rw [hrows]
    exact lawShares_unitCharge_law_two_fifths

end RigidSelfLoopWitness

end PricedGrammars
