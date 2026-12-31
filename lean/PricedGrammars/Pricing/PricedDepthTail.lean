/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.Corpus
public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
public import PricedGrammars.DerivationLaw.BranchingProcess.TreeTotalSystem
import PricedGrammars.ChargedOperator.SubcriticalCertificate
import PricedGrammars.Classical.NonnegMatrix.AffineNeumann
import PricedGrammars.DerivationLaw.Moments.PricedAccumulatedCharge
import PricedGrammars.Pricing.PricedRadiusMargin

/-!
# The depth tail of a priced grammar

A derivation drawn from a rule `R` has a node at depth `n` (the root at depth `0`) exactly when its
height exceeds `n`. This file computes the probability of that event through the tree operator and
bounds it geometrically at a rate read off the pricing. At a priced grammar `P` (pricing output of a
positive charge `γ` and a share vector), on a skeleton, with mean matrix `M`, charge per node `d`,
solved charges `Γ̄` and least charge `γ_min`: the probability of a node at depth `n` is `1 −
Y_n(R)`, where `Y_n` is the `n`-th iterate from `0` of the tree operator at the output rows, and `1
− Y_n(R) ≤ Σ_S (M^n)(R, S) ≤ (Γ̄(R)/γ_min)·(1 − min_{R′} d(R′)/Γ̄(R′))^n`.

## Main results

* `Skeleton.PricedGrammar.iterate_treeStep_output_eq_truncMass` — `Y_n` is the extinction mass
  within `n` generations, `DerivationLaw.truncMass`, of the law of the output rows. *
  `Skeleton.PricedGrammar.derivationMeasure_lt_height` — the probability of a node at depth `n`
  under a priced grammar is `1 − Y_n(R)`. *
  `Skeleton.PricedGrammar.toReal_one_sub_iterate_treeStep_le_sum_meanMat_pow` — `1 − Y_n(R) ≤ Σ_S
  (M^n)(R, S)`, read in `ℝ` through `toReal`. * `Skeleton.PricedGrammar.sum_meanMat_pow_le` — `Σ_S
  (M^n)(R, S) ≤ (Γ̄(R)/γ_min)·(1 − min_{R′} d(R′)/Γ̄(R′))^n`. * `Skeleton.PricedGrammar.depth_tail`
  — the three facts with the comparison of the two margins of `Skeleton.PricedGrammar.safe_pricing`,
  in one statement.

## Modeling decisions

* **Depth through the height.** "A node at depth `n`" is `n < DerivationLaw.height τ`; the height
  counts the nodes of a longest root-to-leaf path, so the root alone has height `1`.
* **`Y_n` is the tree operator's iterate.** `Y_n = (TreeSystem.treeStep w)^[n] 0` at
  `w = ENNReal.ofReal ∘ P.output`, in `[0, ∞]`; it equals the height-truncated mass
  `DerivationLaw.truncMass` of the law of the output rows, read from
  `TreeSystem.iterate_treeStep_productionLaw_eq_truncMass` and, for the tail,
  `DerivationLaw.toMeasure_derivPMF_lt_height`. `1 − Y_n(R)` is truncated subtraction in
  `[0, ∞]`, read in `ℝ` through `toReal` in the bound.
* **Minima and maxima** over rules are `⨅` and `⨆` in `ℝ`, as in
  `Skeleton.PricedGrammar.safe_pricing`.
* **The law is an output.** The only law read is the pricing output of the priced grammar; no row
  is formed, reweighted or normalised here.

## Scope

The bounds are upper bounds on the tail only: nothing here bounds the tail from below or shows the
geometric rate is attained.

## Tags

priced grammar, height, extinction, tree operator, geometric tail, mean matrix
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal

open MeasureTheory Matrix

namespace PricedGrammars

namespace Skeleton

namespace PricedGrammar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

omit [DecidableEq V] in
/-- The tree operator's iterate at the output rows of a priced grammar is the truncated extinction
mass of its law, on a skeleton. -/
theorem iterate_treeStep_output_eq_truncMass (P : G.PricedGrammar) (n : ℕ) :
    (TreeSystem.treeStep (G := G) (fun T p => ENNReal.ofReal (P.output T p)))^[n] 0 =
      DerivationLaw.truncMass P.law n := by
  have hw : (fun T (p : G.Production T) => ENNReal.ofReal (P.output T p)) =
      (fun R p => P.law.productionLaw R p) := by
    funext T p
    exact (Skeleton.rowsLaw_productionLaw_apply _ P.output P.output_isProperLaw T p).symm
  rw [hw]
  exact TreeSystem.iterate_treeStep_productionLaw_eq_truncMass P.law n

/-- **The probability of a node at depth `n`**: under a priced grammar on a skeleton, a derivation
from `R` has height above `n` with probability `1 − Y_n(R)`, `Y_n` the `n`-th iterate from `0` of
the tree operator at the output rows. -/
theorem derivationMeasure_lt_height (P : G.PricedGrammar) (R : V)
    (n : ℕ) :
    P.derivationMeasure R {τ | n < DerivationLaw.height τ} =
      1 - (TreeSystem.treeStep (G := G) (fun T p => ENNReal.ofReal (P.output T p)))^[n] 0 R := by
  rw [P.derivationMeasure_eq_derivPMF R,
    DerivationLaw.toMeasure_derivPMF_lt_height, P.iterate_treeStep_output_eq_truncMass n,
    DerivationLaw.truncMass_eq_massAt]

/-- **The first-moment bound on the tail**: `1 − Y_n(R) ≤ Σ_S (M^n)(R, S)` at a priced grammar on a
skeleton, the left side read in `ℝ`. Here `Y_n` is the `n`-th iterate from `0` of the tree operator
at the output rows and `M` the mean matrix of the grammar. -/
theorem toReal_one_sub_iterate_treeStep_le_sum_meanMat_pow (P : G.PricedGrammar)
    (R : V) (n : ℕ) :
    (1 - (TreeSystem.treeStep (G := G) (fun T p => ENNReal.ofReal (P.output T p)))^[n] 0 R).toReal
      ≤ ∑ S, (P.meanMat ^ n) R S := by
  rw [P.iterate_treeStep_output_eq_truncMass n]
  have hle := SubcriticalCertificate.mulVec_one_le P.law n R
  have h1 : 1 - DerivationLaw.truncMass P.law n R ≤
      ((∑ S : V, (DerivationLaw.lawMeanMatrixNN P.law ^ n) R S : ℝ≥0) : ℝ≥0∞) :=
    tsub_le_iff_left.2 ((DerivationLaw.one_le_truncMass_add P.law n R).trans
      (add_le_add le_rfl hle))
  refine (ENNReal.toReal_mono ENNReal.coe_ne_top h1).trans_eq ?_
  rw [ENNReal.coe_toReal, NNReal.coe_sum, ← P.meanMatrix_prodProb_law]
  exact Finset.sum_congr rfl fun S _ =>
    (SubcriticalCertificate.meanMatrix_pow_apply P.law n R S).symm

/-- **The geometric bound on the generation sizes**:
`Σ_S (M^n)(R, S) ≤ (Γ̄(R)/γ_min)·(1 − min_{R′} d(R′)/Γ̄(R′))^n` at a priced grammar on a skeleton.
Here `M` is the mean matrix, `Γ̄` the solved charge, `γ_min` the least charge and `d` the charge per
node. -/
theorem sum_meanMat_pow_le [Nonempty ((R : V) × G.Production R)]
    (P : G.PricedGrammar) (R : V) (n : ℕ) :
    ∑ S, (P.meanMat ^ n) R S ≤
      P.solvedCharge R / G.leastCharge P.charge *
        (1 - ⨅ R', P.chargePerNode R' / P.solvedCharge R') ^ n := by
  set θ := 1 - ⨅ R', P.chargePerNode R' / P.solvedCharge R' with hθ
  have hc : 0 < G.leastCharge P.charge := (leastCharge_pos_iff P.charge).2 P.charge_pos
  have hW := P.solvedCharge_pos
  have hM : ∀ i j, 0 ≤ P.meanMat i j := G.meanMatrix_nonneg P.output_isProperLaw.1
  have hMn : ∀ S, 0 ≤ (P.meanMat ^ n) R S := fun S => by
    rw [← P.meanMatrix_prodProb_law, SubcriticalCertificate.meanMatrix_pow_apply]
    exact NNReal.coe_nonneg _
  have hθ0 : 0 ≤ θ :=
    (realRadius_nonneg _).trans (P.realRadius_meanMat_le_one_sub_iInf)
  have hbdd : BddBelow (Set.range fun R' => P.chargePerNode R' / P.solvedCharge R') :=
    (Set.finite_range _).bddBelow
  have hstep : ∀ i, (P.meanMat *ᵥ P.solvedCharge) i ≤ θ * P.solvedCharge i := fun i => by
    have h := congrFun P.solvedCharge_eq_chargePerNode_add_meanMat_mulVec i
    rw [Pi.add_apply] at h
    have hi : (⨅ S, P.chargePerNode S / P.solvedCharge S) * P.solvedCharge i ≤
        P.chargePerNode i := (le_div_iff₀ (hW i)).1 (ciInf_le hbdd i)
    rw [hθ]
    linarith
  have hpow := Matrix.pow_mulVec_le_pow_mul hM hθ0 hstep n R
  calc ∑ S, (P.meanMat ^ n) R S
      ≤ ∑ S, (P.meanMat ^ n) R S * (P.solvedCharge S / G.leastCharge P.charge) :=
        Finset.sum_le_sum fun S _ => le_mul_of_one_le_right (hMn S)
          ((one_le_div hc).2 (P.leastCharge_le_solvedCharge))
    _ = (P.meanMat ^ n *ᵥ P.solvedCharge) R / G.leastCharge P.charge := by
        rw [Matrix.mulVec, dotProduct, Finset.sum_div]
        exact Finset.sum_congr rfl fun S _ => (mul_div_assoc _ _ _).symm
    _ ≤ θ ^ n * P.solvedCharge R / G.leastCharge P.charge :=
        div_le_div_of_nonneg_right hpow hc.le
    _ = P.solvedCharge R / G.leastCharge P.charge * θ ^ n := by ring

/-- **The depth tail of a priced grammar.** On a skeleton, at every priced grammar, rule `R` and
`n`: a derivation from `R` has a node at depth `n` with probability `1 − Y_n(R)` (`Y_n` the tree
operator's iterate at the output rows), and
`1 − Y_n(R) ≤ Σ_S (M^n)(R, S) ≤ (Γ̄(R)/γ_min)·(1 − min d/Γ̄)^n` with
`1 − min d/Γ̄ ≤ 1 − γ_min/max Γ̄ < 1`. Here `M` is the mean matrix, `Γ̄` the solved charge, `γ_min`
the least charge and `d` the charge per node. -/
theorem depth_tail [Nonempty ((R : V) × G.Production R)]
    (P : G.PricedGrammar) (R : V) (n : ℕ) :
    let Y := (TreeSystem.treeStep (G := G) (fun T p => ENNReal.ofReal (P.output T p)))^[n] 0
    P.derivationMeasure R {τ | n < DerivationLaw.height τ} = 1 - Y R ∧
    (1 - Y R).toReal ≤ ∑ S, (P.meanMat ^ n) R S ∧
    ∑ S, (P.meanMat ^ n) R S ≤
      P.solvedCharge R / G.leastCharge P.charge *
        (1 - ⨅ R', P.chargePerNode R' / P.solvedCharge R') ^ n ∧
    1 - ⨅ R', P.chargePerNode R' / P.solvedCharge R' ≤
      1 - G.leastCharge P.charge / ⨆ R', P.solvedCharge R' ∧
    1 - G.leastCharge P.charge / ⨆ R', P.solvedCharge R' < 1 :=
  ⟨P.derivationMeasure_lt_height R n,
    P.toReal_one_sub_iterate_treeStep_le_sum_meanMat_pow R n,
    P.sum_meanMat_pow_le R n,
    P.one_sub_iInf_le_one_sub_leastCharge_div_iSup,
    P.one_sub_leastCharge_div_iSup_lt_one⟩

end PricedGrammar

end Skeleton

end PricedGrammars
