/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Corpus
import PricedGrammars.Countable.DerivationLawIdentification

/-!
# The least solution of a corpus's count system is finite on the visited rules

The count system of a corpus has its least solution `countSystemSolution γ cnt`, the expected
charge of the count frequencies `cnt(p)/cnt(R)`. This module proves that this least solution is
finite at every rule the corpus visits, at every charge: the count frequencies visit each rule at
most `cnt(R)/W` times from the start (`W` the corpus's total weight), because the corpus counts
conserve flow with root mass `W` at the start; so the expected charge at the start is at most
`W⁻¹·Σ_p cnt(p)·γ(p)`, the weighted total charge of the corpus divided by its weight, which is
finite; and a rule the corpus visits is visited by the count frequencies from the start.

## Main results

* `PricedGrammars.CountableSkeleton.Derivation.tsum_tsum_useCount_mul` — the uses of every
  production in a finished derivation, paired with a statistic of the productions, sum to the
  statistic summed over the derivation's nodes.
* `PricedGrammars.CountableSkeleton.Corpus.treeLawVisitation_countFreq_le` — the tree-law visitation
  of the count frequencies from the start is at most `cnt(R)/W`, where the total weight `W` is not
  zero.
* `PricedGrammars.CountableSkeleton.Corpus.countSystemSolution_ne_top` — the least solution of a
  corpus's count system is finite at every visited rule; no hypothesis on the skeleton or the
  charge.

## Modeling decisions

* The count frequencies are a statistic of the corpus counts and the coefficient of the count
  system (`CountableSkeleton.countFreq`); nothing here reads them as a law that is installed.
* Values lie in `[0, ∞]`; the corpus weights are strictly positive and finitely many, so the
  total weight of a corpus that visits a rule is positive and finite.

## Scope

* Only finiteness of the least solution at the visited rules is proved here; its uniqueness among
  the finite solutions is `PricedGrammars.CountableSkeleton.Corpus.eq_countSystemSolution`.
* At an unvisited rule the least solution is `0`
  (`PricedGrammars.CountableSkeleton.countSystemSolution_eq_zero`); nothing else is claimed there.

## Tags

corpus, count system, least solution, tree-law visitation, countable skeleton
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

namespace Derivation

/-- **Uses paired with a statistic**: the uses of every production in a finished derivation,
paired with a statistic `f` of the productions, sum to `f` summed over the derivation's nodes. -/
theorem tsum_tsum_useCount_mul (f : ∀ R, G.Production R → ℝ≥0∞) {s : V} (τ : G.Derivation s) :
    ∑' R, ∑' p : G.Production R, τ.useCount p * f R p = τ.statisticSum f := by
  classical
  simp only [useCount_eq_nodeSum]
  simp_rw [← nodeSum_mul_const, ← nodeSum_tsum]
  rw [statisticSum_eq_nodeSum]
  congr 1
  funext U σ
  rw [← ENNReal.tsum_sigma' (fun x : Σ T, G.Production T =>
    (if (⟨U, σ.root⟩ : Σ T, G.Production T) = x then (1 : ℝ≥0∞) else 0) * f x.1 x.2)]
  rw [tsum_eq_single ⟨U, σ.root⟩ fun b hb => by rw [if_neg (Ne.symm hb), zero_mul]]
  simp

end Derivation

namespace Corpus

variable {s : V} (c : G.Corpus s)

/-- The total weight of a corpus is finite. -/
theorem totalWeight_ne_top : c.totalWeight ≠ ⊤ :=
  ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.coe_ne_top

/-- A corpus that visits some rule has positive total weight. -/
theorem totalWeight_ne_zero_of_ruleCount_ne_zero {R : V} (hR : c.ruleCount R ≠ 0) :
    c.totalWeight ≠ 0 := by
  rw [ruleCount_eq] at hR
  obtain ⟨i, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hR
  refine ne_of_gt (lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ => bot_le)
    (Finset.mem_univ i)))
  exact ENNReal.coe_pos.mpr (c.weight_pos i)

/-- **The count frequencies visit a rule at most `cnt(R)/W` times** from the start of a corpus of
positive total weight `W`. -/
theorem treeLawVisitation_countFreq_le (hW : c.totalWeight ≠ 0) (R : V) :
    G.treeLawVisitation (G.countFreq c.count) s R ≤ c.ruleCount R * c.totalWeight⁻¹ := by
  classical
  refine treeLawVisitation_le_of_le (u := fun T => c.ruleCount T * c.totalWeight⁻¹)
    (fun S => le_of_eq ?_) R
  have hin : ((G.meanMatrix (G.countFreq c.count)).transpose •
      fun T => c.ruleCount T * c.totalWeight⁻¹) S = G.countInflow c.count S * c.totalWeight⁻¹ := by
    rw [NonnegKernel.smul_apply, countInflow, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun T => ?_
    rw [NonnegKernel.transpose_apply, ← mul_assoc, mul_comm (G.meanMatrix _ T S), ruleCount,
      ← countKernel, ruleMass_mul_countKernel (c.ruleCount_ne_top T)]
  rw [Pi.add_apply, hin]
  have hflow := c.conservesFlow S
  rw [← ruleCount] at hflow
  change _ = c.ruleCount S * c.totalWeight⁻¹
  rw [hflow, add_mul, rootMass]
  congr 1
  by_cases hS : S = s
  · subst hS
    rw [Pi.single_eq_same, if_pos rfl, ENNReal.mul_inv_cancel hW c.totalWeight_ne_top]
  · rw [Pi.single_eq_of_ne hS, if_neg (Ne.symm hS), zero_mul]

/-- The weighted total charge of a corpus, `Σ_R Σ_p cnt(p)·γ(p)`, is finite. -/
theorem tsum_tsum_count_mul_ne_top (γ : ∀ R, G.Production R → ℝ≥0) :
    ∑' R, ∑' p, c.count R p * (γ R p : ℝ≥0∞) ≠ ⊤ := by
  have h : ∑' R, ∑' p, c.count R p * (γ R p : ℝ≥0∞) =
      ∑ i, (c.weight i : ℝ≥0∞) *
        (c.tree i).statisticSum fun R p => (γ R p : ℝ≥0∞) := by
    simp_rw [← Derivation.tsum_tsum_useCount_mul, ← ENNReal.tsum_mul_left]
    rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    refine tsum_congr fun R => ?_
    rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    refine tsum_congr fun p => ?_
    rw [count_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc]
  rw [h]
  refine ENNReal.sum_ne_top.mpr fun i _ => ENNReal.mul_ne_top ENNReal.coe_ne_top ?_
  rw [Derivation.statisticSum_eq_nodeSum]
  exact Derivation.nodeSum_ne_top (fun _ _ => ENNReal.coe_ne_top) _

/-- **The least solution of a corpus's count system is finite at every visited rule**, at every
charge, by a comparison of the tree-law visitation of the count frequencies with the corpus counts.
-/
theorem countSystemSolution_ne_top (γ : ∀ R, G.Production R → ℝ≥0) {R : V}
    (hR : c.ruleCount R ≠ 0) : G.countSystemSolution γ c.count R ≠ ⊤ := by
  classical
  have hW := c.totalWeight_ne_zero_of_ruleCount_ne_zero hR
  have hs : G.countSystemSolution γ c.count s ≠ ⊤ := by
    rw [countSystemSolution, expectedCharge_eq_tsum_treeLawVisitation_mul]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun T =>
      mul_le_mul_of_nonneg_right (c.treeLawVisitation_countFreq_le hW T) zero_le)
    have heq : ∀ T, c.ruleCount T * c.totalWeight⁻¹ * G.chargePerNode γ (G.countFreq c.count) T =
        c.totalWeight⁻¹ * ∑' p, c.count T p * (γ T p : ℝ≥0∞) := fun T => by
      rw [mul_comm (c.ruleCount T), mul_assoc, chargePerNode, ← ENNReal.tsum_mul_left]
      congr 1
      exact tsum_congr fun p => by
        rw [← mul_assoc, ruleCount, ruleMass_mul_countFreq (c.ruleCount_ne_top T)]
    simp_rw [heq]
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hW) (c.tsum_tsum_count_mul_ne_top γ)
  have hv : G.treeLawVisitation (G.countFreq c.count) s R ≠ 0 := by
    obtain ⟨T, hT, hTR⟩ := c.isAnchored R hR
    have hTs : T = s := by
      by_contra h
      exact hT (by rw [rootMass, if_neg (Ne.symm h)])
    subst hTs
    clear hR
    induction hTR with
    | refl => exact treeLawVisitation_self_ne_zero _ _
    | @tail U S _ hUS ih =>
      exact treeLawVisitation_ne_zero_of_meanMatrix_ne_zero ih
        (countKernel_ne_zero (c.ruleCount_ne_top U) hUS)
  exact expectedCharge_ne_top_of_treeLawVisitation_ne_zero γ _ hs hv

end Corpus

end CountableSkeleton

end PricedGrammars
