/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.GoalProcess
import Mathlib.Algebra.Order.Star.Real

/-!
# Witness: at two references the reaching probability is not the reciprocal charge

On a productive skeleton with at most one reference in every production, at a share profile and
under a charge floor, the tree from `R` of the branching process of a charge at a scale `c > 0`, at
most the charge of every terminal production, reaches a goal with probability `c/Γ̄(R)`
(`CountableSkeleton.goalLaw_reachesGoal_eq_div_chargedLfp`). Two references in one production break
this. In the grammar of this module the rule `R` has one production, `R → ⟨A⟩⟨A⟩`, and `A` has one
production, which stops. At the unit charge, the scale `c = 1` and the only share vector,
`Γ̄(A) = 1` and `Γ̄(R) = 3`. A tree from `A` always reaches a goal, so a tree from `R` fails only
when it leaves no individual, which has probability `1/2`: the tree from `R` reaches a goal with
probability `1/2`, and `c/Γ̄(R) = 1/3`. The two references add their charges, while one goal below
either of them is enough.

## Main definitions

* `CountableSkeleton.TwoReferenceWitness.twoReferences` — the grammar.
* `CountableSkeleton.TwoReferenceWitness.shares` — its share profile, `1` at both productions.

## Main results

* `CountableSkeleton.TwoReferenceWitness.goalLaw_reachesGoal` — the tree from `R` reaches a goal
  with probability `1/2`.
* `CountableSkeleton.TwoReferenceWitness.chargedLfp_unitCharge` — the solved charge of `R` is `3`.
* `CountableSkeleton.TwoReferenceWitness.goalLaw_reachesGoal_ne_div_chargedLfp` — the grammar is
  productive, has at most two references in every production, satisfies the hypotheses on the
  charge and the shares, and the two numbers differ.

## Modeling decisions

* The rule `R` is `true` and `A` is `false`; each rule has one production, so the shares are forced.
* The process is that of `CountableSkeleton.goalLaw`, in which an individual at `R` stands for a
  copy of the whole reference multiset of its production.

## Scope

* The witness shows that the hypothesis of at most one reference per production cannot be dropped
  from `CountableSkeleton.goalLaw_reachesGoal_eq_div_chargedLfp` for this process. It does not
  exclude another process whose reaching probability is `c/Γ̄(R)` in a branching grammar.

## Tags

witness, branching process, reaching probability, solved charge, two references
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace PricedGrammars

namespace CountableSkeleton

open MarkedGaltonWatson

namespace TwoReferenceWitness

/-- **The grammar**: `true → ⟨false⟩⟨false⟩`, and `false` stops. -/
abbrev twoReferences : CountableSkeleton Bool where
  Production _ := Unit
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult R _ := if R then Finsupp.single false 2 else 0

/-- **The shares**: `1` at the only production of each rule. -/
def shares : ∀ R, twoReferences.Production R → ℝ≥0∞ := fun _ _ => 1

theorem isShareProfile_shares : twoReferences.IsShareProfile shares := by
  refine ⟨fun R p => ⟨one_pos, ENNReal.one_ne_top⟩, fun R => ?_⟩
  rw [shareScale, tsum_fintype]
  simp [shares]

theorem isTerminal_false (p : twoReferences.Production false) : twoReferences.IsTerminal p := rfl

theorem not_isTerminal_true (p : twoReferences.Production true) :
    ¬ twoReferences.IsTerminal p := fun h => by
  have h1 := DFunLike.congr_fun (show Finsupp.single false 2 = (0 : Bool →₀ ℕ) from h) false
  simp at h1

theorem productive_twoReferences : twoReferences.Productive := by
  have h : twoReferences.IsProductive false := .step () fun S hS => absurd rfl hS
  rintro (_ | _)
  · exact h
  · refine .step () fun S hS => ?_
    cases S
    · exact h
    · exact absurd (Finsupp.single_eq_of_ne (by simp)) hS

theorem refsBoundedBy_twoReferences : twoReferences.RefsBoundedBy 2 := by
  rintro (_ | _) p <;> simp [refCount]

theorem hasChargeFloor_unitCharge : twoReferences.HasChargeFloor twoReferences.unitCharge :=
  ⟨1, one_pos, fun _ _ => le_rfl⟩

/-- **The solved charges** are `1` at the rule that stops and `3` at the rule with two references,
at the unit charge. -/
theorem chargedLfp_unitCharge : twoReferences.chargedLfp twoReferences.unitCharge shares false = 1 ∧
    twoReferences.chargedLfp twoReferences.unitCharge shares true = 3 := by
  have hfix := chargedPhiAtShares_chargedLfp twoReferences.unitCharge shares
  have h0 : twoReferences.chargedLfp twoReferences.unitCharge shares false = 1 := by
    rw [← congrFun hfix false, chargedPhiAtShares_apply, tsum_fintype]
    simp [shares, prodCharge, unitCharge]
  refine ⟨h0, ?_⟩
  rw [← congrFun hfix true, chargedPhiAtShares_apply, tsum_fintype]
  simp only [shares, prodCharge_eq_tsum, unitCharge, Finset.univ_unique, Finset.sum_singleton,
    tsum_bool]
  simp [h0]
  norm_num

/-- **The tree from the rule with two references reaches a goal with probability one half**, at the
unit charge and the scale `1`. -/
theorem goalLaw_reachesGoal :
    goalLaw 1 twoReferences.unitCharge isShareProfile_shares.isClosedShareProfile
      (twoReferences.ReachesGoal true) = 2⁻¹ := by
  classical
  set hm := isShareProfile_shares.isClosedShareProfile
  set A := weightedGenFun twoReferences.goalChildren
    (fun R => (goalMarkPMF 1 twoReferences.unitCharge hm R).toMeasure)
    fun R _ => if R ∈ ({none} : Set (Option Bool)) then 0 else 1 with hA
  have hle : A 1 ≤ 1 := fun S => by
    rw [hA, weightedGenFun_ite_apply]
    split_ifs
    · exact zero_le
    · simp [weightedGenFun_apply]
  have hanti : Antitone fun n => A^[n] 1 := A.monotone.antitone_iterate_of_map_le hle
  have hnone : ∀ s, A s none = 0 := fun s => by
    rw [hA, weightedGenFun_ite_apply, if_pos (Set.mem_singleton _)]
  -- a rule that stops leaves one goal
  have hfalse : ∀ s, s none = 0 → A s (some false) = 0 := fun s hs => by
    rw [hA, weightedGenFun_ite_apply, if_neg (by simp), weightedGenFun_goalChildren_some,
      tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
    refine mul_eq_zero_of_right _ (ENNReal.tsum_eq_zero.2 fun k => ?_)
    rw [goalCount, if_pos (isTerminal_false _), goalOrNothing_apply]
    simp only [goalChildren, if_pos (isTerminal_false _)]
    rw [Finsupp.prod_single_index (h := fun S j => s S ^ j) (pow_zero _), hs]
    rcases k with _ | k
    · simp [unitCharge]
    · simp
  have htrue : ∀ s, s (some false) = 0 → A s (some true) = 2⁻¹ := fun s hs => by
    rw [hA, weightedGenFun_ite_apply, if_neg (by simp), weightedGenFun_goalChildren_some,
      tsum_fintype, Finset.univ_unique, Finset.sum_singleton, shares, one_mul]
    have hk : ∀ k, (twoReferences.goalChildren (some true) (default, k)).prod
        (fun S j => s S ^ j) = 0 ^ (k * 2) := fun k => by
      simp only [goalChildren, if_neg (not_isTerminal_true _)]
      simp only [if_true, Finsupp.mapDomain_single, Finsupp.smul_single, smul_eq_mul]
      rw [Finsupp.prod_single_index (h := fun S j => s S ^ j) (pow_zero _), hs]
    simp_rw [hk, goalCount, if_neg (not_isTerminal_true _)]
    rw [tsum_eq_single 0 fun k hk => by simp [hk], zero_mul, pow_zero, mul_one,
      GaltonWatson.criticalLinearFractional_apply, GaltonWatson.criticalLinearFractionalMass]
    norm_num [unitCharge]
    rw [ENNReal.ofReal_div_of_pos two_pos]
    simp
  have h3 : ∀ n, A^[n + 3] 1 (some true) = 2⁻¹ := fun n => by
    rw [Function.iterate_succ_apply']
    refine htrue _ ?_
    rw [Function.iterate_succ_apply']
    refine hfalse _ ?_
    rw [Function.iterate_succ_apply']
    exact hnone _
  have h4 : goalLaw 1 twoReferences.unitCharge hm
      (AvoidsFrom twoReferences.goalChildren {none} 0 (some true)) = 2⁻¹ := by
    have h5 : goalLaw 1 twoReferences.unitCharge hm
        (AvoidsFrom twoReferences.goalChildren {none} 0 (some true)) =
          ⨅ n, A^[n] 1 (some true) := by
      rw [goalLaw, measure_avoidsFrom_zero _ measurableChildren_goalChildren, hA]
      congr!
    rw [h5]
    refine le_antisymm ((iInf_le _ 3).trans (h3 0).le) (le_iInf fun n => ?_)
    rw [← h3 n]
    exact hanti (Nat.le_add_right n 3) (some true)
  have : IsProbabilityMeasure (goalLaw 1 twoReferences.unitCharge hm) := by
    unfold goalLaw; infer_instance
  rw [reachesGoal_eq_compl_avoidsFrom, prob_compl_eq_one_sub
    (measurableSet_avoidsFrom measurableChildren_goalChildren _ _ _), h4]
  exact ENNReal.one_sub_inv_two

/-- **At two references the reaching probability is not `c/Γ̄(R)`.** The grammar is productive, no
production has more than two references, the unit charge has a floor and the scale `1` is at most
the charge of every production; the tree from `R` reaches a goal with probability `1/2`, and
`1/Γ̄(R) = 1/3`. -/
theorem goalLaw_reachesGoal_ne_div_chargedLfp :
    twoReferences.Productive ∧ twoReferences.RefsBoundedBy 2 ∧
      twoReferences.HasChargeFloor twoReferences.unitCharge ∧
      (∀ R (p : twoReferences.Production R), 1 ≤ twoReferences.unitCharge R p) ∧
      goalLaw 1 twoReferences.unitCharge isShareProfile_shares.isClosedShareProfile
        (twoReferences.ReachesGoal true) = 2⁻¹ ∧
      ((1 : ℝ≥0) : ℝ≥0∞) / twoReferences.chargedLfp twoReferences.unitCharge shares true = 3⁻¹ ∧
      goalLaw 1 twoReferences.unitCharge isShareProfile_shares.isClosedShareProfile
        (twoReferences.ReachesGoal true) ≠
          ((1 : ℝ≥0) : ℝ≥0∞) / twoReferences.chargedLfp twoReferences.unitCharge shares true := by
  have h : ((1 : ℝ≥0) : ℝ≥0∞) / twoReferences.chargedLfp twoReferences.unitCharge shares true =
      3⁻¹ := by
    rw [chargedLfp_unitCharge.2, ENNReal.coe_one, one_div]
  refine ⟨productive_twoReferences, refsBoundedBy_twoReferences, hasChargeFloor_unitCharge,
    fun _ _ => le_rfl, goalLaw_reachesGoal, h, ?_⟩
  rw [goalLaw_reachesGoal, h, ne_eq, inv_inj]
  norm_num

end TwoReferenceWitness

end CountableSkeleton

end PricedGrammars

end
