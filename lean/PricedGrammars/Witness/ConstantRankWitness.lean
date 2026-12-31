/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Charge.CutSkeletonChoice
public import PricedGrammars.Estimation.ShareTuning
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Estimation.ResidualJacobianRank
import PricedGrammars.Pricing.ReferencelessRulePricing

/-!
# A witness: constant rank without the kind condition

The grammar `R → ⟨A⟩ | ⟨B⟩, A → a, B → b` on `Fin 3` (`R = 0`, `A = 1`, `B = 2`) at the unit charge,
start `R`. It is admissible, and the two productions of `R` reference different rules, so on the
grammar itself `R` is not of the first kind of the kind condition (one charge and one multiset of
references on all its productions). Yet on either arm, at every logit vector, the two productions of
`R` have equal solved charges through them (the solved charges of `A` and of `B` are both one) and
the residual Jacobian has rank zero. On the full arm, where the priced skeleton is the grammar
itself, `R` is therefore of neither kind of the kind condition, while the constant-rank hypothesis
holds on the whole logit space.

So the constant-rank hypothesis of `ConstantRankTuning` is met on this grammar while the kind
hypothesis of the same module is not.

## Main results

* `Skeleton.ConstantRankWitness.equalCharges_rank_zero` — admissibility, the different
  references of `R`, and, on either arm at every logit vector, equal solved charges through the
  productions of `R` and rank zero.

## Modeling decisions

* **The grammar is written as a literal** inside the statement (a `let`), with the productions of a
  rule `R` indexed by `Fin n_R` and no traversal cost.
* **"Not of the first kind"** is read on the grammar itself, `∃ p q S, mult R p S ≠ mult R q S`. On
  the cut arm the references of `R` leave its component and are deleted, so there `R` has equal
  references.

## Scope

One labelled witness at the unit charge. It shows at one grammar that the constant-rank hypothesis
can hold where a rule with equal solved charges through its productions carries different
references; it says nothing about other grammars.

## Tags

witness
-/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

namespace ConstantRankWitness

open Classical in
/-- **Constant rank without the kind condition.** On `R → ⟨A⟩ | ⟨B⟩, A → a, B → b` at the unit
charge, start `R`: the grammar is admissible; the two productions of `R` have different references;
and on either arm, at every logit vector, the two productions of `R` have equal solved charges
through them and the residual Jacobian has rank zero. -/
theorem equalCharges_rank_zero :
    let W : Skeleton (Fin 3) :=
      { Production := fun R => Fin (![2, 1, 1] R)
        eFin := fun _ => inferInstance
        nonempty := fun R => by fin_cases R <;> exact ⟨⟨0, by decide⟩⟩
        mult := fun R p S =>
          if (R = 0 ∧ p.val = 0 ∧ S = 1) ∨ (R = 0 ∧ p.val = 1 ∧ S = 2) then 1 else 0
        cost := fun _ _ => 0
        cost_nonneg := fun _ _ => le_rfl }
    W.IsAdmissibleGrammar 0 W.unitCharge ∧
    (∃ p q : W.Production 0, ∃ S : Fin 3, W.mult 0 p S ≠ W.mult 0 q S) ∧
    ∀ (cut : Bool) (η : W.ProdFun),
      (∀ p q : W.Production 0,
        (W.cutIf cut).prodChargeFun W.unitCharge
            ((W.cutIf cut).momentMap W.unitCharge η) 0 p =
          (W.cutIf cut).prodChargeFun W.unitCharge
            ((W.cutIf cut).momentMap W.unitCharge η) 0 q) ∧
      ((W.cutIf cut).residualJacobian W.unitCharge η).rank = 0 := by
  intro W
  have hmult : ∀ R (p : W.Production R) S, W.mult R p S =
      if (R = 0 ∧ p.val = 0 ∧ S = 1) ∨ (R = 0 ∧ p.val = 1 ∧ S = 2) then 1 else 0 :=
    fun _ _ _ => rfl
  have hn : ∀ R, W.n R = ![2, 1, 1] R := fun R => Fintype.card_fin _
  have hleaf : ∀ R : Fin 3, R ≠ 0 → ∀ (p : W.Production R) S, W.mult R p S = 0 := by
    intro R hR p S
    rw [hmult]
    simp [hR]
  have hprod : W.Productive := by
    have hl : ∀ R : Fin 3, R ≠ 0 → W.IsProductive R := fun R hR => by
      obtain ⟨p⟩ : Nonempty (W.Production R) := Fintype.card_pos_iff.mp (W.n_pos R)
      exact IsProductive.step p fun S h => absurd (hleaf R hR p S) h
    intro R
    by_cases hR : R = 0
    · subst hR
      refine IsProductive.step (⟨0, by decide⟩ : W.Production 0) fun S h => hl S ?_
      rintro rfl
      exact h (by rw [hmult]; decide)
    · exact hl R hR
  have hadm : W.IsAdmissibleGrammar 0 W.unitCharge := by
    refine ⟨fun R => ?_, hprod, fun _ _ _ => one_pos⟩
    fin_cases R
    · exact CountFlow.UsedReaches.refl
    · exact CountFlow.UsedReaches.step CountFlow.UsedReaches.refl (⟨0, by decide⟩ : W.Production 0)
        trivial (by rw [hmult]; decide)
    · exact CountFlow.UsedReaches.step CountFlow.UsedReaches.refl (⟨1, by decide⟩ : W.Production 0)
        trivial (by rw [hmult]; decide)
  -- the two productions of the start rule have equal solved charges through them, on either arm
  have heq : ∀ (cut : Bool) (η : W.ProdFun) (p q : W.Production 0),
      (W.cutIf cut).prodChargeFun W.unitCharge
          ((W.cutIf cut).momentMap W.unitCharge η) 0 p =
        (W.cutIf cut).prodChargeFun W.unitCharge
          ((W.cutIf cut).momentMap W.unitCharge η) 0 q := by
    intro cut η p q
    set H := W.cutIf cut with hH
    set E := H.momentMap W.unitCharge η with hEdef
    have hfix : H.IsNonnegFixedPoint W.unitCharge (H.softmaxShare η) E :=
      ChargedLfp.isNonnegFixedPoint_chargedLfp
        (fun _ _ => one_pos) (H.softmaxShare_pos η) (W.cutIf_productive cut hprod)
    -- the solved charge of each terminal rule is one
    have hE1 : ∀ L : Fin 3, L ≠ 0 → E L = 1 := by
      intro L hL
      have hW := fixedPoint_of_forall_mult_eq_zero H
        (cutIf_mult_eq_zero_of_forall W cut (hleaf L hL)) (hfix.2 L)
      have hsum := H.softmaxShare_isShareNormalized η L
      have hn1 : (H.n L : ℝ) = 1 := by
        have : H.n L = 1 := by
          change W.n L = 1
          rw [hn]
          fin_cases L <;> simp_all
        exact_mod_cast this
      rw [hW, hn1]
      simp only [unitCharge, div_one]
      rw [hsum, hn1, div_one]
    -- the references of the start rule on the skeleton
    have hS : ∀ (r : W.Production 0) (S : Fin 3), H.mult 0 r S * E S = H.mult 0 r S := by
      intro r S
      by_cases hS0 : S = 0
      · subst hS0
        have h0 : H.mult 0 r 0 = 0 := Nat.eq_zero_of_le_zero
          ((W.cutIf_mult_le cut r 0).trans (by rw [hmult]; simp))
        rw [h0]
        simp
      · rw [hE1 S hS0, mul_one]
    refine (prodChargeFun_apply H W.unitCharge E 0 p).trans
      (Eq.trans ?_ (prodChargeFun_apply H W.unitCharge E 0 q).symm)
    simp only [hS]
    have hc : ∀ r r' : W.Production 0, ∑ S, (H.mult 0 r S : ℝ) = ∑ S, (H.mult 0 r' S : ℝ) := by
      cases cut
      · intro r r'
        change ∑ S, (W.mult 0 r S : ℝ) = ∑ S, (W.mult 0 r' S : ℝ)
        simp only [hmult, Fin.sum_univ_three]
        fin_cases r <;> fin_cases r' <;> simp
      · have hz : ∀ (r : W.Production 0) S, H.mult 0 r S = 0 := by
          intro r S
          change (Condensation.cutGraph W).mult 0 r S = 0
          by_cases hS0 : S = 0
          · subst hS0
            change (if (0 : Fin 3) ∈ Condensation.component W 0 then W.mult 0 r 0 else 0) = 0
            rw [hmult]
            simp
          · refine Condensation.cutGraph_mult_of_not_mem W r fun hmem => ?_
            simp only [Condensation.component, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
            rcases hmem with h | ⟨-, hback⟩
            · exact hS0 h
            · obtain ⟨b, ⟨q', hq'⟩, -⟩ := Relation.TransGen.head'_iff.mp hback
              exact hq' (hleaf S hS0 q' b)
        intro r r'
        simp [hz]
    unfold unitCharge
    rw [hc p q]
  refine ⟨hadm, ⟨⟨0, by decide⟩, ⟨1, by decide⟩, 1, by rw [hmult, hmult]; decide⟩,
    fun cut η => ⟨heq cut η, ?_⟩⟩
  rw [(cutIf_residualJacobian_rank hadm cut η).1]
  refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun R _ => ?_)
  rintro ⟨p, q, hpq⟩
  by_cases hR : R = 0
  · subst hR
    exact hpq (heq cut η p q)
  · have h1 : W.n R ≤ 1 := by
      rw [hn]
      fin_cases R <;> simp_all
    exact hpq (by rw [Fintype.card_le_one_iff.mp h1 p q])

end ConstantRankWitness

end Skeleton

end PricedGrammars
