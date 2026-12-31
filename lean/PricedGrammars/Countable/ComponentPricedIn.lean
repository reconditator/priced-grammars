/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Components
public import PricedGrammars.Countable.CoreRuleSet
import PricedGrammars.Countable.CoreRuleSetMeans
import PricedGrammars.Countable.FiniteRuleUniqueness
import PricedGrammars.Countable.InliningPricedIn

/-!
# Inlining onto a component: the pieces below it carry the law's expected charge

Cut a countable skeleton `G` at a set `V₀` of rules. A rule `S` from which no rule of `V₀` is
reached sees the same skeleton in the killed region as in `G`: its expected charge in the killed
region is its expected charge in `G`, at every row function. Inlining onto a component `C` (the core
rule set `V₀ = C`), every child `S ∉ C` of a production of a rule of `C` is such a rule (it never
comes back to `C`), so, at a law whose pieces from the rule finish (row mass one), the expected
block charge given the root production `p` is `γ(p) + Σ_{S ∉ C} c_p(S)·Γ̄(S)`, `Γ̄` the expected
charge of the law in `G`: the priced-in charge. At the pricing output of the least fixed point,
where it is a law, on finitely many rules at a positive charge and shares that sum to one, `Γ̄` is
the solved charge.

## Main results

* `CountableSkeleton.expectedCharge_killedRegion_of_not_reach` — at a rule that reaches no rule
  of `V₀`, the killed region's expected charge is `G`'s; any row function.
* `CountableSkeleton.not_reach_mem_component_of_mult_ne_zero` — a child outside the component of a
  production of a rule of the component reaches no rule of the component.
* `CountableSkeleton.tsum_blockLaw_node_mul_accumulatedCharge_component` — inlining onto a
  component, at a law whose pieces from `R` finish: the blocks rooted at `p` carry charge-pointed
  mass `Q(p|R)·(γ(p) + Σ_{S ∉ C} c_p(S)·Γ̄(S))`, `Γ̄` the law's expected charge in `G`.
* `CountableSkeleton.tsum_blockLaw_node_mul_accumulatedCharge_component_of_finite` — on finitely
  many rules, productive, at a positive charge and a share profile with the positive rule floor
  (RF), at the pricing output of the solved charge: the same with `Γ̄` the solved charge.

## Modeling decisions

* **The finishing of the pieces** is the hypothesis `rm(R) = 1` at the root rule
  (`CountableSkeleton.rowMass`), as in `tsum_blockLaw_node_mul_accumulatedCharge`.
* **The component** is `CountableSkeleton.component R₀`, mutual reach; nothing is assumed of its
  size or of the number of rules.

## Scope

* The finite-skeleton form reads the solved charge through the law's expected charge at the pricing
  output; the finishing hypothesis at `R` is kept (on a finite skeleton under a positive charge the
  pricing output at a solved charge of share scale at most one finishes,
  `CountableSkeleton.IsSolvedCharge.isFinishing_pricingOutput_of_finite`, which gives it).

## Tags

countable skeleton, component, core rule set, block, inlining, priced-in charge, killed region
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **The killed region agrees with `G` where `V₀` is out of reach**: at a rule `S` from which no
rule of `V₀` is reached, the expected charge of a row function in the killed region at `V₀` is its
expected charge in `G`. -/
theorem expectedCharge_killedRegion_of_not_reach (γ : ∀ R, G.Production R → ℝ≥0)
    (Q : ∀ R, G.Production R → ℝ≥0∞) (V₀ : Set V) {S : V} (hS : ∀ T, G.Reach S T → T ∉ V₀) :
    (G.killedRegion V₀).expectedCharge γ Q S = G.expectedCharge γ Q S := by
  rw [expectedCharge_apply, expectedCharge_apply, meanMatrix_killedRegion]
  refine tsum_congr fun n => ?_
  have hc : (G.killedRegion V₀).chargePerNode γ Q = G.chargePerNode γ Q := by
    funext R
    rw [chargePerNode_apply, chargePerNode_apply]
  rw [hc]
  induction n generalizing S with
  | zero => rw [pow_zero, pow_zero, one_smul]
  | succ n ih =>
    rw [(NonnegKernel.pow_succ_smul _ n _).2, (NonnegKernel.pow_succ_smul _ n _).2,
      NonnegKernel.smul_apply, NonnegKernel.smul_apply]
    refine tsum_congr fun T => ?_
    by_cases hT : G.meanMatrix Q S T = 0
    · rw [hT, zero_mul]
      have hle := NonnegKernel.taboo_le (G.meanMatrix Q) V₀ S T
      rw [hT, nonpos_iff_eq_zero] at hle
      rw [hle, zero_mul]
    · have hST : G.Reach S T := by
        rw [meanMatrix_apply, ENNReal.tsum_eq_zero] at hT
        push Not at hT
        obtain ⟨p, hp⟩ := hT
        have hb : G.mult S p T ≠ 0 := by
          intro h
          rw [h, Nat.cast_zero, mul_zero] at hp
          exact hp rfl
        exact Relation.ReflTransGen.single ⟨p, hb⟩
      rw [NonnegKernel.taboo_apply_of_notMem _ (hS T hST),
        ih fun U hU => hS U (hST.trans hU)]

/-- **A child outside the component never comes back**: a rule `S ∉ C` referenced by a production
of a rule `R` of the component `C` of `R₀` reaches no rule of `C`. -/
theorem not_reach_mem_component_of_mult_ne_zero {R₀ R S : V} (hR : R ∈ G.component R₀)
    {p : G.Production R} (hp : G.mult R p S ≠ 0) (hS : S ∉ G.component R₀) :
    ∀ T, G.Reach S T → T ∉ G.component R₀ := by
  intro T hST hT
  exact hS ⟨hR.1.trans (Relation.ReflTransGen.single ⟨p, hp⟩), hST.trans hT.2⟩

/-- **Inlining onto a component is the priced-in system**: at the core rule set `C` the component
of `R₀`, at a rule `R ∈ C` where the law's pieces finish (row mass one), the blocks rooted at a
production `p` of `R` carry charge-pointed mass `Q(p|R)·(γ(p) + Σ_{S ∉ C} c_p(S)·Γ̄(S))`, with `Γ̄`
the expected charge of the law in `G`: the priced-in charge of `p`. -/
theorem tsum_blockLaw_node_mul_accumulatedCharge_component (γ : ∀ R, G.Production R → ℝ≥0)
    (Q : G.ProperLaw) {R₀ R : V} (hR : R ∈ G.component R₀)
    (hrm : G.rowMass Q.rows (G.component R₀) R = 1) (p : G.Production R) :
    ∑' ch : (∀ S, Fin ((G.killedRegion (G.component R₀)).mult R p S) →
        G.Block (G.component R₀) S),
        G.blockLaw Q.rows (G.component R₀) R (.node p ch) *
          Derivation.accumulatedCharge (G := G.killedRegion (G.component R₀)) γ (.node p ch) =
      Q.rows R p * (γ R p + ∑ S ∈ ((G.killedRegion (G.component R₀)).mult R p).support,
        ((G.killedRegion (G.component R₀)).mult R p S : ℝ≥0∞) *
          G.expectedCharge γ Q.rows S) := by
  rw [tsum_blockLaw_node_mul_accumulatedCharge γ Q _ hrm p]
  congr 2
  refine Finset.sum_congr rfl fun S hS => ?_
  have hS' := Finsupp.mem_support_iff.mp hS
  rw [killedRegion_mult_apply] at hS'
  split_ifs at hS' with hSC
  · exact absurd rfl hS'
  · rw [expectedCharge_killedRegion_of_not_reach γ Q.rows _
      (not_reach_mem_component_of_mult_ne_zero hR hS' hSC)]

/-- **On finitely many rules the priced-in charge reads the solved charge**: on a productive
skeleton with finitely many rules, at a positive charge and a share profile with the positive rule
floor (RF), at the pricing output `P` of the solved charge `Γ̄`, inlining onto the component `C` of
`R₀`, at a rule `R ∈ C` where `P`'s pieces finish: the blocks rooted at `p` carry charge-pointed
mass `P(p|R)·(γ(p) + Σ_{S ∉ C} c_p(S)·Γ̄(S))`. The productive skeleton is not needed:
`CountableSkeleton.tsum_blockLaw_node_mul_accumulatedCharge_pricedIn`. -/
theorem tsum_blockLaw_node_mul_accumulatedCharge_component_of_finite [Finite V]
    (hG : G.Productive) {γ : ∀ R, G.Production R → ℝ≥0} (hγ : G.IsPositiveCharge γ)
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsShareProfile m) (hrf : G.HasPositiveRuleFloor γ m)
    (P : G.ProperLaw) (hP : P.rows = G.pricingOutput γ m (G.chargedLfp γ m))
    {R₀ R : V} (hR : R ∈ G.component R₀) (hrm : G.rowMass P.rows (G.component R₀) R = 1)
    (p : G.Production R) :
    ∑' ch : (∀ S, Fin ((G.killedRegion (G.component R₀)).mult R p S) →
        G.Block (G.component R₀) S),
        G.blockLaw P.rows (G.component R₀) R (.node p ch) *
          Derivation.accumulatedCharge (G := G.killedRegion (G.component R₀)) γ (.node p ch) =
      P.rows R p * (γ R p + ∑ S ∈ ((G.killedRegion (G.component R₀)).mult R p).support,
        ((G.killedRegion (G.component R₀)).mult R p S : ℝ≥0∞) *
          G.chargedLfp γ m S) := by
  rw [tsum_blockLaw_node_mul_accumulatedCharge_component γ P hR hrm p, hP,
    expectedCharge_pricingOutput_chargedLfp_of_finite hG hγ hm hrf]

end CountableSkeleton

end PricedGrammars

end
