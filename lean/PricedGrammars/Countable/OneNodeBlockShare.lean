/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CoreRuleSetProfile
public import PricedGrammars.Countable.PricingSystem

/-!
# A production whose references all lie in the core rule set keeps its share

A production `p` of a core rule `R` whose references all lie in `V₀` is a block by itself (the
one-node block): its block law is `P(p|R)`, its accumulated charge `γ(p)` and its references those
of `p`, so its reduced profile is `P(p|R)·γ_x(p)/x(R)`, which is the share `m_p` at every solved
charge of a positive charge, by the definition of the pricing output. No row mass, profile or floor
is read.

## Main results

* `CountableSkeleton.reducedProfile_node_eq_of_mult_mem` — positive charge, solved charge, every
  reference of `p` in `V₀`: the reduced profile of the one-node block of `p` is `m_p`.

## Modeling decisions

* **Per production.** The hypothesis is on the one production `p`, not on every production of `R`
  (the rule-wide form is `CountableSkeleton.reducedProfile_blockEquivOfMult`).

## Scope

Only the one-node blocks are treated.

## Tags

countable skeleton, core rule set, reduced profile, one-node block, share
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **A production whose references all lie in `V₀` keeps its share**: at a positive charge and a
solved charge `x` of shares `m`, if every reference of the production `p` of the core rule `R`
lies in `V₀`, the reduced profile of its one-node block is `m_p`. -/
theorem reducedProfile_node_eq_of_mult_mem {γ : ∀ R, G.Production R → ℝ≥0}
    (hγ : G.IsPositiveCharge γ) {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞}
    (hx : G.IsSolvedCharge γ m x) (V₀ : Set V) (R : V₀) (p : G.Production R)
    (hp : ∀ S, G.mult R p S ≠ 0 → S ∈ V₀)
    (ch : ∀ S, Fin ((G.killedRegion V₀).mult R p S) → G.Block V₀ S) :
    G.reducedProfile γ m x V₀ R (.node p ch) = m R p := by
  classical
  have hK : (G.killedRegion V₀).mult R p = 0 := by
    ext S
    rw [killedRegion_mult_apply, Finsupp.coe_zero, Pi.zero_apply]
    split_ifs with hS
    · rfl
    · by_contra h
      exact hS (hp S h)
  have hsupp : ((G.killedRegion V₀).mult R p).support = ∅ := by rw [hK, Finsupp.support_zero]
  have hlaw : G.blockLaw (G.pricingOutput γ m x) V₀ R (.node p ch) = G.pricingOutput γ m x R p := by
    rw [blockLaw, derivMass_node, hsupp, Finset.prod_empty, mul_one]
  have hcharge : (G.inlineOntoCharge γ V₀ R (.node p ch) : ℝ≥0∞) = γ R p := by
    rw [coe_inlineOntoCharge, Derivation.accumulatedCharge_node, hsupp, Finset.sum_empty, add_zero]
  have hbody : ∀ S, G.blockMult V₀ (.node p ch) S = G.mult R p S := fun S => by
    rw [blockMult_node_apply, hsupp, Finset.sum_empty, add_zero]
    split_ifs with hS
    · rfl
    · by_contra h
      exact hS (hp S (Ne.symm h))
  rw [reducedProfile, hlaw, hcharge]
  simp_rw [hbody]
  rw [← prodCharge_eq_tsum, pricingOutput_apply,
    ENNReal.div_mul_cancel (prodCharge_pos x (hγ R p)).ne' (prodCharge_ne_top γ hx.ne_top p),
    ENNReal.mul_div_cancel_right (hx.pos R).ne' (hx.ne_top R)]

end CountableSkeleton

end PricedGrammars

end
