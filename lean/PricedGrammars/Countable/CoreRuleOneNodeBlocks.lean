/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CoreRuleSetProfile

/-!
# A core rule whose productions reference only the core rule set

On a countable skeleton, let `V₀` be a set of rules and `R ∈ V₀` a rule every production of which
references only rules of `V₀`. Then every block at `R` is a one-node block: the blocks at `R`
are the productions of `R`. At a solved charge of a positive charge, the reduced profile gives
each such block its share, so the core rule's share scale is the share scale of `R`; in
particular it is one at a closed share profile, whatever the solved charge.

## Main definitions

* `CountableSkeleton.blockEquivOfMult` — the bijection between the productions of `R` and the
  blocks at `R`.

## Main results

* `CountableSkeleton.blockLaw_blockEquivOfMult`, `CountableSkeleton.blockMult_blockEquivOfMult` —
  the one-node block of `p` has the row at `p` as its block law and the references of `p`; any rows.
* `CountableSkeleton.reducedProfile_blockEquivOfMult` — the reduced profile gives the one-node
  block of `p` the share `m_p`; positive charge, solved charge.
* `CountableSkeleton.coreShareScale_eq_shareScale_of_mult` — the core rule's share scale at `R`
  is the share scale of `m` at `R`; positive charge, solved charge.

## Modeling decisions

* No row-mass hypothesis is needed: the one-node blocks are all the blocks.

## Scope

* Only core rules all of whose references lie in the core rule set are treated.

## Tags

countable skeleton, core rule set, block, reduced profile, share scale
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

theorem killedRegion_mult_eq_zero_of_mult {V₀ : Set V} {R : V}
    (hR : ∀ (p : G.Production R) S, G.mult R p S ≠ 0 → S ∈ V₀) (p : G.Production R) (S : V) :
    (G.killedRegion V₀).mult R p S = 0 := by
  classical
  rw [killedRegion_mult_apply]
  split_ifs with hS
  · rfl
  · by_contra h
    exact hS (hR p S h)

/-- **The blocks at a core rule referencing only the core rule set are its productions**: the
bijection `p ↦` the one-node block of `p`. -/
def blockEquivOfMult (V₀ : Set V) {R : V}
    (hR : ∀ (p : G.Production R) S, G.mult R p S ≠ 0 → S ∈ V₀) :
    G.Production R ≃ G.Block V₀ R where
  toFun p := .node (G := G.killedRegion V₀) p fun S i =>
    (Fin.cast (killedRegion_mult_eq_zero_of_mult hR p S) i).elim0
  invFun
    | .node p _ => p
  left_inv _ := rfl
  right_inv blk := by
    cases blk with
    | node p ch =>
      change Derivation.node p _ = Derivation.node p ch
      congr 1
      funext S i
      exact (Fin.cast (killedRegion_mult_eq_zero_of_mult hR p S) i).elim0

/-- The block law of a one-node block is the row at its production. Here every production of the
rule references only rules of `V₀`. -/
theorem blockLaw_blockEquivOfMult (Q : ∀ R, G.Production R → ℝ≥0∞) (V₀ : Set V) {R : V}
    (hR : ∀ (p : G.Production R) S, G.mult R p S ≠ 0 → S ∈ V₀) (p : G.Production R) :
    G.blockLaw Q V₀ R (blockEquivOfMult V₀ hR p) = Q R p := by
  have hsupp : ∀ S ∈ ((G.killedRegion V₀).mult R p).support, False := fun S hS =>
    (Finsupp.mem_support_iff.1 hS) (killedRegion_mult_eq_zero_of_mult hR p S)
  rw [blockLaw, blockEquivOfMult, Equiv.coe_fn_mk, derivMass_node,
    Finset.prod_eq_one fun S hS => (hsupp S hS).elim, mul_one]

/-- The reference multiset of a one-node block is the references of its production. Here every
production of the rule references only rules of `V₀`. -/
theorem blockMult_blockEquivOfMult (V₀ : Set V) {R : V}
    (hR : ∀ (p : G.Production R) S, G.mult R p S ≠ 0 → S ∈ V₀) (p : G.Production R) :
    G.blockMult V₀ (blockEquivOfMult V₀ hR p) = G.mult R p := by
  classical
  have hsupp : ∀ S ∈ ((G.killedRegion V₀).mult R p).support, False := fun S hS =>
    (Finsupp.mem_support_iff.1 hS) (killedRegion_mult_eq_zero_of_mult hR p S)
  rw [blockEquivOfMult, Equiv.coe_fn_mk, blockMult_node,
    Finset.sum_eq_zero fun S hS => (hsupp S hS).elim, add_zero]
  ext S
  rw [Finsupp.filter_apply]
  split_ifs with hS
  · rfl
  · by_contra h
    exact hS (hR p S (Ne.symm h))

variable {γ : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞}

/-- **A one-node block keeps its share**: at a solved charge of a positive charge, the reduced
profile gives the one-node block of `p` at a core rule referencing only the core rule set the
share `m_p`. -/
theorem reducedProfile_blockEquivOfMult (hγ : G.IsPositiveCharge γ)
    (hx : G.IsSolvedCharge γ m x) {V₀ : Set V} (R : V₀)
    (hR : ∀ (p : G.Production R) S, G.mult R p S ≠ 0 → S ∈ V₀) (p : G.Production R) :
    G.reducedProfile γ m x V₀ R (blockEquivOfMult V₀ hR p) = m R p := by
  classical
  have hsupp : ∀ S ∈ ((G.killedRegion V₀).mult R p).support, False := fun S hS =>
    (Finsupp.mem_support_iff.1 hS) (killedRegion_mult_eq_zero_of_mult hR p S)
  have hmass := blockLaw_blockEquivOfMult (G.pricingOutput γ m x) V₀ hR p
  have hcharge : (G.inlineOntoCharge γ V₀ R (blockEquivOfMult V₀ hR p) : ℝ≥0∞) = γ R p := by
    rw [inlineOntoCharge, blockEquivOfMult, Equiv.coe_fn_mk, Derivation.accumulatedCharge_node,
      Finset.sum_eq_zero fun S hS => (hsupp S hS).elim, add_zero]
    simp
  have hbody := blockMult_blockEquivOfMult V₀ hR p
  have hx0 := (hx.pos R).ne'
  have hxt := hx.ne_top R
  have hc0 : G.prodCharge γ x p ≠ 0 :=
    (lt_of_lt_of_le (ENNReal.coe_pos.2 (hγ R p)) (le_prodCharge γ x p)).ne'
  have hct : G.prodCharge γ x p ≠ ⊤ := prodCharge_ne_top γ hx.ne_top p
  rw [reducedProfile, hmass, hcharge, hbody, ← prodCharge_eq_tsum, pricingOutput,
    ENNReal.div_mul_cancel hc0 hct, ENNReal.mul_div_cancel_right hx0 hxt]

/-- **The share scale of a core rule referencing only the core rule set is its share scale**:
at a solved charge of a positive charge, `ms^{V₀}_R = Σ_p m_p`. -/
theorem coreShareScale_eq_shareScale_of_mult (hγ : G.IsPositiveCharge γ)
    (hx : G.IsSolvedCharge γ m x) {V₀ : Set V} (R : V₀)
    (hR : ∀ (p : G.Production R) S, G.mult R p S ≠ 0 → S ∈ V₀) :
    G.coreShareScale γ m x V₀ R = G.shareScale m R := by
  rw [coreShareScale, ← (blockEquivOfMult V₀ hR).tsum_eq, shareScale]
  exact tsum_congr fun p => reducedProfile_blockEquivOfMult hγ hx R hR p

end CountableSkeleton

end PricedGrammars
