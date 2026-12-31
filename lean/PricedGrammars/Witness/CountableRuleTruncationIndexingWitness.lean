/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.SolverObjects
public import PricedGrammars.Witness.CountableSolvedChargeContinuumWitness
import PricedGrammars.Witness.CountableGrowGreatestFixedPointWitness

/-!
# The rule-truncation limit needs an indexing with finitely many rules at each level

Under the positive rule floor every solved charge lies below the rule-truncation limit
`⨅ N, lfp (layer at {R | N < e R} with ⊤ held)` for every indexing `e : V → ℕ` of the rules with
finitely many rules at each level
(`CountableSkeleton.IsSolvedCharge.le_iInf_lfp_layerPhiAtShares_top`). This module shows that the
finite levels cannot be dropped. With the constant indexing `e = 0` nothing is ever held, the layer
operator is the charged operator itself, and the rule-truncation limit is the least fixed point of
the charged operator. On the pass/stop chain `SolvedChargeContinuumWitness.passChain bs` at the
charge `passCharge c` and the half shares, with `bs ≠ 0` and `2·bs < c`, the greatest fixed point is
a solved charge that does not lie below the limit; the positive rule floor holds.

## Main results

* `CountableSkeleton.RuleTruncationIndexingWitness.layerPhiAtShares_empty` — the layer operator
  holding no rule is the charged operator.
* `CountableSkeleton.RuleTruncationIndexingWitness.iInf_lfp_layerPhiAtShares_const_zero` — with the
  constant indexing the rule-truncation limit is the least fixed point.
* `CountableSkeleton.RuleTruncationIndexingWitness.witness_passChain_const_indexing_not_le_limit` —
  on the pass/stop chain with `bs ≠ 0` and `2·bs < c`: the positive rule floor holds, the greatest
  fixed point is a solved charge, the constant indexing has infinitely many rules at a level, the
  limit is the least fixed point, and the solved charge does not lie below it.

## Modeling decisions

* The indexing is the constant `fun _ ↦ 0 : ℕ → ℕ`; its level `{R | R's index ≤ N}` is all of `ℕ`.
* The skeleton, the charge and the shares are those of `SolvedChargeContinuumWitness`; nothing is
  rebuilt here.

## Scope

* A witness on one family of pass/stop chains, at `2·bs < c` and `bs ≠ 0`; the other hypotheses
  of the bound (the positive rule floor, a solved charge) are checked on it. Which indexings with
  some infinite level still give the bound is not treated here.

## Tags

witness, countable skeleton, rule truncation, indexing, greatest fixed point
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace RuleTruncationIndexingWitness

open SolvedChargeContinuumWitness

/-- **The layer operator holding no rule is the charged operator.** -/
theorem layerPhiAtShares_empty {V : Type*} (G : CountableSkeleton V)
    (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞) (u : V → ℝ≥0∞) :
    G.layerPhiAtShares γ m ∅ u = G.chargedPhiAtShares γ m := by
  ext x R
  simp [layerPhiAtShares_apply]

/-- **With the constant indexing the rule-truncation limit is the least fixed point**: no level
holds a rule, so every truncation is the charged operator itself. -/
theorem iInf_lfp_layerPhiAtShares_const_zero {V : Type*} (G : CountableSkeleton V)
    (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞) :
    ⨅ N : ℕ, OrderHom.lfp (G.layerPhiAtShares γ m {R | N < (fun _ ↦ 0 : V → ℕ) R}
      fun _ ↦ ⊤) = G.chargedLfp γ m := by
  simp only [Nat.not_lt_zero, Set.ofPred_false, layerPhiAtShares_empty, ciInf_const]
  rfl

/-- **The finite levels are needed in the rule-truncation bound.** On the pass/stop chain with
`bs ≠ 0` at the charge `passCharge c` with `2·bs < c` and the half shares: the positive rule floor
holds and the greatest fixed point is a solved charge, while the constant indexing has an infinite
level; the rule-truncation limit of that indexing is the least fixed point, and the solved charge
does not lie below it. -/
theorem witness_passChain_const_indexing_not_le_limit {c : ℝ≥0} {bs : ℕ} (hc : 2 * (bs : ℝ≥0) < c)
    (hbs : bs ≠ 0) :
    (passChain bs).HasPositiveRuleFloor (passCharge c) halfShares ∧
    (passChain bs).IsSolvedCharge (passCharge c) halfShares
      (OrderHom.gfp ((passChain bs).chargedPhiAtShares (passCharge c) halfShares)) ∧
    ¬ (∀ N, {R : ℕ | (fun _ ↦ 0 : ℕ → ℕ) R ≤ N}.Finite) ∧
    ⨅ N : ℕ, OrderHom.lfp ((passChain bs).layerPhiAtShares (passCharge c) halfShares
      {R | N < (fun _ ↦ 0 : ℕ → ℕ) R} fun _ ↦ ⊤) =
      (passChain bs).chargedLfp (passCharge c) halfShares ∧
    ¬ OrderHom.gfp ((passChain bs).chargedPhiAtShares (passCharge c) halfShares) ≤
      ⨅ N : ℕ, OrderHom.lfp ((passChain bs).layerPhiAtShares (passCharge c) halfShares
        {R | N < (fun _ ↦ 0 : ℕ → ℕ) R} fun _ ↦ ⊤) := by
  have hc0 : c ≠ 0 := (bot_le.trans_lt hc).ne'
  refine ⟨hasPositiveRuleFloor hc0, isSolvedCharge_greatest hc0, ?_,
    iInf_lfp_layerPhiAtShares_const_zero _ _ _, ?_⟩
  · intro h
    exact Set.infinite_univ (by simpa using h 0)
  · rw [iInf_lfp_layerPhiAtShares_const_zero]
    intro h
    exact (not_le.mpr (chargedLfp_lt_gfp hc hbs 0)) (h 0)

end RuleTruncationIndexingWitness

end CountableSkeleton

end PricedGrammars
