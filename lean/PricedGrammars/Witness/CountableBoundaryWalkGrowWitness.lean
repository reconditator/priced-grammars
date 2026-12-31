/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.GrowGrammar
public import PricedGrammars.Witness.CountableBoundaryWalkWitness
import PricedGrammars.Countable.GrowGrammarLimit
import PricedGrammars.Witness.CountableMergeWitness

/-!
# The boundary walk: least heights without a maximum, and grow grammars that converge anyway

On the boundary walk `R_0 → a | ⟨R_1⟩ | ⟨R_2⟩`, `R_n → ⟨R_{n−1}⟩ | ⟨R_{n+1}⟩ | ⟨R_{n+2}⟩` the
least height of `R_n` (its productive depth) is `n + 1`, so the least heights have no maximum. Every
rule has finitely many productions, so each rule is full from some level of the grow grammars on;
but no level keeps every rule full at once (the production `⟨R_{n+1}⟩` of `R_n` is not kept at level
`n + 1`). The limit of the grow grammars at the equal shares and the unit charge is nevertheless the
least fixed point, by the general statement, which reads no maximum least height.

## Main results

* `CountableSkeleton.BoundaryWalkWitness.depth_boundaryWalk` — the least height of `R_n` is
  `n + 1`.
* `CountableSkeleton.BoundaryWalkWitness.not_bddAbove_depth_boundaryWalk` — the least heights
  have no upper bound.
* `CountableSkeleton.BoundaryWalkWitness.boundaryWalk_eventually_full` — each rule is full from
  some level on.
* `CountableSkeleton.BoundaryWalkWitness.boundaryWalk_never_full_at_once` — at every level some
  row is not full.
* `CountableSkeleton.BoundaryWalkWitness.tendsto_growValue_boundaryWalk` — the grow values tend to
  the least fixed point at every rule.
* `CountableSkeleton.BoundaryWalkWitness.boundaryWalk_grow` — the five facts together.

## Modeling decisions

* **The skeleton and stages of the library**:
  `CountableSkeleton.BoundaryWalkWitness.boundaryWalk` and its stages
  (`CountableSkeleton.MergeWitness.mem_prodStage_boundaryWalk_iff`); the least height is the
  productive depth.

## Scope

A witness: one skeleton at the equal shares and the unit charge.

## Tags

witness, countable skeleton, boundary walk, least height, grow grammar
-/

@[expose] public section

noncomputable section

open scoped ENNReal
open Filter Topology

namespace PricedGrammars

namespace CountableSkeleton

namespace BoundaryWalkWitness

open MergeWitness

/-- **The least height of `R_n` is `n + 1`** on the boundary walk. -/
theorem depth_boundaryWalk (n : ℕ) : boundaryWalk.depth n = n + 1 := by
  refine le_antisymm (boundaryWalk.depth_le ((mem_prodStage_boundaryWalk_iff _ _).mpr
    (Nat.lt_succ_self n))) ?_
  exact (mem_prodStage_boundaryWalk_iff _ _).mp
    (boundaryWalk.mem_prodStage_depth (productive_boundaryWalk n))

/-- **The least heights have no maximum** on the boundary walk. -/
theorem not_bddAbove_depth_boundaryWalk : ¬ BddAbove (Set.range boundaryWalk.depth) := by
  rintro ⟨D, hD⟩
  have := hD ⟨D, rfl⟩
  rw [depth_boundaryWalk] at this
  omega

/-- **Each row is full from some level on**: every rule of the boundary walk has finitely many
productions. -/
theorem boundaryWalk_eventually_full (n : ℕ) :
    ∃ N, ∀ k, N ≤ k → ∀ p : boundaryWalk.Production n, boundaryWalk.IsGrowKept k p :=
  exists_forall_isGrowKept_of_finite productive_boundaryWalk n

/-- **No level keeps every rule full**: at level `k` the production `⟨R_{k+1}⟩` of `R_k` on the
boundary walk is not kept. -/
theorem boundaryWalk_never_full_at_once (k : ℕ) :
    ∃ (n : ℕ) (p : boundaryWalk.Production n), ¬ boundaryWalk.IsGrowKept k p := by
  refine ⟨k, 1, fun h => ?_⟩
  have := (h (k + 1) (by simp [dest])).2
  rw [depth_boundaryWalk] at this
  omega

/-- **The grow values tend to the least fixed point** on the boundary walk, at the equal shares and
the unit charge. -/
theorem tendsto_growValue_boundaryWalk (n : ℕ) :
    Tendsto (fun k => boundaryWalk.growValue boundaryWalk.unitCharge third k n) atTop
      (𝓝 (boundaryWalk.chargedLfp boundaryWalk.unitCharge third n)) :=
  tendsto_growValue productive_boundaryWalk hasChargeFloor_unitCharge isShareProfile_third n

/-- **The boundary walk and the grow grammars** (the five facts together): least heights `n + 1`
without a maximum, each rule eventually full, never every rule at once, and the grow values tending
to the least fixed point. Here the shares are equal and the charge is the unit charge. -/
theorem boundaryWalk_grow :
    (∀ n, boundaryWalk.depth n = n + 1) ∧ ¬ BddAbove (Set.range boundaryWalk.depth) ∧
    (∀ n, ∃ N, ∀ k, N ≤ k → ∀ p : boundaryWalk.Production n, boundaryWalk.IsGrowKept k p) ∧
    (∀ k, ∃ (n : ℕ) (p : boundaryWalk.Production n), ¬ boundaryWalk.IsGrowKept k p) ∧
    ∀ n, Tendsto (fun k => boundaryWalk.growValue boundaryWalk.unitCharge third k n) atTop
      (𝓝 (boundaryWalk.chargedLfp boundaryWalk.unitCharge third n)) :=
  ⟨depth_boundaryWalk, not_bddAbove_depth_boundaryWalk, boundaryWalk_eventually_full,
    boundaryWalk_never_full_at_once, tendsto_growValue_boundaryWalk⟩

end BoundaryWalkWitness

end CountableSkeleton

end PricedGrammars

end
