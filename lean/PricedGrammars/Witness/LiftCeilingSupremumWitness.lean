/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.LiftBudgetCeiling

/-!
# No lift ceiling survives countably many lifts

On the one-rule stay witness, lifting the stay chains of orders `2, …, L` gives a grammar whose
equal-share selection bound is `L/(L + 1)`. Each value is below one, and their supremum over `L` is
one: no ceiling below one bounds the selection bound of every finite lift, so none survives a
countable family of lifts.

## Main results

* `BlockLift.stayChainBlocks_selectionBound_lt_one` — every selection bound of the family is
  below one.
* `BlockLift.iSup_stayChainBlocks_selectionBound` — their supremum is one.

## Modeling decisions

* **The family of the library**: `BlockLift.stayWitness` and `BlockLift.stayChainBlocks`, whose
  selection bound at the equal shares is `L/(L + 1)` (`BlockLift.stayChainBlocks_ceiling`); the
  index is shifted to `L + 1` so that every member has `L + 1 ≥ 1`.

## Scope

A witness: one family of lifts of one skeleton at the equal shares.

## Tags

witness, lift, selection bound, ceiling, supremum
-/

@[expose] public section

noncomputable section

namespace PricedGrammars

namespace BlockLift

/-- The selection bound of the lift of the stay witness by the stay chains of orders `2, …, L + 1`,
at its equal shares, is `(L + 1)/(L + 2)`. -/
theorem stayChainBlocks_selectionBound_eq (L : ℕ) :
    (liftGraph stayWitness (stayChainBlocks (L + 1))).selectionBound
      (liftGraph stayWitness (stayChainBlocks (L + 1))).equalShares =
        ((L : ℝ) + 1) / ((L : ℝ) + 1 + 1) := by
  rw [(stayChainBlocks_ceiling (L := L + 1) (by omega)).2.1]
  push_cast
  ring

/-- **Every selection bound of the family of stay-chain lifts of the stay witness, at its equal
shares, is below one.** -/
theorem stayChainBlocks_selectionBound_lt_one (L : ℕ) :
    (liftGraph stayWitness (stayChainBlocks (L + 1))).selectionBound
      (liftGraph stayWitness (stayChainBlocks (L + 1))).equalShares < 1 := by
  rw [stayChainBlocks_selectionBound_eq, div_lt_one (by positivity)]
  linarith

/-- **The selection bounds of the family of stay-chain lifts of the stay witness, at equal shares,
have supremum one**: no ceiling below one survives the countable family of lifts. -/
theorem iSup_stayChainBlocks_selectionBound :
    ⨆ L : ℕ, (liftGraph stayWitness (stayChainBlocks (L + 1))).selectionBound
      (liftGraph stayWitness (stayChainBlocks (L + 1))).equalShares = 1 := by
  refine IsLUB.ciSup_eq ⟨?_, fun b hb => ?_⟩
  · rintro _ ⟨L, rfl⟩
    exact (stayChainBlocks_selectionBound_lt_one L).le
  · by_contra hlt
    push Not at hlt
    obtain ⟨L, hL⟩ := exists_nat_gt (1 / (1 - b))
    have h1b : 0 < 1 - b := by linarith
    have hmem := hb ⟨L, rfl⟩
    simp only [stayChainBlocks_selectionBound_eq] at hmem
    rw [div_le_iff₀ (by positivity)] at hmem
    rw [div_lt_iff₀ h1b] at hL
    nlinarith

end BlockLift

end PricedGrammars

end
