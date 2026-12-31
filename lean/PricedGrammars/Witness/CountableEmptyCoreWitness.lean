/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CoreRuleSet
public import PricedGrammars.Countable.FragmentDepth
import PricedGrammars.Countable.FragmentLimit

/-!
# Witness: a core rule with no block

The skeleton `R → ⟨T⟩`, `T → ⟨T⟩` (rules `Bool`, `true = R`, `false = T`, one production each)
at the core rule set `V₀ = {R}`. Every depth system has a fragment at `R`, but `R` has no block:
every piece below `R` runs down the stay `T → ⟨T⟩` forever. So the limit of the inlining steps
has an empty row at `R`, and the grammar inlined onto `{R}` does not exist: the hypothesis "a block
at every core rule" of `CountableSkeleton.inlineOnto` and
`CountableSkeleton.FragmentSystem.inlineOntoSystem` cannot be dropped. The skeleton is not
productive; on a productive skeleton every rule has a block
(`CountableSkeleton.Productive.nonempty_block`).

## Main definitions

* `EmptyCoreWitness.stuckSkeleton` — the skeleton `R → ⟨T⟩`, `T → ⟨T⟩`.

## Main results

* `EmptyCoreWitness.isEmpty_block` — no rule has a block at `{R}`.
* `EmptyCoreWitness.not_mem_liminf` — the liminf of the depth systems at `{R}` is empty.
* `EmptyCoreWitness.mem_depthSystem` — every depth system has a fragment at `R`.

## Modeling decisions

* `true` is `R`, `false` is `T`; each rule has the one production `()`, which has one reference
  to `T`.

## Scope

A witness: one skeleton, one core rule set.

## Tags

witness, inlining, core rule set, block
-/

@[expose] public section

noncomputable section

namespace PricedGrammars

namespace CountableSkeleton

namespace EmptyCoreWitness

/-- The skeleton `R → ⟨T⟩`, `T → ⟨T⟩` on the rules `Bool` (`true = R`, `false = T`). -/
def stuckSkeleton : CountableSkeleton Bool where
  Production _ := Unit
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult _ _ := Finsupp.single false 1

/-- **No rule has a block at `{R}`**: below every node the reference to `T` must be expanded,
forever. Here the grammar is `R → ⟨T⟩`, `T → ⟨T⟩`. -/
theorem isEmpty_block (R : Bool) : IsEmpty (stuckSkeleton.Block {true} R) := by
  refine ⟨fun b => ?_⟩
  induction b with
  | node p ch ih =>
    have h : 0 < (stuckSkeleton.killedRegion {true}).mult _ p false := by
      rw [killedRegion_mult_apply, if_neg (by simp)]
      simp [stuckSkeleton]
    exact ih false ⟨0, h⟩

/-- **The limit of the inlining steps is empty**: no fragment lies in all depth systems at `{R}`
from some depth on. Here the grammar is `R → ⟨T⟩`, `T → ⟨T⟩`. -/
theorem not_mem_liminf (x : Σ R : Bool, stuckSkeleton.Fragment R) :
    x ∉ FragmentSystem.liminf (FragmentSystem.depthSystem (G := stuckSkeleton) {true}) := by
  intro hx
  rw [FragmentSystem.liminf_depthSystem] at hx
  obtain ⟨b, -⟩ := (Block.isBlockFragment_iff {true} x.2).mp hx
  exact (isEmpty_block x.1).false b

/-- **Every depth system has a fragment at `R`.** Here the grammar is `R → ⟨T⟩`, `T → ⟨T⟩`. -/
theorem mem_depthSystem (h : ℕ) :
    ∃ F : stuckSkeleton.Fragment true,
      ⟨true, F⟩ ∈ (FragmentSystem.depthSystem (G := stuckSkeleton) {true} h).frags :=
  (FragmentSystem.depthSystem {true} h).nonempty true trivial

end EmptyCoreWitness

end CountableSkeleton

end PricedGrammars

end
