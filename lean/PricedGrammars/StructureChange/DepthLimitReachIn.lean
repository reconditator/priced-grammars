/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.DepthLimitDerivations

/-!
# A kept copy of a depth-limited skeleton sits at the number of steps it took

On the depth replicate of a skeleton `G`, along every kept family refining the depth kept set (every
kept production of a copy `(R, d)` references only copies at depth `d + 1`), each step raises the
depth by one. So a copy `(R, d)` reached from the start `(s, 0)` along kept productions — or a
rule of the restriction along the kept family at `(s, 0)` — is a copy of a rule `R` reached from
`s` in exactly `d` steps. This holds for the full skeleton's rules as well as for the grow
skeleton's.

## Main results

* `Skeleton.reachesIn_of_reach_depthMasked` — along every kept family refining the depth kept set, a
  copy `(R, d)` reached from `(s, 0)` along kept productions has `R` reached from `s` in exactly
  `d` steps.
* `Skeleton.reachesIn_of_mem_depthMasked_reachSet` — the same, when `(s, 0)` derives within the
  kept family, for a rule of the restriction along it at `(s, 0)`.
* `Skeleton.reachesIn_of_mem_fullReachSet` — the same for the rules of the full skeleton at an
  unrefused bound.

The grow skeleton's case is `Skeleton.reachesIn_of_mem_reachSet`.

## Modeling decisions

* A kept family is any family `A` of productions of the depth replicate with
  `A x ⊆ depthMask K x` at every copy `x`; the grow skeleton's kept family is the depth kept set
  itself, the full skeleton's is `Skeleton.fullMask`, which refines it (`Skeleton.fullMask_subset`).
* "Reached along kept productions" is `CountFlow.UsedReaches` on the depth replicate with the
  kept family as the used productions; "reached in exactly `d` steps" is `Skeleton.ReachesIn s d R`.

## Scope

Only the one direction is stated here: a reached copy sits at its step count. The converse along
the depth kept set is `Skeleton.reach_depthUnrolled_iff`; on the restriction it needs the copy to be
productive (`Skeleton.mem_reachSet_of_reachesIn` gives it above the largest productive depth on a
productive skeleton). No converse is stated for the full skeleton.

## Tags

depth limit, grow skeleton, full skeleton, kept family, reachability, step count
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {K : ℕ}

/-- **Every kept step of the depth replicate raises the depth by one**: along every kept family
refining the depth kept set, a copy `(R, d)` reached from the start `(s, 0)` along kept productions
is a copy of a rule `R` reached from `s` in exactly `d` steps. -/
theorem reachesIn_of_reach_depthMasked (s : V) [NeZero K]
    {A : ∀ x, Finset ((G.depthReplicate K).Production x)} (hA : ∀ x, A x ⊆ G.depthMask K x)
    {y : Σ _ : V, Fin K}
    (hy : CountFlow.UsedReaches (G.depthReplicate K) (fun T q => q ∈ A T) (depthStart s K) y) :
    G.ReachesIn s (y.2 : ℕ) y.1 := by
  induction hy with
  | refl =>
    change G.ReachesIn s ((0 : Fin K) : ℕ) s
    rw [Fin.val_zero]
    exact .zero
  | @step T U _ q hq hm ih =>
    obtain ⟨hd, hm'⟩ := depthReplicate_mult_ne_zero (hA T hq) hm
    rw [hd]
    exact .step q.1 ih hm'

/-- **A rule of a restriction of the depth replicate sits at the number of steps it took**: along
every kept family refining the depth kept set, when the start `(s, 0)` derives within it, a copy
`(R, d)` that is a rule of the restriction along the kept family at `(s, 0)` is a copy of a rule
`R` reached from `s` in exactly `d` steps. -/
theorem reachesIn_of_mem_depthMasked_reachSet (s : V) [NeZero K]
    {A : ∀ x, Finset ((G.depthReplicate K).Production x)} (hA : ∀ x, A x ⊆ G.depthMask K x)
    (hs : (G.depthReplicate K).IsMaskProductive A (depthStart s K)) {y : Σ _ : V, Fin K}
    (hy : y ∈ (G.depthReplicate K).keptReachSet A (depthStart s K) hs) :
    G.ReachesIn s (y.2 : ℕ) y.1 :=
  reachesIn_of_reach_depthMasked s
    (fun x _ hp => hA x (((G.depthReplicate K).mem_keptProductiveMask A).1 hp).1)
    (((G.depthReplicate K).mem_keptReachSet A hs).1 hy)

/-- **A rule of the full skeleton sits at the number of steps it took**: at a bound `K` where the
full skeleton is not refused, a copy `(R, d)` that is a rule of the full skeleton is a copy of a
rule `R` reached from `s` in exactly `d` steps. -/
theorem reachesIn_of_mem_fullReachSet (s : V) [NeZero K] (hr : ¬ G.IsFullRefused s K)
    {y : Σ _ : V, Fin K} (hy : y ∈ G.fullReachSet s K hr) :
    G.ReachesIn s (y.2 : ℕ) y.1 :=
  reachesIn_of_mem_depthMasked_reachSet s (G.fullMask_subset K) _ hy

end Skeleton

end PricedGrammars
