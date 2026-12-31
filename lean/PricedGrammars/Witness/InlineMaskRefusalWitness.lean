/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.ReferenceInlining

/-!
# The inline's mask can be refused: two witness grammars

Inlining a reference is the lift of the site's two-node blocks followed by the mask of the
inlined production as one step. That step is formed only when the mask is not refused: no rule
the start reaches through the kept productions fails to derive within them. It is not refused
when every rule the start reaches in `G` finishes (`Skeleton.InlineSite.not_isMaskRefused_lift`),
hence on every productive and every admissible grammar. These two grammars show that the
hypothesis cannot be dropped, and that it cannot be weakened to "the start finishes".

* The loop `s → ⟨s⟩`: one rule whose one production references it. Nothing finishes; inlining
  the reference leaves a rule whose every production references itself.
* The tail `0 → ⟨1⟩ | a`, `1 → ⟨1⟩ | ⟨1⟩`: the start finishes (through `a`), but it reaches `1`,
  from which nothing finishes. Inlining the reference to `1` in `0 → ⟨1⟩` keeps a production of
  `0` that reaches `1`, so the inline's mask is refused at `0`.

## Main definitions

* `InlineMaskRefusalWitness.loopGraph`, `InlineMaskRefusalWitness.loopSite` — the loop and its
  one reference.
* `InlineMaskRefusalWitness.tailGraph`, `InlineMaskRefusalWitness.tailSite` — the tail and the
  reference to `1` in `0 → ⟨1⟩`.

## Main results

* `InlineMaskRefusalWitness.loopSite_isMaskRefused` — on the loop, the inline's mask is refused
  at the start; `loopGraph_isMaskRefused_univ` — and the loop's own mask by all its productions
  is refused there (the hypothesis of the inline fails).
* `InlineMaskRefusalWitness.tailSite_isMaskRefused` — on the tail, the inline's mask is refused
  at `0`, although the start finishes in `G` (`tailGraph_isProductive_zero`) and derives within
  the inline's kept set on the lift (`tailSite_isMaskProductive_zero`);
  `tailGraph_isMaskRefused_univ` — the tail's own mask by all its productions is refused at `0`.

## Modeling decisions

* **The refusal is the mask's own criterion** (`Skeleton.IsMaskRefused` of the lift by
  `Skeleton.InlineSite.keptSet`): some rule the start reaches through kept productions does not
  derive within them. Its negation is exactly what forms the mask as one step.
* **Skeletons only.** Charges, shares and surcharges play no part; surcharges are `0`.

## Scope

* Two concrete grammars, both not productive (so neither is admissible), as witnesses that the
  inlining's formation hypothesis (every rule the start reaches finishes) is needed, and that a
  finishing start is not enough. On a productive or admissible grammar the inline's mask is never
  refused (`Skeleton.InlineSite.not_isMaskRefused_lift_of_productive`).

## Tags

witness, inlining, mask, refusal
-/

@[expose] public section

namespace PricedGrammars

namespace InlineMaskRefusalWitness

open Skeleton BlockLift

/-! ### The loop: nothing finishes (`s → ⟨s⟩`) -/

/-- **The loop** `s → ⟨s⟩`: one rule, one production referencing the rule once. -/
def loopGraph : Skeleton Unit where
  Production _ := Fin 1
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ _ _ := 1
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The inline site of the loop: its one reference, inlined. -/
def loopSite : loopGraph.InlineSite where
  rule := ()
  prod := (0 : Fin 1)
  target := ()
  ref := ⟨0, Nat.one_pos⟩

/-- **The inline's mask is refused on the loop**: on the lift, every production of the start
references the start, so the start does not derive within the kept set. -/
theorem loopSite_isMaskRefused :
    (liftGraph loopGraph loopSite.blocks).IsMaskRefused loopSite.keptSet () := by
  suffices hng : ∀ R, (liftGraph loopGraph loopSite.blocks).IsMaskProductive loopSite.keptSet R →
      False from ⟨(), .refl, hng ()⟩
  intro R h
  induction h with
  | @step R p _ _ ih =>
    refine ih () ?_
    rcases p with q | β
    · exact one_ne_zero
    · obtain ⟨x, hx⟩ := loopSite.exists_eq_block β
      obtain ⟨rfl, hb⟩ := Sigma.mk.inj_iff.1 hx
      change β.1.frontierMult () ≠ 0
      rw [eq_of_heq hb]
      have hf := loopSite.block_frontierMult x ()
      rw [if_pos rfl] at hf
      change _ + 1 = 1 + 1 at hf
      omega

/-- **The inline's hypothesis fails on the loop**: the loop's mask by all its productions is
refused at the start. -/
theorem loopGraph_isMaskRefused_univ :
    loopGraph.IsMaskRefused (fun _ => Finset.univ) () := by
  by_contra h
  exact loopSite.not_isMaskRefused_lift h loopSite_isMaskRefused

/-! ### The tail: the start finishes, a rule it reaches does not (`0 → ⟨1⟩ | a`, `1 → ⟨1⟩`) -/

/-- **The tail** `0 → ⟨1⟩ | a`, `1 → ⟨1⟩ | ⟨1⟩`: two rules with two productions each. -/
def tailGraph : Skeleton (Fin 2) where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if R = 0 ∧ p = 1 then 0 else if S = 1 then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The inline site of the tail: the reference to `1` in `0 → ⟨1⟩`, inlined. -/
def tailSite : tailGraph.InlineSite where
  rule := 0
  prod := (0 : Fin 2)
  target := 1
  ref := ⟨0, by decide⟩

/-- The start of the tail finishes in `G`. -/
theorem tailGraph_isProductive_zero : tailGraph.IsProductive 0 :=
  .step (1 : Fin 2) fun S hS => (hS (by simp [tailGraph])).elim

/-- On the lift, the start of the tail still derives within the inline's kept set. -/
theorem tailSite_isMaskProductive_zero :
    (liftGraph tailGraph tailSite.blocks).IsMaskProductive tailSite.keptSet 0 :=
  .step (.inl (1 : Fin 2))
    (tailSite.mem_keptSet.2 fun h =>
      absurd (Sum.inl_injective (eq_of_heq (Sigma.mk.inj_iff.1 h).2) : (1 : Fin 2) = 0)
        (by decide))
    fun S hS => (hS (by change tailGraph.mult 0 (1 : Fin 2) S = 0; simp [tailGraph])).elim

/-- **The inline's mask is refused on the tail**, although the start finishes: the start reaches
`1` through the kept block production, and `1` does not derive within the kept set. -/
theorem tailSite_isMaskRefused :
    (liftGraph tailGraph tailSite.blocks).IsMaskRefused tailSite.keptSet 0 := by
  have hng : ∀ R, (liftGraph tailGraph tailSite.blocks).IsMaskProductive tailSite.keptSet R →
      R = 1 → False := by
    intro R h
    induction h with
    | @step R p _ _ ih =>
      intro hR
      subst hR
      rcases p with q | β
      · exact ih 1 (by change tailGraph.mult 1 q 1 ≠ 0; simp [tailGraph]) rfl
      · obtain ⟨x, hx⟩ := tailSite.exists_eq_block β
        exact absurd ((Sigma.mk.inj_iff.1 hx).1 : (1 : Fin 2) = 0) (by decide)
  refine ⟨1, CountFlow.UsedReaches.refl.step
    (.inr ⟨tailSite.block (0 : Fin 2), tailSite.block_mem_blocksAt _⟩)
    (tailSite.mem_keptSet.2 fun h => Sum.inr_ne_inl (eq_of_heq (Sigma.mk.inj_iff.1 h).2)) ?_,
    fun h => hng 1 h rfl⟩
  have hf := tailSite.block_frontierMult (0 : Fin 2) 1
  change _ + (if (1 : Fin 2) = 1 then 1 else 0) =
    tailGraph.mult 0 (0 : Fin 2) 1 + tailGraph.mult 1 (0 : Fin 2) 1 at hf
  have h1 : tailGraph.mult 0 (0 : Fin 2) 1 = 1 := by simp [tailGraph]
  have h2 : tailGraph.mult 1 (0 : Fin 2) 1 = 1 := by simp [tailGraph]
  rw [if_pos rfl, h1, h2] at hf
  change (tailSite.block (0 : Fin 2)).frontierMult 1 ≠ 0
  omega

/-- **The inline's hypothesis fails on the tail**: the tail's mask by all its productions is
refused at `0`, although the start finishes. -/
theorem tailGraph_isMaskRefused_univ :
    tailGraph.IsMaskRefused (fun _ => Finset.univ) 0 := by
  by_contra h
  exact tailSite.not_isMaskRefused_lift h tailSite_isMaskRefused

end InlineMaskRefusalWitness

end PricedGrammars
