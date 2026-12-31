/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.FragmentInlining

/-!
# The order of INLINE steps, and KEEP's row total over the indexed grafts

Two single INLINE steps on a fragment system commute when neither reads the row the other
rewrites: the step at `(F₁, i₁)` rewrites the row of the root `R₁` of `F₁` and reads the row of the
rule `X₁` of the hole `i₁`, and the same for `(F₂, i₂)`; if `X₁ ≠ R₂`, `X₂ ≠ R₁`, the two fragments
differ and neither is a graft of the other, the two orders give the same system. On a tiling
system of a skeleton whose rules are productive the last condition always holds. A system is
determined by its set of fragments, so a word of steps is determined by the set of fragments it
ends with; lifts depend only on the set added
(`CountableSkeleton.FragmentSystem.lift_lift`).

KEEP's row total at a step is also stated for the grafts as an indexed family (one graft per
fragment of the hole's row, with no identification of equal fragments): the total of the
remaining fragments plus that of the grafts, plus `F`'s row, is the old total plus `F`'s row times
the total of the hole's row, with no hypothesis.

## Main results

* `CountableSkeleton.FragmentSystem.ext` — a system is determined by its fragments.
* `CountableSkeleton.FragmentSystem.inlineAt_comm` — two steps that do not read each other's
  rewritten row, at distinct fragments neither of which is a graft of the other, commute.
* `CountableSkeleton.FragmentSystem.IsTiling.inlineAt_comm` — on a tiling system of a skeleton
  whose rules are productive, two steps at distinct fragments commute when neither reads the row
  the other rewrites.
* `CountableSkeleton.FragmentSystem.tsum_mass_inlineAt_indexed` — KEEP's row total at a step over
  the indexed grafts; any system, any row function.

## Modeling decisions

* **Steps are the set operation `inlineAt`**: remove `F`, add its grafts at the hole by the
  fragments of the hole's row in the current system.
* **Indexed grafts.** The inline row has one production per pair (fragment, fragment of
  the hole's row), with no deduplication; `tsum_mass_inlineAt_indexed` sums over these pairs.

## Scope

When one step reads the row the other rewrites (`X₁ = R₂`), the two orders graft different rows
and are not claimed to agree; no statement about such pairs is made here. The step order of
infinitely many steps is not treated: the limit is the set of stable fragments
(`CountableSkeleton.FragmentSystem.liminf_depthSystem`), which names no order.

## Tags

countable skeleton, inlining, fragment, order of steps, KEEP
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal BigOperators

namespace PricedGrammars

namespace CountableSkeleton

universe u v

variable {V : Type u} {G : CountableSkeleton.{u, v} V} {W : Set V}

namespace FragmentSystem

/-- **A system is determined by its fragments.** -/
theorem ext {K K' : G.FragmentSystem W} (h : K.frags = K'.frags) : K = K' := by
  cases K
  cases K'
  subst h
  rfl

/-- A fragment of the system other than `F` stays a fragment after the step at `F`. -/
def FragmentSet.ofInlineAt {K : G.FragmentSystem W} {R₁ R₂ : W} (F₁ : K.FragmentSet R₁) (i₁ :
    F₁.1.Hole)
    (F₂ : K.FragmentSet R₂) (hF : (⟨R₂.1, F₂.1⟩ : Σ R : V, G.Fragment R) ≠ ⟨R₁.1, F₁.1⟩) :
    (K.inlineAt F₁ i₁).FragmentSet R₂ :=
  ⟨F₂.1, Or.inl ⟨F₂.2, hF⟩⟩

/-- At a rule other than the rewritten one, the row after a step is the row before. -/
theorem mem_inlineAt_frags_iff_of_ne (K : G.FragmentSystem W) {R : W} (F : K.FragmentSet R)
    (i : F.1.Hole) {X : V} (hX : X ≠ R.1) (H : G.Fragment X) :
    (⟨X, H⟩ : Σ R : V, G.Fragment R) ∈ (K.inlineAt F i).frags ↔ ⟨X, H⟩ ∈ K.frags := by
  constructor
  · rintro (⟨h, -⟩ | ⟨H', -, he⟩)
    · exact h
    · exact absurd (congrArg Sigma.fst he) hX
  · intro h
    exact Or.inl ⟨h, fun he => hX (congrArg Sigma.fst he)⟩

/-- The grafts of a fragment read the row of its hole: a step at another fragment, whose root is not
the rule of the hole, leaves them unchanged. -/
theorem graftsAt_inlineAt_of_ne (K : G.FragmentSystem W) {R₁ R₂ : W} (F₁ : K.FragmentSet R₁)
    (i₁ : F₁.1.Hole) (F₂ : K.FragmentSet R₂) (hF : (⟨R₂.1, F₂.1⟩ : Σ R : V, G.Fragment R) ≠ ⟨R₁.1,
        F₁.1⟩)
    (i₂ : F₂.1.Hole) (h₂ : F₂.1.holeRule i₂ ≠ R₁.1) :
    (K.inlineAt F₁ i₁).graftsAt (FragmentSet.ofInlineAt F₁ i₁ F₂ hF) i₂ = K.graftsAt F₂ i₂ := by
  ext x
  simp only [graftsAt, FragmentSet.ofInlineAt, Set.mem_ofPred_eq]
  exact exists_congr fun H => and_congr_left fun _ =>
    mem_inlineAt_frags_iff_of_ne K F₁ i₁ h₂ H

/-- **Two INLINE steps commute when neither reads the row the other rewrites**: at distinct
fragments `F₁` at `R₁` and `F₂` at `R₂`, with holes at `X₁ ≠ R₂` and `X₂ ≠ R₁`, and neither
fragment a graft of the other, the two orders give the same system. -/
theorem inlineAt_comm (K : G.FragmentSystem W) {R₁ R₂ : W} (F₁ : K.FragmentSet R₁) (i₁ : F₁.1.Hole)
    (F₂ : K.FragmentSet R₂) (i₂ : F₂.1.Hole)
    (hF : (⟨R₂.1, F₂.1⟩ : Σ R : V, G.Fragment R) ≠ ⟨R₁.1, F₁.1⟩)
    (h₁ : F₁.1.holeRule i₁ ≠ R₂.1) (h₂ : F₂.1.holeRule i₂ ≠ R₁.1)
    (hg₁ : (⟨R₂.1, F₂.1⟩ : Σ R : V, G.Fragment R) ∉ K.graftsAt F₁ i₁)
    (hg₂ : (⟨R₁.1, F₁.1⟩ : Σ R : V, G.Fragment R) ∉ K.graftsAt F₂ i₂) :
    (K.inlineAt F₁ i₁).inlineAt (FragmentSet.ofInlineAt F₁ i₁ F₂ hF) i₂ =
      (K.inlineAt F₂ i₂).inlineAt (FragmentSet.ofInlineAt F₂ i₂ F₁ (Ne.symm hF)) i₁ := by
  refine ext ?_
  have e₂ := graftsAt_inlineAt_of_ne K F₁ i₁ F₂ hF i₂ h₂
  have e₁ := graftsAt_inlineAt_of_ne K F₂ i₂ F₁ (Ne.symm hF) i₁ h₁
  change ((K.inlineAt F₁ i₁).frags \ {⟨R₂.1, F₂.1⟩}) ∪ _ =
    ((K.inlineAt F₂ i₂).frags \ {⟨R₁.1, F₁.1⟩}) ∪ _
  rw [e₁, e₂]
  ext x
  simp only [inlineAt, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · rintro (⟨⟨h, h'⟩ | h, h''⟩ | h)
    · exact Or.inl ⟨Or.inl ⟨h, h''⟩, h'⟩
    · exact Or.inr h
    · refine Or.inl ⟨Or.inr h, ?_⟩
      rintro rfl
      exact hg₂ h
  · rintro (⟨⟨h, h'⟩ | h, h''⟩ | h)
    · exact Or.inl ⟨Or.inl ⟨h, h''⟩, h'⟩
    · exact Or.inr h
    · refine Or.inl ⟨Or.inr h, ?_⟩
      rintro rfl
      exact hg₁ h

/-- **On a tiling system of a skeleton with productive rules, two INLINE steps at distinct
fragments commute when neither reads the row the other rewrites.** -/
theorem IsTiling.inlineAt_comm {K : G.FragmentSystem W} (hK : K.IsTiling)
    (hW : ∀ S ∈ W, G.IsProductive S) {R₁ R₂ : W} (F₁ : K.FragmentSet R₁) (i₁ : F₁.1.Hole)
    (F₂ : K.FragmentSet R₂) (i₂ : F₂.1.Hole)
    (hF : (⟨R₂.1, F₂.1⟩ : Σ R : V, G.Fragment R) ≠ ⟨R₁.1, F₁.1⟩)
    (h₁ : F₁.1.holeRule i₁ ≠ R₂.1) (h₂ : F₂.1.holeRule i₂ ≠ R₁.1) :
    (K.inlineAt F₁ i₁).inlineAt (FragmentSet.ofInlineAt F₁ i₁ F₂ hF) i₂ =
      (K.inlineAt F₂ i₂).inlineAt (FragmentSet.ofInlineAt F₂ i₂ F₁ (Ne.symm hF)) i₁ := by
  refine FragmentSystem.inlineAt_comm K F₁ i₁ F₂ i₂ hF h₁ h₂ ?_ ?_
  · rintro ⟨H, hH, he⟩
    exact hK.graftAt_notMem hW F₁ i₁ hH (he ▸ F₂.2)
  · rintro ⟨H, hH, he⟩
    exact hK.graftAt_notMem hW F₂ i₂ hH (he ▸ F₁.2)

/-- **KEEP's row total at a step, over the indexed grafts**: the total of the fragments of `R`'s
row other than `F`, plus the total of the grafts `F[i := H]` indexed by the fragments `H` of the
hole's row, plus `F`'s row, is the old total plus `F`'s row times the total of the hole's row.
Where the hole's row has total one, the new total is the old one. -/
theorem tsum_mass_inlineAt_indexed (Q : ∀ R, G.Production R → ℝ≥0∞) (K : G.FragmentSystem W)
    {R : W} (F : K.FragmentSet R) (i : F.1.Hole) :
    ∑' F' : {F' : K.FragmentSet R // F' ≠ F}, F'.1.1.mass Q +
        ∑' H : K.FragmentSet ⟨F.1.holeRule i, F.holeRule_mem i⟩, (F.1.graftAt i H.1).mass Q +
        F.1.mass Q =
      ∑' F' : K.FragmentSet R, F'.1.mass Q +
        F.1.mass Q * ∑' H : K.FragmentSet ⟨F.1.holeRule i, F.holeRule_mem i⟩, H.1.mass Q := by
  classical
  have hg := tsum_mass_graftAt Q F i
  have hrow : ∑' F' : {F' : K.FragmentSet R // F' ≠ F}, F'.1.1.mass Q + F.1.mass Q =
      ∑' F' : K.FragmentSet R, F'.1.mass Q := by
    rw [ENNReal.tsum_eq_add_tsum_ite F, add_comm]
    congr 1
    refine (tsum_subtype ({F' | F' ≠ F} : Set (K.FragmentSet R)) (fun x : K.FragmentSet R
        => x.1.mass Q)).trans
      (tsum_congr fun x => ?_)
    by_cases hx : x = F <;> simp [hx]
  rw [add_right_comm, hrow]
  congr 1

end FragmentSystem

end CountableSkeleton

end PricedGrammars

end
