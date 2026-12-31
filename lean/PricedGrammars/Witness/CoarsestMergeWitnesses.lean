/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.CoarsestMerge

/-!
# Two witnesses for the coarsest merge

Two small grammars, computed exactly.

* `CoarsestMergeWitness.fuse`: `s → ⟨A⟩`, `A → ⟨A⟩⟨B⟩ | a`, `B → ⟨B⟩⟨B⟩ | a`. The coarsest merge
  fuses `A` and `B`, although they lie in different components of the dependency graph (`B` never
  reaches `A`); the component-respecting coarsest merge is the identity.
* `CoarsestMergeWitness.start`: `s → ⟨A⟩ | t`, `A → ⟨s⟩ | t`. Swapping `s` and `A` is an
  isomorphism of the skeleton with start `s` onto itself with start `A`, and the two rules are
  twins under the one-class equivalence; yet the coarsest merge is the identity, because the
  start is a class alone.

## Main results

* `CoarsestMergeWitness.fuse_coarsestMerge_iff`,
  `CoarsestMergeWitness.fuse_two_not_mem_component_one`,
  `CoarsestMergeWitness.fuse_coarsestMergeInComponents_iff` — the classes of the coarsest merge of
  `fuse`, the two components, and the identity component-respecting merge.
* `CoarsestMergeWitness.startSwap`, `CoarsestMergeWitness.start_twins_top`,
  `CoarsestMergeWitness.start_coarsestMerge_iff` — the isomorphism, the twins, and the identity
  merge.

## Modeling decisions

* Rules are `Fin 3` (`s = 0`, `A = 1`, `B = 2`) and `Fin 2` (`s = 0`, `A = 1`); production `0` is
  the referencing one and production `1` the terminal one (the start of `fuse` has only
  production `0`); every surcharge is zero.

## Scope

These are witnesses: they show that the coarsest merge may fuse components and that the start's
class is kept alone even when the start has a twin up to renaming. Nothing general is claimed.

## Tags

coarsest merge, witness, bisimulation, components
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace CoarsestMergeWitness

open Skeleton

/-! ### Components may be fused -/

/-- **The fusing witness**: rules `s = 0`, `A = 1`, `B = 2`; `s → ⟨A⟩` (one production),
`A → ⟨A⟩⟨B⟩ | a`, `B → ⟨B⟩⟨B⟩ | a` (production `0` the stay, production `1` terminal); every
surcharge zero. -/
def fuse : Skeleton (Fin 3) where
  Production R := Fin (if R = 0 then 1 else 2)
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S :=
    if R = 0 then (if S = 1 then 1 else 0)
    else if p.val = 0 then (if R = 1 then (if S = 1 ∨ S = 2 then 1 else 0)
      else if S = 2 then 2 else 0)
    else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The equivalence with the classes `{s}` and `{A, B}`. -/
def fuseClasses : Setoid (Fin 3) where
  r R S := R = S ∨ ((R = 1 ∨ R = 2) ∧ (S = 1 ∨ S = 2))
  iseqv := by
    refine ⟨fun _ => Or.inl rfl, ?_, ?_⟩
    · rintro R S (h | ⟨h1, h2⟩)
      · exact Or.inl h.symm
      · exact Or.inr ⟨h2, h1⟩
    · rintro R S T (h | ⟨h1, h2⟩) (h' | ⟨h1', h2'⟩)
      · exact Or.inl (h.trans h')
      · subst h; exact Or.inr ⟨h1', h2'⟩
      · subst h'; exact Or.inr ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2'⟩

/-- `A` and `B` are twins under the classes `{s}`, `{A, B}`. Here the grammar is the fusing witness.
-/
theorem fuse_twins_one_two : fuse.Twins fuseClasses 1 2 := by
  refine ⟨Equiv.refl _, fun p => ⟨rfl, ?_⟩⟩
  funext t
  induction t using Quotient.ind with
  | _ T =>
    rw [classProfile_eq_sum_mult, classProfile_eq_sum_mult]
    have hcl : ∀ R S : Fin 3,
        fuseClasses R S ↔ R = S ∨ ((R = 1 ∨ R = 2) ∧ (S = 1 ∨ S = 2)) := fun _ _ => Iff.rfl
    simp only [Fin.sum_univ_three, Quotient.eq, hcl]
    obtain ⟨k, hk⟩ := p
    have hk2 : k < 2 := by simpa using hk
    interval_cases k <;> fin_cases T <;> decide +revert

/-- The classes `{s}`, `{A, B}` are a post-fixed point of the splitting. Here the grammar is the
fusing witness. -/
theorem fuseClasses_le_twinSplit : fuseClasses ≤ fuse.twinSplit 0 fuseClasses := by
  refine (fuse.le_twinSplit_iff 0 _).2 ⟨fun R h => ?_, fun R S h => ?_⟩
  · change R = _ ∨ _ at h
    fin_cases R <;> simp_all
  · change R = _ ∨ _ at h
    rcases h with rfl | ⟨h1, h2⟩
    · exact Twins.refl _ _
    · rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact Twins.refl _ _
      · exact fuse_twins_one_two
      · exact fuse_twins_one_two.symm
      · exact Twins.refl _ _

/-- The coarsest merge of the fusing witness has the classes `{s}`, `{A, B}`. -/
theorem fuse_coarsestMerge_iff (R S : Fin 3) :
    fuse.coarsestMerge 0 R S ↔ R = S ∨ ((R = 1 ∨ R = 2) ∧ (S = 1 ∨ S = 2)) := by
  constructor
  · intro h
    have hS : S = 0 → R = 0 := fun hS => (fuse.coarsestMerge_start_iff 0 R).1 (hS ▸ h)
    have hR : R = 0 → S = 0 := fun hR =>
      (fuse.coarsestMerge_start_iff 0 S).1 (hR ▸ (fuse.coarsestMerge 0).symm h)
    fin_cases R <;> fin_cases S <;> simp_all
  · exact fun h => fuse.le_coarsestMerge 0 fuseClasses_le_twinSplit h

/-- Every rule reached from `B` is `B`. Here the grammar is the fusing witness. -/
theorem fuse_reach_two {T : Fin 3} (h : Condensation.ReachByStep fuse 2 T) : T = 2 := by
  have hstep : ∀ {T : Fin 3}, Condensation.Refs fuse 2 T → T = 2 := by
    rintro T ⟨p, hp⟩
    fin_cases T <;> simp_all [fuse]
  induction h with
  | single h => exact hstep h
  | tail _ h ih => subst ih; exact hstep h

/-- `B` does not reach `A`. Here the grammar is the fusing witness. -/
theorem fuse_not_reach_two_one : ¬ Condensation.ReachByStep fuse 2 1 := fun h =>
  absurd (fuse_reach_two h) (by decide)

/-- `B` is not in the component of `A` of the dependency graph. Here the grammar is the fusing
witness. -/
theorem fuse_two_not_mem_component_one : (2 : Fin 3) ∉ Condensation.component fuse 1 := by
  rw [Condensation.mem_component_iff]
  rintro (h | ⟨-, h⟩)
  · exact absurd h (by decide)
  · exact fuse_not_reach_two_one h

/-- `A` is not in the component of `B` of the dependency graph. Here the grammar is the fusing
witness. -/
theorem fuse_one_not_mem_component_two : (1 : Fin 3) ∉ Condensation.component fuse 2 := by
  rw [Condensation.mem_component_iff]
  rintro (h | ⟨h, -⟩)
  · exact absurd h (by decide)
  · exact fuse_not_reach_two_one h

/-- **On the fusing witness the component-respecting coarsest merge is the identity.** -/
theorem fuse_coarsestMergeInComponents_iff (R S : Fin 3) :
    fuse.coarsestMergeInComponents 0 R S ↔ R = S := by
  refine ⟨fun h => ?_, ?_⟩
  · have h1 := (fuse_coarsestMerge_iff R S).1 (fuse.coarsestMergeInComponents_le 0 h)
    have h2 : S ∈ Condensation.component fuse R := fuse.coarsestMergeInComponents_le_componentSetoid
        0 h
    rcases h1 with h1 | ⟨hR, hS⟩
    · exact h1
    · rcases hR with rfl | rfl <;> rcases hS with rfl | rfl
      · rfl
      · exact absurd h2 fuse_two_not_mem_component_one
      · exact absurd h2 fuse_one_not_mem_component_two
      · rfl
  · rintro rfl
    exact (fuse.coarsestMergeInComponents 0).refl' R

/-! ### The start is a class alone -/

/-- **The start witness**: rules `s = 0`, `A = 1`; `s → ⟨A⟩ | t`, `A → ⟨s⟩ | t` (production `0`
the reference, production `1` terminal); every surcharge zero. -/
def start : Skeleton (Fin 2) where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if p.val = 0 ∧ S ≠ R then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- Swapping `s` and `A` is an isomorphism of the start witness with start `s` onto itself with
start `A`. -/
def startSwap : start.SkeletonIso start 0 1 where
  ruleEquiv := Equiv.swap 0 1
  ruleEquiv_start := Equiv.swap_apply_left 0 1
  productionEquiv _ := Equiv.refl _
  mult_eq R p S := by
    change (if p.val = 0 ∧ Equiv.swap (0 : Fin 2) 1 S ≠ Equiv.swap 0 1 R then 1 else 0) =
      (if p.val = 0 ∧ S ≠ R then 1 else 0)
    simp only [ne_eq, (Equiv.injective _).eq_iff]
  cost_eq _ _ := rfl

/-- Every two rules of the start witness are twins under the one-class equivalence. -/
theorem start_twins_top (R R' : Fin 2) : start.Twins ⊤ R R' := by
  refine ⟨Equiv.refl _, fun p => ⟨rfl, ?_⟩⟩
  funext t
  rw [classProfile_eq_sum_mult, classProfile_eq_sum_mult]
  have ht : ∀ S : Fin 2, Quotient.mk (⊤ : Setoid (Fin 2)) S = t := fun S => by
    induction t using Quotient.ind with
    | _ T => exact Quotient.sound trivial
  simp only [ht, if_true, Fin.sum_univ_two]
  obtain ⟨k, hk⟩ := p
  change k < 2 at hk
  interval_cases k <;> fin_cases R <;> fin_cases R' <;> decide +revert

/-- The coarsest merge of the start witness is the identity. -/
theorem start_coarsestMerge_iff (R S : Fin 2) : start.coarsestMerge 0 R S ↔ R = S := by
  constructor
  · intro h
    have hS : S = 0 → R = 0 := fun hS => (start.coarsestMerge_start_iff 0 R).1 (hS ▸ h)
    have hR : R = 0 → S = 0 := fun hR =>
      (start.coarsestMerge_start_iff 0 S).1 (hR ▸ (start.coarsestMerge 0).symm h)
    fin_cases R <;> fin_cases S <;> simp_all
  · rintro rfl
    exact (start.coarsestMerge 0).refl' R

end CoarsestMergeWitness

end PricedGrammars
