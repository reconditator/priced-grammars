/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Skeleton.ComponentStructure
public import PricedGrammars.Witness.DialLimitChargeWitness

/-!
# Witness: the dial-limit charge witness sits above two cyclic components apart

On the skeleton `T → ⟨A⟩ | ⟨B⟩ | t`, `A → ⟨A⟩⟨A⟩ | a`, `B → ⟨B⟩⟨B⟩ | b` of
`DialLimitChargeWitness.skeleton` (`T = 0`, `A = 1`, `B = 2`), the rules `A` and `B` each form a
cyclic component, the two components are distinct, neither reaches the other, and `T` reaches
both.

## Main results

* `DialLimitChargeWitness.cycComponents_skeleton` — `{A}` and `{B}` are cyclic components of the
  skeleton, `{A} ≠ {B}`, `A` does not reach `B`, `B` does not reach `A`, and `T` reaches `A` and
  `B`.

## Modeling decisions

* A cyclic component is a member of `Condensation.cycComponents`; reaching is
  `Condensation.ReachByStep`, along a nonempty path of references.
* The skeleton is `DialLimitChargeWitness.skeleton` itself; nothing about it is restated.

## Scope

* Only the shape of the dependency graph is stated here; the law, the charge and the dial limit
  are not treated here.

## Tags

witness, cyclic component, reach, dial limit
-/

@[expose] public section

namespace PricedGrammars

namespace DialLimitChargeWitness

open Condensation

/-- In the witness skeleton, from `A` the only referenced rule is `A`. -/
theorem refs_one {S : Fin 3} (h : Refs skeleton 1 S) : S = 1 := by
  obtain ⟨p, hp⟩ := h
  by_contra hS
  exact hp (by simp [hS])

/-- In the witness skeleton, from `B` the only referenced rule is `B`. -/
theorem refs_two {S : Fin 3} (h : Refs skeleton 2 S) : S = 2 := by
  obtain ⟨p, hp⟩ := h
  by_contra hS
  exact hp (by simp [hS])

/-- In the witness skeleton, from `A` the only reached rule is `A`. -/
theorem reach_one {S : Fin 3} (h : ReachByStep skeleton 1 S) : S = 1 := by
  induction h with
  | single h => exact refs_one h
  | tail _ h ih => exact refs_one (ih ▸ h)

/-- In the witness skeleton, from `B` the only reached rule is `B`. -/
theorem reach_two {S : Fin 3} (h : ReachByStep skeleton 2 S) : S = 2 := by
  induction h with
  | single h => exact refs_two h
  | tail _ h ih => exact refs_two (ih ▸ h)

/-- In the witness skeleton `A` references itself. -/
theorem refs_one_one : Refs skeleton 1 1 := ⟨⟨0, by decide⟩, by simp⟩

/-- In the witness skeleton `B` references itself. -/
theorem refs_two_two : Refs skeleton 2 2 := ⟨⟨0, by decide⟩, by simp⟩

/-- **Two cyclic components that do not reach each other, both below `T`.** On the skeleton
`T → ⟨A⟩ | ⟨B⟩ | t`, `A → ⟨A⟩⟨A⟩ | a`, `B → ⟨B⟩⟨B⟩ | b`, the singletons `{A}` and `{B}` are
distinct cyclic components, `A` does not reach `B`, `B` does not reach `A`, and `T` reaches both. -/
theorem cycComponents_skeleton :
    ({1} : Finset (Fin 3)) ∈ cycComponents skeleton ∧
      ({2} : Finset (Fin 3)) ∈ cycComponents skeleton ∧ ({1} : Finset (Fin 3)) ≠ {2} ∧
      ¬ ReachByStep skeleton 1 2 ∧ ¬ ReachByStep skeleton 2 1 ∧ ReachByStep skeleton 0 1 ∧
        ReachByStep skeleton 0 2 := by
  have hcomp1 : component skeleton 1 = {1} := by
    ext S
    simp only [component, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h ↦ h.elim id fun h ↦ reach_one h.1, Or.inl⟩
  have hcomp2 : component skeleton 2 = {2} := by
    ext S
    simp only [component, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h ↦ h.elim id fun h ↦ reach_two h.1, Or.inl⟩
  refine ⟨(mem_cycComponents _ _).2 ⟨1, fun h ↦ h.2 refs_one_one, hcomp1⟩,
    (mem_cycComponents _ _).2 ⟨2, fun h ↦ h.2 refs_two_two, hcomp2⟩, by decide,
    fun h ↦ absurd (reach_one h) (by decide), fun h ↦ absurd (reach_two h) (by decide),
    Relation.TransGen.single ⟨⟨0, by decide⟩, by simp⟩,
    Relation.TransGen.single ⟨⟨1, by decide⟩, by simp⟩⟩

end DialLimitChargeWitness

end PricedGrammars
