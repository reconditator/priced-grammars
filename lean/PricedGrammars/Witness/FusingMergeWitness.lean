/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Skeleton.ComponentStructure
public import PricedGrammars.StructureChange.TwinMergeSplitWitness
import PricedGrammars.StructureChange.ChargedSplit

/-!
# A fusing merge can raise linear to branching

On the skeleton `s → ⟨A⟩⟨B⟩`, `A → ⟨A⟩⟨B⟩ | a`, `B → ⟨B⟩⟨B⟩ | a`, the component of `A` is `{A}` and
is linear: its one stay references `A` once, and `B` lies outside the component. Merging `A` with
`B` gives `[A] → ⟨[A]⟩⟨[A]⟩ | a`, whose component is branching. So
`Merge.isLinearComponent_vmap_iff` and `Merge.isBranchingComponent_vmap_iff` need their hypothesis
that the merge fuses no components.

## Main definitions

* `FusingMergeWitness.linearGraph` — the skeleton on three rules.
* `FusingMergeWitness.fusedGraph` — the merged skeleton on two rules.
* `FusingMergeWitness.fuseMerge` — the merge identifying `A` and `B`.

## Main results

* `FusingMergeWitness.isLinearComponent_one` — the component of `A` is linear.
* `FusingMergeWitness.isBranchingComponent_vmap_one` — along every merge of the skeleton identifying
  exactly `A` and `B` (bisimulation or not), the component of the image of `A` is branching.
* `FusingMergeWitness.fusing_merge_witness` — the component of `A` is linear; a bisimulation merge
  identifying exactly `A` and `B` exists; and every merge identifying exactly `A` and `B` makes
  the component of the image of `A` branching.

## Modeling decisions

* **Rules and productions.** Rules are `Fin 3` (`s = 0`, `A = 1`, `B = 2`); every rule other
  than the start has two productions, production `0` the referencing one and production `1`
  terminal. Every surcharge is zero; no charge is read.
* **The merge as a coarsening from reference counts** (`GrammarCoarsening.Coarsening.ofRefCount`),
  checked by finite computation on multiplicities.

## Scope

One concrete skeleton, a witness grammar. The branching conclusion is proved for every merge
whose rule map identifies exactly `A` and `B`; the bisimulation property is needed only for the
existence of such a merge, not for the conclusion.

## Tags

witness, bisimulation merge, shape, linear component, branching component
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace FusingMergeWitness

open Skeleton GrammarCoarsening Condensation

/-- **The witness skeleton**: rules `s = 0`, `A = 1`, `B = 2`; `s → ⟨A⟩⟨B⟩` (one production),
`A → ⟨A⟩⟨B⟩ | a`, `B → ⟨B⟩⟨B⟩ | a` (production `0` the referencing one, production `1`
terminal); every surcharge zero. -/
def linearGraph : Skeleton (Fin 3) where
  Production R := Fin (if R = 0 then 1 else 2)
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S :=
    if R = 0 then (if S = 1 ∨ S = 2 then 1 else 0)
    else if p.val = 0 then (if R = 1 then (if S = 1 ∨ S = 2 then 1 else 0)
      else if S = 2 then 2 else 0)
    else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **The merged skeleton**: rules `s = 0`, `[A] = 1`; `s → ⟨[A]⟩⟨[A]⟩`,
`[A] → ⟨[A]⟩⟨[A]⟩ | a`; every surcharge zero. -/
def fusedGraph : Skeleton (Fin 2) where
  Production T := Fin (if T = 0 then 1 else 2)
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult T q S :=
    if T = 0 then (if S = 1 then 2 else 0)
    else if q.val = 0 then (if S = 1 then 2 else 0)
    else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The rule map of the merge: the start to the start, `A` and `B` to `[A]`. -/
def fuseMap (R : Fin 3) : Fin 2 := if R = 0 then 0 else 1

/-- The production map of the merge: a production goes to the production of the same index. -/
def fuseProductionMap (R : Fin 3) : linearGraph.Production R ≃ fusedGraph.Production (fuseMap R) :=
  finCongr (by fin_cases R <;> rfl)

/-- **The merge identifying `A` and `B`**, as a coarsening. -/
noncomputable def fuseCoarsening : Coarsening linearGraph fusedGraph :=
  Coarsening.ofRefCount fuseMap (fun R p => fuseProductionMap R p) (by decide)

/-- **The merge identifying `A` and `B`**, as the merge. -/
noncomputable def fuseMerge : Merge linearGraph 0 fusedGraph where
  toCoarsening := fuseCoarsening
  vmap_surjective := by
    change Function.Surjective fuseMap
    decide
  start_fiber := by
    change ∀ R, fuseMap R = fuseMap 0 → R = 0
    decide
  emap_onto A q := by
    fin_cases A
    · exact ⟨0, (fuseProductionMap 0).symm q,
        congrArg (Sigma.mk _) ((fuseProductionMap 0).apply_symm_apply q)⟩
    · exact ⟨1, (fuseProductionMap 1).symm q,
        congrArg (Sigma.mk _) ((fuseProductionMap 1).apply_symm_apply q)⟩

/-- The rules a rule of the witness skeleton references. -/
theorem linear_child (R : Fin 3) (p : linearGraph.Production R) (S : Fin 3)
    (h : linearGraph.mult R p S ≠ 0) :
    (R = 0 ∧ (S = 1 ∨ S = 2)) ∨ (R = 1 ∧ (S = 1 ∨ S = 2)) ∨ (R = 2 ∧ S = 2) := by
  revert h
  revert R S
  decide

/-- Every rule reachable from `A` is `A` or `B`. -/
theorem reach_one {T : Fin 3} (h : Condensation.ReachByStep linearGraph 1 T) : T = 1 ∨ T = 2 := by
  induction h with
  | single h =>
    obtain ⟨p, hp⟩ := h
    rcases linear_child _ p _ hp with ⟨h0, -⟩ | ⟨-, hS⟩ | ⟨h0, -⟩
    · exact absurd h0 (by decide)
    · exact hS
    · exact absurd h0 (by decide)
  | tail _ h ih =>
    obtain ⟨p, hp⟩ := h
    rcases linear_child _ p _ hp with ⟨h0, -⟩ | ⟨-, hS⟩ | ⟨-, hS⟩
    · rcases ih with h1 | h1 <;> exact absurd (h1.symm.trans h0) (by decide)
    · exact hS
    · exact Or.inr hS

/-- Every rule reachable from `B` is `B`. -/
theorem reach_two {T : Fin 3} (h : Condensation.ReachByStep linearGraph 2 T) : T = 2 := by
  induction h with
  | single h =>
    obtain ⟨p, hp⟩ := h
    rcases linear_child _ p _ hp with ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨-, hS⟩
    · exact absurd h0 (by decide)
    · exact absurd h0 (by decide)
    · exact hS
  | tail _ h ih =>
    obtain ⟨p, hp⟩ := h
    subst ih
    rcases linear_child _ p _ hp with ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨-, hS⟩
    · exact absurd h0 (by decide)
    · exact absurd h0 (by decide)
    · exact hS

/-- **The component of `A` is `{A}`**: `B` does not reach back to `A`, and `A` does not reach the
start. -/
theorem component_one : component linearGraph 1 = {1} := by
  refine Finset.eq_singleton_iff_unique_mem.mpr ⟨mem_component_self _ _, fun S hS => ?_⟩
  rcases (mem_component_iff _ _ _).mp hS with h | ⟨h1S, hS1⟩
  · exact h
  · rcases reach_one h1S with h | rfl
    · exact h
    · exact absurd (reach_two hS1) (by decide)

/-- **The component of `A` is linear**: `A` references itself, and its one stay keeps one
reference occurrence in the component. -/
theorem isLinearComponent_one : IsLinearComponent linearGraph 1 := by
  refine ⟨fun h => h.2 ⟨⟨0, by decide⟩, by decide⟩, fun S hS p => ?_⟩
  rw [component_one, Finset.mem_singleton] at hS
  subst hS
  rw [stayMult, component_one, Finset.sum_singleton]
  revert p
  decide

/-- **A merge identifying exactly `A` and `B` makes the component of `[A]` branching**: the image of
the referencing production of `A` keeps both its reference occurrences in the component. -/
theorem isBranchingComponent_vmap_one {U : Type} [Fintype U] [DecidableEq U] {H : Skeleton U}
    (μ : Merge linearGraph 0 H)
    (hpat : ∀ R S : Fin 3, μ.vmap R = μ.vmap S ↔ R = S ∨ ((R = 1 ∨ R = 2) ∧ (S = 1 ∨ S = 2))) :
    IsBranchingComponent H (μ.vmap 1) := by
  have h21 : μ.vmap 2 = μ.vmap 1 := (hpat 2 1).2 (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩)
  refine ⟨μ.vmap 1, mem_component_self _ _, μ.emap 1 ⟨0, by decide⟩, ?_⟩
  refine le_of_le_of_eq ?_ (μ.toCoarsening.stayMult_vmap_eq_sum 1 _).symm
  calc 2 = ∑ S' ∈ ({1, 2} : Finset (Fin 3)), linearGraph.mult 1 ⟨0, by decide⟩ S' := by decide
    _ ≤ _ := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun S' hS' => ?_)
        fun _ _ _ => Nat.zero_le _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_insert.mp hS' with rfl | hS'
      · exact mem_component_self _ _
      · rw [Finset.mem_singleton.mp hS']
        exact h21 ▸ mem_component_self _ _

/-- **A fusing merge can raise linear to branching.** On the witness skeleton the component of `A`
is linear; a bisimulation merge identifying exactly `A` and `B` exists; and every merge
identifying exactly `A` and `B` makes the component of the image of `A` branching. -/
theorem fusing_merge_witness :
    IsLinearComponent linearGraph 1 ∧
    (∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (H : Skeleton U)
      (μ : Merge linearGraph 0 H), μ.IsBisimulation ∧
      ∀ R S : Fin 3, μ.vmap R = μ.vmap S ↔ R = S ∨ ((R = 1 ∨ R = 2) ∧ (S = 1 ∨ S = 2))) ∧
    ∀ {U : Type} [Fintype U] [DecidableEq U] (H : Skeleton U)
      (μ : Merge linearGraph 0 H),
      (∀ R S : Fin 3, μ.vmap R = μ.vmap S ↔ R = S ∨ ((R = 1 ∨ R = 2) ∧ (S = 1 ∨ S = 2))) →
        IsBranchingComponent H (μ.vmap 1) := by
  refine ⟨isLinearComponent_one, ⟨Fin 2, inferInstance, inferInstance, fusedGraph, fuseMerge,
    fun R => (fuseProductionMap R).bijective, fun R S => ?_⟩, fun _ μ hpat => ?_⟩
  · change fuseMap R = fuseMap S ↔ _
    revert R S
    decide
  · exact isBranchingComponent_vmap_one μ hpat

end FusingMergeWitness

end PricedGrammars
