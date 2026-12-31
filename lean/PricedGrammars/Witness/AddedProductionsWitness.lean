/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Skeleton.ComponentStructure

/-!
# An added production that keeps the components and changes the shape

Two skeletons on `Fin 2`. In `Skeleton.stayLinearWitness`, rule `0` has the productions
`0 → ⟨0⟩` and `0 → ⟨1⟩`, and rule `1` has one production with no reference. The skeleton
`Skeleton.stayBranchingWitness` is the same with the production `0 → ⟨0⟩⟨0⟩` added. The
added production references only rule `0`, which is reachable from rule `0`, so the components are
unchanged (`Condensation.component_addProductions_eq`); yet the component of rule `0` is linear in
the first skeleton and branching in the second.

So `Skeleton.addProductions_monotone`, which keeps every component when each added production
references only rules reachable from its own rule, cannot be extended to keep the shape (linear or
branching) of a component.

## Main results

* `Skeleton.stayWitnessEmbedding` and `Skeleton.stayBranchingWitness_mult_embedding`
  — the productions of the first skeleton embed into those of the second, multiplicities kept.
* `Skeleton.stayLinearWitness_reach_zero_zero` — rule `0` lies on a cycle.
* `Skeleton.stayBranchingWitness_component_eq` — every component is the same in both
  skeletons.
* `Skeleton.stayLinearWitness_isLinearComponent` — the component of rule `0` is linear before.
* `Skeleton.stayBranchingWitness_isBranchingComponent` and
  `Skeleton.stayBranchingWitness_not_isLinearComponent` — it is branching, and not linear,
  after.
* `Skeleton.addProductions_shape_witness` — the six facts together.

## Modeling decisions

* **Rules and productions are indexed by `Fin`**: rule `0` is the cyclic rule, rule `1` the
  terminal one; the productions of rule `R` are `Fin (![2, 1] R)` before and `Fin (![3, 1] R)`
  after, the added production being the last one of rule `0`.
* **The `cost` field is identically `0`** and is never read.
* **The embedding is `Fin.castLE`** on the productions of each rule.

## Scope

Facts about two concrete skeletons, serving as a witness that adding a production whose
references are reachable from its rule, although it leaves every component unchanged, may change
the shape of a component from linear to branching. Nothing general is claimed here.

## Tags

witness
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

/-- A skeleton on `Fin 2`: rule `0` has a production referencing itself and a production
referencing rule `1`; rule `1` has one production, which references nothing. -/
def stayLinearWitness : Skeleton (Fin 2) where
  Production R := Fin (![2, 1] R)
  eFin _ := inferInstance
  nonempty R := by fin_cases R <;> exact ⟨⟨0, by decide⟩⟩
  mult R p S :=
    if R = 0 then (if (p : ℕ) = 0 then (if S = 0 then 1 else 0) else (if S = 1 then 1 else 0))
    else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- `stayLinearWitness` with a production added to rule `0`: the third production of rule `0`
references rule `0` twice. -/
def stayBranchingWitness : Skeleton (Fin 2) where
  Production R := Fin (![3, 1] R)
  eFin _ := inferInstance
  nonempty R := by fin_cases R <;> exact ⟨⟨0, by decide⟩⟩
  mult R p S :=
    if R = 0 then
      (if (p : ℕ) = 0 then (if S = 0 then 1 else 0)
       else if (p : ℕ) = 1 then (if S = 1 then 1 else 0)
       else (if S = 0 then 2 else 0))
    else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The production counts of `stayLinearWitness` are at most those of `stayBranchingWitness`. -/
theorem stayWitness_card_le (R : Fin 2) : stayLinearWitness.n R ≤ stayBranchingWitness.n R := by
  fin_cases R <;> decide

/-- The embedding of the productions of `stayLinearWitness` into those of
`stayBranchingWitness`: the production of index `i` goes to the production of index `i`. -/
def stayWitnessEmbedding (R : Fin 2) : stayLinearWitness.Production R ↪
    stayBranchingWitness.Production R :=
  Fin.castLEEmb (by
    simpa [Skeleton.n, stayLinearWitness, stayBranchingWitness] using stayWitness_card_le R)

/-- The embedding of the productions of `stayLinearWitness` into those of `stayBranchingWitness`
keeps every multiplicity. -/
theorem stayBranchingWitness_mult_embedding :
    ∀ (R : Fin 2) (p : stayLinearWitness.Production R) (S : Fin 2),
      stayBranchingWitness.mult R (stayWitnessEmbedding R p) S = stayLinearWitness.mult R p S := by
  decide

/-- Rule `0` of `stayLinearWitness` references every rule. -/
theorem stayLinearWitness_refs_zero (S : Fin 2) : Condensation.Refs stayLinearWitness 0 S := by
  fin_cases S
  · exact ⟨⟨0, by decide⟩, by decide⟩
  · exact ⟨⟨1, by decide⟩, by decide⟩

/-- **Rule `0` of `stayLinearWitness` lies on a cycle.** -/
theorem stayLinearWitness_reach_zero_zero : Condensation.ReachByStep stayLinearWitness 0 0 :=
  Relation.TransGen.single (stayLinearWitness_refs_zero 0)

/-- Rule `1` of `stayLinearWitness` references nothing. -/
theorem stayLinearWitness_not_refs_one (S : Fin 2) :
    ¬ Condensation.Refs stayLinearWitness 1 S := by
  rintro ⟨p, hp⟩
  revert p S
  decide

/-- Nothing is reachable from rule `1` of `stayLinearWitness`. -/
theorem stayLinearWitness_not_reach_one (S : Fin 2) :
    ¬ Condensation.ReachByStep stayLinearWitness 1 S := by
  intro h
  obtain ⟨T, hT, _⟩ := Relation.TransGen.head'_iff.1 h
  exact stayLinearWitness_not_refs_one T hT

/-- The component of rule `0` of `stayLinearWitness` is `{0}`. -/
theorem stayLinearWitness_component_zero : Condensation.component stayLinearWitness 0 = {0} := by
  ext S
  rw [Condensation.mem_component_iff, Finset.mem_singleton]
  refine ⟨fun h => h.elim id fun h => ?_, Or.inl⟩
  fin_cases S
  · rfl
  · exact absurd h.2 (stayLinearWitness_not_reach_one 0)

/-- **The components are unchanged by the added production**: those of `stayBranchingWitness` are
those of `stayLinearWitness`. -/
theorem stayBranchingWitness_component_eq (R : Fin 2) :
    Condensation.component stayBranchingWitness R = Condensation.component stayLinearWitness R := by
  refine Condensation.component_addProductions_eq stayLinearWitness stayBranchingWitness
    (fun R => stayWitnessEmbedding R) stayBranchingWitness_mult_embedding
    (fun R p' _ S hS => ?_) R
  fin_cases R
  · exact Relation.TransGen.single (stayLinearWitness_refs_zero S)
  · have h0 : ∀ (q : stayBranchingWitness.Production 1) (T : Fin 2),
        stayBranchingWitness.mult 1 q T = 0 := by
      decide
    exact absurd (h0 p' S) hS

/-- **The component of rule `0` is linear in `stayLinearWitness`.** -/
theorem stayLinearWitness_isLinearComponent : Condensation.IsLinearComponent stayLinearWitness 0
    := by
  refine ⟨fun h => h.2 (stayLinearWitness_refs_zero 0), fun S hS p => ?_⟩
  rw [stayLinearWitness_component_zero, Finset.mem_singleton] at hS
  subst hS
  simp only [Condensation.stayMult, stayLinearWitness_component_zero, Finset.sum_singleton]
  revert p
  decide

/-- The added production of rule `0` of `stayBranchingWitness` keeps two occurrences in the
component of rule `0`. -/
theorem stayBranchingWitness_stayMult_two :
    Condensation.stayMult stayBranchingWitness 0 ⟨2, by decide⟩ = 2 := by
  simp only [Condensation.stayMult, stayBranchingWitness_component_eq,
      stayLinearWitness_component_zero,
    Finset.sum_singleton]
  decide

/-- **The component of rule `0` is branching in `stayBranchingWitness`.** -/
theorem stayBranchingWitness_isBranchingComponent :
    Condensation.IsBranchingComponent stayBranchingWitness 0 :=
  ⟨0, Condensation.mem_component_self _ 0, ⟨2, by decide⟩, stayBranchingWitness_stayMult_two.ge⟩

/-- **The component of rule `0` is not linear in `stayBranchingWitness`.** -/
theorem stayBranchingWitness_not_isLinearComponent :
    ¬ Condensation.IsLinearComponent stayBranchingWitness 0 := fun h => by
  have h2 := h.2 0 (Condensation.mem_component_self _ 0) ⟨2, by decide⟩
  rw [stayBranchingWitness_stayMult_two] at h2
  exact absurd h2 (by decide)

/-- **An added production may keep the components and change the shape.** The productions of
`stayLinearWitness` embed into those of `stayBranchingWitness` keeping multiplicities; rule `0`
lies on a cycle; every component is unchanged; and the component of rule `0` is linear before,
branching and not linear after. -/
theorem addProductions_shape_witness :
    (∃ ι : ∀ R, stayLinearWitness.Production R ↪ stayBranchingWitness.Production R,
      ∀ R (p : stayLinearWitness.Production R) S,
        stayBranchingWitness.mult R (ι R p) S = stayLinearWitness.mult R p S) ∧
    Condensation.ReachByStep stayLinearWitness 0 0 ∧
    (∀ R, Condensation.component stayBranchingWitness R = Condensation.component stayLinearWitness
        R) ∧
    Condensation.IsLinearComponent stayLinearWitness 0 ∧
    Condensation.IsBranchingComponent stayBranchingWitness 0 ∧
    ¬ Condensation.IsLinearComponent stayBranchingWitness 0 :=
  ⟨⟨stayWitnessEmbedding, stayBranchingWitness_mult_embedding⟩,
    stayLinearWitness_reach_zero_zero, stayBranchingWitness_component_eq,
    stayLinearWitness_isLinearComponent, stayBranchingWitness_isBranchingComponent,
    stayBranchingWitness_not_isLinearComponent⟩

end Skeleton

end PricedGrammars
