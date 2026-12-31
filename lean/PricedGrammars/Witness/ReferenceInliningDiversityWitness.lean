/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.UnionComposeAdmissibility
public import PricedGrammars.Witness.GroupingDiversityWitness
import PricedGrammars.Diversity.DiversityBaseInvariance
import PricedGrammars.StructureChange.InlineCarriedLaw

/-!
# Inlining can move the Diversity export: a witness

On `L → ⟨L⟩ | ⟨X⟩`, `X → a | b`, the rule `L` lies on a cycle, so the all-exit hypothesis of the
Diversity statement for inlining fails. Inlining `X` at `L → ⟨X⟩` gives `L → ⟨L⟩ | a | b`, and the
export of `L` moves from about `3.923` to about `3.586`: the two grammars are, up to renaming, the
one-rule cyclic component `L → ⟨L⟩ | a | b` (`GroupingDiversityWitness.selfLoopGraph`) with `{a, b}`
grouped (`GroupingDiversityWitness.selfLoopPairGrouping`) and that component itself, whose exports
are computed in `GroupingDiversityWitness`.

It guards the all-exit hypothesis of `InlineSite.diversityExportVector_graph` (inlining in a
productive skeleton keeps every export when the rule and the inlined rule are all-exit): without it
the export moves.

## Main results

* `SelfLoopInlineWitness.field_before` — the export of `L` before inlining lies in
  `(3.922, 3.924)`.
* `SelfLoopInlineWitness.field_after` — the export of `L` after inlining (of the preconditioned
  inlined skeleton at its start) lies in `(3.585, 3.587)`.

## Modeling decisions

* **Through agreements.** Each side is matched with a computed grammar by an embedding of rules
  with bijections of productions (`ReachAgreement.ofEmbedding`), and the Diversity export vector is
  read across the agreement (`ReachAgreement.diversityBase_transport`) and across preconditioning
  (`diversityBase_precondition`).

## Scope

One concrete witness.

This module is a witness: a hand-built grammar showing that inlining keeps the Diversity export
(`Skeleton.InlineSite.diversityExportVector_graph`) fails without the all-exit hypothesis; nothing
here is a result about every admissible grammar.

## Tags

diversity, inlining, witness, export, cyclic component
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace SelfLoopInlineWitness

open Skeleton GroupingDiversityWitness

/-- **The witness grammar**: rules `L = 0`, `X = 1`; `L → ⟨L⟩ | ⟨X⟩` (productions `0`, `1`),
`X → a | b`, zero surcharge. -/
abbrev selfLoopRefGraph : Skeleton (Fin 2) where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if R = 0 ∧ p = 0 ∧ S = 0 then 1 else if R = 0 ∧ p = 1 ∧ S = 1 then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **The witness site**: `X` inlined at `L → ⟨X⟩` in the witness grammar. -/
def selfLoopRefSite : selfLoopRefGraph.InlineSite where
  rule := 0
  prod := 1
  target := 1
  ref := ⟨0, by decide⟩

/-- The witness grammar is productive. -/
theorem selfLoopRefGraph_productive : selfLoopRefGraph.Productive := by
  have h1 : selfLoopRefGraph.IsProductive 1 :=
    .step (0 : Fin 2) fun S h => absurd (by simp) h
  intro R
  fin_cases R
  · exact .step (1 : Fin 2) fun S hS => by
      fin_cases S
      · exact absurd (by simp) hS
      · exact h1
  · exact h1

/-! ### Before inlining: the cyclic component with `{a, b}` grouped -/

/-- The rule embedding into the grouped component: `L ↦ some ()`, `X ↦ none`. -/
def groupRule : Fin 2 → Option Unit := ![some (), none]

/-- The productions of `L` in the grouped component: the stay, then `L → ⟨X⟩`. -/
def groupProductionL : Fin 2 → selfLoopPairGrouping.graph.Production (some ()) := fun i =>
  if i = 0 then selfLoopPairGrouping.keptProduction 0 (selfLoop_not_isGrouped_zero _
      selfLoopPairGrouping_members)
  else selfLoopPairGrouping.groupProduction

/-- The productions of `X` in the grouped component: the copies of `a` and `b`. -/
def groupProductionX : Fin 2 → selfLoopPairGrouping.graph.Production none := fun i =>
  selfLoopPairGrouping.copyProduction (i.succ : Fin 3)
    ((selfLoop_isGrouped_iff _ selfLoopPairGrouping_members _).2 (Fin.succ_ne_zero i))

/-- The productions of `L` match those of the grouped component. -/
theorem groupProductionL_bijective : Function.Bijective groupProductionL := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun i j h => ?_, ?_⟩
  · fin_cases i <;> fin_cases j
    · rfl
    · exact absurd h (by simp [groupProductionL, Grouping.keptProduction, Grouping.groupProduction,
        Grouping.groupProductionOf])
    · exact absurd h.symm (by
          simp [groupProductionL, Grouping.keptProduction, Grouping.groupProduction,
        Grouping.groupProductionOf])
    · rfl
  · rw [Fintype.card_fin]
    exact (selfLoop_n_some _ selfLoopPairGrouping_members).symm

/-- The productions of `X` match those of the grouped component. -/
theorem groupProductionX_bijective : Function.Bijective groupProductionX := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun i j h => Fin.succ_injective _ ?_, ?_⟩
  · have h1 := congrArg (fun e : selfLoopPairGrouping.graph.Production none => e.1) h
    simp only [groupProductionX, Grouping.copyProduction] at h1
    exact eq_of_heq (Sigma.mk.inj_iff.1 h1).2
  · rw [Fintype.card_fin]
    exact (selfLoop_n_none _ selfLoopPairGrouping_members).symm

/-- The production bijections from the witness grammar into the grouped component. -/
noncomputable def groupEquiv (u : Fin 2) :
    selfLoopRefGraph.Production u ≃ selfLoopPairGrouping.graph.Production (groupRule u) :=
  Fin.cases (motive := fun u => Fin 2 ≃ selfLoopPairGrouping.graph.Production (groupRule u))
    (Equiv.ofBijective _ groupProductionL_bijective)
    (fun j => Fin.cases (motive := fun j => Fin 2 ≃ selfLoopPairGrouping.graph.Production (groupRule
        j.succ))
      (Equiv.ofBijective _ groupProductionX_bijective) (fun k => k.elim0) j) u

/-- **The witness grammar agrees with the grouped component** from `L` and `some ()`. -/
noncomputable def groupAgreement :
    selfLoopRefGraph.ReachAgreement selfLoopPairGrouping.graph 0 (groupRule 0) :=
  ReachAgreement.ofEmbedding groupRule groupEquiv (by decide)
    (fun u p v => by
      fin_cases u <;> fin_cases p <;> fin_cases v <;> rfl)
    (fun u p T _ => by
      rcases T with _ | ⟨⟩
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩)
    (fun u p => by
      fin_cases u <;> fin_cases p <;> rfl) 0

/-- **The Diversity export of `L` in the witness grammar before inlining** is about `3.923`. -/
theorem field_before :
    3.922 < selfLoopRefGraph.diversityExportVector 0 ∧ selfLoopRefGraph.diversityExportVector 0
        < 3.924 := by
  have h := ((groupAgreement.diversityBase_transport selfLoopRefGraph_productive
    (groupedSelfLoop_productive _)) (selfLoopRefGraph.reachRoot 0)).1
  have hroot : (groupAgreement.ruleEquiv (selfLoopRefGraph.reachRoot 0)).1 = some () :=
    groupAgreement.ruleEquiv_root
  rw [hroot] at h
  have h1 := lt_groupedSelfLoop_diversityExportVector _ selfLoopPairGrouping_members
  have h2 := groupedSelfLoop_diversityExportVector_lt _ selfLoopPairGrouping_members
  rw [h] at h1 h2
  exact ⟨h1, h2⟩

/-! ### After inlining: the one-rule cyclic component `L → ⟨L⟩ | a | b` -/

/-- **Every lifted production is terminal**: after inlining in the witness grammar, a production of
`L` lifted from `X` references no rule. -/
theorem graph_mult_liftedProduction_eq_zero (x : selfLoopRefGraph.Production 1) (S : Fin 2) :
    selfLoopRefSite.graph.mult selfLoopRefSite.rule (selfLoopRefSite.liftedProduction x) S = 0 := by
  rw [InlineSite.graph_mult_liftedProduction]
  have h := selfLoopRefSite.block_frontierMult x S
  change _ + (if (1 : Fin 2) = S then 1 else 0) =
    (if (0 : Fin 2) = 0 ∧ (1 : Fin 2) = 0 ∧ S = 0 then 1
      else if (0 : Fin 2) = 0 ∧ (1 : Fin 2) = 1 ∧ S = 1 then 1 else 0) +
    (if (1 : Fin 2) = 0 ∧ x = 0 ∧ S = 0 then 1
      else if (1 : Fin 2) = 0 ∧ x = 1 ∧ S = 1 then 1 else 0) at h
  fin_cases S <;> simpa using h

/-- The productions of `L` after inlining in the witness grammar: the stay, then the two lifted
productions. -/
def inlineProductionL : Fin 3 → selfLoopRefSite.graph.Production 0 :=
  ![selfLoopRefSite.baseProduction (0 : Fin 2) (by decide), selfLoopRefSite.liftedProduction 0,
    selfLoopRefSite.liftedProduction 1]

/-- The productions of `L` after inlining in the witness grammar match those of
`GroupingDiversityWitness.selfLoopGraph`. -/
theorem inlineProductionL_bijective : Function.Bijective inlineProductionL := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun i j h => ?_, ?_⟩
  · fin_cases i <;> fin_cases j
    · rfl
    · exact absurd h (selfLoopRefSite.baseProduction_ne_liftedProduction (by decide) _)
    · exact absurd h (selfLoopRefSite.baseProduction_ne_liftedProduction (by decide) _)
    · exact absurd h.symm (selfLoopRefSite.baseProduction_ne_liftedProduction (by decide) _)
    · rfl
    · exact absurd (selfLoopRefSite.liftedProduction_injective h) (by decide)
    · exact absurd h.symm (selfLoopRefSite.baseProduction_ne_liftedProduction (by decide) _)
    · exact absurd (selfLoopRefSite.liftedProduction_injective h) (by decide)
    · rfl
  · rw [Fintype.card_fin]
    have h := selfLoopRefSite.graph_n_rule
    have h1 : selfLoopRefGraph.n selfLoopRefSite.rule = 2 := Fintype.card_fin 2
    have h2 : selfLoopRefGraph.n selfLoopRefSite.target = 2 := Fintype.card_fin 2
    change 3 = selfLoopRefSite.graph.n selfLoopRefSite.rule
    omega

/-- The production bijection from `GroupingDiversityWitness.selfLoopGraph` to the witness grammar
after inlining. -/
noncomputable def inlineEquiv (u : Unit) : selfLoopGraph.Production u ≃
    selfLoopRefSite.graph.Production 0
    :=
  Equiv.ofBijective _ inlineProductionL_bijective

/-- **`GroupingDiversityWitness.selfLoopGraph` agrees with the witness grammar after inlining** from
`()` and `L`. -/
noncomputable def inlineAgreement :
    selfLoopGraph.ReachAgreement selfLoopRefSite.graph () ((fun _ : Unit => (0 : Fin 2)) ()) :=
  ReachAgreement.ofEmbedding (fun _ : Unit => (0 : Fin 2)) inlineEquiv
    (fun _ _ _ => rfl)
    (fun u p v => by
      fin_cases p
      · rfl
      · exact graph_mult_liftedProduction_eq_zero 0 0
      · exact graph_mult_liftedProduction_eq_zero 1 0)
    (fun u p T hT => by
      fin_cases T
      · exact ⟨(), rfl⟩
      · exfalso
        fin_cases p
        · exact hT rfl
        · exact hT (graph_mult_liftedProduction_eq_zero 0 1)
        · exact hT (graph_mult_liftedProduction_eq_zero 1 1))
    (fun u p => by
      fin_cases p
      · rfl
      · change selfLoopRefSite.graph.cost selfLoopRefSite.rule (selfLoopRefSite.liftedProduction 0)
            = 0
        rw [InlineSite.graph_cost_liftedProduction]
        simp
      · change selfLoopRefSite.graph.cost selfLoopRefSite.rule (selfLoopRefSite.liftedProduction 1)
            = 0
        rw [InlineSite.graph_cost_liftedProduction]
        simp) ()

/-- **The Diversity export of `L` in the witness grammar after inlining**, read on the inlined
skeleton preconditioned at `L`, is about `3.586`. -/
theorem field_after :
    3.585 < (selfLoopRefSite.graph.precondition 0).diversityExportVector
        (selfLoopRefSite.graph.reachStart 0) ∧
    (selfLoopRefSite.graph.precondition 0).diversityExportVector (selfLoopRefSite.graph.reachStart
        0) < 3.587 := by
  have hp := selfLoopRefSite.graph_productive selfLoopRefGraph_productive
  have hpre := (selfLoopRefSite.graph.diversityBase_precondition hp 0
    (selfLoopRefSite.graph.reachStart 0)).1
  have h := ((inlineAgreement.diversityBase_transport selfLoopGraph_productive
    hp) (selfLoopGraph.reachRoot ())).1
  have hroot : (inlineAgreement.ruleEquiv (selfLoopGraph.reachRoot ())).1 = 0 :=
    inlineAgreement.ruleEquiv_root
  rw [hroot] at h
  rw [hpre]
  change 3.585 < selfLoopRefSite.graph.diversityExportVector 0
      ∧ selfLoopRefSite.graph.diversityExportVector 0 < 3.587
  rw [h]
  exact ⟨lt_selfLoop_diversityExportVector, selfLoop_diversityExportVector_lt⟩

end SelfLoopInlineWitness

end PricedGrammars
