/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module
public import PricedGrammars.Skeleton.ReferenceComponents


/-!
# Witness grammars for the gauge of the export vector

Rescaling a positive export vector by a positive factor other than one is a common factor at a rule
exactly when the outside reference count is constant across the rule's productions
(`Condensation.charge_smul_pool_iff_outRefs_const`). One explicit grammar shows that this condition
is not automatic.

`ExitStopGrammar.exitStopGrammar` has two rules: rule `0` offers a reference to rule `1` and a
reference-free production; rule `1` offers one reference-free production. Rule `1` reaches
nothing, so it lies outside the component of rule `0`, and the two productions of rule `0` carry `1`
and `0` outside references.

The module also defines `ChargeGaugeWitness.gaugeGraph`, a three-rule grammar with two
productions per rule: rule `0` offers a reference to rule `1`, rule `2` a reference to rule `0`,
and every rule a reference-free production.

## Main definitions

* `ChargeGaugeWitness.gaugeGraph` — the three-rule grammar.
* `ExitStopGrammar.exitStopGrammar` — the two-rule grammar with one exit and one stop.

## Main results

* `ExitStopGrammar.not_sum_compl_const` — on `ExitStopGrammar.exitStopGrammar` (`cost` field zero),
  the outside reference count is not constant on rule `0`'s row.
* `ExitStopGrammar.not_refs_one`, `ExitStopGrammar.not_reach_one`,
  `ExitStopGrammar.one_not_mem_component_zero` — rule `1` references and reaches nothing, and lies
  outside the component of rule `0`.

## Modeling decisions

* **Witness grammars.** Both grammars are hand-built, on `Fin 3` and `Fin 2`, with the `cost`
  field zero; `ExitStopGrammar.exitStopGrammar` serves only as a witness that the constancy
  hypothesis is needed.
* **Component and outside references.** The component of a rule is `Condensation.component`; a
  reference is outside when the rule it names lies in the complement of that component.

## Scope

The module shows by example that the outside reference count need not be constant on a row, so
the condition of `Condensation.charge_smul_pool_iff_outRefs_const` is not automatic. It proves
nothing general, and nothing about `ChargeGaugeWitness.gaugeGraph` beyond its definition: no
computed base assignment, no bound on how far an assignment moves, and no classification of the
grammars on which the export vector is a gauge.

## Tags

skeleton, grammar, charged base, gauge, witness
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace ChargeGaugeWitness

open PricedGrammars.Condensation

/-! ### The grammar -/

/-- The three-rule grammar: rule `0` references rule `1`, rule `2` references rule `0`, rule
`1` references nothing, and every rule carries a second, reference-free production. -/
def gaugeGraph : Skeleton (Fin 3) where
  Production := fun _ => Fin 2
  eFin := fun _ => inferInstance
  nonempty := fun _ => inferInstance
  mult := fun R p S =>
    if R = 0 ∧ p = 0 ∧ S = 1 then 1 else if R = 2 ∧ p = 0 ∧ S = 0 then 1 else 0
  cost := fun _ _ => 0
  cost_nonneg := fun _ _ => le_rfl

end ChargeGaugeWitness

open PricedGrammars.Condensation in
/-- **A two-rule skeleton with one exit and one stop.** Rule `0` has two productions: the first
references rule `1` once, the second references nothing; rule `1` has one production that
references nothing. -/
abbrev ExitStopGrammar.exitStopGrammar : PricedGrammars.Skeleton (Fin (2 : ℕ)) where
  Production := fun R => Fin (if R = 0 then 2 else 1)
  eFin := fun _ => inferInstance
  nonempty := fun _ => inferInstance
  mult := fun R p S => if R = 0 ∧ p.val = 0 ∧ S = 1 then 1 else 0
  cost := fun _ _ => 0
  cost_nonneg := fun _ _ => le_refl 0

open PricedGrammars.Condensation in
/-- Rule `1` of the two-rule grammar with one exit and one stop references nothing. -/
lemma ExitStopGrammar.not_refs_one (S : Fin (2 : ℕ)) : ¬PricedGrammars.Condensation.Refs
    PricedGrammars.ExitStopGrammar.exitStopGrammar (1 : Fin (2 : ℕ)) S := by
  rintro ⟨p, hp⟩
  exact hp (by simp)

open PricedGrammars.Condensation in
/-- Rule `1` of the two-rule grammar with one exit and one stop reaches nothing. -/
lemma ExitStopGrammar.not_reach_one (S : Fin (2 : ℕ)) : ¬PricedGrammars.Condensation.ReachByStep
    PricedGrammars.ExitStopGrammar.exitStopGrammar (1 : Fin (2 : ℕ)) S := by
  intro h
  obtain ⟨T, hT, -⟩ := Relation.TransGen.head'_iff.mp h
  exact not_refs_one T hT

open PricedGrammars.Condensation in
/-- Rule `1` of the two-rule grammar with one exit and one stop is outside the component of rule
`0`. -/
lemma ExitStopGrammar.one_not_mem_component_zero : (1 : Fin (2 : ℕ)) ∉
    PricedGrammars.Condensation.component
        PricedGrammars.ExitStopGrammar.exitStopGrammar
    (0 : Fin (2 : ℕ)) := by
  rw [mem_component_iff]
  rintro (h | ⟨-, h⟩)
  · exact absurd h (by decide)
  · exact not_reach_one 0 h

open PricedGrammars.Condensation in
/-- **The outside reference count is not constant on the productions of rule `0`** of the two-rule
grammar with one exit and one stop: it is `1` at the first production and `0` at the second. -/
theorem ExitStopGrammar.not_sum_compl_const : ¬∀ (p p' :
    PricedGrammars.ExitStopGrammar.exitStopGrammar.Production (0 : Fin (2 : ℕ))), ∑ S ∈
    (PricedGrammars.Condensation.component
    PricedGrammars.ExitStopGrammar.exitStopGrammar (0 : Fin (2 : ℕ)))ᶜ,
    PricedGrammars.ExitStopGrammar.exitStopGrammar.mult (0 : Fin (2 : ℕ)) p S = ∑ S ∈
    (PricedGrammars.Condensation.component
    PricedGrammars.ExitStopGrammar.exitStopGrammar (0 : Fin (2 : ℕ)))ᶜ,
    PricedGrammars.ExitStopGrammar.exitStopGrammar.mult (0 : Fin (2 : ℕ)) p' S := by
  intro h
  have h1 := h ⟨0, by decide⟩ ⟨1, by decide⟩
  rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_compl.mpr one_not_mem_component_zero)
      (fun S _ hS => by simp [hS])] at h1
  simp at h1

end PricedGrammars
