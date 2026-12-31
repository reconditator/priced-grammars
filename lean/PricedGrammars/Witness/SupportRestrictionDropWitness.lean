/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.NamedLawDoor
public import PricedGrammars.StructureChange.KeptRestriction
import PricedGrammars.StructureChange.SupportRestriction

/-!
# A witness: the restriction along the support can leave out a reached rule of nonzero total

The grammar `0 → a | ⟨1⟩⟨2⟩`, `1 → b | c`, `2 → ⟨2⟩ | ⟨2⟩` at the table `ω ≡ 1`. Rule `1` is
reached from `0` through productions of positive weight and has a nonzero tree total, yet the
restriction along the support of `ω` at `0` does not keep it: the only production reaching it has
the child `2`, from which no derivation finishes. So "a reached rule is left out exactly when its
tree total is zero" is false; `Skeleton.mem_productiveSupport_iff` is the exact statement of what is
kept.

## Main definitions

* `SupportRestrictionDropWitness.graphD` — the skeleton, on `Fin 3`.
* `SupportRestrictionDropWitness.tableD` — the table `ω ≡ 1`.

## Main results

* `SupportRestrictionDropWitness.not_isMaskProductive_two` — rule `2` does not derive within the
  support.
* `SupportRestrictionDropWitness.drop_witness` — rule `0` derives within the support; rule `1` is
  reached from `0` through positive weight and has a nonzero tree total, and is not kept.

## Modeling decisions

* Rules are `Fin 3` and every rule has two productions, indexed by `Fin 2`. The skeleton carries
  no traversal cost.
* The table is an external weight table read on the skeleton, not a pricing output.

## Scope

* One grammar and one table; the statement shows that the hypothesis "every rule reached through
  positive weight has a nonzero tree total" of `Skeleton.keptReachSet_eq_reach_iff` cannot be
  weakened to "the rule in question has a nonzero tree total".

## Tags

witness, support, restriction, tree total
-/

@[expose] public section

namespace PricedGrammars

namespace SupportRestrictionDropWitness

open Skeleton

/-- The witness skeleton: `0 → a | ⟨1⟩⟨2⟩`, `1 → b | c`, `2 → ⟨2⟩ | ⟨2⟩`. -/
def graphD : Skeleton (Fin 3) where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if R = 0 ∧ p = 1 ∧ (S = 1 ∨ S = 2) then 1 else if R = 2 ∧ S = 2 then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The table `ω ≡ 1` on the witness skeleton. -/
def tableD : graphD.ProdFun := fun _ _ => 1

theorem mem_supportMask_tableD {R : Fin 3} (p : graphD.Production R) :
    p ∈ graphD.supportMask tableD R :=
  (graphD.mem_supportMask tableD p).2 one_pos

/-- Rule `2` does not derive within the support of the table on the witness skeleton. -/
theorem not_isMaskProductive_two :
    ∀ R, graphD.IsMaskProductive (graphD.supportMask tableD) R → R ≠ 2 := by
  intro R h
  induction h with
  | @step R p _ _ ih =>
    intro hR
    subst hR
    exact ih 2 (by fin_cases p <;> decide) rfl

/-- **The restriction along the support leaves out a reached rule of nonzero tree total**: on the
witness skeleton rule `0` derives within the support of the table, rule `1` is reached from `0`
through productions of positive weight and has a nonzero tree total, and rule `1` is not kept. -/
theorem drop_witness :
    ∃ hr : graphD.IsMaskProductive (graphD.supportMask tableD) 0,
      CountFlow.UsedReaches graphD (fun T q => q ∈ graphD.supportMask tableD T) 0 1 ∧
      NamedLaw.treeTotal tableD 1 ≠ 0 ∧
      (1 : Fin 3) ∉ graphD.keptReachSet (graphD.supportMask tableD) 0 hr := by
  have h0 : graphD.IsMaskProductive (graphD.supportMask tableD) 0 :=
    .step (show graphD.Production 0 from (0 : Fin 2)) (mem_supportMask_tableD _) fun S hS =>
      absurd (by fin_cases S <;> decide) hS
  have h1 : graphD.IsMaskProductive (graphD.supportMask tableD) 1 :=
    .step (show graphD.Production 1 from (0 : Fin 2)) (mem_supportMask_tableD _) fun S hS =>
      absurd (by fin_cases S <;> decide) hS
  refine ⟨h0, .step .refl (show graphD.Production 0 from (1 : Fin 2))
      (mem_supportMask_tableD _) (by decide),
    graphD.treeTotal_ne_zero_of_isMaskProductive tableD h1, fun hmem => ?_⟩
  rw [graphD.mem_keptReachSet _ h0] at hmem
  have key : ∀ R, CountFlow.UsedReaches graphD
      (fun T q => q ∈ graphD.keptProductiveMask (graphD.supportMask tableD) T) 0 R → R = 0 := by
    intro R h
    induction h with
    | refl => rfl
    | @step T S _ q hq hm ih =>
      subst ih
      exfalso
      obtain ⟨-, hch⟩ := (graphD.mem_keptProductiveMask _).1 hq
      fin_cases q
      · exact hm (by fin_cases S <;> decide)
      · exact not_isMaskProductive_two 2 (hch 2 (by decide)) rfl
  exact absurd (key 1 hmem) (by decide)

end SupportRestrictionDropWitness

end PricedGrammars
