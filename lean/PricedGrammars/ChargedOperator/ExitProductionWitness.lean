/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.ChargedSolve
public import PricedGrammars.Skeleton.GrammarSkeleton
public import PricedGrammars.Skeleton.ReferenceComponents
import PricedGrammars.ChargedOperator.ChargedUnproductiveDivergence

/-!
# The presence of an exit production does not certify productivity

A three-rule skeleton (`u = 0`, `x = 1`, `v = 2`) with rules `0 → ⟨1, 0⟩`, `1 → ⟨2⟩` and
`2 → ⟨⟩ | ⟨0⟩`. Rule `v` carries a reference-free production — an *exit* — but the single
production at `u` lists `u` itself among its references, so `u` is non-productive. The skeleton is
moreover strongly connected. So neither an exit somewhere, nor strong connectivity
together with an exit, certifies that every rule is productive; and without productivity the
charged solve fails at every positive charge and every share vector: there is no nonnegative fixed
point, and the scheduled iteration diverges at `u`.

## Main definitions

* `Skeleton.exitProductionWitness` — the witness skeleton on `Fin 3`: the first production at `v`
  has
  no references and the second goes to `u`, the production at `x` goes to `v`, and the
  production at `u` has references `{u, x}`.

## Main results

* `Skeleton.exitProductionWitness_not_isProductive` — `u` is not productive.
* `Skeleton.exitProductionWitness_exists_terminal` — `v` has a production with no reference.
* `Skeleton.exitProductionWitness_component_zero` — the component of rule `0` is every rule.
* `Skeleton.exitProductionWitness_not_exists_isNonnegFixedPoint` — at every positive
  charge
  and every share vector, the charged operator at shares has no nonnegative fixed point.
* `Skeleton.tendsto_exitProductionWitness_chargedIter_atTop` — at every positive charge and
  every
  share vector, the scheduled iteration from `0` tends to `+∞` at rule `0` under every fair
  schedule.

## Modeling decisions

* **A witness, not a family.** One hand-built `Skeleton` on `Fin 3` with zero cost on every
  production; the `cost` field is never read. Productivity is `Skeleton.IsProductive`.
* **The productions at `v`.** The reference-free production is the first one (index `0`), as
  `Skeleton.exitProductionWitness_exists_terminal` states; the second one (index `1`) lists
  `u` as
  its reference. A terminal production is a production all of whose multiplicities vanish.
* **Strong connectivity** is read as the component of rule `0` being the whole rule set, the
  component being `Condensation.component` of the dependency graph.
* **The charge and the shares** are arbitrary production functions subject only to positivity and
  the share condition.

## Scope

The skeleton is a labelled witness: it is not an admissible grammar, since its rule `u` is
non-productive, and nothing here is claimed for a class of grammars. Only the non-productivity of
`u` is stated, not the productivity of `x` or `v`. The divergence and the absence of fixed points
are instances of the general results of `ChargedUnproductiveDivergence`; nothing specific to this
skeleton is proved about them.

## Tags

witness, skeleton, productivity, counterexample, exit production, strong connectivity,
divergence
-/

@[expose] public section
section ExitEdgeGraph

namespace PricedGrammars

namespace Skeleton

/-- The witness skeleton on `Fin 3` (`u = 0`, `x = 1`, `v = 2`) with rules `0 → ⟨1, 0⟩`, `1 → ⟨2⟩`
and `2 → ⟨⟩ | ⟨0⟩`, every production at cost zero. -/
def exitProductionWitness : Skeleton (Fin 3) where
  Production R := Fin (![1, 1, 2] R)
  eFin _ := inferInstance
  nonempty R := by fin_cases R <;> exact ⟨⟨0, by decide⟩⟩
  mult R p S :=
    if R = 0 then (if S = 0 ∨ S = 1 then 1 else 0)
    else if R = 1 then (if S = 2 then 1 else 0)
    else (if (p : ℕ) = 1 ∧ S = 0 then 1 else 0)
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- In the witness, `u` (rule `0`) is never admitted by the worklist: its unique production
references `u` itself. -/
lemma exitProductionWitness_not_mem_prodStage (k : ℕ) : (0 : Fin 3) ∉
    exitProductionWitness.prodStage k := by
  induction k with
  | zero =>
      simp only [prodStage]
      decide
  | succ k ih =>
      intro hmem
      simp only [prodStage, Set.mem_union, Set.mem_ofPred_eq] at hmem
      rcases hmem with h | ⟨p, hp⟩
      · exact ih h
      · exact ih (hp 0 (by simp [exitProductionWitness]))

/-- In the witness, `u` (rule `0`) is not productive. -/
theorem exitProductionWitness_not_isProductive : ¬ exitProductionWitness.IsProductive 0 := fun h
    => by
  obtain ⟨k, hk⟩ := exitProductionWitness.exists_mem_prodStage h
  exact exitProductionWitness_not_mem_prodStage k hk

/-- **The witness has a terminal production**: the first production of rule `2` has no
reference. -/
theorem exitProductionWitness_exists_terminal :
    ∃ p : exitProductionWitness.Production 2, ∀ S, exitProductionWitness.mult 2 p S = 0 :=
  ⟨⟨0, by decide⟩, fun S => by simp [exitProductionWitness]⟩

end Skeleton

end PricedGrammars

end ExitEdgeGraph

section ChargedDivergence

open Filter

namespace PricedGrammars

namespace Skeleton

/-- In the witness, rule `0` references rule `1`. -/
lemma exitProductionWitness_refs_zero_one : Condensation.Refs exitProductionWitness 0 1 :=
  ⟨⟨0, by decide⟩, by simp [exitProductionWitness]⟩

/-- In the witness, rule `1` references rule `2`. -/
lemma exitProductionWitness_refs_one_two : Condensation.Refs exitProductionWitness 1 2 :=
  ⟨⟨0, by decide⟩, by simp [exitProductionWitness]⟩

/-- In the witness, rule `2` references rule `0`, through its second production. -/
lemma exitProductionWitness_refs_two_zero : Condensation.Refs exitProductionWitness 2 0 :=
  ⟨⟨1, by decide⟩, by simp [exitProductionWitness]⟩

/-- **The witness is strongly connected**: the component of rule `0` is every rule. -/
theorem exitProductionWitness_component_zero : Condensation.component exitProductionWitness 0
    = Finset.univ := by
  refine Finset.eq_univ_of_forall fun S => (Condensation.mem_component_iff _ 0 S).mpr ?_
  fin_cases S
  · exact Or.inl rfl
  · exact Or.inr ⟨Relation.TransGen.single exitProductionWitness_refs_zero_one,
      Relation.TransGen.tail (Relation.TransGen.single exitProductionWitness_refs_one_two)
        exitProductionWitness_refs_two_zero⟩
  · exact Or.inr ⟨Relation.TransGen.tail (Relation.TransGen.single
        exitProductionWitness_refs_zero_one)
        exitProductionWitness_refs_one_two,
      Relation.TransGen.single exitProductionWitness_refs_two_zero⟩

/-- **No fixed point at any positive charge and share vector**: at every positive charge and every
share vector, the charged operator at shares of the witness has no nonnegative fixed point. -/
theorem exitProductionWitness_not_exists_isNonnegFixedPoint {γ m :
    exitProductionWitness.ProdFun}
    (hγ : exitProductionWitness.IsPositiveCharge γ) (hm : exitProductionWitness.IsShareVector m) :
    ¬ ∃ Γ, exitProductionWitness.IsNonnegFixedPoint γ m Γ :=
  not_exists_isNonnegFixedPoint_of_not_isProductive hγ hm
      exitProductionWitness_not_isProductive

/-- **Divergence at any charge, any shares and any fair schedule**: the scheduled iteration of the
witness from `0` tends to `+∞` at rule `0`. Here `γ` is a positive charge and `m` a share vector. -/
theorem tendsto_exitProductionWitness_chargedIter_atTop {γ m : exitProductionWitness.ProdFun}
    (hγ : exitProductionWitness.IsPositiveCharge γ) (hm : exitProductionWitness.IsShareVector m)
    {U : ℕ → Finset (Fin 3)} (hU : IsFair U) :
    Tendsto (fun t => exitProductionWitness.chargedIter γ m U 0 t 0) atTop atTop :=
  tendsto_chargedIter_atTop_of_not_isProductive hγ hm hU (fun _ => le_rfl)
    exitProductionWitness_not_isProductive

end Skeleton

end PricedGrammars

end ChargedDivergence
