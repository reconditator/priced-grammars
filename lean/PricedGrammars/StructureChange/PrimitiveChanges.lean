/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.KeptRestrictionRecord

/-!
# The primitive changes that no gate refuses, and what undoes them

Adding productions, moving the start and grafting fresh rules are three of the primitive operations
of which structure changes are words. Applied alone to a productive skeleton none of them can fail:
added productions leave every rule productive; a skeleton re-rooted at another rule and pruned to
what that rule reaches is still productive; and fresh rules that no old rule references are pruned
again, so grafting them alone onto a skeleton preconditioned at its start returns that skeleton.
Re-rooting is undone from a record of what the pruning dropped. A graft can fail inside a longer
change, where the start comes to reach a fresh rule that is not productive.

## Main results

* `ChangeRecord.unmask_gate` — after adding productions to a productive skeleton, the result pruned
  to the reach of any rule is preconditioned and productive.
* `ChangeRecord.graftPreconditionIso` — grafted rules that no old production references are pruned:
  the result, pruned to the reach of the old start of a preconditioned skeleton, is the old
  skeleton, start to start.
* `Skeleton.exists_reRoot_undo` — a skeleton re-rooted at a productive rule and pruned, with the
  pruned rules put back from the record, is the old skeleton, and one of its rules carries the old
  start.
* `Skeleton.not_productive_precondition_of_reach` — where the start reaches a rule that is not
  productive, the pruned skeleton is not productive.

## Modeling decisions

* **Adding** is `ChangeRecord.unmask`, by a record of productions with their references and
  surcharges; **grafting** is `ChangeRecord.reinstateRules`, by a record of rules, with `out = 0`:
  no old production references a fresh rule. **Re-rooting** at `t` is the restriction along every
  production from `t`, which keeps the rules `t` reaches when every rule is productive.

## Scope

The operations are treated one at a time; words of them are read by the statements on recorded
changes. Masking, duplicating and merging are treated in their own modules.

## Tags

structure change, gate, preconditioning, graft, re-root
-/

@[expose] public section

namespace PricedGrammars

namespace ChangeRecord

open Skeleton

variable {U : Type} [Fintype U]

/-- **Adding productions is never refused**: after adding any productions to a productive skeleton,
the result pruned to the reach of any rule `t` is preconditioned at `t` and productive. -/
theorem unmask_gate {H : Skeleton U} (r : DeletedProductions U) (hp : H.Productive) (t : U) :
    ((unmask H r).precondition t).IsPreconditioned ((unmask H r).reachStart t) ∧
      ((unmask H r).precondition t).Productive :=
  precondition_isPreconditioned_productive t fun R =>
    H.isProductive_of_addProductions (unmask H r) (fun _ => Sum.inl) (fun _ _ _ => rfl) (hp R)

/-- The rules the old start reaches after a graft that no old production references are the old
rules it reached before. -/
theorem reach_reinstateRules_iff {H : Skeleton U} {D : Type} [Fintype D] (r : RuleRecord H D)
    (hout : r.out = 0) (s : U) (x : U ⊕ D) :
    (reinstateRules H r).Reach (Sum.inl s) x ↔ ∃ R, x = Sum.inl R ∧ H.Reach s R := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨s, rfl, .refl⟩
    | @step T S _ q _ hm ih =>
      obtain ⟨R, rfl, hR⟩ := ih
      rcases S with S | S
      · exact ⟨S, rfl, hR.step q trivial hm⟩
      · exact absurd (congrFun (congrFun (congrFun hout R) q) S) hm
  · rintro ⟨R, rfl, h⟩
    induction h with
    | refl => exact .refl
    | @step T S _ q _ hm ih =>
      exact CountFlow.UsedReaches.step (G := reinstateRules H r) (S := Sum.inl S) ih q trivial hm

/-- **A graft alone changes nothing**: fresh rules that no old production references are pruned, and
the result, pruned to the reach of the old start of a preconditioned skeleton, is the old skeleton,
start to start, every production with its references and its surcharge. -/
noncomputable def graftPreconditionIso {H : Skeleton U} {D : Type} [Fintype D]
    (r : RuleRecord H D) (hout : r.out = 0) {s : U} (hs : H.IsPreconditioned s) :
    H.SkeletonIso ((reinstateRules H r).precondition (Sum.inl s)) s
      ((reinstateRules H r).reachStart (Sum.inl s)) where
  ruleEquiv := Equiv.ofBijective
    (fun R => ⟨Sum.inl R, (mem_reachSet _).2 ((reach_reinstateRules_iff r hout s _).2
      ⟨R, rfl, hs R⟩)⟩)
    ⟨fun _ _ h => Sum.inl_injective (Subtype.ext_iff.1 h), fun x => by
      obtain ⟨x, hx⟩ := x
      obtain ⟨R, rfl, -⟩ := (reach_reinstateRules_iff r hout s x).1 ((mem_reachSet _).1 hx)
      exact ⟨R, rfl⟩⟩
  ruleEquiv_start := rfl
  productionEquiv _ := Equiv.refl _
  mult_eq _ _ _ := rfl
  cost_eq _ _ := rfl

end ChangeRecord

namespace Skeleton

/-- **Where the start reaches a rule that is not productive the gate refuses**: the skeleton pruned
to the reach of the start is not productive. -/
theorem not_productive_precondition_of_reach {V : Type} [Fintype V] (G : Skeleton V) {s R : V}
    (hR : G.Reach s R) (hnp : ¬ G.IsProductive R) : ¬ (G.precondition s).Productive :=
  fun h => G.not_isProductive_precondition_of_not_isProductive s hR hnp (h _)

/-- **Re-rooting is undone from the record of what was pruned**: re-root `G` at a productive rule
`t`, keep the rules it reaches along productions whose references are all productive, and put the
pruned rules and productions back from the record; the result is `G`, start to start, once it is
re-rooted at the rule that carries the old start `s`. -/
theorem exists_reRoot_undo {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V) (s t : V)
    (ht : G.IsMaskProductive (fun _ => Finset.univ) t) :
    ∃ x, Nonempty ((ChangeRecord.reinstate (G.restrictToKept (fun _ => Finset.univ) t ht)
      (ChangeRecord.keptRestrictionRecord G (fun _ => Finset.univ) t ht)).SkeletonIso G x s) := by
  let e := ChangeRecord.reinstateKeptRestrictionSkeletonIso G (fun _ => Finset.univ) t ht
  exact ⟨e.ruleEquiv.symm s, ⟨{ e with ruleEquiv_start := e.ruleEquiv.apply_symm_apply s }⟩⟩

end Skeleton

end PricedGrammars
