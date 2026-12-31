/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ComputablePresentation
public import PricedGrammars.Witness.CountableStepBranchWitness
import Mathlib.Algebra.CharP.Defs
import Mathlib.Computability.Halting
import PricedGrammars.Classical.Computability.TwoCounterMachine

/-!
# Two grammars that follow a computable step

Take a computable step on a coded set of configurations. One grammar has one production at every
configuration: it refers to the next one, and at a halt it stops. A configuration can finish a
derivation there exactly when the run from it halts. The other refers to the next configuration
twice with probability `3/4` and stops with probability `1/4`, and its law finishes from a
configuration exactly when the run from it halts. Both grammars can be written down by a program,
so both questions are recursively enumerable. For a step that is not computable they need not be.

## Main definitions

* `CountableSkeleton.StepBranchWitness.runSkeleton` — `c → ⟨next c⟩`, and `c → a` at a halt.
* `CountableSkeleton.StepBranchWitness.runPresentation`,
  `CountableSkeleton.StepBranchWitness.stepPresentation` — the computable presentations of the two
  grammars.
* `CountableSkeleton.StepBranchWitness.nonhaltingStep` — a step that is not computable.

## Main results

* `CountableSkeleton.StepBranchWitness.isProductive_runSkeleton_iff` — a rule is productive iff the
  run from its configuration halts.
* `CountableSkeleton.StepBranchWitness.extinctionVector_stepLaw_eq_one_iff` — the law finishes from
  a rule iff the run from its configuration halts.
* `CountableSkeleton.StepBranchWitness.isComputableRow_stepLaw` — the law's rows are a computable
  row, for a computable step.
* `CountableSkeleton.StepBranchWitness.rePred_isProductive_runSkeleton`,
  `CountableSkeleton.StepBranchWitness.rePred_extinctionVector_stepLaw_eq_one` — for a computable
  step the two questions are recursively enumerable.
* `CountableSkeleton.StepBranchWitness.not_rePred_nonhaltingStep` — without a computable step
  neither need be.

## Modeling decisions

* A step is a function `next : C → Option C`, `none` at a halting configuration, and the run from
  `c` halts when some iterate of the step from `c` is `none`.
* The second grammar and its law are `stepSkeleton` and `stepLaw` of
  `PricedGrammars.Witness.CountableStepBranchWitness`.
* A presentation is of a family of skeletons; here the family has one member.

## Scope

* Where the run does not halt nothing confirms it: that the two questions are not computable for
  some step is not proved here.

## Tags

witness, countable skeleton, computable presentation, halting, productive, finishing
-/

@[expose] public section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace StepBranchWitness

section Run

variable {C : Type*} (next : C → Option C)

/-- **The skeleton of a run**: one production at every configuration, `c → ⟨next c⟩`, and `c → a`
at a halting configuration. -/
noncomputable abbrev runSkeleton : CountableSkeleton C where
  Production _ := Unit
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult c _ := (next c).elim 0 fun d ↦ Finsupp.single d 1

variable {next}

/-- **A rule is productive iff the run from its configuration halts.** -/
theorem isProductive_runSkeleton_iff (c : C) : (runSkeleton next).IsProductive c ↔
    ∃ t, (fun o : Option C ↦ o.bind next)^[t] (some c) = none := by
  constructor
  · intro h
    induction h with
    | @step c p _ ih =>
      cases hc : next c with
      | none => exact ⟨1, hc⟩
      | some d =>
        obtain ⟨t, ht⟩ := ih d (by simp [hc])
        exact ⟨t + 1, by rw [Function.iterate_succ_apply, Option.bind_some, hc, ht]⟩
  · rintro ⟨t, ht⟩
    induction t generalizing c with
    | zero => exact absurd ht (Option.some_ne_none c)
    | succ t ih =>
      refine .step () fun S hS ↦ ?_
      cases hc : next c with
      | none => exact absurd hS (by simp [hc])
      | some d =>
        have hd : S = d := by
          by_contra hne
          exact hS (by simp [hc, Ne.symm hne])
        rw [Function.iterate_succ_apply, Option.bind_some, hc] at ht
        exact hd ▸ ih d ht

/-- **The law finishes from a rule iff the run from its configuration halts.** Here the law is
`stepLaw`: it refers twice to the next configuration with probability `3/4` and stops with
probability `1/4`, and at a halt it stops. -/
theorem extinctionVector_stepLaw_eq_one_iff (c : C) :
    (stepSkeleton next).extinctionVector (stepLaw next).rows c = 1 ↔
      ∃ t, (fun o : Option C ↦ o.bind next)^[t] (some c) = none := by
  refine ⟨fun h ↦ ?_, (stepLaw_finishing.2.2 c).1⟩
  by_contra hn
  rw [(stepLaw_finishing.2.2 c).2 fun t ht ↦ hn ⟨t, ht⟩] at h
  exact absurd h (by simp)

end Run

section Presentation

variable {C : Type*} [Primcodable C] {next : C → Option C}

/-- **The skeleton of a computable run is computably presented.** -/
def runPresentation (h : Computable next) :
    ComputablePresentation fun _ : Unit ↦ runSkeleton next where
  refLists _ c := [(next c).toList]
  computable_rows := by
    have h' : Computable fun c : C ↦ (next c).toList :=
      (Computable.option_casesOn h (Computable.const [])
        (Computable.list_cons.comp Computable.snd (Computable.const [])).to₂).of_eq fun c ↦ by
          cases next c <;> rfl
    exact (Computable.list_cons.comp (h'.comp Computable.snd) (Computable.const [])).to₂
  prodEquiv _ _ := finOneEquiv.symm
  mult_eq _ c _ := by
    change (next c).elim 0 (fun d ↦ Finsupp.single d 1) =
      ((next c).toList.map fun S ↦ Finsupp.single S 1).sum
    cases next c <;> simp

/-- The reference lists of the branching skeleton: the terminal production, then the one that refers
twice to the next configuration, where there is one. -/
def stepRefLists (next : C → Option C) (c : C) : List (List C) :=
  [] :: (next c).elim [] fun d ↦ [[d, d]]

/-- The productions of the branching skeleton as positions in the list: the terminal one first. -/
def stepProductionEquiv (next : C → Option C) (c : C) :
    StepProduction next c ≃ Fin (stepRefLists next c).length where
  toFun p := ⟨if p.1 then 1 else 0, by
    rcases p with ⟨_ | _, hp⟩
    · simp [stepRefLists]
    · obtain ⟨d, hc⟩ := Option.ne_none_iff_exists'.1 fun hc ↦ Bool.noConfusion (hp hc)
      simp [stepRefLists, hc]⟩
  invFun i := ⟨decide ((i : ℕ) = 1), fun hc ↦ by
    have := i.2
    simp only [stepRefLists, hc, Option.elim, List.length_cons, List.length_nil] at this
    simp only [decide_eq_false_iff_not]
    omega⟩
  left_inv p := by rcases p with ⟨_ | _, hp⟩ <;> simp
  right_inv i := by
    have h2 : (i : ℕ) < 2 := by
      refine lt_of_lt_of_le i.2 ?_
      cases hc : next c <;> simp [stepRefLists, hc]
    ext
    by_cases h1 : (i : ℕ) = 1
    · simp [h1]
    · simp only [h1, decide_false, Bool.false_eq_true, if_false]
      omega

omit [Primcodable C] in
/-- The list at the position of a production: empty for the terminal one, and the next
configuration twice for the other. -/
theorem stepRefLists_get (c : C) (p : StepProduction next c) :
    (stepRefLists next c).get (stepProductionEquiv next c p) =
      bif p.1 then (next c).elim [] fun d ↦ [d, d] else [] := by
  rcases p with ⟨_ | _, hp⟩
  · rfl
  · obtain ⟨d, hc⟩ := Option.ne_none_iff_exists'.1 fun hc ↦ Bool.noConfusion (hp hc)
    have hl : stepRefLists next c = [[], [d, d]] := by simp [stepRefLists, hc]
    have hr : (next c).elim [] (fun d ↦ [d, d]) = [d, d] := by simp [hc]
    exact ((List.getElem_of_eq hl _).trans rfl).trans hr.symm

/-- **The branching skeleton of a computable step is computably presented.** -/
def stepPresentation (h : Computable next) :
    ComputablePresentation fun _ : Unit ↦ stepSkeleton next where
  refLists _ c := stepRefLists next c
  computable_rows := by
    have h' : Computable fun c : C ↦ (next c).elim [] fun d ↦ [[d, d]] :=
      (Computable.option_casesOn h (Computable.const [])
        (Computable.list_cons.comp (Computable.list_cons.comp Computable.snd
          (Computable.list_cons.comp Computable.snd (Computable.const []))) (Computable.const
            [])).to₂).of_eq fun c ↦ by cases next c <;> rfl
    exact (Computable.list_cons.comp (Computable.const []) (h'.comp Computable.snd)).to₂
  prodEquiv _ c := stepProductionEquiv next c
  mult_eq _ c p := by
    rw [stepRefLists_get]
    rcases p with ⟨_ | _, hp⟩
    · rfl
    · change (next c).elim 0 (fun d ↦ Finsupp.single d 2) =
        (((next c).elim [] fun d ↦ [d, d]).map fun S ↦ Finsupp.single S 1).sum
      cases next c <;> simp [← Finsupp.single_add]

/-- **For a computable step the rows of the law `stepLaw` are a computable row**: `1` at a halt, and
else `1/4` and `3/4`. -/
theorem isComputableRow_stepLaw (h : Computable next) :
    (stepPresentation h).IsComputableRow fun _ c p ↦ (stepLaw next).rows c p := by
  refine ⟨fun _ y ↦ (next y.1).elim (some (1, 0)) fun _ ↦
      bif decide (y.2 = 0) then some (1, 3) else some (3, 3), ?_, fun _ c p ↦ ?_⟩
  · have h' : Computable fun y : C × ℕ ↦ (next y.1).elim (some (1, 0) : FracCode) fun _ ↦
        bif decide (y.2 = 0) then some (1, 3) else some (3, 3) :=
      (Computable.option_casesOn (h.comp Computable.fst) (Computable.const (some (1, 0)))
        (Computable.cond (Primrec.eq.decide.to_comp.comp (Computable.snd.comp Computable.fst)
          (Computable.const 0)) (Computable.const (some (1, 3)))
          (Computable.const (some (3, 3)))).to₂).of_eq fun y ↦ by cases next y.1 <;> rfl
    exact (h'.comp Computable.snd).to₂
  · have key : ∀ (o : Option C) (b : Bool), (if o = none then 1 else bif b then 3 / 4 else 1 / 4) =
        ENNReal.ofFracCode (o.elim (some (1, 0)) fun _ ↦
          bif decide ((if b then 1 else 0) = 0) then some (1, 3) else some (3, 3)) := by
      rintro (_ | d) (_ | _) <;> simp [ENNReal.ofFracCode] <;> norm_num
    exact key (next c) p.1

/-- **"The rule is productive" is recursively enumerable** on the grammar of a computable run. -/
theorem rePred_isProductive_runSkeleton (h : Computable next) :
    REPred fun c ↦ (runSkeleton next).IsProductive c :=
  h.rePred_exists_iterate_eq_none.of_eq fun c ↦ (isProductive_runSkeleton_iff c).symm

/-- **"The law finishes from the rule" is recursively enumerable** on the branching grammar of a
computable step. Here the law is `stepLaw`. -/
theorem rePred_extinctionVector_stepLaw_eq_one (h : Computable next) :
    REPred fun c ↦ (stepSkeleton next).extinctionVector (stepLaw next).rows c = 1 :=
  h.rePred_exists_iterate_eq_none.of_eq fun c ↦ (extinctionVector_stepLaw_eq_one_iff c).symm

end Presentation

/-! ### A step that is not computable -/

open Classical in
/-- On the codes of programs: a program that halts on the input `0` stays where it is for ever, and
one that does not halts at once. -/
noncomputable def nonhaltingStep (c : Nat.Partrec.Code) : Option Nat.Partrec.Code :=
  if (c.eval 0).Dom then some c else none

/-- The run from a program halts iff the program does not halt on the input `0`. -/
theorem exists_iterate_nonhaltingStep_iff (c : Nat.Partrec.Code) :
    (∃ t, (fun o : Option Nat.Partrec.Code ↦ o.bind nonhaltingStep)^[t] (some c) = none) ↔
      ¬ (c.eval 0).Dom := by
  constructor
  · rintro ⟨t, ht⟩ hc
    have : ∀ t, (fun o : Option Nat.Partrec.Code ↦ o.bind nonhaltingStep)^[t] (some c) =
        some c := fun t ↦ by
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [Function.iterate_succ_apply', ih, Option.bind_some, nonhaltingStep, if_pos hc]
    rw [this] at ht
    exact Option.some_ne_none c ht
  · exact fun hc ↦ ⟨1, by simp [nonhaltingStep, hc]⟩

/-- **Without a computable step neither question need be recursively enumerable**: at the step
`nonhaltingStep` neither "the rule is productive" on the skeleton of the run nor "the law `stepLaw`
finishes from the rule" on the branching skeleton is. -/
theorem not_rePred_nonhaltingStep :
    (¬ REPred fun c ↦ (runSkeleton nonhaltingStep).IsProductive c) ∧
      ¬ REPred fun c ↦
        (stepSkeleton nonhaltingStep).extinctionVector (stepLaw nonhaltingStep).rows c = 1 :=
  ⟨fun h ↦ ComputablePred.halting_problem_not_re 0 (h.of_eq fun c ↦
    (isProductive_runSkeleton_iff c).trans (exists_iterate_nonhaltingStep_iff c)),
  fun h ↦ ComputablePred.halting_problem_not_re 0 (h.of_eq fun c ↦
    (extinctionVector_stepLaw_eq_one_iff c).trans (exists_iterate_nonhaltingStep_iff c))⟩

end StepBranchWitness

end CountableSkeleton

end PricedGrammars
