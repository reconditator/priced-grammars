/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Computability.ArithmeticalHierarchy
public import PricedGrammars.Classical.Computability.TwoCounterMachine
public import PricedGrammars.Witness.CountableComputableStepWitness
import PricedGrammars.Classical.Computability.MinskyTheorem

/-!
# Two counters make the gate and finishing undecidable on one grammar

The configurations of a two-counter machine are the rules of two grammars. In the first every rule
has one production, which refers to the next configuration, or to nothing at a halting one. In the
second a rule refers to the next configuration twice or stops, at the probabilities `3/4` and `1/4`;
at a halting configuration it stops. For one fixed machine, whose table is finite, "this rule is
productive" on the first grammar and "the law finishes from this rule" on the second are complete at
the first level of the arithmetical hierarchy, as hard as the halting problem. They are so already
at the rules of one state whose second counter is zero.

## Main results

* `CountableSkeleton.TwoCounterWitness.exists_isSigmaComplete` — the machine, and the two questions
  as predicates of the configuration and of the first counter alone.

## Modeling decisions

* The machine and its halting are `TwoCounterMachine` and `TwoCounterMachine.Halts`; the two
  grammars are `StepBranchWitness.runSkeleton` and `StepBranchWitness.stepSkeleton` at its step.
* The grammar is fixed and the question is about a rule: the rule is the parameter.

## Scope

* The grammars have infinitely many rules, one for every configuration.
* No start is singled out, and no rule is said to reach every rule.

## Tags

witness, two-counter machine, Minsky's theorem, productive, finishing, complete predicate
-/

@[expose] public section

open ArithmeticalHierarchy

namespace PricedGrammars

namespace CountableSkeleton

namespace TwoCounterWitness

open StepBranchWitness

/-- **Productivity and finishing are `Σ⁰₁`-complete on the grammars of one two-counter machine**, as
predicates of the configuration, and at one state `q` as predicates of the first counter with the
second at zero. -/
theorem exists_isSigmaComplete : ∃ (n : ℕ) (M : TwoCounterMachine n) (q : Fin n),
    (IsSigmaComplete 1 (fun c ↦ (runSkeleton M.next).IsProductive c) ∧
      IsSigmaComplete 1 fun k : ℕ ↦ (runSkeleton M.next).IsProductive (q, k, 0)) ∧
    IsSigmaComplete 1 (fun c ↦
      (stepSkeleton M.next).extinctionVector (stepLaw M.next).rows c = 1) ∧
    IsSigmaComplete 1 fun k : ℕ ↦
      (stepSkeleton M.next).extinctionVector (stepLaw M.next).rows (q, k, 0) = 1 := by
  obtain ⟨n, M, q, h, hq⟩ := TwoCounterMachine.exists_isSigmaComplete_halts
  exact ⟨n, M, q, ⟨h.of_eq fun c ↦ (isProductive_runSkeleton_iff c).symm,
    hq.of_eq fun k ↦ (isProductive_runSkeleton_iff _).symm⟩,
    h.of_eq fun c ↦ (extinctionVector_stepLaw_eq_one_iff c).symm,
    hq.of_eq fun k ↦ (extinctionVector_stepLaw_eq_one_iff _).symm⟩

end TwoCounterWitness

end CountableSkeleton

end PricedGrammars
