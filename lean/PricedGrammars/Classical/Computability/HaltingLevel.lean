/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Computability.ArithmeticalHierarchy
import PricedGrammars.Classical.Computability.HaltingReduction

/-!
# The halting problem is complete at the first level

"The program halts on the input `n`" is `Σ⁰₁`-complete, and "it does not halt on the input `n`" is
`Π⁰₁`-complete, at every fixed `n`. A question that holds exactly when a program does not halt is
therefore complete at `Π⁰₁`.

## Main results

* `ArithmeticalHierarchy.isSigmaComplete_eval_dom` — halting on a fixed input is `Σ⁰₁`-complete.
* `ArithmeticalHierarchy.isPiComplete_not_eval_dom` — not halting on it is `Π⁰₁`-complete.

## Modeling decisions

* The programs are Mathlib's `Nat.Partrec.Code`, and the input is fixed while the program varies.

## Scope

* The first level only.

## Tags

halting problem, arithmetical hierarchy, complete predicate
-/

@[expose] public section

open Nat.Partrec

namespace ArithmeticalHierarchy

/-- **Halting on a fixed input is `Σ⁰₁`-complete.** -/
theorem isSigmaComplete_eval_dom (n : ℕ) : IsSigmaComplete 1 fun c : Code ↦ (c.eval n).Dom :=
  ⟨isSigma_one_iff.2 (ComputablePred.halting_problem_re n), fun _ hq ↦
    (isSigma_one_iff.1 hq).manyOneReducible_eval_dom n⟩

/-- **Not halting on a fixed input is `Π⁰₁`-complete.** -/
theorem isPiComplete_not_eval_dom (n : ℕ) : IsPiComplete 1 fun c : Code ↦ ¬ (c.eval n).Dom :=
  (isSigmaComplete_eval_dom n).not

end ArithmeticalHierarchy
