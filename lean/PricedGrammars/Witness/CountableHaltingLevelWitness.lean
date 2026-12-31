/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Computability.ArithmeticalHierarchy
public import PricedGrammars.Witness.CountableReachHaltingWitness
import PricedGrammars.Classical.Computability.HaltingLevel
import PricedGrammars.Witness.CountableComputablePresentationWitness

/-!
# Reach, productivity and an infinite least solution: complete at the first level

On the chains whose references follow the run of a program, three questions about one rule answer
whether the program halts: whether the start reaches a rule, whether the rule has a finite
derivation, and whether the least solution of the pricing is finite there. Each is complete at the
first level of the arithmetical hierarchy.

## Main results

* `ReachHaltingWitness.isSigmaComplete_reach_targetChain` — "`R_1` reaches `R_0`" is
  `Σ⁰₁`-complete.
* `HaltingChainWitness.isSigmaComplete_isProductive_codeChain` — "`R_k` is productive" is
  `Σ⁰₁`-complete, at every rule.
* `HaltingChainWitness.isPiComplete_chargedLfp_codeChain_eq_top` — "the least solution of the
  pricing is infinite at `R_k`" is `Π⁰₁`-complete, at the unit charge and share one.

## Modeling decisions

* The parameter is the code of a program; its input is fixed.

## Scope

* Each question is read at one rule. "Every rule is productive" is one level higher:
  `CountableSkeleton.EventChainWitness.exists_isPiComplete_productive` in
  `PricedGrammars.Witness.CountableQuestionLevelWitness`.

## Tags

witness, countable skeleton, reach, productive, solved charge, halting, arithmetical hierarchy
-/

@[expose] public section

open Nat.Partrec ArithmeticalHierarchy

namespace PricedGrammars

namespace CountableSkeleton

/-- **"The start reaches the rule" is `Σ⁰₁`-complete** on the chains that turn to `R_0` when the
program halts. -/
theorem ReachHaltingWitness.isSigmaComplete_reach_targetChain (n : ℕ) :
    IsSigmaComplete 1 fun c : Code ↦ (targetChain c n).Reach 1 0 :=
  (isSigmaComplete_eval_dom n).of_eq fun c ↦ (reach_targetChain_iff c n).symm

namespace HaltingChainWitness

open ComputablePresentationWitness

/-- **"The rule is productive" is `Σ⁰₁`-complete** on the code chains, at every rule. -/
theorem isSigmaComplete_isProductive_codeChain (n k : ℕ) :
    IsSigmaComplete 1 fun c : Code ↦ (codeChain c n).IsProductive k :=
  (isSigmaComplete_eval_dom n).of_eq fun c ↦ (isProductive_codeChain_iff c n k).symm

/-- **"The least solution of the pricing is infinite at the rule" is `Π⁰₁`-complete** on the code
chains, at the unit charge and share one, at every rule. -/
theorem isPiComplete_chargedLfp_codeChain_eq_top (n k : ℕ) :
    IsPiComplete 1 fun c : Code ↦
      (codeChain c n).chargedLfp (codeChain c n).unitCharge (fun _ _ ↦ 1) k = ⊤ :=
  (isPiComplete_not_eval_dom n).of_eq fun c ↦ (chargedLfp_codeChain_eq_top_iff c n k).symm

end HaltingChainWitness

end CountableSkeleton

end PricedGrammars
