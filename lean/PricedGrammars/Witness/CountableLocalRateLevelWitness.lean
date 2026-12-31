/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Computability.ArithmeticalHierarchy
public import PricedGrammars.Witness.CountableEventChainPresentationWitness
import PricedGrammars.Classical.Computability.HaltingLevel
import PricedGrammars.Witness.CountableExactnessHaltingWitness

/-!
# Local survival at the first level

On the chain `R_t → ⟨R_{t+1}⟩ | a | ⟨R_t⟩⟨R_t⟩ | ⟨R_0⟩` a law doubles at a rule with probability
`9/10` where a given program halts at that stage, and with a small probability elsewhere. The local
rate exceeds one exactly when some rule doubles that often, so exactly when the program halts.

## Main results

* `LocalRateLevelWitness.exists_isSigmaComplete_hasLocalSurvival` — local survival at the start is
  `Σ⁰₁`-complete; "the local rate is at most one", at the start and at every rule, is
  `Π⁰₁`-complete.

## Modeling decisions

* The event sequence of a program marks the stages at which it has halted.

## Scope

* The levels are attained here; that the questions rise no higher is proved in
  `PricedGrammars.Countable.LocalRateLevels`.

## Tags

witness, countable skeleton, local rate, local survival, recursively enumerable
-/

@[expose] public section

open Nat.Partrec ArithmeticalHierarchy
open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace LocalRateLevelWitness

open EventChainWitness HaltingChainWitness

/-- **Local survival is `Σ⁰₁`-complete and "the local rate is at most one" is `Π⁰₁`-complete**, on
one computably presented productive skeleton with at most two references per production, where every
rule reaches every rule, at strictly positive proper laws with computable rows and irreducible mean
matrix: local survival at `R_0`, and the local rate at `R_0` and at every rule. -/
theorem exists_isSigmaComplete_hasLocalSurvival : ∃ Q : Code → localChain.ProperLaw,
    ((∀ S R, localChain.Reach S R) ∧ localChain.Productive ∧ localChain.RefsBoundedBy 2) ∧
    (∀ c, IsPositiveLaw (Q c)) ∧ (∀ c, (localChain.meanMatrix (Q c).rows).IsIrreducible) ∧
    (localPresentation Code).IsComputableRow (fun c ↦ (Q c).rows) ∧
    IsSigmaComplete 1 (fun c ↦ localChain.HasLocalSurvival (Q c).rows 0) ∧
    IsPiComplete 1 (fun c ↦ localChain.localRate (Q c).rows 0 ≤ 1) ∧
    IsPiComplete 1 (fun c ↦ ∀ R, localChain.localRate (Q c).rows R ≤ 1) := by
  let ev : Code → ℕ → Bool := fun c t ↦ halted c 0 t
  have hev : Computable₂ ev := ExactnessHaltingWitness.computable₂_halted 0
  have hd : ∀ c, (c.eval 0).Dom ↔ ∃ t, ev c t = true := fun c ↦ (exists_halted_iff c 0).symm
  have hn : ∀ c, ¬ (c.eval 0).Dom ↔ ∀ t, ev c t = false := fun c ↦ by rw [hd]; simp
  have hp := isPiComplete_not_eval_dom 0
  exact ⟨fun c ↦ localLaw (ev c), ⟨reach_of_isIrreducible (isPositiveLaw_localLaw (ev Code.zero))
    (isIrreducible_meanMatrix_localLaw _), productive_localChain, refsBoundedBy_two_localChain⟩,
    fun c ↦ isPositiveLaw_localLaw _, fun c ↦ isIrreducible_meanMatrix_localLaw _,
    isComputableRow_localLaw hev, (isSigmaComplete_eval_dom 0).of_eq fun c ↦
      (hd c).trans (hasLocalSurvival_localLaw_iff (ev c) 0).symm,
    hp.of_eq fun c ↦ (hn c).trans (localRate_localLaw_le_one_iff _ 0).symm,
    hp.of_eq fun c ↦ (hn c).trans (forall_localRate_localLaw_le_one_iff _).symm⟩

end LocalRateLevelWitness

end CountableSkeleton

end PricedGrammars
