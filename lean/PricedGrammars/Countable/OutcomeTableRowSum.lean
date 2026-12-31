/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.RecursiveMarkovChain
import PricedGrammars.Countable.RecursiveMarkovChainNoReturn

/-!
# The rows of the outcome table at a call vertex

The outcome table of a recursive Markov chain is a weight table, not a law: at a call vertex and an
outlet its row has one production of weight one for every outlet of the called routine, so it sums
to their number.

## Main results

* `RecursiveMarkovChain.tsum_outcomeTable_call` — the row sum is the number of outlets of the called
  routine.

## Modeling decisions

* The number of outlets is the sum of `1` over them in `[0, ∞]`: zero when the called routine has
  none, `∞` when it has infinitely many.

## Scope

* The rows at the pairs of no return are not treated: there the call whose run does not return adds
  one more production of weight one.

## Tags

recursive Markov chain, outcome table, weight table, row sum
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace RecursiveMarkovChain

variable {V Rt : Type*} [Countable V] {𝔠 : RecursiveMarkovChain V Rt}

/-- **The row of the outcome table at a call vertex and an outlet sums to the number of outlets of
the called routine.** -/
theorem tsum_outcomeTable_call {R : 𝔠.OutcomePair} (h : 𝔠.kind R.1.1 = .call)
    (ho : R.1.2 ≠ none) :
    ∑' p, 𝔠.outcomeTable R p = ∑' _ : 𝔠.outlets (𝔠.routine (𝔠.inlet R.1.1)), 1 := by
  classical
  have hF : ∀ t, ¬𝔠.IsOutcomeStep R.1.1 R.1.2 t → 𝔠.outcomeWeight R.1.1 R.1.2 t = 0 :=
    fun t ht => outcomeWeight_eq_zero_of_not_isOutcomeStep ht
  refine (tsum_outcomeProduction (𝔠.outcomeWeight R.1.1 R.1.2) hF).trans ?_
  have hnone : 𝔠.outcomeWeight R.1.1 R.1.2 none = 0 := by simp [outcomeWeight, h, ho]
  rw [hnone, zero_add, tsum_subtype (𝔠.outlets (𝔠.routine (𝔠.inlet R.1.1))) fun _ => (1 : ℝ≥0∞)]
  exact tsum_congr fun w => by simp [outcomeWeight, h, Set.indicator_apply]

end RecursiveMarkovChain

end PricedGrammars
