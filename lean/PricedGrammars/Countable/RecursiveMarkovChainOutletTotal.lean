/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.RecursiveMarkovChain
public import PricedGrammars.Countable.TableConditionedLaw
import PricedGrammars.Countable.RecursiveMarkovChainOutcomes

/-!
# The tree total of the outcome table on the outlets that can be reached

Cut the outcome table of a recursive Markov chain to the pairs of a vertex and an outlet of positive
probability. The tree total at a pair is then the probability of its outcome, so nothing is lost by
the cut.

## Main results

* `RecursiveMarkovChain.extinctionVector_cutTable_outcomeTotal_pos` — the tree total on the cut
  table is the outcome probability.

## Modeling decisions

* The table is cut by `CountableSkeleton.cutTable` to the pairs of positive outcome total; the tree
  total is the least solution of its tree system.

## Scope

* The pairs of no return are not among those pairs.

## Tags

recursive Markov chain, outcome probability, tree total
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace RecursiveMarkovChain

variable {V : Type*} {Rt : Type*} {𝔠 : RecursiveMarkovChain V Rt} [Countable V]

/-- **The tree total of the cut outcome table at a pair of positive outcome total is the outcome
probability of the pair.** -/
theorem extinctionVector_cutTable_outcomeTotal_pos (R : {R | 0 < 𝔠.outcomeTotal R}) :
    (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeTotal R}).extinctionVector
      (𝔠.outcomeSkeleton.cutTable 𝔠.outcomeTable {R | 0 < 𝔠.outcomeTotal R}) R =
      𝔠.outcomeProb R.1 := by
  obtain ⟨h1, -, h3, h4, -⟩ := outletConditionedLaw_spec (𝔠 := 𝔠)
  have h0 : 𝔠.outcomeProb R.1 ≠ 0 := ((h1 R.1).mp R.2).2.ne'
  have ht : 𝔠.outcomeProb R.1 ≠ ⊤ := outcomeProb_ne_top R.1
  have h := h4 R
  simp only [h3, div_eq_mul_inv] at h
  rw [ENNReal.tsum_mul_right, CountableSkeleton.tsum_derivMass] at h
  rwa [← div_eq_mul_inv, ENNReal.div_eq_one_iff h0 ht] at h

end RecursiveMarkovChain

end PricedGrammars
