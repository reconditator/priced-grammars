/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.RecursiveMarkovChainOutcomeWitness
public import PricedGrammars.Witness.RecursiveMarkovChainWitness
import PricedGrammars.Countable.RecursiveMarkovChainVertexLaw

/-!
# Two recursive Markov chains: the return bracket of the pass/stop chain; the cubic and the zero
conditioned entries of the chain with two outlets

Further values of two witness chains. The pass/stop chain `R_n → ⟨R_{n+1}⟩ | a` at
`p_n = 1 − 4^{-(n+1)}`, read as a chain with no calls, returns from `R_0` with probability in
`[19/64, 1/3]`: the run never returns with probability in `[2/3, 45/64]`. On the chain with two
outlets `x₁`, `x₂`, every real solution `(u₁, u₂)` of its two equations has `u₂ = 1/(6 − 4u₁)` and
solves the cubic `(2u₁ − 1)(4u₁² − 10u₁ + 5) = 0`, whose roots are ordered
`1/2 < (5 − √5)/4 < (5 + √5)/4`; and conditioned on its outlet the chain gives probability zero to
the five remaining productions of the six pairs `(e, xᵢ)`, `(c, xᵢ)`, `(c₂, xᵢ)`.

## Main results

* `RecursiveMarkovChain.PassStopChainWitness.extinctionVector_zero_bracket` — the pass/stop chain
  returns from `R_0` with probability in `[19/64, 1/3]`.
* `RecursiveMarkovChain.TwoOutletWitness.cubic_leastRoot` — the two equations give
  `u₂ = 1/(6 − 4u₁)` and the cubic; `1/2` is the least of its three roots.
* `RecursiveMarkovChain.TwoOutletWitness.conditioned_rows_zero` — the five zero entries of the
  rows of the chain with two outlets conditioned on its outlet.

## Modeling decisions

* The bracket is stated on the finishing probabilities of the vertex law, with `ENNReal.ofReal` of
  the two rationals; the equations and the cubic are stated in `ℝ`.
* The conditioned rows are `CountableSkeleton.fixedPointDualRows` of the outcome table at its tree
  total, as in `RecursiveMarkovChain.TwoOutletWitness.conditioned_rows`.

## Scope

* Witness values only: two chains, nothing general. Only the bracket is proved, not the value
  `1 − Π_{n≥1}(1 − 4^{-n})`.

## Tags

recursive Markov chain, witness
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace RecursiveMarkovChain

namespace PassStopChainWitness

open CountableSkeleton

/-- **The pass/stop chain returns from `R_0` with probability in `[19/64, 1/3]`**: it never
returns with probability in `[2/3, 45/64]`. -/
theorem extinctionVector_zero_bracket :
    ENNReal.ofReal (19 / 64) ≤
        chain.vertexSkeleton.extinctionVector chain.vertexLaw.rows (some 0) ∧
      chain.vertexSkeleton.extinctionVector chain.vertexLaw.rows (some 0) ≤
        ENNReal.ofReal (1 / 3) := by
  refine ⟨?_, extinctionVector_zero_le⟩
  have hfix := congrFun (generatingMap_extinctionVector (G := chain.vertexSkeleton)
    chain.vertexLaw.rows)
  have hnone : chain.vertexSkeleton.extinctionVector chain.vertexLaw.rows none = 1 := by
    rw [← hfix, generatingMap_vertexLaw_outlet kind_none]
  have h1 : ENNReal.ofReal (stopProb 1) ≤
      chain.vertexSkeleton.extinctionVector chain.vertexLaw.rows (some 1) := by
    rw [← hfix, generatingMap_some, hnone, mul_one]
    exact le_add_self
  rw [← hfix, generatingMap_some, hnone, mul_one]
  have hs0 : stopProb 0 = 1 / 4 := by norm_num [stopProb]
  have hs1 : stopProb 1 = 1 / 16 := by norm_num [stopProb]
  rw [hs1] at h1
  rw [hs0]
  calc ENNReal.ofReal (19 / 64)
      = ENNReal.ofReal (1 - 1 / 4) * ENNReal.ofReal (1 / 16) + ENNReal.ofReal (1 / 4) := by
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num
    _ ≤ _ := by gcongr

end PassStopChainWitness

namespace TwoOutletWitness

open CountableSkeleton

/-- **The cubic and its least root**: every real solution `(u₁, u₂)` of
`u₁ = 1/6 + (2/3)(u₁² + u₂)`, `u₂ = 1/6 + (2/3)u₁u₂` has `u₂ = 1/(6 − 4u₁)` and solves
`(2u₁ − 1)(4u₁² − 10u₁ + 5) = 0`; and `1/2 < (5 − √5)/4 < (5 + √5)/4`. -/
theorem cubic_leastRoot :
    (∀ u₁ u₂ : ℝ, u₁ = 1 / 6 + 2 / 3 * (u₁ ^ 2 + u₂) → u₂ = 1 / 6 + 2 / 3 * (u₁ * u₂) →
      u₂ = 1 / (6 - 4 * u₁) ∧ (2 * u₁ - 1) * (4 * u₁ ^ 2 - 10 * u₁ + 5) = 0) ∧
    1 / 2 < (5 - Real.sqrt 5) / 4 ∧ (5 - Real.sqrt 5) / 4 < (5 + Real.sqrt 5) / 4 := by
  have h5 : Real.sqrt 5 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h5' : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  refine ⟨fun u₁ u₂ h1 h2 => ?_, by linarith, by linarith⟩
  have hd : u₂ * (6 - 4 * u₁) = 1 := by linear_combination 6 * h2
  refine ⟨eq_one_div_of_mul_eq_one_left hd, ?_⟩
  linear_combination 6 * (3 - 2 * u₁) * h1 + 2 * hd

/-- **The zero entries of the conditioned rows**: conditioned on its outlet, the two-outlet chain
gives probability zero to the step to `x₂` at `(e, x₁)`, the call returning by `x₂` at `(c₂, x₁)`,
the step to `x₁` at `(e, x₂)`, the call returning by `x₂` at `(c, x₂)` and the call returning by
`x₁` at `(c₂, x₂)`. -/
theorem conditioned_rows_zero :
    chain.outcomeSkeleton.fixedPointDualRows chain.outcomeTable chain.outcomeTotal
        (outletPair 0 3 (Or.inl rfl))
        ⟨some 4, isOutcomeStep_entry _ (Or.inr (Or.inr rfl))⟩ = 0 ∧
    chain.outcomeSkeleton.fixedPointDualRows chain.outcomeTable chain.outcomeTotal
        (outletPair 2 3 (Or.inl rfl)) ⟨some 4, isOutcomeStep_call rfl _ (Or.inr rfl)⟩ = 0 ∧
    chain.outcomeSkeleton.fixedPointDualRows chain.outcomeTable chain.outcomeTotal
        (outletPair 0 4 (Or.inr rfl))
        ⟨some 3, isOutcomeStep_entry _ (Or.inr (Or.inl rfl))⟩ = 0 ∧
    chain.outcomeSkeleton.fixedPointDualRows chain.outcomeTable chain.outcomeTotal
        (outletPair 1 4 (Or.inr rfl)) ⟨some 4, isOutcomeStep_call rfl _ (Or.inr rfl)⟩ = 0 ∧
    chain.outcomeSkeleton.fixedPointDualRows chain.outcomeTable chain.outcomeTotal
        (outletPair 2 4 (Or.inr rfl)) ⟨some 3, isOutcomeStep_call rfl _ (Or.inl rfl)⟩ = 0 := by
  have h43 : chain.outcomeTotal (chain.pair 4 (some 3)) = 0 :=
    outcomeTotal_outlet_of_ne (by rw [pair_fst]; rfl)
      (by rw [pair_snd_some (mem_outlets_iff.2 (Or.inl rfl)), pair_fst]; decide)
  have h34 : chain.outcomeTotal (chain.pair 3 (some 4)) = 0 :=
    outcomeTotal_outlet_of_ne (by rw [pair_fst]; rfl)
      (by rw [pair_snd_some (mem_outlets_iff.2 (Or.inr rfl)), pair_fst]; decide)
  have hr14 : chain.returnVertex 1 4 = 3 := rfl
  have hr23 : chain.returnVertex 2 3 = 3 := rfl
  have hr24 : chain.returnVertex 2 4 = 4 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [fixedPointDualRows_entry 3 _ (Or.inr (Or.inr rfl)), h43, mul_zero, ENNReal.zero_div]
  · rw [fixedPointDualRows_call rfl 3 _ (Or.inr rfl), hr24, h43, mul_zero, ENNReal.zero_div]
  · rw [fixedPointDualRows_entry 4 _ (Or.inr (Or.inl rfl)), h34, mul_zero, ENNReal.zero_div]
  · rw [fixedPointDualRows_call rfl 4 _ (Or.inr rfl), hr14, h34, mul_zero, ENNReal.zero_div]
  · rw [fixedPointDualRows_call rfl 4 _ (Or.inl rfl), hr23, h34, mul_zero, ENNReal.zero_div]

end TwoOutletWitness

end RecursiveMarkovChain

end PricedGrammars
