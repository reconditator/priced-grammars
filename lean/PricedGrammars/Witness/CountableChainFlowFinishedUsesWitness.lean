/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableChainFlowWitness

/-!
# The flow of the pass chain is no sum over finished derivations

The flow that passes at every level of the pass/stop chain conserves flow with root mass one. No
weights on the finished derivations have it as their weighted uses, because every finished
derivation ends in a terminal production.

## Main results

* `CountableSkeleton.ChainFlowWitness.not_exists_tsum_mul_useCount_eq_chainFlow` — no weights on the
  finished derivations give the flow.

## Modeling decisions

* The weights are any function on the derivations with values in `[0, ∞]`; the masses of a law,
  finishing or not, are one case.

## Scope

* One skeleton and one flow.

## Tags

witness, flow conservation, expected uses
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace ChainFlowWitness


/-- **No weights on the finished derivations have the flow of the pass chain as their weighted
uses.** -/
theorem not_exists_tsum_mul_useCount_eq_chainFlow :
    ¬ ∃ w : passStop.Derivation 0 → ℝ≥0∞, ∀ n (p : passStop.Production n),
      ∑' τ, w τ * τ.useCount p = chainFlow n p := by
  rintro ⟨w, hw⟩
  have h0 : ∀ τ, w τ = 0 := fun τ => by
    have h1 : w τ * ∑' n, τ.useCount (R := n) (G := passStop) false = 0 := by
      rw [← ENNReal.tsum_mul_left, ENNReal.tsum_eq_zero]
      intro n
      have := (hw n false).trans (show chainFlow n false = 0 by
        simp [SafeWallLimitWitness.stayProfile])
      exact ENNReal.tsum_eq_zero.mp this τ
    exact (mul_eq_zero.mp h1).resolve_right
      (zero_lt_one.trans_le (one_le_tsum_useCount_terminal τ)).ne'
  have := hw 0 true
  simp [h0, SafeWallLimitWitness.stayProfile] at this

end ChainFlowWitness

end CountableSkeleton

end PricedGrammars
