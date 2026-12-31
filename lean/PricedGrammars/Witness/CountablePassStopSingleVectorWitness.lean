/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountablePassStopChainsWitness

/-!
# A vector subinvariant on every component does not certify finishing

On the pass/stop chain every component is one rule, and no rule refers to itself. So the vector `1`
is subinvariant on every component at every law, also at the strictly positive law that does not
finish.

## Main results

* `CountableSkeleton.PassStopChainsWitness.survivingLaw_one_subinvariant_not_isFinishing` — the
  vector `1` is subinvariant on every component, and the law does not finish.

## Modeling decisions

* The chain and the law are those of `PricedGrammars.Witness.CountablePassStopChainsWitness`: at
  level `n` it passes with probability `1 - 4^{-(n+1)}`.

## Scope

* One skeleton and one law.

## Tags

witness, certificate, subinvariant vector, finishing, pass/stop chain
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace PassStopChainsWitness


/-- **On the pass/stop chain the vector `1` is subinvariant on every component and the law passing
with probability `1 − 4^{−(n+1)}` does not finish**: the chain is productive, the law strictly
positive. -/
theorem survivingLaw_one_subinvariant_not_isFinishing :
    passStop.Productive ∧ IsPositiveLaw survivingLaw ∧
      (∀ n, ∑' S : passStop.component n,
        passStop.meanMatrix survivingLaw.rows n S * (1 : ℕ → ℝ≥0∞) S ≤ (1 : ℕ → ℝ≥0∞) n) ∧
      ¬ passStop.IsFinishing survivingLaw.rows := by
  refine ⟨fun n => (chain_isProductive_iff _).mpr ⟨n, le_rfl, false, rfl⟩,
    isPositiveLaw_survivingLaw, fun n => ?_, not_isFinishing_survivingLaw⟩
  refine (ENNReal.tsum_eq_zero.mpr fun S => ?_).trans_le zero_le
  rw [chain_meanMatrix_apply, if_neg, zero_mul]
  intro h
  have hr : ∀ a b, passStop.Reach a b → a ≤ b := fun a b hab => by
    induction hab with
    | refl => exact le_rfl
    | tail _ h ih =>
      obtain ⟨p, hp⟩ := h
      exact ih.trans (by
        by_contra hlt
        exact hp (Finsupp.single_eq_of_ne (by omega)))
  have := hr _ _ S.2.2
  omega

end PassStopChainsWitness

end CountableSkeleton

end PricedGrammars
