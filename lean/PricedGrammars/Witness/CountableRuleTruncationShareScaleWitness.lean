/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.RuleTruncationRescaled
public import PricedGrammars.Witness.FiniteGrammarCodeShareScaleWitness
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Countable.FiniteGrammarCodeProductive

/-!
# The rescaled rule truncation at a rule that is not productive needs share scale at most one

At a rule that is not productive, the rescaled cut at the kept productions of the rule truncation
is `∞` from the rule's index on, with no hypothesis
(`CountableSkeleton.chargedLfp_rescaled_truncationKept_eq_top`);
`CountableSkeleton.tendsto_chargedLfp_rescaled_truncationKept_of_not_isProductive` concludes
that it converges to the least fixed point under a charge floor at unnormalised shares of share
scale at most one at every rule. This module shows that the share-scale hypothesis cannot be
dropped. On the code of the loop `S → ⟨S⟩` at charge one and share numerator two
(`CountableSkeleton.FiniteGrammarCodeShareScaleWitness.selfLoopCode`; every other rule of the
code's skeleton is terminal), the rule `0` is not productive and the least fixed point there is
one, while the rescaled cut is `∞` at every level from the rule's index on, for every indexing.

## Main results

* `CountableSkeleton.RuleTruncationShareScaleWitness.not_isProductive_zero` — the rule `0` of the
  loop's code is not productive.
* `CountableSkeleton.RuleTruncationShareScaleWitness.witness_selfLoopCode_rescaled_not_tendsto` —
  for every indexing `e`: the share numerators are unnormalised shares, the charge has a floor, the
  share scale is not at most one at every rule, the rule `0` is not productive; the rescaled cut is
  `∞` at `0` at every level `N ≥ e 0`, the least fixed point is one there, and the rescaled cut
  does not converge to it.

## Modeling decisions

* The grammar is the shipped code of
  `PricedGrammars.Witness.FiniteGrammarCodeShareScaleWitness`, read at its charge and share
  numerators; the indexing of the rules is any map `ℕ → ℕ`.

## Scope

* A witness on one skeleton that is not productive; whether a productive rule of some skeleton
  also needs the hypothesis is not treated here.

## Tags

witness, rule truncation, share scale, rescaled cut, productive rule
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology
open Filter

namespace PricedGrammars

namespace CountableSkeleton

namespace RuleTruncationShareScaleWitness

open FiniteGrammarCode FiniteGrammarCodeShareScaleWitness

/-- **The rule `0` of the loop's code is not productive.** -/
theorem not_isProductive_zero : ¬ (skeleton selfLoopCode).IsProductive 0 := fun h ↦
  not_productive fun R ↦ by
    rcases Nat.eq_zero_or_pos R with rfl | hR
    · exact h
    · exact isProductive_of_length_le hR

/-- **The limit of the rescaled rule truncation at a rule that is not productive needs share
scale at most one.** On the loop's code at its charge and share numerators, for every indexing `e`:
the share numerators are unnormalised shares and the charge has a floor, but the share scale is not
at most one at every rule; the rule `0` is not productive. The rescaled cut at the kept
productions of the rule truncation is `∞` at `0` from level `e 0` on, the least fixed point there
is one, and the rescaled cut does not converge to it. -/
theorem witness_selfLoopCode_rescaled_not_tendsto (e : ℕ → ℕ) :
    (skeleton selfLoopCode).IsUnnormalizedShares (listedShares selfLoopCode) ∧
    (skeleton selfLoopCode).HasChargeFloor (charge selfLoopCode) ∧
    ¬ (∀ R, (skeleton selfLoopCode).shareScale (listedShares selfLoopCode) R ≤ 1) ∧
    ¬ (skeleton selfLoopCode).IsProductive 0 ∧
    (∀ N, e 0 ≤ N → (skeleton selfLoopCode).chargedLfp (charge selfLoopCode)
      (fun R p ↦ (skeleton selfLoopCode).keptShares (listedShares selfLoopCode)
        ((skeleton selfLoopCode).truncationKept e N) R p /
        (skeleton selfLoopCode).shareScale ((skeleton selfLoopCode).keptShares
          (listedShares selfLoopCode) ((skeleton selfLoopCode).truncationKept e N)) R) 0 = ⊤) ∧
    (skeleton selfLoopCode).chargedLfp (charge selfLoopCode) (listedShares selfLoopCode) 0 = 1 ∧
    ¬ Tendsto (fun N ↦ (skeleton selfLoopCode).chargedLfp (charge selfLoopCode)
      (fun R p ↦ (skeleton selfLoopCode).keptShares (listedShares selfLoopCode)
        ((skeleton selfLoopCode).truncationKept e N) R p /
        (skeleton selfLoopCode).shareScale ((skeleton selfLoopCode).keptShares
          (listedShares selfLoopCode) ((skeleton selfLoopCode).truncationKept e N)) R) 0) atTop
      (𝓝 ((skeleton selfLoopCode).chargedLfp (charge selfLoopCode)
        (listedShares selfLoopCode) 0)) := by
  have htop : ∀ N, e 0 ≤ N → (skeleton selfLoopCode).chargedLfp (charge selfLoopCode)
      (fun R p ↦ (skeleton selfLoopCode).keptShares (listedShares selfLoopCode)
        ((skeleton selfLoopCode).truncationKept e N) R p /
        (skeleton selfLoopCode).shareScale ((skeleton selfLoopCode).keptShares
          (listedShares selfLoopCode) ((skeleton selfLoopCode).truncationKept e N)) R) 0 = ⊤ :=
    fun N hN ↦ chargedLfp_rescaled_truncationKept_eq_top _ _ hN
      fun h ↦ not_isProductive_zero h.isProductive
  refine ⟨isUnnormalizedShares_listedShares _, hasChargeFloor_charge _, fun h ↦ ?_,
    not_isProductive_zero, htop, chargedLfp_zero_eq_one, fun h ↦ ?_⟩
  · have := h 0
    rw [shareScale_listedShares_zero] at this
    norm_num at this
  · have h' : Tendsto (fun N ↦ (skeleton selfLoopCode).chargedLfp (charge selfLoopCode)
        (fun R p ↦ (skeleton selfLoopCode).keptShares (listedShares selfLoopCode)
          ((skeleton selfLoopCode).truncationKept e N) R p /
          (skeleton selfLoopCode).shareScale ((skeleton selfLoopCode).keptShares
            (listedShares selfLoopCode) ((skeleton selfLoopCode).truncationKept e N)) R) 0)
        atTop (𝓝 ⊤) :=
      tendsto_const_nhds.congr' (eventually_atTop.2 ⟨e 0, fun N hN ↦ (htop N hN).symm⟩)
    have := tendsto_nhds_unique h h' ▸ chargedLfp_zero_le_one
    simp at this

end RuleTruncationShareScaleWitness

end CountableSkeleton

end PricedGrammars
