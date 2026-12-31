/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableLeastFixedPointWitness

/-!
# The rule floor is needed for the row sum of the pricing output at the least fixed point

Under unnormalised shares and a positive rule floor, the pricing output at the least fixed point
sums over the productions of a rule to `1` where the least fixed point is finite and to `0` where
it is `∞` (`CountableSkeleton.tsum_pricingOutput_chargedLfp`). This module shows that the positive
rule floor cannot be dropped from that statement: on the one-rule skeleton
`R → a_1 | a_2 | …` of `PricedGrammars.Witness.CountableLeastFixedPointWitness`, every
production terminal, at the
shares `2^{−k}` and the charge `4^{−k}`, the shares are a share profile (so unnormalised shares, at
share scale one) and the charge is positive, the rule floor fails, the least fixed point is `0`
(finite), and the pricing output at it is the zero row: the row sums to `0`, not to `1`.

## Main results

* `CountableSkeleton.LeastFixedPointWitness.quarterCharge_ruleFloor_needed_for_row_sum` — on the
  one-rule terminal skeleton at shares `2^{−k}` and charge `4^{−k}`: the shares are unnormalised
  shares and a share profile, the charge is positive, the rule floor fails, the least fixed point is
  finite at the rule, the row of the pricing output at it sums to `0`, and this sum differs from the
  value `if lfp = ∞ then 0 else 1` that the positive rule floor gives.

## Modeling decisions

* The grammar, the shares and the charge are those of
  `PricedGrammars.Witness.CountableLeastFixedPointWitness` (`terminalSkeleton`, `halfShares`,
  `quarterCharge`), used by name; the facts about them that this module rests on (the failure
  of the rule floor, the least fixed point `0`, the zero row) are the theorems of that module.
* The conclusion refuted is stated literally as in
  `CountableSkeleton.tsum_pricingOutput_chargedLfp`: the sum over the productions of the rule, in
  `[0, ∞]`, against `if lfp = ∞ then 0 else 1`.

## Scope

This module is a witness: one hand-built skeleton with one rule that has infinitely many
productions; nothing here is a result about every admissible grammar. It shows only that the
positive rule floor is needed in the row sum at the least fixed point; it does not treat the row
sum at other solved charges. The witness needs infinitely many productions at the rule: with
finitely many productions, a positive charge and finite shares the rule floor holds
(`CountableSkeleton.hasPositiveRuleFloor_of_hasFiniteProductions`), so no witness of this kind
exists on a grammar with finitely many productions at every rule.

## Tags

witness, countable skeleton, rule floor, pricing output, row sum, least fixed point
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace LeastFixedPointWitness

/-- **The rule floor is needed for the row sum at the least fixed point.** On the one-rule skeleton
with terminal productions `a_1, a_2, …`, at shares `2^{−k}` and charge `4^{−k}`: the shares are
unnormalised shares and a share profile, the charge is positive, the positive rule floor fails, the
least fixed point is finite at the rule, and the pricing output at it sums over the rule to `0`,
which is not the value `if lfp = ∞ then 0 else 1` of the row sum under the rule floor. -/
theorem quarterCharge_ruleFloor_needed_for_row_sum :
    terminalSkeleton.IsUnnormalizedShares halfShares ∧ terminalSkeleton.IsShareProfile halfShares ∧
      terminalSkeleton.IsPositiveCharge quarterCharge ∧
      ¬ terminalSkeleton.HasPositiveRuleFloor quarterCharge halfShares ∧
      terminalSkeleton.chargedLfp quarterCharge halfShares () ≠ ⊤ ∧
      ∑' p, terminalSkeleton.pricingOutput quarterCharge halfShares
        (terminalSkeleton.chargedLfp quarterCharge halfShares) () p = 0 ∧
      ∑' p, terminalSkeleton.pricingOutput quarterCharge halfShares
          (terminalSkeleton.chargedLfp quarterCharge halfShares) () p ≠
        if terminalSkeleton.chargedLfp quarterCharge halfShares () = ⊤ then 0 else 1 := by
  have hfin : terminalSkeleton.chargedLfp quarterCharge halfShares () ≠ ⊤ := by
    rw [chargedLfp_quarterCharge]
    exact ENNReal.zero_ne_top
  have hsum : ∑' p, terminalSkeleton.pricingOutput quarterCharge halfShares
      (terminalSkeleton.chargedLfp quarterCharge halfShares) () p = 0 := by
    simp_rw [pricingOutput_quarterCharge]
    exact tsum_zero
  refine ⟨isShareProfile_halfShares.isUnnormalizedShares, isShareProfile_halfShares,
    isPositiveCharge_quarterCharge, not_hasPositiveRuleFloor_quarterCharge, hfin, hsum, ?_⟩
  rw [hsum, if_neg hfin]
  exact zero_ne_one

end LeastFixedPointWitness

end CountableSkeleton

end PricedGrammars

end
