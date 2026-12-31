/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableEventReturnChainWitness
public import PricedGrammars.Witness.CountableOneRuleFinishingWitness
public import PricedGrammars.Witness.CountablePassStopCertificateWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Analysis.ENNRealProductDivergence

/-!
# Witness: three facts of the pass-stop chains, the event chains and the one-rule loop

Three facts on chain witnesses of countable skeletons, each stated as one theorem.

* On the pass-stop chain, the law passing `1/2` before `R_t` and `(n+1)/(n+2)` at `R_n`, `n ≥ t`
  (`CountableSkeleton.PassStopChainsWitness.harmonicTailLaw t`), has infinite expected size from
  `R_t` itself.
* The rows of the event chain with returns (`CountableSkeleton.EventChainWitness.returnLaw`,
  exits as the event chain, returns `2^{−(t+3)}`) form a share profile, so that law is a
  root-choice law (the event chain itself is
  `CountableSkeleton.EventChainWitness.isShareProfile_finishLaw_rows`).
* On `S → ⟨S⟩ | a`, the law passing `1`
  (`CountableSkeleton.OneRuleFinishingWitness.passRuleLaw 1`) gives `a` probability `0`.

## Main results

* `CountableSkeleton.PassStopChainsWitness.expectedSize_harmonicTailLaw_self` —
  `expectedSize(R_t) = ∞` for every `t`.
* `CountableSkeleton.EventChainWitness.isShareProfile_returnLaw_rows` — at every set of event
  stages, the rows of the chain with returns form a share profile.
* `CountableSkeleton.OneRuleFinishingWitness.passRuleLaw_one_rows_false` — the law passing `1`
  has a zero entry.

## Modeling decisions

* A set of event stages is a predicate `ev : ℕ → Bool`, as in
  `CountableSkeleton.EventChainWitness.finishLaw`.

## Scope

* Witness facts at the stated laws only.

## Tags

witness, countable skeleton, chain grammar, expected size, root-choice law, zero entry
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace PassStopChainsWitness


/-- **Infinite expected size from `R_t`**: the law passing `1/2` before `R_t` and `(n+1)/(n+2)`
at `R_n`, `n ≥ t`, has infinite expected size at the rule `R_t`. -/
theorem expectedSize_harmonicTailLaw_self (t : ℕ) :
    passStop.expectedSize (harmonicTailLaw t).rows t = ⊤ := by
  rw [chain_expectedSize_apply]
  refine top_unique (ENNReal.tsum_inv_nat_add_one_eq_top.symm.le.trans
    (ENNReal.tsum_le_tsum fun j => ?_))
  rw [prod_chainMean_harmonicTailLaw]
  have hj : ((j : ℝ≥0∞) + 1)⁻¹ = ENNReal.ofReal (1 / ((j : ℝ) + 1)) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  rw [hj]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [(t.cast_nonneg : (0 : ℝ) ≤ t), (j.cast_nonneg : (0 : ℝ) ≤ j)]

end PassStopChainsWitness

namespace EventChainWitness

/-- **The chain with returns is a root-choice law**: at every set of event stages its rows form
a share profile. -/
theorem isShareProfile_returnLaw_rows (ev : ℕ → Bool) :
    returnChain.IsShareProfile (returnLaw ev).rows :=
  isShareProfile_pmf (returnLaw ev).productionLaw (isPositiveLaw_returnLaw ev)

end EventChainWitness

namespace OneRuleFinishingWitness

/-- **The law passing `1` has a zero entry**: it gives the terminal production `a` probability
`0`. -/
theorem passRuleLaw_one_rows_false : (passRuleLaw 1 zero_le_one le_rfl).rows () false = 0 := by
  rw [passRuleLaw_rows]
  simp

end OneRuleFinishingWitness

end CountableSkeleton

end PricedGrammars
