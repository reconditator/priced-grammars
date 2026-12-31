/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.SoftmaxProfile
public import PricedGrammars.Witness.CountableLeastFixedPointWitness

/-!
# A share softmax without a floor: the zero row of one infinite rule

On the one-rule skeleton `R → a_1 | a_2 | …` of
`CountableSkeleton.LeastFixedPointWitness.terminalSkeleton` (every production terminal), the logits
`η(a_k) = −k·ln 2` have exponentials `2^{−k}` with sum one, so their share softmax is the share
profile `sp(a_k) = 2^{−k}` (`CountableSkeleton.LeastFixedPointWitness.halfShares`). At the
positive charge `γ(a_k) = 4^{−k}`, which has no per-rule charge floor, the positive rule floor
fails, the least fixed point is `0` and the pricing output at it is the identically zero row. The
share softmax gives a share profile at every logit vector with a finite exponential sum; whether
it prices a law is decided by the charge, not by the softmax.

## Main results

* `CountableSkeleton.LeastFixedPointWitness.halfShares_eq_softmaxShare` — the profile `2^{−k}` is
  the share softmax of the logits `−k·ln 2` (production `k : ℕ` is `a_{k+1}`).
* `CountableSkeleton.LeastFixedPointWitness.softmaxShare_quarterCharge_witness` — those logits
  have a finite exponential sum, their share softmax is a share profile, the charge `4^{−k}` is
  positive, the positive rule floor fails, the least fixed point is `0` and the pricing output at
  it is `0` on every production.

## Modeling decisions

* The skeleton, the profile and the charge are those of
  `PricedGrammars.Witness.CountableLeastFixedPointWitness`; production `k : ℕ` is `a_{k+1}`, so
  the logit of production `k` is `−(k + 1)·ln 2`.
* The share softmax is `CountableSkeleton.softmaxShare`.

## Scope

This module is a witness: one hand-built skeleton with one rule and a rule with infinitely many
productions; nothing here is a result about every admissible grammar. It shows that a finite
exponential sum does not replace a charge floor in the safety of the pricing at a share softmax.

## Tags

witness, countable skeleton, infinitely many productions, share softmax, logits, rule floor, least
fixed point
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace LeastFixedPointWitness

/-- **The profile `2^{−k}` is a share softmax**: on the one rule with infinitely many terminal
productions, of the logits `−k·ln 2` (production `k : ℕ` is `a_{k+1}`, logit `−(k + 1)·ln 2`). -/
theorem halfShares_eq_softmaxShare :
    halfShares = terminalSkeleton.softmaxShare fun _ (k : ℕ) => -((k : ℝ) + 1) * Real.log 2 := by
  conv_lhs => rw [← softmaxShare_log_eq isShareProfile_halfShares]
  congr 1
  funext R k
  simp only [halfShares, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    Real.log_pow, Real.log_inv]
  push_cast
  ring

/-- **The witness**: the logits `−k·ln 2` on one rule with infinitely many terminal productions have
a finite exponential sum and their share softmax is a share profile; at the positive charge
`4^{−k}` the positive rule floor fails, the least fixed point is `0`, and the pricing output at it
is `0` on every production. -/
theorem softmaxShare_quarterCharge_witness :
    (∀ R, Summable fun k : terminalSkeleton.Production R =>
      Real.exp (-((k : ℝ) + 1) * Real.log 2)) ∧
    terminalSkeleton.IsShareProfile
      (terminalSkeleton.softmaxShare fun _ (k : ℕ) => -((k : ℝ) + 1) * Real.log 2) ∧
    terminalSkeleton.IsPositiveCharge quarterCharge ∧
    ¬ terminalSkeleton.HasPositiveRuleFloor quarterCharge
      (terminalSkeleton.softmaxShare fun _ (k : ℕ) => -((k : ℝ) + 1) * Real.log 2) ∧
    terminalSkeleton.chargedLfp quarterCharge
      (terminalSkeleton.softmaxShare fun _ (k : ℕ) => -((k : ℝ) + 1) * Real.log 2) = 0 ∧
    ∀ (R : Unit) (k : ℕ), terminalSkeleton.pricingOutput quarterCharge
      (terminalSkeleton.softmaxShare fun _ (k : ℕ) => -((k : ℝ) + 1) * Real.log 2)
      (terminalSkeleton.chargedLfp quarterCharge
        (terminalSkeleton.softmaxShare fun _ (k : ℕ) => -((k : ℝ) + 1) * Real.log 2)) R k = 0 := by
  rw [← halfShares_eq_softmaxShare]
  refine ⟨fun R => ?_, isShareProfile_halfShares, isPositiveCharge_quarterCharge,
    not_hasPositiveRuleFloor_quarterCharge, chargedLfp_quarterCharge,
    pricingOutput_quarterCharge⟩
  exact (isShareProfile_softmaxShare_iff _).mp
    (halfShares_eq_softmaxShare ▸ isShareProfile_halfShares) R

end LeastFixedPointWitness

end CountableSkeleton

end PricedGrammars
