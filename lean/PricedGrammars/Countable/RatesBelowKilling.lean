/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.HarmonicPart
public import PricedGrammars.Countable.LawRates
import PricedGrammars.Classical.NonnegKernel.ShrunkenVectorRates
import PricedGrammars.Classical.NonnegKernel.Subinvariant
import PricedGrammars.Countable.FiniteRuleUniqueness
import PricedGrammars.Countable.LeastFixedPoint

/-!
# The rates of the mean matrix at a solved charge lie below one minus the least killing

At a solved charge `x` of shares of share scale at most one at every rule, the mean matrix `M_x` of
the pricing output takes `x` to at most `(1 − 𝔨_x)·x`, with `𝔨_x = inf_R d_x(R)/x(R)` the least
killing. So on every countable skeleton the local rate is at most `1 − 𝔨_x` at every rule, and,
where `x` is bounded below by a positive constant, so is the global rate. No upper bound of the
solved charge is asked.

## Main results

* `CountableSkeleton.IsSolvedCharge.localRate_le_one_sub_leastSpineKilling` — the local rate.
* `CountableSkeleton.IsSolvedCharge.globalRate_le_one_sub_leastSpineKilling` — the global rate,
  where the solved charge is bounded below.
* `CountableSkeleton.IsSolvedCharge.globalRate_le_one_sub_leastSpineKilling_of_hasChargeFloor` —
  the same under a charge floor.

## Modeling decisions

* The charge enters only through the inequality `M_x x ≤ (1 − 𝔨_x)·x`; the bounds of the rates are
  the kernel statements `NonnegKernel.convergenceNorm_le_of_smul_le` and
  `NonnegKernel.rowGrowthRate_le_of_smul_le`.

## Scope

* Upper bounds of the two rates, at every solved charge of shares of share scale at most one, the
  solved charge bounded or not.

## Tags

countable skeleton, solved charge, least killing, local rate, global rate, Collatz–Wielandt
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞}

/-- **The local rate lies below one minus the least killing**: on every countable skeleton, at a
solved charge `x` of shares of share scale at most one at every rule, the local rate of the pricing
output at `x` is at most `1 − 𝔨_x` at every rule, `𝔨_x = inf_R d_x(R)/x(R)`. -/
theorem IsSolvedCharge.localRate_le_one_sub_leastSpineKilling (hx : G.IsSolvedCharge γ m x)
    (hms : ∀ R, G.shareScale m R ≤ 1) (R : V) :
    G.localRate (G.pricingOutput γ m x) R ≤ 1 - G.leastSpineKilling γ m x :=
  NonnegKernel.convergenceNorm_le_of_smul_le (fun S => hx.meanMatrix_smul_le hms S)
    (hx.pos R).ne' (hx.ne_top R)

/-- **The global rate lies below one minus the least killing where the solved charge is bounded
below**: on every countable skeleton, at a solved charge `x` of shares of share scale at most one at
every rule with `inf_R x(R) > 0`, the global rate of the pricing output at `x` is at most `1 − 𝔨_x`
at every rule. The solved charge may be unbounded. -/
theorem IsSolvedCharge.globalRate_le_one_sub_leastSpineKilling (hx : G.IsSolvedCharge γ m x)
    (hms : ∀ R, G.shareScale m R ≤ 1) (hinf : 0 < ⨅ R, x R) (R : V) :
    G.globalRate (G.pricingOutput γ m x) R ≤ 1 - G.leastSpineKilling γ m x :=
  NonnegKernel.rowGrowthRate_le_of_smul_le (fun S => hx.meanMatrix_smul_le hms S) hinf.ne'
    (iInf_le x) (hx.ne_top R)

/-- **Under a charge floor the global rate lies below one minus the least killing**, at every solved
charge of shares of share scale at most one at every rule and at every rule. -/
theorem IsSolvedCharge.globalRate_le_one_sub_leastSpineKilling_of_hasChargeFloor
    (hx : G.IsSolvedCharge γ m x) (hfl : G.HasChargeFloor γ) (hms : ∀ R, G.shareScale m R ≤ 1)
    (R : V) : G.globalRate (G.pricingOutput γ m x) R ≤ 1 - G.leastSpineKilling γ m x := by
  refine hx.globalRate_le_one_sub_leastSpineKilling hms ?_ R
  refine ((hasChargeFloor_iff_leastCharge_pos γ).mp hfl).trans_le (le_iInf fun S => ?_)
  rw [← congrFun hx.fixed S]
  exact leastCharge_le_chargedPhiAtShares γ (hms S) x

end CountableSkeleton

end PricedGrammars

end

end
