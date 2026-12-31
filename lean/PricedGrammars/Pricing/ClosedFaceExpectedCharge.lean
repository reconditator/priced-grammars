/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.PricingOutput
import PricedGrammars.Pricing.ExpectedChargeSupersolutions
import PricedGrammars.Pricing.MaskGatePricing
import PricedGrammars.Pricing.UnnormalizedSharePricing

/-!
# The pricing output on a closed face: subcritical, with the solved charge as expected charge

On a finite skeleton, at a positive charge and a closed share vector (nonnegative
shares summing to the out-degree at every rule, zeros allowed), the pricing output at any
nonnegative fixed point of the charged operator is a subcritical law, and its expected charge is
that fixed point. At the solved charge (`chargedLfp`) of a closed share vector whose support
skeleton is productive this says that the chart is subcritical and that its expected charge is
the solved charge.

## Main results

* `Skeleton.isSubcriticalLaw_pricingOutput_of_isClosedShare` — on a skeleton, at a
  positive charge, a closed share vector and a nonnegative fixed point, the pricing output is
  subcritical.
* `Skeleton.expectedCharge_pricingOutput_of_isClosedShare` — under the same hypotheses the
  expected charge of the pricing output is the fixed point.
* `Skeleton.isSubcriticalLaw_chart_of_isClosedShare`,
  `Skeleton.expectedCharge_chart_of_isClosedShare` — on a skeleton, at a positive
  charge and a closed share vector whose support skeleton `G.maskSub hm.support` (the support as a
  kept set) is productive, the chart is subcritical and its expected charge is the solved charge.

## Modeling decisions

* **The fixed point.** The first two results hold at every nonnegative fixed point of the
  charged operator at the closed share vector; no productivity is asked of the skeleton there.
  The chart forms take the solved charge, a nonnegative fixed point under the productivity of
  the support skeleton (`Skeleton.isNonnegFixedPoint_chargedLfp_of_isClosedShare`).
* **The route.** At a closed share vector the share sum at every rule is the out-degree, so the
  charge vector plus the mean matrix applied to the fixed point returns the fixed point
  (`UnnormalizedSharePricing.chargePerNode_add_meanMatrix_mulVec`); the fixed point is then a
  supersolution, which gives subcriticality
  (`Skeleton.isSubcriticalLaw_of_sum_mul_prodChargeFun_le`), and the affine equation of a
  subcritical law has the expected charge as its only solution
  (`Skeleton.affine_iff_eq_expectedCharge`).
* **Closed share vectors.** `IsClosedShare` allows zero shares; a share vector (`IsShareVector`)
  is a closed share vector (`Skeleton.IsShareVector.isClosedShare`), so the first two results
  hold at every share vector.

## Scope

* Finite skeletons only; countable skeletons are not treated here.
* Closed share vectors only (shares summing to the out-degree); shares at another scale are not
  treated here.

## Tags

pricing output, closed face, subcritical law, expected charge, solved charge
-/

@[expose] public section

noncomputable section

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The pricing output on a closed face is subcritical.** On a skeleton, at a
positive charge, a closed share vector (zeros allowed) and a nonnegative fixed point of the
charged operator, the pricing output is a subcritical law. -/
theorem isSubcriticalLaw_pricingOutput_of_isClosedShare {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsClosedShare m) {Γ : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) : G.IsSubcriticalLaw (G.pricingOutput γ m Γ) := by
  refine G.isSubcriticalLaw_of_sum_mul_prodChargeFun_le hγ
    (UnnormalizedSharePricing.isProperLaw_pricingOutput_of_isClosedShare hγ hm hΓ) hΓ.1
    fun R ↦ ?_
  have h := UnnormalizedSharePricing.chargePerNode_add_meanMatrix_mulVec hγ hΓ R
  rw [hm.2 R, div_self (Nat.cast_ne_zero.2 (G.n_ne_zero R)), one_mul] at h
  simp only [prodChargeFun]
  rw [sum_mul_prodCharge]
  exact h.le

/-- **The expected charge of the pricing output on a closed face is the fixed point.** On a
skeleton, at a positive charge, a closed share vector (zeros allowed) and a
nonnegative fixed point `Γ` of the charged operator, the expected charge of the pricing output
is `Γ`. -/
theorem expectedCharge_pricingOutput_of_isClosedShare {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsClosedShare m) {Γ : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) : G.expectedCharge γ (G.pricingOutput γ m Γ) = Γ := by
  refine ((G.affine_iff_eq_expectedCharge
    (isSubcriticalLaw_pricingOutput_of_isClosedShare hγ hm hΓ) Γ).1 fun R ↦ ?_).symm
  have h := UnnormalizedSharePricing.chargePerNode_add_meanMatrix_mulVec hγ hΓ R
  rw [hm.2 R, div_self (Nat.cast_ne_zero.2 (G.n_ne_zero R)), one_mul] at h
  exact h.symm

/-- **The chart on a closed face is subcritical.** On a skeleton, at a positive
charge and a closed share vector (zeros allowed) whose support skeleton is productive, the
pricing output at the solved charge is a subcritical law. -/
theorem isSubcriticalLaw_chart_of_isClosedShare {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsClosedShare m)
    (hface : (G.maskSub hm.support).Productive) : G.IsSubcriticalLaw (G.chart γ m) :=
  isSubcriticalLaw_pricingOutput_of_isClosedShare hγ hm
    (G.isNonnegFixedPoint_chargedLfp_of_isClosedShare γ hγ m hm hface)

/-- **The expected charge of the chart on a closed face is the solved charge.** At a positive
charge and a closed share vector (zeros allowed) whose support skeleton is productive,
the expected charge of the pricing output is the solved charge. -/
theorem expectedCharge_chart_of_isClosedShare {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsClosedShare m)
    (hface : (G.maskSub hm.support).Productive) :
    G.expectedCharge γ (G.chart γ m) = G.chargedLfp γ m :=
  expectedCharge_pricingOutput_of_isClosedShare hγ hm
    (G.isNonnegFixedPoint_chargedLfp_of_isClosedShare γ hγ m hm hface)

end Skeleton

end PricedGrammars
