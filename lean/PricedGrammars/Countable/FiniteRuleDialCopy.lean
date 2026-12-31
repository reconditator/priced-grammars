/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.FiniteSkeleton
public import PricedGrammars.Pricing.ShareScaleChart

/-!
# The dial's copy with finitely many rules, above the spectral radius

The discounted expected charge of a finite skeleton (the resolvent
`𝔰⁻¹(I − 𝔰⁻¹M_Q)⁻¹ d^γ_Q`, through its Neumann series) is the discounted expected charge of its
countable form, read in `[0, ∞]`, at every share scale above the real spectral radius of the mean
matrix. The dial's copy on a countable skeleton with finitely many rules (its least fixed point
`𝔰^{−k}Γ̄^{γ,𝔰}_Q(R)` at `(R, k)` at the read-off, and its output rows `Q` at every depth) is in
`PricedGrammars.Countable.FiniteRuleShareScalePricedLaw`.

## Main results

* `Skeleton.discountedExpectedCharge_toCountableSkeleton` — a nonnegative function `γ` in
  place of the charge and nonnegative rows, `ρ(M_Q) < 𝔰`: the countable discounted expected charge
  of the countable form at `𝔰` is the finite one, read in `[0, ∞]`.
* The productive forms of the dial's copy,
  `CountableSkeleton.chargedLfp_depthUnrolled_shareScaleReadOff_of_isPositiveLaw` and
  `CountableSkeleton.pricingOutput_depthUnrolled_shareScaleReadOff_of_isPositiveLaw`, are in
  `PricedGrammars.Countable.FiniteRuleShareScalePricedLaw`.

## Modeling decisions

* The share scale is a real number for the finite skeleton, read through `ENNReal.ofReal`; the
  countable form is `Skeleton.toCountableSkeleton` with the charge `Skeleton.toCountableCharge` and
  the rows read through `ENNReal.ofReal`.

## Scope

Only the finite skeleton's countable form is read here; nothing is stated at infinitely many rules.

## Tags

countable skeleton, finite skeleton, dial, depth unrolling, discounted expected charge, resolvent
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The discounted expected charge of the countable form** is the finite one: at a nonnegative
function in place of the charge, nonnegative rows and a share scale above the spectral radius of the
mean matrix. -/
theorem discountedExpectedCharge_toCountableSkeleton {γ Q : G.ProdFun}
    (hγ : ∀ R p, 0 ≤ γ R p) (hQ : ∀ R p, 0 ≤ Q R p) {s : ℝ}
    (hs : (G.meanMatrix Q).realRadius < s) :
    (G.toCountableSkeleton).discountedExpectedCharge (G.toCountableCharge γ)
        (fun R p => ENNReal.ofReal (Q R p)) (ENNReal.ofReal s) =
      fun R => ENNReal.ofReal (G.discountedExpectedCharge γ Q s R) := by
  have hs0 : 0 < s := lt_of_le_of_lt (Matrix.realRadius_nonneg _) hs
  have hA : ∀ i j, 0 ≤ (s⁻¹ • G.meanMatrix Q) i j := fun i j =>
    mul_nonneg (inv_nonneg.mpr hs0.le) (G.meanMatrix_nonneg hQ i j)
  have hd : ∀ j, 0 ≤ (s⁻¹ • G.chargePerNode γ Q) j := fun j =>
    mul_nonneg (inv_nonneg.mpr hs0.le) (Finset.sum_nonneg fun p _ => mul_nonneg (hQ j p) (hγ j p))
  have hK : (ENNReal.ofReal s)⁻¹ • (G.toCountableSkeleton).meanMatrix
      (fun R p => ENNReal.ofReal (Q R p)) = NonnegKernel.ofMatrix (s⁻¹ • G.meanMatrix Q) := by
    rw [meanMatrix_toCountableSkeleton hQ]
    funext i j
    rw [NonnegKernel.smul_kernel_apply, NonnegKernel.ofMatrix_apply, NonnegKernel.ofMatrix_apply,
      Matrix.smul_apply, smul_eq_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hs0.le),
      ENNReal.ofReal_inv_of_pos hs0]
  have hD : (ENNReal.ofReal s)⁻¹ • (G.toCountableSkeleton).chargePerNode
      (G.toCountableCharge γ) (fun R p => ENNReal.ofReal (Q R p)) =
      fun j => ENNReal.ofReal ((s⁻¹ • G.chargePerNode γ Q) j) := by
    rw [chargePerNode_toCountableSkeleton hγ hQ]
    funext j
    rw [Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul,
      ENNReal.ofReal_mul (inv_nonneg.mpr hs0.le), ENNReal.ofReal_inv_of_pos hs0]
  rw [CountableSkeleton.discountedExpectedCharge, hK, hD,
    NonnegKernel.potential_ofMatrix_of_spectralRadius_lt_one hA hd
      (spectralRadius_inv_smul_meanMatrix_lt_one hQ hs)]
  funext R
  congr 1
  rw [discountedExpectedCharge, Pi.smul_apply, smul_eq_mul, Matrix.neumannSolve,
    Matrix.neumannSolve, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]

end Skeleton

end PricedGrammars

end
