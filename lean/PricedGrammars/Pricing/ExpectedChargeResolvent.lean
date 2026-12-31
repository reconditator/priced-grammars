/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module
public import PricedGrammars.Pricing.PricingOutput
import PricedGrammars.Classical.NonnegMatrix.NeumannInverse
import PricedGrammars.Classical.NonnegMatrix.SpectralRadius


/-!
# The expected charge of an external law as a resolvent

An external law `Q` is read by the chart through its mean matrix `M_Q = meanMatrix Q`, its charge
per node `d^B_Q = chargePerNode B Q` at a charge `B`, and the expected charge
`Γ̄^B_Q = expectedCharge B Q`, the Neumann series `Σ_k M_Q^k·d^B_Q`. At subcritical rows this
file identifies that series with the resolvent `(I − M_Q)⁻¹` applied to `d^B_Q`.

The equivalent computable readings of `ρ(M_Q) < 1` and what they buy are separate lemmas:
`Skeleton.isSubcriticalLaw_iff_summable_chargePerNode`,
`Skeleton.isSubcriticalLaw_iff_exists_one_add_mulVec_le`,
`Skeleton.isSubcriticalLaw_iff_isUnit_and_inv_mulVec_nonneg`,
`Skeleton.derivationMeasure_univ_of_isSubcriticalLaw`,
`Skeleton.lintegral_accumulatedCharge_eq_expectedCharge`, `Skeleton.affine_iff_eq_expectedCharge`,
`Skeleton.leastCharge_le_expectedCharge` and `ChargeRescale.expectedCharge_smul`.

## Main results

* `CrossAgreement.expectedCharge_eq_inv_one_sub_mulVec` — at subcritical rows `Q` and any
  charge `B`, `Γ̄^B_Q = (I − M_Q)⁻¹·d^B_Q`.

## Modeling decisions

* **The law is data.** `Q` is an external law read by the chart: no row is formed, reweighted,
  mixed or normalised here. Every object read here is a pricing-coordinate object of the law
  (`meanMatrix`, `chargePerNode`, `expectedCharge`).
* **The resolvent is the matrix inverse.** `(I − M_Q)⁻¹` is mathlib's `Matrix` inverse; under
  `ρ(M_Q) < 1` the Neumann series converges entrywise and equals it.

## Scope

The identity is stated at subcritical rows only (the value `expectedCharge` is the junk
`0` where the series diverges). Nothing here bounds `ρ(M_Q)` quantitatively or measures visits or
entropy of the law.

## Tags

subcritical, external law, spectral radius, Neumann series, resolvent, expected charge
-/

@[expose] public section

open scoped BigOperators ENNReal Matrix

open MeasureTheory

namespace PricedGrammars

open Matrix PricedGrammars.Skeleton in
/-- **The expected charge of a law is the resolvent applied to the charge per
node**: at subcritical rows `Q`, `Γ̄^B_Q = (I − M_Q)^{-1}·d^B_Q`. -/
theorem CrossAgreement.expectedCharge_eq_inv_one_sub_mulVec {V : Type*} [Fintype V]
    [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun} (hQ : G.IsSubcriticalLaw Q)
    (B : G.ProdFun) : G.expectedCharge B Q = ((1 : Matrix V V ℝ) - G.meanMatrix Q)⁻¹.mulVec
    (G.chargePerNode B Q) :=
  (Matrix.inv_one_sub_mulVec_eq_neumannSolve
    (Matrix.summable_pow_apply_of_spectralRadius_lt_one hQ) _).symm

end PricedGrammars
