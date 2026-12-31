/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Estimation.ShareEstimators
public import PricedGrammars.Pricing.ShareScaleChart
import Mathlib.FieldTheory.AlgebraicClosure
import PricedGrammars.Classical.NonnegMatrix.SubfieldNeumannSolve
import PricedGrammars.Estimation.AnchoredCountSystem

/-!
# The read-off of a subcritical law, and at a share scale, in the field of the data

On a finite skeleton, fix a subfield `K` of `ℝ`. When a charge and a law take their values in `K`,
the expected charge of the law (when it is subcritical) and its read-off into shares lie in `K` at
every rule and production; the same holds for the discounted expected charge and the read-off at a
share scale `𝔰` in `K` above the spectral radius of the mean matrix, and for the shares of a count
vector with values in `K` that conserves flow and is anchored, at a positive charge and with base
shares in `K`. Each is a Neumann solve followed by field operations. With `K` the real algebraic
numbers: an algebraic law and an algebraic charge read off to algebraic shares.

## Main results

* `Skeleton.expectedCharge_mem` — a subcritical law and a charge with values in `K` have an
  expected charge in `K` at every rule.
* `Skeleton.chartInv_mem` — the same data read off (`chartInv`) to shares in `K`.
* `Skeleton.isAlgebraic_expectedCharge_of_isAlgebraic`,
  `Skeleton.isAlgebraic_chartInv_of_isAlgebraic` — at a subcritical law and a charge with values
  algebraic over `ℚ`, the expected charge and the read-off are algebraic over `ℚ`.
* `Skeleton.discountedExpectedCharge_mem` — rows `Q ≥ 0` and a charge with values in `K`, and a
  share scale `𝔰 ∈ K` above the spectral radius of `M_Q`: the discounted expected charge lies in
  `K` at every rule.
* `Skeleton.shareScaleReadOff_mem` — under the same hypotheses the read-off at share scale `𝔰`
  lies in `K` at every production.
* `Skeleton.countSystemShares_mem` — at a positive charge with values in `K`, a count vector with
  values in `K` that conserves flow and is anchored, and base shares in `K`, the shares at counts
  lie in `K`.

## Modeling decisions

* **A subfield of `ℝ`** is Mathlib's `Subfield ℝ`. Rational data is the case
  `K = (algebraMap ℚ ℝ).fieldRange`: `Skeleton.exists_ratCast_eq_expectedCharge`, the rationality
  clause of `Skeleton.chartInv_rational_of_rational_law` and `Skeleton.countSystemShares_rational`
  are the rational cases of `Skeleton.expectedCharge_mem`, `Skeleton.chartInv_mem` and
  `Skeleton.countSystemShares_mem`. The real algebraic numbers are
  `(algebraicClosure ℚ ℝ).toSubfield`.
* **The objects** are the library's: `G.expectedCharge γ Q` (the Neumann solve of the expected
  charge system), `G.chartInv γ Q` (the read-off), `G.discountedExpectedCharge γ Q 𝔰` and
  `G.shareScaleReadOff γ 𝔰 Q` (the chart at a share scale), `G.countSystemShares γ m0 N`.
* **No sign or properness hypotheses** are asked where the statement does not use them: the
  expected-charge and read-off statements need only subcriticality, the share-scale statements
  nonnegative rows and `ρ(M_Q) < 𝔰`.

## Scope

* Membership in a field only: nothing here says how the values are computed or how large their
  descriptions are.
* The pricing of a share vector into a law (the solved charge) is not treated here: it solves a
  polynomial, not a linear, system.
* The statements at a share scale ask `ρ(M_Q) < 𝔰`; at or below the spectral radius nothing is
  claimed here.

## Tags

read-off, expected charge, share scale, subfield, algebraic number, count vector
-/

@[expose] public section

open Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The expected charge lies in the field of the data.** A subcritical law and a charge with
values in a subfield `K` of `ℝ` have an expected charge `Γ̄^γ_Q(R)` in `K` at every rule. -/
theorem expectedCharge_mem (K : Subfield ℝ) {γ Q : G.ProdFun}
    (hγK : ∀ R (p : G.Production R), γ R p ∈ K) (hQK : ∀ R (p : G.Production R), Q R p ∈ K)
    (hQ : G.IsSubcriticalLaw Q) (R : V) : G.expectedCharge γ Q R ∈ K := by
  refine Matrix.neumannSolve_mem K hQ (fun S T ↦ ?_) (fun S ↦ ?_) R
  · simp only [meanMatrix, Matrix.of_apply]
    exact sum_mem fun p _ ↦ mul_mem (hQK S p) (natCast_mem K _)
  · rw [chargePerNode_apply]
    exact sum_mem fun p _ ↦ mul_mem (hQK S p) (hγK S p)

/-- **The read-off lies in the field of the data.** A subcritical law and a charge with values in
a subfield `K` of `ℝ` read off (`chartInv`) to shares with values in `K`. -/
theorem chartInv_mem (K : Subfield ℝ) {γ Q : G.ProdFun}
    (hγK : ∀ R (p : G.Production R), γ R p ∈ K) (hQK : ∀ R (p : G.Production R), Q R p ∈ K)
    (hQ : G.IsSubcriticalLaw Q) (R : V) (p : G.Production R) : G.chartInv γ Q R p ∈ K := by
  have hE := expectedCharge_mem K hγK hQK hQ
  rw [chartInv_apply, prodChargeAtExpected_apply]
  exact div_mem (mul_mem (mul_mem (natCast_mem K _) (hQK R p))
    (add_mem (hγK R p) (sum_mem fun S _ ↦ mul_mem (natCast_mem K _) (hE S)))) (hE R)

/-- **An algebraic safe law has an algebraic expected charge.** At a subcritical law and a charge
whose values are algebraic over `ℚ`, the expected charge is algebraic over `ℚ` at every rule. -/
theorem isAlgebraic_expectedCharge_of_isAlgebraic {γ Q : G.ProdFun}
    (hγ : ∀ R (p : G.Production R), IsAlgebraic ℚ (γ R p))
    (hQa : ∀ R (p : G.Production R), IsAlgebraic ℚ (Q R p)) (hQ : G.IsSubcriticalLaw Q)
    (R : V) : IsAlgebraic ℚ (G.expectedCharge γ Q R) :=
  mem_algebraicClosure_iff.1 (expectedCharge_mem (algebraicClosure ℚ ℝ).toSubfield
    (fun R p ↦ mem_algebraicClosure_iff.2 (hγ R p))
    (fun R p ↦ mem_algebraicClosure_iff.2 (hQa R p)) hQ R)

/-- **Algebraic law in, algebraic shares out.** At a subcritical law and a charge whose values are
algebraic over `ℚ`, the read-off shares are algebraic over `ℚ`. -/
theorem isAlgebraic_chartInv_of_isAlgebraic {γ Q : G.ProdFun}
    (hγ : ∀ R (p : G.Production R), IsAlgebraic ℚ (γ R p))
    (hQa : ∀ R (p : G.Production R), IsAlgebraic ℚ (Q R p)) (hQ : G.IsSubcriticalLaw Q)
    (R : V) (p : G.Production R) : IsAlgebraic ℚ (G.chartInv γ Q R p) :=
  mem_algebraicClosure_iff.1 (chartInv_mem (algebraicClosure ℚ ℝ).toSubfield
    (fun R p ↦ mem_algebraicClosure_iff.2 (hγ R p))
    (fun R p ↦ mem_algebraicClosure_iff.2 (hQa R p)) hQ R p)

/-- **The discounted expected charge lies in the field of the data.** For rows `Q ≥ 0` and a
charge with values in a subfield `K` of `ℝ`, and a share scale `𝔰 ∈ K` above the spectral radius
of the mean matrix, the discounted expected charge `Γ̄^{γ,𝔰}_Q(R)` lies in `K` at every rule. -/
theorem discountedExpectedCharge_mem (K : Subfield ℝ) {γ Q : G.ProdFun}
    (hQ0 : ∀ R (p : G.Production R), 0 ≤ Q R p) (hγK : ∀ R (p : G.Production R), γ R p ∈ K)
    (hQK : ∀ R (p : G.Production R), Q R p ∈ K) {s : ℝ} (hsK : s ∈ K)
    (hs : (G.meanMatrix Q).realRadius < s) (R : V) :
    G.discountedExpectedCharge γ Q s R ∈ K := by
  simp only [discountedExpectedCharge, Pi.smul_apply, smul_eq_mul]
  refine mul_mem (inv_mem hsK) (Matrix.neumannSolve_mem K
    (spectralRadius_inv_smul_meanMatrix_lt_one hQ0 hs) (fun S T ↦ ?_) (fun S ↦ ?_) R)
  · simp only [Matrix.smul_apply, meanMatrix, Matrix.of_apply, smul_eq_mul]
    exact mul_mem (inv_mem hsK) (sum_mem fun p _ ↦ mul_mem (hQK S p) (natCast_mem K _))
  · rw [chargePerNode_apply]
    exact sum_mem fun p _ ↦ mul_mem (hQK S p) (hγK S p)

/-- **The chart at a share scale reads a law off in the field of the data.** For rows `Q ≥ 0` and
a charge with values in a subfield `K` of `ℝ`, and a share scale `𝔰 ∈ K` above the spectral
radius of the mean matrix, the read-off at share scale `𝔰` lies in `K` at every production. -/
theorem shareScaleReadOff_mem (K : Subfield ℝ) {γ Q : G.ProdFun}
    (hQ0 : ∀ R (p : G.Production R), 0 ≤ Q R p) (hγK : ∀ R (p : G.Production R), γ R p ∈ K)
    (hQK : ∀ R (p : G.Production R), Q R p ∈ K) {s : ℝ} (hsK : s ∈ K)
    (hs : (G.meanMatrix Q).realRadius < s) (R : V) (p : G.Production R) :
    G.shareScaleReadOff γ s Q R p ∈ K := by
  have hE := discountedExpectedCharge_mem K hQ0 hγK hQK hsK hs
  rw [shareScaleReadOff_apply, prodChargeAtDiscounted_apply]
  exact div_mem (mul_mem (mul_mem (natCast_mem K _) (hQK R p))
    (add_mem (hγK R p) (sum_mem fun S _ ↦ mul_mem (natCast_mem K _) (hE S))))
    (mul_mem hsK (hE R))

/-- **The shares of a count vector lie in the field of the data.** At a positive charge with values
in a subfield `K` of `ℝ`, a count vector `N` with values in `K` that conserves flow with some root
mass and is anchored there has shares at counts (`countSystemShares`) with values in `K`, when the
base shares `m0`, which are used at the rules without mass, lie in `K`. -/
theorem countSystemShares_mem (K : Subfield ℝ) {γ m0 N : G.ProdFun} {a : V → ℝ}
    (hγ : G.IsPositiveCharge γ) (hγK : ∀ R (p : G.Production R), γ R p ∈ K)
    (hm0K : ∀ R (p : G.Production R), m0 R p ∈ K) (hNK : ∀ R (p : G.Production R), N R p ∈ K)
    (hflow : G.ConservesFlow N a) (hanch : G.IsAnchored N a) (R : V) (p : G.Production R) :
    G.countSystemShares γ m0 N R p ∈ K := by
  have hrad := (G.countSystem_of_anchored γ hγ N a hflow hanch).1
  have hmass : ∀ R, G.ruleMass N R ∈ K := fun R ↦ sum_mem fun p _ ↦ hNK R p
  have hx : ∀ S, G.countSystemSolution γ N S ∈ K := by
    refine Matrix.neumannSolve_mem K hrad (fun R T ↦ ?_) (fun R ↦ ?_)
    · rw [countMatrix_apply]
      exact div_mem (sum_mem fun p _ ↦ mul_mem (hNK R p) (natCast_mem K _)) (hmass R)
    · rw [countCharge_apply]
      exact div_mem (sum_mem fun p _ ↦ mul_mem (hNK R p) (hγK R p)) (hmass R)
  have hpc : ∀ R (p : G.Production R),
      G.prodChargeFun γ (G.countSystemSolution γ N) R p ∈ K := fun R p ↦ by
    rw [prodChargeFun_apply]
    exact add_mem (hγK R p) (sum_mem fun S _ ↦ mul_mem (natCast_mem K _) (hx S))
  rw [countSystemShares_eq]
  by_cases hR : 0 < G.ruleMass N R
  · rw [shareAtCounts_of_pos _ _ _ _ _ hR, rowShareAt_apply]
    exact div_mem (mul_mem (mul_mem (natCast_mem K _) (hNK R p)) (hpc R p))
      (sum_mem fun p' _ ↦ mul_mem (hNK R p') (hpc R p'))
  · rw [shareAtCounts_of_not_pos _ _ _ _ _ hR]
    exact hm0K R p

end Skeleton

end PricedGrammars
