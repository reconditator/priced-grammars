/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Estimation.ChargeInference
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.ExpectedChargeSupersolutions

/-!
# The charges at which a law is the equal-share pricing

Let `Q` be a proper, strictly positive, subcritical law on a skeleton. For a state
`Γ̄`, the candidate charge
`γ^cand_{Γ̄}(p) = Γ̄(R)/(n_R·Q(p|R)) − Σ_S c_p(S)·Γ̄(S)` is the charge whose production charges
at `Γ̄` are `Γ̄(R)/(n_R·Q(p|R))`. This file proves that the positive charges
pricing `Q` at the equal shares are exactly the candidate charges of the inference region
`{Γ̄ > 0 : γ^cand_{Γ̄} > 0}`, that at such a charge the from-zero solve and the expected
charge under `Q` are both `Γ̄`, and that `Γ̄ ↦ γ^cand_{Γ̄}` is one-to-one.

## Main results

* `Skeleton.expectedCharge_candidateCharge` — for EVERY vector `Γ̄`, the expected
  `γ^cand_{Γ̄}`-charge under `Q` is `Γ̄` itself (the row identity
  `Σ_p Q(p|R)·γ^cand_{Γ̄}(p) = Γ̄(R) − (M_Q·Γ̄)(R)`
  and uniqueness of the affine solution at a subcritical law).
* `Skeleton.candidateCharge_injective` — `Γ̄ ↦ γ^cand_{Γ̄}` is injective on all of `ℝ^V`.
* `Skeleton.isNonnegFixedPoint_candidateCharge`,
  `Skeleton.chargedLfp_candidateCharge`, `Skeleton.chart_candidateCharge` — on
  the inference region, `Γ̄` is the fixed point at
  `(γ^cand_{Γ̄}, 𝟙)`, the from-zero solve there, and the equal-share chart at `γ^cand_{Γ̄}` is
  `Q`.
* `Skeleton.candidateCharge_expectedCharge_of_chart_eq` — conversely, a positive charge
  `γ` with `χ_γ(𝟙) = Q` is the candidate charge of the expected `γ`-charge under `Q`.
* `Skeleton.chart_equalShares_eq_iff`, `Skeleton.inferredCharges_eq` — the inferred
  charges are exactly the positive charges at which `Q` is the equal-share pricing.

## Modeling decisions

* **Inference reads the law.** `Q` is any proper, strictly positive, subcritical row assignment:
  an external law or any pricing output. Nothing is priced, installed or edited; the statements
  compare the chart at a candidate charge with the law that was read.
* **Every vector.** The identity `Γ̄^{γ^cand_{Γ̄}}_Q = Γ̄` and injectivity hold on all of `ℝ^V`;
  positivity enters only through the inference region.

## Scope

The characterisation of the charges at which one law is the equal-share pricing, at a skeleton and a
proper, strictly positive, subcritical law. The shape of the inference region (open convex cone,
dimension) and the criterion for its emptiness are elsewhere.

## Tags

charge inference, equal shares, chart, inverse problem, expected charge, cone
-/

@[expose] public section

open scoped BigOperators

open Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **`E` is a fixed point at the candidate charge and the equal shares.** At a proper, strictly
positive `Q` and `E` in the inference region: `E` is a fixed point of `Φ_{γ^cand_E,𝟙}` and the
pricing output at `(γ^cand_E, 𝟙, E)` is `Q`. -/
theorem isNonnegFixedPoint_candidateCharge {Q : G.ProdFun}
    (hQp : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q) {E : V → ℝ}
    (hE : E ∈ G.inferenceRegion Q) :
    G.IsNonnegFixedPoint (G.candidateCharge Q E) G.equalShares E ∧
      G.pricingOutput (G.candidateCharge Q E) G.equalShares E = Q := by
  have hnQ : ∀ R (p : G.Production R), 0 < (G.n R : ℝ) * Q R p := fun R p =>
    mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (G.n_ne_zero R))) (hQpos R p)
  have hw : ∀ R (p : G.Production R),
      G.prodCharge (G.candidateCharge Q E) E p = E R / ((G.n R : ℝ) * Q R p) :=
    fun R p => G.prodChargeFun_candidateCharge Q E R p
  refine ChargedChartBijection.isNonnegFixedPoint_of_mul_prodCharge_eq hE.1
    (fun R p => ?_) (fun R => hQp.2 R) (fun R p => ?_)
  · rw [hw]
    exact div_pos (hE.1 R) (hnQ R p)
  · rw [hw, mul_div_cancel₀ _ (hnQ R p).ne']
    exact (one_mul _).symm

/-- **The from-zero solve at the candidate charge and the equal shares is `E`**, for `E` in the
inference region of a proper, strictly positive `Q` on a skeleton. -/
theorem chargedLfp_candidateCharge {Q : G.ProdFun} (hQp :
    G.IsProperLaw Q)
    (hQpos : G.IsPositiveLaw Q) {E : V → ℝ} (hE : E ∈ G.inferenceRegion Q) :
    G.chargedLfp (G.candidateCharge Q E) G.equalShares = E :=
  ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint
      hE.2 isShareVector_equalShares.1
    (isNonnegFixedPoint_candidateCharge hQp hQpos hE).1

/-- **The equal-share chart at a candidate charge is the law**: `χ_{γ^cand_E}(𝟙) = Q` for `E` in the
inference region of a proper, strictly positive `Q` on a skeleton. -/
theorem chart_candidateCharge {Q : G.ProdFun} (hQp : G.IsProperLaw Q)
    (hQpos : G.IsPositiveLaw Q) {E : V → ℝ} (hE : E ∈ G.inferenceRegion Q) :
    G.chart (G.candidateCharge Q E) G.equalShares = Q := by
  rw [chart_eq, chargedLfp_candidateCharge hQp hQpos hE]
  exact (isNonnegFixedPoint_candidateCharge hQp hQpos hE).2

variable [DecidableEq V]

/-- **The expected candidate charge is the vector itself.** At a strictly positive
subcritical `Q`, for every vector `E`,
`Γ̄^{γ^cand_E}_Q = Σ_k M_Q^k d^{γ^cand_E}_Q = E`. -/
theorem expectedCharge_candidateCharge {Q : G.ProdFun} (hQpos :
    G.IsPositiveLaw Q)
    (hQsub : G.IsSubcriticalLaw Q) (E : V
        → ℝ) : G.expectedCharge (G.candidateCharge Q E) Q = E := by
  refine ((G.affine_iff_eq_expectedCharge hQsub E).1 fun R => ?_).symm
  rw [chargePerNode_apply, G.sum_mul_candidateCharge E fun p => (hQpos R p).ne']
  exact (sub_add_cancel _ _).symm

/-- **`E ↦ γ^cand_E` is injective on all of `ℝ^V`** at a strictly positive subcritical law on a
skeleton: `E` is read back as the expected `γ^cand_E`-charge. -/
theorem candidateCharge_injective {Q : G.ProdFun} (hQpos : G.IsPositiveLaw Q)
    (hQsub : G.IsSubcriticalLaw Q) : Function.Injective (G.candidateCharge Q) := fun E F h => by
  rw [← expectedCharge_candidateCharge hQpos hQsub E, h,
    expectedCharge_candidateCharge hQpos hQsub F]

/-- **A charge pricing the law at equal shares is the candidate charge of the law's expected
charge.** On a skeleton, at a positive charge `γ` and a proper, strictly
positive, subcritical `Q` with `χ_γ(𝟙) = Q`: `γ = γ^cand_E` for `E = Γ̄^γ_Q`. -/
theorem candidateCharge_expectedCharge_of_chart_eq {γ Q : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hQp : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q)
    (hQsub : G.IsSubcriticalLaw Q) (hchart : G.chart γ G.equalShares = Q) :
    G.candidateCharge Q (G.expectedCharge γ Q) = γ := by
  have hinv : G.chartInv γ Q = G.equalShares :=
    (ImportedLaw.chartInv_eq_equalShares_iff hγ hQp hQpos hQsub).2 hchart
  funext R p
  have hE := ChargedChartBijection.expectedCharge_pos hγ hQp hQsub R
  have hnQ : 0 < (G.n R : ℝ) * Q R p :=
    mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (G.n_ne_zero R))) (hQpos R p)
  have hid := mul_prodChargeAtExpected_eq (G := G) hE.ne' p
  rw [hinv] at hid
  have hone : G.equalShares R p = 1 := rfl
  rw [hone, one_mul] at hid
  rw [candidateCharge_apply, ← hid, mul_div_cancel_left₀ _ hnQ.ne', prodChargeAtExpected_apply]
  exact add_sub_cancel_right _ _

/-- **The charges pricing a law at equal shares are the candidate charges of the inference
region.** On a skeleton, at a proper, strictly positive, subcritical `Q` and a
positive charge `γ`: `χ_γ(𝟙) = Q` iff `γ = γ^cand_E` for some `E` in the inference region. -/
theorem chart_equalShares_eq_iff {Q : G.ProdFun} (hQp : G.IsProperLaw Q)
    (hQpos : G.IsPositiveLaw Q) (hQsub : G.IsSubcriticalLaw Q) {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) :
    G.chart γ G.equalShares = Q ↔ ∃ E ∈ G.inferenceRegion Q, G.candidateCharge Q E = γ := by
  constructor
  · intro hchart
    have hγE := candidateCharge_expectedCharge_of_chart_eq hγ hQp hQpos hQsub hchart
    refine ⟨G.expectedCharge γ Q,
        ⟨ChargedChartBijection.expectedCharge_pos hγ hQp hQsub,
      fun R p => ?_⟩, hγE⟩
    rw [hγE]
    exact hγ R p
  · rintro ⟨E, hE, rfl⟩
    exact chart_candidateCharge hQp hQpos hE

/-- **The inferred charges are the positive charges at which the law is the equal-share pricing**:
at a proper, strictly positive, subcritical `Q`, `𝒢(Q)` is the set of positive charges `γ` with
`χ_γ(𝟙) = Q`, `𝟙` the equal shares. -/
theorem inferredCharges_eq {Q : G.ProdFun} (hQp : G.IsProperLaw Q)
    (hQpos : G.IsPositiveLaw Q) (hQsub : G.IsSubcriticalLaw Q) :
    G.inferredCharges Q = {γ | G.IsPositiveCharge γ ∧ G.chart γ G.equalShares = Q} := by
  ext γ
  constructor
  · rintro ⟨E, hE, rfl⟩
    exact ⟨G.isPositiveCharge_candidateCharge hE, chart_candidateCharge hQp hQpos hE⟩
  · rintro ⟨hγ, hchart⟩
    exact (chart_equalShares_eq_iff hQp hQpos hQsub hγ).1 hchart

end Skeleton

end PricedGrammars
