/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.ChargeDepthTail
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.ChargedSolveDynamics
import PricedGrammars.Pricing.ChargeDepthTailPerron
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.UnnormalizedSharePricing

/-!
# The charge-depth tail at every safe law and at unnormalised shares

Three restatements of the charge-depth tail bounds of `PricedGrammars.Pricing.ChargeDepthTail` and
`PricedGrammars.Pricing.ChargeDepthTailPerron`, each as one declaration: the discounted mean matrix
at the rate `0` is the mean matrix; every proper, strictly positive, subcritical law has a positive
rate with the bound `e^{−𝔱x}·Γ̄^γ_Q(R)/γ_min`, read through the chart; and the pricing output of the
unnormalised shares `e^{−𝔱γ(p)}·m_p` is proper, strictly positive and subcritical, with the bound at
the from-zero solve of those shares.

## Main results

* `Skeleton.chargeDiscountedMeanMatrix_zero` — `M_0 = M_Q`, for any rows `Q` and any values `γ`.
* `Skeleton.exists_pos_derivationMeasure_hasChargeDepth_le` — on a productive skeleton,
  at a positive charge `γ` and a proper, strictly positive, subcritical law `Q`: some
  `𝔱 > 0` gives `P_Q(a node with at least x of charge above it) ≤ e^{−𝔱x}·Γ̄^γ_Q(R)/γ_min`,
  where `Γ̄^γ_Q` is `Skeleton.expectedCharge γ Q`. It restates
  `Skeleton.PricedGrammar.exists_pos_chargeDepthRow` and
  `Skeleton.PricedGrammar.derivationMeasure_hasChargeDepth_le` at the priced grammar of
  `(γ, chartInv γ Q)` (`ChargedChartBijection.chart_bijection`).
* `Skeleton.derivationMeasure_hasChargeDepth_le_of_unnormalizedShares` — on a productive skeleton,
  at a positive charge `γ`, a share vector `m` and `𝔱 ≥ 0`, with
  `m″_p = e^{−𝔱γ(p)}·m_p` and `Γ = chargedLfp γ m″`: the pricing output at `(γ, m″, Γ)`
  is proper, strictly positive and subcritical, and the bound `e^{−𝔱x}·Γ(R)/min_S Γ(S)` holds.
  It restates `Skeleton.derivationMeasure_hasChargeDepth_le_of_chart` at `y = Γ`, with
  `UnnormalizedSharePricing.isProperLaw_pricingOutput`,
  `UnnormalizedSharePricing.pricingOutput_pos` and
  `UnnormalizedSharePricing.isSubcriticalLaw_pricingOutput`.

## Modeling decisions

* **Laws are read, not formed.** In the safe-law form `Q` is given and read through the chart:
  the shares `chartInv γ Q` price back to `Q`, with fixed point `expectedCharge γ Q`. In the
  unnormalised form the law is the pricing output of the shares `m″`; no row is edited.
* **The rate.** The safe-law form gives a positive rate and does not name it; the unnormalised
  form holds at the given `𝔱 ≥ 0`.
* **Probabilities in `ℝ`**, through `ENNReal.toReal` of `Skeleton.derivationMeasure`.

## Scope

* Finite skeletons only. The safe-law and unnormalised forms assume a productive skeleton
  and a positive charge; the safe-law form also needs at least one production, so that the
  least charge is defined.
* The bounds are upper bounds; the rate is not claimed to be the exact decay rate of the tail.

## Tags

charge, tail bound, chart, unnormalised shares, safe law, mean matrix
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal

open MeasureTheory Matrix

namespace PricedGrammars

namespace Skeleton

/-- **At the rate `0` the discounted mean matrix is the mean matrix**: `M_0 = M_Q`. -/
theorem chargeDiscountedMeanMatrix_zero {V : Type*} [Fintype V] (G : Skeleton V)
    (Q γ : G.ProdFun) : G.chargeDiscountedMeanMatrix Q γ 0 = G.meanMatrix Q := by
  simp [chargeDiscountedMeanMatrix]

/-- **The charge-depth tail at every safe law.** On a productive skeleton, at a positive charge `γ`,
every proper, strictly positive, subcritical law `Q` has a rate `𝔱 > 0` at which a derivation from
`R` has a node with at least `x` of charge above it with probability at most
`e^{−𝔱x}·Γ̄^γ_Q(R)/γ_min`, where `Γ̄^γ_Q = expectedCharge γ Q` and `γ_min` is the least charge. Read
through the chart at `(γ, chartInv γ Q)`. -/
theorem exists_pos_derivationMeasure_hasChargeDepth_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V) [Nonempty ((R : V) × G.Production R)] (hG : G.Productive)
    (γ : G.ProdFun) (hγ : G.IsPositiveCharge γ) (Q : G.ProdFun) (hQ : G.IsProperLaw Q)
    (hQpos : G.IsPositiveLaw Q) (hsub : G.IsSubcriticalLaw Q) :
    ∃ 𝔱 : ℝ, 0 < 𝔱 ∧ ∀ (R : V) (x : ℝ),
      (G.derivationMeasure Q hQ R {τ | τ.HasChargeDepth γ x}).toReal
        ≤ Real.exp (-(𝔱 * x)) * G.expectedCharge γ Q R / G.leastCharge γ := by
  obtain ⟨hm, hchart, hfix⟩ :=
    (ChargedChartBijection.chart_bijection G hG γ hγ).2.1 Q hQ hQpos hsub
  let P : G.PricedGrammar := ⟨γ, G.chartInv γ Q, G.expectedCharge γ Q, hγ, hm, hfix⟩
  have hout : P.output = Q := by
    rw [P.output_eq, ← ChargedLfp.chart_eq_pricingOutput hγ hm.1 hfix]
    exact hchart
  obtain ⟨𝔱, h𝔱, hrow⟩ := P.exists_pos_chargeDepthRow
  refine ⟨𝔱, h𝔱, fun R x => ?_⟩
  have h := P.derivationMeasure_hasChargeDepth_le h𝔱.le hrow R x
  rw [PricedGrammar.derivationMeasure_eq] at h
  revert h
  generalize P.output_isProperLaw = hP
  revert hP
  rw [hout]
  exact fun _ h => h

/-- **The charge-depth tail at unnormalised shares.** On a productive skeleton, at a
positive charge `γ`, a share vector `m` and `𝔱 ≥ 0`, let `m″_p = e^{−𝔱γ(p)}·m_p` and
`Γ = chargedLfp γ m″`. The pricing output at `(γ, m″, Γ)` is proper, strictly positive
and subcritical, and a derivation from `R` has a node with at least `x` of charge above it with
probability at most `e^{−𝔱x}·Γ(R)/min_S Γ(S)`. -/
theorem derivationMeasure_hasChargeDepth_le_of_unnormalizedShares {V : Type*} [Fintype V]
    [DecidableEq V] (G : Skeleton V) (hG : G.Productive) (γ : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (m : G.ProdFun) (hm : G.IsShareVector m) (𝔱 : ℝ) (h𝔱 : 0 ≤ 𝔱) :
    let m'' : G.ProdFun := fun R p => Real.exp (-(𝔱 * γ R p)) * m R p
    let Γ := G.chargedLfp γ m''
    G.IsProperLaw (G.pricingOutput γ m'' Γ) ∧ G.IsPositiveLaw (G.pricingOutput γ m'' Γ) ∧
      G.IsSubcriticalLaw (G.pricingOutput γ m'' Γ) ∧
      ∀ (hQ : G.IsProperLaw (G.pricingOutput γ m'' Γ)) (R : V) (x : ℝ),
        (G.derivationMeasure _ hQ R {τ | τ.HasChargeDepth γ x}).toReal
          ≤ Real.exp (-(𝔱 * x)) * Γ R / ⨅ S, Γ S := by
  intro m'' Γ
  have hm'' : G.IsUnnormalizedShares m'' := fun R p => mul_pos (Real.exp_pos _) (hm.1 R p)
  have hΓ : G.IsNonnegFixedPoint γ m'' Γ :=
    ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm'' hG
  have hsum : ∀ R, ∑ p : G.Production R, m'' R p ≤ (G.n R : ℝ) := fun R => by
    rw [← hm.2 R]
    refine Finset.sum_le_sum fun p _ => ?_
    have he : Real.exp (-(𝔱 * γ R p)) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg h𝔱 (hγ R p).le))
    exact mul_le_of_le_one_left (hm.1 R p).le he
  have hsub := UnnormalizedSharePricing.isSubcriticalLaw_pricingOutput hγ hm'' hsum hΓ
  refine ⟨UnnormalizedSharePricing.isProperLaw_pricingOutput hγ hm'' hΓ,
    UnnormalizedSharePricing.pricingOutput_pos hγ hm'' hΓ, hsub, fun hQ R x => ?_⟩
  exact derivationMeasure_hasChargeDepth_le_of_chart (fun R p => (hγ R p).le) hQ hsub h𝔱 hm
    (UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm'' hΓ) rfl R x

end Skeleton

end PricedGrammars
