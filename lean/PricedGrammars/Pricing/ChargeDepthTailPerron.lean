/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.ChargeDepthTail
import PricedGrammars.Classical.NonnegMatrix.Perron

/-!
# The charge-depth tail at a Perron vector and through the chart

Two sources of a positive supersolution of the mean matrix discounted by the charge,
`M_θ(R, S) = Σ_p Q(p|R)·e^{θγ(p)}·c_p(S)` (`Skeleton.chargeDiscountedMeanMatrix`), each giving the
bound `e^{−θx}·v(R)/min_S v(S)` on the probability that a derivation from `R` has a node with at
least `x` of charge above it (`Skeleton.derivationMeasure_hasChargeDepth_le`): the Perron vector of
an irreducible `M_θ` of real spectral radius at most one, and the positive vector at which the
rows are the pricing output of the shares `e^{−θγ(p)}·m_p`.

## Main results

* `Skeleton.derivationMeasure_hasChargeDepth_le_of_perron` — for proper subcritical rows `Q`, any
  charge and `θ ≥ 0` with `M_θ` irreducible and `ρ(M_θ) ≤ 1`: a positive eigenvector `v` of `M_θ`
  for `ρ(M_θ)`, and the bound `e^{−θx}·v(R)/min_S v(S)`.
* `Skeleton.derivationMeasure_hasChargeDepth_le_of_chart` — for proper subcritical rows `Q` that are
  the pricing output, at a nonnegative function `γ` in place of the charge, of the unnormalised
  shares `e^{−θγ(p)}·m_p` (`m` a share vector) at a positive vector `y`, and `θ ≥ 0`: the bound
  `e^{−θx}·y(R)/min_S y(S)`.

## Modeling decisions

* **The radius is the real spectral radius** `Matrix.realRadius`, read through the
  complexification.
* **The chart form reads `Q`.** `Q` is given, and the hypothesis says it equals the pricing
  output `Skeleton.pricingOutput γ (e^{−θγ}·m) y`; nothing is installed. The vector `y` need not
  be a fixed point of the charged operator: the supersolution inequality `M_θ y ≤ y` uses only
  the form of the output and `Σ_p m_p = n_R`.

## Scope

* Neither the existence of a rate `θ` with `ρ(M_θ) = 1` nor the attainment of the rate by the
  tail is claimed; the bounds are upper bounds.
* The Perron form assumes `M_θ` irreducible. The converse of the chart form (that the chart reaches
  `Q` whenever `ρ(M_θ) < 1`) is not proved here.
* The chart form assumes a nonnegative function `γ` in place of the charge. Finite skeletons only.

## Tags

charge, tail bound, Perron vector, chart, supersolution, mean matrix
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal

open MeasureTheory Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The Perron form**: for proper subcritical rows `Q`, any charge `γ` and `θ ≥ 0` at which the
discounted mean matrix `M_θ` is irreducible with real spectral radius at most one, there is a
positive eigenvector `v` of `M_θ` for its radius, and the probability of a node with at least
`x` of charge above it is at most `e^{−θx}·v(R)/min_S v(S)`. -/
theorem derivationMeasure_hasChargeDepth_le_of_perron {Q γ : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) {θ : ℝ} (hθ : 0 ≤ θ)
    (hirr : (G.chargeDiscountedMeanMatrix Q γ θ).IsIrreducible)
    (hρ : realRadius (G.chargeDiscountedMeanMatrix Q γ θ) ≤ 1) :
    ∃ v : V → ℝ, (∀ R, 0 < v R) ∧
      G.chargeDiscountedMeanMatrix Q γ θ *ᵥ v =
        realRadius (G.chargeDiscountedMeanMatrix Q γ θ) • v ∧
      ∀ (R : V) (x : ℝ), (G.derivationMeasure Q hQ R {τ | τ.HasChargeDepth γ x}).toReal
        ≤ Real.exp (-(θ * x)) * v R / ⨅ S, v S := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨0, isEmptyElim, funext isEmptyElim, isEmptyElim⟩
  obtain ⟨z, r, hz, hr, heig, hspec⟩ := exists_perron hirr
  have hrr : realRadius (G.chargeDiscountedMeanMatrix Q γ θ) = r := by
    rw [realRadius, hspec, ENNReal.toReal_ofReal hr.le]
  refine ⟨z, hz, ?_, fun R x => derivationMeasure_hasChargeDepth_le hQ hsub hθ hz (fun S => ?_) R x⟩
  · ext S
    rw [hrr, heig, Pi.smul_apply, smul_eq_mul]
  · rw [heig]
    rw [hrr] at hρ
    exact mul_le_of_le_one_left (hz S).le hρ

/-- **The chart form**: if the rows `Q` are the pricing output, at a nonnegative function `γ` in
place of the charge, of the unnormalised shares `e^{−θγ(p)}·m_p` (`m` a share vector) at a positive
vector `y`, then for `θ ≥ 0` the probability of a node with at least `x` of charge above it is at
most `e^{−θx}·y(R)/min_S y(S)`. Here `Q` is proper and subcritical. -/
theorem derivationMeasure_hasChargeDepth_le_of_chart {γ Q : G.ProdFun}
    (hγ : ∀ R p, 0 ≤ γ R p) (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) {θ : ℝ}
    (hθ : 0 ≤ θ) {m : G.ProdFun} (hm : G.IsShareVector m) {y : V → ℝ} (hy : ∀ R, 0 < y R)
    (hchart : G.pricingOutput γ (fun R p => Real.exp (-(θ * γ R p)) * m R p) y = Q)
    (R : V) (x : ℝ) :
    (G.derivationMeasure Q hQ R {τ | τ.HasChargeDepth γ x}).toReal
      ≤ Real.exp (-(θ * x)) * y R / ⨅ S, y S := by
  refine derivationMeasure_hasChargeDepth_le hQ hsub hθ hy (fun S => ?_) R x
  rw [chargeDiscountedMeanMatrix_mulVec]
  have hn : (0 : ℝ) < G.n S := Nat.cast_pos.2 Fintype.card_pos
  have hterm : ∀ p : G.Production S, Q S p * Real.exp (θ * γ S p) *
      ∑ T, (G.mult S p T : ℝ) * y T ≤ m S p * y S / (G.n S : ℝ) := by
    intro p
    have hyp : 0 ≤ ∑ T, (G.mult S p T : ℝ) * y T :=
      Finset.sum_nonneg fun T _ => mul_nonneg (Nat.cast_nonneg _) (hy T).le
    have hle : ∑ T, (G.mult S p T : ℝ) * y T ≤ G.prodCharge γ y p :=
      le_add_of_nonneg_left (hγ S p)
    rw [← hchart, pricingOutput_apply]
    rcases (hyp.trans hle).eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero, div_zero, zero_mul, zero_mul]
      exact div_nonneg (mul_nonneg (hm.1 S p).le (hy S).le) hn.le
    · calc _ ≤ Real.exp (-(θ * γ S p)) * m S p * y S / ((G.n S : ℝ) * G.prodCharge γ y p) *
            Real.exp (θ * γ S p) * G.prodCharge γ y p := by
            gcongr
            exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
              (hm.1 S p).le) (hy S).le) (mul_nonneg hn.le hpos.le)) (Real.exp_pos _).le
        _ = m S p * y S / (G.n S : ℝ) := by
            rw [show Real.exp (-(θ * γ S p)) = (Real.exp (θ * γ S p))⁻¹ from Real.exp_neg _]
            field_simp
  calc _ ≤ ∑ p : G.Production S, m S p * y S / (G.n S : ℝ) :=
        Finset.sum_le_sum fun p _ => hterm p
    _ = y S := by
      rw [← Finset.sum_div, ← Finset.sum_mul, hm.2 S]
      field_simp

end Skeleton

end PricedGrammars
