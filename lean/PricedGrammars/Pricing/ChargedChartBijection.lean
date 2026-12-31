/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.PricingOutput
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.ChargedSolveDynamics
import PricedGrammars.Classical.NonnegMatrix.AffineCertificate
import PricedGrammars.Pricing.ChargeRescale
import PricedGrammars.Pricing.UnnormalizedSharePricing

/-!
# The chart at a positive charge is a bijection onto the subcritical positive laws

At a positive charge `γ` the chart `χ_γ : m ↦ P_{γ,m}` sends shares to the pricing output at the
from-zero solve. On a productive skeleton this file proves that `χ_γ` is a bijection from share
vectors onto the proper, strictly positive, subcritical assignments — it reads off a law `Q` the
shares `n_R·Q(p|R)·Γ̄^γ_Q(p)/Γ̄^γ_Q(R)` (`Skeleton.chartInv`) — and that the accumulated charge
`Γ̄^γ_Q` read off the law is the fixed point at the recovered shares. Consequences: every positive
charge covers the same region; the change of chart has the closed form
`m_p·(Γ̄'(p)/Γ̄(p))·(Γ̄(R)/Γ̄'(R))`, unprimed at the first charge and primed at the second; and the
charges at which a fixed law is the equal-share pricing are closed under positive combinations.

## Main results

* `ChargedChartBijection.isNonnegFixedPoint_of_mul_prodCharge_eq` — a positive state `x` with
  positive production charges that satisfy the share identity `n_R·Q(p|R)·γ_x(p) = m_p·x(R)` against
  a normalised `Q` is a fixed point at `(γ, m)`, with output `Q`.
* `ChargedChartBijection.expectedCharge_pos`, `ChargedChartBijection.sum_mul_prodChargeAtExpected` —
  at a positive charge and a proper, subcritical `Q` the expected charge `Γ̄^γ_Q` of the law is
  positive and is the `Q`-average of its expected charges `Γ̄^γ_Q(p)` through the productions.
* `ChargedChartBijection.isShareVector_chartInv`,
  `ChargedChartBijection.isNonnegFixedPoint_chartInv_expectedCharge`,
  `ChargedChartBijection.chart_chartInv` — at a positive charge and a proper, strictly positive,
  subcritical `Q`, the shares the chart reads off form a share vector, `Γ̄^γ_Q` is the fixed point
  there, and pricing them returns `Q`.
* `ChargedChartBijection.chartInv_chart`, `ChargedChartBijection.bijOn_chart`,
  `ChargedChartBijection.image_chart` — reading off undoes pricing on share vectors, and the
  bijection.
* `ChargedChartBijection.chart_bijection` — the bundled statement.
* `ChargedChartBijection.rechartShares_apply` — the closed form of the change of chart.
* `ChargedChartBijection.chart_equalShares_add_smul` — the cone of charges pricing a law at equal
  shares.
* `ChargedChartBijection.chart_change` — the bundled statement of the change-of-chart facts.
* `ImportedLaw.productive_of_importable` — a proper, strictly positive, subcritical law forces the
  skeleton to derive.
* `ImportedLaw.eq_chartInv_of_chart_eq` — on a productive skeleton, at a positive charge, the read
  shares are the only share vector pricing to the law.
* `ImportedLaw.chartInv_eq_equalShares_iff` — the read shares are the equal shares exactly when
  the law is the equal-share pricing at the charge.
* `ImportedLaw.chartInv_eq_chartInv_mul` — the change of charge, read on the law itself.
* `Skeleton.exists_pricedGrammar_charge_output` — on a productive skeleton, a
  proper, strictly positive, subcritical law is the output of a priced grammar at every positive
  charge.
* `CrossAgreement.chargedLfp_chartInv` — under the same hypotheses, the from-zero
  solve at the read shares is the expected charge `Γ̄^γ_Q`.
* `Skeleton.existsUnique_chart_eq_of_isSubcriticalLaw` — under the same hypotheses, exactly
  one share vector prices to the law.
* `ImportedLaw.eq_chartInv_of_chart_eq_of_importable`,
  `ImportedLaw.eq_chartInv_unitCharge_of_chart_eq` — the uniqueness of the chart preimage.

## Modeling decisions

* **Hypotheses as used.** The share-identity lemma and the closed form of the change of chart
  need no productivity; the bijection and the cone of charges need a productive skeleton
  (existence of the fixed point, and positivity of the law's charge vector `d^γ_Q`). The
  bundled statements keep the premises of their clauses even where a proof does not read them.
* **The chart is read at any fixed point.** Every identification of `χ_γ(m)` goes through
  `ChargedLfp.chart_eq_pricingOutput`, so no clause depends on how the from-zero
  solve is computed.

## Scope

Nothing here treats closed faces (shares vanishing somewhere), laws with a zero entry,
or a nonpositive charge. Probabilities appear only as outputs of the pricing and as external
laws read by the chart; no law is formed from another law.
-/

@[expose] public section

open Matrix
open scoped BigOperators

namespace PricedGrammars

namespace ChargedChartBijection

open Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### The share identity -/

/-- **The share identity makes a pricing.** On a skeleton, let `Γ > 0`, let the
production charges `γ_Γ(p) = γ_p + Σ_S c_p(S)·Γ(S)` be positive, let `Q` sum to one at every rule,
and let `n_R·Q(p|R)·γ_Γ(p) = m_p·Γ(R)` at every production. Then `Γ` is a fixed point of `Φ_{γ,m}`
and the pricing output at `(γ, m, Γ)` is `Q`. -/
theorem isNonnegFixedPoint_of_mul_prodCharge_eq {γ m Q :
    G.ProdFun} {Γ : V → ℝ}
    (hΓ : ∀ R, 0 < Γ R) (hw : ∀ R (p : G.Production R), 0 < G.prodCharge γ Γ p)
    (hQ : ∀ R, ∑ p : G.Production R, Q R p = 1)
    (hid : ∀ R (p : G.Production R), (G.n R : ℝ) * Q R p * G.prodCharge γ Γ p = m R p * Γ R) :
    G.IsNonnegFixedPoint γ m Γ ∧ G.pricingOutput γ m Γ = Q := by
  have hn : ∀ R, (G.n R : ℝ) ≠ 0 := fun R => Nat.cast_ne_zero.2 (G.n_ne_zero R)
  refine ⟨⟨fun R => (hΓ R).le, fun R => ?_⟩, ?_⟩
  · have hterm : ∀ p : G.Production R, m R p * (G.prodCharge γ Γ p)⁻¹ = (G.n R : ℝ) * Q R p / Γ R :=
      fun p => by
        have h := hid R p
        have hwp := (hw R p).ne'
        have hΓR := (hΓ R).ne'
        field_simp
        linarith
    have hsum : ∑ p : G.Production R, m R p * (G.prodCharge γ Γ p)⁻¹ = (G.n R : ℝ) / Γ R := by
      rw [Finset.sum_congr rfl fun p _ => hterm p, ← Finset.sum_div, ← Finset.mul_sum, hQ R,
        mul_one]
    rw [chargedPhiAtShares_apply, hsum]
    field_simp [hn R, (hΓ R).ne']
  · funext R p
    rw [pricingOutput_apply, ← hid R p]
    field_simp [hn R, (hw R p).ne']

/-! ### A proper subcritical law read by the chart -/

section ExpectedCharge

variable [DecidableEq V]

/-- At a subcritical `Q` the expected charge solves `Γ̄^γ_Q = d + M·Γ̄^γ_Q`, with `d` the charge per
node of `Q` and `M` its mean matrix. -/
theorem expectedCharge_eq_affine {Q : G.ProdFun} (hsub : G.IsSubcriticalLaw Q) (γ : G.ProdFun) :
    G.expectedCharge γ Q = G.chargePerNode γ Q + G.meanMatrix Q *ᵥ G.expectedCharge γ Q :=
  Matrix.neumannSolve_affine hsub _

/-- At a positive charge and a nonnegative `Q` the expected charge is nonnegative. -/
theorem expectedCharge_nonneg {γ Q : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hQ : ∀ R (p : G.Production R), 0 ≤ Q R p) (R : V) : 0 ≤ G.expectedCharge γ Q R :=
  Matrix.neumannSolve_nonneg (G.meanMatrix_nonneg hQ)
    (fun S => Finset.sum_nonneg fun p _ => mul_nonneg (hQ S p) (hγ S p).le) R

/-- **The law's expected charge is positive** on a skeleton, at a positive
charge and a proper subcritical `Q`. -/
theorem expectedCharge_pos {γ Q : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) (R : V) : 0
        < G.expectedCharge γ Q R := by
  have h := congrFun (expectedCharge_eq_affine hsub γ) R
  have hd := G.chargePerNode_pos hγ hQ R
  have hM : 0 ≤ (G.meanMatrix Q *ᵥ G.expectedCharge γ Q) R :=
    Matrix.mulVec_nonneg (G.meanMatrix_nonneg hQ.1) (expectedCharge_nonneg hγ hQ.1) R
  rw [h, Pi.add_apply]
  linarith

/-- **The law's expected charge is the average of the production charges
at it over the productions**: at a subcritical `Q`, `Σ_p Q(p|R)·Γ̄^γ_Q(p) = Γ̄^γ_Q(R)`. -/
theorem sum_mul_prodChargeAtExpected {Q : G.ProdFun} (hsub : G.IsSubcriticalLaw Q) (γ : G.ProdFun)
    (R : V) : ∑ p : G.Production R,
        Q R p * G.prodChargeAtExpected γ Q R p = G.expectedCharge γ Q R := by
  have h := congrFun (expectedCharge_eq_affine hsub γ) R
  rw [Pi.add_apply] at h
  rw [h]
  exact sum_mul_prodCharge Q γ (G.expectedCharge γ Q) R

/-- The production charges at the law's expected charge are positive at a positive charge and a
nonnegative `Q`. -/
theorem prodChargeAtExpected_pos {γ Q : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hQ : ∀ R (p : G.Production R), 0 ≤ Q R p) (R : V) (p : G.Production R) :
    0 < G.prodChargeAtExpected γ Q R p :=
  ChargedSolveDynamics.prodCharge_pos hγ (expectedCharge_nonneg hγ hQ) p

/-- **The shares read off a law form a share vector** on a skeleton, at a positive
charge and a proper, strictly positive, subcritical `Q`. -/
theorem isShareVector_chartInv {γ Q : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q) (hsub : G.IsSubcriticalLaw Q) :
    G.IsShareVector (G.chartInv γ Q) := by
  refine ⟨fun R p => ?_, fun R => ?_⟩
  · rw [chartInv_apply]
    exact div_pos (mul_pos
      (mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (G.n_ne_zero R))) (hpos R p))
      (prodChargeAtExpected_pos hγ hQ.1 R p)) (expectedCharge_pos hγ hQ hsub R)
  · have hE := (expectedCharge_pos hγ hQ hsub R).ne'
    simp only [chartInv_apply]
    rw [← Finset.sum_div, div_eq_iff hE]
    simp only [mul_assoc]
    rw [← Finset.mul_sum, sum_mul_prodChargeAtExpected hsub γ R]

/-- **The law's expected charge is the fixed point at the shares read off, and pricing them returns
`Q`**: on a skeleton, at a positive charge and a proper, subcritical `Q`, `Γ̄^γ_Q` is a fixed point
of `Φ_{γ, chartInv γ Q}` whose output is `Q`. -/
theorem isNonnegFixedPoint_chartInv_expectedCharge {γ Q : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) :
    G.IsNonnegFixedPoint γ (G.chartInv γ Q) (G.expectedCharge γ Q) ∧
      G.pricingOutput γ (G.chartInv γ Q) (G.expectedCharge γ Q) = Q :=
  isNonnegFixedPoint_of_mul_prodCharge_eq (expectedCharge_pos hγ hQ hsub)
    (prodChargeAtExpected_pos hγ hQ.1) (fun R => hQ.2 R)
    fun R p => mul_prodChargeAtExpected_eq (expectedCharge_pos hγ hQ hsub R).ne' p

/-- **Pricing the shares read off a law returns the law**: on a skeleton, at a positive
charge and a proper, strictly positive, subcritical `Q`, `χ_γ(chartInv γ Q) = Q`. -/
theorem chart_chartInv {γ Q : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q) (hsub : G.IsSubcriticalLaw Q) :
    G.chart γ (G.chartInv γ Q) = Q := by
  rw [ChargedLfp.chart_eq_pricingOutput hγ
    (isShareVector_chartInv hγ hQ hpos hsub).1
    (isNonnegFixedPoint_chartInv_expectedCharge hγ hQ hsub).1]
  exact (isNonnegFixedPoint_chartInv_expectedCharge hγ hQ hsub).2

/-! ### The chart on share vectors -/

/-- **The chart maps share vectors to proper, strictly positive, subcritical laws** on a
productive skeleton, at a positive charge. -/
theorem chart_mem (hG : G.Productive) {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) :
    G.IsProperLaw (G.chart γ m) ∧ G.IsPositiveLaw (G.chart γ m) ∧
      G.IsSubcriticalLaw (G.chart γ m) := by
  have hW := ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm.1 hG
  rw [chart_eq]
  exact ⟨UnnormalizedSharePricing.isProperLaw_pricingOutput hγ hm.1 hW,
    UnnormalizedSharePricing.pricingOutput_pos hγ hm.1 hW,
    UnnormalizedSharePricing.isSubcriticalLaw_pricingOutput hγ hm.1
      (fun R => (hm.2 R).le) hW⟩

/-- **Reading off the pricing of a share vector returns the share vector**: on a productive
skeleton, at a positive charge, `chartInv γ (χ_γ(m)) = m` for every share vector `m`. -/
theorem chartInv_chart (hG : G.Productive) {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) : G.chartInv γ (G.chart γ m) = m := by
  have hW := ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm.1 hG
  have hE := (UnnormalizedSharePricing.expectedCharge_pricingOutput_eq_iff hγ hm.1
    (fun R => (hm.2 R).le) hW).2 fun R => hm.2 R
  funext R p
  have hwp := (ChargedSolveDynamics.prodCharge_pos hγ hW.1 p).ne'
  have hWR := (UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm.1 hW R).ne'
  have hn : (G.n R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (G.n_ne_zero R)
  have hprod : G.prodChargeAtExpected γ (G.pricingOutput γ m (G.chargedLfp γ m)) R p
      = G.prodCharge γ (G.chargedLfp γ m) p := by
    rw [prodChargeAtExpected_apply, prodCharge]
    simp only [hE]
  rw [chart_eq, chartInv_apply, hprod, hE R, pricingOutput_apply]
  field_simp

omit [DecidableEq V] in
/-- The chart is injective on share vectors (productive skeleton, positive charge). -/
theorem injOn_chart (hG : G.Productive) {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) : Set.InjOn (G.chart γ) {m | G.IsShareVector m} :=
  fun m₁ hm₁ m₂ hm₂ h => by
    classical
    rw [← chartInv_chart hG hγ hm₁, ← chartInv_chart hG hγ hm₂, h]

/-- **The chart is a bijection** from share vectors onto the proper, strictly positive,
subcritical laws, on a productive skeleton, at a positive charge. -/
theorem bijOn_chart (hG : G.Productive) {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) :
    Set.BijOn (G.chart γ) {m | G.IsShareVector m}
      {Q | G.IsProperLaw Q ∧ G.IsPositiveLaw Q ∧ G.IsSubcriticalLaw Q} :=
  ⟨fun _ hm => chart_mem hG hγ hm, injOn_chart hG hγ,
    fun Q hQ => ⟨G.chartInv γ Q, isShareVector_chartInv hγ hQ.1 hQ.2.1 hQ.2.2,
      chart_chartInv hγ hQ.1 hQ.2.1 hQ.2.2⟩⟩

/-- **The image of the share vectors** under the chart at a positive charge is the set of proper,
strictly positive, subcritical laws (productive skeleton). -/
theorem image_chart (hG : G.Productive) {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) :
    G.chart γ '' {m | G.IsShareVector m} =
      {Q | G.IsProperLaw Q ∧ G.IsPositiveLaw Q ∧ G.IsSubcriticalLaw Q} :=
  (bijOn_chart hG hγ).image_eq

/-- **The chart at a positive charge, bundled.** On a productive skeleton, at a
positive charge `γ`: the chart is a bijection from share vectors onto the proper, strictly
positive, subcritical laws; at such a law `Q` the shares read off form a share vector that prices
back to `Q`, with `Γ̄^γ_Q` the fixed point there; reading off undoes pricing on share vectors; and
the chart at the equal shares is the pricing output at every fixed point there. -/
theorem chart_bijection (G : Skeleton V) (hG : G.Productive)
    (γ : G.ProdFun) (hγ : G.IsPositiveCharge γ) :
    Set.BijOn (G.chart γ) {m | G.IsShareVector m}
      {Q | G.IsProperLaw Q ∧ G.IsPositiveLaw Q ∧ G.IsSubcriticalLaw Q} ∧
    (∀ Q : G.ProdFun, G.IsProperLaw Q → G.IsPositiveLaw Q → G.IsSubcriticalLaw Q →
      G.IsShareVector (G.chartInv γ Q) ∧ G.chart γ (G.chartInv γ Q) = Q ∧
        G.IsNonnegFixedPoint γ (G.chartInv γ Q) (G.expectedCharge γ Q)) ∧
    (∀ m : G.ProdFun, G.IsShareVector m → G.chartInv γ (G.chart γ m) = m) ∧
    ∀ Γ : V → ℝ, G.IsNonnegFixedPoint γ G.equalShares Γ →
      G.chart γ G.equalShares = G.pricingOutput γ G.equalShares Γ :=
  ⟨bijOn_chart hG hγ,
    fun _ hQ hpos hsub => ⟨isShareVector_chartInv hγ hQ hpos hsub,
      chart_chartInv hγ hQ hpos hsub,
      (isNonnegFixedPoint_chartInv_expectedCharge hγ hQ hsub).1⟩,
    fun _ hm => chartInv_chart hG hγ hm,
    fun _ hΓ =>
        ChargedLfp.chart_eq_pricingOutput hγ isShareVector_equalShares.1 hΓ⟩

/-! ### Change of chart -/

/-- **The change of chart in closed form**: at a positive charge `γ`, positive unnormalised shares
`m` and a nonnegative fixed point `Γ` at `(γ, m)`, with `Q = χ_γ(m)`,
`chartInv γ' Q (p) = m_p·(Γ̄^{γ'}_Q(p)/γ_Γ(p))·(Γ(R)/Γ̄^{γ'}_Q(R))`, where `γ_Γ(p)` is the
production charge of `p` at `Γ` and `γ`. No hypothesis on `γ'` is needed. -/
theorem rechartShares_apply {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm :
    G.IsUnnormalizedShares m)
    {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ) (γ' : G.ProdFun) (R : V) (p : G.Production
        R) :
    G.rechartShares γ γ' m R p =
      m R p * (G.prodChargeAtExpected γ' (G.chart γ m) R p / G.prodChargeFun γ Γ R p) *
        (Γ R / G.expectedCharge γ' (G.chart γ m) R) := by
  have hn : (G.n R : ℝ) ≠ 0 := by
    have : Nonempty (G.Production R) := ⟨p⟩
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hw : G.prodChargeFun γ Γ R p ≠ 0 := (ChargedSolveDynamics.prodCharge_pos hγ hΓ.1 p).ne'
  have hQ : G.chart γ m R p = m R p * Γ R / ((G.n R : ℝ) * G.prodChargeFun γ Γ R p) := by
    rw [ChargedLfp.chart_eq_pricingOutput hγ hm hΓ, pricingOutput_apply]
    rfl
  rw [rechartShares_eq, chartInv_apply, hQ]
  simp only [div_eq_mul_inv]
  field_simp

omit [DecidableEq V] in
/-- **Charges pricing a law at equal shares form a convex cone**: on a productive skeleton,
if positive charges `γ₁` and `γ₂` both have `Q` as their equal-share pricing then, for every
`a, b > 0`, so does `a•γ₁ + b•γ₂`, which is again a positive charge. -/
theorem chart_equalShares_add_smul (hG : G.Productive) {Q γ₁ γ₂ : G.ProdFun}
    (hγ₁ : G.IsPositiveCharge γ₁) (h₁ : G.chart γ₁ G.equalShares = Q)
    (hγ₂ : G.IsPositiveCharge γ₂) (h₂ : G.chart γ₂ G.equalShares = Q) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) :
    G.IsPositiveCharge (a • γ₁ + b • γ₂) ∧ G.chart (a • γ₁ + b • γ₂) G.equalShares = Q := by
  have he := (isShareVector_equalShares (G := G)).1
  have hγ : G.IsPositiveCharge (a • γ₁ + b • γ₂) := fun R p =>
    add_pos (mul_pos ha (hγ₁ R p)) (mul_pos hb (hγ₂ R p))
  refine ⟨hγ, ?_⟩
  have hΓ₁ := ChargedLfp.isNonnegFixedPoint_chargedLfp hγ₁ he hG
  have hΓ₂ := ChargedLfp.isNonnegFixedPoint_chargedLfp hγ₂ he hG
  set Γ₁ := G.chargedLfp γ₁ G.equalShares
  set Γ₂ := G.chargedLfp γ₂ G.equalShares
  have hQ₁ : G.pricingOutput γ₁ G.equalShares Γ₁ = Q := h₁
  have hQ₂ : G.pricingOutput γ₂ G.equalShares Γ₂ = Q := h₂
  have hid : ∀ {γ' : G.ProdFun} {Γ' : V → ℝ}, G.IsPositiveCharge γ' →
      G.IsNonnegFixedPoint γ' G.equalShares Γ' → G.pricingOutput γ' G.equalShares Γ' = Q →
      ∀ R (p : G.Production R), (G.n R : ℝ) * Q R p * G.prodCharge γ' Γ' p = Γ' R := by
    intro γ' Γ' hγ' hΓ' hQ' R p
    have hn : (G.n R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (G.n_ne_zero R)
    have hwp := (ChargedSolveDynamics.prodCharge_pos hγ' hΓ'.1 p).ne'
    rw [← hQ', pricingOutput_apply]
    change (G.n R : ℝ) * (1 * Γ' R / ((G.n R : ℝ) * G.prodCharge γ' Γ' p)) * G.prodCharge γ' Γ' p
      = Γ' R
    field_simp
  have hcond : ∀ R (p : G.Production R), G.prodCharge (a • γ₁ + b • γ₂) (a • Γ₁ + b • Γ₂) p
      = a * G.prodCharge γ₁ Γ₁ p + b * G.prodCharge γ₂ Γ₂ p := fun R p => by
    simp only [prodCharge, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
        Finset.sum_add_distrib,
      Finset.mul_sum]
    ring_nf
  have hWpos : ∀ R, 0 < (a • Γ₁ + b • Γ₂) R := fun R =>
    add_pos (mul_pos ha (UnnormalizedSharePricing.nonnegFixedPoint_pos hγ₁ he hΓ₁ R))
      (mul_pos hb (UnnormalizedSharePricing.nonnegFixedPoint_pos hγ₂ he hΓ₂ R))
  have hfix := isNonnegFixedPoint_of_mul_prodCharge_eq (m := G.equalShares) (Q := Q)
      hWpos
    (fun R p => ChargedSolveDynamics.prodCharge_pos hγ (fun S => (hWpos S).le) p)
    (fun R => by
      rw [← hQ₁]
      exact (UnnormalizedSharePricing.isProperLaw_pricingOutput hγ₁ he hΓ₁).2 R)
    fun R p => by
      rw [hcond R p]
      have e₁ := hid hγ₁ hΓ₁ hQ₁ R p
      have e₂ := hid hγ₂ hΓ₂ hQ₂ R p
      change _ = 1 * (a * Γ₁ R + b * Γ₂ R)
      linear_combination a * e₁ + b * e₂
  rw [ChargedLfp.chart_eq_pricingOutput hγ he hfix.1]
  exact hfix.2

/-- **Change of chart, bundled.** On a productive skeleton: every positive charge's chart covers the
same region; the change of chart has the closed form `m_p·(Γ̄'(p)/Γ̄(p))·(Γ̄(R)/Γ̄'(R))`, with `Γ̄`
the fixed point at `γ` and the shares `m`, `Γ̄'` the expected charge of their chart at `γ′`, and
`(p)` the value through the production `p`; charts at proportional charges coincide; and the
positive charges at which a given `Q` is the equal-share pricing are closed under positive
combinations.

Kept, though the proof does not read it: that `γ`, `γ′` are charges and `m` a share vector, in the
change of chart and at proportional charges. The chart is a map on share vectors at a charge. -/
theorem chart_change (G : Skeleton V) (hG : G.Productive) :
    (∀ γ γ' : G.ProdFun, G.IsPositiveCharge γ → G.IsPositiveCharge γ' →
      G.chart γ '' {m | G.IsShareVector m} = G.chart γ' '' {m | G.IsShareVector m}) ∧
    (∀ γ γ' : G.ProdFun, G.IsPositiveCharge γ → G.IsPositiveCharge γ' →
      ∀ m : G.ProdFun, G.IsShareVector m → ∀ Γ : V → ℝ, G.IsNonnegFixedPoint γ m Γ →
        ∀ R (p : G.Production R), G.rechartShares γ γ' m R p =
          m R p * (G.prodChargeAtExpected γ' (G.chart γ m) R p / G.prodChargeFun γ Γ R p) *
            (Γ R / G.expectedCharge γ' (G.chart γ m) R)) ∧
    (∀ γ : G.ProdFun, G.IsPositiveCharge γ → ∀ a : ℝ, 0 < a →
      ∀ m : G.ProdFun, G.IsShareVector m → G.chart (a • γ) m = G.chart γ m) ∧
    ∀ Q : G.ProdFun,
      ∀ γ₁ γ₂ : G.ProdFun, G.IsPositiveCharge γ₁ → G.chart γ₁ G.equalShares = Q →
        G.IsPositiveCharge γ₂ → G.chart γ₂ G.equalShares = Q →
        ∀ a b : ℝ, 0 < a → 0 < b →
          G.IsPositiveCharge (a • γ₁ + b • γ₂) ∧ G.chart (a • γ₁ + b • γ₂) G.equalShares = Q :=
  ⟨fun _ _ hγ hγ' => (image_chart hG hγ).trans (image_chart hG hγ').symm,
    fun _ γ' hγ _ _ hm _ hΓ R p => rechartShares_apply hγ hm.1 hΓ γ' R p,
    fun γ _ _ ha m _ => ChargeRescale.chart_smul G γ m ha,
    fun _ _ _ hγ₁ h₁ hγ₂ h₂ _ _ ha hb => chart_equalShares_add_smul hG hγ₁ h₁ hγ₂ h₂ ha hb⟩

end ExpectedCharge

end ChargedChartBijection

/-! ### Reading an external law as a share vector -/

namespace ImportedLaw

open Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **A readable law forces the skeleton to derive.** A proper, strictly positive law with a
subcritical mean matrix, on a skeleton, makes every rule productive: the shares it is read as carry
a nonnegative fixed point of the charged operator, and a skeleton with such a fixed point derives
everywhere. Here `γ` is a positive charge. -/
theorem productive_of_importable {γ Q : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hQ : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q)
    (hsub : G.IsSubcriticalLaw Q) : G.Productive :=
  ChargedSolveDynamics.productive_of_isNonnegFixedPoint hγ
    (ChargedChartBijection.isShareVector_chartInv hγ hQ hQpos hsub)
    (ChargedChartBijection.isNonnegFixedPoint_chartInv_expectedCharge hγ hQ hsub).1

/-- **The read shares are the only share vector pricing to the law.** On a skeleton that derives
everywhere, at a charge positive on every production, a share vector whose chart is `Q` is the share
vector the chart reads off `Q`. -/
theorem eq_chartInv_of_chart_eq (hG : G.Productive) {γ Q m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) (hchart : G.chart γ m = Q) :
    m = G.chartInv γ Q :=
  (ChargedChartBijection.chartInv_chart hG hγ hm).symm.trans (congrArg (G.chartInv γ) hchart)

/-- **The read shares are the equal shares exactly when the law is the equal-share pricing.** Here
`γ` is a positive charge and `Q` proper, strictly positive and subcritical. -/
theorem chartInv_eq_equalShares_iff {γ Q : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hQ : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q)
    (hsub : G.IsSubcriticalLaw Q) :
    G.chartInv γ Q = G.equalShares ↔ G.chart γ G.equalShares = Q := by
  constructor
  · intro h
    rw [← h]
    exact ChargedChartBijection.chart_chartInv hγ hQ hQpos hsub
  · intro h
    exact (eq_chartInv_of_chart_eq (productive_of_importable hγ hQ hQpos hsub) hγ
      Skeleton.isShareVector_equalShares h).symm

/-- **The change of charge, read on the law.** At two charges the shares a law is read as differ by
the ratio of the production charges at the law's expected charges and the inverse ratio of the
expected charges at the rules: no probability is touched, only pricing coordinates. Here `γ` is a
positive charge and `Q` proper and subcritical. -/
theorem chartInv_eq_chartInv_mul {γ γ' Q : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q)
    (R : V) (p : G.Production R) :
    G.chartInv γ' Q R p = G.chartInv γ Q R p *
      (G.prodChargeAtExpected γ' Q R p / G.prodChargeAtExpected γ Q R p) *
      (G.expectedCharge γ Q R / G.expectedCharge γ' Q R) := by
  have hw : G.prodChargeAtExpected γ Q R p ≠ 0 :=
    (ChargedChartBijection.prodChargeAtExpected_pos hγ hQ.1 R p).ne'
  have hE : G.expectedCharge γ Q R ≠ 0 :=
    (ChargedChartBijection.expectedCharge_pos hγ hQ hsub R).ne'
  rw [chartInv_apply, chartInv_apply]
  field_simp

end ImportedLaw

open PricedGrammars.Skeleton in
/-- **Every proper, strictly positive, subcritical law is the output of a priced grammar at every
positive charge.** The shares are the ones the chart reads off the law at that charge and the solved
charges are the law's expected charges; the chart's bijection says they fit together and price back
to the law. Here the skeleton is productive. -/
theorem Skeleton.exists_pricedGrammar_charge_output {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} (hprod : G.Productive)
    {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ) {Q : G.ProdFun} (hQp : G.IsProperLaw Q)
    (hpos : G.IsPositiveLaw Q) (hsub : G.IsSubcriticalLaw Q) :
    ∃ P : G.PricedGrammar, P.charge = γ ∧ P.output = Q := by
  obtain ⟨hm, hchart, hW⟩ :=
    (ChargedChartBijection.chart_bijection G hprod γ hγ).2.1 Q hQp hpos hsub
  refine ⟨⟨γ, G.chartInv γ Q, G.expectedCharge γ Q, hγ, hm, hW⟩, rfl, ?_⟩
  rw [PricedGrammar.output_eq, ← ChargedLfp.chart_eq_pricingOutput hγ hm.1 hW]
  exact hchart

open MeasureTheory PricedGrammars.Skeleton in
/-- **The solved charge at the read shares is the law's expected charge**: on a
productive skeleton, at a positive charge `B` and proper, strictly positive,
subcritical rows `Q`, the from-zero solve of the pricing at `(B, chartInv B Q)` is
`Γ̄^B_Q`. -/
theorem CrossAgreement.chargedLfp_chartInv {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} (hprod : G.Productive)
    {B Q : G.ProdFun} (hB : G.IsPositiveCharge B) (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (hsub : G.IsSubcriticalLaw Q) : G.chargedLfp B (G.chartInv B Q)
        = G.expectedCharge B Q :=
  (ChargedLfp.isNonnegFixedPoint_iff_chargedLfp_eq hB
    (ChargedChartBijection.isShareVector_chartInv hB hQ hpos hsub).1 hprod).1
    (ChargedChartBijection.isNonnegFixedPoint_chartInv_expectedCharge
        hB hQ hsub).1

section

open PricedGrammars.Skeleton Filter Topology MeasureTheory
open PricedGrammars.DerivationLaw
open scoped ENNReal
variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- At a positive charge, a proper, strictly positive, subcritical law is the pricing of exactly one
share vector. Here `G` is productive. -/
theorem Skeleton.existsUnique_chart_eq_of_isSubcriticalLaw [DecidableEq V]
    (hG : G.Productive) {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q)
    (hQsub : G.IsSubcriticalLaw Q) {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ) :
    ∃! m : G.ProdFun, G.IsShareVector m ∧ G.chart γ m = Q :=
  ⟨G.chartInv γ Q, ⟨ChargedChartBijection.isShareVector_chartInv hγ hQ hQpos hQsub,
    ChargedChartBijection.chart_chartInv hγ hQ hQpos hQsub⟩,
    fun _ hm => ImportedLaw.eq_chartInv_of_chart_eq hG hγ hm.1 hm.2⟩

/-- At a positive charge and a proper, strictly positive, subcritical law on a skeleton,
the chart preimage is the only share vector pricing to the law. -/
theorem ImportedLaw.eq_chartInv_of_chart_eq_of_importable {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {γ Q : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hQ : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q)
    (hsub : G.IsSubcriticalLaw Q) {m : G.ProdFun} (hm : G.IsShareVector m)
    (hchart : G.chart γ m = Q) : m = G.chartInv γ Q :=
  eq_chartInv_of_chart_eq (productive_of_importable hγ hQ hQpos hsub) hγ hm hchart

/-- On a productive skeleton, the chart preimage at the unit charge is the only share
vector pricing to a law there. -/
theorem ImportedLaw.eq_chartInv_unitCharge_of_chart_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} (hG : G.Productive)
    {Q m : G.ProdFun} (hm : G.IsShareVector m) (hchart : G.chart G.unitCharge m = Q) : m =
    G.chartInv G.unitCharge Q :=
  eq_chartInv_of_chart_eq hG (fun _ _ => one_pos) hm hchart

end

end PricedGrammars
