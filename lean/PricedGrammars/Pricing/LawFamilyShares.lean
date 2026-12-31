/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.ShareScaleChart
public import PricedGrammars.Skeleton.ReferenceComponents
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.ChargedSolveDynamics
import PricedGrammars.ChargedOperator.ProductionChargePositive
import PricedGrammars.Classical.NonnegMatrix.AffineSupersolutionCertificate
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.CyclicBlockRadius
import PricedGrammars.Pricing.ExpectedChargeSupersolutions
import PricedGrammars.Pricing.SizeBiasedShares
import PricedGrammars.Pricing.UnnormalizedSharePricing

/-!
# The family of a law: the unnormalised shares that price it

Fix a skeleton and a positive charge `γ`. For a proper strictly positive law `Q` and a positive
point `y ∈ (0, ∞)^V`, write `y(p) = γ(p) + Σ_S c_p(S)·y(S)` for the production charge at `y` and
form the shares `m^y_p = n_R·Q(p|R)·y(p)/y(R)`, the *family point* of `Q` at `y`. Every family point
prices `Q` with solved charge `y`; on a productive skeleton all positive shares `m` are the family
point of their own pair `(P_{γ,m}, Γ̄_{γ,m})` and of no other, so the positive shares are the (law,
point) pairs. Along the family the share scale is `ms_R(m^y) = (d^γ_Q(R) + (M_Q y)(R))/y(R)`, which
reads the spectral radius of `M_Q` off any shares: it lies between the least and the largest of
`ms_R − d^γ_Q(R)/Γ̄(R)`, the block radius of each component is strictly below the largest share
scale on that component, and is the infimum of that largest share scale over the shares pricing `Q`.
Safety of `Q` (`ρ(M_Q) < 1`) is therefore read off the share scale. The chart at a share scale `𝔰`
maps the share vectors onto the proper strictly positive laws with `ρ(M_Q) < 𝔰`, inverted by its
read-off.

## Main results

* `Skeleton.lawFamily_prices` — positive charge, proper strictly positive `Q`, `y > 0`:
  the family point is positive, `y` is the fixed point there, the from-zero solve is `y`, and
  the pricing output read at `y` and the chart are `Q` (productivity is not used).
* `Skeleton.lawFamily_bij` — productive, positive charge: every positive `m` is the
  family point of `(P_{γ,m}, Γ̄_{γ,m})`, with `P_{γ,m}` proper and strictly positive and
  `Γ̄_{γ,m} > 0`, and of no other proper strictly positive law with a positive point.
* `Skeleton.shareScale_lawFamily` — `ms_R(m^y) = (d^γ_Q(R) + (M_Q y)(R))/y(R)` for any
  rows `Q` and any point `y`.
* `Skeleton.isShareVector_lawFamily_iff` — positive charge, strictly positive `Q`,
  `y > 0`: the family point is a share vector iff `ρ(M_Q) < 1` and `y = Γ̄^γ_Q`.
* `Skeleton.shareScale_sub_chargePerNode_div_bounds` — productive, a rule, positive charge,
  positive `m`: `d^γ_Q + M_Q Γ̄ = ms(m) ⊙ Γ̄` at `Q = P_{γ,m}`, and some rule has
  `ms_R − d^γ_Q(R)/Γ̄(R) ≤ ρ(M_Q)`, some rule `ρ(M_Q) ≤ ms_R − d^γ_Q(R)/Γ̄(R)`.
* `Skeleton.shareScaleChart_mem`, `Skeleton.shareScaleChart_shareScaleReadOff`,
  `Skeleton.image_shareScaleChart`, `Skeleton.shareScaleChart_bijection` — productive (for the
  forward map), positive charge, `𝔰 > 0`: the chart at share scale `𝔰` maps share
  vectors onto the proper strictly positive laws with `ρ(M_Q) < 𝔰`, the read-off inverts it, the
  solve at `𝔰m′` is the discounted expected charge, the images increase with `𝔰` and exhaust the
  proper strictly positive laws, and at `𝔰 = 1` they are `Skeleton.chart` and
  `Skeleton.chartInv`.
* `Skeleton.exists_componentRadius_lt_shareScale` — productive, positive charge,
  strictly positive `Q`: positive shares pricing `Q` have `ρ(M_Q|_C) < ms_T(m)` at some `T` of
  the component `C` of any rule.
* `Skeleton.exists_subinvariant_component` — strictly positive `Q`: every component carries
  `v > 0` on it with `Σ_{S∈C} M_Q(T,S)·v(S) ≤ ρ(M_Q|_C)·v(T)`.
* `Skeleton.exists_shareScale_lt_componentRadius_add`,
  `Skeleton.componentRadius_isInf_shareScale` — productive for the strict bound,
  positive charge, proper strictly positive `Q`: for every `ε > 0` some positive shares pricing
  `Q` keep `ms_T(m) < ρ(M_Q|_C) + ε` on a whole component `C`; with the strict bound, `ρ(M_Q|_C)`
  is the infimum of the largest share scale on `C`, not attained.
* `Skeleton.exists_one_lt_shareScale` — positive charge, proper strictly positive `Q`
  with `ρ(M_Q) < 1`: some positive shares pricing `Q` have share scale above one at every rule.
* `Skeleton.realRadius_lt_one_iff_shareScale` — productive, positive charge, proper
  strictly positive `Q`: `ρ(M_Q) < 1` iff some positive shares of share scale at most one price
  `Q`; at `ρ(M_Q) ≥ 1` all positive shares pricing `Q` have share scale above one at a rule
  whose component has radius at least one; at `ρ(M_Q) < 1` share scale above one is reached at
  any rule, and on all of a cyclic component at once.

## Modeling decisions

* **Pricing coordinates only.** Every statement is about shares, charges, solved and expected
  charges and the pricing output they produce. The family point is a family of shares built from a
  law and a point; the law it prices is read back by the chart, never formed from another law.
* **The family point is written out**, as `fun R p => n_R * Q R p * prodChargeFun γ y R p /
  y R`; no definition names it.
* **"Prices `Q`"** is `G.chart γ m = Q` at positive (unnormalised) shares `m`, the pricing output
  read at the from-zero solve.
* **The charge is general**: any charge positive on every production; no special charge is used.
* **Radii.** `ρ(M_Q)` is `Matrix.realRadius`, the block radius of a component `C` is
  `Matrix.componentRadius` of the condensation component `Condensation.component G R` (acyclic
  components included). "Some rule attains the minimum or the maximum" is stated as an existence.
* **Infimum.** "`ρ(M_Q|_C)` is the infimum of `max_{T∈C} ms_T(m)` over the shares pricing `Q`" is
  stated as the strict lower bound at all such shares plus, for every `ε > 0`, shares within
  `ε` at every rule of `C`.

## Scope

* The laws are strictly positive; laws with zero entries are not covered. Productivity is
  assumed exactly where the from-zero solve must be a fixed point
  (`Skeleton.lawFamily_bij` and the results that start from given shares).
* The family-point results hold for every positive point `y`; no statement is made about which
  `y` a solver or an estimator would choose.
* The share-scale chart is a bijection onto `{ρ(M_Q) < 𝔰}` for `𝔰 > 0` only; nothing is claimed at a
  share scale at or below the spectral radius, where the discounted expected charge carries its junk
  value.
* The radius bounds are two-sided only through extreme ratios; no rate, no continuity in the
  shares and no reading through derivations is given here.

## Tags

unnormalised shares, family of a law, share scale, chart, spectral radius, Collatz–Wielandt,
component radius, safety
-/

@[expose] public section

open scoped BigOperators

open Matrix

namespace Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

end Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V]

/-- **The family of a law prices it.** On a skeleton, at a positive charge `γ`, a
proper strictly positive law `Q` and a positive point `y`, the shares
`m^y_p = n_R·Q(p|R)·y(p)/y(R)` (with `y(p) = γ(p) + Σ_S c_p(S)·y(S)`) are positive, `y` is the
fixed point of the charged operator at them, the from-zero solve returns `y`, and both the
pricing output read at `y` and the chart are `Q`. -/
theorem lawFamily_prices (G : Skeleton V) (γ : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (Q : G.ProdFun) (hQ : G.IsProperLaw Q)
    (hQpos : G.IsPositiveLaw Q) (y : V → ℝ) (hy : ∀ R, 0 < y R) :
    G.IsUnnormalizedShares
      (fun R p => (G.n R : ℝ) * Q R p * G.prodChargeFun γ y R p / y R) ∧
    G.IsNonnegFixedPoint γ
      (fun R p => (G.n R : ℝ) * Q R p * G.prodChargeFun γ y R p / y R) y ∧
    G.chargedLfp γ
      (fun R p => (G.n R : ℝ) * Q R p * G.prodChargeFun γ y R p / y R) = y ∧
    G.pricingOutput γ
      (fun R p => (G.n R : ℝ) * Q R p * G.prodChargeFun γ y R p / y R) y = Q ∧
    G.chart γ (fun R p => (G.n R : ℝ) * Q R p * G.prodChargeFun γ y R p / y R) = Q := by
  set m : G.ProdFun := fun R p => (G.n R : ℝ) * Q R p * G.prodChargeFun γ y R p / y R
    with hm_def
  have hn : ∀ R, (0 : ℝ) < G.n R := fun R => Nat.cast_pos.2 (G.n_pos R)
  have hw : ∀ R (p : G.Production R), 0 < G.prodCharge γ y p :=
    fun R p => prodCharge_pos_of_pos_charge hγ (fun S => (hy S).le) p
  have hm : G.IsUnnormalizedShares m := fun R p =>
    div_pos (mul_pos (mul_pos (hn R) (hQpos R p)) (hw R p)) (hy R)
  obtain ⟨hfix, hout⟩ :=
    ChargedChartBijection.isNonnegFixedPoint_of_mul_prodCharge_eq (m := m) hy hw
      (fun R => hQ.2 R) fun R p => (div_mul_cancel₀ _ (hy R).ne').symm
  have hsolve :=
    ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint hγ hm hfix
  refine ⟨hm, hfix, hsolve, hout, ?_⟩
  rw [chart_eq, hsolve, hout]

/-- **All unnormalised shares are the family point of their own priced pair.** On a productive
skeleton, at a positive charge: at every positive `m` the chart `P_{γ,m}` is proper
and strictly positive, the solve `Γ̄_{γ,m}` is positive and `m = m^{Γ̄}` for the law `P_{γ,m}`;
and any proper strictly positive `Q` with positive `y` whose family point is `m` is that pair. -/
theorem lawFamily_bij (G : Skeleton V) (hG : G.Productive) (γ : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) :
    ∀ m : G.ProdFun, G.IsUnnormalizedShares m →
      (G.IsProperLaw (G.chart γ m) ∧ G.IsPositiveLaw (G.chart γ m) ∧
        (∀ R, 0 < G.chargedLfp γ m R) ∧
        (fun R p => (G.n R : ℝ) * G.chart γ m R p *
          G.prodChargeFun γ (G.chargedLfp γ m) R p /
            G.chargedLfp γ m R) = m) ∧
      ∀ (Q : G.ProdFun) (y : V → ℝ), G.IsProperLaw Q → G.IsPositiveLaw Q → (∀ R, 0 < y R) →
        (fun R p => (G.n R : ℝ) * Q R p * G.prodChargeFun γ y R p / y R) = m →
          Q = G.chart γ m ∧ y = G.chargedLfp γ m := by
  intro m hm
  have hfix :=
    ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hG
  have hpos := UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm hfix
  refine ⟨⟨UnnormalizedSharePricing.isProperLaw_pricingOutput hγ hm hfix,
    UnnormalizedSharePricing.pricingOutput_pos hγ hm hfix, hpos, ?_⟩, ?_⟩
  · funext R p
    have hn : (G.n R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (G.n_ne_zero R)
    have hw := (prodCharge_pos_of_pos_charge hγ (fun S => (hpos S).le) p).ne'
    have hΓ := (hpos R).ne'
    change (G.n R : ℝ) * (m R p * G.chargedLfp γ m R /
        ((G.n R : ℝ) * G.prodCharge γ (G.chargedLfp γ m) p)) *
        G.prodCharge γ (G.chargedLfp γ m) p / G.chargedLfp γ m R = m R p
    field_simp
  · intro Q y hQ hQpos hy hfam
    obtain ⟨-, -, hsolve, -, hchart⟩ := lawFamily_prices G γ hγ Q hQ hQpos y hy
    rw [hfam] at hsolve hchart
    exact ⟨hchart.symm, hsolve.symm⟩

/-- **The share scale along the family**: on a skeleton,
`ms_R(m^y) = (d^γ_Q(R) + (M_Q y)(R)) / y(R)` at every rule, for any rows `Q` and point `y`. -/
theorem shareScale_lawFamily (G : Skeleton V) (γ Q : G.ProdFun) (y : V → ℝ)
    (R : V) :
    G.shareScale (fun R p => (G.n R : ℝ) * Q R p * G.prodChargeFun γ y R p / y R) R =
      (G.chargePerNode γ Q R + (G.meanMatrix Q *ᵥ y) R) / y R := by
  have hn : (G.n R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (G.n_ne_zero R)
  have hsum : ∑ p : G.Production R, (G.n R : ℝ) * Q R p * G.prodChargeFun γ y R p / y R =
      (G.n R : ℝ) * (∑ p : G.Production R, Q R p * G.prodCharge γ y p) / y R := by
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun p _ => by rw [mul_assoc]; rfl
  rw [shareScale_apply, hsum, sum_mul_prodCharge]
  field_simp

section Decidable

variable [DecidableEq V]

/-- **Where the family meets the share vectors.** On a skeleton, at a positive
charge, strictly positive rows `Q` and a positive point `y`, the family point `m^y` is a share
vector exactly when `ρ(M_Q) < 1` and `y` is the law's expected charge `Γ̄^γ_Q`. -/
theorem isShareVector_lawFamily_iff (G : Skeleton V) (γ : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (Q : G.ProdFun) (hQpos : G.IsPositiveLaw Q) (y : V → ℝ)
    (hy : ∀ R, 0 < y R) :
    G.IsShareVector (fun R p => (G.n R : ℝ) * Q R p * G.prodChargeFun γ y R p / y R) ↔
      (G.meanMatrix Q).realRadius < 1 ∧ y = G.expectedCharge γ Q := by
  have hn : ∀ R, (0 : ℝ) < G.n R := fun R => Nat.cast_pos.2 (G.n_pos R)
  have hw : ∀ R (p : G.Production R), 0 < G.prodCharge γ y p :=
    fun R p => prodCharge_pos_of_pos_charge hγ (fun S => (hy S).le) p
  have hm : G.IsUnnormalizedShares
      (fun R p => (G.n R : ℝ) * Q R p * G.prodChargeFun γ y R p / y R) := fun R p =>
    div_pos (mul_pos (mul_pos (hn R) (hQpos R p)) (hw R p)) (hy R)
  have hiff : ∀ R, (∑ p : G.Production R,
      (G.n R : ℝ) * Q R p * G.prodChargeFun γ y R p / y R) = G.n R ↔
        y R = G.chargePerNode γ Q R + (G.meanMatrix Q *ᵥ y) R := fun R => by
    have hsum : ∑ p : G.Production R,
        (G.n R : ℝ) * Q R p * G.prodChargeFun γ y R p / y R =
        (G.n R : ℝ) * ((G.chargePerNode γ Q R + (G.meanMatrix Q *ᵥ y) R) / y R) := by
      rw [← shareScale_lawFamily G γ Q y R, shareScale_apply]
      field_simp [(hn R).ne']
    rw [hsum, mul_eq_left₀ (hn R).ne', div_eq_one_iff_eq (hy R).ne', eq_comm]
  constructor
  · rintro ⟨-, hnorm⟩
    have hfix : ∀ R, y R = G.chargePerNode γ Q R + (G.meanMatrix Q *ᵥ y) R :=
      fun R => (hiff R).1 (hnorm R)
    have hρ : (G.meanMatrix Q).realRadius < 1 :=
      Matrix.realRadius_lt_of_add_mulVec_le (G.meanMatrix_nonneg fun R p => (hQpos R p).le)
        one_pos (chargePerNode_pos_of_isPositiveLaw hγ hQpos) (fun R => (hy R).le)
        fun R => by rw [one_mul, ← hfix R]
    exact ⟨hρ, (G.affine_iff_eq_expectedCharge ((realRadius_lt_one_iff _).1 hρ) y).1 hfix⟩
  · rintro ⟨hρ, hyD⟩
    have hfix := (G.affine_iff_eq_expectedCharge ((realRadius_lt_one_iff _).1 hρ) y).2 hyD
    exact ⟨hm, fun R => (hiff R).2 (hfix R)⟩

/-- **The growth rate read off any shares.** On a productive skeleton with a
rule, at a positive charge and positive shares `m`, with `Γ̄ = Γ̄_{γ,m}` and `Q = P_{γ,m}`:
`d^γ_Q + M_Q Γ̄ = ms(m) ⊙ Γ̄`, and `ρ(M_Q)` lies between the least and the largest of
`ms_R(m) − d^γ_Q(R)/Γ̄(R)` over the rules. -/
theorem shareScale_sub_chargePerNode_div_bounds [Nonempty V] (G : Skeleton V)
    (hG : G.Productive) (γ : G.ProdFun) (hγ : G.IsPositiveCharge γ) (m : G.ProdFun)
    (hm : G.IsUnnormalizedShares m) :
    let Γ := G.chargedLfp γ m
    let Q := G.chart γ m
    (∀ R, G.chargePerNode γ Q R + (G.meanMatrix Q *ᵥ Γ) R = G.shareScale m R * Γ R) ∧
    (∃ R, G.shareScale m R - G.chargePerNode γ Q R / Γ R ≤ (G.meanMatrix Q).realRadius) ∧
    ∃ R, (G.meanMatrix Q).realRadius ≤ G.shareScale m R - G.chargePerNode γ Q R / Γ R := by
  intro Γ Q
  have hfix : G.IsNonnegFixedPoint γ m Γ :=
    ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hG
  have hpos : ∀ R, 0 < Γ R := UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm hfix
  have h1 : ∀ R, G.chargePerNode γ Q R + (G.meanMatrix Q *ᵥ Γ) R = G.shareScale m R * Γ R :=
    UnnormalizedSharePricing.chargePerNode_add_meanMatrix_mulVec hγ hfix
  have hM : ∀ R S, 0 ≤ G.meanMatrix Q R S :=
    G.meanMatrix_nonneg (UnnormalizedSharePricing.isProperLaw_pricingOutput hγ hm hfix).1
  have hr : ∀ R, G.shareScale m R - G.chargePerNode γ Q R / Γ R =
      (G.meanMatrix Q *ᵥ Γ) R / Γ R := fun R => by
    have h0 := (hpos R).ne'
    rw [eq_div_iff h0, sub_mul, div_mul_cancel₀ _ h0, ← h1 R]
    ring
  obtain ⟨i, hi⟩ := Matrix.exists_mulVec_div_le_realRadius hM hpos
  obtain ⟨j, hj⟩ := Matrix.exists_realRadius_le_mulVec_div hM hpos
  exact ⟨h1, ⟨i, by rw [hr]; exact hi⟩, j, by rw [hr]; exact hj⟩

/-- **The chart at a share scale prices a scaled share vector into the laws below the scale.**
On a productive skeleton, at a positive charge, a share scale `𝔰 > 0` and a share
vector `m′`: `χ^𝔰_γ(m′)` is proper and strictly positive with `ρ(M_Q) < 𝔰`, the read-off
returns `m′`, and the solve at `𝔰m′` is the discounted expected charge of `χ^𝔰_γ(m′)`. -/
theorem shareScaleChart_mem (G : Skeleton V) (hG : G.Productive)
    {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ) {s : ℝ} (hs : 0 < s) {m' : G.ProdFun}
    (hm' : G.IsShareVector m') :
    G.IsProperLaw (G.shareScaleChart γ s m') ∧ G.IsPositiveLaw (G.shareScaleChart γ s m') ∧
      (G.meanMatrix (G.shareScaleChart γ s m')).realRadius < s ∧
      G.shareScaleReadOff γ s (G.shareScaleChart γ s m') = m' ∧
      G.chargedLfp γ (s • m') =
        G.discountedExpectedCharge γ (G.shareScaleChart γ s m') s := by
  have hm : G.IsUnnormalizedShares (s • m') := fun R p => mul_pos hs (hm'.1 R p)
  obtain ⟨⟨hP, hPpos, hpos, hfam⟩, -⟩ := lawFamily_bij G hG γ hγ (s • m') hm
  have hfix :=
    ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hG
  unfold shareScaleChart
  set Q := G.chart γ (s • m') with hQ_def
  set Γ := G.chargedLfp γ (s • m') with hΓ_def
  have h1 : ∀ R, G.chargePerNode γ Q R + (G.meanMatrix Q *ᵥ Γ) R = s * Γ R := fun R => by
    rw [← shareScale_smul_of_isShareVector hm' s]
    exact UnnormalizedSharePricing.chargePerNode_add_meanMatrix_mulVec hγ hfix R
  have hM : ∀ R S, 0 ≤ G.meanMatrix Q R S := G.meanMatrix_nonneg hP.1
  have hρ : (G.meanMatrix Q).realRadius < s :=
    Matrix.realRadius_lt_of_add_mulVec_le hM hs (chargePerNode_pos G hγ hP)
      (fun R => (hpos R).le) fun R => (h1 R).le
  have hD : Γ = G.discountedExpectedCharge γ Q s := by
    have hu := isUnit_smul_one_sub_meanMatrix hP.1 hρ
    have e1 : (s • (1 : Matrix V V ℝ) - G.meanMatrix Q) *ᵥ Γ = G.chargePerNode γ Q := by
      funext R
      rw [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linarith [h1 R]
    have e2 : (s • (1 : Matrix V V ℝ) - G.meanMatrix Q) *ᵥ G.discountedExpectedCharge γ Q s =
        G.chargePerNode γ Q := by
      rw [sub_mulVec, smul_mulVec, one_mulVec, smul_discountedExpectedCharge γ hP.1 hρ,
        add_sub_cancel_right]
    exact (Matrix.mulVec_injective_iff_isUnit.2 hu) (e1.trans e2.symm)
  refine ⟨hP, hPpos, hρ, ?_, hD⟩
  funext R p
  have hR := congrFun (congrFun hfam R) p
  rw [shareScaleReadOff_apply, prodChargeAtDiscounted, ← hD, mul_comm s, ← div_div]
  change (G.n R : ℝ) * Q R p * G.prodChargeFun γ Γ R p / Γ R / s = m' R p
  rw [hR, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hs.ne']

/-- **The read-off at a share scale inverts the chart there.** At a positive charge, a proper
strictly positive `Q` and `ρ(M_Q) < 𝔰`: the read-off `Q ↦ m′` is a share vector and the chart at
share scale `𝔰` returns `Q`. -/
theorem shareScaleChart_shareScaleReadOff (G : Skeleton V) {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hQpos : G.IsPositiveLaw Q) {s : ℝ} (hρ : (G.meanMatrix Q).realRadius < s) :
    G.IsShareVector (G.shareScaleReadOff γ s Q) ∧
      G.shareScaleChart γ s (G.shareScaleReadOff γ s Q) = Q := by
  have hs : 0 < s := lt_of_le_of_lt (realRadius_nonneg _) hρ
  have hD := discountedExpectedCharge_pos hγ hQ hρ
  refine ⟨isShareVector_shareScaleReadOff hγ hQ hQpos hρ, ?_⟩
  have hfam : s • G.shareScaleReadOff γ s Q = fun R p => (G.n R : ℝ) * Q R p *
      G.prodChargeFun γ (G.discountedExpectedCharge γ Q s) R p /
        G.discountedExpectedCharge γ Q s R := by
    funext R p
    have h0 := (hD R).ne'
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, shareScaleReadOff_apply,
      prodChargeAtDiscounted]
    field_simp
  rw [shareScaleChart, hfam]
  exact (lawFamily_prices G γ hγ Q hQ hQpos _ hD).2.2.2.2

/-- **The image of the chart at a share scale**: on a productive skeleton, at a
positive charge and `𝔰 > 0`, the laws `χ^𝔰_γ(m′)` over the share vectors `m′` are exactly the
proper strictly positive laws with `ρ(M_Q) < 𝔰`. -/
theorem image_shareScaleChart (G : Skeleton V) (hG : G.Productive)
    {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ) {s : ℝ} (hs : 0 < s) :
    {Q | ∃ m' : G.ProdFun, G.IsShareVector m' ∧ G.shareScaleChart γ s m' = Q} =
      {Q | G.IsProperLaw Q ∧ G.IsPositiveLaw Q ∧ (G.meanMatrix Q).realRadius < s} := by
  ext Q
  constructor
  · rintro ⟨m', hm', rfl⟩
    obtain ⟨h1, h2, h3, -⟩ := shareScaleChart_mem G hG hγ hs hm'
    exact ⟨h1, h2, h3⟩
  · rintro ⟨hQ, hQpos, hρ⟩
    exact ⟨_, shareScaleChart_shareScaleReadOff G hγ hQ hQpos hρ⟩

/-- **The chart at a share scale, bundled.** On a productive skeleton, at a
positive charge: for every `𝔰 > 0` the chart `χ^𝔰_γ` maps share vectors onto the proper strictly
positive laws with `ρ(M_Q) < 𝔰`, inverted by the read-off, with solve the discounted expected
charge; the images increase with `𝔰` and exhaust the proper strictly positive laws; at `𝔰 = 1`
the chart and read-off are `Skeleton.chart` and `Skeleton.chartInv`. -/
theorem shareScaleChart_bijection (G : Skeleton V) (hG : G.Productive)
    (γ : G.ProdFun) (hγ : G.IsPositiveCharge γ) :
    (∀ s : ℝ, 0 < s →
      (∀ m' : G.ProdFun, G.IsShareVector m' →
        G.IsProperLaw (G.shareScaleChart γ s m') ∧ G.IsPositiveLaw (G.shareScaleChart γ s m') ∧
        (G.meanMatrix (G.shareScaleChart γ s m')).realRadius < s ∧
        G.shareScaleReadOff γ s (G.shareScaleChart γ s m') = m' ∧
        G.chargedLfp γ (s • m') =
          G.discountedExpectedCharge γ (G.shareScaleChart γ s m') s) ∧
      (∀ Q : G.ProdFun, G.IsProperLaw Q → G.IsPositiveLaw Q →
        (G.meanMatrix Q).realRadius < s →
        G.IsShareVector (G.shareScaleReadOff γ s Q) ∧
        G.shareScaleChart γ s (G.shareScaleReadOff γ s Q) = Q) ∧
      {Q | ∃ m' : G.ProdFun, G.IsShareVector m' ∧ G.shareScaleChart γ s m' = Q} =
        {Q | G.IsProperLaw Q ∧ G.IsPositiveLaw Q ∧ (G.meanMatrix Q).realRadius < s}) ∧
    (∀ s s' : ℝ, 0 < s → s ≤ s' →
      {Q | ∃ m' : G.ProdFun, G.IsShareVector m' ∧ G.shareScaleChart γ s m' = Q} ⊆
        {Q | ∃ m' : G.ProdFun, G.IsShareVector m' ∧ G.shareScaleChart γ s' m' = Q}) ∧
    (∀ Q : G.ProdFun, G.IsProperLaw Q → G.IsPositiveLaw Q →
      ∃ s : ℝ, 0 < s ∧
        Q ∈ {Q | ∃ m' : G.ProdFun, G.IsShareVector m' ∧ G.shareScaleChart γ s m' = Q}) ∧
    G.shareScaleChart γ 1 = G.chart γ ∧ G.shareScaleReadOff γ 1 = G.chartInv γ := by
  refine ⟨fun s hs => ⟨fun m' hm' => shareScaleChart_mem G hG hγ hs hm',
    fun Q hQ hQpos hρ => shareScaleChart_shareScaleReadOff G hγ hQ hQpos hρ,
    image_shareScaleChart G hG hγ hs⟩, fun s s' hs hss' => ?_, fun Q hQ hQpos => ?_,
    funext fun m => shareScaleChart_one G γ m, funext fun Q => shareScaleReadOff_one G γ Q⟩
  · rw [image_shareScaleChart G hG hγ hs,
      image_shareScaleChart G hG hγ (hs.trans_le hss')]
    rintro Q ⟨hQ, hQpos, hρ⟩
    exact ⟨hQ, hQpos, hρ.trans_le hss'⟩
  · have hs : 0 < (G.meanMatrix Q).realRadius + 1 :=
      add_pos_of_nonneg_of_pos (realRadius_nonneg _) one_pos
    refine ⟨_, hs, ?_⟩
    rw [image_shareScaleChart G hG hγ hs]
    exact ⟨hQ, hQpos, lt_add_one _⟩

/-- **All shares pricing a law exceed the block radius somewhere on each component.** On a
productive skeleton, at a positive charge and a strictly positive `Q`: if positive
shares `m` price `Q` (`P_{γ,m} = Q`), then on the component `C` of any rule some `T ∈ C` has
`ρ(M_Q|_C) < ms_T(m)`. -/
theorem exists_componentRadius_lt_shareScale (G : Skeleton V)
    (hG : G.Productive) {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ) {Q : G.ProdFun}
    (hQpos : G.IsPositiveLaw Q) (R : V) {m : G.ProdFun} (hm : G.IsUnnormalizedShares m)
    (hchart : G.chart γ m = Q) :
    ∃ T ∈ Condensation.component G R,
      (G.meanMatrix Q).componentRadius (Condensation.component G R) < G.shareScale m T := by
  have hne : (Condensation.component G R).Nonempty := ⟨R, Condensation.mem_component_self G R⟩
  have hfix :=
    ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hG
  have hpos := UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm hfix
  have h1 : ∀ T, G.chargePerNode γ Q T + (G.meanMatrix Q *ᵥ G.chargedLfp γ m) T =
      G.shareScale m T * G.chargedLfp γ m T := by
    subst hchart
    exact UnnormalizedSharePricing.chargePerNode_add_meanMatrix_mulVec hγ hfix
  have hd := chargePerNode_pos_of_isPositiveLaw hγ hQpos
  have hM : ∀ U S, 0 ≤ G.meanMatrix Q U S := G.meanMatrix_nonneg fun U p => (hQpos U p).le
  obtain ⟨T, hT, hTmax⟩ := Finset.exists_max_image _ (G.shareScale m) hne
  refine ⟨T, hT, Matrix.componentRadius_lt_of_sum_comp_lt hM hne (fun S _ => hpos S)
    fun U hU => ?_⟩
  calc ∑ S ∈ Condensation.component G R, G.meanMatrix Q U S * G.chargedLfp γ m S
      ≤ ∑ S, G.meanMatrix Q U S * G.chargedLfp γ m S :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun S _ _ => mul_nonneg (hM U S) (hpos S).le
    _ = (G.meanMatrix Q *ᵥ G.chargedLfp γ m) U := rfl
    _ < G.shareScale m U * G.chargedLfp γ m U := by linarith [h1 U, hd U]
    _ ≤ G.shareScale m T * G.chargedLfp γ m U :=
        mul_le_mul_of_nonneg_right (hTmax U hU) (hpos U).le

/-- **A subinvariant vector on every component.** At a strictly positive law, the component `C`
of any rule carries `v > 0` on `C` with `Σ_{S∈C} M_Q(T,S)·v(S) ≤ ρ(M_Q|_C)·v(T)` on `C`: a right
Perron vector on a cyclic component, the constant one on an acyclic one (whose block is zero). -/
theorem exists_subinvariant_component {G : Skeleton V} {Q : G.ProdFun}
    (hQpos : G.IsPositiveLaw Q) (R : V) :
    ∃ v : V → ℝ, (∀ T ∈ Condensation.component G R, 0 < v T) ∧
      ∀ T ∈ Condensation.component G R,
        ∑ S ∈ Condensation.component G R, G.meanMatrix Q T S * v S ≤
          (G.meanMatrix Q).componentRadius (Condensation.component G R) * v T := by
  by_cases hac : Condensation.IsAcyclicComponent G R
  · obtain ⟨hC, hnr⟩ := hac
    refine ⟨fun _ => 1, fun _ _ => one_pos, fun T hT => ?_⟩
    rw [hC] at hT ⊢
    rw [Finset.mem_singleton] at hT
    subst hT
    have h0 : G.meanMatrix Q T T = 0 := by
      rw [meanMatrix_apply]
      refine Finset.sum_eq_zero fun p _ => ?_
      have : G.mult T p T = 0 := by
        by_contra h
        exact hnr ⟨p, h⟩
      rw [this, Nat.cast_zero, mul_zero]
    rw [Finset.sum_singleton, h0, zero_mul, mul_one, Matrix.componentRadius_eq]
    exact realRadius_nonneg _
  · have hC : Condensation.component G R ∈ Condensation.cycComponents G :=
      (Condensation.mem_cycComponents G _).2 ⟨R, hac, rfl⟩
    obtain ⟨v, hv, hMv⟩ := exists_isRightPerronVectorOn hQpos hC
    exact ⟨v, hv, fun T hT => (hMv T hT).le⟩

/-- **Shares pricing a law bring the largest share scale within `ε` of the block radius.** On a
skeleton, at a positive charge and a proper strictly positive `Q`: for every rule `R` and `ε > 0`
some positive shares pricing `Q` have `ms_T(m) < ρ(M_Q|_C) + ε` at every `T` of the component `C` of
`R`. -/
theorem exists_shareScale_lt_componentRadius_add (G : Skeleton V)
    {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ) {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hQpos : G.IsPositiveLaw Q) (R : V) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : G.ProdFun, G.IsUnnormalizedShares m ∧ G.chart γ m = Q ∧
      ∀ T ∈ Condensation.component G R,
        G.shareScale m T < (G.meanMatrix Q).componentRadius (Condensation.component G R) + ε := by
  set C := Condensation.component G R with hC_def
  set ρC := (G.meanMatrix Q).componentRadius C with hρC_def
  obtain ⟨v, hv, hMv⟩ := exists_subinvariant_component hQpos R
  have hM : ∀ U S, 0 ≤ G.meanMatrix Q U S := G.meanMatrix_nonneg fun U p => (hQpos U p).le
  have hd := chargePerNode_pos_of_isPositiveLaw hγ hQpos
  set K : V → ℝ := fun T => G.chargePerNode γ Q T + ∑ S, G.meanMatrix Q T S with hK_def
  have hK : ∀ T, 0 ≤ K T := fun T =>
    add_nonneg (hd T).le (Finset.sum_nonneg fun S _ => hM T S)
  set B := ∑ T ∈ C, K T / v T with hB_def
  have hB : 0 ≤ B := Finset.sum_nonneg fun T hT => div_nonneg (hK T) (hv T hT).le
  set t := (B + 1) / ε with ht_def
  have ht : 0 < t := div_pos (by linarith) hε
  have het : ε * t = B + 1 := by rw [ht_def]; field_simp
  set y : V → ℝ := fun S => if S ∈ C then t * v S else 1 with hy_def
  have hy : ∀ S, 0 < y S := fun S => by
    by_cases hS : S ∈ C
    · rw [hy_def]; simp only [if_pos hS]; exact mul_pos ht (hv S hS)
    · rw [hy_def]; simp only [if_neg hS]; exact one_pos
  obtain ⟨hm, -, -, -, hchart⟩ := lawFamily_prices G γ hγ Q hQ hQpos y hy
  refine ⟨_, hm, hchart, fun T hT => ?_⟩
  rw [shareScale_lawFamily G γ Q y T]
  have hyT : y T = t * v T := by rw [hy_def]; simp only [if_pos hT]
  have hterm : ∀ S, G.meanMatrix Q T S * y S ≤
      (if S ∈ C then t * (G.meanMatrix Q T S * v S) else 0) + G.meanMatrix Q T S := fun S => by
    by_cases hS : S ∈ C
    · rw [hy_def]
      simp only [if_pos hS]
      nlinarith [hM T S]
    · rw [hy_def]
      simp only [if_neg hS]
      linarith
  have hMy : (G.meanMatrix Q *ᵥ y) T ≤ t * (ρC * v T) + ∑ S, G.meanMatrix Q T S := by
    calc (G.meanMatrix Q *ᵥ y) T = ∑ S, G.meanMatrix Q T S * y S := rfl
      _ ≤ ∑ S, ((if S ∈ C then t * (G.meanMatrix Q T S * v S) else 0) +
            G.meanMatrix Q T S) := Finset.sum_le_sum fun S _ => hterm S
      _ = t * ∑ S ∈ C, G.meanMatrix Q T S * v S + ∑ S, G.meanMatrix Q T S := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
      _ ≤ t * (ρC * v T) + ∑ S, G.meanMatrix Q T S := by
          gcongr
          exact hMv T hT
  have hvT := hv T hT
  have hKv : K T ≤ B * v T := by
    have h := Finset.single_le_sum (f := fun T => K T / v T)
      (fun i hi => div_nonneg (hK i) (hv i hi).le) hT
    rw [← hB_def] at h
    exact (div_le_iff₀ hvT).1 h
  rw [hyT, div_lt_iff₀ (mul_pos ht hvT)]
  have hexp : (ρC + ε) * (t * v T) = t * (ρC * v T) + (B + 1) * v T := by rw [← het]; ring
  rw [hexp]
  have hKT : K T = G.chargePerNode γ Q T + ∑ S, G.meanMatrix Q T S := rfl
  nlinarith

/-- **The spectral radius as the least share scale, on every component.** On a productive skeleton,
at a positive charge and a proper strictly positive `Q`: any positive shares that price `Q` have, on
the component `C` of each rule, some `T ∈ C` with `ρ(M_Q|_C) < ms_T(m)`; and for every `ε > 0` some
positive shares pricing `Q` keep `ms_T(m) < ρ(M_Q|_C) + ε` on all of `C`. -/
theorem componentRadius_isInf_shareScale (G : Skeleton V) (hG : G.Productive)
    (γ : G.ProdFun) (hγ : G.IsPositiveCharge γ) (Q : G.ProdFun) (hQ : G.IsProperLaw Q)
    (hQpos : G.IsPositiveLaw Q) :
    (∀ R, ∀ m : G.ProdFun, G.IsUnnormalizedShares m → G.chart γ m = Q →
      ∃ T ∈ Condensation.component G R,
        (G.meanMatrix Q).componentRadius (Condensation.component G R) < G.shareScale m T) ∧
    ∀ R, ∀ ε : ℝ, 0 < ε → ∃ m : G.ProdFun, G.IsUnnormalizedShares m ∧ G.chart γ m = Q ∧
      ∀ T ∈ Condensation.component G R,
        G.shareScale m T < (G.meanMatrix Q).componentRadius (Condensation.component G R) + ε :=
  ⟨fun R _ hm hchart => exists_componentRadius_lt_shareScale G hG hγ hQpos R hm hchart,
    fun R _ hε => exists_shareScale_lt_componentRadius_add G hγ hQ hQpos R hε⟩

/-- **A safe law carries shares of share scale above one everywhere.** On a skeleton,
at a positive charge and a proper strictly positive `Q` with `ρ(M_Q) < 1`, some positive
shares pricing `Q` have share scale above one at every rule (the family point at half the law's
expected charge). -/
theorem exists_one_lt_shareScale (G : Skeleton V) {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hQpos : G.IsPositiveLaw Q) (hρ : (G.meanMatrix Q).realRadius < 1) :
    ∃ m : G.ProdFun, G.IsUnnormalizedShares m ∧ G.chart γ m = Q ∧
      ∀ T, 1 < G.shareScale m T := by
  have hsub : G.IsSubcriticalLaw Q := (realRadius_lt_one_iff _).1 hρ
  have hD := ChargedChartBijection.expectedCharge_pos hγ hQ hsub
  have hDaff := ChargedChartBijection.expectedCharge_eq_affine hsub γ
  have hd := chargePerNode_pos_of_isPositiveLaw hγ hQpos
  have hy : ∀ S, 0 < ((2 : ℝ)⁻¹ • G.expectedCharge γ Q) S := fun S => by
    rw [Pi.smul_apply, smul_eq_mul]; exact mul_pos (by norm_num) (hD S)
  obtain ⟨hm, -, -, -, hchart⟩ := lawFamily_prices G γ hγ Q hQ hQpos _ hy
  refine ⟨_, hm, hchart, fun T => ?_⟩
  rw [shareScale_lawFamily G γ Q _ T, mulVec_smul, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, lt_div_iff₀ (by have := hD T; positivity)]
  have hT := congrFun hDaff T
  rw [Pi.add_apply] at hT
  linarith [hd T]

/-- **Safety read off the share scale.** On a productive skeleton, at a positive
charge and a proper strictly positive `Q`: `ρ(M_Q) < 1` exactly when some positive shares of share
scale at most one at every rule price `Q`; when `ρ(M_Q) ≥ 1`, all positive shares pricing `Q`
have share scale above one at a rule whose component has block radius at least one; and when
`ρ(M_Q) < 1`, some positive shares pricing `Q` have share scale above one at every rule at once. -/
theorem realRadius_lt_one_iff_shareScale (G : Skeleton V) (hG : G.Productive)
    (γ : G.ProdFun) (hγ : G.IsPositiveCharge γ) (Q : G.ProdFun) (hQ : G.IsProperLaw Q)
    (hQpos : G.IsPositiveLaw Q) :
    ((G.meanMatrix Q).realRadius < 1 ↔ ∃ m : G.ProdFun, G.IsUnnormalizedShares m ∧
      G.chart γ m = Q ∧ ∀ R, G.shareScale m R ≤ 1) ∧
    (¬ (G.meanMatrix Q).realRadius < 1 → ∀ m : G.ProdFun, G.IsUnnormalizedShares m →
      G.chart γ m = Q → ∃ R, 1 ≤ (G.meanMatrix Q).componentRadius (Condensation.component G R) ∧
        1 < G.shareScale m R) ∧
    ((G.meanMatrix Q).realRadius < 1 → ∃ m : G.ProdFun, G.IsUnnormalizedShares m ∧
      G.chart γ m = Q ∧ ∀ R, 1 < G.shareScale m R) := by
  have hM : ∀ U S, 0 ≤ G.meanMatrix Q U S := G.meanMatrix_nonneg hQ.1
  refine ⟨⟨fun hρ => ?_, ?_⟩, fun hρ m hm hchart => ?_,
    fun hρ => exists_one_lt_shareScale G hγ hQ hQpos hρ⟩
  · have hsub : G.IsSubcriticalLaw Q := (realRadius_lt_one_iff _).1 hρ
    have hsv := ChargedChartBijection.isShareVector_chartInv hγ hQ hQpos hsub
    exact ⟨_, hsv.1, ChargedChartBijection.chart_chartInv hγ hQ hQpos hsub,
      fun R => (shareScale_of_isShareVector hsv).le⟩
  · rintro ⟨m, hm, hchart, hle⟩
    have hfix :=
      ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hG
    have hpos := UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm hfix
    have h1 : ∀ T, G.chargePerNode γ Q T + (G.meanMatrix Q *ᵥ G.chargedLfp γ m) T =
        G.shareScale m T * G.chargedLfp γ m T := by
      subst hchart
      exact UnnormalizedSharePricing.chargePerNode_add_meanMatrix_mulVec hγ hfix
    exact Matrix.realRadius_lt_of_add_mulVec_le hM one_pos
      (chargePerNode_pos_of_isPositiveLaw hγ hQpos) (fun T => (hpos T).le) fun T => by
        rw [h1 T, one_mul]
        exact mul_le_of_le_one_left (hpos T).le (hle T)
  · rcases isEmpty_or_nonempty V with hV | hV
    · exact absurd (by rw [realRadius_eq_zero_of_isEmpty]; exact zero_lt_one) hρ
    obtain ⟨R₀, hR₀⟩ := exists_componentRadius_eq_realRadius hQ.1
    obtain ⟨T, hT, hlt⟩ := exists_componentRadius_lt_shareScale G hG hγ hQpos R₀ hm hchart
    have hCT := Condensation.component_eq_of_mem G hT
    refine ⟨T, ?_, ?_⟩
    · rw [hCT, hR₀]
      exact not_lt.1 hρ
    · rw [hR₀] at hlt
      linarith [not_lt.1 hρ]

end Decidable

end Skeleton

end PricedGrammars
