/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.RealRadius
public import PricedGrammars.Pricing.PricingOutput
import PricedGrammars.ChargedOperator.ProductionChargePositive
import PricedGrammars.Classical.NonnegMatrix.AffineCertificate

/-!
# The share scale, the discounted expected charge and the chart at a share scale

Unnormalised shares `m` carry, at each rule `R`, a *share scale* `ms_R(m) = Σ_p m_p / n_R`: one
for a share vector, `𝔰` for a share vector scaled by `𝔰`. For a law `Q`, a charge `γ` and a share
scale `𝔰` above the spectral radius of the mean matrix `M_Q`, the *discounted expected charge* is
the resolvent applied to the charge per node, `Γ̄^{γ,𝔰}_Q = (𝔰I − M_Q)⁻¹ d^γ_Q = Σ_k 𝔰^{−(k+1)}
M_Q^k d^γ_Q`, and through a production `Γ̄^{γ,𝔰}_Q(p) = γ(p) + Σ_S c_p(S)·Γ̄^{γ,𝔰}_Q(S)`. The *chart
at share scale `𝔰`* prices a share vector `m′` at the unnormalised shares `𝔰m′`, and its *read-off*
takes a law to `n_R·Q(p|R)·Γ̄^{γ,𝔰}_Q(p) / (𝔰·Γ̄^{γ,𝔰}_Q(R))`. At `𝔰 = 1` these are the expected
charge of the law, the chart and the chart's read-off.

## Main definitions

* `Skeleton.shareScale` — `ms_R(m) = Σ_p m_p / n_R`.
* `Skeleton.discountedExpectedCharge`, `Skeleton.prodChargeAtDiscounted` —
  `Γ̄^{γ,𝔰}_Q` and `Γ̄^{γ,𝔰}_Q(p)`.
* `Skeleton.shareScaleChart` — the chart at share scale `𝔰`, `m′ ↦ P_{γ,𝔰m′}`.
* `Skeleton.shareScaleReadOff` — its read-off, law to shares.

## Main results

* `Skeleton.shareScale_smul_of_isShareVector`, `Skeleton.shareScale_of_isShareVector` — at a rule, a
  share vector scaled by `𝔰` has share scale `𝔰`, and a share vector has share scale one.
* `Skeleton.discountedExpectedCharge_one`, `Skeleton.prodChargeAtDiscounted_one`,
  `Skeleton.shareScaleChart_one`, `Skeleton.shareScaleReadOff_one` — at share scale one the
  objects are `Skeleton.expectedCharge`, `Skeleton.prodChargeAtExpected`, `Skeleton.chart`
  and `Skeleton.chartInv`, with no hypothesis (junk values included).
* `Skeleton.spectralRadius_inv_smul_meanMatrix_lt_one` — at nonnegative rows and
  `ρ(M_Q) < 𝔰`, the spectral radius of `𝔰⁻¹ M_Q` is below one.
* `Skeleton.hasSum_discountedExpectedCharge` — at nonnegative rows and `ρ(M_Q) < 𝔰`, the
  discounted expected charge is the sum of the series `Σ_k 𝔰^{−(k+1)} (M_Q^k d^γ_Q)(R)`.
* `Skeleton.smul_discountedExpectedCharge` — under the same hypotheses, the resolvent equation
  `𝔰·Γ̄^{γ,𝔰}_Q = d^γ_Q + M_Q Γ̄^{γ,𝔰}_Q`.
* `Skeleton.isUnit_smul_one_sub_meanMatrix`, `Skeleton.discountedExpectedCharge_eq_inv_mulVec`
  — under the same hypotheses, `𝔰I − M_Q` is invertible and `Γ̄^{γ,𝔰}_Q = (𝔰I − M_Q)⁻¹ d^γ_Q`.
* `Skeleton.discountedExpectedCharge_pos` — on a skeleton, at a charge positive on
  every production, a proper law and `ρ(M_Q) < 𝔰`, the discounted expected charge is positive.
* `Skeleton.discountedExpectedCharge_nonneg` — at a nonnegative function in place of the charge,
  nonnegative rows and `ρ(M_Q) < 𝔰`, the discounted expected charge is nonnegative.
* `Skeleton.isShareVector_shareScaleReadOff` — on a skeleton, at a charge positive
  on every production, a proper strictly positive law and `ρ(M_Q) < 𝔰`, the read-off at share
  scale `𝔰` is a share vector.

## Modeling decisions

* **Readings, not installations.** Every object here is a function of a charge, shares and a
  law given as data. The discounted expected charge and the read-off measure a law; the chart at a
  share scale is the pricing output of the chart at the unnormalised shares `𝔰m′`. Nothing here
  forms a law from another law or edits a probability row.
* **The share scale is written `s`** in the Lean signatures (`𝔰` in prose).
* **The discounted expected charge is the Neumann series of `𝔰⁻¹ M_Q`.**
  `discountedExpectedCharge γ Q s = s⁻¹ • (s⁻¹ • M_Q).neumannSolve d^γ_Q`. This makes the
  identity with `Skeleton.expectedCharge` at `𝔰 = 1` hold for every law, junk values
  included; the resolvent form `(𝔰I − M_Q)⁻¹ d^γ_Q` is a theorem under `ρ(M_Q) < 𝔰`.
* **"Above the spectral radius"** is `(G.meanMatrix Q).realRadius < s`, the real spectral radius
  read through the complexification (`Matrix.realRadius`); it forces `s > 0`.
* **Hypotheses on the law.** The series, resolvent and invertibility facts use only that the rows
  are nonnegative (`∀ R p, 0 ≤ Q R p`); positivity of the discounted expected charge uses a proper
  law; the share-vector property of the read-off uses a proper strictly positive law.
* **The chart at a share scale reads the from-zero solve**, as `Skeleton.chart` does, and
  inherits its junk value.
* **Division conventions.** `shareScaleReadOff` is `0` where its
  denominator vanishes (Lean's `a / 0 = 0`).

## Scope

* The objects are defined at every share scale; the facts about the discounted expected charge,
  apart from the identities at share scale one, are proved for `ρ(M_Q) < 𝔰` only. Below or at the
  spectral radius the definition carries the junk value of `Matrix.neumannSolve` and no other
  statement is made.
* That the chart at share scale `𝔰` is a bijection from share vectors onto the proper strictly
  positive laws with `ρ(M_Q) < 𝔰`, inverted by its read-off, is not proved here; only that the
  read-off lands in the share vectors.
* No reading of the discounted expected charge by generations of a derivation, no monotonicity or
  limit in `𝔰`, and no statement about the share scale of the shares that price a given law is
  made here.

## Tags

share scale, unnormalised shares, resolvent, discounted expected charge, chart, Neumann series
-/

@[expose] public section

open scoped BigOperators

open Matrix

namespace Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

end Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-! ### The share scale -/

/-- **The share scale** of unnormalised shares `m` at a rule `R`: `ms_R(m) = Σ_p m_p / n_R`, the
shares measured against the production count. The countable library measures shares against one
(`CountableSkeleton.shareScale`); the two agree at the passed shares
(`Skeleton.shareScale_toCountableShares`). -/
noncomputable def shareScale (m : G.ProdFun) (R : V) : ℝ :=
  (∑ p : G.Production R, m R p) / (G.n R : ℝ)

/-- Unfolding the share scale. -/
lemma shareScale_apply (m : G.ProdFun) (R : V) :
    G.shareScale m R = (∑ p : G.Production R, m R p) / (G.n R : ℝ) := rfl

variable {G}

/-- **A share vector scaled by `𝔰` has share scale `𝔰`** at every rule. -/
theorem shareScale_smul_of_isShareVector {m : G.ProdFun} (hm : G.IsShareVector m) (s : ℝ)
    {R : V} : G.shareScale (s • m) R = s := by
  have hn : (G.n R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (G.n_ne_zero R)
  rw [shareScale_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← Finset.mul_sum, hm.2 R, mul_div_cancel_right₀ _ hn]

/-- **A share vector has share scale one** at every rule. -/
theorem shareScale_of_isShareVector {m : G.ProdFun} (hm : G.IsShareVector m) {R : V}
    : G.shareScale m R = 1 := by
  simpa using shareScale_smul_of_isShareVector hm 1

variable (G)

/-! ### The discounted expected charge -/

section Discounted

variable [DecidableEq V]

/-- **The discounted expected charge** of a law `Q` at a charge `γ` and a share scale `𝔰`: the
resolvent applied to the charge per node, `Γ̄^{γ,𝔰}_Q = (𝔰I − M_Q)⁻¹ d^γ_Q = Σ_{k≥0} 𝔰^{−(k+1)}
M_Q^k d^γ_Q`, written as `𝔰⁻¹` times the Neumann solve of `𝔰⁻¹ M_Q` at `d^γ_Q`. JUNK VALUE: it
inherits the junk value `0` of `Matrix.neumannSolve` at every coordinate whose series is not
summable; for `ρ(M_Q) < 𝔰` and nonnegative rows it is the resolvent
(`discountedExpectedCharge_eq_inv_mulVec`). -/
noncomputable def discountedExpectedCharge (γ Q : G.ProdFun) (s : ℝ) : V → ℝ :=
  s⁻¹ • (s⁻¹ • G.meanMatrix Q).neumannSolve (G.chargePerNode γ Q)

/-- **The production charges at the discounted expected charge**
`Γ̄^{γ,𝔰}_Q(p) = γ(p) + Σ_S c_p(S)·Γ̄^{γ,𝔰}_Q(S)`. Inherits the junk value of
`Skeleton.discountedExpectedCharge`. -/
noncomputable def prodChargeAtDiscounted (γ Q : G.ProdFun) (s : ℝ) : G.ProdFun :=
  G.prodChargeFun γ (G.discountedExpectedCharge γ Q s)

/-- Unfolding the production charges at the discounted expected charge. -/
lemma prodChargeAtDiscounted_apply (γ Q : G.ProdFun) (s : ℝ) (R : V)
    (p : G.Production R) :
    G.prodChargeAtDiscounted γ Q s R p
      = γ R p + ∑ S, (G.mult R p S : ℝ) * G.discountedExpectedCharge γ Q s S := rfl

/-- **At share scale one the discounted expected charge is the expected charge**
`Γ̄^γ_Q` of the law, junk values included. -/
@[simp]
theorem discountedExpectedCharge_one (γ Q : G.ProdFun) :
    G.discountedExpectedCharge γ Q 1 = G.expectedCharge γ Q := by
  simp [discountedExpectedCharge, expectedCharge]

/-- At share scale one the production charges at the discounted expected charge are those of the
law. -/
@[simp]
theorem prodChargeAtDiscounted_one (γ Q : G.ProdFun) :
    G.prodChargeAtDiscounted γ Q 1 = G.prodChargeAtExpected γ Q := by
  simp [prodChargeAtDiscounted, prodChargeAtExpected]

variable {G}

/-- For nonnegative rows with `ρ(M_Q) < 𝔰`, the scaled mean matrix `𝔰⁻¹ M_Q` has spectral radius
below one. -/
theorem spectralRadius_inv_smul_meanMatrix_lt_one {Q : G.ProdFun} (hQ : ∀ R p, 0 ≤ Q R p)
    {s : ℝ} (hs : (G.meanMatrix Q).realRadius < s) :
    spectralRadius ℂ ((s⁻¹ • G.meanMatrix Q).map Complex.ofReal) < 1 := by
  have hs0 : 0 < s := lt_of_le_of_lt (realRadius_nonneg _) hs
  rw [← realRadius_lt_one_iff, realRadius_smul_of_nonneg (G.meanMatrix_nonneg hQ)
    (inv_pos.mpr hs0), inv_mul_lt_one₀ hs0]
  exact hs

/-- **The discounted expected charge is the series** `Σ_{k≥0} 𝔰^{−(k+1)} (M_Q^k d^γ_Q)(R)` at
nonnegative rows and a share scale above the spectral radius of `M_Q`. -/
theorem hasSum_discountedExpectedCharge (γ : G.ProdFun) {Q : G.ProdFun}
    (hQ : ∀ R p, 0 ≤ Q R p) {s : ℝ} (hs : (G.meanMatrix Q).realRadius < s) (R : V) :
    HasSum (fun k : ℕ => (s ^ (k + 1))⁻¹ * ((G.meanMatrix Q ^ k) *ᵥ G.chargePerNode γ Q) R)
      (G.discountedExpectedCharge γ Q s R) := by
  have h := (hasSum_neumannSolve (spectralRadius_inv_smul_meanMatrix_lt_one hQ hs)
    (G.chargePerNode γ Q) R).mul_left s⁻¹
  have hf : (fun k : ℕ => (s ^ (k + 1))⁻¹ * ((G.meanMatrix Q ^ k) *ᵥ G.chargePerNode γ Q) R)
      = fun k : ℕ => s⁻¹ * (((s⁻¹ • G.meanMatrix Q) ^ k) *ᵥ G.chargePerNode γ Q) R := by
    funext k
    rw [smul_pow, smul_mulVec, Pi.smul_apply, smul_eq_mul, pow_succ, mul_inv, inv_pow]
    ring
  rw [hf]
  exact h

/-- **The resolvent equation** `𝔰·Γ̄^{γ,𝔰}_Q = d^γ_Q + M_Q Γ̄^{γ,𝔰}_Q`, at nonnegative rows and a
share scale above the spectral radius of `M_Q`. -/
theorem smul_discountedExpectedCharge (γ : G.ProdFun) {Q : G.ProdFun}
    (hQ : ∀ R p, 0 ≤ Q R p) {s : ℝ} (hs : (G.meanMatrix Q).realRadius < s) :
    s • G.discountedExpectedCharge γ Q s
      = G.chargePerNode γ Q + G.meanMatrix Q *ᵥ G.discountedExpectedCharge γ Q s := by
  have hs0 : 0 < s := lt_of_le_of_lt (realRadius_nonneg _) hs
  have h := neumannSolve_affine (spectralRadius_inv_smul_meanMatrix_lt_one hQ hs)
    (G.chargePerNode γ Q)
  rw [discountedExpectedCharge, smul_smul, mul_inv_cancel₀ hs0.ne', one_smul, mulVec_smul]
  rwa [smul_mulVec] at h

/-- **The resolvent exists above the spectral radius**: `𝔰I − M_Q` is invertible at nonnegative
rows and `ρ(M_Q) < 𝔰`. -/
theorem isUnit_smul_one_sub_meanMatrix {Q : G.ProdFun} (hQ : ∀ R p, 0 ≤ Q R p) {s : ℝ}
    (hs : (G.meanMatrix Q).realRadius < s) : IsUnit (s • (1 : Matrix V V ℝ) - G.meanMatrix Q) := by
  have hs0 : 0 < s := lt_of_le_of_lt (realRadius_nonneg _) hs
  have h1 : realRadius (s⁻¹ • G.meanMatrix Q) < 1 := by
    rw [realRadius_lt_one_iff]; exact spectralRadius_inv_smul_meanMatrix_lt_one hQ hs
  have hu := isUnit_one_sub_of_realRadius_lt_one h1
  have heq : s • (1 : Matrix V V ℝ) - G.meanMatrix Q = s • (1 - s⁻¹ • G.meanMatrix Q) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hs0.ne', one_smul]
  rw [heq, Matrix.isUnit_iff_isUnit_det, Matrix.det_smul]
  exact (isUnit_iff_ne_zero.mpr (pow_ne_zero _ hs0.ne')).mul
    ((Matrix.isUnit_iff_isUnit_det _).mp hu)

/-- **The discounted expected charge is the resolvent applied to the charge per node**,
`Γ̄^{γ,𝔰}_Q = (𝔰I − M_Q)⁻¹ d^γ_Q`, at nonnegative rows and `ρ(M_Q) < 𝔰`. -/
theorem discountedExpectedCharge_eq_inv_mulVec (γ : G.ProdFun) {Q : G.ProdFun}
    (hQ : ∀ R p, 0 ≤ Q R p) {s : ℝ} (hs : (G.meanMatrix Q).realRadius < s) :
    G.discountedExpectedCharge γ Q s
      = (s • (1 : Matrix V V ℝ) - G.meanMatrix Q)⁻¹ *ᵥ G.chargePerNode γ Q := by
  have hu := isUnit_smul_one_sub_meanMatrix hQ hs
  have h := smul_discountedExpectedCharge γ hQ hs
  have h2 : (s • (1 : Matrix V V ℝ) - G.meanMatrix Q) *ᵥ G.discountedExpectedCharge γ Q s
      = G.chargePerNode γ Q := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, h, add_sub_cancel_right]
  rw [← h2, mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),
    one_mulVec]

/-- **The discounted expected charge is positive** on a skeleton, at a charge
positive on every production, a proper law and a share scale above the spectral radius of `M_Q`. -/
theorem discountedExpectedCharge_pos {γ Q : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hQ : G.IsProperLaw Q) {s : ℝ}
    (hs : (G.meanMatrix Q).realRadius < s) (R : V) : 0 < G.discountedExpectedCharge γ Q s R := by
  have hs0 : 0 < s := lt_of_le_of_lt (realRadius_nonneg _) hs
  have hM : ∀ i j, 0 ≤ (s⁻¹ • G.meanMatrix Q) i j := fun i j =>
    mul_nonneg (inv_nonneg.mpr hs0.le) (G.meanMatrix_nonneg hQ.1 i j)
  have hd : ∀ j, 0 ≤ G.chargePerNode γ Q j := fun j => (chargePerNode_pos G hγ hQ j).le
  have hN := congrFun (neumannSolve_affine (spectralRadius_inv_smul_meanMatrix_lt_one hQ.1 hs)
    (G.chargePerNode γ Q)) R
  have hMN : 0 ≤ ((s⁻¹ • G.meanMatrix Q) *ᵥ
      (s⁻¹ • G.meanMatrix Q).neumannSolve (G.chargePerNode γ Q)) R :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hM R j) (neumannSolve_nonneg hM hd j)
  have hpos : 0 < (s⁻¹ • G.meanMatrix Q).neumannSolve (G.chargePerNode γ Q) R := by
    rw [hN, Pi.add_apply]
    exact add_pos_of_pos_of_nonneg (chargePerNode_pos G hγ hQ R) hMN
  exact mul_pos (inv_pos.mpr hs0) hpos

/-- The finite discounted expected charge is nonnegative at a nonnegative function in place of the
charge, nonnegative rows `Q` and a share scale above the real radius of `M_Q`. -/
theorem discountedExpectedCharge_nonneg {γ Q : G.ProdFun}
    (hγ : ∀ R p, 0 ≤ γ R p) (hQ : ∀ R p, 0 ≤ Q R p) {s : ℝ}
    (hs : (G.meanMatrix Q).realRadius < s) (R : V) : 0 ≤ G.discountedExpectedCharge γ Q s R := by
  have hs0 : 0 < s := (Matrix.realRadius_nonneg _).trans_lt hs
  rw [discountedExpectedCharge, Pi.smul_apply, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr hs0.le) (Matrix.neumannSolve_nonneg
    (fun i j => mul_nonneg (inv_nonneg.mpr hs0.le) (G.meanMatrix_nonneg hQ i j))
    (fun R => Finset.sum_nonneg fun p _ => mul_nonneg (hQ R p) (hγ R p)) R)

end Discounted

/-! ### The chart at a share scale -/

/-- **The chart at share scale `𝔰`**, shares to law: `m′ ↦ P_{γ,𝔰m′}`, the chart pricing the
unnormalised shares `𝔰m′`. It inherits the junk value of `Skeleton.chart`. -/
noncomputable def shareScaleChart (γ : G.ProdFun) (s : ℝ) (m : G.ProdFun) : G.ProdFun :=
  G.chart γ (s • m)

/-- At share scale one the chart at a share scale is the chart. -/
@[simp]
theorem shareScaleChart_one (γ m : G.ProdFun) : G.shareScaleChart γ 1 m = G.chart γ m := by
  simp [shareScaleChart]

section ReadOff

variable [DecidableEq V]

/-- **The read-off of the chart at share scale `𝔰`**, law to shares:
`m′_p = n_R·Q(p|R)·Γ̄^{γ,𝔰}_Q(p) / (𝔰·Γ̄^{γ,𝔰}_Q(R))`, with `n_R` the number of productions of `R`.
JUNK VALUE: `0` where the denominator vanishes, and it inherits the junk value of
`discountedExpectedCharge`. -/
noncomputable def shareScaleReadOff (γ : G.ProdFun) (s : ℝ) (Q : G.ProdFun) : G.ProdFun :=
  fun R p => (G.n R : ℝ) * Q R p * G.prodChargeAtDiscounted γ Q s R p
    / (s * G.discountedExpectedCharge γ Q s R)

/-- Unfolding the read-off at a share scale. -/
lemma shareScaleReadOff_apply (γ : G.ProdFun) (s : ℝ) (Q : G.ProdFun) (R : V)
    (p : G.Production R) :
    G.shareScaleReadOff γ s Q R p = (G.n R : ℝ) * Q R p * G.prodChargeAtDiscounted γ Q s R p
      / (s * G.discountedExpectedCharge γ Q s R) := rfl

/-- **At share scale one the read-off is the chart's read-off** `Skeleton.chartInv`, junk
values included. -/
@[simp]
theorem shareScaleReadOff_one (γ Q : G.ProdFun) : G.shareScaleReadOff γ 1 Q = G.chartInv γ Q := by
  funext R p
  simp [shareScaleReadOff, chartInv]

variable {G}

/-- **The read-off at a share scale is a share vector**: on a skeleton, at a charge
positive on every production, a proper strictly positive law `Q` and a share scale `𝔰` above the
spectral radius of `M_Q`. -/
theorem isShareVector_shareScaleReadOff {γ Q : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hQ : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q) {s : ℝ}
    (hs : (G.meanMatrix Q).realRadius < s) : G.IsShareVector (G.shareScaleReadOff γ s Q) := by
  have hs0 : 0 < s := lt_of_le_of_lt (realRadius_nonneg _) hs
  have hΓ := discountedExpectedCharge_pos hγ hQ hs
  have hΓp : ∀ R (p : G.Production R), 0 < G.prodChargeAtDiscounted γ Q s R p :=
    fun R p => prodCharge_pos_of_pos_charge hγ (fun S => (hΓ S).le) p
  refine ⟨fun R p => ?_, fun R => ?_⟩
  · have hn : (0 : ℝ) < G.n R := Nat.cast_pos.mpr (G.n_pos R)
    exact div_pos (mul_pos (mul_pos hn (hQpos R p)) (hΓp R p)) (mul_pos hs0 (hΓ R))
  · have hden : s * G.discountedExpectedCharge γ Q s R ≠ 0 := (mul_pos hs0 (hΓ R)).ne'
    have hsum : ∑ p : G.Production R, Q R p * G.prodChargeAtDiscounted γ Q s R p
        = s * G.discountedExpectedCharge γ Q s R := by
      have h := congrFun (smul_discountedExpectedCharge γ hQ.1 hs) R
      rw [Pi.smul_apply, smul_eq_mul, Pi.add_apply] at h
      rw [h]
      exact sum_mul_prodCharge Q γ _ R
    simp only [shareScaleReadOff_apply]
    rw [← Finset.sum_div]
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, hsum, mul_div_assoc, div_self hden, mul_one]

end ReadOff

end Skeleton

end PricedGrammars
