/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.GeometricMixture
public import PricedGrammars.Witness.ChainTruncationWitness
import PricedGrammars.Estimation.PivotUsesJacobian
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.ExpectedChargeSupersolutions

/-!
# Three different segments between two laws

On the one-rule grammar `S → a⟨S⟩ | b` (`ChainTruncationWitness.skeleton`, production `0` the stay
`a⟨S⟩`, production `1` the exit `b`) at the unit charge, the rows of stay `q` are
`(q, 1 − q)`. Between the rows of stay `1/5` and of stay `4/5` there are three natural
midpoints, and they differ:

* the midpoint of their share vectors `(18/25, 32/25)` and `(48/25, 2/25)` prices to stay
  `1 − √0.34`;
* their geometric mixture of order `1/2` has stay `2/5`;
* the law whose expected uses `v_S·Q(p|S)` are the average of theirs has stay `17/25`.

## Main results

* `ThreeSegmentsWitness.expectedCharge_stayRows` — at stay `q ∈ [0, 1)` the expected size is
  `1/(1 − q)`.
* `ThreeSegmentsWitness.chartInv_stayRows` — at stay `q ∈ (0, 1)` the unit-charge share vector is
  `(2q(2 − q), 2(1 − q)²)`.
* `ThreeSegmentsWitness.treeLawVisitation_stayRows` — at stay `q ∈ [0, 1)` the expected visits are
  `1/(1 − q)`.
* `ThreeSegmentsWitness.twoLawPoweredSum_stayRows`,
  `ThreeSegmentsWitness.geometricMixtureRows_stayRows` — the order-`1/2` tree total of the two laws
  is `2/3` and their geometric mixture has stay `2/5`.
* `ThreeSegmentsWitness.three_segments` — the three midpoints above.
* `ThreeSegmentsWitness.isProperLaw_stayRows`, `ThreeSegmentsWitness.isPositiveLaw_stayRows`,
  `ThreeSegmentsWitness.isSubcriticalLaw_stayRows`, `ThreeSegmentsWitness.meanMatrix_stayRows` —
  the rows of stay `q` are proper for `q ∈ [0, 1]`, strictly positive for `q ∈ (0, 1)`,
  subcritical for `q ∈ [0, 1)`, with mean matrix `q`.

## Modeling decisions

* The rows of stay `q` are written as the literal table `fun _ p => if p.val = 0 then q else 1 − q`.
* Shares are read off by `chartInv`, a share vector is priced by `chart`, both at `unitCharge`;
  the geometric mixture is `geometricMixtureRows`, computed from two given row tables, a law named
  by a formula and not the pricing output of a share vector; the expected uses are
  `treeLawVisitation · Q`.

## Scope

* A witness on one hand-built one-rule grammar at the unit charge; nothing here is about other
  grammars.

## Tags

witness, share segment, geometric mixture, expected uses
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace PricedGrammars

namespace ThreeSegmentsWitness

open Skeleton ChainTruncationWitness

/-- The rows of stay `q` on `S → a⟨S⟩ | b` are a proper law for `0 ≤ q ≤ 1`. -/
theorem isProperLaw_stayRows {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    skeleton.IsProperLaw (fun _ p => if p.val = 0 then q else 1 - q) := by
  refine ⟨fun R p => by dsimp only; split_ifs <;> linarith, fun R => ?_⟩
  simp [Fin.sum_univ_two]

/-- The rows of stay `q` on `S → a⟨S⟩ | b` are strictly positive for `0 < q < 1`. -/
theorem isPositiveLaw_stayRows {q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
    skeleton.IsPositiveLaw (fun _ p => if p.val = 0 then q else 1 - q) :=
  fun R p => by dsimp only; split_ifs <;> linarith

/-- The mean matrix of the rows of stay `q` on `S → a⟨S⟩ | b` is the stay probability. -/
theorem meanMatrix_stayRows (q : ℝ) (R S : Fin 1) :
    skeleton.meanMatrix (fun _ p => if p.val = 0 then q else 1 - q) R S = q := by
  simp [meanMatrix_apply]

/-- The rows of stay `q` on `S → a⟨S⟩ | b` are subcritical for `0 ≤ q < 1`. -/
theorem isSubcriticalLaw_stayRows {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
    skeleton.IsSubcriticalLaw (fun _ p => if p.val = 0 then q else 1 - q) := by
  refine isSubcriticalLaw_of_meanMatrix_mulVec_lt (isProperLaw_stayRows h0 h1.le).1
    (d := fun _ => 1) (fun _ => one_pos) fun R => ?_
  simp only [Matrix.mulVec, dotProduct, meanMatrix_stayRows]
  simpa using h1

/-- **The expected size at stay `q`** is `1/(1 − q)`: the expected charge at the unit charge of the
rows of stay `q` on `S → a⟨S⟩ | b`, `0 ≤ q < 1`. -/
theorem expectedCharge_stayRows {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
    skeleton.expectedCharge skeleton.unitCharge (fun _ p => if p.val = 0 then q else 1 - q) =
      fun _ => 1 / (1 - q) := by
  refine (((skeleton.affine_iff_eq_expectedCharge (isSubcriticalLaw_stayRows h0 h1)) _).1
    fun R => ?_).symm
  have h : (1 - q) ≠ 0 := by linarith
  simp only [Matrix.mulVec, dotProduct, meanMatrix_stayRows]
  simp [chargePerNode_apply, unitCharge, Fin.sum_univ_two]
  field_simp
  ring

/-- **The shares of the rows of stay `q`** on `S → a⟨S⟩ | b` at the unit charge are
`(2q(2 − q), 2(1 − q)²)`, for `0 < q < 1`. -/
theorem chartInv_stayRows {q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
    skeleton.chartInv skeleton.unitCharge (fun _ p => if p.val = 0 then q else 1 - q) =
      fun _ p => if p.val = 0 then 2 * q * (2 - q) else 2 * (1 - q) ^ 2 := by
  funext R p
  have h : (1 - q) ≠ 0 := by linarith
  rw [chartInv_apply, prodChargeAtExpected_apply, expectedCharge_stayRows h0.le h1]
  have hn : skeleton.n R = 2 := rfl
  rw [hn]
  fin_cases p
  · simp [unitCharge]
    field_simp
    ring
  · simp [unitCharge]
    field_simp

/-- The product of the square roots of two nonnegative numbers whose product is `c²`, `c ≥ 0`,
is `c`. -/
theorem rpow_half_mul_rpow_half {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a * b = c ^ 2) : a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ) = c := by
  rw [← Real.mul_rpow ha hb, h, show (1 / 2 : ℝ) = ((2 : ℕ) : ℝ)⁻¹ by norm_num,
    Real.pow_rpow_inv_natCast hc (by norm_num)]

/-- **The tree total of the geometric mixture of order `1/2`** of the rows of stay `1/5` and of stay
`4/5` on `S → a⟨S⟩ | b` is `Σ_k (2/5)^{k+1} = 2/3`. -/
theorem twoLawPoweredSum_stayRows (R : Fin 1) :
    skeleton.twoLawPoweredSum (fun _ p => if p.val = 0 then (1 / 5 : ℝ) else 1 - 1 / 5)
      (fun _ p => if p.val = 0 then (4 / 5 : ℝ) else 1 - 4 / 5) (1 / 2) R =
      ENNReal.ofReal (2 / 3) := by
  obtain rfl : R = 0 := Subsingleton.elim R 0
  rw [twoLawPoweredSum_eq, ← (Equiv.ofBijective _ bijective_chainDeriv).tsum_eq]
  simp only [Equiv.ofBijective_apply, prob_chainDeriv, Fin.val_zero, Fin.val_one,
    ↓reduceIte, one_ne_zero]
  rw [tsum_congr (g := fun k : ℕ => ENNReal.ofReal ((2 / 5 : ℝ) ^ k * (2 / 5))) fun k => ?_]
  · rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _),
      tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  · rw [if_pos (by positivity), ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
    congr 1
    refine rpow_half_mul_rpow_half (by positivity) (by positivity) (by positivity) ?_
    rw [show (1 / 5 : ℝ) ^ k * (1 - 1 / 5) * ((4 / 5) ^ k * (1 - 4 / 5)) =
        ((1 / 5) * (4 / 5)) ^ k * (4 / 25) by rw [mul_pow]; ring,
      show ((2 / 5 : ℝ) ^ k * (2 / 5)) ^ 2 = ((2 / 5) ^ 2) ^ k * (2 / 5) ^ 2 by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k 2]]
    norm_num

/-- **The geometric mixture of order `1/2`** of the rows of stay `1/5` and of stay `4/5` on
`S → a⟨S⟩ | b` is the rows of stay `2/5`. -/
theorem geometricMixtureRows_stayRows :
    skeleton.geometricMixtureRows (fun _ p => if p.val = 0 then (1 / 5 : ℝ) else 1 - 1 / 5)
      (fun _ p => if p.val = 0 then (4 / 5 : ℝ) else 1 - 4 / 5) (1 / 2) =
      fun _ p => if p.val = 0 then (2 / 5 : ℝ) else 1 - 2 / 5 := by
  funext R p
  rw [geometricMixtureRows_apply, geometricMixtureWeights_apply, Fin.prod_univ_one,
    twoLawPoweredSum_stayRows, twoLawPoweredSum_stayRows, ENNReal.toReal_ofReal (by norm_num),
    show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
  fin_cases p
  · simp only [↓reduceIte]
    rw [if_pos (by norm_num), rpow_half_mul_rpow_half (by norm_num) (by norm_num)
      (c := 2 / 5) (by norm_num) (by norm_num)]
    norm_num
  · simp only [one_ne_zero, ↓reduceIte]
    rw [if_pos (by norm_num), rpow_half_mul_rpow_half (by norm_num) (by norm_num)
      (c := 2 / 5) (by norm_num) (by norm_num)]
    norm_num

/-- **The expected visits at stay `q`**: the rows of stay `q` on `S → a⟨S⟩ | b`, `0 ≤ q < 1`, visit
the rule `1/(1 − q)` times in expectation. -/
theorem treeLawVisitation_stayRows {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) (R : Fin 1) :
    skeleton.treeLawVisitation (fun _ p => if p.val = 0 then q else 1 - q) 0 R = 1 / (1 - q) := by
  have h := congrFun (treeLawVisitation_eq_add_mulVec (isSubcriticalLaw_stayRows h0 h1) 0) R
  obtain rfl : R = 0 := Subsingleton.elim R 0
  simp only [Pi.add_apply, Pi.single_eq_same, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    meanMatrix_stayRows, Fin.sum_univ_one] at h
  have hq : (1 - q) ≠ 0 := by linarith
  field_simp
  linarith

/-- **Three different segments.** On `S → a⟨S⟩ | b` at the unit charge, between the rows of stay
`1/5` and of stay `4/5` (shares `(18/25, 32/25)` and `(48/25, 2/25)`): the share midpoint
`(33/25, 17/25)` prices to stay `1 − √0.34`; the geometric mixture of order `1/2` has stay `2/5`;
and the rows of stay `17/25` have the averaged expected uses, the expected visits of the rule times
the probability of the production. -/
theorem three_segments :
    skeleton.chartInv skeleton.unitCharge
        (fun _ p => if p.val = 0 then (1 / 5 : ℝ) else 1 - 1 / 5) =
      (fun _ p => if p.val = 0 then 18 / 25 else 32 / 25) ∧
    skeleton.chartInv skeleton.unitCharge
        (fun _ p => if p.val = 0 then (4 / 5 : ℝ) else 1 - 4 / 5) =
      (fun _ p => if p.val = 0 then 48 / 25 else 2 / 25) ∧
    skeleton.chart skeleton.unitCharge (fun _ p => if p.val = 0 then 33 / 25 else 17 / 25) =
      (fun _ p => if p.val = 0 then 1 - Real.sqrt 0.34 else 1 - (1 - Real.sqrt 0.34)) ∧
    skeleton.geometricMixtureRows (fun _ p => if p.val = 0 then (1 / 5 : ℝ) else 1 - 1 / 5)
        (fun _ p => if p.val = 0 then (4 / 5 : ℝ) else 1 - 4 / 5) (1 / 2) =
      (fun _ p => if p.val = 0 then (2 / 5 : ℝ) else 1 - 2 / 5) ∧
    ∀ R (p : skeleton.Production R),
      skeleton.treeLawVisitation (fun _ p => if p.val = 0 then (17 / 25 : ℝ) else 1 - 17 / 25) 0 R *
          (if p.val = 0 then (17 / 25 : ℝ) else 1 - 17 / 25) =
        (skeleton.treeLawVisitation (fun _ p => if p.val = 0 then (1 / 5 : ℝ) else 1 - 1 / 5) 0 R *
            (if p.val = 0 then (1 / 5 : ℝ) else 1 - 1 / 5) +
          skeleton.treeLawVisitation (fun _ p => if p.val = 0 then (4 / 5 : ℝ) else 1 - 4 / 5) 0 R *
            (if p.val = 0 then (4 / 5 : ℝ) else 1 - 4 / 5)) / 2 := by
  have hr0 : 0 < Real.sqrt 0.34 := Real.sqrt_pos.2 (by norm_num)
  have hr1 : Real.sqrt 0.34 < 1 := by
    rw [Real.sqrt_lt' one_pos]
    norm_num
  have hrr : Real.sqrt 0.34 ^ 2 = 0.34 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, geometricMixtureRows_stayRows, fun R p => ?_⟩
  · rw [chartInv_stayRows (by norm_num) (by norm_num)]
    funext R p
    norm_num
  · rw [chartInv_stayRows (by norm_num) (by norm_num)]
    funext R p
    norm_num
  · have hm : (fun (_ : Fin 1) (p : Fin 2) => if p.val = 0 then (33 / 25 : ℝ) else 17 / 25) =
        skeleton.chartInv skeleton.unitCharge
          (fun _ p => if p.val = 0 then 1 - Real.sqrt 0.34 else 1 - (1 - Real.sqrt 0.34)) := by
      rw [chartInv_stayRows (by linarith) (by linarith)]
      funext R p
      split_ifs
      · nlinarith
      · nlinarith
    rw [hm]
    exact ChargedChartBijection.chart_chartInv (fun _ _ => one_pos)
      (isProperLaw_stayRows (by linarith) (by linarith))
      (isPositiveLaw_stayRows (by linarith) (by linarith))
      (isSubcriticalLaw_stayRows (by linarith) (by linarith))
  · rw [treeLawVisitation_stayRows (by norm_num) (by norm_num),
      treeLawVisitation_stayRows (by norm_num) (by norm_num),
      treeLawVisitation_stayRows (by norm_num) (by norm_num)]
    split_ifs <;> norm_num

end ThreeSegmentsWitness

end PricedGrammars
