/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Transpose
public import PricedGrammars.Countable.LawClasses
public import PricedGrammars.Countable.LawRates
public import PricedGrammars.Countable.LeastShareScale
public import PricedGrammars.Witness.CountableSurvivingOutputWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegKernel.LinePathBound
import PricedGrammars.Classical.NonnegKernel.RPositivity
import PricedGrammars.Classical.NonnegKernel.ScaledKernel
import PricedGrammars.Countable.GlobalRateFactorization
import PricedGrammars.Countable.LeastShareScaleByClass

/-!
# The rates of the binary walk family

The binary walk `R_n → ε | ⟨R_{n+1}⟩⟨R_{n+1}⟩ | ⟨R_{n+1}⟩⟨R_{n−1}⟩ | ⟨R_{n−1}⟩⟨R_{n−1}⟩` (`n ∈ ℤ`)
under the walk family `Q_{mw,pw}` (`CountableSkeleton.SurvivingOutputWitness.familyLaw`) has the
mean matrix `M(R_n, R_{n+1}) = mw·pw`, `M(R_n, R_{n−1}) = mw·(1 − pw)`: `mw` times a simple random
walk. For `0 < mw < 2` and `0 < pw < 1`:

* the local rate is `2·mw·√(pw(1 − pw))` at every rule, and the mean matrix is R-null there
  (R-recurrent, so the local rate is not attained, with infinite mean return time);
* the global rate is `mw` at every rule, not attained, and `ρ_∞ = mw`.

At `(mw, pw) = (3/2, 9/10)` the local rate `9/10` lies below the block growth rate `3/2`, which is
the global rate. The family also fills four cells: cell 1 at `(4/5, 1/2)`, cell 3 at `(1, 1/2)`,
cell 6 at `(3/2, 9/10)` and cell 7 at `(3/2, 1/2)`, where the local rate is `3/2`.

## Main results

* `CountableSkeleton.WalkFamilyRatesWitness.meanMatrix_familyLaw_apply` — the mean matrix.
* `CountableSkeleton.WalkFamilyRatesWitness.isIrreducible_meanMatrix_familyLaw` — irreducible.
* `CountableSkeleton.WalkFamilyRatesWitness.localRate_familyLaw` — `ρ_loc = 2·mw·√(pw(1 − pw))`.
* `CountableSkeleton.WalkFamilyRatesWitness.isRNull_familyLaw` — R-null at every rule;
  `CountableSkeleton.WalkFamilyRatesWitness.isRRecurrent_familyLaw` — R-recurrent (not attained).
* `CountableSkeleton.WalkFamilyRatesWitness.globalRate_familyLaw`,
  `CountableSkeleton.WalkFamilyRatesWitness.not_isGlobalRateAttained_familyLaw`,
  `CountableSkeleton.WalkFamilyRatesWitness.boundedSpectralRadius_familyLaw` — `ρ_glob = ρ_∞ = mw`,
  not attained;
  `CountableSkeleton.WalkFamilyRatesWitness.leastShareScale_flooredChargeClass_familyLaw` — the
  least share scale over floored charges is `mw`, not attained.
* `CountableSkeleton.WalkFamilyRatesWitness.localRate_survivingLaw`,
  `CountableSkeleton.WalkFamilyRatesWitness.blockGrowthRate_survivingLaw` — at `(3/2, 9/10)`,
  `ρ_loc = 9/10 < ρ_blk = 3/2`.
* `CountableSkeleton.WalkFamilyRatesWitness.isCell1_familyLaw`,
  `CountableSkeleton.WalkFamilyRatesWitness.isCell3_familyLaw`,
  `CountableSkeleton.WalkFamilyRatesWitness.isCell6_survivingLaw`,
  `CountableSkeleton.WalkFamilyRatesWitness.isCell7_familyLaw_three_halves` — cells 1, 3, 6 and 7;
  `CountableSkeleton.WalkFamilyRatesWitness.localRate_familyLaw_three_halves` — the local rate at
  `(3/2, 1/2)`.

## Modeling decisions

* The upper bound on the local rate is the eigenvector `r^n`, `r = √((1 − pw)/pw)`, with
  eigenvalue `2·mw·√(pw(1 − pw))`; the lower bound and R-recurrence count the paths of length `2k`
  back to a rule (`NonnegKernel.mul_le_convergenceNorm_sq`,
  `NonnegKernel.isRRecurrent_of_choose_mul_pow_le`). R-nullity reads the mean return time as the
  pairing of the right and left first-passage vectors (`NonnegKernel.meanReturnTime_eq_tsum`),
  which are `r^n` and `r^{−n}` by uniqueness at R-recurrence, so the pairing is `Σ_{n ∈ ℤ} 1`.
* The global rate is the radius of the bounded Perron vector `1`.

## Scope

* A witness: one family of laws on one skeleton. The strong local survival of cell 7s at
  `(3/2, 1/2)` is not proved here.

## Tags

witness, countable skeleton, branching random walk, local rate, R-null, global rate, cells
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

open Filter NonnegKernel

namespace PricedGrammars

namespace CountableSkeleton

namespace WalkFamilyRatesWitness

open SurvivingOutputWitness

variable {mw pw : ℝ≥0} (hmw : mw ≤ 2) (hpw : pw ≤ 1)

/-- Every level of the binary walk is nearest-neighbour. -/
theorem isNearestLevel_shift (n : ℤ) : IsNearestLevel (fun _ => shift) n := fun p j h => by
  fin_cases p <;> simp_all [shift, Finsupp.single_apply]
  omega

/-- The mean number of references one level up under the walk family: `mw·pw`. -/
theorem walkMean_one (n : ℤ) :
    walkMean (fun _ => shift) (familyLaw mw pw hmw hpw).rows n 1 = ((mw * pw : ℝ≥0) : ℝ≥0∞) := by
  rw [walkMean, tsum_fintype]
  have h : ∑ p : Fin 4, (familyLaw mw pw hmw hpw).rows n p * (shift p 1 : ℝ≥0∞) =
      ((∑ p : Fin 4, familyRow mw pw p * (shift p 1 : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
    push_cast; rfl
  rw [h]
  congr 1
  simp only [familyRow, shift, Int.reduceNeg, Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero,
    Finsupp.coe_zero, Pi.zero_apply, CharP.cast_eq_zero, mul_zero, Matrix.cons_val_one,
    Finsupp.single_eq_same, Nat.cast_ofNat, zero_add, Matrix.cons_val, Finsupp.coe_add,
    Pi.add_apply, ne_eq, reduceCtorEq, not_false_eq_true, Finsupp.single_eq_of_ne, add_zero,
    Nat.cast_one, mul_one]
  apply NNReal.eq
  push_cast [NNReal.coe_sub hpw]
  ring

/-- The mean number of references one level down under the walk family: `mw·(1 − pw)`. -/
theorem walkMean_neg_one (n : ℤ) :
    walkMean (fun _ => shift) (familyLaw mw pw hmw hpw).rows n (-1) =
      ((mw * (1 - pw) : ℝ≥0) : ℝ≥0∞) := by
  rw [walkMean, tsum_fintype]
  have h : ∑ p : Fin 4, (familyLaw mw pw hmw hpw).rows n p * (shift p (-1) : ℝ≥0∞) =
      ((∑ p : Fin 4, familyRow mw pw p * (shift p (-1) : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
    push_cast; rfl
  rw [h]
  congr 1
  simp only [familyRow, shift, Int.reduceNeg, Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero,
    Finsupp.coe_zero, Pi.zero_apply, CharP.cast_eq_zero, mul_zero, Matrix.cons_val_one, ne_eq,
    reduceCtorEq, not_false_eq_true, Finsupp.single_eq_of_ne, add_zero, Matrix.cons_val,
    Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, zero_add, Nat.cast_one, mul_one,
    Nat.cast_ofNat]
  apply NNReal.eq
  push_cast [NNReal.coe_sub hpw]
  ring

/-- **The mean matrix of the walk family**: `mw·pw` one level up, `mw·(1 − pw)` one level down. -/
theorem meanMatrix_familyLaw_apply (n S : ℤ) :
    binaryWalk.meanMatrix (familyLaw mw pw hmw hpw).rows n S =
      (if S = n + 1 then ((mw * pw : ℝ≥0) : ℝ≥0∞) else 0) +
        (if S = n - 1 then ((mw * (1 - pw) : ℝ≥0) : ℝ≥0∞) else 0) := by
  obtain ⟨j, rfl⟩ : ∃ j, S = n + j := ⟨S - n, by ring⟩
  rw [walk_meanMatrix_apply_add]
  by_cases h1 : j = 1
  · rw [h1, walkMean_one, if_pos rfl, if_neg (by omega), add_zero]
  by_cases h2 : j = -1
  · rw [h2, walkMean_neg_one, if_neg (by omega), if_pos (by ring), zero_add]
  rw [walkMean_eq_zero_of_isNearestLevel (isNearestLevel_shift n) _ ⟨h1, h2⟩,
    if_neg (by omega), if_neg (by omega), add_zero]

/-- The mean matrix of the walk family acting on a vector:
`(M y)(n) = mw·pw·y(n+1) + mw·(1 − pw)·y(n−1)`. -/
theorem meanMatrix_familyLaw_smul_apply (y : ℤ → ℝ≥0∞) (n : ℤ) :
    (binaryWalk.meanMatrix (familyLaw mw pw hmw hpw).rows • y) n =
      ((mw * pw : ℝ≥0) : ℝ≥0∞) * y (n + 1) + ((mw * (1 - pw) : ℝ≥0) : ℝ≥0∞) * y (n - 1) := by
  rw [walk_meanMatrix_smul_apply_of_nearest (isNearestLevel_shift n), walkMean_one,
    walkMean_neg_one]

/-- The transpose of the mean matrix of the walk family acting on a vector:
`(Mᵀ μ)(n) = mw·pw·μ(n−1) + mw·(1 − pw)·μ(n+1)`. -/
theorem transpose_meanMatrix_familyLaw_smul_apply (μ : ℤ → ℝ≥0∞) (n : ℤ) :
    (transpose (binaryWalk.meanMatrix (familyLaw mw pw hmw hpw).rows) • μ) n =
      ((mw * pw : ℝ≥0) : ℝ≥0∞) * μ (n - 1) + ((mw * (1 - pw) : ℝ≥0) : ℝ≥0∞) * μ (n + 1) := by
  rw [smul_apply]
  simp only [transpose_apply, meanMatrix_familyLaw_apply, add_mul, ite_mul, zero_mul]
  rw [ENNReal.tsum_add]
  have e1 : ∀ j : ℤ, (n = j + 1) ↔ (j = n - 1) := fun j => by omega
  have e2 : ∀ j : ℤ, (n = j - 1) ↔ (j = n + 1) := fun j => by omega
  simp only [e1, e2]
  rw [tsum_ite_eq, tsum_ite_eq]

/-- **The mean matrix of the walk family is irreducible** for `0 < mw`, `0 < pw < 1`. -/
theorem isIrreducible_meanMatrix_familyLaw (hmw0 : 0 < mw) (hpw0 : 0 < pw) (hpw1 : pw < 1) :
    (binaryWalk.meanMatrix (familyLaw mw pw hmw hpw).rows).IsIrreducible := by
  refine isIrreducible_of_int (fun n => ?_) (fun n => ?_)
  · rw [meanMatrix_familyLaw_apply, if_pos rfl, if_neg (by omega), add_zero]
    exact ENNReal.coe_ne_zero.2 (mul_pos hmw0 hpw0).ne'
  · rw [meanMatrix_familyLaw_apply, if_neg (by omega), if_pos (by ring), zero_add]
    exact ENNReal.coe_ne_zero.2 (mul_pos hmw0 (tsub_pos_of_lt hpw1)).ne'

/-! ### The local rate -/

/-- The ratio `r = √((1 − pw)/pw)` of the eigenvector `r^n`; it is zero when `mw = 0` or `pw = 0`.
-/
def ratio (mw pw : ℝ≥0) : ℝ≥0 := NNReal.sqrt (mw * (1 - pw)) / NNReal.sqrt (mw * pw)

/-- The value `2·√(mw·pw)·√(mw·(1 − pw)) = 2·mw·√(pw(1 − pw))` of the local rate. -/
theorem two_mul_sqrt_mul_sqrt (mw pw : ℝ≥0) :
    2 * NNReal.sqrt (mw * pw) * NNReal.sqrt (mw * (1 - pw)) =
      2 * mw * NNReal.sqrt (pw * (1 - pw)) := by
  rw [mul_assoc, ← NNReal.sqrt_mul, show mw * pw * (mw * (1 - pw)) = mw ^ 2 * (pw * (1 - pw)) by
    ring, NNReal.sqrt_mul, NNReal.sqrt_sq, mul_assoc]

/-- The vector `r^n` on the levels, `r = √((1 − pw)/pw)`: an eigenvector of the mean matrix of the
walk family for `0 < mw`, `0 < pw < 1` (`meanMatrix_smul_eigenvector`). -/
def eigenvector (mw pw : ℝ≥0) : ℤ → ℝ≥0∞ := fun n => ((ratio mw pw ^ n : ℝ≥0) : ℝ≥0∞)

/-- The vector `r^{−n}` on the levels, `r = √((1 − pw)/pw)`: a left eigenvector of the mean matrix
of the walk family for `0 < mw`, `0 < pw < 1` (`transpose_smul_leftEigenvector`). -/
def leftEigenvector (mw pw : ℝ≥0) : ℤ → ℝ≥0∞ := fun n => ((ratio mw pw ^ (-n) : ℝ≥0) : ℝ≥0∞)

theorem ratio_pos (hmw0 : 0 < mw) (hpw0 : 0 < pw) (hpw1 : pw < 1) : 0 < ratio mw pw := by
  unfold ratio
  have h1 : 0 < mw * (1 - pw) := mul_pos hmw0 (tsub_pos_of_lt hpw1)
  have h2 : 0 < mw * pw := mul_pos hmw0 hpw0
  positivity

/-- The up term of the eigen-equation, for `0 < mw`, `0 < pw` and `r = √((1 − pw)/pw)`:
`mw·pw·r = √(mw·pw)·√(mw·(1 − pw))`. -/
theorem up_mul_ratio (hmw0 : 0 < mw) (hpw0 : 0 < pw) :
    mw * pw * ratio mw pw = NNReal.sqrt (mw * pw) * NNReal.sqrt (mw * (1 - pw)) := by
  have h0 : NNReal.sqrt (mw * pw) ≠ 0 := (NNReal.sqrt_pos.2 (mul_pos hmw0 hpw0)).ne'
  calc mw * pw * ratio mw pw = mw * pw / NNReal.sqrt (mw * pw) * NNReal.sqrt (mw * (1 - pw)) := by
        rw [ratio]; ring
    _ = _ := by
        nth_rw 1 [← NNReal.mul_self_sqrt (mw * pw)]
        rw [mul_div_cancel_right₀ _ h0]

theorem down_mul_inv_ratio (hmw0 : 0 < mw) (hpw1 : pw < 1) :
    mw * (1 - pw) * (ratio mw pw)⁻¹ = NNReal.sqrt (mw * pw) * NNReal.sqrt (mw * (1 - pw)) := by
  have h0 : NNReal.sqrt (mw * (1 - pw)) ≠ 0 :=
    (NNReal.sqrt_pos.2 (mul_pos hmw0 (tsub_pos_of_lt hpw1))).ne'
  calc mw * (1 - pw) * (ratio mw pw)⁻¹
      = mw * (1 - pw) / NNReal.sqrt (mw * (1 - pw)) * NNReal.sqrt (mw * pw) := by
        rw [ratio, inv_div]; ring
    _ = _ := by
        nth_rw 1 [← NNReal.mul_self_sqrt (mw * (1 - pw))]
        rw [mul_div_cancel_right₀ _ h0, mul_comm]

/-- **`r^n` is an eigenvector** of the mean matrix of the walk family for `0 < mw`, `0 < pw < 1` and
`r = √((1 − pw)/pw)`: `M r^· = 2√(mw·pw)√(mw(1 − pw))·r^·`. -/
theorem meanMatrix_smul_eigenvector (hmw0 : 0 < mw) (hpw0 : 0 < pw) (hpw1 : pw < 1) :
    binaryWalk.meanMatrix (familyLaw mw pw hmw hpw).rows • eigenvector mw pw =
      ((2 * NNReal.sqrt (mw * pw) * NNReal.sqrt (mw * (1 - pw)) : ℝ≥0) : ℝ≥0∞) •
        eigenvector mw pw := by
  have hr := (ratio_pos hmw0 hpw0 hpw1).ne'
  funext n
  rw [meanMatrix_familyLaw_smul_apply, Pi.smul_apply, smul_eq_mul]
  simp only [eigenvector]
  rw [zpow_add₀ hr, zpow_sub₀ hr, zpow_one]
  norm_cast
  have h1 := up_mul_ratio hmw0 hpw0 (pw := pw)
  have h2 := down_mul_inv_ratio hmw0 hpw1
  calc mw * pw * (ratio mw pw ^ n * ratio mw pw) +
        mw * (1 - pw) * (ratio mw pw ^ n / ratio mw pw)
      = ratio mw pw ^ n * (mw * pw * ratio mw pw) +
          ratio mw pw ^ n * (mw * (1 - pw) * (ratio mw pw)⁻¹) := by ring
    _ = _ := by rw [h1, h2]; ring

/-- **`r^{−n}` is a left eigenvector** of the mean matrix of the walk family for `0 < mw`,
`0 < pw < 1` and `r = √((1 − pw)/pw)`: `Mᵀ r^{−·} = 2√(mw·pw)√(mw(1 − pw))·r^{−·}`. -/
theorem transpose_smul_leftEigenvector (hmw0 : 0 < mw) (hpw0 : 0 < pw) (hpw1 : pw < 1) :
    transpose (binaryWalk.meanMatrix (familyLaw mw pw hmw hpw).rows) • leftEigenvector mw pw =
      ((2 * NNReal.sqrt (mw * pw) * NNReal.sqrt (mw * (1 - pw)) : ℝ≥0) : ℝ≥0∞) •
        leftEigenvector mw pw := by
  have hr := (ratio_pos hmw0 hpw0 hpw1).ne'
  funext n
  rw [transpose_meanMatrix_familyLaw_smul_apply, Pi.smul_apply, smul_eq_mul]
  simp only [leftEigenvector]
  rw [show -(n - 1) = -n + 1 by ring, show -(n + 1) = -n - 1 by ring, zpow_add₀ hr,
    zpow_sub₀ hr, zpow_one]
  norm_cast
  have h1 := up_mul_ratio hmw0 hpw0 (pw := pw)
  have h2 := down_mul_inv_ratio hmw0 hpw1
  calc mw * pw * (ratio mw pw ^ (-n) * ratio mw pw) +
        mw * (1 - pw) * (ratio mw pw ^ (-n) / ratio mw pw)
      = ratio mw pw ^ (-n) * (mw * pw * ratio mw pw) +
          ratio mw pw ^ (-n) * (mw * (1 - pw) * (ratio mw pw)⁻¹) := by ring
    _ = _ := by rw [h1, h2]; ring

/-- The central binomial return masses of the walk family:
`C(2k, k)·(mw·pw·mw·(1 − pw))^k ≤ M^{2k}(R_n, R_n)`. -/
theorem choose_mul_pow_le_pow_apply_self (k : ℕ) (n : ℤ) :
    ((2 * k).choose k : ℝ≥0∞) * ((mw * pw : ℝ≥0) * (mw * (1 - pw) : ℝ≥0) : ℝ≥0∞) ^ k ≤
      (binaryWalk.meanMatrix (familyLaw mw pw hmw hpw).rows ^ (2 * k)) n n := by
  have he : Function.Injective fun j : ℕ => (j : ℤ) + (n - 2 * k) := fun a b h => by
    simpa using h
  have h := choose_mul_pow_le_pow_apply he
    (K := binaryWalk.meanMatrix (familyLaw mw pw hmw hpw).rows)
    (a := ((mw * pw : ℝ≥0) : ℝ≥0∞)) (b := ((mw * (1 - pw) : ℝ≥0) : ℝ≥0∞))
    (fun j => by
      rw [meanMatrix_familyLaw_apply, if_pos (by push_cast; ring), if_neg (by push_cast; omega),
        add_zero])
    (fun j => by
      rw [meanMatrix_familyLaw_apply, if_neg (by push_cast; omega), if_pos (by push_cast; ring),
        zero_add]) (2 * k) 0 k
  have hn : ((0 + 2 * k : ℕ) : ℤ) + (n - 2 * k) = n := by push_cast; ring
  rw [hn, show 2 * k - k = k by omega, mul_assoc, ← mul_pow] at h
  exact h

variable (mw pw) in
/-- The value of the local rate of the walk family, `2·mw·√(pw(1 − pw))`. -/
def localRateValue : ℝ≥0 := 2 * mw * NNReal.sqrt (pw * (1 - pw))

/-- **The local rate of the walk family** is `2·mw·√(pw(1 − pw))` at every rule, for `0 < mw` and
`0 < pw < 1`. -/
theorem localRate_familyLaw (hmw0 : 0 < mw) (hpw0 : 0 < pw) (hpw1 : pw < 1) (R : ℤ) :
    binaryWalk.localRate (familyLaw mw pw hmw hpw).rows R = localRateValue mw pw := by
  rw [localRate_eq, localRateValue, ← two_mul_sqrt_mul_sqrt]
  have hup : (binaryWalk.meanMatrix (familyLaw mw pw hmw hpw).rows).convergenceNorm R ≤
      ((2 * NNReal.sqrt (mw * pw) * NNReal.sqrt (mw * (1 - pw)) : ℝ≥0) : ℝ≥0∞) :=
    convergenceNorm_le_of_smul_le (meanMatrix_smul_eigenvector hmw hpw hmw0 hpw0 hpw1).le
      (ENNReal.coe_ne_zero.2 (zpow_ne_zero _ (ratio_pos hmw0 hpw0 hpw1).ne')) ENNReal.coe_ne_top
  have hlow := mul_le_convergenceNorm_sq (isIrreducible_meanMatrix_familyLaw hmw hpw hmw0 hpw0 hpw1)
    (fun k => ⟨0, choose_mul_pow_le_pow_apply_self hmw hpw k 0⟩) R
  set t := ((binaryWalk.meanMatrix (familyLaw mw pw hmw hpw).rows).convergenceNorm R).toNNReal
  have ht : ((binaryWalk.meanMatrix (familyLaw mw pw hmw hpw).rows).convergenceNorm R) = t :=
    (ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top hup)).symm
  rw [ht, ENNReal.coe_le_coe] at hup
  rw [ht] at hlow
  rw [ht, ENNReal.coe_inj]
  refine le_antisymm hup ?_
  have h4 : 4 * (mw * pw * (mw * (1 - pw))) ≤ t ^ 2 := by exact_mod_cast hlow
  have hsq : (2 * NNReal.sqrt (mw * pw) * NNReal.sqrt (mw * (1 - pw))) ^ 2 =
      4 * (mw * pw * (mw * (1 - pw))) := by
    rw [mul_pow, mul_pow, NNReal.sq_sqrt, NNReal.sq_sqrt]
    ring
  rw [← hsq] at h4
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h4

/-- **At `(3/2, 1/2)` the local rate of the walk family is `3/2`** at every rule. -/
theorem localRate_familyLaw_three_halves (hmw : (3 / 2 : ℝ≥0) ≤ 2) (hpw : (1 / 2 : ℝ≥0) ≤ 1)
    (R : ℤ) : binaryWalk.localRate (familyLaw (3 / 2) (1 / 2) hmw hpw).rows R =
      ((3 / 2 : ℝ≥0) : ℝ≥0∞) := by
  have h1 : (1 : ℝ≥0) - 1 / 2 = 1 / 2 := by
    rw [tsub_eq_iff_eq_add_of_le hpw]
    norm_num
  rw [localRate_familyLaw hmw hpw (by norm_num) (by norm_num) (by rw [div_lt_one] <;> norm_num),
    localRateValue, h1, NNReal.sqrt_mul_self]
  congr 1
  norm_num

/-- **At `(3/2, 1/2)` the walk family is in cell 7.** -/
theorem isCell7_familyLaw_three_halves (hmw : (3 / 2 : ℝ≥0) ≤ 2) (hpw : (1 / 2 : ℝ≥0) ≤ 1) :
    binaryWalk.IsCell7 (familyLaw (3 / 2) (1 / 2) hmw hpw).rows := fun R => by
  rw [localRate_familyLaw_three_halves hmw hpw R]
  exact ENNReal.one_lt_coe_iff.2 (by rw [one_lt_div] <;> norm_num)

/-- **The walk family is R-recurrent at every rule**: its local rate is not attained, for `0 < mw`
and `0 < pw < 1`. -/
theorem isRRecurrent_familyLaw (hmw0 : 0 < mw) (hpw0 : 0 < pw) (hpw1 : pw < 1) (R : ℤ) :
    (binaryWalk.meanMatrix (familyLaw mw pw hmw hpw).rows).IsRRecurrent R := by
  have hc : ((mw * pw : ℝ≥0) * (mw * (1 - pw) : ℝ≥0) : ℝ≥0) ≠ 0 :=
    mul_ne_zero (mul_pos hmw0 hpw0).ne' (mul_pos hmw0 (tsub_pos_of_lt hpw1)).ne'
  refine isRRecurrent_of_choose_mul_pow_le (c := ((mw * pw : ℝ≥0) * (mw * (1 - pw) : ℝ≥0) : ℝ≥0))
    (by exact_mod_cast hc) ENNReal.coe_ne_top
    (fun k => by exact_mod_cast choose_mul_pow_le_pow_apply_self hmw hpw k R) ?_
  rw [← localRate_eq, localRate_familyLaw hmw hpw hmw0 hpw0 hpw1, localRateValue,
    ← two_mul_sqrt_mul_sqrt]
  norm_cast
  rw [mul_pow, mul_pow, NNReal.sq_sqrt, NNReal.sq_sqrt]
  ring_nf
  exact le_rfl

/-- **The walk family is R-null at every rule**: R-recurrent with infinite mean return time, for
`0 < mw` and `0 < pw < 1`. -/
theorem isRNull_familyLaw (hmw0 : 0 < mw) (hpw0 : 0 < pw) (hpw1 : pw < 1) (R : ℤ) :
    (binaryWalk.meanMatrix (familyLaw mw pw hmw hpw).rows).IsRNull R := by
  set K := binaryWalk.meanMatrix (familyLaw mw pw hmw hpw).rows with hK'
  have hK := isIrreducible_meanMatrix_familyLaw hmw hpw hmw0 hpw0 hpw1
  refine (hK.isRNull_iff 0 R).1 ⟨isRRecurrent_familyLaw hmw hpw hmw0 hpw0 hpw1 0, ?_⟩
  have hrec := isRRecurrent_familyLaw hmw hpw hmw0 hpw0 hpw1 0
  have hρ : K.convergenceNorm 0 =
      ((2 * NNReal.sqrt (mw * pw) * NNReal.sqrt (mw * (1 - pw)) : ℝ≥0) : ℝ≥0∞) := by
    rw [← localRate_eq, localRate_familyLaw hmw hpw hmw0 hpw0 hpw1, localRateValue,
      ← two_mul_sqrt_mul_sqrt]
  have hρtop : K.convergenceNorm 0 ≠ ⊤ := by rw [hρ]; exact ENNReal.coe_ne_top
  have hx : eigenvector mw pw = K.firstPassageVector 0 (K.convergenceNorm 0)⁻¹ := by
    have h := hK.eq_smul_firstPassageVector hρtop hrec (y := eigenvector mw pw)
      (fun i => by simp [eigenvector]) (by rw [hρ]; exact
        (meanMatrix_smul_eigenvector hmw hpw hmw0 hpw0 hpw1).le)
    rwa [show eigenvector mw pw 0 = 1 by simp [eigenvector], one_smul] at h
  have hμ : leftEigenvector mw pw = (transpose K).firstPassageVector 0 (K.convergenceNorm 0)⁻¹ := by
    have h := hK.eq_smul_firstPassageVector_transpose hρtop hrec (μ := leftEigenvector mw pw)
      (fun i => by simp [leftEigenvector]) (by rw [hρ]; exact
        (transpose_smul_leftEigenvector hmw hpw hmw0 hpw0 hpw1).le)
    rwa [show leftEigenvector mw pw 0 = 1 by simp [leftEigenvector], one_smul] at h
  rw [meanReturnTime_eq_tsum hrec, ← hx, ← hμ]
  have hr := (ratio_pos hmw0 hpw0 hpw1).ne'
  have h1 : ∀ i, leftEigenvector mw pw i * eigenvector mw pw i = 1 := fun i => by
    simp only [leftEigenvector, eigenvector]
    norm_cast
    rw [zpow_neg, inv_mul_cancel₀ (zpow_ne_zero i hr)]
  simp only [h1]
  exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

/-! ### The global rate -/

/-- **The bounded Perron vector `1`** of the walk family, with radius `mw`. -/
def boundedPerronVector : (binaryWalk.meanMatrix (familyLaw mw pw hmw hpw).rows).BoundedPerronVector
    where
  radius := mw
  vec := fun _ => 1
  eq := funext fun n => by
    rw [meanMatrix_smul_const_apply, tsum_familyLaw_mul_refCount, Pi.smul_apply, smul_eq_mul]
  lower := ⟨1, one_pos, fun _ => le_rfl⟩
  upper := ⟨1, fun _ => by simp⟩

/-- **The global rate of the walk family is `mw`** at every rule. -/
theorem globalRate_familyLaw (R : ℤ) :
    binaryWalk.globalRate (familyLaw mw pw hmw hpw).rows R = mw :=
  (boundedPerronVector hmw hpw).rowGrowthRate_eq R

/-- **`ρ_∞ = mw`** for the walk family. -/
theorem boundedSpectralRadius_familyLaw :
    binaryWalk.boundedSpectralRadius (familyLaw mw pw hmw hpw).rows = mw :=
  (boundedPerronVector hmw hpw).boundedSpectralRadius_eq

/-- **The global rate of the walk family is not attained**: `Σ_k mw^{−k}·(M^k 𝟙)(R) = Σ_k 1`, for
`0 < mw`. -/
theorem not_isGlobalRateAttained_familyLaw (hmw0 : 0 < mw) (R : ℤ) :
    ¬ binaryWalk.IsGlobalRateAttained (familyLaw mw pw hmw hpw).rows R := by
  rw [isGlobalRateAttained_iff, isRowGrowthRateAttained_iff, ← globalRate_eq,
    globalRate_familyLaw, not_not, PowerSeries.evalENNReal_apply]
  have hc : ∀ n, PowerSeries.coeff n
      (rowSumSeries (binaryWalk.meanMatrix (familyLaw mw pw hmw hpw).rows) R) * (↑mw)⁻¹ ^ n = 1 :=
    fun n => by
      rw [coeff_rowSumSeries, meanMatrix_pow_smul_const (tsum_familyLaw_mul_refCount mw pw hmw hpw),
        mul_one, ← mul_pow, ENNReal.mul_inv_cancel (by exact_mod_cast hmw0.ne') ENNReal.coe_ne_top,
        one_pow]
  simp only [hc]
  exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

/-- **The least share scale over floored charges of the walk family is `mw`, not attained**, for
`0 < mw`, `0 < pw < 1`. -/
theorem leastShareScale_flooredChargeClass_familyLaw (hmw0 : 0 < mw) (hpw0 : 0 < pw)
    (hpw1 : pw < 1) :
    binaryWalk.leastShareScale binaryWalk.flooredChargeClass (familyLaw mw pw hmw hpw).rows = mw ∧
      ¬ binaryWalk.IsLeastShareScaleAttained binaryWalk.flooredChargeClass
        (familyLaw mw pw hmw hpw).rows := by
  have hfin : binaryWalk.HasFiniteProductions := fun _ => (inferInstance : Finite (Fin 4))
  have hirr := isIrreducible_meanMatrix_familyLaw hmw hpw hmw0 hpw0 hpw1
  refine ⟨by rw [leastShareScale_flooredChargeClass_eq_globalRate hfin _ hirr 0,
    globalRate_familyLaw], ?_⟩
  rw [isLeastShareScaleAttained_flooredChargeClass_iff hfin _ hirr (o := 0)
    (by rw [globalRate_familyLaw]; exact ENNReal.coe_ne_top)]
  exact not_isGlobalRateAttained_familyLaw hmw hpw hmw0 0

/-! ### At `(mw, pw) = (3/2, 9/10)` and the cells -/

/-- **At `(3/2, 9/10)` the local rate of the walk family is `9/10`.** -/
theorem localRate_survivingLaw (R : ℤ) :
    binaryWalk.localRate survivingLaw.rows R = 9 / 10 := by
  rw [survivingLaw, localRate_familyLaw _ _ (by norm_num) (by norm_num)
    (by rw [← NNReal.coe_lt_coe]; norm_num), localRateValue]
  have h : NNReal.sqrt (9 / 10 * (1 - 9 / 10)) = 3 / 10 := by
    rw [NNReal.sqrt_eq_iff_eq_sq]
    apply NNReal.eq
    rw [NNReal.coe_mul, NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]
    push_cast
    norm_num
  rw [h]
  norm_num

/-- **At `(3/2, 9/10)` the block growth rate of the walk family is `3/2`**, the global rate
(`globalRate_familyLaw`), above the local rate `9/10` (`localRate_survivingLaw`). -/
theorem blockGrowthRate_survivingLaw (R : ℤ) :
    binaryWalk.blockGrowthRate survivingLaw.rows R = 3 / 2 := by
  have hgen : ∀ n, (binaryWalk.meanMatrix survivingLaw.rows ^ n • (1 : ℤ → ℝ≥0∞)) R ≠ ⊤ := by
    intro n
    rw [show (1 : ℤ → ℝ≥0∞) = fun _ => 1 from rfl, survivingLaw,
      meanMatrix_pow_smul_const (tsum_familyLaw_mul_refCount _ _ _ _)]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) ENNReal.one_ne_top
  have h := globalRate_eq_max_of_pow_smul_ne_top _ hgen
  rw [survivingLaw, globalRate_familyLaw, ← survivingLaw, localRate_survivingLaw] at h
  have h32 : ((3 / 2 : ℝ≥0) : ℝ≥0∞) = 3 / 2 := by
    rw [ENNReal.coe_div (by norm_num)]; norm_num
  rw [h32] at h
  rcases le_total (9 / 10 : ℝ≥0∞) (binaryWalk.blockGrowthRate survivingLaw.rows R) with hle | hle
  · rw [max_eq_right hle] at h
    exact h.symm
  · rw [max_eq_left hle] at h
    exact absurd h (by
      rw [ENNReal.div_eq_div_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
      norm_num)

/-- **Cell 1 for the walk family at `(4/5, 1/2)`**: the global rate `4/5` is below one at every
rule. -/
theorem isCell1_familyLaw :
    binaryWalk.IsCell1 (familyLaw (4 / 5) (1 / 2) (by rw [← NNReal.coe_le_coe]; norm_num)
      (by rw [← NNReal.coe_le_coe]; norm_num)).rows := fun R => by
  rw [globalRate_familyLaw, ← ENNReal.coe_one, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
  norm_num

/-- **Cell 3 for the walk family at `(1, 1/2)`**: the global rate is one and not attained at every
rule, and the law finishes. -/
theorem isCell3_familyLaw :
    binaryWalk.IsCell3 (familyLaw 1 (1 / 2) (by norm_num)
      (by rw [← NNReal.coe_le_coe]; norm_num)).rows := by
  refine ⟨fun R => ⟨by rw [globalRate_familyLaw, ENNReal.coe_one],
    not_isGlobalRateAttained_familyLaw _ _ one_pos R⟩, ?_⟩
  change _ = 1
  rw [extinctionVector_familyLaw one_pos (by norm_num)]
  funext _
  have h21 : (2 : ℝ≥0) - 1 = 1 := by
    rw [show (2 : ℝ≥0) = 1 + 1 by norm_num, add_tsub_cancel_right]
  simp [h21]

/-- **Cell 6 for the walk family at `(3/2, 9/10)`**: global rate `3/2 > 1`, the law does not finish,
local rate `9/10 ≤ 1`. -/
theorem isCell6_survivingLaw : binaryWalk.IsCell6 survivingLaw.rows := by
  refine ⟨fun R => ?_, not_isFinishing_survivingLaw, fun R => ?_⟩
  · rw [survivingLaw, globalRate_familyLaw, ← ENNReal.coe_one, ENNReal.coe_lt_coe,
      ← NNReal.coe_lt_coe]
    norm_num
  · rw [localRate_survivingLaw, ENNReal.div_le_iff (by norm_num) (by norm_num)]
    norm_num

end WalkFamilyRatesWitness

end CountableSkeleton

end PricedGrammars
