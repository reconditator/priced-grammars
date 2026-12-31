/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableWalkFamilyRatesWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.OneClassShareScaleReadOff
import PricedGrammars.Countable.RootProductionMass

/-!
# A branching walk on the integers with two thresholds

The binary walk `R_n → ε | ⟨R_{n+1}⟩⟨R_{n+1}⟩ | ⟨R_{n+1}⟩⟨R_{n−1}⟩ | ⟨R_{n−1}⟩⟨R_{n−1}⟩` (`n ∈ ℤ`)
under the law `(3/8, 2/5, 1/5, 1/40)` at every level: the walk family
`CountableSkeleton.SurvivingOutputWitness.familyLaw` at `(mw, pw) = (5/4, 4/5)`. Its mean matrix
is `M(R_n, R_{n+1}) = 1`, `M(R_n, R_{n−1}) = 1/4`. Two thresholds sit apart:

* the local rate is one, not attained (R-null), with the harmonic vector `2^{−n}` and the left
  eigenvector `2^n`, whose pairing is infinite;
* every node has `0` or `2` children, `5/4` on average, so the generation sizes have mean
  `(5/4)^k`, the global rate is `5/4`, not attained, the law is lumpable with one class of mean
  `5/4`, and it finishes with probability `3/5` only (cell 6).

The read-off at share scale `𝔰 > 5/4` at a constant charge is `Q(p)·(𝔰 − 5/4 + |p|)/𝔰`; at every
charge with a floor and a bound it tends, as `𝔰 ↓ 5/4`, to the size-biased row
`Q(p)·|p|/(5/4) = (0, 16/25, 8/25, 1/25)`, the dial limit at every rule. The root production given a
node at depth `k` tends to the same row, and the root production given survival is that row
exactly. The family point of the harmonic vector `2^{−n}` at the zero function in place of the
charge is the different row `(0, 2/5, 1/2, 1/10)`, read at the local rate.

## Main definitions

* `CountableSkeleton.BranchingWalkWallWitness.law` — the law `(3/8, 2/5, 1/5, 1/40)`.
* `CountableSkeleton.BranchingWalkWallWitness.dialLimitRow` — `(0, 16/25, 8/25, 1/25)`.
* `CountableSkeleton.BranchingWalkWallWitness.harmonicRow` — `(0, 2/5, 1/2, 1/10)`.

## Main results

* `CountableSkeleton.BranchingWalkWallWitness.meanMatrix_law_apply` — the mean matrix.
* `CountableSkeleton.BranchingWalkWallWitness.localRate_law`,
  `CountableSkeleton.BranchingWalkWallWitness.isRNull_law` — local rate one, R-null.
* `CountableSkeleton.BranchingWalkWallWitness.meanMatrix_smul_eigenvector_law`,
  `CountableSkeleton.BranchingWalkWallWitness.transpose_smul_leftEigenvector_law`,
  `CountableSkeleton.BranchingWalkWallWitness.eigenvector_law`,
  `CountableSkeleton.BranchingWalkWallWitness.leftEigenvector_law` — `2^{−n}` and `2^n` are the
  right and left eigenvectors at the local rate.
* `CountableSkeleton.BranchingWalkWallWitness.tsum_leftEigenvector_law_mul_eq_top`,
  `CountableSkeleton.BranchingWalkWallWitness.tsum_leftEigenvector_mul_eigenvector_law` — the left
  eigenvector `2^n` pairs to `∞` with every vector bounded below by a positive number and with
  `2^{−n}`; `CountableSkeleton.BranchingWalkWallWitness.transpose_smul_left_globalRate_law` — the
  left eigenvectors `𝟙` and `4^n` at the global rate are not summable either.
* `CountableSkeleton.BranchingWalkWallWitness.globalRate_law`,
  `CountableSkeleton.BranchingWalkWallWitness.boundedSpectralRadius_law`,
  `CountableSkeleton.BranchingWalkWallWitness.not_isGlobalRateAttained_law`,
  `CountableSkeleton.BranchingWalkWallWitness.meanMatrix_pow_smul_one_law` — `ρ_glob = ρ_∞ = 5/4`,
  not attained; the generation means `(5/4)^k`.
* `CountableSkeleton.BranchingWalkWallWitness.extinctionVector_law`,
  `CountableSkeleton.BranchingWalkWallWitness.one_sub_extinctionVector_law`,
  `CountableSkeleton.BranchingWalkWallWitness.isCell6_law` — finishes with probability `3/5`,
  survives with probability `2/5`, cell 6.
* `CountableSkeleton.BranchingWalkWallWitness.isLumpable_law`,
  `CountableSkeleton.BranchingWalkWallWitness.lumpedMeanMatrix_law` — lumpable with one class of
  mean `5/4`.
* `CountableSkeleton.BranchingWalkWallWitness.shareScaleReadOff_law` — the read-off at a constant
  charge `c > 0` and `𝔰 ∈ (5/4, ∞)`.
* `CountableSkeleton.BranchingWalkWallWitness.tendsto_shareScaleReadOff_law` — at every charge with
  a floor and a bound the read-off tends to `Q(p)·|p|/(5/4)` as `𝔰 ↓ 5/4`;
  `CountableSkeleton.BranchingWalkWallWitness.tendsto_shareScaleReadOff_const_law` — the same at a
  constant charge, as the dial limit.
* `CountableSkeleton.BranchingWalkWallWitness.tendsto_rootProduction_depth_law`,
  `CountableSkeleton.BranchingWalkWallWitness.rootProduction_survival_law` — the root production
  given a node at depth `k + 1` tends to the dial limit; given survival it is the dial limit.
* `CountableSkeleton.BranchingWalkWallWitness.lawFamily_zero_eigenvector_law`,
  `CountableSkeleton.BranchingWalkWallWitness.dialLimitRow_ne_harmonicRow` — the family point of
  `2^{−n}` at the zero function in place of the charge is `(0, 2/5, 1/2, 1/10)`, which is not the
  dial limit.

## Modeling decisions

* The productions are ordered `ε`, `⟨R_{n+1}⟩⟨R_{n+1}⟩`, `⟨R_{n+1}⟩⟨R_{n−1}⟩`,
  `⟨R_{n−1}⟩⟨R_{n−1}⟩`, as in `CountableSkeleton.SurvivingOutputWitness.shift`; the terminal
  production comes first.
* The eigenvector at the local rate is the walk family's `r^n` with `r = 1/2`
  (`CountableSkeleton.WalkFamilyRatesWitness.eigenvector`); the bounded Perron vector of the mean
  matrix is the constant `1` at radius `5/4`
  (`CountableSkeleton.WalkFamilyRatesWitness.boundedPerronVector`), so the size-biased row with
  respect to the bounded Perron vector is the dial limit.
* "Given a node at depth `k + 1`" is read through the finite derivations: the root choice `p` less
  the derivations with root `p` of height at most `k + 1`, over one less the derivations of height
  at most `k + 1` (`CountableSkeleton.tsum_indicator_root_height_le_derivMass`); "given survival"
  likewise with all finite derivations.
* The wall at a floored charge is reached through the scaled discounted expected charge
  `(𝔰 − 5/4)·Γ̄^{γ,𝔰}`, which lies between the floor and the bound and whose increments between
  neighbouring levels are at most `(4/3)(𝔰 − 5/4)` times the bound.

## Scope

* A witness: one law on one skeleton. The decimal values of the read-off at particular share
  scales are not stated; the closed form `Q(p)·(𝔰 − 5/4 + |p|)/𝔰` is.
* The closure of the safe laws in the product topology is not treated here; only the rates and
  the cell of this law are.
* No law on infinite derivations is used: the conditional root productions are ratios of masses of
  finite derivations.

## Tags

witness, countable skeleton, branching random walk, local rate, global rate, dial limit,
read-off, size-biased law, lumpable
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

open Filter Topology NonnegKernel

namespace PricedGrammars

namespace CountableSkeleton

namespace BranchingWalkWallWitness

open SurvivingOutputWitness WalkFamilyRatesWitness

theorem mw_le_two : (5 / 4 : ℝ≥0) ≤ 2 := by rw [← NNReal.coe_le_coe]; norm_num

theorem pw_le_one : (4 / 5 : ℝ≥0) ≤ 1 := by rw [← NNReal.coe_le_coe]; norm_num

theorem mw_pos : (0 : ℝ≥0) < 5 / 4 := by norm_num

theorem pw_pos : (0 : ℝ≥0) < 4 / 5 := by norm_num

theorem pw_lt_one : (4 / 5 : ℝ≥0) < 1 := by rw [← NNReal.coe_lt_coe]; norm_num

/-- **The branching walk law**: the walk family at `(mw, pw) = (5/4, 4/5)`, the row
`(3/8, 2/5, 1/5, 1/40)` on `ε`, `⟨R_{n+1}⟩⟨R_{n+1}⟩`, `⟨R_{n+1}⟩⟨R_{n−1}⟩`, `⟨R_{n−1}⟩⟨R_{n−1}⟩` at
every level. -/
def law : binaryWalk.ProperLaw := familyLaw (5 / 4) (4 / 5) mw_le_two pw_le_one

/-- The row of the branching walk law. -/
theorem familyRow_law : familyRow (5 / 4) (4 / 5) = ![3 / 8, 2 / 5, 1 / 5, 1 / 40] := by
  have h2 : (5 / 4 / 2 : ℝ≥0) ≤ 1 := by rw [← NNReal.coe_le_coe]; norm_num
  funext p
  apply NNReal.eq
  fin_cases p <;>
    simp only [familyRow, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val, NNReal.coe_sub pw_le_one, NNReal.coe_sub h2, NNReal.coe_mul, NNReal.coe_div,
      NNReal.coe_pow, NNReal.coe_one, NNReal.coe_ofNat] <;> norm_num

theorem law_rows (n : ℤ) (p : Fin 4) :
    law.rows n p = ((![3 / 8, 2 / 5, 1 / 5, 1 / 40] : Fin 4 → ℝ≥0) p : ℝ≥0∞) := by
  rw [law, familyLaw_rows, familyRow_law]

/-- **The branching walk law is strictly positive.** -/
theorem isPositiveLaw_law : IsPositiveLaw law :=
  isPositiveLaw_familyLaw mw_pos (by rw [← NNReal.coe_lt_coe]; norm_num) pw_pos pw_lt_one

theorem coe_five_fourths : ((5 / 4 : ℝ≥0) : ℝ≥0∞) = 5 / 4 := by
  rw [ENNReal.coe_div (by norm_num)]; norm_num

/-- **One mean number of references `5/4`** at every rule. -/
theorem tsum_law_mul_refCount (n : ℤ) :
    ∑' p, law.rows n p * binaryWalk.refCount (R := n) p = 5 / 4 := by
  rw [law, tsum_familyLaw_mul_refCount, coe_five_fourths]

theorem mw_mul_pw : (5 / 4 * (4 / 5) : ℝ≥0) = 1 := by
  apply NNReal.eq; push_cast; norm_num

theorem mw_mul_one_sub_pw : (5 / 4 * (1 - 4 / 5) : ℝ≥0) = 4⁻¹ := by
  apply NNReal.eq; push_cast [NNReal.coe_sub pw_le_one]; norm_num

/-- **The mean matrix**: `M(R_n, R_{n+1}) = 1`, `M(R_n, R_{n−1}) = 1/4`. -/
theorem meanMatrix_law_apply (n S : ℤ) :
    binaryWalk.meanMatrix law.rows n S =
      (if S = n + 1 then 1 else 0) + (if S = n - 1 then 4⁻¹ else 0) := by
  rw [law, meanMatrix_familyLaw_apply, mw_mul_pw, mw_mul_one_sub_pw]
  simp [ENNReal.coe_inv]

/-- The mean matrix acting on a vector: `(M y)(n) = y(n+1) + y(n−1)/4`. -/
theorem meanMatrix_law_smul_apply (y : ℤ → ℝ≥0∞) (n : ℤ) :
    (binaryWalk.meanMatrix law.rows • y) n = y (n + 1) + 4⁻¹ * y (n - 1) := by
  rw [law, meanMatrix_familyLaw_smul_apply, mw_mul_pw, mw_mul_one_sub_pw]
  simp [ENNReal.coe_inv]

/-- The transpose acting on a vector: `(Mᵀ μ)(n) = μ(n−1) + μ(n+1)/4`. -/
theorem transpose_meanMatrix_law_smul_apply (μ : ℤ → ℝ≥0∞) (n : ℤ) :
    (transpose (binaryWalk.meanMatrix law.rows) • μ) n = μ (n - 1) + 4⁻¹ * μ (n + 1) := by
  rw [law, transpose_meanMatrix_familyLaw_smul_apply, mw_mul_pw, mw_mul_one_sub_pw]
  simp [ENNReal.coe_inv]

theorem one_add_inv_four : (1 : ℝ≥0∞) + 4⁻¹ = 5 / 4 := by
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness), ENNReal.toReal_add
    (by finiteness) (by finiteness), ENNReal.toReal_inv, ENNReal.toReal_div]
  norm_num

/-! ### The local rate one, and its eigenvectors -/

theorem sqrt_inv_four : NNReal.sqrt 4⁻¹ = 2⁻¹ := by
  rw [NNReal.sqrt_inv, NNReal.sqrt_eq_iff_eq_sq.2 (by norm_num : (4 : ℝ≥0) = 2 ^ 2)]

/-- The local rate's value `2·(5/4)·√((4/5)(1/5)) = 1`. -/
theorem localRateValue_law : localRateValue (5 / 4) (4 / 5) = 1 := by
  have h : NNReal.sqrt (4 / 5 * (1 - 4 / 5)) = 2 / 5 := by
    rw [NNReal.sqrt_eq_iff_eq_sq]
    apply NNReal.eq
    rw [NNReal.coe_mul, NNReal.coe_sub pw_le_one]
    push_cast
    norm_num
  rw [localRateValue, h]
  apply NNReal.eq
  push_cast
  norm_num

/-- **The local rate is one** at every rule. -/
theorem localRate_law (R : ℤ) : binaryWalk.localRate law.rows R = 1 := by
  rw [law, localRate_familyLaw mw_le_two pw_le_one mw_pos pw_pos pw_lt_one, localRateValue_law,
    ENNReal.coe_one]

/-- **The mean matrix is R-recurrent** at every rule. -/
theorem isRRecurrent_law (R : ℤ) : (binaryWalk.meanMatrix law.rows).IsRRecurrent R :=
  isRRecurrent_familyLaw mw_le_two pw_le_one mw_pos pw_pos pw_lt_one R

/-- **The mean matrix is R-null** at every rule. -/
theorem isRNull_law (R : ℤ) : (binaryWalk.meanMatrix law.rows).IsRNull R :=
  isRNull_familyLaw mw_le_two pw_le_one mw_pos pw_pos pw_lt_one R

/-- **The mean matrix is irreducible.** -/
theorem isIrreducible_meanMatrix_law : (binaryWalk.meanMatrix law.rows).IsIrreducible :=
  isIrreducible_meanMatrix_familyLaw mw_le_two pw_le_one mw_pos pw_pos pw_lt_one

theorem ratio_law : ratio (5 / 4) (4 / 5) = 2⁻¹ := by
  rw [ratio, mw_mul_one_sub_pw, mw_mul_pw, NNReal.sqrt_one, div_one, sqrt_inv_four]

/-- The eigenvector `r^n` of the walk family is `2^{−n}` here. -/
theorem eigenvector_law (n : ℤ) :
    eigenvector (5 / 4) (4 / 5) n = (((2 : ℝ≥0) ^ (-n) : ℝ≥0) : ℝ≥0∞) := by
  rw [eigenvector, ratio_law, inv_zpow', zpow_neg]

/-- The left eigenvector `r^{−n}` of the walk family is `2^n` here. -/
theorem leftEigenvector_law (n : ℤ) :
    leftEigenvector (5 / 4) (4 / 5) n = (((2 : ℝ≥0) ^ n : ℝ≥0) : ℝ≥0∞) := by
  rw [leftEigenvector, ratio_law, inv_zpow', neg_neg]

theorem eigenvalue_law :
    2 * NNReal.sqrt (5 / 4 * (4 / 5)) * NNReal.sqrt (5 / 4 * (1 - 4 / 5)) = (1 : ℝ≥0) := by
  rw [mw_mul_pw, mw_mul_one_sub_pw, NNReal.sqrt_one, sqrt_inv_four, mul_one,
    mul_inv_cancel₀ two_ne_zero]

/-- **`2^{−n}` is harmonic**: `M 2^{−·} = 2^{−·}`, the eigenvector at the local rate one. -/
theorem meanMatrix_smul_eigenvector_law :
    binaryWalk.meanMatrix law.rows • eigenvector (5 / 4) (4 / 5) = eigenvector (5 / 4) (4 / 5) := by
  have h := meanMatrix_smul_eigenvector mw_le_two pw_le_one mw_pos pw_pos pw_lt_one
  rwa [eigenvalue_law, ENNReal.coe_one, one_smul] at h

/-- **`2^n` is a left eigenvector at the local rate one**: `Mᵀ 2^· = 2^·`. -/
theorem transpose_smul_leftEigenvector_law :
    transpose (binaryWalk.meanMatrix law.rows) • leftEigenvector (5 / 4) (4 / 5) =
      leftEigenvector (5 / 4) (4 / 5) := by
  have h := transpose_smul_leftEigenvector mw_le_two pw_le_one mw_pos pw_pos pw_lt_one
  rwa [eigenvalue_law, ENNReal.coe_one, one_smul] at h

/-- **A series that is at least `c > 0` on the nonnegative integers diverges.** -/
theorem tsum_eq_top_of_le {f : ℤ → ℝ≥0∞} {c : ℝ≥0∞} (hc : c ≠ 0) (hf : ∀ n : ℤ, 0 ≤ n → c ≤ f n) :
    ∑' n, f n = ⊤ := by
  have hinf : Infinite (Set.Ici (0 : ℤ)) := Set.infinite_coe_iff.2 (Set.Ici_infinite 0)
  refine top_le_iff.1 ?_
  calc (⊤ : ℝ≥0∞) = ∑' _ : Set.Ici (0 : ℤ), c := (ENNReal.tsum_const_eq_top_of_ne_zero hc).symm
    _ ≤ ∑' n : Set.Ici (0 : ℤ), f n := ENNReal.tsum_le_tsum fun n => hf n n.2
    _ ≤ ∑' n, f n := ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective f

/-- **The left eigenvector `2^n` pairs to `∞` with every vector bounded below by a positive
number**: in particular with the charge per node of a floored charge, so it is not summable. -/
theorem tsum_leftEigenvector_law_mul_eq_top {d : ℤ → ℝ≥0∞} {c : ℝ≥0∞} (hc : c ≠ 0)
    (hd : ∀ n, c ≤ d n) : ∑' n, leftEigenvector (5 / 4) (4 / 5) n * d n = ⊤ := by
  refine tsum_eq_top_of_le hc fun n hn => ?_
  rw [leftEigenvector_law]
  calc c = 1 * c := (one_mul c).symm
    _ ≤ _ := by
      gcongr
      · exact_mod_cast one_le_zpow₀ (by norm_num : (1 : ℝ≥0) ≤ 2) hn
      · exact hd n

/-- **The pairing of the two eigenvectors at the local rate is infinite**:
`Σ_n 2^n·2^{−n} = ∞`. -/
theorem tsum_leftEigenvector_mul_eigenvector_law :
    ∑' n, leftEigenvector (5 / 4) (4 / 5) n * eigenvector (5 / 4) (4 / 5) n = ⊤ := by
  have h : ∀ n, leftEigenvector (5 / 4) (4 / 5) n * eigenvector (5 / 4) (4 / 5) n = 1 := fun n => by
    rw [leftEigenvector_law, eigenvector_law, ← ENNReal.coe_mul, zpow_neg,
      mul_inv_cancel₀ (zpow_ne_zero n two_ne_zero), ENNReal.coe_one]
  simp only [h]
  exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

/-- **The left eigenvectors at the global rate `5/4`**: `Mᵀ 𝟙 = (5/4)·𝟙` and
`Mᵀ 4^· = (5/4)·4^·`; neither is summable. -/
theorem transpose_smul_left_globalRate_law :
    transpose (binaryWalk.meanMatrix law.rows) • (fun _ => 1) =
        (5 / 4 : ℝ≥0∞) • (fun _ : ℤ => (1 : ℝ≥0∞)) ∧
      transpose (binaryWalk.meanMatrix law.rows) • (fun n : ℤ => (((4 : ℝ≥0) ^ n : ℝ≥0) : ℝ≥0∞)) =
        (5 / 4 : ℝ≥0∞) • (fun n : ℤ => (((4 : ℝ≥0) ^ n : ℝ≥0) : ℝ≥0∞)) ∧
      ∑' _ : ℤ, (1 : ℝ≥0∞) = ⊤ ∧ ∑' n : ℤ, (((4 : ℝ≥0) ^ n : ℝ≥0) : ℝ≥0∞) = ⊤ := by
  refine ⟨funext fun n => ?_, funext fun n => ?_,
    ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero,
    tsum_eq_top_of_le one_ne_zero fun n hn => by
      exact_mod_cast one_le_zpow₀ (by norm_num : (1 : ℝ≥0) ≤ 4) hn⟩
  · rw [transpose_meanMatrix_law_smul_apply, Pi.smul_apply, smul_eq_mul, mul_one, mul_one]
    exact one_add_inv_four
  · have h4 : (4 : ℝ≥0∞)⁻¹ = ((4⁻¹ : ℝ≥0) : ℝ≥0∞) := by rw [ENNReal.coe_inv (by norm_num)]; rfl
    rw [transpose_meanMatrix_law_smul_apply, Pi.smul_apply, smul_eq_mul, ← coe_five_fourths,
      h4, ← ENNReal.coe_mul, ← ENNReal.coe_add, ← ENNReal.coe_mul]
    congr 1
    rw [zpow_sub₀ (by norm_num), zpow_add₀ (by norm_num), zpow_one]
    apply NNReal.eq
    push_cast
    field_simp
    norm_num

/-! ### The global rate `5/4`, the generation means and the finishing probabilities -/

/-- **The global rate is `5/4`** at every rule. -/
theorem globalRate_law (R : ℤ) : binaryWalk.globalRate law.rows R = 5 / 4 := by
  rw [law, globalRate_familyLaw, coe_five_fourths]

/-- **`ρ_∞ = 5/4`.** -/
theorem boundedSpectralRadius_law : binaryWalk.boundedSpectralRadius law.rows = 5 / 4 := by
  rw [law, boundedSpectralRadius_familyLaw, coe_five_fourths]

/-- **The global rate is not attained.** -/
theorem not_isGlobalRateAttained_law (R : ℤ) : ¬ binaryWalk.IsGlobalRateAttained law.rows R :=
  not_isGlobalRateAttained_familyLaw mw_le_two pw_le_one mw_pos R

/-- **The generation sizes have mean `(5/4)^k`** from every rule: `M^k 𝟙 = (5/4)^k`. -/
theorem meanMatrix_pow_smul_one_law (k : ℕ) :
    (binaryWalk.meanMatrix law.rows ^ k • fun _ => (1 : ℝ≥0∞)) =
      fun _ : ℤ => (5 / 4 : ℝ≥0∞) ^ k := by
  rw [meanMatrix_pow_smul_const tsum_law_mul_refCount]
  simp

/-- **The finishing probability is `3/5`** at every rule. -/
theorem extinctionVector_law : binaryWalk.extinctionVector law.rows = fun _ => 3 / 5 := by
  rw [law, extinctionVector_familyLaw mw_pos mw_le_two pw_le_one]
  funext _
  have h : (min 1 ((2 - 5 / 4) / (5 / 4)) : ℝ≥0) = 3 / 5 := by
    rw [min_eq_right]
    · apply NNReal.eq
      rw [NNReal.coe_div, NNReal.coe_sub mw_le_two]
      norm_num
    · rw [← NNReal.coe_le_coe, NNReal.coe_div, NNReal.coe_sub mw_le_two]
      norm_num
  rw [h, ENNReal.coe_div (by norm_num)]
  norm_num

/-- **The law survives with probability `2/5`** from every rule. -/
theorem one_sub_extinctionVector_law (n : ℤ) :
    1 - binaryWalk.extinctionVector law.rows n = 2 / 5 := by
  rw [extinctionVector_law]
  refine ENNReal.sub_eq_of_eq_add_rev (ENNReal.div_ne_top (by norm_num) (by norm_num)) ?_
  rw [ENNReal.div_add_div_same, show (3 : ℝ≥0∞) + 2 = 5 by norm_num,
    ENNReal.div_self (by norm_num) (by norm_num)]

/-- **The law does not finish.** -/
theorem not_isFinishing_law : ¬ binaryWalk.IsFinishing law.rows := by
  intro h
  have h0 := congrFun (extinctionVector_law.symm.trans h) 0
  simp only [Pi.one_apply] at h0
  exact absurd h0 (by
    rw [ENNReal.div_eq_one_iff (by norm_num) (by norm_num)]
    norm_num)

/-- **Cell 6**: the global rate `5/4` exceeds one, the law does not finish, and the local rate is
one (`CountableSkeleton.BranchingWalkWallWitness.globalRate_law`,
`CountableSkeleton.BranchingWalkWallWitness.localRate_law`). -/
theorem isCell6_law : binaryWalk.IsCell6 law.rows := by
  refine ⟨fun R => ?_, not_isFinishing_law, fun R => (localRate_law R).le⟩
  rw [globalRate_law, ENNReal.lt_div_iff_mul_lt (by norm_num) (by norm_num)]
  norm_num

/-! ### One class -/

/-- Every reference multiset read through the one-class map is its size at the single class. -/
theorem mapDomain_mult (n : ℤ) (p : Fin 4) :
    (binaryWalk.mult n p).mapDomain (fun _ => ()) =
      Finsupp.single () (binaryWalk.refCount (R := n) p) := by
  ext
  rw [Finsupp.single_eq_same, refCount, ← Finsupp.degree_mapDomain (f := fun _ : ℤ => ()),
    Finsupp.degree_eq_sum, Fintype.sum_unique]

/-- **The law is lumpable with one class.** -/
theorem isLumpable_law : binaryWalk.IsLumpable law.rows (fun _ => ()) := by
  intro R R' _ c
  simp only [law_rows, Finsupp.equivMapDomain_eq_mapDomain, ← Finsupp.mapDomain_comp]
  rfl

/-- **The one-class mean is `5/4`**, above the local rate one. -/
theorem lumpedMeanMatrix_law :
    binaryWalk.lumpedMeanMatrix law.rows (fun _ => ()) () () = 5 / 4 := by
  rw [isLumpable_law.lumpedMeanMatrix_apply 0, classCountMean]
  refine (tsum_congr fun p => ?_).trans (tsum_law_mul_refCount 0)
  rw [mapDomain_mult, Finsupp.single_eq_same]

/-! ### The read-off at a share scale and the wall at floored charges -/

/-- **The read-off at a constant charge**: at every constant charge `c > 0` and every share scale
`𝔰 ∈ (5/4, ∞)` the read-off is `Q(p)·(𝔰 − 5/4 + |p|)/𝔰`. -/
theorem shareScaleReadOff_law {c : ℝ≥0} (hc : c ≠ 0) {s : ℝ≥0∞} (hs : 5 / 4 < s) (hst : s ≠ ⊤)
    (n : ℤ) (p : Fin 4) :
    binaryWalk.shareScaleReadOff (fun _ _ => c) s law n p =
      law.rows n p * (s - 5 / 4 + binaryWalk.refCount (R := n) p) / s :=
  shareScaleReadOff_eq_of_tsum_mul_refCount_eq law tsum_law_mul_refCount hc hs hst n p

/-- **The dial limit** `(0, 16/25, 8/25, 1/25)` on `ε`, `⟨R_{n+1}⟩⟨R_{n+1}⟩`, `⟨R_{n+1}⟩⟨R_{n−1}⟩`,
`⟨R_{n−1}⟩⟨R_{n−1}⟩`: the production law biased by the number of references, `Q(p)·|p|/(5/4)`. -/
def dialLimitRow : Fin 4 → ℝ≥0∞ := ![0, 16 / 25, 8 / 25, 1 / 25]

/-- **The dial limit is the size-biased production law** `Q(p)·|p|/(5/4)`. -/
theorem dialLimitRow_eq (n : ℤ) (p : Fin 4) :
    dialLimitRow p = law.rows n p * binaryWalk.refCount (R := n) p / (5 / 4) := by
  rw [law_rows, refCount_shift]
  fin_cases p
  · simp [dialLimitRow]
  all_goals
    simp only [dialLimitRow, Fin.isValue, Fin.reduceFinMk, Matrix.cons_val, Fin.reduceEq, if_false,
      Nat.cast_ofNat]
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (ENNReal.div_ne_top
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (by norm_num)) (by norm_num))]
    simp [ENNReal.toReal_div]
    norm_num

/-- A real recurrence: a sequence `z` in `[a, b]` with
`(5/4 + ε)·z(n) = ε·D(n) + z(n+1) + z(n−1)/4`, `D` in `[a, b]`, moves by at most `(4/3)·ε·b` between
neighbours. Here `ε` and `a` are nonnegative. -/
theorem abs_sub_le_of_recurrence {ε a b : ℝ} (hε : 0 ≤ ε) (ha : 0 ≤ a) {z D : ℤ → ℝ}
    (hz : ∀ n, a ≤ z n ∧ z n ≤ b) (hD : ∀ n, a ≤ D n ∧ D n ≤ b)
    (heq : ∀ n, (5 / 4 + ε) * z n = ε * D n + z (n + 1) + z (n - 1) / 4) (n : ℤ) :
    |z (n + 1) - z n| ≤ 4 / 3 * ε * b := by
  have hwb : ∀ n, |z (n + 1) - z n| ≤ b := fun n => by
    rw [abs_le]; constructor <;> linarith [hz n, hz (n + 1)]
  have hbdd : BddAbove (Set.range fun n => |z (n + 1) - z n|) :=
    ⟨b, by rintro _ ⟨n, rfl⟩; exact hwb n⟩
  have hstep : ∀ n, |z (n + 1) - z n| ≤ (⨆ m, |z (m + 1) - z m|) / 4 + ε * b := fun n => by
    have h1 := heq n
    have hzD : |z n - D n| ≤ b := by rw [abs_le]; constructor <;> linarith [hz n, hD n]
    have hle : |z (n - 1 + 1) - z (n - 1)| ≤ ⨆ m, |z (m + 1) - z m| := le_ciSup hbdd (n - 1)
    rw [sub_add_cancel] at hle
    have hk : z (n + 1) - z n = (z n - z (n - 1)) / 4 + ε * (z n - D n) := by linarith
    rw [hk]
    calc |(z n - z (n - 1)) / 4 + ε * (z n - D n)|
        ≤ |(z n - z (n - 1)) / 4| + |ε * (z n - D n)| := abs_add_le _ _
      _ = |z n - z (n - 1)| / 4 + ε * |z n - D n| := by
          rw [abs_div, abs_mul, abs_of_nonneg hε, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      _ ≤ _ := by gcongr
  have hB : (⨆ m, |z (m + 1) - z m|) ≤ 4 / 3 * ε * b := by
    have : (⨆ m, |z (m + 1) - z m|) ≤ (⨆ m, |z (m + 1) - z m|) / 4 + ε * b := ciSup_le hstep
    linarith
  exact (le_ciSup hbdd n).trans hB

/-- The charge per node of a charge in `[a, b]` lies in `[a, b]`. -/
theorem chargePerNode_law_mem {γ : ∀ R, binaryWalk.Production R → ℝ≥0} {a b : ℝ≥0}
    (hlo : ∀ R p, a ≤ γ R p) (hhi : ∀ R p, γ R p ≤ b) (n : ℤ) :
    (a : ℝ≥0∞) ≤ binaryWalk.chargePerNode γ law.rows n ∧
      binaryWalk.chargePerNode γ law.rows n ≤ b := by
  rw [chargePerNode_apply]
  constructor
  · calc (a : ℝ≥0∞) = ∑' p, law.rows n p * a := by
          rw [ENNReal.tsum_mul_right, law.tsum_rows, one_mul]
      _ ≤ _ := ENNReal.tsum_le_tsum fun p => by gcongr; exact_mod_cast hlo n p
  · calc _ ≤ ∑' p, law.rows n p * b := ENNReal.tsum_le_tsum fun p => by
          gcongr; exact_mod_cast hhi n p
      _ = b := by rw [ENNReal.tsum_mul_right, law.tsum_rows, one_mul]

/-- **The scaled discounted expected charge at a charge in `[a, b]`**: for `𝔰 ∈ (5/4, ∞)` and
`ε = 𝔰 − 5/4`, `ε·Γ̄^{γ,𝔰}(R_n)` lies in `[a, b]` and moves by at most `(4/3)·ε·b` between
neighbouring levels. -/
theorem discountedExpectedCharge_law_bounds {γ : ∀ R, binaryWalk.Production R → ℝ≥0}
    {a b : ℝ≥0} (hlo : ∀ R p, a ≤ γ R p) (hhi : ∀ R p, γ R p ≤ b) {s : ℝ≥0∞} (hs : 5 / 4 < s)
    (hst : s ≠ ⊤) :
    (∀ n, binaryWalk.discountedExpectedCharge γ law.rows s n ≠ ⊤ ∧
      (a : ℝ) ≤ (s.toReal - 5 / 4) * (binaryWalk.discountedExpectedCharge γ law.rows s n).toReal ∧
      (s.toReal - 5 / 4) * (binaryWalk.discountedExpectedCharge γ law.rows s n).toReal ≤ b) ∧
    ∀ n, |(s.toReal - 5 / 4) * (binaryWalk.discountedExpectedCharge γ law.rows s (n + 1)).toReal -
      (s.toReal - 5 / 4) * (binaryWalk.discountedExpectedCharge γ law.rows s n).toReal| ≤
        4 / 3 * (s.toReal - 5 / 4) * b := by
  set y := binaryWalk.discountedExpectedCharge γ law.rows s with hy
  have h54 : (5 / 4 : ℝ≥0∞) ≠ ⊤ := by finiteness
  have hs0 : s ≠ 0 := (lt_of_le_of_lt zero_le hs).ne'
  have hε : (s - 5 / 4).toReal = s.toReal - 5 / 4 := by
    rw [ENNReal.toReal_sub_of_le hs.le hst, ENNReal.toReal_div]; norm_num
  have hεpos : 0 < s.toReal - 5 / 4 := by
    rw [← hε]; exact ENNReal.toReal_pos (tsub_pos_of_lt hs).ne' (ENNReal.sub_ne_top hst)
  have hd := chargePerNode_law_mem hlo hhi
  have hmem := fun n => discountedExpectedCharge_mem_Icc_of_tsum_mul_refCount_eq law
    tsum_law_mul_refCount (γ := γ) (fun R => (hd R).1) (fun R => (hd R).2) hs hst n
  have hsub0 : s - 5 / 4 ≠ 0 := (tsub_pos_of_lt hs).ne'
  have hyt : ∀ n, y n ≠ ⊤ := fun n =>
    ne_top_of_le_ne_top (ENNReal.div_ne_top ENNReal.coe_ne_top hsub0) (hmem n).2
  have hz : ∀ n, (a : ℝ) ≤ (s.toReal - 5 / 4) * (y n).toReal ∧
      (s.toReal - 5 / 4) * (y n).toReal ≤ b := fun n => by
    have h1 := ENNReal.toReal_mono (hyt n) (hmem n).1
    have h2 := ENNReal.toReal_mono (ENNReal.div_ne_top ENNReal.coe_ne_top hsub0) (hmem n).2
    rw [ENNReal.toReal_div, hε, ENNReal.coe_toReal] at h1 h2
    constructor
    · rwa [div_le_iff₀ hεpos, mul_comm] at h1
    · rwa [le_div_iff₀ hεpos, mul_comm] at h2
  refine ⟨fun n => ⟨hyt n, hz n⟩, fun n => ?_⟩
  have hdt : ∀ n, binaryWalk.chargePerNode γ law.rows n ≠ ⊤ := fun n =>
    ne_top_of_le_ne_top ENNReal.coe_ne_top (hd n).2
  refine abs_sub_le_of_recurrence hεpos.le a.2 hz (D := fun n =>
    (binaryWalk.chargePerNode γ law.rows n).toReal) (fun n => ?_) (fun n => ?_) n
  · have h1 := ENNReal.toReal_mono (hdt n) (hd n).1
    have h2 := ENNReal.toReal_mono ENNReal.coe_ne_top (hd n).2
    rw [ENNReal.coe_toReal] at h1 h2
    exact ⟨h1, h2⟩
  · have heq := congrFun (smul_discountedExpectedCharge_eq γ law.rows hs0 hst) n
    rw [Pi.smul_apply, smul_eq_mul, Pi.add_apply, meanMatrix_law_smul_apply, ← hy] at heq
    have hr := congrArg ENNReal.toReal heq
    have h4t : (4 : ℝ≥0∞)⁻¹ * y (n - 1) ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) (hyt _)
    rw [ENNReal.toReal_mul, ENNReal.toReal_add (hdt n) (ENNReal.add_ne_top.2 ⟨hyt _, h4t⟩),
      ENNReal.toReal_add (hyt _) h4t, ENNReal.toReal_mul, ENNReal.toReal_inv] at hr
    have h4 : (4 : ℝ≥0∞).toReal = 4 := by norm_num
    rw [h4] at hr
    have hst' : s.toReal = 5 / 4 + (s.toReal - 5 / 4) := by ring
    rw [hst'] at hr
    linear_combination (s.toReal - 5 / 4) * hr

theorem eventually_shareScale_mem :
    ∀ᶠ s in 𝓝[>] (5 / 4 : ℝ≥0∞), 5 / 4 < s ∧ s ≠ ⊤ := by
  refine eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds ?_)
  exact (gt_mem_nhds (by finiteness : (5 / 4 : ℝ≥0∞) < ⊤)).mono fun s hs => hs.ne

theorem toReal_sub_five_fourths_pos {s : ℝ≥0∞} (hs : 5 / 4 < s) (hst : s ≠ ⊤) :
    0 < s.toReal - 5 / 4 := by
  have h := (ENNReal.toReal_lt_toReal (by finiteness) hst).2 hs
  rw [ENNReal.toReal_div] at h
  norm_num at h
  linarith

theorem tendsto_toReal_sub_five_fourths :
    Tendsto (fun s : ℝ≥0∞ => s.toReal - 5 / 4) (𝓝[>] (5 / 4)) (𝓝 0) := by
  have h := ((ENNReal.tendsto_toReal (by finiteness : (5 / 4 : ℝ≥0∞) ≠ ⊤)).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (5 / 4 : ℝ≥0∞)))).sub_const (5 / 4)
  have h54 : (5 / 4 : ℝ≥0∞).toReal = 5 / 4 := by rw [ENNReal.toReal_div]; norm_num
  rwa [h54, sub_self] at h

/-- A function squeezed between `ofReal (1 − K·ε)` and `ofReal (1 + K·ε)`, `ε = 𝔰 − 5/4`, tends to
`1` as `𝔰 ↓ 5/4`. -/
theorem tendsto_one_of_bounds {f : ℝ≥0∞ → ℝ≥0∞} (K : ℝ)
    (hf : ∀ᶠ s in 𝓝[>] (5 / 4 : ℝ≥0∞),
      ENNReal.ofReal (1 - K * (s.toReal - 5 / 4)) ≤ f s ∧
        f s ≤ ENNReal.ofReal (1 + K * (s.toReal - 5 / 4))) :
    Tendsto f (𝓝[>] (5 / 4)) (𝓝 1) := by
  have hlim : ∀ c : ℝ, Tendsto (fun s : ℝ≥0∞ => ENNReal.ofReal (1 + c * (s.toReal - 5 / 4)))
      (𝓝[>] (5 / 4)) (𝓝 1) := fun c => by
    have h := ENNReal.tendsto_ofReal ((tendsto_toReal_sub_five_fourths.const_mul c).const_add 1)
    rwa [mul_zero, add_zero, ENNReal.ofReal_one] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ (hlim K) (hf.mono fun s hs => hs.1)
    (hf.mono fun s hs => hs.2)
  simpa [sub_eq_add_neg, neg_mul] using hlim (-K)

/-- **Neighbouring levels carry asymptotically equal discounted expected charges** at a charge
with a floor and a bound: `Γ̄^{γ,𝔰}(R_m)/Γ̄^{γ,𝔰}(R_n) → 1` as `𝔰 ↓ 5/4`, for `m = n ± 1`. -/
theorem tendsto_div_discountedExpectedCharge_law {γ : ∀ R, binaryWalk.Production R → ℝ≥0}
    {a b : ℝ≥0} (ha : 0 < a) (hlo : ∀ R p, a ≤ γ R p) (hhi : ∀ R p, γ R p ≤ b) (n : ℤ) {m : ℤ}
    (hm : m = n + 1 ∨ m = n - 1) :
    Tendsto (fun s => binaryWalk.discountedExpectedCharge γ law.rows s m /
      binaryWalk.discountedExpectedCharge γ law.rows s n) (𝓝[>] (5 / 4)) (𝓝 1) := by
  refine tendsto_one_of_bounds (4 / 3 * b / a) (eventually_shareScale_mem.mono fun s hs => ?_)
  obtain ⟨hbd, hdiff⟩ := discountedExpectedCharge_law_bounds hlo hhi hs.1 hs.2
  set y := binaryWalk.discountedExpectedCharge γ law.rows s
  set ε := s.toReal - 5 / 4
  have hεpos : 0 < ε := toReal_sub_five_fourths_pos hs.1 hs.2
  have hz : ∀ k, 0 < ε * (y k).toReal := fun k =>
    lt_of_lt_of_le (by exact_mod_cast ha) (hbd k).2.1
  have hY : ∀ k, 0 < (y k).toReal := fun k => pos_of_mul_pos_right (hz k) hεpos.le
  have hdm : |ε * (y m).toReal - ε * (y n).toReal| ≤ 4 / 3 * ε * b := by
    rcases hm with rfl | rfl
    · exact hdiff n
    · have h := hdiff (n - 1)
      rwa [sub_add_cancel, abs_sub_comm] at h
  have hratio : y m / y n = ENNReal.ofReal ((ε * (y m).toReal) / (ε * (y n).toReal)) := by
    rw [mul_div_mul_left _ _ hεpos.ne', ENNReal.ofReal_div_of_pos (hY n),
      ENNReal.ofReal_toReal (hbd m).1, ENNReal.ofReal_toReal (hbd n).1]
  have hrel : |(ε * (y m).toReal) / (ε * (y n).toReal) - 1| ≤ 4 / 3 * b / a * ε := by
    rw [div_sub_one (hz n).ne', abs_div, abs_of_pos (hz n), div_le_iff₀ (hz n)]
    calc _ ≤ 4 / 3 * ε * b := hdm
      _ = 4 / 3 * b / a * ε * a := by field_simp [ha.ne']
      _ ≤ _ := by gcongr; exact (hbd n).2.1
  rw [hratio]
  rw [abs_le] at hrel
  exact ⟨ENNReal.ofReal_le_ofReal (by linarith), ENNReal.ofReal_le_ofReal (by linarith)⟩

/-- **The charge of the root node is negligible at the wall**: `γ'/Γ̄^{γ,𝔰}(R_n) → 0` as
`𝔰 ↓ 5/4`, for every finite `γ'`, at a charge with a floor and a bound. -/
theorem tendsto_coe_div_discountedExpectedCharge_law {γ : ∀ R, binaryWalk.Production R → ℝ≥0}
    {a b : ℝ≥0} (ha : 0 < a) (hlo : ∀ R p, a ≤ γ R p) (hhi : ∀ R p, γ R p ≤ b) (n : ℤ)
    (c : ℝ≥0) :
    Tendsto (fun s => (c : ℝ≥0∞) / binaryWalk.discountedExpectedCharge γ law.rows s n)
      (𝓝[>] (5 / 4)) (𝓝 0) := by
  have hlim : Tendsto (fun s : ℝ≥0∞ => ENNReal.ofReal (c / a * (s.toReal - 5 / 4)))
      (𝓝[>] (5 / 4)) (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal (tendsto_toReal_sub_five_fourths.const_mul (c / a : ℝ))
    rwa [mul_zero, ENNReal.ofReal_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) (eventually_shareScale_mem.mono fun s hs => ?_)
  obtain ⟨hbd, -⟩ := discountedExpectedCharge_law_bounds hlo hhi hs.1 hs.2
  set y := binaryWalk.discountedExpectedCharge γ law.rows s
  set ε := s.toReal - 5 / 4
  have hz : 0 < ε * (y n).toReal := lt_of_lt_of_le (by exact_mod_cast ha) (hbd n).2.1
  have hεpos : 0 < ε := toReal_sub_five_fourths_pos hs.1 hs.2
  have hY : 0 < (y n).toReal := pos_of_mul_pos_right hz hεpos.le
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_toReal (hbd n).1,
    ← ENNReal.ofReal_div_of_pos hY]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ hY, show (c : ℝ) / a * ε * (y n).toReal = c / a * (ε * (y n).toReal) by ring]
  calc (c : ℝ) = c / a * a := by field_simp [ha.ne']
    _ ≤ _ := by gcongr; exact (hbd n).2.1

/-- **The dial limit at floored charges**: at every charge with a floor and a bound,
the read-off at share scale `𝔰` tends, as `𝔰 ↓ 5/4`, to the size-biased production law
`Q(p)·|p|/(5/4)` at every rule. -/
theorem tendsto_shareScaleReadOff_law {γ : ∀ R, binaryWalk.Production R → ℝ≥0}
    (hfl : binaryWalk.HasChargeFloor γ) (hbd : binaryWalk.IsBoundedCharge γ) (n : ℤ)
    (p : Fin 4) :
    Tendsto (fun s => binaryWalk.shareScaleReadOff γ s law n p) (𝓝[>] (5 / 4))
      (𝓝 (law.rows n p * binaryWalk.refCount (R := n) p / (5 / 4))) := by
  obtain ⟨a, ha, hlo⟩ := hfl
  obtain ⟨b, hhi⟩ := hbd
  set y := fun s => binaryWalk.discountedExpectedCharge γ law.rows s with hy
  have hup := tendsto_div_discountedExpectedCharge_law ha hlo hhi n (m := n + 1) (Or.inl rfl)
  have hdn := tendsto_div_discountedExpectedCharge_law ha hlo hhi n (m := n + -1)
    (Or.inr (by ring))
  have hc := tendsto_coe_div_discountedExpectedCharge_law ha hlo hhi n (γ n p)
  have hs : Tendsto (fun s : ℝ≥0∞ => s) (𝓝[>] (5 / 4)) (𝓝 (5 / 4)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hQ : law.rows n p ≠ ⊤ := by rw [law_rows]; exact ENNReal.coe_ne_top
  have hform : ∀ s, binaryWalk.shareScaleReadOff γ s law n p =
      law.rows n p * ((γ n p : ℝ≥0∞) / y s n +
        ∑' j, (shift p j : ℝ≥0∞) * (y s (n + j) / y s n)) / s := fun s => by
    rw [shareScaleReadOff, lawFamily_apply, walk_prodCharge, mul_div_assoc, ENNReal.add_div,
      div_eq_mul_inv (∑' j, _), ← ENNReal.tsum_mul_right]
    simp only [mul_assoc, div_eq_mul_inv]
    rfl
  simp only [hform]
  refine ENNReal.Tendsto.div ?_ (Or.inr (by norm_num)) hs (Or.inl (by finiteness))
  refine ENNReal.Tendsto.const_mul ?_ (Or.inr hQ)
  fin_cases p
  · simp only [Fin.zero_eta, tsum_shift_zero, add_zero, refCount_shift, if_pos, Nat.cast_zero]
    simpa using hc
  · simp only [Fin.mk_one, tsum_shift_one fun j => y _ (n + j) / y _ n, refCount_shift]
    simpa [two_mul, one_add_one_eq_two] using hc.add ((hup.add hup))
  · simp only [Fin.reduceFinMk, tsum_shift_two fun j => y _ (n + j) / y _ n, refCount_shift]
    simpa [one_add_one_eq_two] using hc.add (hup.add hdn)
  · simp only [Fin.reduceFinMk, tsum_shift_three fun j => y _ (n + j) / y _ n, refCount_shift]
    simpa [two_mul, one_add_one_eq_two] using hc.add ((hdn.add hdn))

/-- **At every constant charge `c > 0`** the read-off tends to the size-biased production law as
`𝔰 ↓ 5/4`. -/
theorem tendsto_shareScaleReadOff_const_law {c : ℝ≥0} (hc : 0 < c) (n : ℤ) (p : Fin 4) :
    Tendsto (fun s => binaryWalk.shareScaleReadOff (fun _ _ => c) s law n p) (𝓝[>] (5 / 4))
      (𝓝 (dialLimitRow p)) := by
  rw [dialLimitRow_eq n p]
  exact tendsto_shareScaleReadOff_law ⟨c, hc, fun _ _ => le_rfl⟩ ⟨c, fun _ _ => le_rfl⟩ n p

/-! ### The root production given a node at depth `k + 1`, and given survival -/

/-- The iterates of the tree system from zero are constant: `T^k(0) = f^k(0)` at every rule,
`f(s) = 3/8 + (5/8)·s²`. -/
theorem iterate_generatingMap_law (k : ℕ) :
    (binaryWalk.generatingMap law.rows)^[k] 0 = fun _ => (familyGen (5 / 4))^[k] 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    funext n
    exact generatingMap_familyLaw_const _ _ mw_le_two pw_le_one n _

/-- The iterates `f^k(0)` converge to the finishing probability `3/5`. -/
theorem tendsto_iterate_familyGen :
    Tendsto (fun k => (familyGen (5 / 4))^[k] 0) atTop (𝓝 (3 / 5)) := by
  have hmono : Monotone fun k => (familyGen (5 / 4))^[k] (0 : ℝ≥0∞) :=
    Monotone.monotone_iterate_of_le_map (familyGen (5 / 4)).monotone zero_le
  have hq := extinctionVector_apply_eq_iSup law.rows 0
  rw [extinctionVector_law] at hq
  simp only [iterate_generatingMap_law] at hq
  rw [hq]
  exact tendsto_atTop_iSup hmono

theorem three_fifths_lt_one : (3 / 5 : ℝ≥0∞) < 1 := by
  rw [ENNReal.div_lt_iff (by norm_num) (by norm_num)]; norm_num

/-- A product over a reference multiset of a constant power is the power of the number of
references. -/
theorem prod_mult_const (n : ℤ) (p : Fin 4) (c : ℝ≥0∞) :
    ((Finsupp.equivMapDomain (Equiv.addLeft n) (shift p)).prod fun _ k => c ^ k) =
      c ^ binaryWalk.refCount (R := n) p := by
  change ((binaryWalk.mult n p).prod fun _ k => c ^ k) = _
  rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, refCount, Finsupp.degree_apply]

/-- **The root production given survival**:
`Q(p)·(1 − (3/5)^{|p|})/(1 − 3/5)` is the dial limit. -/
theorem rootSurvival_eq (n : ℤ) (p : Fin 4) :
    (law.rows n p - law.rows n p * (3 / 5) ^ binaryWalk.refCount (R := n) p) / (1 - 3 / 5) =
      dialLimitRow p := by
  rw [law_rows, refCount_shift]
  fin_cases p
  · simp [dialLimitRow]
  all_goals
    simp only [dialLimitRow, Fin.isValue, Fin.reduceFinMk, Matrix.cons_val, Fin.reduceEq, if_false]
    rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.div_ne_top (ENNReal.sub_ne_top
      ENNReal.coe_ne_top) (tsub_pos_of_lt three_fifths_lt_one).ne') (by finiteness)]
    rw [ENNReal.toReal_div, ENNReal.toReal_sub_of_le (mul_le_of_le_one_right zero_le
      (pow_le_one₀ zero_le three_fifths_lt_one.le)) ENNReal.coe_ne_top, ENNReal.toReal_sub_of_le
      three_fifths_lt_one.le (by norm_num)]
    simp [ENNReal.toReal_div]
    norm_num

/-- **The root production given a node at depth `k + 1` tends to the dial limit**: the mass of
the derivations with root production `p` and a node at depth `k + 1` (the root choice `p` less the
derivations with root `p` of height at most `k + 1`), divided by the mass of the derivations with
a node at depth `k + 1`, tends to `Q(p)·|p|/(5/4)` as `k → ∞`. -/
theorem tendsto_rootProduction_depth_law (n : ℤ) (p : Fin 4) :
    Tendsto (fun k : ℕ => (law.rows n p - ∑' τ : binaryWalk.Derivation n,
        {τ : binaryWalk.Derivation n | (binaryWalk.derivationEquiv n τ).1 = p ∧
          τ.height ≤ k + 1}.indicator (binaryWalk.derivMass law.rows) τ) /
        (1 - binaryWalk.heightMass law.rows (k + 1) n)) atTop (𝓝 (dialLimitRow p)) := by
  have hQ : law.rows n p ≠ ⊤ := by rw [law_rows]; exact ENNReal.coe_ne_top
  simp only [tsum_indicator_root_height_le_derivMass, heightMass_eq_iterate,
    iterate_generatingMap_law, prod_mult_const]
  rw [← rootSurvival_eq n p]
  have h := tendsto_iterate_familyGen
  refine ENNReal.Tendsto.div ?_ (Or.inr (tsub_pos_of_lt three_fifths_lt_one).ne') ?_
    (Or.inl (by finiteness))
  · exact ENNReal.Tendsto.sub tendsto_const_nhds
      (ENNReal.Tendsto.const_mul (ENNReal.Tendsto.pow h) (Or.inr hQ)) (Or.inl hQ)
  · exact ENNReal.Tendsto.sub tendsto_const_nhds ((tendsto_add_atTop_iff_nat 1).2 h)
      (Or.inl ENNReal.one_ne_top)

/-- **The root production given survival is the dial limit**: the mass of root production `p`
not carried by a finite derivation, divided by the survival probability `2/5`, is
`(8/5)·Q(p)` on the productions with two references and `0` on `ε`. -/
theorem rootProduction_survival_law (n : ℤ) (p : Fin 4) :
    (law.rows n p - ∑' τ : binaryWalk.Derivation n,
        {τ : binaryWalk.Derivation n | (binaryWalk.derivationEquiv n τ).1 = p}.indicator
          (binaryWalk.derivMass law.rows) τ) /
      (1 - ∑' τ : binaryWalk.Derivation n, binaryWalk.derivMass law.rows τ) = dialLimitRow p := by
  rw [tsum_indicator_root_derivMass, tsum_derivMass, extinctionVector_law]
  simp only [prod_mult_const]
  exact rootSurvival_eq n p

/-! ### The solved pair at the zero function in place of the charge, read off at the local rate -/

/-- **The row `(0, 2/5, 1/2, 1/10)`**: the production law biased by `2^{−n}`, the harmonic vector at
the local rate one. -/
def harmonicRow : Fin 4 → ℝ≥0∞ := ![0, 2 / 5, 1 / 2, 1 / 10]

/-- **At the zero function in place of the charge**: the family point of the harmonic vector
`2^{−n}` is the row `(0, 2/5, 1/2, 1/10)` at every rule; it is a share vector because `2^{−n}` is
harmonic. -/
theorem lawFamily_zero_eigenvector_law (n : ℤ) (p : Fin 4) :
    binaryWalk.lawFamily (fun _ _ => 0) law (eigenvector (5 / 4) (4 / 5)) n p = harmonicRow p := by
  obtain ⟨Y, hYdef⟩ : ∃ Y, Y = eigenvector (5 / 4) (4 / 5) := ⟨_, rfl⟩
  rw [← hYdef]
  have hY0 : Y n ≠ 0 := by rw [hYdef, eigenvector_law]; exact ENNReal.coe_ne_zero.2 (by positivity)
  have hYt : Y n ≠ ⊤ := by rw [hYdef, eigenvector_law]; exact ENNReal.coe_ne_top
  have hup : Y (n + 1) = 2⁻¹ * Y n := by
    rw [hYdef, eigenvector_law, eigenvector_law, neg_add, zpow_add₀ two_ne_zero, zpow_neg_one,
      mul_comm, ENNReal.coe_mul, ENNReal.coe_inv two_ne_zero]
    rfl
  have hdn : Y (n + -1) = 2 * Y n := by
    rw [hYdef, eigenvector_law, eigenvector_law, neg_add, neg_neg, zpow_add₀ two_ne_zero, zpow_one,
      mul_comm, ENNReal.coe_mul]
    rfl
  rw [lawFamily_apply, walk_prodCharge, ← law.rows_apply, law_rows]
  fin_cases p
  · simp [harmonicRow, tsum_shift_zero]
  · simp only [Fin.mk_one, tsum_shift_one fun j => Y (n + j), hup, harmonicRow]
    rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero (by norm_num), one_mul, ENNReal.coe_zero,
      zero_add, mul_div_assoc, ENNReal.div_self hY0 hYt, mul_one]
    simp
  · simp only [Fin.reduceFinMk, tsum_shift_two fun j => Y (n + j), hup, hdn, harmonicRow]
    rw [← add_mul, ENNReal.coe_zero, zero_add, mul_div_assoc, ENNReal.mul_div_cancel_right hY0 hYt]
    simp only [Matrix.cons_val]
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    simp [ENNReal.toReal_add]
    norm_num
  · simp only [Fin.reduceFinMk, tsum_shift_three fun j => Y (n + j), hdn, harmonicRow]
    rw [← mul_assoc, ENNReal.coe_zero, zero_add, mul_div_assoc,
      ENNReal.mul_div_cancel_right hY0 hYt]
    simp only [Matrix.cons_val]
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    simp
    norm_num

/-- **The two rows differ**: the root production given a node at depth `k` tends to the dial limit
`(0, 16/25, 8/25, 1/25)`, not to the row `(0, 2/5, 1/2, 1/10)` biased by `2^{−n}`
(`CountableSkeleton.BranchingWalkWallWitness.tendsto_rootProduction_depth_law`). -/
theorem dialLimitRow_ne_harmonicRow : dialLimitRow ≠ harmonicRow := by
  intro h
  have h1 := congrFun h 1
  simp only [dialLimitRow, harmonicRow, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
  rw [ENNReal.div_eq_div_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)] at h1
  norm_num at h1

end BranchingWalkWallWitness

end CountableSkeleton

end PricedGrammars
