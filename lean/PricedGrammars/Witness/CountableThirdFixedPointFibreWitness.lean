/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableThirdFixedPointWitness
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegKernel.LinePathBound
import PricedGrammars.Countable.WidenedChart
import PricedGrammars.Witness.CountableCoreRuleCombinationsWitness
import PricedGrammars.Witness.CountableWalkFamilyRatesWitness

/-!
# The outward binary walk: its local rate, and its conditioned law's fibre is exactly a quadrant

On the outward binary walk of `PricedGrammars.CountableSkeleton.ThirdFixedPointWitness` (stop `1/4`,
two children each stepping away from `0` with probability `9/10`, at `R_0` up or down with
probability `1/2`), the local rate of the law is `9/10` at every rule. The conditioned law moves up
and down with means `pw/2` and `(1 − pw)/2`; its harmonic recurrence has the decay ratio
`r = (10 − √91)/9` on each half line. The two positive harmonic vectors `𝔥₊` (equal to `r^k` at
`−k`, growing at least like `2^k` at `k`) and its mirror image `𝔥₋` grow on one side and vanish at
the other, and every finite harmonic vector of the conditioned mean matrix is a nonnegative
combination `α𝔥₊ + β𝔥₋`. Through the widened chart, the share profiles whose chart at the unit
charge is the conditioned law are exactly the families of the conditioned law at `Γ̄ + α𝔥₊ + β𝔥₋`,
`α, β ≥ 0`, distinct pairs giving distinct profiles: the fibre is a two-dimensional quadrant.

## Main definitions

* `CountableSkeleton.ThirdFixedPointWitness.decayRatio` — `r = (10 − √91)/9`.
* `CountableSkeleton.ThirdFixedPointWitness.risingHarmonicR`,
  `CountableSkeleton.ThirdFixedPointWitness.fallingHarmonicR` — `𝔥₊` and `𝔥₋`.

## Main results

* `CountableSkeleton.ThirdFixedPointWitness.localRate_law` — the local rate of the law is `9/10`
  at every rule.
* `CountableSkeleton.ThirdFixedPointWitness.isHarmonic_risingHarmonicR`,
  `CountableSkeleton.ThirdFixedPointWitness.isHarmonic_fallingHarmonicR`,
  `CountableSkeleton.ThirdFixedPointWitness.risingHarmonicR_pos`,
  `CountableSkeleton.ThirdFixedPointWitness.fallingHarmonicR_eq_neg` — two positive harmonic
  vectors of the conditioned mean matrix, mirror images of each other.
* `CountableSkeleton.ThirdFixedPointWitness.tendsto_risingHarmonicR_natCast`,
  `CountableSkeleton.ThirdFixedPointWitness.tendsto_risingHarmonicR_neg_natCast`,
  `CountableSkeleton.ThirdFixedPointWitness.tendsto_fallingHarmonicR_neg_natCast`,
  `CountableSkeleton.ThirdFixedPointWitness.tendsto_fallingHarmonicR_natCast` — `𝔥₊` tends to `∞` on
  the positive side and to `0` on the negative side; `𝔥₋` the other way round.
* `CountableSkeleton.ThirdFixedPointWitness.isHarmonic_iff_exists_eq_combination` — the finite
  harmonic vectors are exactly the nonnegative combinations of `𝔥₊` and `𝔥₋`.
* `CountableSkeleton.ThirdFixedPointWitness.chart_eq_conditionedLaw_iff` — a profile is a share
  profile whose chart at the unit charge is the conditioned law iff it is the family of the
  conditioned law at `Γ̄ + α𝔥₊ + β𝔥₋` for some `α, β ≥ 0`.
* `CountableSkeleton.ThirdFixedPointWitness.lawFamily_combination_injective` — distinct pairs give
  distinct profiles.

## Modeling decisions

* The harmonic vectors are `harmonicR` of the witness module at the values `4 − r` and `r` at
  `R_1`; real values are read in `[0, ∞]` by `ENNReal.ofReal`.
* The fibre is read through the widened chart (`CountableSkeleton.bijOn_chart_harmonicPart`):
  share profiles correspond to pairs of a law of finite expected charge and a finite nonnegative
  harmonic vector of its mean matrix.

## Scope

This module is a witness: one hand-built law with infinitely many rules. The decay ratio is given
in closed form; no decimal is asserted. The local rate is that of the law, not of its conditioned
law.

## Tags

witness, countable skeleton, binary walk, local rate, harmonic vector, fibre, conditioned law
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace ThirdFixedPointWitness

open SurvivingOutputWitness

/-! ### The local rate of the law -/

/-- The mean matrix of the law of the witness acting on a vector:
`(M y)(n) = (3/2)·pw·y(n+1) + (3/2)·(1 − pw)·y(n−1)`. Here `pw` is the upward step probability at
`R_n`. -/
theorem meanMatrix_law_smul_apply (y : ℤ → ℝ≥0∞) (n : ℤ) :
    (binaryWalk.meanMatrix law.rows • y) n =
      ((3 / 2 * outwardPw n : ℝ≥0) : ℝ≥0∞) * y (n + 1) +
        ((3 / 2 * (1 - outwardPw n) : ℝ≥0) : ℝ≥0∞) * y (n - 1) := by
  rw [walk_meanMatrix_smul_apply_of_nearest (WalkFamilyRatesWitness.isNearestLevel_shift n),
    walkMean_outwardLaw_one, walkMean_outwardLaw_neg_one]

/-- The entries of the mean matrix of the law of the witness, the outward walk law at mean `3/2` on
the binary walk. -/
theorem meanMatrix_law_apply (n S : ℤ) :
    binaryWalk.meanMatrix law.rows n S =
      (if S = n + 1 then ((3 / 2 * outwardPw n : ℝ≥0) : ℝ≥0∞) else 0) +
        (if S = n - 1 then ((3 / 2 * (1 - outwardPw n) : ℝ≥0) : ℝ≥0∞) else 0) := by
  obtain ⟨j, rfl⟩ : ∃ j, S = n + j := ⟨S - n, by ring⟩
  rw [walk_meanMatrix_apply_add]
  by_cases h1 : j = 1
  · rw [h1, walkMean_outwardLaw_one, if_pos rfl, if_neg (by omega), add_zero]
  by_cases h2 : j = -1
  · rw [h2, walkMean_outwardLaw_neg_one, if_neg (by omega), if_pos (by ring), zero_add]
  rw [walkMean_eq_zero_of_isNearestLevel (WalkFamilyRatesWitness.isNearestLevel_shift n) _
    ⟨h1, h2⟩, if_neg (by omega), if_neg (by omega), add_zero]

theorem outwardPw_of_pos {n : ℤ} (hn : 0 < n) : outwardPw n = 9 / 10 := by
  simp [outwardPw, hn]

theorem outwardPw_of_neg {n : ℤ} (hn : n < 0) : outwardPw n = 1 / 10 := by
  simp [outwardPw, hn, not_lt.mpr hn.le]

theorem outwardPw_zero : outwardPw 0 = 1 / 2 := by simp [outwardPw]

/-- The mean matrix of the law of the witness, the outward walk law at mean `3/2` on the binary
walk, is irreducible. -/
theorem isIrreducible_meanMatrix_law : (binaryWalk.meanMatrix law.rows).IsIrreducible := by
  refine NonnegKernel.isIrreducible_of_int (fun n => ?_) (fun n => ?_)
  · rw [meanMatrix_law_apply, if_pos rfl, if_neg (by omega), add_zero]
    exact ENNReal.coe_ne_zero.2 (mul_pos (by norm_num) (outwardPw_pos n)).ne'
  · rw [meanMatrix_law_apply, if_neg (by omega), if_pos (by ring), zero_add]
    exact ENNReal.coe_ne_zero.2 (mul_pos (by norm_num) (tsub_pos_of_lt (outwardPw_lt_one _))).ne'

/-- The vector `3^{−|n|}` is subinvariant at `9/10` for the mean matrix of the law of the witness.
-/
theorem meanMatrix_law_smul_le :
    binaryWalk.meanMatrix law.rows • (fun n : ℤ => (((1 / 3 : ℝ≥0) ^ n.natAbs : ℝ≥0) : ℝ≥0∞)) ≤
      ((9 / 10 : ℝ≥0) : ℝ≥0∞) • fun n : ℤ => (((1 / 3 : ℝ≥0) ^ n.natAbs : ℝ≥0) : ℝ≥0∞) := by
  intro n
  rw [meanMatrix_law_smul_apply, Pi.smul_apply, smul_eq_mul]
  norm_cast
  rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
  push_cast
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -((k + 1 : ℕ) : ℤ) := ⟨(-n - 1).toNat, by omega⟩
    rw [outwardPw_of_neg hn, show (-((k + 1 : ℕ) : ℤ) + 1).natAbs = k by omega,
      show (-((k + 1 : ℕ) : ℤ) - 1).natAbs = k + 2 by omega,
      show (-((k + 1 : ℕ) : ℤ)).natAbs = k + 1 by omega, NNReal.coe_sub (by
        rw [← NNReal.coe_le_coe]; norm_num)]
    push_cast
    ring_nf
    rfl
  · rw [outwardPw_zero, NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]
    norm_num
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = ((k + 1 : ℕ) : ℤ) := ⟨(n - 1).toNat, by omega⟩
    rw [outwardPw_of_pos hn, show (((k + 1 : ℕ) : ℤ) + 1).natAbs = k + 2 by omega,
      show (((k + 1 : ℕ) : ℤ) - 1).natAbs = k by omega,
      show (((k + 1 : ℕ) : ℤ)).natAbs = k + 1 by omega, NNReal.coe_sub (by
        rw [← NNReal.coe_le_coe]; norm_num)]
    push_cast
    ring_nf
    rfl

/-- **The local rate of the law of the witness is `9/10`** at every rule: the subinvariant vector
`3^{−|n|}` bounds it above, and the binomial return masses along the positive half line bound it
below. Here the law is the outward walk law at mean `3/2` on the binary walk. -/
theorem localRate_law (n : ℤ) : binaryWalk.localRate law.rows n = ((9 / 10 : ℝ≥0) : ℝ≥0∞) := by
  rw [localRate_eq]
  have hup := NonnegKernel.convergenceNorm_le_of_smul_le (o := n) meanMatrix_law_smul_le
    (ENNReal.coe_ne_zero.2 (pow_ne_zero _ (by norm_num))) ENNReal.coe_ne_top
  have he : Function.Injective fun j : ℕ => (j : ℤ) + 1 := fun a b h => by simpa using h
  have hline : ∀ k : ℕ, ((2 * k).choose k : ℝ≥0∞) *
      (((3 / 2 * (9 / 10) : ℝ≥0) * (3 / 2 * (1 / 10)) : ℝ≥0) : ℝ≥0∞) ^ k ≤
        (binaryWalk.meanMatrix law.rows ^ (2 * k)) ((2 * k : ℕ) + 1) ((2 * k : ℕ) + 1) := by
    intro k
    have h := NonnegKernel.choose_mul_pow_le_pow_apply he
      (K := binaryWalk.meanMatrix law.rows)
      (a := ((3 / 2 * (9 / 10) : ℝ≥0) : ℝ≥0∞)) (b := ((3 / 2 * (1 / 10) : ℝ≥0) : ℝ≥0∞))
      (fun j => by
        rw [meanMatrix_law_apply, if_pos (by push_cast; ring), if_neg (by push_cast; omega),
          add_zero, outwardPw_of_pos (by omega)])
      (fun j => by
        rw [meanMatrix_law_apply, if_neg (by push_cast; omega), if_pos (by push_cast; ring),
          zero_add, outwardPw_of_pos (by omega), show (1 : ℝ≥0) - 9 / 10 = 1 / 10 by
            rw [← NNReal.coe_inj, NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]
            norm_num]) (2 * k) 0 k
    rw [zero_add, show 2 * k - k = k by omega, mul_assoc, ← mul_pow, ← ENNReal.coe_mul] at h
    exact h
  have hlow := NonnegKernel.mul_le_convergenceNorm_sq isIrreducible_meanMatrix_law
    (fun k => ⟨_, hline k⟩) n
  set t := ((binaryWalk.meanMatrix law.rows).convergenceNorm n).toNNReal
  have ht : (binaryWalk.meanMatrix law.rows).convergenceNorm n = t :=
    (ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top hup)).symm
  rw [ht, ENNReal.coe_le_coe] at hup
  rw [ht] at hlow
  rw [ht, ENNReal.coe_inj]
  refine le_antisymm hup ?_
  have h4 : 4 * ((3 / 2 * (9 / 10) : ℝ≥0) * (3 / 2 * (1 / 10))) ≤ t ^ 2 := by exact_mod_cast hlow
  have hsq : (9 / 10 : ℝ≥0) ^ 2 = 4 * ((3 / 2 * (9 / 10) : ℝ≥0) * (3 / 2 * (1 / 10))) := by
    rw [← NNReal.coe_inj]; push_cast; norm_num
  rw [← hsq] at h4
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h4

/-! ### The decay ratio and the extremal harmonic vectors -/

/-- **The decay ratio** `r = (10 − √91)/9`, the root below one of `9r² − 20r + 1 = 0`. -/
def decayRatio : ℝ := (10 - √91) / 9

theorem sqrt_ninetyOne_lt_ten : √91 < 10 := by
  rw [show (10 : ℝ) = √100 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem one_lt_sqrt_ninetyOne : 1 < √91 := by
  rw [show (1 : ℝ) = √1 by simp]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem decayRatio_pos : 0 < decayRatio := by
  unfold decayRatio; linarith [sqrt_ninetyOne_lt_ten]

theorem decayRatio_lt_one : decayRatio < 1 := by
  unfold decayRatio; linarith [one_lt_sqrt_ninetyOne]

theorem decayRatio_quadratic : 9 * decayRatio ^ 2 = 20 * decayRatio - 1 := by
  unfold decayRatio
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 91 by norm_num)
  ring_nf
  rw [h]
  ring

/-- **The decaying solution**: `harmonicSeq r k = r^k` for the decay ratio `r = (10 − √91)/9`. -/
theorem harmonicSeq_decayRatio (k : ℕ) : harmonicSeq decayRatio k = decayRatio ^ k := by
  have key : ∀ k, harmonicSeq decayRatio k = decayRatio ^ k ∧
      harmonicSeq decayRatio (k + 1) = decayRatio ^ (k + 1) := by
    intro k
    induction k with
    | zero => simp [harmonicSeq]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [harmonicSeq, ih.1, ih.2]
      have hq := decayRatio_quadratic
      field_simp
      linear_combination (-decayRatio ^ k) * hq
  exact (key k).1

/-- **A growing solution**: for `a ≥ 2`, `harmonicSeq a k ≥ 2^k`. -/
theorem two_pow_le_harmonicSeq {a : ℝ} (ha : 2 ≤ a) (k : ℕ) : 2 ^ k ≤ harmonicSeq a k := by
  have key : ∀ k, 2 ^ k ≤ harmonicSeq a k ∧ 2 * harmonicSeq a k ≤ harmonicSeq a (k + 1) := by
    intro k
    induction k with
    | zero => simp only [harmonicSeq]; constructor <;> linarith
    | succ k ih =>
      obtain ⟨h1, h2⟩ := ih
      have h0 : 0 ≤ harmonicSeq a k := le_trans (by positivity) h1
      refine ⟨by rw [pow_succ]; linarith, ?_⟩
      rw [harmonicSeq]
      linarith
  exact (key k).1

/-- **The rising harmonic vector** `𝔥₊ = harmonicR (4 − r)`: `r^k` at `−k`, growing at `k`, `r` the
decay ratio. -/
def risingHarmonicR (n : ℤ) : ℝ := harmonicR (4 - decayRatio) n

/-- **The falling harmonic vector** `𝔥₋ = harmonicR r`: `r^k` at `k`, growing at `−k`, `r` the decay
ratio. -/
def fallingHarmonicR (n : ℤ) : ℝ := harmonicR decayRatio n

theorem two_le_four_sub_decayRatio : 2 ≤ 4 - decayRatio := by linarith [decayRatio_lt_one]

theorem risingHarmonicR_natCast (k : ℕ) :
    risingHarmonicR k = harmonicSeq (4 - decayRatio) k := harmonicR_natCast _ k

theorem risingHarmonicR_neg_natCast (k : ℕ) : risingHarmonicR (-(k : ℤ)) = decayRatio ^ k := by
  rw [risingHarmonicR, harmonicR_neg_natCast, sub_sub_cancel, harmonicSeq_decayRatio]

/-- **`𝔥₋` is the mirror image of `𝔥₊`**: `𝔥₋(n) = 𝔥₊(−n)`. -/
theorem fallingHarmonicR_eq_neg (n : ℤ) : fallingHarmonicR n = risingHarmonicR (-n) := by
  rcases le_or_gt 0 n with hn | hn
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k := ⟨n.toNat, by omega⟩
    rw [risingHarmonicR_neg_natCast, fallingHarmonicR, harmonicR_natCast, harmonicSeq_decayRatio]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -(k : ℤ) := ⟨(-n).toNat, by omega⟩
    rw [neg_neg, risingHarmonicR_natCast, fallingHarmonicR, harmonicR_neg_natCast]

/-- **The rising harmonic vector `𝔥₊` is positive** at every `n`. -/
theorem risingHarmonicR_pos (n : ℤ) : 0 < risingHarmonicR n := by
  rcases le_or_gt 0 n with hn | hn
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k := ⟨n.toNat, by omega⟩
    rw [risingHarmonicR_natCast]
    exact lt_of_lt_of_le (by positivity) (two_pow_le_harmonicSeq two_le_four_sub_decayRatio k)
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -(k : ℤ) := ⟨(-n).toNat, by omega⟩
    rw [risingHarmonicR_neg_natCast]
    exact pow_pos decayRatio_pos k

theorem fallingHarmonicR_pos (n : ℤ) : 0 < fallingHarmonicR n := by
  rw [fallingHarmonicR_eq_neg]; exact risingHarmonicR_pos _

/-- `𝔥₊` tends to `∞` on the positive side. -/
theorem tendsto_risingHarmonicR_natCast :
    Tendsto (fun k : ℕ => risingHarmonicR k) atTop atTop := by
  refine tendsto_atTop_mono (fun k => ?_) (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  rw [risingHarmonicR_natCast]
  exact two_pow_le_harmonicSeq two_le_four_sub_decayRatio k

/-- `𝔥₊` tends to `0` on the negative side. -/
theorem tendsto_risingHarmonicR_neg_natCast :
    Tendsto (fun k : ℕ => risingHarmonicR (-(k : ℤ))) atTop (𝓝 0) := by
  simp_rw [risingHarmonicR_neg_natCast]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one decayRatio_pos.le decayRatio_lt_one

/-- `𝔥₋` tends to `∞` on the negative side. -/
theorem tendsto_fallingHarmonicR_neg_natCast :
    Tendsto (fun k : ℕ => fallingHarmonicR (-(k : ℤ))) atTop atTop := by
  simp_rw [fallingHarmonicR_eq_neg, neg_neg]
  exact tendsto_risingHarmonicR_natCast

/-- `𝔥₋` tends to `0` on the positive side. -/
theorem tendsto_fallingHarmonicR_natCast :
    Tendsto (fun k : ℕ => fallingHarmonicR k) atTop (𝓝 0) := by
  simp_rw [fallingHarmonicR_eq_neg]
  exact tendsto_risingHarmonicR_neg_natCast

/-! ### Harmonic vectors of the conditioned mean matrix -/

theorem upR_pos (n : ℤ) : 0 < upR n := by unfold upR; have := outwardPw_pos n; positivity

theorem downR_pos (n : ℤ) : 0 < downR n := by
  unfold downR
  have : (outwardPw n : ℝ) < 1 := by exact_mod_cast outwardPw_lt_one n
  linarith

/-- A nonnegative real solution `f` of the harmonic recurrence
`(pw/2)·f(n+1) + ((1 − pw)/2)·f(n−1) = f(n)`, with `pw` the upward step probability at `R_n`, is a
harmonic vector of the conditioned mean matrix of the law of the witness on the binary walk. -/
theorem isHarmonic_ofReal_of_recurrence {f : ℤ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (hrec : ∀ n, upR n * f (n + 1) + downR n * f (n - 1) = f n) :
    (binaryWalk.meanMatrix (binaryWalk.extinctionDualRows law.rows)).IsHarmonic
      (fun n => ENNReal.ofReal (f n)) := by
  funext n
  rw [meanMatrix_conditioned_smul_apply, ← ENNReal.ofReal_mul (upR_nonneg n),
    ← ENNReal.ofReal_mul (downR_nonneg n), ← ENNReal.ofReal_add
      (mul_nonneg (upR_nonneg n) (hf _)) (mul_nonneg (downR_nonneg n) (hf _)), hrec]

/-- The rising harmonic vector `𝔥₊` is harmonic for the conditioned mean matrix of the law of the
witness on the binary walk. -/
theorem isHarmonic_risingHarmonicR :
    (binaryWalk.meanMatrix (binaryWalk.extinctionDualRows law.rows)).IsHarmonic
      (fun n => ENNReal.ofReal (risingHarmonicR n)) :=
  isHarmonic_ofReal_of_recurrence (fun n => (risingHarmonicR_pos n).le)
    (upR_mul_harmonicR_add _)

/-- The falling harmonic vector `𝔥₋` is harmonic for the conditioned mean matrix of the law of the
witness on the binary walk. -/
theorem isHarmonic_fallingHarmonicR :
    (binaryWalk.meanMatrix (binaryWalk.extinctionDualRows law.rows)).IsHarmonic
      (fun n => ENNReal.ofReal (fallingHarmonicR n)) :=
  isHarmonic_ofReal_of_recurrence (fun n => (fallingHarmonicR_pos n).le)
    (upR_mul_harmonicR_add _)

/-- **A solution of the harmonic recurrence vanishing at `0` and `1` vanishes**: the recurrence
can be solved forward on the positive side and backward on the negative side. -/
theorem eq_zero_of_recurrence {f : ℤ → ℝ}
    (hrec : ∀ n, upR n * f (n + 1) + downR n * f (n - 1) = f n) (h0 : f 0 = 0) (h1 : f 1 = 0)
    (n : ℤ) : f n = 0 := by
  have hp : ∀ k : ℕ, f k = 0 ∧ f (k + 1) = 0 := by
    intro k
    induction k with
    | zero => exact ⟨by simpa using h0, by simpa using h1⟩
    | succ k ih =>
      refine ⟨by exact_mod_cast ih.2, ?_⟩
      have e := hrec ((k : ℤ) + 1)
      rw [add_sub_cancel_right, ih.1, ih.2, mul_zero, add_zero] at e
      push_cast
      rcases mul_eq_zero.1 e with h | h
      · exact absurd h (upR_pos _).ne'
      · rwa [add_assoc] at h
  have hn : ∀ k : ℕ, f (-(k : ℤ)) = 0 ∧ f (-(k : ℤ) + 1) = 0 := by
    intro k
    induction k with
    | zero => exact ⟨by simpa using h0, by simpa using h1⟩
    | succ k ih =>
      refine ⟨?_, by rw [show -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) by push_cast; ring]; exact ih.1⟩
      have e := hrec (-(k : ℤ))
      rw [ih.1, ih.2, mul_zero, zero_add] at e
      rcases mul_eq_zero.1 e with h | h
      · exact absurd h (downR_pos _).ne'
      · rwa [show -(k : ℤ) - 1 = -((k + 1 : ℕ) : ℤ) by push_cast; ring] at h
  rcases le_or_gt 0 n with hn' | hn'
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k := ⟨n.toNat, by omega⟩
    exact (hp k).1
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -(k : ℤ) := ⟨(-n).toNat, by omega⟩
    exact (hn k).1

/-- **Every finite harmonic vector of the conditioned mean matrix is a nonnegative combination of
`𝔥₊` and `𝔥₋`**, and every such combination is one. Here the conditioned mean matrix is that of the
law of the witness on the binary walk, and `𝔥₊` and `𝔥₋` are the rising and the falling harmonic
vector. -/
theorem isHarmonic_iff_exists_eq_combination (h : ℤ → ℝ≥0∞) (hfin : ∀ n, h n ≠ ⊤) :
    (binaryWalk.meanMatrix (binaryWalk.extinctionDualRows law.rows)).IsHarmonic h ↔
      ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧
        h = fun n => ENNReal.ofReal (α * risingHarmonicR n + β * fallingHarmonicR n) := by
  have hrecR : ∀ n, upR n * risingHarmonicR (n + 1) + downR n * risingHarmonicR (n - 1) =
      risingHarmonicR n := upR_mul_harmonicR_add _
  have hrecF : ∀ n, upR n * fallingHarmonicR (n + 1) + downR n * fallingHarmonicR (n - 1) =
      fallingHarmonicR n := upR_mul_harmonicR_add _
  constructor
  · intro hh
    -- the real recurrence of `h`
    have hrec : ∀ n, upR n * (h (n + 1)).toReal + downR n * (h (n - 1)).toReal =
        (h n).toReal := fun n => by
      have e := congrFun hh n
      rw [meanMatrix_conditioned_smul_apply] at e
      rw [← e, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin _))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin _)), ENNReal.toReal_mul,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (upR_nonneg n),
        ENNReal.toReal_ofReal (downR_nonneg n)]
    set r := decayRatio
    have hr0 : risingHarmonicR 0 = 1 := harmonicR_zero _
    have hr1 : risingHarmonicR 1 = 4 - r := harmonicR_one _
    have hf0 : fallingHarmonicR 0 = 1 := harmonicR_zero _
    have hf1 : fallingHarmonicR 1 = r := harmonicR_one _
    have hden : (4 : ℝ) - 2 * r ≠ 0 := by have := decayRatio_lt_one; linarith
    set x0 := (h 0).toReal
    set x1 := (h 1).toReal
    set α := (x1 - r * x0) / (4 - 2 * r)
    set β := ((4 - r) * x0 - x1) / (4 - 2 * r)
    have hαβ0 : α + β = x0 := by
      simp only [α, β]; rw [← add_div, div_eq_iff hden]; ring
    have hαβ1 : α * (4 - r) + β * r = x1 := by
      simp only [α, β]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hden]; ring
    have hcomb : ∀ n, (h n).toReal = α * risingHarmonicR n + β * fallingHarmonicR n := by
      intro n
      have := eq_zero_of_recurrence (f := fun n => (h n).toReal -
        (α * risingHarmonicR n + β * fallingHarmonicR n))
        (fun n => by linear_combination hrec n - α * hrecR n - β * hrecF n)
        (by simp only [hr0, hf0]; linarith)
        (by simp only [hr1, hf1]; linarith) n
      linarith
    have hnn : ∀ n, 0 ≤ α * risingHarmonicR n + β * fallingHarmonicR n := fun n =>
      (hcomb n) ▸ ENNReal.toReal_nonneg
    -- both coefficients are nonnegative: compare the growing and the vanishing sides
    have hneg : ∀ (a b : ℝ) (g d : ℕ → ℝ), (∀ k, 0 < g k) → Tendsto g atTop atTop →
        Tendsto d atTop (𝓝 0) → (∀ k, 0 ≤ a * d k + b * g k) → 0 ≤ b := by
      intro a b g d hg hgt hd hk
      by_contra hb
      replace hb := not_le.1 hb
      have hlim : Tendsto (fun k => a * d k + b * g k) atTop atBot := by
        have h1 : Tendsto (fun k => a * d k) atTop (𝓝 0) := by simpa using hd.const_mul a
        exact Tendsto.add_atBot h1 (hgt.const_mul_atTop_of_neg hb)
      obtain ⟨k, hk'⟩ := (hlim.eventually (eventually_lt_atBot (-1))).exists
      linarith [hk k]
    have hβ : 0 ≤ β := hneg α β (fun k => fallingHarmonicR (-(k : ℤ))) (fun k =>
      risingHarmonicR (-(k : ℤ))) (fun k => fallingHarmonicR_pos _)
      tendsto_fallingHarmonicR_neg_natCast tendsto_risingHarmonicR_neg_natCast
      (fun k => hnn _)
    have hα : 0 ≤ α := hneg β α (fun k => risingHarmonicR k) (fun k => fallingHarmonicR k)
      (fun k => risingHarmonicR_pos _) tendsto_risingHarmonicR_natCast
      tendsto_fallingHarmonicR_natCast (fun k => by linarith [hnn k])
    refine ⟨α, β, hα, hβ, funext fun n => ?_⟩
    rw [← hcomb n, ENNReal.ofReal_toReal (hfin n)]
  · rintro ⟨α, β, hα, hβ, rfl⟩
    exact isHarmonic_ofReal_of_recurrence (fun n => add_nonneg
      (mul_nonneg hα (risingHarmonicR_pos n).le) (mul_nonneg hβ (fallingHarmonicR_pos n).le))
      (fun n => by linear_combination α * hrecR n + β * hrecF n)

/-! ### The fibre of the conditioned law -/

/-- The conditioned law of the law of the witness, as a law. -/
abbrev conditionedLaw : binaryWalk.ProperLaw := law.conditionedLaw extinctionVector_law_pos

theorem conditionedLaw_rows_eq : conditionedLaw.rows = binaryWalk.extinctionDualRows law.rows :=
  rfl

/-- The conditioned law has finite expected charge at the unit charge, and it is strictly positive.
-/
theorem conditionedLaw_mem_lawsOfFiniteExpectedCharge :
    conditionedLaw ∈ binaryWalk.lawsOfFiniteExpectedCharge binaryWalk.unitCharge := by
  refine ⟨fun n p => ?_, fun n => ?_⟩
  · change 0 < binaryWalk.extinctionDualRows law.rows n p
    rw [conditionedLaw_rows]
    exact isPositiveLaw_outwardLaw (by norm_num) (by rw [← NNReal.coe_lt_coe]; norm_num) n p
  · rw [expectedCharge_eq_of_tsum_mul_refCount_eq (r := ((1 / 2 : ℝ≥0) : ℝ≥0∞)) (d := 1)
      (fun m => by rw [conditionedLaw_rows_eq, conditionedLaw_rows]
                   exact tsum_outwardLaw_mul_refCount m)
      (fun m => congrFun (chargePerNode_unitCharge conditionedLaw) m)]
    refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 ?_) ENNReal.one_ne_top
    rw [ne_eq, tsub_eq_zero_iff_le, not_le]
    exact_mod_cast (show (1 / 2 : ℝ≥0) < 1 by rw [← NNReal.coe_lt_coe]; norm_num)

/-- **The fibre of the conditioned law is exactly a quadrant**: at the unit charge, a profile is a
share profile whose chart is the conditioned law iff it is the family of the conditioned law at
`Γ̄ + α𝔥₊ + β𝔥₋` for some `α, β ≥ 0`, `Γ̄` the conditioned law's expected charge. -/
theorem chart_eq_conditionedLaw_iff (m : ∀ n, binaryWalk.Production n → ℝ≥0∞) :
    (binaryWalk.IsShareProfile m ∧ binaryWalk.chart binaryWalk.unitCharge m = conditionedLaw.rows)
      ↔ ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ m = binaryWalk.lawFamily binaryWalk.unitCharge conditionedLaw
        (binaryWalk.expectedCharge binaryWalk.unitCharge conditionedLaw.rows +
          fun n => ENNReal.ofReal (α * risingHarmonicR n + β * fallingHarmonicR n)) := by
  have hG := CoreRuleCombinationsWitness.productive_binaryWalk
  have hbij := bijOn_chart_harmonicPart hG (hasChargeFloor_unitCharge (G := binaryWalk))
  constructor
  · rintro ⟨hm, hc⟩
    obtain ⟨-, hfin, hh⟩ := hbij.mapsTo hm
    simp only at hfin hh
    rw [hc] at hh
    obtain ⟨α, β, hα, hβ, he⟩ := (isHarmonic_iff_exists_eq_combination _ hfin).1 hh
    refine ⟨α, β, hα, hβ, ?_⟩
    rw [← he]
    exact eq_lawFamily_add_harmonicPart hG hasChargeFloor_unitCharge hm hc
  · rintro ⟨α, β, hα, hβ, rfl⟩
    set h : ℤ → ℝ≥0∞ := fun n => ENNReal.ofReal (α * risingHarmonicR n + β * fallingHarmonicR n)
    have hfin : ∀ n, h n ≠ ⊤ := fun _ => ENNReal.ofReal_ne_top
    have hh := (isHarmonic_iff_exists_eq_combination h hfin).2 ⟨α, β, hα, hβ, rfl⟩
    obtain ⟨m', hm', he⟩ := hbij.surjOn
      (show (conditionedLaw.rows, h) ∈ _ from ⟨⟨_, conditionedLaw_mem_lawsOfFiniteExpectedCharge,
        rfl⟩, hfin, hh⟩)
    simp only [Prod.mk.injEq] at he
    have hm'eq := eq_lawFamily_add_harmonicPart hG hasChargeFloor_unitCharge hm' he.1
    rw [he.2] at hm'eq
    rw [← hm'eq]
    exact ⟨hm', he.1⟩

/-- **Distinct pairs give distinct profiles**: for `α, β, α', β' ≥ 0`, equal families of the
conditioned law at `Γ̄ + α𝔥₊ + β𝔥₋` and at `Γ̄ + α'𝔥₊ + β'𝔥₋` force `α = α'` and `β = β'`. Here `Γ̄`
is the conditioned law's expected charge and the charge is the unit charge. -/
theorem lawFamily_combination_injective {α β α' β' : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hα' : 0 ≤ α') (hβ' : 0 ≤ β')
    (h : binaryWalk.lawFamily binaryWalk.unitCharge conditionedLaw
        (binaryWalk.expectedCharge binaryWalk.unitCharge conditionedLaw.rows +
          fun n => ENNReal.ofReal (α * risingHarmonicR n + β * fallingHarmonicR n)) =
      binaryWalk.lawFamily binaryWalk.unitCharge conditionedLaw
        (binaryWalk.expectedCharge binaryWalk.unitCharge conditionedLaw.rows +
          fun n => ENNReal.ofReal (α' * risingHarmonicR n + β' * fallingHarmonicR n))) :
    α = α' ∧ β = β' := by
  have hQ := conditionedLaw_mem_lawsOfFiniteExpectedCharge.2
  have hnn : ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b → ∀ n,
      0 ≤ a * risingHarmonicR n + b * fallingHarmonicR n := fun a b ha hb n =>
    add_nonneg (mul_nonneg ha (risingHarmonicR_pos n).le)
      (mul_nonneg hb (fallingHarmonicR_pos n).le)
  have hpart := fun (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) =>
    harmonicPart_lawFamily_add hasChargeFloor_unitCharge hQ
      ((isHarmonic_iff_exists_eq_combination _ fun _ => ENNReal.ofReal_ne_top).2
        ⟨a, b, ha, hb, rfl⟩) fun _ => ENNReal.ofReal_ne_top
  have e := hpart α β hα hβ
  rw [h, hpart α' β' hα' hβ'] at e
  have e0 := congrFun e 0
  have e1 := congrFun e 1
  rw [ENNReal.ofReal_eq_ofReal_iff (hnn α' β' hα' hβ' 0) (hnn α β hα hβ 0)] at e0
  rw [ENNReal.ofReal_eq_ofReal_iff (hnn α' β' hα' hβ' 1) (hnn α β hα hβ 1)] at e1
  rw [show risingHarmonicR 0 = 1 from harmonicR_zero _,
    show fallingHarmonicR 0 = 1 from harmonicR_zero _] at e0
  rw [show risingHarmonicR 1 = 4 - decayRatio from harmonicR_one _,
    show fallingHarmonicR 1 = decayRatio from harmonicR_one _] at e1
  have hden : (4 : ℝ) - 2 * decayRatio ≠ 0 := by have := decayRatio_lt_one; linarith
  have hαα : (α - α') * (4 - 2 * decayRatio) = 0 := by
    linear_combination decayRatio * e0 - e1
  rcases mul_eq_zero.1 hαα with h1 | h1
  · constructor <;> linarith
  · exact absurd h1 hden

end ThirdFixedPointWitness

end CountableSkeleton

end PricedGrammars
