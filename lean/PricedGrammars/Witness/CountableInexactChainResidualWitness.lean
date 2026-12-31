/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableChainWitness
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The inexactness residual of the pass/stop chain, in nats

On the chain `R_n → a | ⟨R_{n+1}⟩` at the unit charge and the profile
`sp(a at R_n) = 1/(2(2 + 2^n))`, the least fixed point prices the law `(1/2, 1/2)`, whose
read-off is `rtr = (1/4, 3/4)` at every rule, and the visits from `R_0` are `2^{−n}` at `R_n`.
The inexactness residual from `R_0` is therefore `Σ_n 2^{−n}·KL(rtr|_{R_n} ‖ sp|_{R_n})`. Its
term at `R_0` has the closed form `(1/4)·ln(3/2) + (3/4)·ln(9/10)`. The whole residual is
`(3/2)·ln(3/4) + Σ_n 2^{−n}·((1/4)·ln(1 + 2^{1−n}) − (3/4)·ln(1 − a_n))` with
`a_n = 1/(2(2 + 2^n))`, and lies strictly between `0.17426` and `0.17430`.

## Main definitions

* `CountableSkeleton.InexactChainResidualWitness.stopShare` — `a_n = 1/(2(2 + 2^n))`, the real
  value of the terminal share at `R_n`.
* `CountableSkeleton.InexactChainResidualWitness.levelDivergence` — the divergence
  `(1/4)·ln(1/(4a_n)) + (3/4)·ln(3/(4(1 − a_n)))` of `rtr` from the profile at `R_n`.
* `CountableSkeleton.InexactChainResidualWitness.levelRemainder` —
  `(1/4)·ln(1 + 2^{1−n}) − (3/4)·ln(1 − a_n)`.

## Main results

* `CountableSkeleton.InexactChainResidualWitness.discDiv_zero`,
  `CountableSkeleton.InexactChainResidualWitness.treeLawVisitation_mul_discDiv_zero` — the
  contribution of `R_0` is exactly `(1/4)·ln(3/2) + (3/4)·ln(9/10)` nats.
* `CountableSkeleton.InexactChainResidualWitness.inexactnessResidual_eq_ofReal_tsum` — the residual
  from `R_0` is `Σ_n 2^{−n}·levelDivergence n`.
* `CountableSkeleton.InexactChainResidualWitness.inexactnessResidual_eq` — the residual from `R_0`
  is `(3/2)·ln(3/4) + Σ_n 2^{−n}·levelRemainder n`.
* `CountableSkeleton.InexactChainResidualWitness.inexactnessResidual_bracket`,
  `CountableSkeleton.InexactChainResidualWitness.tsum_levelDivergence_mem` —
  `0.17426 < inx_{R_0}(sp) < 0.17430`, in `[0, ∞]` and for the real series.

## Modeling decisions

* **Nats.** Divergences are in natural logarithms, as `InformationTheory.discDiv` is; the residual
  is the library's `CountableSkeleton.inexactnessResidual` at the start `R_0`.
* **The bracket** reads `ln 2` from `Real.log_two_gt_d9`, `Real.log_two_lt_d9` and every other
  logarithm from the alternating series of `ln(1 − y)` at `|y| ≤ 1/4` with its remainder bound,
  keeps the first eight levels, and bounds the rest by `Σ_{n ≥ 8} 4^{−n}`.

## Scope

This module is a witness: one hand-built chain. The residual from `R_0` is given as a series and
a rational bracket, not in closed form; whether the series has an elementary closed form is not
decided here.

## Tags

witness, countable skeleton, chain grammar, inexactness residual, relative entropy, nats
-/

@[expose] public section

noncomputable section

open Filter Topology Finset InformationTheory

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace InexactChainResidualWitness

open InexactChainWitness

/-- **The terminal share at `R_n`** as a real number: `a_n = 1/(2(2 + 2^n))`. -/
def stopShare (n : ℕ) : ℝ := 1 / (2 * (2 + 2 ^ n))

/-- **The divergence at `R_n`** of the read-off `(1/4, 3/4)` from the profile `(a_n, 1 − a_n)`:
`(1/4)·ln(1/(4a_n)) + (3/4)·ln(3/(4(1 − a_n)))`. -/
def levelDivergence (n : ℕ) : ℝ :=
  1 / 4 * Real.log (1 / 4 / stopShare n) + 3 / 4 * Real.log (3 / 4 / (1 - stopShare n))

/-- **The remainder at `R_n`** once the part linear in `n` is summed:
`(1/4)·ln(1 + 2^{1−n}) − (3/4)·ln(1 − a_n)`. -/
def levelRemainder (n : ℕ) : ℝ :=
  1 / 4 * Real.log (1 + 2 / 2 ^ n) - 3 / 4 * Real.log (1 - stopShare n)

theorem stopShare_pos (n : ℕ) : 0 < stopShare n := by unfold stopShare; positivity

theorem stopShare_le (n : ℕ) : stopShare n ≤ 1 / (2 * 2 ^ n) := by
  unfold stopShare
  gcongr
  linarith

theorem stopShare_le_sixth (n : ℕ) : stopShare n ≤ 1 / 6 := by
  unfold stopShare
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  linarith

/-- The real values of the profile `shares` of the pass/stop chain at `R_n`. -/
theorem toReal_shares (n : ℕ) (b : passStop.Production n) :
    (shares n b).toReal = if b then 1 - stopShare n else stopShare n := by
  cases b
  · simp only [shares, Bool.false_eq_true, if_false, stopShare]
    rw [ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
      show ((2 : ℝ≥0∞) + 2 ^ n).toReal = 2 + 2 ^ n from toReal_solvedCharge n, one_div]
  · rw [toReal_shares_true, if_pos rfl, stopShare]
    field_simp
    ring

/-- The real values of the read-off of the priced law at the unit charge and the profile `shares`.
-/
theorem toReal_readOffPricedLaw (n : ℕ) (b : passStop.Production n) :
    (passStop.readOffPricedLaw passStop.unitCharge shares n b).toReal =
      if b then 3 / 4 else 1 / 4 := by
  rw [readOffPricedLaw_eq]
  cases b <;> simp [ENNReal.toReal_div]

/-- **The divergence at `R_n`**: `KL(rtr|_{R_n} ‖ sp|_{R_n}) = levelDivergence n`. Here the charge
is the unit charge, `sp` is the profile `shares` and `rtr` is the read-off of the law it prices. -/
theorem discDiv_eq (n : ℕ) :
    discDiv (passStop.readOffPricedLaw passStop.unitCharge shares n) (shares n) =
      ENNReal.ofReal (levelDivergence n) := by
  have ha := stopShare_pos n
  have ha1 : 0 < 1 - stopShare n := by linarith [stopShare_le_sixth n]
  rw [discDiv, tsum_bool]
  simp only [toReal_readOffPricedLaw, toReal_shares, Bool.false_eq_true, if_false, if_true]
  rw [klTerm, if_neg (by norm_num), if_neg (not_le.mpr ha), klTerm, if_neg (by norm_num),
    if_neg (not_le.mpr ha1), ← ENNReal.ofReal_add (sub_add_nonneg_of_pos (by norm_num) ha)
      (sub_add_nonneg_of_pos (by norm_num) ha1), levelDivergence]
  congr 1
  ring

/-- The divergence at `R_n` is nonnegative. -/
theorem levelDivergence_nonneg (n : ℕ) : 0 ≤ levelDivergence n := by
  have ha := stopShare_pos n
  have ha1 : 0 < 1 - stopShare n := by linarith [stopShare_le_sixth n]
  have h := add_nonneg (sub_add_nonneg_of_pos (by norm_num : (0 : ℝ) < 1 / 4) ha)
    (sub_add_nonneg_of_pos (by norm_num : (0 : ℝ) < 3 / 4) ha1)
  have he : levelDivergence n = 1 / 4 * Real.log (1 / 4 / stopShare n) - 1 / 4 + stopShare n +
      (3 / 4 * Real.log (3 / 4 / (1 - stopShare n)) - 3 / 4 + (1 - stopShare n)) := by
    rw [levelDivergence]
    ring
  rw [he]
  exact h

/-- **The visits from `R_0`**: the tree-law visitation of the output's mean matrix is `2^{−n}` at
`(R_0, R_n)`. Here the charge is the unit charge and the profile is `shares`. -/
theorem treeLawVisitation_zero (n : ℕ) :
    (passStop.meanMatrix (passStop.pricingOutput passStop.unitCharge shares
      (passStop.chargedLfp passStop.unitCharge shares))).green 0 n = 2⁻¹ ^ n := by
  rw [pricingOutput_chargedLfp, NonnegKernel.green_apply,
    tsum_eq_single n fun j hj => by rw [chain_meanMatrix_pow_apply, if_neg (by omega)]]
  rw [chain_meanMatrix_pow_apply, if_pos (by omega)]
  simp [chainMean_halfLaw]

/-- **The contribution of `R_n`** to the residual from `R_0` is `2^{−n}·levelDivergence n`. Here the
charge is the unit charge and the profile is `shares`. -/
theorem treeLawVisitation_mul_discDiv (n : ℕ) :
    (passStop.meanMatrix (passStop.pricingOutput passStop.unitCharge shares
        (passStop.chargedLfp passStop.unitCharge shares))).green 0 n *
      discDiv (passStop.readOffPricedLaw passStop.unitCharge shares n) (shares n) =
      ENNReal.ofReal ((1 / 2) ^ n * levelDivergence n) := by
  rw [treeLawVisitation_zero, discDiv_eq, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by
      norm_num),
    one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]

/-- **The divergence at `R_0`** is `(1/4)·ln(3/2) + (3/4)·ln(9/10)` nats. Here the charge is the
unit charge and the profile is `shares`. -/
theorem discDiv_zero :
    discDiv (passStop.readOffPricedLaw passStop.unitCharge shares 0) (shares 0) =
      ENNReal.ofReal (1 / 4 * Real.log (3 / 2) + 3 / 4 * Real.log (9 / 10)) := by
  rw [discDiv_eq, levelDivergence, stopShare]
  norm_num

/-- **The contribution of `R_0` to the residual from `R_0`** (visited once) is
`(1/4)·ln(3/2) + (3/4)·ln(9/10)` nats. Here the charge is the unit charge and the profile is
`shares`. -/
theorem treeLawVisitation_mul_discDiv_zero :
    (passStop.meanMatrix (passStop.pricingOutput passStop.unitCharge shares
        (passStop.chargedLfp passStop.unitCharge shares))).green 0 0 *
      discDiv (passStop.readOffPricedLaw passStop.unitCharge shares 0) (shares 0) =
      ENNReal.ofReal (1 / 4 * Real.log (3 / 2) + 3 / 4 * Real.log (9 / 10)) := by
  rw [treeLawVisitation_zero, pow_zero, one_mul, discDiv_zero]

/-- The divergence at `R_n` splits into a part linear in `n`, a constant and the remainder. -/
theorem levelDivergence_eq (n : ℕ) :
    levelDivergence n =
      1 / 4 * (((n : ℝ) - 1) * Real.log 2) + 3 / 4 * Real.log (3 / 4) + levelRemainder n := by
  have ha := stopShare_pos n
  have ha1 : 0 < 1 - stopShare n := by linarith [stopShare_le_sixth n]
  have h1 : 1 / 4 / stopShare n = (2 : ℝ) ^ n / 2 * (1 + 2 / 2 ^ n) := by
    unfold stopShare
    field_simp
    ring
  rw [levelDivergence, levelRemainder, h1, Real.log_mul (by positivity) (by positivity),
    Real.log_div (by positivity) (by norm_num), Real.log_pow,
    Real.log_div (by norm_num) ha1.ne']
  ring

/-- The remainder at `R_n` lies in `[0, 2^{−n}]`. -/
theorem levelRemainder_mem (n : ℕ) : 0 ≤ levelRemainder n ∧ levelRemainder n ≤ (1 / 2) ^ n := by
  have ha := stopShare_pos n
  have ha6 := stopShare_le_sixth n
  have hale := stopShare_le n
  have ha1 : 0 < 1 - stopShare n := by linarith
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have hlog1 : 0 ≤ Real.log (1 + 2 / 2 ^ n) :=
    Real.log_nonneg (by have := div_pos two_pos hp; linarith)
  have hlog1' : Real.log (1 + 2 / 2 ^ n) ≤ 2 / 2 ^ n := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 2 / 2 ^ n)
    linarith
  have hlog2 : Real.log (1 - stopShare n) ≤ 0 := Real.log_nonpos ha1.le (by linarith)
  have hlog2' : 1 - 1 / (1 - stopShare n) ≤ Real.log (1 - stopShare n) := by
    have := Real.one_sub_inv_le_log_of_pos ha1
    rwa [one_div]
  have hq : 1 / (1 - stopShare n) - 1 ≤ 6 / 5 * stopShare n := by
    rw [div_sub_one ha1.ne', div_le_iff₀ ha1]
    nlinarith
  have hpow : ((1 : ℝ) / 2) ^ n = 1 / 2 ^ n := by rw [div_pow, one_pow]
  have hs : stopShare n ≤ 1 / 2 * (1 / 2 ^ n) :=
    hale.trans_eq (one_div_mul_one_div 2 (2 ^ n)).symm
  refine ⟨by unfold levelRemainder; nlinarith, ?_⟩
  unfold levelRemainder
  rw [hpow]
  have h2 : Real.log (1 + 2 / 2 ^ n) ≤ 2 * (1 / 2 ^ n) := hlog1'.trans_eq (by ring)
  linarith

/-- The weighted remainders are summable. -/
theorem summable_levelRemainder : Summable fun n => (1 / 2 : ℝ) ^ n * levelRemainder n := by
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (levelRemainder_mem n).1)
    (fun n => ?_) (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num))
  calc (1 / 2 : ℝ) ^ n * levelRemainder n ≤ (1 / 2) ^ n * (1 / 2) ^ n :=
        mul_le_mul_of_nonneg_left (levelRemainder_mem n).2 (by positivity)
    _ = (1 / 4) ^ n := by rw [← mul_pow]; norm_num

/-- The weighted divergences, split into a part linear in `n`, a geometric part and the
remainders. -/
theorem weighted_levelDivergence_eq (n : ℕ) :
    (1 / 2 : ℝ) ^ n * levelDivergence n =
      1 / 4 * Real.log 2 * ((n : ℝ) * (1 / 2) ^ n) +
        (3 / 4 * Real.log (3 / 4) - 1 / 4 * Real.log 2) * (1 / 2) ^ n +
        (1 / 2) ^ n * levelRemainder n := by
  rw [levelDivergence_eq]
  ring

/-- The weighted divergences are summable. -/
theorem summable_levelDivergence : Summable fun n => (1 / 2 : ℝ) ^ n * levelDivergence n := by
  simp_rw [weighted_levelDivergence_eq]
  have hn : Summable fun n : ℕ => (n : ℝ) * (1 / 2) ^ n := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
  exact ((hn.mul_left _).add (summable_geometric_two.mul_left _)).add summable_levelRemainder

/-- **The residual series**: `Σ_n 2^{−n}·levelDivergence n` is
`(3/2)·ln(3/4) + Σ_n 2^{−n}·levelRemainder n`; the part linear in `n` sums to zero. -/
theorem tsum_levelDivergence :
    ∑' n, (1 / 2 : ℝ) ^ n * levelDivergence n =
      3 / 2 * Real.log (3 / 4) + ∑' n, (1 / 2 : ℝ) ^ n * levelRemainder n := by
  simp_rw [weighted_levelDivergence_eq]
  have hn : Summable fun n : ℕ => (n : ℝ) * (1 / 2) ^ n := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
  have htn : ∑' n : ℕ, (n : ℝ) * (1 / 2) ^ n = 2 := by
    rw [tsum_coe_mul_geometric_of_norm_lt_one (by norm_num)]
    norm_num
  rw [((hn.mul_left _).add (summable_geometric_two.mul_left _)).tsum_add summable_levelRemainder,
    (hn.mul_left _).tsum_add (summable_geometric_two.mul_left _), tsum_mul_left, tsum_mul_left,
    htn, tsum_geometric_two]
  ring

/-- **The residual from `R_0` as a series**: `inx_{R_0}(sp) = Σ_n 2^{−n}·levelDivergence n`. Here
the charge is the unit charge and `sp` is the profile `shares`. -/
theorem inexactnessResidual_eq_ofReal_tsum :
    passStop.inexactnessResidual passStop.unitCharge shares 0 =
      ENNReal.ofReal (∑' n, (1 / 2 : ℝ) ^ n * levelDivergence n) := by
  rw [ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (by positivity)
    (levelDivergence_nonneg n)) summable_levelDivergence, inexactnessResidual]
  exact tsum_congr treeLawVisitation_mul_discDiv

/-- **The residual from `R_0`**: `inx_{R_0}(sp) = (3/2)·ln(3/4) + Σ_n 2^{−n}·levelRemainder n`. Here
the charge is the unit charge and `sp` is the profile `shares`. -/
theorem inexactnessResidual_eq :
    passStop.inexactnessResidual passStop.unitCharge shares 0 =
      ENNReal.ofReal (3 / 2 * Real.log (3 / 4) + ∑' n, (1 / 2 : ℝ) ^ n * levelRemainder n) := by
  rw [inexactnessResidual_eq_ofReal_tsum, tsum_levelDivergence]

/-! ### The bracket -/

/-- The alternating series of `ln(1 − y)` at `|y| ≤ 1/4`, truncated after `k` terms, is within
`(4/3)·|y|^{k+1}`. -/
theorem log_one_sub_mem (y : ℝ) (hy : |y| ≤ 1 / 4) (k : ℕ) :
    -(∑ i ∈ range k, y ^ (i + 1) / (i + 1)) - 4 / 3 * |y| ^ (k + 1) ≤ Real.log (1 - y) ∧
      Real.log (1 - y) ≤ -(∑ i ∈ range k, y ^ (i + 1) / (i + 1)) + 4 / 3 * |y| ^ (k + 1) := by
  have h := Real.abs_log_sub_add_sum_range_le (by linarith : |y| < 1) k
  have hy0 := abs_nonneg y
  have hb : |y| ^ (k + 1) / (1 - |y|) ≤ 4 / 3 * |y| ^ (k + 1) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [pow_nonneg hy0 (k + 1)]
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

/-- The remainder series lies within `4^{−8}·(4/3)` above its first eight terms. -/
theorem tsum_levelRemainder_mem :
    ∑ i ∈ range 8, (1 / 2 : ℝ) ^ i * levelRemainder i ≤ ∑' n, (1 / 2 : ℝ) ^ n * levelRemainder n ∧
      ∑' n, (1 / 2 : ℝ) ^ n * levelRemainder n ≤
        ∑ i ∈ range 8, (1 / 2 : ℝ) ^ i * levelRemainder i + (1 / 4) ^ 8 * (4 / 3) := by
  rw [← summable_levelRemainder.sum_add_tsum_nat_add 8]
  have hsum := (summable_nat_add_iff 8).mpr summable_levelRemainder
  have hgeo : Summable fun i : ℕ => (1 / 4 : ℝ) ^ (i + 8) :=
    (summable_nat_add_iff 8).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  have hle : ∑' i, (1 / 2 : ℝ) ^ (i + 8) * levelRemainder (i + 8) ≤ (1 / 4) ^ 8 * (4 / 3) := by
    calc ∑' i, (1 / 2 : ℝ) ^ (i + 8) * levelRemainder (i + 8) ≤ ∑' i, (1 / 4 : ℝ) ^ (i + 8) := by
          refine hsum.tsum_le_tsum (fun i => ?_) hgeo
          calc (1 / 2 : ℝ) ^ (i + 8) * levelRemainder (i + 8) ≤
                (1 / 2) ^ (i + 8) * (1 / 2) ^ (i + 8) :=
                mul_le_mul_of_nonneg_left (levelRemainder_mem _).2 (by positivity)
            _ = (1 / 4) ^ (i + 8) := by rw [← mul_pow]; norm_num
      _ = (1 / 4) ^ 8 * (4 / 3) := by
          simp_rw [pow_add]
          rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          norm_num
  have h0 : 0 ≤ ∑' i, (1 / 2 : ℝ) ^ (i + 8) * levelRemainder (i + 8) :=
    tsum_nonneg fun i => mul_nonneg (by positivity) (levelRemainder_mem _).1
  constructor <;> linarith

/-- **The residual from `R_0` in real form lies in `(0.17426, 0.17430)`.** -/
theorem tsum_levelDivergence_mem :
    17426 / 100000 < ∑' n, (1 / 2 : ℝ) ^ n * levelDivergence n ∧
      ∑' n, (1 / 2 : ℝ) ^ n * levelDivergence n < 17430 / 100000 := by
  rw [tsum_levelDivergence]
  obtain ⟨hlo, hhi⟩ := tsum_levelRemainder_mem
  set E := ∑' n, (1 / 2 : ℝ) ^ n * levelRemainder n
  simp only [sum_range_succ, sum_range_zero, levelRemainder, stopShare] at hlo hhi
  norm_num at hlo hhi
  have h3 : Real.log 3 = 2 * Real.log 2 + Real.log (3 / 4) := by
    rw [two_mul, ← Real.log_mul (x := 2) (y := 2) two_ne_zero two_ne_zero,
      ← Real.log_mul (x := 2 * 2) (y := 3 / 4) (by norm_num) (by norm_num)]
    norm_num
  have h32 : Real.log (3 / 2) = Real.log 2 + Real.log (3 / 4) := by
    rw [← Real.log_mul (x := 2) (y := 3 / 4) two_ne_zero (by norm_num)]
    norm_num
  have l2a := Real.log_two_gt_d9
  have l2b := Real.log_two_lt_d9
  have b1 := log_one_sub_mem (1 / 4) (by norm_num [abs_of_pos]) 14
  have b2 := log_one_sub_mem (1 / 6) (by norm_num [abs_of_pos]) 10
  have b3 := log_one_sub_mem (1 / 8) (by norm_num [abs_of_pos]) 8
  have b4 := log_one_sub_mem (1 / 12) (by norm_num [abs_of_pos]) 8
  have b5 := log_one_sub_mem (-1 / 4) (by norm_num [abs_of_neg]) 14
  have b6 := log_one_sub_mem (1 / 20) (by norm_num [abs_of_pos]) 6
  have b7 := log_one_sub_mem (-1 / 8) (by norm_num [abs_of_neg]) 8
  have b8 := log_one_sub_mem (1 / 36) (by norm_num [abs_of_pos]) 6
  have b9 := log_one_sub_mem (-1 / 16) (by norm_num [abs_of_neg]) 6
  have b10 := log_one_sub_mem (1 / 68) (by norm_num [abs_of_pos]) 6
  have b11 := log_one_sub_mem (-1 / 32) (by norm_num [abs_of_neg]) 6
  have b12 := log_one_sub_mem (1 / 132) (by norm_num [abs_of_pos]) 6
  have b13 := log_one_sub_mem (-1 / 64) (by norm_num [abs_of_neg]) 6
  have b14 := log_one_sub_mem (1 / 260) (by norm_num [abs_of_pos]) 6
  norm_num [sum_range_succ, abs_of_pos, abs_of_neg] at b1 b2 b3 b4 b5 b6 b7
  norm_num [sum_range_succ, abs_of_pos, abs_of_neg] at b8 b9 b10 b11
  norm_num [sum_range_succ, abs_of_pos, abs_of_neg] at b12 b13 b14
  rw [h3, h32] at hlo hhi
  constructor
  · linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2, b5.1, b5.2, b6.1, b6.2, b7.1, b7.2,
      b8.1, b8.2, b9.1, b9.2, b10.1, b10.2, b11.1, b11.2, b12.1, b12.2, b13.1, b13.2, b14.1,
      b14.2]
  · linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2, b5.1, b5.2, b6.1, b6.2, b7.1, b7.2,
      b8.1, b8.2, b9.1, b9.2, b10.1, b10.2, b11.1, b11.2, b12.1, b12.2, b13.1, b13.2, b14.1,
      b14.2]

/-- **The inexactness residual from `R_0` lies strictly between `0.17426` and `0.17430` nats.** Here
the charge is the unit charge and the profile is `shares`. -/
theorem inexactnessResidual_bracket :
    ENNReal.ofReal (17426 / 100000) < passStop.inexactnessResidual passStop.unitCharge shares 0 ∧
      passStop.inexactnessResidual passStop.unitCharge shares 0 <
        ENNReal.ofReal (17430 / 100000) := by
  obtain ⟨h1, h2⟩ := tsum_levelDivergence_mem
  rw [inexactnessResidual_eq_ofReal_tsum]
  exact ⟨(ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr h1,
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr h2⟩

end InexactChainResidualWitness

end CountableSkeleton

end PricedGrammars

end
