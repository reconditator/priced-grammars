/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.RClassification
public import PricedGrammars.Countable.CoreRuleSet
public import PricedGrammars.Countable.LawClasses
public import PricedGrammars.Witness.CountableTwoFatesClimbWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegKernel.FirstReturnRoot
import PricedGrammars.Classical.NonnegKernel.GlobalRateIrreducible
import PricedGrammars.Classical.NonnegKernel.RPositivity
import PricedGrammars.Countable.CoreRuleSetFinishing
import PricedGrammars.Countable.LocalSurvival
import PricedGrammars.Countable.RuleConstantChargePerNode

/-!
# One mean matrix, two fates: the rates and the open-block bit

The climb with returns of `PricedGrammars.Witness.CountableTwoFatesClimbWitness` (rules `R_n`,
`n ≥ 0`, `R_n → ⟨R_{n+1}⟩⟨R_{n+1}⟩ | ⟨R_{n+1}⟩ | ⟨R_0⟩⟨R_0⟩ | ⟨R_0⟩ | a`, `e_n = 2^{−(n+3)}`) has
one mean matrix `M(R_n, R_{n+1}) = 1 − 2e_n`, `M(R_n, R_0) = e_n` under its two laws A and B. This
module reads the rates of that kernel and the open-block bit of the two laws.

From `R_0` the climb to `R_m` avoiding `R_0` has mean `g_m = Π_{k<m}(1 − 2e_k)`, with
`1/2 < g_m ≤ 1`, so the first-return series at `R_0` is `F(z) = Σ_n g_n e_n z^{n+1}`. It is below
one at `3/2` and above one at `15/8`, so it meets one at a point `z*` of `(3/2, 15/8]`: the local
rate `1/z*` lies in `[8/15, 2/3)` and the kernel is R-positive, hence R-recurrent.
The row sums `1 − e_n` are at most one while the test vector `1 − 2^{−(n+1)}` is not shrunk by
the kernel, so the bounded Collatz–Wielandt number, the global rate, the liminf rate and the
bounded spectral radius are all one, and the global rate is not attained. The block growth rate at
`R_0` is one and the block generating function diverges at one. The first-return mass at `R_0`
lies in `[5/24, 1/4]`.

The mean matrix being irreducible with local rate at most one, the open-block bit at a core rule set
decides finishing for these laws (`CountableSkeleton.isFinishing_iff_not_hasOpenBlock`): A has no
open block at any core rule set and lies in cell 3, B has one at every core rule set and lies in
cell 4. B's one-child probabilities `1 − 5e_n/2` tend to one.

## Main definitions

* `CountableSkeleton.TwoFatesClimbWitness.climbMean` — `g_m = Π_{k<m}(1 − 2e_k)`.

## Main results

* `CountableSkeleton.TwoFatesClimbWitness.coeff_succ_firstReturnSeries`,
  `CountableSkeleton.TwoFatesClimbWitness.evalENNReal_firstReturnSeries` — the first-return
  coefficients `g_n e_n` at `R_0`, and the first-return series at real `0 ≤ z < 2`.
* `CountableSkeleton.TwoFatesClimbWitness.exists_evalENNReal_firstReturnSeries_eq_one` — a root
  of `F = 1` in `(3/2, 15/8]`.
* `CountableSkeleton.TwoFatesClimbWitness.localRate_mem` — under A and under B, at every rule,
  `8/15 ≤ ρ_loc < 2/3`; `CountableSkeleton.TwoFatesClimbWitness.isRPositive` — the mean matrix is
  R-positive at every rule (hence R-recurrent, `NonnegKernel.IsRPositive.isRRecurrent`).
* `CountableSkeleton.TwoFatesClimbWitness.firstReturnMass_mem` — `5/24 ≤ frm_{R_0}(1) ≤ 1/4`.
* `CountableSkeleton.TwoFatesClimbWitness.rates_eq_one` — under A and under B, at every rule,
  `ρ_1c = ρ_glob = liminf rate = 1`, and `ρ_∞ = 1`;
  `CountableSkeleton.TwoFatesClimbWitness.not_isGlobalRateAttained` — not attained.
* `CountableSkeleton.TwoFatesClimbWitness.blockGrowthRate_eq_one`,
  `CountableSkeleton.TwoFatesClimbWitness.evalENNReal_tabooRowSumSeries_one` — `ρ_blk(R_0) = 1`
  and `bg_{R_0}(1) = ∞`.
* `CountableSkeleton.TwoFatesClimbWitness.unfinishedMass_finishingLaw`,
  `CountableSkeleton.TwoFatesClimbWitness.unfinishedMass_survivingLaw_ne_zero` — at `{R_0}` the
  unfinished mass is zero under A and nonzero under B.
* `CountableSkeleton.TwoFatesClimbWitness.not_hasOpenBlock_finishingLaw`,
  `CountableSkeleton.TwoFatesClimbWitness.hasOpenBlock_survivingLaw` — the open-block bit is zero
  under A and one under B, at every core rule set.
* `CountableSkeleton.TwoFatesClimbWitness.isCell3_finishingLaw`,
  `CountableSkeleton.TwoFatesClimbWitness.isCell4_survivingLaw` — A is in cell 3, B in cell 4.
* `CountableSkeleton.TwoFatesClimbWitness.chargePerNode_finishingLaw_eq` — one charge per node at
  every rule-constant charge.
* `CountableSkeleton.TwoFatesClimbWitness.oneMeanMatrix_oneChargePerNode_openBlock` — one mean
  matrix, one charge per node at every rule-constant charge, threshold rate one at every rule, and
  the open-block bit zero under A and one under B.
* `CountableSkeleton.TwoFatesClimbWitness.tendsto_survivingLaw_rows_one` — B's one-child
  probabilities tend to one.

## Modeling decisions

* Every rate is a rate of the mean matrix, read through `CountableSkeleton.localRate`,
  `CountableSkeleton.globalRate`, `CountableSkeleton.boundedCollatzWielandt`,
  `CountableSkeleton.boundedSpectralRadius` and `CountableSkeleton.blockGrowthRate`; the two laws
  share the kernel (`meanMatrix_finishingLaw_eq`), so each rate is stated for both.
* The local rate is located by a root of the first-return series
  (`NonnegKernel.convergenceNorm_eq_inv_of_evalENNReal_firstReturnSeries_eq_one`); the root is
  found by the intermediate value theorem on the real form of the series, which is continuous on
  `[0, 15/8]` by uniform convergence.
* The open-block bit is `CountableSkeleton.HasOpenBlock`; it is read from finishing through
  `CountableSkeleton.isFinishing_iff_not_hasOpenBlock` at local rate at most one.

## Scope

A witness: one grammar with infinitely many rules, at two laws. The local rate and the first-return
mass are bracketed, not computed; B's unfinished mass at `{R_0}` is shown nonzero, not evaluated.
Aperiodicity and the cells 7s, 7n are not stated here.

## Tags

witness, countable skeleton, local rate, global rate, R-positive, open block, cells, climb with
returns
-/

@[expose] public section

noncomputable section

open Filter Topology PowerSeries

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace TwoFatesClimbWitness

/-! ### The climb mean -/

/-- **The climb mean** `g_m = Π_{k<m} (1 − 2e_k)`, `e_k = 2^{−(k+3)}`: the mean number of
`R_m`-nodes reached from an `R_0`-node along the climb without returning to `R_0`. -/
def climbMean (m : ℕ) : ℝ := ∏ k ∈ Finset.range m, (1 - 2 * returnMass k)

theorem climbMean_zero : climbMean 0 = 1 := by simp [climbMean]

theorem climbMean_succ (m : ℕ) : climbMean (m + 1) = climbMean m * (1 - 2 * returnMass m) :=
  Finset.prod_range_succ _ _

theorem returnMass_eq (n : ℕ) : returnMass n = 1 / 8 * (1 / 2) ^ n := by
  unfold returnMass; rw [pow_add]; norm_num; ring

theorem climbMean_le_one (m : ℕ) : climbMean m ≤ 1 := by
  induction m with
  | zero => rw [climbMean_zero]
  | succ m ih =>
    have h := returnMass_pos m
    have h' := returnMass_le m
    have h0 : 0 ≤ climbMean m := by
      unfold climbMean
      exact Finset.prod_nonneg fun k _ => by linarith [returnMass_le k]
    rw [climbMean_succ]
    nlinarith

theorem half_add_le_climbMean (m : ℕ) : 1 / 2 + (1 / 2) ^ (m + 1) ≤ climbMean m := by
  induction m with
  | zero => rw [climbMean_zero]; norm_num
  | succ m ih =>
    have h1 := climbMean_le_one m
    have he : 2 * returnMass m = (1 / 2) ^ (m + 2) := by
      rw [returnMass_eq, pow_add]; ring
    have hp : (0 : ℝ) ≤ (1 / 2) ^ (m + 2) := by positivity
    rw [climbMean_succ, he]
    have hs : ((1 : ℝ) / 2) ^ (m + 1) = 2 * (1 / 2) ^ (m + 2) := by rw [pow_succ _ (m + 1)]; ring
    have hs' : ((1 : ℝ) / 2) ^ (m + 1 + 1) = (1 / 2) ^ (m + 2) := rfl
    rw [hs']
    nlinarith

theorem climbMean_pos (m : ℕ) : 0 < climbMean m :=
  lt_of_lt_of_le (by positivity) (half_add_le_climbMean m)

/-! ### The mean matrix -/

theorem meanMatrix_succ_eq (n : ℕ) :
    climbSkeleton.meanMatrix finishingLaw.rows n (n + 1) = ENNReal.ofReal (1 - 2 * returnMass n)
        := by
  rw [finishingLaw, meanMatrix_apply_succ, finishingRow_zero, finishingRow_one]
  congr 1
  ring

theorem meanMatrix_zero_eq (n : ℕ) :
    climbSkeleton.meanMatrix finishingLaw.rows n 0 = ENNReal.ofReal (returnMass n) := by
  rw [finishingLaw, meanMatrix_apply_zero, finishingRow_two, finishingRow_three]
  congr 1
  ring

theorem meanMatrix_eq_zero {n S : ℕ} (h1 : S ≠ n + 1) (h0 : S ≠ 0) :
    climbSkeleton.meanMatrix finishingLaw.rows n S = 0 :=
  meanMatrix_apply_of_ne h1 h0

/-- **The paths from `R_0` avoiding `R_0`** in the mean matrix of the finishing law A on the climb:
after `m` steps they sit at `R_m`, with mean `g_m = Π_{k<m}(1 − 2e_k)`, `e_k = 2^{−(k+3)}`. -/
theorem taboo_pow_apply (m j : ℕ) :
    ((climbSkeleton.meanMatrix finishingLaw.rows).taboo {0} ^ m) 0 j =
      if j = m then ENNReal.ofReal (climbMean m) else 0 := by
  induction m generalizing j with
  | zero =>
    rcases eq_or_ne j 0 with rfl | hj
    · rw [pow_zero, NonnegKernel.one_apply_self, if_pos rfl, climbMean_zero, ENNReal.ofReal_one]
    · rw [pow_zero, NonnegKernel.one_apply_of_ne (Ne.symm hj), if_neg hj]
  | succ m ih =>
    rw [pow_succ, NonnegKernel.mul_apply, tsum_eq_single m fun k hk => by
      rw [ih, if_neg hk, zero_mul], ih, if_pos rfl]
    rcases eq_or_ne j 0 with rfl | hj0
    · rw [NonnegKernel.taboo_apply_of_mem _ (Set.mem_singleton 0), mul_zero, if_neg (by omega)]
    rw [NonnegKernel.taboo_apply_of_notMem _ (Set.notMem_singleton_iff.2 hj0)]
    rcases eq_or_ne j (m + 1) with rfl | hj
    · rw [meanMatrix_succ_eq, if_pos rfl, ← ENNReal.ofReal_mul (climbMean_pos m).le,
        climbMean_succ]
    · rw [meanMatrix_eq_zero hj hj0, mul_zero, if_neg hj]

/-! ### The first-return series at `R_0` -/

/-- **The first-return coefficients at `R_0` of the mean matrix of the finishing law A on the
climb**: `g_n e_n` at `n + 1` (a climb to `R_n` and a return), `e_n = 2^{−(n+3)}` and
`g_n = Π_{k<n}(1 − 2e_k)`. -/
theorem coeff_succ_firstReturnSeries (n : ℕ) :
    coeff (n + 1) ((climbSkeleton.meanMatrix finishingLaw.rows).firstReturnSeries 0) =
      ENNReal.ofReal (climbMean n * returnMass n) := by
  rw [NonnegKernel.firstReturnSeries, NonnegKernel.coeff_succ_firstPassageSeries,
    NonnegKernel.mul_apply, tsum_eq_single n fun j hj => by
      rw [taboo_pow_apply, if_neg hj, zero_mul],
    taboo_pow_apply, if_pos rfl, meanMatrix_zero_eq, ← ENNReal.ofReal_mul (climbMean_pos n).le]

theorem term_nonneg (n : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ climbMean n * returnMass n * z ^ (n + 1) := by
  have := climbMean_pos n
  have := returnMass_pos n
  positivity

theorem term_le (n : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    climbMean n * returnMass n * z ^ (n + 1) ≤ z / 8 * (z / 2) ^ n := by
  have h1 := climbMean_le_one n
  have h2 : 0 ≤ returnMass n * z ^ (n + 1) := by have := returnMass_pos n; positivity
  calc climbMean n * returnMass n * z ^ (n + 1) = climbMean n * (returnMass n * z ^ (n + 1)) := by
        ring
    _ ≤ 1 * (returnMass n * z ^ (n + 1)) := mul_le_mul_of_nonneg_right h1 h2
    _ = z / 8 * (z / 2) ^ n := by rw [returnMass_eq, pow_succ]; simp only [div_pow, one_pow]; ring

theorem summable_term {z : ℝ} (hz0 : 0 ≤ z) (hz2 : z < 2) :
    Summable fun n : ℕ => climbMean n * returnMass n * z ^ (n + 1) :=
  Summable.of_nonneg_of_le (fun n => term_nonneg n hz0) (fun n => term_le n hz0)
    ((summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left (z / 8))

/-- **The first-return series at `R_0` of the mean matrix of the finishing law A on the climb** at
real `0 ≤ z < 2`: `F(z) = Σ_n g_n e_n z^{n+1}`, `e_n = 2^{−(n+3)}` and `g_n = Π_{k<n}(1 − 2e_k)`. -/
theorem evalENNReal_firstReturnSeries {z : ℝ} (hz0 : 0 ≤ z) (hz2 : z < 2) :
    evalENNReal ((climbSkeleton.meanMatrix finishingLaw.rows).firstReturnSeries 0) (ENNReal.ofReal
        z) =
      ENNReal.ofReal (∑' n : ℕ, climbMean n * returnMass n * z ^ (n + 1)) := by
  rw [evalENNReal_apply, tsum_eq_zero_add' ENNReal.summable,
    show coeff 0 ((climbSkeleton.meanMatrix finishingLaw.rows).firstReturnSeries 0) = 0 from
      NonnegKernel.coeff_zero_firstPassageSeries _ _ _, zero_mul, zero_add,
    ENNReal.ofReal_tsum_of_nonneg (fun n => term_nonneg n hz0) (summable_term hz0 hz2)]
  refine tsum_congr fun n => ?_
  rw [coeff_succ_firstReturnSeries, ← ENNReal.ofReal_pow hz0,
    ← ENNReal.ofReal_mul (mul_pos (climbMean_pos n) (returnMass_pos n)).le]

theorem tsum_term_le {z : ℝ} (hz0 : 0 ≤ z) (hz2 : z < 2) :
    ∑' n : ℕ, climbMean n * returnMass n * z ^ (n + 1) ≤ z / 8 * (1 - z / 2)⁻¹ := by
  rw [← tsum_geometric_of_lt_one (by positivity) (by linarith : z / 2 < 1), ← tsum_mul_left]
  exact (summable_term hz0 hz2).tsum_le_tsum (fun n => term_le n hz0)
    ((summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left (z / 8))

theorem le_term (n : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    z / 16 * (z / 2) ^ n ≤ climbMean n * returnMass n * z ^ (n + 1) := by
  have h1 : (1 : ℝ) / 2 ≤ climbMean n :=
    le_trans (by have : (0 : ℝ) ≤ (1 / 2) ^ (n + 1) := by positivity
                 linarith) (half_add_le_climbMean n)
  have h2 : 0 ≤ returnMass n * z ^ (n + 1) := by have := returnMass_pos n; positivity
  calc z / 16 * (z / 2) ^ n = 1 / 2 * (returnMass n * z ^ (n + 1)) := by
        rw [returnMass_eq, pow_succ]; simp only [div_pow, one_pow]; ring
    _ ≤ climbMean n * (returnMass n * z ^ (n + 1)) := mul_le_mul_of_nonneg_right h1 h2
    _ = climbMean n * returnMass n * z ^ (n + 1) := by ring

theorem continuousOn_tsum_term :
    ContinuousOn (fun z : ℝ => ∑' n : ℕ, climbMean n * returnMass n * z ^ (n + 1))
      (Set.Icc 0 (15 / 8)) := by
  refine continuousOn_tsum (u := fun n : ℕ => 15 / 64 * (15 / 16 : ℝ) ^ n)
    (fun n => (continuous_const.mul (continuous_pow _)).continuousOn)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _) fun n z hz => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (term_nonneg n hz.1)]
  refine (term_le n hz.1).trans ?_
  have h1 : z / 8 ≤ 15 / 64 := by linarith [hz.2]
  have h2 : (z / 2) ^ n ≤ (15 / 16) ^ n :=
    pow_le_pow_left₀ (by linarith [hz.1]) (by linarith [hz.2]) n
  exact mul_le_mul h1 h2 (by have := hz.1; positivity) (by norm_num)

/-- **The first-return series at `R_0` of the mean matrix of the finishing law A on the climb meets
one** at a point of `(3/2, 15/8]`. -/
theorem exists_evalENNReal_firstReturnSeries_eq_one :
    ∃ z : ℝ, 3 / 2 < z ∧ z ≤ 15 / 8 ∧
      evalENNReal ((climbSkeleton.meanMatrix finishingLaw.rows).firstReturnSeries 0)
        (ENNReal.ofReal z) = 1 := by
  set g := fun z : ℝ => ∑' n : ℕ, climbMean n * returnMass n * z ^ (n + 1) with hg
  have hlo : g (3 / 2) ≤ 3 / 4 := by
    refine (tsum_term_le (by norm_num) (by norm_num)).trans_eq ?_
    norm_num
  have hhi : 15 / 8 ≤ g (15 / 8) := by
    have hs : Summable fun n : ℕ => (15 / 8 : ℝ) / 16 * ((15 / 8) / 2) ^ n :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have := hs.tsum_le_tsum (fun n => le_term n (by norm_num : (0 : ℝ) ≤ 15 / 8))
      (summable_term (by norm_num) (by norm_num))
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at this
    refine le_trans (le_of_eq ?_) this
    norm_num
  obtain ⟨z, hz, hgz⟩ := intermediate_value_Icc (by norm_num : (3 / 2 : ℝ) ≤ 15 / 8)
    (continuousOn_tsum_term.mono (Set.Icc_subset_Icc (by norm_num) le_rfl))
    (⟨by linarith, by linarith⟩ : (1 : ℝ) ∈ Set.Icc (g (3 / 2)) (g (15 / 8)))
  have hne : z ≠ 3 / 2 := by
    rintro rfl
    linarith
  refine ⟨z, lt_of_le_of_ne hz.1 (Ne.symm hne), hz.2, ?_⟩
  rw [evalENNReal_firstReturnSeries (by linarith [hz.1]) (by linarith [hz.2])]
  change ENNReal.ofReal (g z) = 1
  rw [show g z = 1 from hgz, ENNReal.ofReal_one]

/-! ### The local rate -/

/-- **The mean matrix of the finishing law A on the climb is irreducible**: every rule references
`R_0`, which climbs to every rule. -/
theorem isIrreducible_meanMatrix : (climbSkeleton.meanMatrix finishingLaw.rows).IsIrreducible :=
  (isIrreducible_meanMatrix_iff isPositiveLaw_rowLaw).2 fun _ S =>
    Relation.TransGen.head' ⟨(3 : Fin 5), by simp⟩ (mem_component 0 S).1

/-- **The local rate lies in `[8/15, 2/3)`** at every rule, for every row function with the mean
matrix of the finishing law A on the climb (the laws A and B). -/
theorem localRate_mem (Q : ∀ R, climbSkeleton.Production R → ℝ≥0∞)
    (hM : climbSkeleton.meanMatrix Q = climbSkeleton.meanMatrix finishingLaw.rows) (R : ℕ) :
    ENNReal.ofReal (8 / 15) ≤ climbSkeleton.localRate Q R ∧
      climbSkeleton.localRate Q R < ENNReal.ofReal (2 / 3) := by
  obtain ⟨z, h1, h2, hz⟩ := exists_evalENNReal_firstReturnSeries_eq_one
  rw [localRate_eq, hM, isIrreducible_meanMatrix.convergenceNorm_eq R 0,
    NonnegKernel.convergenceNorm_eq_inv_of_evalENNReal_firstReturnSeries_eq_one hz,
    ← ENNReal.ofReal_inv_of_pos (by linarith)]
  refine ⟨ENNReal.ofReal_le_ofReal ?_, (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_⟩
  · rw [show (8 / 15 : ℝ) = (15 / 8)⁻¹ by norm_num]
    exact inv_anti₀ (by linarith) h2
  · rw [show (2 / 3 : ℝ) = (3 / 2)⁻¹ by norm_num]
    exact inv_strictAnti₀ (by norm_num) h1

/-- **The local rate is strictly between `1/2` and `1`** at every rule, for every row function with
the mean matrix of the finishing law A on the climb (the laws A and B). -/
theorem localRate_mem_Ioo (Q : ∀ R, climbSkeleton.Production R → ℝ≥0∞)
    (hM : climbSkeleton.meanMatrix Q = climbSkeleton.meanMatrix finishingLaw.rows) (R : ℕ) :
    2⁻¹ < climbSkeleton.localRate Q R ∧ climbSkeleton.localRate Q R < 1 := by
  obtain ⟨h1, h2⟩ := localRate_mem Q hM R
  refine ⟨lt_of_lt_of_le ?_ h1, h2.trans ?_⟩
  · rw [show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal 2⁻¹ by
      rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat],
      ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    norm_num
  · rw [ENNReal.ofReal_lt_one]; norm_num

/-- **The mean matrix of the finishing law A on the climb is R-positive** at every rule: the root of
`F = 1`, `F` the first-return series at `R_0`, lies below `31/16`, where the first-return series is
finite. -/
theorem isRPositive (R : ℕ) : (climbSkeleton.meanMatrix finishingLaw.rows).IsRPositive R := by
  obtain ⟨z, -, h2, hz⟩ := exists_evalENNReal_firstReturnSeries_eq_one
  refine (isIrreducible_meanMatrix.isRPositive_iff R 0).2 ?_
  refine NonnegKernel.isRPositive_of_evalENNReal_firstReturnSeries_eq_one hz
    (w := ENNReal.ofReal (31 / 16)) ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2
      (by linarith)) ?_
  rw [evalENNReal_firstReturnSeries (by norm_num) (by norm_num)]
  exact ENNReal.ofReal_ne_top

/-- **The first-return mass at `R_0` lies in `[5/24, 1/4]`**, for every row function with the mean
matrix of the finishing law A on the climb (the laws A and B); this mass is the first-entrance mean
`M^{{R_0}}(R_0, R_0)` (`NonnegKernel.firstEntranceKernel_singleton_apply_self`). -/
theorem firstReturnMass_mem (Q : ∀ R, climbSkeleton.Production R → ℝ≥0∞)
    (hM : climbSkeleton.meanMatrix Q = climbSkeleton.meanMatrix finishingLaw.rows) :
    ENNReal.ofReal (5 / 24) ≤ climbSkeleton.firstReturnMass Q 0 ∧
      climbSkeleton.firstReturnMass Q 0 ≤ ENNReal.ofReal (1 / 4) := by
  rw [firstReturnMass_eq, hM, ← ENNReal.ofReal_one,
    evalENNReal_firstReturnSeries zero_le_one one_lt_two]
  refine ⟨ENNReal.ofReal_le_ofReal ?_, ENNReal.ofReal_le_ofReal ?_⟩
  · have s1 : Summable fun n : ℕ => (1 / 16 : ℝ) * (1 / 2) ^ n :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have s2 : Summable fun n : ℕ => (1 / 16 : ℝ) * (1 / 4) ^ n :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    calc (5 / 24 : ℝ) = ∑' n : ℕ, ((1 / 16 : ℝ) * (1 / 2) ^ n + 1 / 16 * (1 / 4) ^ n) := by
          rw [s1.tsum_add s2, tsum_mul_left, tsum_mul_left,
            tsum_geometric_of_lt_one (by norm_num) (by norm_num),
            tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          norm_num
      _ ≤ _ := (s1.add s2).tsum_le_tsum (fun n => ?_) (summable_term zero_le_one one_lt_two)
    have h4 : (1 / 4 : ℝ) ^ n = (1 / 2) ^ n * (1 / 2) ^ n := by rw [← mul_pow]; norm_num
    rw [one_pow, mul_one, returnMass_eq]
    calc (1 / 16 : ℝ) * (1 / 2) ^ n + 1 / 16 * (1 / 4) ^ n =
          (1 / 2 + (1 / 2) ^ (n + 1)) * (1 / 8 * (1 / 2) ^ n) := by rw [h4, pow_succ]; ring
      _ ≤ climbMean n * (1 / 8 * (1 / 2) ^ n) :=
          mul_le_mul_of_nonneg_right (half_add_le_climbMean n) (by positivity)
  · refine (tsum_term_le zero_le_one one_lt_two).trans_eq ?_
    norm_num

/-! ### The threshold rate, the global rate and the bounded spectral radius -/

/-- The test vector `1 − 2^{−(n+1)}` is not shrunk by the mean matrix of the finishing law A on the
climb, killed at `R_0`. -/
theorem testVector_le_taboo_smul :
    (fun n : ℕ => ENNReal.ofReal (1 - (1 / 2) ^ (n + 1))) ≤
      (climbSkeleton.meanMatrix finishingLaw.rows).taboo {0} •
        fun n : ℕ => ENNReal.ofReal (1 - (1 / 2) ^ (n + 1)) := by
  intro n
  rw [NonnegKernel.smul_apply, tsum_eq_single (n + 1) (fun j hj => ?_),
    NonnegKernel.taboo_apply_of_notMem _ (Set.notMem_singleton_iff.2 (Nat.succ_ne_zero n)),
    meanMatrix_succ_eq, ← ENNReal.ofReal_mul (by linarith [returnMass_le n])]
  · refine ENNReal.ofReal_le_ofReal ?_
    have hx : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
    have e1 : ((1 : ℝ) / 2) ^ (n + 1) = (1 / 2) ^ n / 2 := by rw [pow_succ]; ring
    have e2 : ((1 : ℝ) / 2) ^ (n + 1 + 1) = (1 / 2) ^ n / 4 := by rw [pow_succ, pow_succ]; ring
    rw [returnMass_eq, e1, e2]
    nlinarith [sq_nonneg (((1 : ℝ) / 2) ^ n)]
  · rcases eq_or_ne j 0 with rfl | hj0
    · rw [NonnegKernel.taboo_apply_of_mem _ (Set.mem_singleton 0), zero_mul]
    · rw [NonnegKernel.taboo_apply_of_notMem _ (Set.notMem_singleton_iff.2 hj0),
        meanMatrix_eq_zero hj hj0, zero_mul]

theorem testVector_le_smul :
    (1 : ℝ≥0∞) • (fun n : ℕ => ENNReal.ofReal (1 - (1 / 2) ^ (n + 1))) ≤
      climbSkeleton.meanMatrix finishingLaw.rows •
        fun n : ℕ => ENNReal.ofReal (1 - (1 / 2) ^ (n + 1)) := by
  rw [one_smul]
  exact testVector_le_taboo_smul.trans (NonnegKernel.smul_mono_left (NonnegKernel.taboo_le _ _) _)

theorem testVector_le_one :
    (fun n : ℕ => ENNReal.ofReal (1 - (1 / 2) ^ (n + 1))) ≤ fun _ => (1 : ℝ≥0∞) := fun n =>
  ENNReal.ofReal_le_one.2 (by have : (0 : ℝ) ≤ (1 / 2) ^ (n + 1) := by positivity
                              linarith)

theorem testVector_pos (n : ℕ) : 0 < ENNReal.ofReal (1 - (1 / 2 : ℝ) ^ (n + 1)) := by
  refine ENNReal.ofReal_pos.2 ?_
  have : ((1 : ℝ) / 2) ^ (n + 1) ≤ 1 / 2 := pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
  linarith

/-- **The row sums of the mean matrix of the finishing law A on the climb are at most one**
(`1 − e_n`, `e_n = 2^{−(n+3)}`). -/
theorem linftyNorm_meanMatrix_le_one : (climbSkeleton.meanMatrix finishingLaw.rows).linftyNorm ≤ 1
    := by
  refine iSup_le fun n => ?_
  rw [tsum_eq_sum (s := {0, n + 1}) (fun j hj => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      exact meanMatrix_eq_zero hj.2 hj.1),
    Finset.sum_pair (by omega), meanMatrix_zero_eq, meanMatrix_succ_eq,
    ← ENNReal.ofReal_add (returnMass_pos n).le (by linarith [returnMass_le n])]
  exact ENNReal.ofReal_le_one.2 (by linarith [returnMass_pos n])

/-- **The threshold rate, the liminf rate, the global rate and the bounded spectral radius are one**
at every rule, for every row function with the mean matrix of the finishing law A on the climb (the
laws A and B). -/
theorem rates_eq_one (Q : ∀ R, climbSkeleton.Production R → ℝ≥0∞)
    (hM : climbSkeleton.meanMatrix Q = climbSkeleton.meanMatrix finishingLaw.rows) (R : ℕ) :
    climbSkeleton.boundedCollatzWielandt Q R = 1 ∧ climbSkeleton.lowerGlobalRate Q R = 1 ∧
      climbSkeleton.globalRate Q R = 1 ∧ climbSkeleton.boundedSpectralRadius Q = 1 := by
  rw [boundedCollatzWielandt_eq, lowerGlobalRate_eq, globalRate_eq, boundedSpectralRadius_eq, hM]
  set K := climbSkeleton.meanMatrix finishingLaw.rows
  have hb : K.boundedSpectralRadius ≤ 1 := by
    rw [NonnegKernel.boundedSpectralRadius_eq_linftySpectralRadius
      (ne_top_of_le_ne_top ENNReal.one_ne_top linftyNorm_meanMatrix_le_one)]
    exact (NonnegKernel.linftySpectralRadius_le_linftyNorm K).trans linftyNorm_meanMatrix_le_one
  have h1 : 1 ≤ K.boundedCollatzWielandt R :=
    NonnegKernel.le_boundedCollatzWielandt
      (ne_top_of_le_ne_top ENNReal.one_ne_top (iSup_le testVector_le_one))
      (testVector_pos R).ne' testVector_le_smul
  have h2 := NonnegKernel.boundedCollatzWielandt_le_lowerRowGrowthRate K R
  have h3 := NonnegKernel.lowerRowGrowthRate_le_rowGrowthRate K R
  have h4 := NonnegKernel.rowGrowthRate_le_boundedSpectralRadius K R
  refine ⟨le_antisymm (h2.trans (h3.trans (h4.trans hb))) h1,
    le_antisymm (h3.trans (h4.trans hb)) (h1.trans h2), le_antisymm (h4.trans hb)
      (h1.trans (h2.trans h3)), le_antisymm hb (h1.trans (h2.trans (h3.trans h4)))⟩

/-- **The global rate is not attained** at any rule, for every row function with the mean matrix of
the finishing law A on the climb (the laws A and B): the generation means from a rule are at least
the value there of the test vector `1 − 2^{−(n+1)}`. -/
theorem not_isGlobalRateAttained (Q : ∀ R, climbSkeleton.Production R → ℝ≥0∞)
    (hM : climbSkeleton.meanMatrix Q = climbSkeleton.meanMatrix finishingLaw.rows) (R : ℕ) :
    ¬ climbSkeleton.IsGlobalRateAttained Q R := by
  have hg := (rates_eq_one Q hM R).2.2.1
  rw [globalRate_eq, hM] at hg
  rw [isGlobalRateAttained_iff, hM, NonnegKernel.isRowGrowthRateAttained_iff, hg, inv_one,
    not_not, evalENNReal_apply]
  refine top_unique ((ENNReal.tsum_const_eq_top_of_ne_zero (testVector_pos R).ne').symm.le.trans
    (ENNReal.tsum_le_tsum fun n => ?_))
  rw [one_pow, mul_one, NonnegKernel.coeff_rowSumSeries]
  have h := NonnegKernel.pow_smul_le_pow_smul_of_le_smul testVector_le_smul n R
  rw [one_pow, one_smul] at h
  exact h.trans (NonnegKernel.smul_mono_right _ testVector_le_one R)

/-! ### The block growth rate -/

theorem coeff_tabooRowSumSeries_climb (m : ℕ) :
    coeff m ((climbSkeleton.meanMatrix finishingLaw.rows).tabooRowSumSeries 0) =
      ENNReal.ofReal (climbMean m) := by
  rw [NonnegKernel.coeff_tabooRowSumSeries, NonnegKernel.smul_apply,
    tsum_eq_single m fun j hj => by rw [taboo_pow_apply, if_neg hj, zero_mul], taboo_pow_apply,
    if_pos rfl, mul_one]

/-- **The block growth rate at `R_0` is one**, for every row function with the mean matrix of the
finishing law A on the climb (the laws A and B): the block means `g_m = Π_{k<m}(1 − 2e_k)`,
`e_k = 2^{−(k+3)}`, lie in `[1/2, 1]`. -/
theorem blockGrowthRate_eq_one (Q : ∀ R, climbSkeleton.Production R → ℝ≥0∞)
    (hM : climbSkeleton.meanMatrix Q = climbSkeleton.meanMatrix finishingLaw.rows) :
    climbSkeleton.blockGrowthRate Q 0 = 1 := by
  rw [blockGrowthRate_eq, hM, PowerSeries.coeffGrowthRate]
  refine le_antisymm (limsup_le_of_le (h := Eventually.of_forall fun m => ?_)) ?_
  · rw [coeff_tabooRowSumSeries_climb]
    exact ENNReal.rpow_le_one (ENNReal.ofReal_le_one.2 (climbMean_le_one m)) (by positivity)
  · have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / 2) ^ (1 / (n : ℝ))) atTop (𝓝 1) :=
      ENNReal.tendsto_rpow_one_div_nat (by norm_num) ENNReal.ofReal_ne_top
    rw [← hlim.limsup_eq]
    refine limsup_le_limsup (Eventually.of_forall fun n => ?_) (by isBoundedDefault)
      (by isBoundedDefault)
    dsimp only
    rw [coeff_tabooRowSumSeries_climb]
    refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) (by positivity)
    have : (0 : ℝ) ≤ (1 / 2) ^ (n + 1) := by positivity
    linarith [half_add_le_climbMean n]

/-- **The block generating function at `R_0` diverges at one**, for every row function with the mean
matrix of the finishing law A on the climb (the laws A and B). -/
theorem evalENNReal_tabooRowSumSeries_one (Q : ∀ R, climbSkeleton.Production R → ℝ≥0∞)
    (hM : climbSkeleton.meanMatrix Q = climbSkeleton.meanMatrix finishingLaw.rows) :
    evalENNReal ((climbSkeleton.meanMatrix Q).tabooRowSumSeries 0) 1 = ⊤ := by
  rw [hM, evalENNReal_apply]
  refine top_unique ((ENNReal.tsum_const_eq_top_of_ne_zero
    (ENNReal.ofReal_pos.2 (by norm_num : (0 : ℝ) < 1 / 2)).ne').symm.le.trans
    (ENNReal.tsum_le_tsum fun m => ?_))
  rw [one_pow, mul_one, coeff_tabooRowSumSeries_climb]
  refine ENNReal.ofReal_le_ofReal ?_
  have : (0 : ℝ) ≤ (1 / 2) ^ (m + 1) := by positivity
  linarith [half_add_le_climbMean m]

/-! ### The open-block bit and the cells -/

/-- **The climb is productive**: every rule has the terminal production. -/
theorem productive : climbSkeleton.Productive := fun _ =>
  IsProductive.step (4 : Fin 5) fun S h => (h (by rw [mult_four]; rfl)).elim

theorem localRate_le_one (Q : ∀ R, climbSkeleton.Production R → ℝ≥0∞)
    (hM : climbSkeleton.meanMatrix Q = climbSkeleton.meanMatrix finishingLaw.rows) (R : ℕ) :
    climbSkeleton.localRate Q R ≤ 1 :=
  (localRate_mem_Ioo Q hM R).2.le

/-- **The finishing law A has no unfinished mass at `{R_0}`.** -/
theorem unfinishedMass_finishingLaw : climbSkeleton.unfinishedMass finishingLaw.rows {0} 0 = 0 :=
  unfinishedMass_eq_zero_of_extinctionVector_eq_one finishingLaw {0}
    (congrFun isFinishing_finishingLaw 0)

/-- **The surviving law B has unfinished mass at `{R_0}`**: it does not finish from `R_0` while
`frm_{R_0} ≤ 1`. -/
theorem unfinishedMass_survivingLaw_ne_zero :
    climbSkeleton.unfinishedMass survivingLaw.rows {0} 0 ≠ 0 := by
  intro h
  have hq : climbSkeleton.extinctionVector survivingLaw.rows 0 = 1 :=
    (extinctionVector_eq_one_iff_unfinishedMass_eq_zero_and_firstReturnMass_le_one
      productive isPositiveLaw_rowLaw 0).2 ⟨h, (firstReturnMass_le_one_iff_localRate_le_one _ 0).2
        (localRate_le_one _ meanMatrix_finishingLaw_eq.symm 0)⟩
  have h0 := extinctionVector_survivingLaw_le 0
  rw [hq, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h0
  norm_num at h0

/-- **The finishing law A has no open block** at any set of rules. -/
theorem not_hasOpenBlock_finishingLaw (V₀ : Set ℕ) :
    ¬ climbSkeleton.HasOpenBlock finishingLaw.rows V₀ :=
  not_hasOpenBlock_of_isFinishing finishingLaw V₀ isFinishing_finishingLaw

/-- **The surviving law B has an open block at every core rule set.** -/
theorem hasOpenBlock_survivingLaw {V₀ : Set ℕ} (hV₀ : IsCoreRuleSet V₀) :
    climbSkeleton.HasOpenBlock survivingLaw.rows V₀ := by
  have hirr : (climbSkeleton.meanMatrix survivingLaw.rows).IsIrreducible := by
    rw [← meanMatrix_finishingLaw_eq]; exact isIrreducible_meanMatrix
  by_contra h
  exact not_isFinishing_survivingLaw ((isFinishing_iff_not_hasOpenBlock productive
    isPositiveLaw_rowLaw hirr (localRate_le_one _ meanMatrix_finishingLaw_eq.symm 0) hV₀).2 h)

/-- **The finishing law A is in cell 3**: global rate one, not attained, at every rule, and A
finishes. -/
theorem isCell3_finishingLaw : climbSkeleton.IsCell3 finishingLaw.rows :=
  ⟨fun R => ⟨(rates_eq_one _ rfl R).2.2.1, not_isGlobalRateAttained _ rfl R⟩,
    isFinishing_finishingLaw⟩

/-- **The surviving law B is in cell 4**: global rate one at every rule, and B does not finish. -/
theorem isCell4_survivingLaw : climbSkeleton.IsCell4 survivingLaw.rows :=
  ⟨fun R => (rates_eq_one _ meanMatrix_finishingLaw_eq.symm R).2.2.1,
    not_isFinishing_survivingLaw⟩

/-- **One charge per node at every rule-constant charge**: the finishing law A and the surviving law
B have the same charge per node at every charge that takes one value on the productions of each rule
(the unit charge included). -/
theorem chargePerNode_finishingLaw_eq {γ : ∀ R, climbSkeleton.Production R → ℝ≥0}
    (hγ : ∀ R (p q : climbSkeleton.Production R), γ R p = γ R q) :
    climbSkeleton.chargePerNode γ finishingLaw.rows = climbSkeleton.chargePerNode γ
        survivingLaw.rows :=
  chargePerNode_eq_chargePerNode_of_ruleConstant finishingLaw survivingLaw hγ

/-- **One mean matrix and one charge per node, two open-block bits**: the finishing law A and the
surviving law B have the same mean matrix and the same charge per node at every rule-constant
charge, threshold rate one at every rule, and the open-block bit is zero under A and one under B at
every core rule set. -/
theorem oneMeanMatrix_oneChargePerNode_openBlock :
    climbSkeleton.meanMatrix finishingLaw.rows = climbSkeleton.meanMatrix survivingLaw.rows ∧
      (∀ γ : ∀ R, climbSkeleton.Production R → ℝ≥0, (∀ R (p q : climbSkeleton.Production R),
        γ R p = γ R q) →
        climbSkeleton.chargePerNode γ finishingLaw.rows = climbSkeleton.chargePerNode γ
            survivingLaw.rows) ∧
      (∀ R, climbSkeleton.boundedCollatzWielandt finishingLaw.rows R = 1 ∧
        climbSkeleton.boundedCollatzWielandt survivingLaw.rows R = 1) ∧
      ∀ V₀ : Set ℕ, IsCoreRuleSet V₀ →
        ¬ climbSkeleton.HasOpenBlock finishingLaw.rows V₀ ∧
          climbSkeleton.HasOpenBlock survivingLaw.rows V₀ :=
  ⟨meanMatrix_finishingLaw_eq, fun _ hγ => chargePerNode_finishingLaw_eq hγ, fun R =>
    ⟨(rates_eq_one _ rfl R).1, (rates_eq_one _ meanMatrix_finishingLaw_eq.symm R).1⟩,
    fun V₀ hV₀ => ⟨not_hasOpenBlock_finishingLaw V₀, hasOpenBlock_survivingLaw hV₀⟩⟩

/-- **The one-child probabilities of the surviving law B tend to one**: the production `⟨R_{n+1}⟩`
has probability `1 − 5e_n/2` under B (`CountableSkeleton.TwoFatesClimbWitness.survivingRow_one`),
`e_n = 2^{−(n+3)}`. -/
theorem tendsto_survivingLaw_rows_one :
    Tendsto (fun n => survivingLaw.rows n 1) atTop (𝓝 1) := by
  have he : Tendsto returnMass atTop (𝓝 0) := by
    rw [show returnMass = fun n => 1 / 8 * (1 / 2 : ℝ) ^ n from funext returnMass_eq]
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul (1 / 8)
    rwa [mul_zero] at h
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (he.const_mul (5 / 2))
  rw [mul_zero, sub_zero] at h
  rw [show (fun n => survivingLaw.rows n 1) =
      fun n => ENNReal.ofReal (1 - 5 / 2 * returnMass n) from funext fun _ => rfl,
    ← ENNReal.ofReal_one]
  exact ENNReal.tendsto_ofReal h

end TwoFatesClimbWitness

end CountableSkeleton

end PricedGrammars
