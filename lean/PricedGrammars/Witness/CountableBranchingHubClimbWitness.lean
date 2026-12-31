/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import PricedGrammars.Classical.NonnegKernel.RClassification
public import PricedGrammars.Countable.Law
public import PricedGrammars.Countable.LawClasses
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegKernel.FirstReturnCrossing
import PricedGrammars.Classical.NonnegKernel.FirstReturnRoot
import PricedGrammars.Classical.NonnegKernel.GlobalRateIrreducible
import PricedGrammars.Classical.NonnegKernel.RPositivity
import PricedGrammars.Countable.GlobalRateFactorization

/-!
# A hub and a branching climb: strongly R-positive, not light-block

Rules `o = 0` and `D_k = k` (`k ≥ 1`) with the productions `o → ⟨o⟩⟨o⟩ | ⟨D_1⟩ | a` and
`D_k → ⟨D_{k+1}⟩⟨D_{k+1}⟩ | ⟨o⟩ | d`, and the law `(1/3, 1/3, 1/3)` at `o`,
`(3/5, 2^{−(k²+1)}, 2/5 − 2^{−(k²+1)})` at `D_k`. Every production has positive probability,
the mean matrix is irreducible and productions have at most two references. Below an `o`-node the
climb has mean `(1/3)(6/5)^{m−1}` at depth `m`, so the block growth rate at `o` is `6/5`. A return
to `o` is immediate (mean `2/3`) or a climb to `D_k` and back, of length `k + 1` and mean
`(1/3)(6/5)^{k−1}2^{−(k²+1)}`: the first-return series
`F(z) = 2z/3 + (1/3)Σ_{k≥1} (6/5)^{k−1}2^{−(k²+1)}z^{k+1}` is finite at every point. It has
`3/4 < F(1) ≤ 11/14`, stays below one at `6/5` and exceeds one at `13/10`, so it meets one at a
point of `(6/5, 13/10]`: the local rate lies in `[10/13, 5/6)` and the kernel is R-positive. The
global rate at `o` is the block rate `6/5`, above the local rate, so the law is not light-block.

## Main definitions

* `CountableSkeleton.BranchingHubClimbWitness.branchingHubClimb` — the skeleton, rules `ℕ`,
  productions `Fin 3`.
* `CountableSkeleton.BranchingHubClimbWitness.hubReturn` — the return probability
  `2^{−((k+1)²+1)}` at `D_{k+1}`.
* `CountableSkeleton.BranchingHubClimbWitness.branchingRow`,
  `CountableSkeleton.BranchingHubClimbWitness.branchingLaw` — the real rows and the law.
* `CountableSkeleton.BranchingHubClimbWitness.climbTerm` — the climb terms of the first-return
  series.

## Main results

* `CountableSkeleton.BranchingHubClimbWitness.isPositiveLaw_branchingLaw`,
  `CountableSkeleton.BranchingHubClimbWitness.isIrreducible_meanMatrix`,
  `CountableSkeleton.BranchingHubClimbWitness.refsBoundedBy_two` — strictly positive,
  irreducible, at most two references per production.
* `CountableSkeleton.BranchingHubClimbWitness.blockGrowthRate_branchingLaw` — `ρ_blk(o) = 6/5`.
* `CountableSkeleton.BranchingHubClimbWitness.evalENNReal_firstReturnSeries`,
  `CountableSkeleton.BranchingHubClimbWitness.evalENNReal_firstReturnSeries_ne_top` — the
  first-return series at `o` at every real point, finite everywhere.
* `CountableSkeleton.BranchingHubClimbWitness.firstReturnMass_mem` — `3/4 < F(1) ≤ 11/14`.
* `CountableSkeleton.BranchingHubClimbWitness.localRate_mem` — `10/13 ≤ ρ_loc < 5/6` at every
  rule; `CountableSkeleton.BranchingHubClimbWitness.isRPositive` — R-positive at every rule.
* `CountableSkeleton.BranchingHubClimbWitness.globalRate_branchingLaw`,
  `CountableSkeleton.BranchingHubClimbWitness.localRate_lt_one_lt_globalRate` — `ρ_glob(o) = 6/5`,
  and `ρ_loc < 1 < ρ_glob`.
* `CountableSkeleton.BranchingHubClimbWitness.not_isLightBlock` — not light-block at `o`.

## Modeling decisions

* The rows are real numbers read in `[0, ∞]` through `ENNReal.ofReal`; the law is assembled by
  `PMF.ofFintype`.
* The root of `F = 1` is found by `PowerSeries.exists_evalENNReal_eq` and read through
  `NonnegKernel.convergenceNorm_eq_inv_of_evalENNReal_firstReturnSeries_eq_one`; the global rate is
  the larger of the local and the block rate by `CountableSkeleton.globalRate_eq_max`.

## Scope

A witness at one law. The local rate and `F(1)` are bracketed, not computed.

## Tags

witness, countable skeleton, hub, climb, first return, strongly R-positive, light-block
-/

@[expose] public section

noncomputable section

open Filter Topology PowerSeries

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace BranchingHubClimbWitness

/-- **The hub and the branching climb**: rule `0` is the hub `o`, rule `k ≥ 1` is `D_k`; the
productions are `⟨o⟩⟨o⟩`, `⟨D_1⟩`, `a` at `o` and `⟨D_{k+1}⟩⟨D_{k+1}⟩`, `⟨o⟩`, `d` at `D_k`. -/
abbrev branchingHubClimb : CountableSkeleton ℕ where
  Production _ := Fin 3
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult n := match n with
    | 0 => ![Finsupp.single 0 2, Finsupp.single 1 1, 0]
    | k + 1 => ![Finsupp.single (k + 2) 2, Finsupp.single 0 1, 0]

/-- The probability `2^{−((k+1)²+1)}` of the return `D_{k+1} → ⟨o⟩`. -/
def hubReturn (k : ℕ) : ℝ := (1 / 2) ^ ((k + 1) ^ 2 + 1)

theorem hubReturn_pos (k : ℕ) : 0 < hubReturn k := by unfold hubReturn; positivity

theorem hubReturn_le (k : ℕ) : hubReturn k ≤ 1 / 4 * (1 / 4) ^ k := by
  unfold hubReturn
  calc (1 / 2 : ℝ) ^ ((k + 1) ^ 2 + 1) ≤ (1 / 2) ^ (2 * k + 2) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith)
    _ = 1 / 4 * (1 / 4) ^ k := by rw [pow_add, pow_mul]; norm_num; ring

/-- The real rows of the law: `(1/3, 1/3, 1/3)` at `o`, `(3/5, 2^{−((k+1)²+1)},
2/5 − 2^{−((k+1)²+1)})` at `D_{k+1}`. -/
def branchingRow : ℕ → Fin 3 → ℝ
  | 0 => ![1 / 3, 1 / 3, 1 / 3]
  | k + 1 => ![3 / 5, hubReturn k, 2 / 5 - hubReturn k]

theorem branchingRow_pos (n : ℕ) (p : Fin 3) : 0 < branchingRow n p := by
  cases n with
  | zero => fin_cases p <;> norm_num [branchingRow]
  | succ k =>
    have h1 := hubReturn_pos k
    have h2 : hubReturn k ≤ 1 / 4 :=
      (hubReturn_le k).trans (mul_le_of_le_one_right (by norm_num)
        (pow_le_one₀ (by norm_num) (by norm_num)))
    fin_cases p
    · change (0 : ℝ) < 3 / 5; norm_num
    · exact h1
    · change (0 : ℝ) < 2 / 5 - hubReturn k; linarith

theorem sum_branchingRow (n : ℕ) : ∑ p, branchingRow n p = 1 := by
  cases n <;> simp [branchingRow, Fin.sum_univ_three] <;> norm_num

/-- **The law** of the hub and branching climb, with the rows `branchingRow`. -/
def branchingLaw : branchingHubClimb.ProperLaw where
  productionLaw n := PMF.ofFintype (fun p => ENNReal.ofReal (branchingRow n p)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => (branchingRow_pos n p).le, sum_branchingRow n,
      ENNReal.ofReal_one])

theorem branchingLaw_rows (n : ℕ) (p : Fin 3) :
    branchingLaw.rows n p = ENNReal.ofReal (branchingRow n p) := rfl

/-- **Every production has positive probability.** Here the law is `branchingLaw` on the hub and
branching climb. -/
theorem isPositiveLaw_branchingLaw : IsPositiveLaw branchingLaw := fun n p =>
  ENNReal.ofReal_pos.2 (branchingRow_pos n p)

/-- **At most two references per production.** Here the skeleton is the hub and branching climb
`branchingHubClimb`. -/
theorem refsBoundedBy_two : branchingHubClimb.RefsBoundedBy 2 := by
  intro n p
  cases n with
  | zero =>
    change ((![Finsupp.single 0 2, Finsupp.single 1 1, 0] : Fin 3 → ℕ →₀ ℕ) p).degree ≤ 2
    fin_cases p <;> simp
  | succ k =>
    change ((![Finsupp.single (k + 2) 2, Finsupp.single 0 1, 0] : Fin 3 → ℕ →₀ ℕ) p).degree ≤ 2
    fin_cases p <;> simp

theorem refs_zero (n : ℕ) : branchingHubClimb.Refs n 0 := by
  cases n with
  | zero => exact ⟨(0 : Fin 3), by simp⟩
  | succ k => exact ⟨(1 : Fin 3), by simp⟩

theorem reach_zero (S : ℕ) : branchingHubClimb.Reach 0 S := by
  induction S with
  | zero => exact Relation.ReflTransGen.refl
  | succ k ih =>
    refine ih.tail ?_
    cases k with
    | zero => exact ⟨(1 : Fin 3), by simp⟩
    | succ j => exact ⟨(0 : Fin 3), by simp⟩

/-- **The mean matrix is irreducible**: every rule references `o`, which reaches every rule. Here
the law is `branchingLaw` on the hub and branching climb. -/
theorem isIrreducible_meanMatrix : (branchingHubClimb.meanMatrix branchingLaw.rows).IsIrreducible :=
  (isIrreducible_meanMatrix_iff isPositiveLaw_branchingLaw).2 fun R S =>
    Relation.TransGen.head' (refs_zero R) (reach_zero S)

/-! ### The mean matrix -/

theorem meanMatrix_zero_apply (S : ℕ) :
    branchingHubClimb.meanMatrix branchingLaw.rows 0 S =
      ENNReal.ofReal (1 / 3) * (Finsupp.single 0 2 S : ℕ) +
        ENNReal.ofReal (1 / 3) * (Finsupp.single 1 1 S : ℕ) := by
  rw [meanMatrix_apply, tsum_fintype, Fin.sum_univ_three, branchingLaw_rows, branchingLaw_rows,
    branchingLaw_rows]
  change ENNReal.ofReal (1 / 3) * ((Finsupp.single 0 2 S : ℕ) : ℝ≥0∞) +
    ENNReal.ofReal (1 / 3) * ((Finsupp.single 1 1 S : ℕ) : ℝ≥0∞) +
    ENNReal.ofReal (1 / 3) * (((0 : ℕ →₀ ℕ) S : ℕ) : ℝ≥0∞) = _
  rw [Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, mul_zero, add_zero]

theorem meanMatrix_succ_apply (k S : ℕ) :
    branchingHubClimb.meanMatrix branchingLaw.rows (k + 1) S =
      ENNReal.ofReal (3 / 5) * (Finsupp.single (k + 2) 2 S : ℕ) +
        ENNReal.ofReal (hubReturn k) * (Finsupp.single 0 1 S : ℕ) := by
  rw [meanMatrix_apply, tsum_fintype, Fin.sum_univ_three, branchingLaw_rows, branchingLaw_rows,
    branchingLaw_rows]
  change ENNReal.ofReal (3 / 5) * ((Finsupp.single (k + 2) 2 S : ℕ) : ℝ≥0∞) +
    ENNReal.ofReal (hubReturn k) * ((Finsupp.single 0 1 S : ℕ) : ℝ≥0∞) +
    ENNReal.ofReal (2 / 5 - hubReturn k) * (((0 : ℕ →₀ ℕ) S : ℕ) : ℝ≥0∞) = _
  rw [Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, mul_zero, add_zero]

theorem meanMatrix_zero_zero :
    branchingHubClimb.meanMatrix branchingLaw.rows 0 0 = ENNReal.ofReal (2 / 3) := by
  rw [meanMatrix_zero_apply]
  simp only [Finsupp.single_eq_same, Finsupp.single_apply, one_ne_zero, if_false,
    Nat.cast_zero, mul_zero, add_zero, Nat.cast_ofNat]
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

theorem meanMatrix_zero_one :
    branchingHubClimb.meanMatrix branchingLaw.rows 0 1 = ENNReal.ofReal (1 / 3) := by
  rw [meanMatrix_zero_apply]
  simp

theorem meanMatrix_zero_of {S : ℕ} (h0 : S ≠ 0) (h1 : S ≠ 1) :
    branchingHubClimb.meanMatrix branchingLaw.rows 0 S = 0 := by
  rw [meanMatrix_zero_apply]
  simp [Ne.symm h0, Ne.symm h1]

theorem meanMatrix_succ_zero (k : ℕ) :
    branchingHubClimb.meanMatrix branchingLaw.rows (k + 1) 0 = ENNReal.ofReal (hubReturn k) := by
  rw [meanMatrix_succ_apply]
  simp

theorem meanMatrix_succ_succ (k : ℕ) :
    branchingHubClimb.meanMatrix branchingLaw.rows (k + 1) (k + 2) = ENNReal.ofReal (6 / 5) := by
  rw [meanMatrix_succ_apply]
  simp only [Finsupp.single_eq_same, Finsupp.single_apply, if_neg (show 0 ≠ k + 2 by omega),
    Nat.cast_zero, mul_zero, add_zero, Nat.cast_ofNat]
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

theorem meanMatrix_succ_of {k S : ℕ} (h0 : S ≠ 0) (h1 : S ≠ k + 2) :
    branchingHubClimb.meanMatrix branchingLaw.rows (k + 1) S = 0 := by
  rw [meanMatrix_succ_apply]
  simp [Ne.symm h0, Ne.symm h1]

/-- The paths of length `n + 1` from `o` avoiding `o` end at `D_{n+1}`, with mean `(1/3)·(6/5)ⁿ`.
Here the law is `branchingLaw` on the hub and branching climb. -/
theorem taboo_pow_succ_apply (n j : ℕ) :
    ((branchingHubClimb.meanMatrix branchingLaw.rows).taboo {0} ^ (n + 1)) 0 j =
      if j = n + 1 then ENNReal.ofReal (1 / 3 * (6 / 5) ^ n) else 0 := by
  induction n generalizing j with
  | zero =>
    rw [zero_add, pow_one]
    rcases eq_or_ne j 0 with rfl | hj0
    · rw [NonnegKernel.taboo_apply_of_mem _ (Set.mem_singleton 0), if_neg (by omega)]
    rw [NonnegKernel.taboo_apply_of_notMem _ (Set.notMem_singleton_iff.2 hj0)]
    rcases eq_or_ne j 1 with rfl | hj1
    · rw [meanMatrix_zero_one, if_pos rfl]; norm_num
    · rw [meanMatrix_zero_of hj0 hj1, if_neg hj1]
  | succ n ih =>
    rw [pow_succ, NonnegKernel.mul_apply, tsum_eq_single (n + 1) fun k hk => by
      rw [ih, if_neg hk, zero_mul], ih, if_pos rfl]
    rcases eq_or_ne j 0 with rfl | hj0
    · rw [NonnegKernel.taboo_apply_of_mem _ (Set.mem_singleton 0), mul_zero, if_neg (by omega)]
    rw [NonnegKernel.taboo_apply_of_notMem _ (Set.notMem_singleton_iff.2 hj0)]
    rcases eq_or_ne j (n + 2) with rfl | hj
    · rw [meanMatrix_succ_succ, if_pos rfl, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    · rw [meanMatrix_succ_of hj0 hj, mul_zero, if_neg hj]

/-! ### The block growth rate -/

theorem coeff_tabooRowSumSeries_succ (m : ℕ) :
    coeff (m + 1) ((branchingHubClimb.meanMatrix branchingLaw.rows).tabooRowSumSeries 0) =
      ENNReal.ofReal (5 / 18) * ENNReal.ofReal (6 / 5) ^ (m + 1) := by
  rw [NonnegKernel.coeff_tabooRowSumSeries, NonnegKernel.smul_apply,
    tsum_eq_single (m + 1) fun j hj => by rw [taboo_pow_succ_apply, if_neg hj, zero_mul],
    taboo_pow_succ_apply, if_pos rfl, mul_one, ← ENNReal.ofReal_pow (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  rw [pow_succ]
  ring

/-- **The block growth rate at `o` is `6/5`.** Here the law is `branchingLaw` on the hub and
branching climb. -/
theorem blockGrowthRate_branchingLaw :
    branchingHubClimb.blockGrowthRate branchingLaw.rows 0 = ENNReal.ofReal (6 / 5) := by
  rw [blockGrowthRate_eq, PowerSeries.coeffGrowthRate]
  refine Tendsto.limsup_eq ((ENNReal.tendsto_mul_pow_rpow_one_div (c := ENNReal.ofReal (5 / 18))
    (by simp) ENNReal.ofReal_ne_top (ENNReal.ofReal (6 / 5))).congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [coeff_tabooRowSumSeries_succ]

theorem coeff_tabooRowSumSeries_ne_top (m : ℕ) :
    coeff m ((branchingHubClimb.meanMatrix branchingLaw.rows).tabooRowSumSeries 0) ≠ ⊤ := by
  rcases m with _ | m
  · rw [NonnegKernel.coeff_tabooRowSumSeries, pow_zero, NonnegKernel.smul_apply]
    simp [NonnegKernel.one_apply]
  · rw [coeff_tabooRowSumSeries_succ]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)

/-! ### The first-return series at the hub -/

/-- **The first-return coefficients at `o`**: `0` at `0`, `2/3` at `1` (the production `⟨o⟩⟨o⟩`),
and `(1/3)(6/5)^k 2^{−((k+1)²+1)}` at `k + 2` (a climb to `D_{k+1}` and back). Here the law is
`branchingLaw` on the hub and branching climb. -/
theorem coeff_firstReturnSeries (n : ℕ) :
    coeff n ((branchingHubClimb.meanMatrix branchingLaw.rows).firstReturnSeries 0) =
      match n with
      | 0 => 0
      | 1 => ENNReal.ofReal (2 / 3)
      | k + 2 => ENNReal.ofReal (1 / 3 * (6 / 5) ^ k * hubReturn k) := by
  match n with
  | 0 => exact NonnegKernel.coeff_zero_firstPassageSeries _ _ _
  | 1 =>
    rw [NonnegKernel.firstReturnSeries, NonnegKernel.coeff_succ_firstPassageSeries, pow_zero,
      one_mul, meanMatrix_zero_zero]
  | k + 2 =>
    rw [NonnegKernel.firstReturnSeries, NonnegKernel.coeff_succ_firstPassageSeries,
      NonnegKernel.mul_apply, tsum_eq_single (k + 1) fun j hj => by
        rw [taboo_pow_succ_apply, if_neg hj, zero_mul], taboo_pow_succ_apply, if_pos rfl,
      meanMatrix_succ_zero, ← ENNReal.ofReal_mul (by positivity)]

/-- The climb term `(6/5)ⁿ 2^{−((n+1)²+1)} z^{n+2}` of the first-return series. -/
def climbTerm (z : ℝ) (n : ℕ) : ℝ := (6 / 5) ^ n * hubReturn n * z ^ (n + 2)

theorem climbTerm_nonneg {z : ℝ} (hz : 0 ≤ z) (n : ℕ) : 0 ≤ climbTerm z n := by
  have := hubReturn_pos n
  unfold climbTerm
  positivity

theorem climbTerm_le_geometric {z : ℝ} (hz : 0 ≤ z) (n : ℕ) :
    climbTerm z n ≤ z ^ 2 / 4 * (3 / 10 * z) ^ n := by
  unfold climbTerm
  calc (6 / 5 : ℝ) ^ n * hubReturn n * z ^ (n + 2)
      ≤ (6 / 5) ^ n * (1 / 4 * (1 / 4) ^ n) * z ^ (n + 2) := by
        gcongr; exact hubReturn_le n
    _ = z ^ 2 / 4 * (3 / 10 * z) ^ n := by
      rw [mul_pow, pow_add, show (3 / 10 : ℝ) ^ n = (6 / 5) ^ n * (1 / 4) ^ n by
        rw [← mul_pow]; norm_num]
      ring

theorem climbTerm_le_pow {z : ℝ} (hz : 0 ≤ z) (m n : ℕ) :
    climbTerm z n ≤ 2 ^ (m ^ 2) * z ^ 2 * (6 / 5 * z * (1 / 2) ^ m) ^ n := by
  have hle : hubReturn n ≤ 2 ^ (m ^ 2) * ((1 / 2) ^ m) ^ n := by
    unfold hubReturn
    have h : (1 / 2 : ℝ) ^ ((n + 1) ^ 2 + 1 + m ^ 2) ≤ (1 / 2) ^ (m * n) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith)
    rw [pow_add] at h
    have h2 : (0 : ℝ) < 2 ^ (m ^ 2) := by positivity
    calc (1 / 2 : ℝ) ^ ((n + 1) ^ 2 + 1)
        = (1 / 2) ^ ((n + 1) ^ 2 + 1) * (1 / 2) ^ (m ^ 2) * 2 ^ (m ^ 2) := by
          rw [mul_assoc, ← mul_pow]; norm_num
      _ ≤ (1 / 2) ^ (m * n) * 2 ^ (m ^ 2) := by gcongr
      _ = 2 ^ (m ^ 2) * ((1 / 2) ^ m) ^ n := by rw [pow_mul]; ring
  unfold climbTerm
  calc (6 / 5 : ℝ) ^ n * hubReturn n * z ^ (n + 2)
      ≤ (6 / 5) ^ n * (2 ^ (m ^ 2) * ((1 / 2) ^ m) ^ n) * z ^ (n + 2) := by gcongr
    _ = 2 ^ (m ^ 2) * z ^ 2 * (6 / 5 * z * (1 / 2) ^ m) ^ n := by
      rw [mul_pow, mul_pow, pow_add]; ring

theorem summable_climbTerm {z : ℝ} (hz : 0 ≤ z) : Summable (climbTerm z) := by
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < 5 / (12 * (z + 1)))
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hr : 6 / 5 * z * (1 / 2 : ℝ) ^ m < 1 := by
    rw [lt_div_iff₀ (by positivity)] at hm
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) m]
  exact Summable.of_nonneg_of_le (climbTerm_nonneg hz) (climbTerm_le_pow hz m)
    ((summable_geometric_of_lt_one (by positivity) hr).mul_left _)

/-- **The first-return series at `o`** at real `z ≥ 0`:
`F(z) = 2z/3 + (1/3)Σ_n (6/5)ⁿ 2^{−((n+1)²+1)} z^{n+2}`. Here the law is `branchingLaw` on the hub
and branching climb. -/
theorem evalENNReal_firstReturnSeries {z : ℝ} (hz : 0 ≤ z) :
    evalENNReal ((branchingHubClimb.meanMatrix branchingLaw.rows).firstReturnSeries 0)
      (ENNReal.ofReal z) = ENNReal.ofReal (2 / 3 * z + 1 / 3 * ∑' n, climbTerm z n) := by
  rw [evalENNReal_apply, tsum_eq_zero_add' ENNReal.summable, tsum_eq_zero_add' ENNReal.summable]
  have htail : ∀ k : ℕ,
      coeff (k + 1 + 1) ((branchingHubClimb.meanMatrix branchingLaw.rows).firstReturnSeries 0) *
        ENNReal.ofReal z ^ (k + 1 + 1) = ENNReal.ofReal (1 / 3 * climbTerm z k) := fun k => by
    have := hubReturn_pos k
    rw [coeff_firstReturnSeries, ← ENNReal.ofReal_pow hz,
      ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (hubReturn_pos k).le)]
    congr 1
    unfold climbTerm
    ring
  simp_rw [htail]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by have := climbTerm_nonneg hz k; positivity)
    ((summable_climbTerm hz).mul_left _), tsum_mul_left, coeff_firstReturnSeries,
    coeff_firstReturnSeries, zero_mul, zero_add, pow_one, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity)
      (mul_nonneg (by norm_num) (tsum_nonneg (climbTerm_nonneg hz)))]

/-- **The first-return series is entire**: finite at every finite point (strong R-positivity). Here
the law is `branchingLaw` on the hub and branching climb. -/
theorem evalENNReal_firstReturnSeries_ne_top {z : ℝ≥0∞} (hz : z ≠ ⊤) :
    evalENNReal ((branchingHubClimb.meanMatrix branchingLaw.rows).firstReturnSeries 0) z ≠ ⊤ := by
  rw [← ENNReal.ofReal_toReal hz, evalENNReal_firstReturnSeries ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_ne_top

theorem tsum_climbTerm_le {z : ℝ} (hz : 0 ≤ z) (hz' : z < 10 / 3) :
    ∑' n, climbTerm z n ≤ z ^ 2 / 4 * (1 - 3 / 10 * z)⁻¹ := by
  rw [← tsum_geometric_of_lt_one (by positivity) (by linarith), ← tsum_mul_left]
  exact (summable_climbTerm hz).tsum_le_tsum (climbTerm_le_geometric hz)
    ((summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left _)

theorem climbTerm_zero (z : ℝ) : climbTerm z 0 = z ^ 2 / 4 := by
  unfold climbTerm hubReturn
  norm_num
  ring

/-- **The first-return mass at `o`**: `3/4 < F(1) ≤ 11/14`. Here the law is `branchingLaw` on the
hub and branching climb. -/
theorem firstReturnMass_mem :
    ENNReal.ofReal (3 / 4) <
        evalENNReal ((branchingHubClimb.meanMatrix branchingLaw.rows).firstReturnSeries 0) 1 ∧
      evalENNReal ((branchingHubClimb.meanMatrix branchingLaw.rows).firstReturnSeries 0) 1 ≤
        ENNReal.ofReal (11 / 14) := by
  rw [← ENNReal.ofReal_one, evalENNReal_firstReturnSeries zero_le_one]
  refine ⟨(ENNReal.ofReal_lt_ofReal_iff (add_pos_of_pos_of_nonneg (by norm_num)
    (mul_nonneg (by norm_num) (tsum_nonneg (climbTerm_nonneg zero_le_one))))).2 ?_,
    ENNReal.ofReal_le_ofReal ?_⟩
  · have h := (summable_climbTerm zero_le_one).sum_le_tsum (Finset.range 2)
      (fun n _ => climbTerm_nonneg zero_le_one n)
    have h1 : 0 < climbTerm 1 1 :=
      mul_pos (mul_pos (by positivity) (hubReturn_pos 1)) (by positivity)
    rw [Finset.sum_range_succ, Finset.sum_range_one, climbTerm_zero] at h
    linarith
  · have h := tsum_climbTerm_le zero_le_one (by norm_num)
    norm_num at h ⊢
    linarith

/-- The first-return series stays below one at `6/5`. Here the law is `branchingLaw` on the hub and
branching climb. -/
theorem evalENNReal_firstReturnSeries_six_fifths_lt :
    evalENNReal ((branchingHubClimb.meanMatrix branchingLaw.rows).firstReturnSeries 0)
      (ENNReal.ofReal (6 / 5)) < 1 := by
  rw [evalENNReal_firstReturnSeries (by norm_num), ENNReal.ofReal_lt_one]
  have h := tsum_climbTerm_le (by norm_num : (0 : ℝ) ≤ 6 / 5) (by norm_num)
  norm_num at h ⊢
  linarith

/-- The first-return series exceeds one at `13/10`. Here the law is `branchingLaw` on the hub and
branching climb. -/
theorem one_lt_evalENNReal_firstReturnSeries_thirteen_tenths :
    1 < evalENNReal ((branchingHubClimb.meanMatrix branchingLaw.rows).firstReturnSeries 0)
      (ENNReal.ofReal (13 / 10)) := by
  rw [evalENNReal_firstReturnSeries (by norm_num), ← ENNReal.ofReal_one,
    ENNReal.ofReal_lt_ofReal_iff (add_pos_of_pos_of_nonneg (by norm_num)
      (mul_nonneg (by norm_num) (tsum_nonneg (climbTerm_nonneg (by norm_num)))))]
  have h := (summable_climbTerm (by norm_num : (0 : ℝ) ≤ 13 / 10)).le_tsum 0
    (fun n _ => climbTerm_nonneg (by norm_num) n)
  rw [climbTerm_zero] at h
  norm_num at h ⊢
  linarith

/-- **The first-return series meets one** at a point of `(6/5, 13/10]`. Here the law is
`branchingLaw` on the hub and branching climb. -/
theorem exists_evalENNReal_firstReturnSeries_eq_one :
    ∃ z : ℝ≥0∞, ENNReal.ofReal (6 / 5) < z ∧ z ≤ ENNReal.ofReal (13 / 10) ∧
      evalENNReal ((branchingHubClimb.meanMatrix branchingLaw.rows).firstReturnSeries 0) z = 1 := by
  obtain ⟨z, hz, hz1⟩ := PowerSeries.exists_evalENNReal_eq
    (ENNReal.ofReal_le_ofReal (by norm_num : (6 / 5 : ℝ) ≤ 13 / 10))
    evalENNReal_firstReturnSeries_six_fifths_lt.le
    one_lt_evalENNReal_firstReturnSeries_thirteen_tenths.le
    (evalENNReal_firstReturnSeries_ne_top ENNReal.ofReal_ne_top)
  refine ⟨z, lt_of_le_of_ne hz.1 ?_, hz.2, hz1⟩
  rintro rfl
  exact evalENNReal_firstReturnSeries_six_fifths_lt.ne hz1

/-! ### The rates -/

/-- **The local rate lies in `[10/13, 5/6)`** at every rule. Here the law is `branchingLaw` on the
hub and branching climb. -/
theorem localRate_mem (R : ℕ) :
    ENNReal.ofReal (10 / 13) ≤ branchingHubClimb.localRate branchingLaw.rows R ∧
      branchingHubClimb.localRate branchingLaw.rows R < ENNReal.ofReal (5 / 6) := by
  obtain ⟨z, h1, h2, hz⟩ := exists_evalENNReal_firstReturnSeries_eq_one
  rw [localRate_eq, isIrreducible_meanMatrix.convergenceNorm_eq R 0,
    NonnegKernel.convergenceNorm_eq_inv_of_evalENNReal_firstReturnSeries_eq_one hz]
  refine ⟨?_, ?_⟩
  · rw [show (10 / 13 : ℝ) = (13 / 10)⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num)]
    exact ENNReal.inv_le_inv.2 h2
  · rw [show (5 / 6 : ℝ) = (6 / 5)⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num)]
    exact ENNReal.inv_lt_inv.2 h1

/-- **The mean matrix is R-positive** at every rule: the root lies below `2`, where the first-return
series is finite. Here the law is `branchingLaw` on the hub and branching climb. -/
theorem isRPositive (R : ℕ) : (branchingHubClimb.meanMatrix branchingLaw.rows).IsRPositive R := by
  obtain ⟨z, -, h2, hz⟩ := exists_evalENNReal_firstReturnSeries_eq_one
  refine (NonnegKernel.IsIrreducible.isRPositive_iff isIrreducible_meanMatrix R 0).2 ?_
  exact NonnegKernel.isRPositive_of_evalENNReal_firstReturnSeries_eq_one hz
    (h2.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num : (13 / 10 : ℝ) < 2)))
    (evalENNReal_firstReturnSeries_ne_top ENNReal.ofReal_ne_top)

/-- **The global rate at `o` is the block rate `6/5`.** Here the law is `branchingLaw` on the hub
and branching climb. -/
theorem globalRate_branchingLaw :
    branchingHubClimb.globalRate branchingLaw.rows 0 = ENNReal.ofReal (6 / 5) := by
  rw [globalRate_eq_max _ _ coeff_tabooRowSumSeries_ne_top, blockGrowthRate_branchingLaw,
    max_eq_right ((localRate_mem 0).2.le.trans (ENNReal.ofReal_le_ofReal (by norm_num)))]

/-- **The two thresholds differ**: `ρ_loc < 1 < 6/5 = ρ_glob = ρ_blk(o)` (the two equalities are
`globalRate_branchingLaw` and `blockGrowthRate_branchingLaw`). Here the law is `branchingLaw` on the
hub and branching climb. -/
theorem localRate_lt_one_lt_globalRate :
    branchingHubClimb.localRate branchingLaw.rows 0 < 1 ∧
      1 < branchingHubClimb.globalRate branchingLaw.rows 0 := by
  refine ⟨(localRate_mem 0).2.trans (by rw [ENNReal.ofReal_lt_one]; norm_num), ?_⟩
  rw [globalRate_branchingLaw, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
  norm_num

/-- **Not light-block at `o`**: the block growth rate `6/5` exceeds the local rate. Here the law is
`branchingLaw` on the hub and branching climb. -/
theorem not_isLightBlock : ¬ branchingHubClimb.IsLightBlock branchingLaw.rows 0 := by
  rintro ⟨h, -⟩
  rw [← blockGrowthRate_eq, ← localRate_eq, blockGrowthRate_branchingLaw] at h
  have := h.trans (localRate_mem 0).2
  rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num)] at this
  norm_num at this

end BranchingHubClimbWitness

end CountableSkeleton

end PricedGrammars
