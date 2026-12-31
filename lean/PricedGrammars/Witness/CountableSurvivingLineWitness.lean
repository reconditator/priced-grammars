/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import PricedGrammars.Countable.LawRates
public import PricedGrammars.Countable.TreeSystem
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.CoreRuleSetFinishing

/-!
# A line that does not finish at threshold rate one

Rules `R_n` (`n ≥ 0`) with the productions `R_n → ⟨R_{n+1}⟩ | ⟨R_{n+1}⟩⟨R_{n+1}⟩ | ⟨R_0⟩ | a`, and
the law `(1 − e_n − 2b_n, b_n, b_n, e_n)` with `e_n = 1/(n+2)²` and `b_n = 2^{−(n+4)}`. The mean
matrix is `M(R_n, R_{n+1}) = 1 − e_n`, `M(R_n, R_0) = b_n`, with row sums `1 − e_n + b_n ≤ 1`.
The vector `(n+1)/(n+2)` is not shrunk by the kernel, so the bounded Collatz–Wielandt number, the
liminf rate, the global rate and the bounded spectral radius are all one at every rule, and the
global rate is not attained. The vector `2/(n+2)` is a supersolution of the tree system, so the
law does not finish from `R_1`, hence from no rule: the derivation survives along a line whose
one-child probabilities `1 − e_n − 2b_n` tend to one.

## Main definitions

* `CountableSkeleton.SurvivingLineWitness.lineSkeleton` — the skeleton, rules `ℕ`, productions
  `Fin 4`.
* `CountableSkeleton.SurvivingLineWitness.stopMass`,
  `CountableSkeleton.SurvivingLineWitness.branchMass` — `e_n = 1/(n+2)²` and `b_n = 2^{−(n+4)}`.
* `CountableSkeleton.SurvivingLineWitness.lineRow`, `CountableSkeleton.SurvivingLineWitness.lineLaw`
  — the rows and the law.

## Main results

* `CountableSkeleton.SurvivingLineWitness.meanMatrix_succ`,
  `CountableSkeleton.SurvivingLineWitness.meanMatrix_zero` — the mean matrix.
* `CountableSkeleton.SurvivingLineWitness.extinctionVector_lt_one` — the law fails to finish from
  every rule; `CountableSkeleton.SurvivingLineWitness.not_isFinishing`.
* `CountableSkeleton.SurvivingLineWitness.rates_eq_one` — at every rule the bounded
  Collatz–Wielandt number, the liminf rate and the global rate are one, and the bounded spectral
  radius is one; `CountableSkeleton.SurvivingLineWitness.not_isGlobalRateAttained`.
* `CountableSkeleton.SurvivingLineWitness.tendsto_lineLaw_rows_zero` — the one-child probabilities
  tend to one.

## Modeling decisions

* The rows are real numbers read in `[0, ∞]` through `ENNReal.ofReal`; the law is assembled by
  `PMF.ofFintype`.
* Survival is read from the tree system's least fixed point through a supersolution
  (`CountableSkeleton.extinctionVector_le_of_generatingMap_le`); the rates are those of the mean
  matrix (`CountableSkeleton.boundedCollatzWielandt`, `CountableSkeleton.globalRate`,
  `CountableSkeleton.boundedSpectralRadius`).

## Scope

A witness: one grammar with infinitely many rules, at one law. The finishing probability is not
computed; the local rate and the other fixed points of the tree system are not stated here.

## Tags

witness, countable skeleton, finishing, survival, threshold rate, global rate, line
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace SurvivingLineWitness

/-- **The line with returns**: rules `R_n = n`, four productions at every rule, in the order
`⟨R_{n+1}⟩`, `⟨R_{n+1}⟩⟨R_{n+1}⟩`, `⟨R_0⟩`, `a`. -/
abbrev lineSkeleton : CountableSkeleton ℕ where
  Production _ := Fin 4
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult n := ![Finsupp.single (n + 1) 1, Finsupp.single (n + 1) 2, Finsupp.single 0 1, 0]

/-- **The stop mass** `e_n = 1/(n+2)²`. -/
def stopMass (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2) ^ 2

/-- **The branch mass** `b_n = 2^{−(n+4)}`. -/
def branchMass (n : ℕ) : ℝ := (1 / 2) ^ (n + 4)

theorem branchMass_pos (n : ℕ) : 0 < branchMass n := by unfold branchMass; positivity

theorem stopMass_pos (n : ℕ) : 0 < stopMass n := by unfold stopMass; positivity

theorem stopMass_le (n : ℕ) : stopMass n ≤ 1 / 4 := by
  unfold stopMass
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

theorem branchMass_le (n : ℕ) : branchMass n ≤ 1 / 16 := by
  unfold branchMass
  calc (1 / 2 : ℝ) ^ (n + 4) ≤ (1 / 2) ^ 4 := pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (by omega)
    _ = 1 / 16 := by norm_num

theorem sq_le_two_pow (n : ℕ) : (n + 2) ^ 2 ≤ 2 ^ (n + 4) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rcases k with _ | k
    · norm_num
    have h : (k + 1 + 1 + 2) ^ 2 ≤ 2 * (k + 1 + 2) ^ 2 := by ring_nf; nlinarith
    rw [pow_succ 2 (k + 1 + 4)]
    linarith

/-- `b_n (n+2)² ≤ 1`, so `b_n ≤ e_n`, for the branch mass `b_n` and the stop mass `e_n` of the line
with returns. -/
theorem branchMass_mul_le (n : ℕ) : branchMass n * ((n : ℝ) + 2) ^ 2 ≤ 1 := by
  have h : ((n : ℝ) + 2) ^ 2 ≤ 2 ^ (n + 4) := by exact_mod_cast sq_le_two_pow n
  unfold branchMass
  rw [one_div_pow]
  calc 1 / 2 ^ (n + 4) * ((n : ℝ) + 2) ^ 2 ≤ 1 / 2 ^ (n + 4) * 2 ^ (n + 4) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = 1 := by field_simp

theorem branchMass_le_stopMass (n : ℕ) : branchMass n ≤ stopMass n := by
  have h := branchMass_mul_le n
  unfold stopMass
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- The rows of the law of the line with returns: `(1 − e_n − 2b_n, b_n, b_n, e_n)` at `R_n`, `e_n`
the stop mass and `b_n` the branch mass. -/
def lineRow (n : ℕ) : Fin 4 → ℝ :=
  ![1 - stopMass n - 2 * branchMass n, branchMass n, branchMass n, stopMass n]

theorem lineRow_pos (n : ℕ) (p : Fin 4) : 0 < lineRow n p := by
  have := stopMass_le n
  have := branchMass_le n
  have := stopMass_pos n
  have := branchMass_pos n
  fin_cases p
  · change 0 < 1 - stopMass n - 2 * branchMass n; linarith
  · exact branchMass_pos n
  · exact branchMass_pos n
  · exact stopMass_pos n

theorem sum_lineRow (n : ℕ) : ∑ p, lineRow n p = 1 := by
  rw [Fin.sum_univ_four]
  change 1 - stopMass n - 2 * branchMass n + branchMass n + branchMass n + stopMass n = 1
  ring

/-- **The law of the line with returns**: the rows `(1 − e_n − 2b_n, b_n, b_n, e_n)` at `R_n`, `e_n`
the stop mass and `b_n` the branch mass. -/
def lineLaw : lineSkeleton.ProperLaw where
  productionLaw n := PMF.ofFintype (fun p => ENNReal.ofReal (lineRow n p)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => (lineRow_pos n p).le, sum_lineRow n,
      ENNReal.ofReal_one])

theorem lineLaw_rows (n : ℕ) (p : Fin 4) : lineLaw.rows n p = ENNReal.ofReal (lineRow n p) :=
  rfl

theorem isPositiveLaw_lineLaw : IsPositiveLaw lineLaw := fun n p =>
  ENNReal.ofReal_pos.2 (lineRow_pos n p)

/-! ### The mean matrix -/

theorem meanMatrix_apply' (n S : ℕ) :
    lineSkeleton.meanMatrix lineLaw.rows n S =
      ENNReal.ofReal (lineRow n 0) * (Finsupp.single (n + 1) 1 S : ℕ) +
        ENNReal.ofReal (lineRow n 1) * (Finsupp.single (n + 1) 2 S : ℕ) +
        ENNReal.ofReal (lineRow n 2) * (Finsupp.single 0 1 S : ℕ) := by
  rw [meanMatrix_apply, tsum_fintype, Fin.sum_univ_four]
  change ENNReal.ofReal (lineRow n 0) * ((Finsupp.single (n + 1) 1 S : ℕ) : ℝ≥0∞) +
    ENNReal.ofReal (lineRow n 1) * ((Finsupp.single (n + 1) 2 S : ℕ) : ℝ≥0∞) +
    ENNReal.ofReal (lineRow n 2) * ((Finsupp.single 0 1 S : ℕ) : ℝ≥0∞) +
    ENNReal.ofReal (lineRow n 3) * (((0 : ℕ →₀ ℕ) S : ℕ) : ℝ≥0∞) = _
  rw [Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, mul_zero, add_zero]

/-- The mean matrix of the line with returns has `M(R_n, R_{n+1}) = 1 − e_n`, `e_n` the stop mass.
-/
theorem meanMatrix_succ (n : ℕ) :
    lineSkeleton.meanMatrix lineLaw.rows n (n + 1) = ENNReal.ofReal (1 - stopMass n) := by
  have hne : (0 : ℕ) ≠ n + 1 := (Nat.succ_ne_zero n).symm
  rw [meanMatrix_apply']
  simp only [Finsupp.single_eq_same, Finsupp.single_apply, hne, if_false, Nat.cast_zero,
    mul_zero, add_zero, Nat.cast_ofNat, Nat.cast_one, mul_one]
  rw [mul_comm, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (lineRow_pos n 0).le (by linarith [lineRow_pos n 1])]
  congr 1
  change 1 - stopMass n - 2 * branchMass n + 2 * branchMass n = _
  ring

/-- The mean matrix of the line with returns has `M(R_n, R_0) = b_n`, `b_n` the branch mass. -/
theorem meanMatrix_zero (n : ℕ) :
    lineSkeleton.meanMatrix lineLaw.rows n 0 = ENNReal.ofReal (branchMass n) := by
  have hne : n + 1 ≠ 0 := Nat.succ_ne_zero n
  rw [meanMatrix_apply']
  simp only [Finsupp.single_eq_same, Finsupp.single_apply, hne, if_false, Nat.cast_zero,
    mul_zero, zero_add, Nat.cast_one, mul_one]
  rfl

theorem meanMatrix_of_ne {n S : ℕ} (h1 : S ≠ n + 1) (h0 : S ≠ 0) :
    lineSkeleton.meanMatrix lineLaw.rows n S = 0 := by
  rw [meanMatrix_apply']
  simp [Ne.symm h1, Ne.symm h0]

/-! ### Survival -/

/-- The tree system of the law of the line with returns, written out at a vector `σ` of nonnegative
real values. -/
theorem generatingMap_ofReal (σ : ℕ → ℝ) (hσ : ∀ n, 0 ≤ σ n) (n : ℕ) :
    lineSkeleton.generatingMap lineLaw.rows (fun m => ENNReal.ofReal (σ m)) n =
      ENNReal.ofReal (lineRow n 0 * σ (n + 1) + lineRow n 1 * σ (n + 1) ^ 2 +
        lineRow n 2 * σ 0 + lineRow n 3) := by
  have h := fun p => (lineRow_pos n p).le
  rw [generatingMap_apply, tsum_fintype, Fin.sum_univ_four]
  simp only [lineLaw_rows]
  change ENNReal.ofReal (lineRow n 0) * (Finsupp.single (n + 1) 1).prod
      (fun S k => ENNReal.ofReal (σ S) ^ k) +
    ENNReal.ofReal (lineRow n 1) * (Finsupp.single (n + 1) 2).prod
      (fun S k => ENNReal.ofReal (σ S) ^ k) +
    ENNReal.ofReal (lineRow n 2) * (Finsupp.single 0 1).prod
      (fun S k => ENNReal.ofReal (σ S) ^ k) +
    ENNReal.ofReal (lineRow n 3) * (0 : ℕ →₀ ℕ).prod (fun S k => ENNReal.ofReal (σ S) ^ k) = _
  rw [Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp),
    Finsupp.prod_single_index (by simp), Finsupp.prod_zero_index, pow_one, pow_one, mul_one]
  have t0 := mul_nonneg (h 0) (hσ (n + 1))
  have t1 := mul_nonneg (h 1) (pow_nonneg (hσ (n + 1)) 2)
  have t2 := mul_nonneg (h 2) (hσ 0)
  rw [ENNReal.ofReal_add (add_nonneg (add_nonneg t0 t1) t2) (h 3),
    ENNReal.ofReal_add (add_nonneg t0 t1) t2, ENNReal.ofReal_add t0 t1,
    ENNReal.ofReal_mul (h 0), ENNReal.ofReal_mul (h 1), ENNReal.ofReal_mul (h 2),
    ENNReal.ofReal_pow (hσ _)]

/-- **The supersolution** `2/(n+2)` of the tree system of the line with returns. -/
theorem generatingMap_le :
    lineSkeleton.generatingMap lineLaw.rows (fun m : ℕ => ENNReal.ofReal (2 / ((m : ℝ) + 2))) ≤
      fun m : ℕ => ENNReal.ofReal (2 / ((m : ℝ) + 2)) := by
  intro n
  rw [generatingMap_ofReal _ (fun m => by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hb := branchMass_mul_le n
  have hb0 := (branchMass_pos n).le
  change (1 - stopMass n - 2 * branchMass n) * (2 / (((n + 1 : ℕ) : ℝ) + 2)) +
    branchMass n * (2 / (((n + 1 : ℕ) : ℝ) + 2)) ^ 2 + branchMass n * (2 / (((0 : ℕ) : ℝ) + 2)) +
    stopMass n ≤ 2 / ((n : ℝ) + 2)
  unfold stopMass
  push_cast
  set t : ℝ := (n : ℝ) with ht
  set B := branchMass n
  have t0 : 0 ≤ t := Nat.cast_nonneg n
  field_simp
  nlinarith [mul_nonneg hb0 t0, mul_nonneg (mul_nonneg hb0 t0) t0,
    mul_nonneg (mul_nonneg (mul_nonneg hb0 t0) t0) t0]

theorem refs_zero (n : ℕ) : lineSkeleton.Refs n 0 := ⟨(2 : Fin 4), by simp⟩

theorem refs_succ (n : ℕ) : lineSkeleton.Refs n (n + 1) := ⟨(0 : Fin 4), by simp⟩

theorem reach_zero (S : ℕ) : lineSkeleton.Reach 0 S := by
  induction S with
  | zero => exact Relation.ReflTransGen.refl
  | succ k ih => exact ih.tail (refs_succ k)

/-- **The mean matrix of the line with returns is irreducible**: every rule references `R_0`, which
climbs to every rule. -/
theorem isIrreducible_meanMatrix : (lineSkeleton.meanMatrix lineLaw.rows).IsIrreducible :=
  (isIrreducible_meanMatrix_iff isPositiveLaw_lineLaw).2 fun R S =>
    Relation.TransGen.head' (refs_zero R) (reach_zero S)

/-- **The law of the line with returns fails to finish from every rule**: from `R_1` it finishes
with probability at most `2/3`, and every rule reaches `R_1`. -/
theorem extinctionVector_lt_one (R : ℕ) : lineSkeleton.extinctionVector lineLaw.rows R < 1 := by
  have h1 : lineSkeleton.extinctionVector lineLaw.rows 1 < 1 := by
    refine (extinctionVector_le_of_generatingMap_le generatingMap_le 1).trans_lt ?_
    rw [ENNReal.ofReal_lt_one]
    norm_num
  refine lt_of_le_of_ne (extinctionVector_le_one lineLaw R) fun h => h1.ne ?_
  exact extinctionVector_eq_one_of_reach isPositiveLaw_lineLaw
    ((Relation.ReflTransGen.single (refs_zero R)).trans (reach_zero 1)) h

/-- **The law of the line with returns does not finish.** -/
theorem not_isFinishing : ¬ lineSkeleton.IsFinishing lineLaw.rows := fun h =>
  (extinctionVector_lt_one 0).ne (congrFun h 0)

/-! ### The rates -/

/-- The test vector `(n+1)/(n+2)` is not shrunk by the mean matrix of the line with returns. -/
theorem testVector_le_smul :
    (1 : ℝ≥0∞) • (fun n : ℕ => ENNReal.ofReal (((n : ℝ) + 1) / ((n : ℝ) + 2))) ≤
      lineSkeleton.meanMatrix lineLaw.rows •
        fun n : ℕ => ENNReal.ofReal (((n : ℝ) + 1) / ((n : ℝ) + 2)) := by
  intro n
  rw [one_smul, NonnegKernel.smul_apply]
  refine le_trans ?_ (ENNReal.le_tsum (n + 1))
  rw [meanMatrix_succ, ← ENNReal.ofReal_mul (by linarith [stopMass_le n])]
  refine le_of_eq (congrArg ENNReal.ofReal ?_)
  unfold stopMass
  push_cast
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  field_simp
  ring

theorem testVector_le_one :
    (fun n : ℕ => ENNReal.ofReal (((n : ℝ) + 1) / ((n : ℝ) + 2))) ≤ fun _ => (1 : ℝ≥0∞) :=
  fun n => ENNReal.ofReal_le_one.2 ((div_le_one (by positivity)).2 (by linarith))

theorem testVector_pos (n : ℕ) : 0 < ENNReal.ofReal (((n : ℝ) + 1) / ((n : ℝ) + 2)) :=
  ENNReal.ofReal_pos.2 (by positivity)

/-- **The row sums of the mean matrix of the line with returns are at most one** (`1 − e_n + b_n` at
`R_n`, `e_n` the stop mass and `b_n` the branch mass).
-/
theorem linftyNorm_meanMatrix_le_one : (lineSkeleton.meanMatrix lineLaw.rows).linftyNorm ≤ 1 := by
  refine iSup_le fun n => ?_
  rw [tsum_eq_sum (s := {0, n + 1}) (fun j hj => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      exact meanMatrix_of_ne hj.2 hj.1),
    Finset.sum_pair (by omega), meanMatrix_zero, meanMatrix_succ,
    ← ENNReal.ofReal_add (branchMass_pos n).le (by linarith [stopMass_le n])]
  exact ENNReal.ofReal_le_one.2 (by linarith [branchMass_le_stopMass n])

/-- **The threshold rate, the liminf rate, the global rate and the bounded spectral radius of the
line with returns are one** at every rule. -/
theorem rates_eq_one (R : ℕ) :
    lineSkeleton.boundedCollatzWielandt lineLaw.rows R = 1 ∧
      lineSkeleton.lowerGlobalRate lineLaw.rows R = 1 ∧
      lineSkeleton.globalRate lineLaw.rows R = 1 ∧
      lineSkeleton.boundedSpectralRadius lineLaw.rows = 1 := by
  rw [boundedCollatzWielandt_eq, lowerGlobalRate_eq, globalRate_eq, boundedSpectralRadius_eq]
  set K := lineSkeleton.meanMatrix lineLaw.rows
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

/-- **The global rate of the line with returns is not attained** at any rule. -/
theorem not_isGlobalRateAttained (R : ℕ) : ¬ lineSkeleton.IsGlobalRateAttained lineLaw.rows R := by
  have hg := (rates_eq_one R).2.2.1
  rw [globalRate_eq] at hg
  rw [isGlobalRateAttained_iff, NonnegKernel.isRowGrowthRateAttained_iff, hg, inv_one,
    not_not, PowerSeries.evalENNReal_apply]
  refine top_unique ((ENNReal.tsum_const_eq_top_of_ne_zero (testVector_pos R).ne').symm.le.trans
    (ENNReal.tsum_le_tsum fun n => ?_))
  rw [one_pow, mul_one, NonnegKernel.coeff_rowSumSeries]
  have h := NonnegKernel.pow_smul_le_pow_smul_of_le_smul testVector_le_smul n R
  rw [one_pow, one_smul] at h
  exact h.trans (NonnegKernel.smul_mono_right _ testVector_le_one R)

/-! ### The one-child probabilities -/

/-- **The one-child probabilities of the line with returns tend to one**: the production `⟨R_{n+1}⟩`
has probability `1 − e_n − 2b_n`, `e_n` the stop mass and `b_n` the branch mass. -/
theorem tendsto_lineLaw_rows_zero : Tendsto (fun n => lineLaw.rows n 0) atTop (𝓝 1) := by
  have he : Tendsto stopMass atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 2) ^ 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).comp
        (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    have h2 := tendsto_inv_atTop_zero.comp h1
    refine h2.congr fun n => ?_
    simp [stopMass, Function.comp]
  have hb : Tendsto branchMass atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul ((1 / 2) ^ 4)
    rw [mul_zero] at h
    refine h.congr fun n => ?_
    simp only [branchMass, pow_add]
    ring
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub he |>.sub (hb.const_mul 2)
  rw [mul_zero, sub_zero, sub_zero] at h
  rw [show (fun n => lineLaw.rows n 0) =
      fun n => ENNReal.ofReal (1 - stopMass n - 2 * branchMass n) from funext fun _ => rfl,
    ← ENNReal.ofReal_one]
  exact ENNReal.tendsto_ofReal h

end SurvivingLineWitness

end CountableSkeleton

end PricedGrammars
