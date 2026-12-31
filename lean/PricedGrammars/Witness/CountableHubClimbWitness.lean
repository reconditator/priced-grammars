/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import PricedGrammars.Classical.NonnegKernel.RClassification
public import PricedGrammars.Countable.Law
public import PricedGrammars.Countable.LawRates
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.NonnegKernel.FirstReturnRoot
import PricedGrammars.Countable.GlobalRateFactorization

/-!
# A hub and a climb: the local rate above the block rate

Rules `o = 0` and `C_k = k` (`k ≥ 1`) with the productions `o → ⟨o⟩⟨o⟩ | ⟨C_1⟩ | a` and
`C_k → ⟨C_{k+1}⟩ | ⟨o⟩ | a`, and the law `(3/10, 2/5, 3/10)` at `o`,
`(1/2, 2^{−(k+1)}, 1/2 − 2^{−(k+1)})` at `C_k`. A return to `o` is either immediate (mean `3/5`)
or a climb `o → C_1 → ⋯ → C_k → o` of length `k + 1` and mean `(2/5)·4^{−k}`, so the first-return
series at `o` is `F(z) = (3/5)z + (z²/10)/(1 − z/4)`, of radius `4`. It meets one at
`z* = (17 − √209)/2`, so the local rate at `o` is `1/z* = (17 + √209)/40` and the mean matrix is
R-positive there. Below an `o`-node the nodes off `o` at depth `m ≥ 1` have mean `(2/5)·2^{−(m−1)}`,
so the block growth rate at `o` is `1/2`: the local rate dominates, and it is the global rate.

## Main definitions

* `CountableSkeleton.HubClimbWitness.hubClimb` — the skeleton, rules `ℕ`, productions `Fin 3`.
* `CountableSkeleton.HubClimbWitness.hubRow` — the real rows of the law.
* `CountableSkeleton.HubClimbWitness.hubLaw` — the law.

## Main results

* `CountableSkeleton.HubClimbWitness.coeff_firstReturnSeries` — the first-return coefficients at
  `o`: `0`, `3/5`, then `(2/5)·4^{−k}` at `k + 1`, `k ≥ 1`.
* `CountableSkeleton.HubClimbWitness.evalENNReal_firstReturnSeries` — for real `0 ≤ z < 4`,
  `F(z) = (3/5)z + (z²/10)/(1 − z/4)`.
* `CountableSkeleton.HubClimbWitness.evalENNReal_firstReturnSeries_root` — `F(z*) = 1` at
  `z* = (17 − √209)/2`.
* `CountableSkeleton.HubClimbWitness.localRate_hubLaw` — the local rate at `o` is
  `(17 + √209)/40`; `CountableSkeleton.HubClimbWitness.isRPositive_hubLaw` — R-positive at `o`.
* `CountableSkeleton.HubClimbWitness.blockGrowthRate_hubLaw` — the block growth rate at `o` is
  `1/2`.
* `CountableSkeleton.HubClimbWitness.globalRate_hubLaw` — the global rate at `o` is the local
  rate; `CountableSkeleton.HubClimbWitness.blockGrowthRate_lt_localRate` — `1/2 < (17 + √209)/40`.

## Modeling decisions

* The rows are real numbers read in `[0, ∞]` through `ENNReal.ofReal`; the law is assembled by
  `PMF.ofFintype`.
* The rates are those of `CountableSkeleton.localRate`, `CountableSkeleton.blockGrowthRate` and
  `CountableSkeleton.globalRate`; the local rate is located from the first-return series by
  `NonnegKernel.convergenceNorm_eq_inv_of_evalENNReal_firstReturnSeries_eq_one`, and the global
  rate is the larger of the two by `CountableSkeleton.globalRate_eq_max`.

## Scope

A witness: one grammar with infinitely many rules, at one law. Every rate is stated at the rule
`o` only. Irreducibility, the stop floor, the light-block property, class D and the behaviour of
the expected charge near the local rate are not proved here.

## Tags

witness, countable skeleton, hub, climb, first return, local rate, block growth rate, R-positive
-/

@[expose] public section

noncomputable section

open Filter Topology PowerSeries

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace HubClimbWitness

/-- **The hub and the climb**: rule `0` is the hub `o`, rule `k ≥ 1` is `C_k`; the productions
are `⟨o⟩⟨o⟩`, `⟨C_1⟩`, `a` at `o` and `⟨C_{k+1}⟩`, `⟨o⟩`, `a` at `C_k`. -/
abbrev hubClimb : CountableSkeleton ℕ where
  Production _ := Fin 3
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult n := match n with
    | 0 => ![Finsupp.single 0 2, Finsupp.single 1 1, 0]
    | k + 1 => ![Finsupp.single (k + 2) 1, Finsupp.single 0 1, 0]

/-- The real rows of the law: `(3/10, 2/5, 3/10)` at `o`, `(1/2, 2^{−(k+1)}, 1/2 − 2^{−(k+1)})`
at `C_k`. -/
def hubRow : ℕ → Fin 3 → ℝ
  | 0 => ![3 / 10, 2 / 5, 3 / 10]
  | k + 1 => ![1 / 2, (1 / 2) ^ (k + 2), 1 / 2 - (1 / 2) ^ (k + 2)]

theorem hubRow_nonneg (n : ℕ) (p : Fin 3) : 0 ≤ hubRow n p := by
  cases n with
  | zero => fin_cases p <;> norm_num [hubRow]
  | succ k =>
    have h' : (1 / 2 : ℝ) ^ (k + 2) ≤ 1 / 2 :=
      pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
    have h0 : (0 : ℝ) ≤ (1 / 2) ^ (k + 2) := by positivity
    fin_cases p
    · change (0 : ℝ) ≤ 1 / 2; norm_num
    · exact h0
    · change (0 : ℝ) ≤ 1 / 2 - (1 / 2) ^ (k + 2); linarith

theorem sum_hubRow (n : ℕ) : ∑ p, hubRow n p = 1 := by
  cases n <;> simp [hubRow, Fin.sum_univ_three] <;> norm_num

/-- **The law** of the hub and the climb, with the rows `hubRow`. -/
def hubLaw : hubClimb.ProperLaw where
  productionLaw n := PMF.ofFintype (fun p => ENNReal.ofReal (hubRow n p)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => hubRow_nonneg n p, sum_hubRow n,
      ENNReal.ofReal_one])

theorem hubLaw_rows (n : ℕ) (p : Fin 3) : hubLaw.rows n p = ENNReal.ofReal (hubRow n p) := rfl

/-! ### The mean matrix -/

theorem meanMatrix_zero_apply (S : ℕ) :
    hubClimb.meanMatrix hubLaw.rows 0 S =
      ENNReal.ofReal (3 / 10) * (Finsupp.single 0 2 S : ℕ) +
        ENNReal.ofReal (2 / 5) * (Finsupp.single 1 1 S : ℕ) := by
  rw [meanMatrix_apply, tsum_fintype, Fin.sum_univ_three, hubLaw_rows, hubLaw_rows, hubLaw_rows]
  change ENNReal.ofReal (3 / 10) * ((Finsupp.single 0 2 S : ℕ) : ℝ≥0∞) +
    ENNReal.ofReal (2 / 5) * ((Finsupp.single 1 1 S : ℕ) : ℝ≥0∞) +
    ENNReal.ofReal (3 / 10) * (((0 : ℕ →₀ ℕ) S : ℕ) : ℝ≥0∞) = _
  rw [Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, mul_zero, add_zero]

theorem meanMatrix_succ_apply (k S : ℕ) :
    hubClimb.meanMatrix hubLaw.rows (k + 1) S =
      ENNReal.ofReal (1 / 2) * (Finsupp.single (k + 2) 1 S : ℕ) +
        ENNReal.ofReal ((1 / 2) ^ (k + 2)) * (Finsupp.single 0 1 S : ℕ) := by
  rw [meanMatrix_apply, tsum_fintype, Fin.sum_univ_three, hubLaw_rows, hubLaw_rows, hubLaw_rows]
  change ENNReal.ofReal (1 / 2) * ((Finsupp.single (k + 2) 1 S : ℕ) : ℝ≥0∞) +
    ENNReal.ofReal ((1 / 2) ^ (k + 2)) * ((Finsupp.single 0 1 S : ℕ) : ℝ≥0∞) +
    ENNReal.ofReal (1 / 2 - (1 / 2) ^ (k + 2)) * (((0 : ℕ →₀ ℕ) S : ℕ) : ℝ≥0∞) = _
  rw [Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, mul_zero, add_zero]

theorem meanMatrix_zero_zero : hubClimb.meanMatrix hubLaw.rows 0 0 = ENNReal.ofReal (3 / 5) := by
  rw [meanMatrix_zero_apply]
  simp only [Finsupp.single_eq_same, Finsupp.single_apply, one_ne_zero, if_false,
    Nat.cast_zero, mul_zero, add_zero, Nat.cast_ofNat]
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

theorem meanMatrix_zero_one : hubClimb.meanMatrix hubLaw.rows 0 1 = ENNReal.ofReal (2 / 5) := by
  rw [meanMatrix_zero_apply]
  simp

theorem meanMatrix_zero_of {S : ℕ} (h0 : S ≠ 0) (h1 : S ≠ 1) :
    hubClimb.meanMatrix hubLaw.rows 0 S = 0 := by
  rw [meanMatrix_zero_apply]
  simp [Ne.symm h0, Ne.symm h1]

theorem meanMatrix_succ_zero (k : ℕ) :
    hubClimb.meanMatrix hubLaw.rows (k + 1) 0 = ENNReal.ofReal ((1 / 2) ^ (k + 2)) := by
  rw [meanMatrix_succ_apply]
  simp

theorem meanMatrix_succ_succ (k : ℕ) :
    hubClimb.meanMatrix hubLaw.rows (k + 1) (k + 2) = ENNReal.ofReal (1 / 2) := by
  rw [meanMatrix_succ_apply]
  simp

theorem meanMatrix_succ_of {k S : ℕ} (h0 : S ≠ 0) (h1 : S ≠ k + 2) :
    hubClimb.meanMatrix hubLaw.rows (k + 1) S = 0 := by
  rw [meanMatrix_succ_apply]
  simp [Ne.symm h0, Ne.symm h1]

/-! ### Paths from the hub that avoid the hub -/

/-- The paths of length `n + 1` from `o` avoiding `o` end at `C_{n+1}`, with mean `(2/5)·2^{−n}`.
Here the law is that of the hub and the climb. -/
theorem taboo_pow_succ_apply (n j : ℕ) :
    ((hubClimb.meanMatrix hubLaw.rows).taboo {0} ^ (n + 1)) 0 j =
      if j = n + 1 then ENNReal.ofReal (2 / 5 * (1 / 2) ^ n) else 0 := by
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

/-! ### The first-return series at the hub -/

/-- **The first-return coefficients at `o`**: `0` at `0`, `3/5` at `1` (the production `⟨o⟩⟨o⟩`),
and `(2/5)·4^{−(k+1)}` at `k + 2` (a climb to `C_{k+1}` and back). Here the law is that of the hub
and the climb. -/
theorem coeff_firstReturnSeries (n : ℕ) :
    coeff n ((hubClimb.meanMatrix hubLaw.rows).firstReturnSeries 0) =
      match n with
      | 0 => 0
      | 1 => ENNReal.ofReal (3 / 5)
      | k + 2 => ENNReal.ofReal (2 / 5 * (1 / 4) ^ (k + 1)) := by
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
    congr 1
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, ← pow_mul, pow_succ, pow_succ]
    ring_nf

/-- **The first-return series at `o`**: for real `0 ≤ z < 4`, `F(z) = (3/5)z + (z²/10)/(1 − z/4)`.
Here the law is that of the hub and the climb. -/
theorem evalENNReal_firstReturnSeries {z : ℝ} (hz0 : 0 ≤ z) (hz4 : z < 4) :
    evalENNReal ((hubClimb.meanMatrix hubLaw.rows).firstReturnSeries 0) (ENNReal.ofReal z) =
      ENNReal.ofReal (3 / 5 * z + z ^ 2 / 10 / (1 - z / 4)) := by
  have hq : 0 ≤ z / 4 := by positivity
  have hq1 : z / 4 < 1 := by linarith
  rw [evalENNReal_apply, tsum_eq_zero_add' ENNReal.summable, tsum_eq_zero_add' ENNReal.summable]
  have htail : ∀ k : ℕ,
      coeff (k + 1 + 1) ((hubClimb.meanMatrix hubLaw.rows).firstReturnSeries 0) *
        ENNReal.ofReal z ^ (k + 1 + 1) =
      ENNReal.ofReal (z ^ 2 / 10) * ENNReal.ofReal (z / 4) ^ k := fun k => by
    rw [coeff_firstReturnSeries, ← ENNReal.ofReal_pow hz0, ← ENNReal.ofReal_pow hq,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  simp_rw [htail]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, coeff_firstReturnSeries,
    coeff_firstReturnSeries, zero_add, pow_one, zero_mul, zero_add,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hq,
    ← ENNReal.ofReal_inv_of_pos (by linarith), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by have : 0 < 1 - z / 4 := (by linarith); positivity),
    div_eq_mul_inv _ (1 - z / 4)]

/-- The root `z* = (17 − √209)/2` of `F(z) = 1` (`evalENNReal_firstReturnSeries_root`), with
`1 < z* < 3/2`. -/
theorem root_bounds : 1 < (17 - √209) / 2 ∧ (17 - √209) / 2 < 3 / 2 := by
  have h1 : (14 : ℝ) < √209 := by
    rw [show (14 : ℝ) = √(14 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2 : √209 < (15 : ℝ) := by
    rw [show (15 : ℝ) = √(15 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  constructor <;> linarith

/-- **The first-return series meets one at `z* = (17 − √209)/2`.** Here the law is that of the hub
and the climb. -/
theorem evalENNReal_firstReturnSeries_root :
    evalENNReal ((hubClimb.meanMatrix hubLaw.rows).firstReturnSeries 0)
      (ENNReal.ofReal ((17 - √209) / 2)) = 1 := by
  obtain ⟨h1, h2⟩ := root_bounds
  rw [evalENNReal_firstReturnSeries (by linarith) (by linarith), ← ENNReal.ofReal_one]
  congr 1
  have hs : √209 ^ 2 = 209 := Real.sq_sqrt (by norm_num)
  set z := (17 - √209) / 2 with hz
  have key : z ^ 2 = 17 * z - 20 := by rw [hz]; linear_combination (1 / 4) * hs
  have hd : 4 - z ≠ 0 := by linarith
  field_simp
  linear_combination (-10) * key

/-- **The local rate at `o` is `(17 + √209)/40`.** Here the law is that of the hub and the climb. -/
theorem localRate_hubLaw :
    hubClimb.localRate hubLaw.rows 0 = ENNReal.ofReal ((17 + √209) / 40) := by
  obtain ⟨h1, -⟩ := root_bounds
  rw [localRate_eq, NonnegKernel.convergenceNorm_eq_inv_of_evalENNReal_firstReturnSeries_eq_one
    evalENNReal_firstReturnSeries_root, ← ENNReal.ofReal_inv_of_pos (by linarith)]
  congr 1
  have hs : √209 ^ 2 = 209 := Real.sq_sqrt (by norm_num)
  have hd : (17 - √209) ≠ 0 := by linarith
  field_simp
  linear_combination hs

/-- **The mean matrix is R-positive at `o`**: the root `z*` lies below `2`, where the first-return
series is finite. Here the law is that of the hub and the climb. -/
theorem isRPositive_hubLaw : (hubClimb.meanMatrix hubLaw.rows).IsRPositive 0 := by
  obtain ⟨-, h2⟩ := root_bounds
  refine NonnegKernel.isRPositive_of_evalENNReal_firstReturnSeries_eq_one
    evalENNReal_firstReturnSeries_root (w := ENNReal.ofReal 2)
    ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by linarith)) ?_
  rw [evalENNReal_firstReturnSeries (by norm_num) (by norm_num)]
  exact ENNReal.ofReal_ne_top

/-! ### The block growth rate at the hub -/

theorem two_inv_eq_ofReal : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
  rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

theorem coeff_tabooRowSumSeries_succ (m : ℕ) :
    coeff (m + 1) ((hubClimb.meanMatrix hubLaw.rows).tabooRowSumSeries 0) =
      ENNReal.ofReal (4 / 5) * 2⁻¹ ^ (m + 1) := by
  rw [NonnegKernel.coeff_tabooRowSumSeries, NonnegKernel.smul_apply,
    tsum_eq_single (m + 1) fun j hj => by rw [taboo_pow_succ_apply, if_neg hj, zero_mul],
    taboo_pow_succ_apply, if_pos rfl, mul_one, two_inv_eq_ofReal,
    ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  rw [pow_succ]
  ring

/-- **The block growth rate at `o` is `1/2`.** Here the law is that of the hub and the climb. -/
theorem blockGrowthRate_hubLaw : hubClimb.blockGrowthRate hubLaw.rows 0 = 2⁻¹ := by
  rw [blockGrowthRate_eq, PowerSeries.coeffGrowthRate]
  refine Tendsto.limsup_eq ((ENNReal.tendsto_mul_pow_rpow_one_div (c := ENNReal.ofReal (4 / 5))
    (by simp) ENNReal.ofReal_ne_top 2⁻¹).congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [coeff_tabooRowSumSeries_succ]

/-- **The global rate at `o` is the local rate**, the larger of the local and the block rate. Here
the law is that of the hub and the climb. -/
theorem globalRate_hubLaw :
    hubClimb.globalRate hubLaw.rows 0 = ENNReal.ofReal ((17 + √209) / 40) := by
  have hlt : (2⁻¹ : ℝ≥0∞) ≤ ENNReal.ofReal ((17 + √209) / 40) := by
    rw [two_inv_eq_ofReal]
    refine ENNReal.ofReal_le_ofReal ?_
    obtain ⟨-, h2⟩ := root_bounds
    linarith
  rw [globalRate_eq_max _ _ fun m => ?_, localRate_hubLaw, blockGrowthRate_hubLaw,
    max_eq_left hlt]
  rcases m with _ | m
  · rw [NonnegKernel.coeff_tabooRowSumSeries, pow_zero, NonnegKernel.smul_apply]
    simp [NonnegKernel.one_apply]
  · rw [coeff_tabooRowSumSeries_succ]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)

/-- **The local rate dominates the block rate at `o`**: `1/2 < (17 + √209)/40`. Here the law is that
of the hub and the climb. -/
theorem blockGrowthRate_lt_localRate :
    hubClimb.blockGrowthRate hubLaw.rows 0 < hubClimb.localRate hubLaw.rows 0 := by
  rw [blockGrowthRate_hubLaw, localRate_hubLaw, two_inv_eq_ofReal]
  refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
  obtain ⟨-, h2⟩ := root_bounds
  linarith

end HubClimbWitness

end CountableSkeleton

end PricedGrammars
