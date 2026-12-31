/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import PricedGrammars.Classical.NonnegKernel.FirstEntranceKernel
public import PricedGrammars.Countable.ChainSkeleton
public import PricedGrammars.Countable.CoreRuleSet
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.CoreRuleSetMeans
import PricedGrammars.Countable.DerivationMassComparison

/-!
# Unfinished mass with an infinite first-entrance mean

Rules `o = 0` and `R_n = n` (`n ≥ 1`) with the productions `o → ⟨R_1⟩ | a` and
`R_n → ⟨R_{n+1}⟩⟨o⟩ | a`, and the law `(1/2, 1/2)` at `o`, `(1 − 4^{−n}, 4^{−n})` at `R_n`; the
core rule set is `{o}`. With the references to `o` cut, the climb `o → R_1 → R_2 → ⋯` is a linear
chain that never stops with probability `(1/2)Π_{n≥1}(1 − 4^{−n})`: that is the unfinished mass
of the blocks at `o`, between `1/3` and `45/128`. Every rung of the climb sends a reference back
to `o`, so the first-entrance mean `M^{{o}}(o, o)` (which counts the core-rule leaves of infinite
pieces too) is infinite, while the finite blocks at `o` carry a finite mean number of `o`-leaves:
the row of the inlined grammar has finite mean, at most `4/9`.

## Main definitions

* `CountableSkeleton.HubLeavesWitness.hubLeaves` — the skeleton, rules `ℕ`, productions `Fin 2`.
* `CountableSkeleton.HubLeavesWitness.leafRow` — the real rows of the law.
* `CountableSkeleton.HubLeavesWitness.leavesLaw` — the law.

## Main results

* `CountableSkeleton.HubLeavesWitness.unfinishedMass_leavesLaw` — the unfinished mass at `o` of
  the core rule set `{o}` is `(1/2)·⨅_j Π_{i<j}(1 − 4^{−(i+1)})`;
  `CountableSkeleton.HubLeavesWitness.unfinishedMass_leavesLaw_mem` — it lies in `[1/3, 45/128]`.
* `CountableSkeleton.HubLeavesWitness.firstEntranceKernel_leavesLaw` — the first-entrance mean
  `M^{{o}}(o, o)` is `∞`.
* `CountableSkeleton.HubLeavesWitness.tsum_blockLaw_mul_blockMult_le` — the mean number of
  `o`-leaves of the finite blocks at `o`, `Σ_blk Q^{{o}}(blk|o)·c_blk(o)`, is at most `4/9`, so the
  row of the inlined grammar has finite mean.

## Modeling decisions

* The rows are real numbers read in `[0, ∞]` through `ENNReal.ofReal`; the law is assembled by
  `PMF.ofFintype`.
* With the references to `o` cut, the killed region has the reference multisets of the chain
  `CountableSkeleton.chain` with one reference to the next rung in the first production and none
  in the second; its tree system and its mean matrix are those of the chain, so the row mass is
  read from `CountableSkeleton.chain_extinctionVector_eq_of_linear`.
* The finite mean of the inlined row is bounded by comparing the block masses with the constant
  rows `(1/4, 3/4)` through the factors `(4/3)·4^{−n}`
  (`CountableSkeleton.tsum_derivMass_mul_accumulatedCharge_le_mul`).

## Scope

A witness: one grammar with infinitely many rules, at one law and the core rule set `{o}`. The
value of the mean of the inlined row is not computed (only the bound `4/9`), and the unfinished
mass is given as an infimum of finite products with a two-sided rational bracket, not as a
decimal.

## Tags

witness, countable skeleton, core rule set, block, unfinished mass, first-entrance mean
-/

@[expose] public section

noncomputable section

open Filter Topology PowerSeries Finset

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace HubLeavesWitness

/-- **The hub with leaves on a climb**: rule `0` is the hub `o`, rule `n ≥ 1` is `R_n`; the
productions are `⟨R_1⟩`, `a` at `o` and `⟨R_{n+1}⟩⟨o⟩`, `a` at `R_n`. -/
abbrev hubLeaves : CountableSkeleton ℕ where
  Production _ := Fin 2
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult n := match n with
    | 0 => ![Finsupp.single 1 1, 0]
    | k + 1 => ![Finsupp.single (k + 2) 1 + Finsupp.single 0 1, 0]

/-- The real rows of the law: `(1/2, 1/2)` at `o`, `(1 − 4^{−n}, 4^{−n})` at `R_n`. -/
def leafRow : ℕ → Fin 2 → ℝ
  | 0 => ![1 / 2, 1 / 2]
  | k + 1 => ![1 - (1 / 4) ^ (k + 1), (1 / 4) ^ (k + 1)]

theorem leafRow_nonneg (n : ℕ) (p : Fin 2) : 0 ≤ leafRow n p := by
  cases n with
  | zero => fin_cases p <;> norm_num [leafRow]
  | succ k =>
    have h1 : (1 / 4 : ℝ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h0 : (0 : ℝ) ≤ (1 / 4) ^ (k + 1) := by positivity
    fin_cases p
    · change (0 : ℝ) ≤ 1 - (1 / 4) ^ (k + 1); linarith
    · exact h0

theorem leafRow_zero_le_one (n : ℕ) : leafRow n 0 ≤ 1 := by
  cases n with
  | zero => norm_num [leafRow]
  | succ k =>
    change 1 - (1 / 4 : ℝ) ^ (k + 1) ≤ 1
    have : (0 : ℝ) ≤ (1 / 4) ^ (k + 1) := by positivity
    linarith

theorem sum_leafRow (n : ℕ) : ∑ p, leafRow n p = 1 := by
  cases n <;> norm_num [leafRow, Fin.sum_univ_two]

/-- **The law** of the hub with leaves on a climb, with the rows `leafRow`. -/
def leavesLaw : hubLeaves.ProperLaw where
  productionLaw n := PMF.ofFintype (fun p => ENNReal.ofReal (leafRow n p)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => leafRow_nonneg n p, sum_leafRow n,
      ENNReal.ofReal_one])

theorem leavesLaw_rows (n : ℕ) (p : Fin 2) :
    leavesLaw.rows n p = ENNReal.ofReal (leafRow n p) := rfl

/-! ### The killed region is a linear chain -/

/-- The number of references to the next rung: one in the first production, none in the
second. -/
def passCount : Fin 2 → ℕ := ![1, 0]

/-- The killed region at `{o}` of the hub with leaves on a climb has the reference multisets of the
chain with `passCount` references. -/
theorem killedRegion_mult (n : ℕ) (p : Fin 2) :
    (hubLeaves.killedRegion {0}).mult n p = Finsupp.single (n + 1) (passCount p) := by
  ext S
  rw [killedRegion_mult_apply]
  rcases eq_or_ne S 0 with rfl | hS
  · rw [if_pos (Set.mem_singleton 0), Finsupp.single_apply, if_neg (by omega)]
  rw [if_neg (by simpa using hS)]
  cases n with
  | zero => fin_cases p <;> simp [passCount]
  | succ k =>
    fin_cases p
    · simp [passCount, Finsupp.single_apply, Ne.symm hS]
    · simp [passCount]

/-- The chain whose reference multisets are those of the killed region. -/
abbrev killedChain : CountableSkeleton ℕ := chain (fun _ => Fin 2) (fun _ => passCount)

theorem generatingMap_killedRegion (Q : ℕ → Fin 2 → ℝ≥0∞) :
    (hubLeaves.killedRegion {0}).generatingMap Q = killedChain.generatingMap Q := by
  ext s n
  rw [generatingMap_apply, generatingMap_apply]
  refine tsum_congr fun p => ?_
  rw [killedRegion_mult]

theorem meanMatrix_killedRegion_eq (Q : ℕ → Fin 2 → ℝ≥0∞) :
    (hubLeaves.killedRegion {0}).meanMatrix Q = killedChain.meanMatrix Q := by
  funext n S
  rw [meanMatrix_apply, meanMatrix_apply]
  refine tsum_congr fun p => ?_
  rw [killedRegion_mult]

/-- The law of the hub with leaves on a climb, read on the killed chain. -/
def chainLaw : killedChain.ProperLaw := ⟨leavesLaw.productionLaw⟩

theorem chainMean_chainLaw (n : ℕ) :
    chainMean (fun _ => passCount) chainLaw.rows n = ENNReal.ofReal (leafRow n 0) := by
  rw [chainMean, tsum_fintype, Fin.sum_univ_two]
  simp [passCount, chainLaw, ProperLaw.rows, leavesLaw]

/-! ### The unfinished mass at the hub -/

theorem rowMass_leavesLaw :
    hubLeaves.rowMass leavesLaw.rows {0} 0 =
      1 - ⨅ j, ∏ i ∈ range j, ENNReal.ofReal (leafRow i 0) := by
  rw [rowMass_eq_extinctionVector, extinctionVector, generatingMap_killedRegion]
  have h := chain_extinctionVector_eq_of_linear chainLaw (fun n p => by
    fin_cases p <;> simp [passCount]) 0
  simp only [zero_add, chainMean_chainLaw] at h
  exact h

/-- The product of the first `j + 1` rung means, the first entries of the rows `leafRow` at the
rules `0, …, j`, is `(1/2)·Π_{i<j}(1 − 4^{−(i+1)})`. -/
theorem prod_rungMean_succ (j : ℕ) :
    ∏ i ∈ range (j + 1), ENNReal.ofReal (leafRow i 0) =
      ENNReal.ofReal (1 / 2) * ENNReal.ofReal (∏ i ∈ range j, (1 - (1 / 4 : ℝ) ^ (i + 1))) := by
  rw [prod_range_succ', mul_comm, ENNReal.ofReal_prod_of_nonneg fun i _ => by
    have : (1 / 4 : ℝ) ^ (i + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith]
  rfl

/-- **The unfinished mass at the hub**: `em_{{o}}(o) = (1/2)·⨅_j Π_{i<j}(1 − 4^{−(i+1)})`, the
probability that the climb never stops. Here the law is that of the hub with leaves on a climb. -/
theorem unfinishedMass_leavesLaw :
    hubLeaves.unfinishedMass leavesLaw.rows {0} 0 =
      ENNReal.ofReal (1 / 2) *
        ⨅ j, ENNReal.ofReal (∏ i ∈ range j, (1 - (1 / 4 : ℝ) ^ (i + 1))) := by
  set f : ℕ → ℝ≥0∞ := fun j => ∏ i ∈ range j, ENNReal.ofReal (leafRow i 0) with hf
  have hle1 : ∀ i, ENNReal.ofReal (leafRow i 0) ≤ 1 := fun i =>
    ENNReal.ofReal_le_one.2 (leafRow_zero_le_one i)
  have hanti : ∀ j, f (j + 1) ≤ f j := fun j => by
    simp only [hf, prod_range_succ]
    exact mul_le_of_le_one_right' (hle1 j)
  have hX : (⨅ j, f j) ≤ 1 := (iInf_le f 0).trans (by simp [hf])
  rw [unfinishedMass, rowMass_leavesLaw, ENNReal.sub_sub_cancel ENNReal.one_ne_top hX,
    ENNReal.mul_iInf_of_ne (by simp) ENNReal.ofReal_ne_top]
  simp_rw [← prod_rungMean_succ]
  exact le_antisymm (le_iInf fun j => iInf_le _ (j + 1))
    (le_iInf fun j => (iInf_le _ j).trans (hanti j))

theorem two_thirds_le_prod (j : ℕ) :
    2 / 3 + 1 / 3 * (1 / 4 : ℝ) ^ j ≤ ∏ i ∈ range j, (1 - (1 / 4 : ℝ) ^ (i + 1)) := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [prod_range_succ]
    have ht0 : (0 : ℝ) ≤ (1 / 4) ^ j := by positivity
    have ht1 : (1 / 4 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hp : (0 : ℝ) ≤ 1 - (1 / 4) ^ (j + 1) := by
      rw [pow_succ]; nlinarith
    calc 2 / 3 + 1 / 3 * (1 / 4 : ℝ) ^ (j + 1)
        ≤ (2 / 3 + 1 / 3 * (1 / 4) ^ j) * (1 - (1 / 4) ^ (j + 1)) := by
          rw [pow_succ]; nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right ih hp

/-- **A rational bracket for the unfinished mass at the hub**: `1/3 ≤ em_{{o}}(o) ≤ 45/128`. Here
the law is that of the hub with leaves on a climb. -/
theorem unfinishedMass_leavesLaw_mem :
    ENNReal.ofReal (1 / 3) ≤ hubLeaves.unfinishedMass leavesLaw.rows {0} 0 ∧
      hubLeaves.unfinishedMass leavesLaw.rows {0} 0 ≤ ENNReal.ofReal (45 / 128) := by
  rw [unfinishedMass_leavesLaw]
  constructor
  · rw [show (1 / 3 : ℝ) = 1 / 2 * (2 / 3) by norm_num, ENNReal.ofReal_mul (by norm_num)]
    refine mul_le_mul' le_rfl (le_iInf fun j => ENNReal.ofReal_le_ofReal ?_)
    have := two_thirds_le_prod j
    have : (0 : ℝ) ≤ (1 / 4) ^ j := by positivity
    linarith
  · rw [show (45 / 128 : ℝ) = 1 / 2 * (45 / 64) by norm_num, ENNReal.ofReal_mul (by norm_num)]
    refine mul_le_mul' le_rfl ((iInf_le _ 2).trans (ENNReal.ofReal_le_ofReal ?_))
    norm_num [prod_range_succ]

/-! ### The first-entrance mean at the hub -/

theorem meanMatrix_zero_apply (S : ℕ) :
    hubLeaves.meanMatrix leavesLaw.rows 0 S =
      ENNReal.ofReal (1 / 2) * (Finsupp.single 1 1 S : ℕ) := by
  rw [meanMatrix_apply, tsum_fintype, Fin.sum_univ_two, leavesLaw_rows, leavesLaw_rows]
  change ENNReal.ofReal (1 / 2) * ((Finsupp.single 1 1 S : ℕ) : ℝ≥0∞) +
    ENNReal.ofReal (1 / 2) * (((0 : ℕ →₀ ℕ) S : ℕ) : ℝ≥0∞) = _
  rw [Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, mul_zero, add_zero]

theorem meanMatrix_succ_apply (k S : ℕ) :
    hubLeaves.meanMatrix leavesLaw.rows (k + 1) S =
      ENNReal.ofReal (1 - (1 / 4) ^ (k + 1)) *
        ((Finsupp.single (k + 2) 1 + Finsupp.single 0 1 : ℕ →₀ ℕ) S : ℕ) := by
  rw [meanMatrix_apply, tsum_fintype, Fin.sum_univ_two, leavesLaw_rows, leavesLaw_rows]
  change ENNReal.ofReal (1 - (1 / 4) ^ (k + 1)) *
      (((Finsupp.single (k + 2) 1 + Finsupp.single 0 1 : ℕ →₀ ℕ) S : ℕ) : ℝ≥0∞) +
    ENNReal.ofReal ((1 / 4) ^ (k + 1)) * (((0 : ℕ →₀ ℕ) S : ℕ) : ℝ≥0∞) = _
  rw [Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, mul_zero, add_zero]

/-- The paths of length `n + 1` from `o` avoiding `o` end at `R_{n+1}`, with mean
`(1/2)·Π_{i<n}(1 − 4^{−(i+1)})`. Here the law is that of the hub with leaves on a climb. -/
theorem taboo_pow_succ_apply (n j : ℕ) :
    ((hubLeaves.meanMatrix leavesLaw.rows).taboo {0} ^ (n + 1)) 0 j =
      if j = n + 1 then
        ENNReal.ofReal (1 / 2 * ∏ i ∈ range n, (1 - (1 / 4 : ℝ) ^ (i + 1))) else 0 := by
  induction n generalizing j with
  | zero =>
    rw [zero_add, pow_one]
    rcases eq_or_ne j 0 with rfl | hj0
    · rw [NonnegKernel.taboo_apply_of_mem _ (Set.mem_singleton 0), if_neg (by omega)]
    rw [NonnegKernel.taboo_apply_of_notMem _ (Set.notMem_singleton_iff.2 hj0),
      meanMatrix_zero_apply, Finsupp.single_apply]
    rcases eq_or_ne j 1 with rfl | hj1
    · simp
    · rw [if_neg (Ne.symm hj1), if_neg hj1, Nat.cast_zero, mul_zero]
  | succ n ih =>
    rw [pow_succ, NonnegKernel.mul_apply, tsum_eq_single (n + 1) fun k hk => by
      rw [ih, if_neg hk, zero_mul], ih, if_pos rfl]
    rcases eq_or_ne j 0 with rfl | hj0
    · rw [NonnegKernel.taboo_apply_of_mem _ (Set.mem_singleton 0), mul_zero, if_neg (by omega)]
    rw [NonnegKernel.taboo_apply_of_notMem _ (Set.notMem_singleton_iff.2 hj0),
      meanMatrix_succ_apply, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply,
      if_neg (Ne.symm hj0), add_zero]
    have hp : (0 : ℝ) ≤ 1 - (1 / 4) ^ (n + 1) := by
      have : (1 / 4 : ℝ) ^ (n + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    have hnn : (0 : ℝ) ≤ 1 / 2 * ∏ i ∈ range n, (1 - (1 / 4 : ℝ) ^ (i + 1)) := by
      refine mul_nonneg (by norm_num) (prod_nonneg fun i _ => ?_)
      have : (1 / 4 : ℝ) ^ (i + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    rcases eq_or_ne j (n + 2) with rfl | hj
    · rw [if_pos rfl, if_pos rfl, Nat.cast_one, mul_one, ← ENNReal.ofReal_mul hnn,
        prod_range_succ, mul_assoc]
    · rw [if_neg (Ne.symm hj), if_neg hj, Nat.cast_zero, mul_zero, mul_zero]

/-- The first-return coefficients at `o` from step two on are at least `1/3`. Here the law is that
of the hub with leaves on a climb. -/
theorem third_le_coeff_firstReturnSeries (n : ℕ) :
    ENNReal.ofReal (1 / 3) ≤
      coeff (n + 2) ((hubLeaves.meanMatrix leavesLaw.rows).firstReturnSeries 0) := by
  rw [NonnegKernel.firstReturnSeries, NonnegKernel.coeff_succ_firstPassageSeries,
    NonnegKernel.mul_apply, tsum_eq_single (n + 1) fun j hj => by
      rw [taboo_pow_succ_apply, if_neg hj, zero_mul], taboo_pow_succ_apply, if_pos rfl,
    meanMatrix_succ_apply, Finsupp.add_apply, Finsupp.single_apply, if_neg (by omega),
    Finsupp.single_eq_same, zero_add, Nat.cast_one, mul_one]
  have hprod := two_thirds_le_prod n
  have hp : (0 : ℝ) ≤ 1 - (1 / 4) ^ (n + 1) := by
    have : (1 / 4 : ℝ) ^ (n + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have h0 : (0 : ℝ) ≤ (1 / 4) ^ n := by positivity
  rw [← ENNReal.ofReal_mul (by nlinarith)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := two_thirds_le_prod (n + 1)
  rw [prod_range_succ] at this
  have h1 : (0 : ℝ) ≤ (1 / 4) ^ (n + 1) := by positivity
  nlinarith

/-- **The first-entrance mean at the hub is infinite**: `M^{{o}}(o, o) = ∞`; the blocks at `o` are
infinite with positive probability (`unfinishedMass_leavesLaw_mem`). Here the law is that of the hub
with leaves on a climb. -/
theorem firstEntranceKernel_leavesLaw :
    (hubLeaves.meanMatrix leavesLaw.rows).firstEntranceKernel {0}
      ⟨0, Set.mem_singleton 0⟩ ⟨0, Set.mem_singleton 0⟩ = ⊤ := by
  rw [NonnegKernel.firstEntranceKernel_singleton_apply_self, evalENNReal_apply]
  simp only [one_pow, mul_one]
  refine top_le_iff.1 ?_
  calc (⊤ : ℝ≥0∞) = ∑' _ : ℕ, ENNReal.ofReal (1 / 3) :=
        (ENNReal.tsum_const_eq_top_of_ne_zero (by norm_num)).symm
    _ ≤ ∑' n : ℕ, coeff (n + 2) ((hubLeaves.meanMatrix leavesLaw.rows).firstReturnSeries 0) :=
        ENNReal.tsum_le_tsum third_le_coeff_firstReturnSeries
    _ ≤ ∑' n : ℕ, coeff n ((hubLeaves.meanMatrix leavesLaw.rows).firstReturnSeries 0) :=
        ENNReal.tsum_comp_le_tsum_of_injective (fun a b h => by simpa using h) _

/-! ### The mean of the inlined row -/

/-- The comparison factors `(4/3)·4^{−n}`. -/
def comparisonFactor (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (4 / 3 * (1 / 4) ^ n)

/-- The comparison rows `(1/4, 3/4)` at every rule. -/
def comparisonRows : ∀ _ : ℕ, Fin 2 → ℝ≥0∞ :=
  fun _ => ![ENNReal.ofReal (1 / 4), ENNReal.ofReal (3 / 4)]

theorem comparison_le (n : ℕ) (p : Fin 2) :
    leavesLaw.rows n p *
        ((hubLeaves.killedRegion {0}).mult n p).prod (fun S k => comparisonFactor S ^ k) ≤
      comparisonFactor n * comparisonRows n p := by
  rw [killedRegion_mult, Finsupp.prod_single_index (by simp), leavesLaw_rows, comparisonFactor,
    comparisonFactor]
  have hq : (0 : ℝ) ≤ (1 / 4) ^ n := by positivity
  fin_cases p
  · simp only [passCount, comparisonRows]
    change ENNReal.ofReal (leafRow n 0) * ENNReal.ofReal (4 / 3 * (1 / 4) ^ (n + 1)) ^ 1 ≤
      ENNReal.ofReal (4 / 3 * (1 / 4) ^ n) * ENNReal.ofReal (1 / 4)
    rw [pow_one, ← ENNReal.ofReal_mul (leafRow_nonneg n 0), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := leafRow_zero_le_one n
    have h0 := leafRow_nonneg n 0
    rw [pow_succ]
    nlinarith
  · simp only [passCount, comparisonRows]
    change ENNReal.ofReal (leafRow n 1) * ENNReal.ofReal (4 / 3 * (1 / 4) ^ (n + 1)) ^ 0 ≤
      ENNReal.ofReal (4 / 3 * (1 / 4) ^ n) * ENNReal.ofReal (3 / 4)
    rw [pow_zero, mul_one, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    cases n with
    | zero => norm_num [leafRow]
    | succ k => change (1 / 4 : ℝ) ^ (k + 1) ≤ _; nlinarith

theorem extinctionVector_comparisonRows_le :
    (hubLeaves.killedRegion {0}).extinctionVector comparisonRows ≤ 1 := by
  refine extinctionVector_le_of_generatingMap_le fun n => ?_
  rw [generatingMap_apply, tsum_fintype, Fin.sum_univ_two]
  simp only [Pi.one_apply, Finsupp.prod, one_pow, prod_const_one, mul_one, comparisonRows]
  change ENNReal.ofReal (1 / 4) + ENNReal.ofReal (3 / 4) ≤ 1
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- The expected number of `o`-leaves under the comparison rows is at most `1/3`. -/
theorem expectedCharge_comparisonRows_le :
    (hubLeaves.killedRegion {0}).expectedCharge (fun T p => (hubLeaves.mult T p 0 : ℝ≥0))
      comparisonRows 0 ≤ ENNReal.ofReal (1 / 3) := by
  refine NonnegKernel.potential_le_of_le _ (y := fun _ => ENNReal.ofReal (1 / 3)) (fun n => ?_) 0
  rw [Pi.add_apply, meanMatrix_killedRegion_eq, chain_meanMatrix_smul_apply, chargePerNode_apply,
    tsum_fintype, Fin.sum_univ_two, chainMean, tsum_fintype, Fin.sum_univ_two]
  cases n with
  | zero =>
    simp only [comparisonRows, passCount, Fin.isValue, Matrix.cons_val_zero, ne_eq, zero_ne_one,
      not_false_eq_true, Finsupp.single_eq_of_ne, CharP.cast_eq_zero, ENNReal.coe_zero, mul_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Finsupp.coe_zero, Pi.zero_apply, add_zero,
      one_div, Nat.ofNat_pos, ENNReal.ofReal_inv_of_pos, ENNReal.ofReal_ofNat, zero_add,
      ENNReal.le_inv_iff_mul_le]
    rw [mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
    norm_num
  | succ k =>
    simp only [comparisonRows, passCount, Fin.isValue, Matrix.cons_val_zero, Finsupp.coe_add,
      Pi.add_apply, ne_eq, Nat.right_eq_add, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
      not_false_eq_true, Finsupp.single_eq_of_ne, Finsupp.single_eq_same, zero_add, Nat.cast_one,
      ENNReal.coe_one, mul_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, Finsupp.coe_zero,
      Pi.zero_apply, CharP.cast_eq_zero, ENNReal.coe_zero, mul_zero, add_zero, one_div,
      Nat.ofNat_pos, ENNReal.ofReal_inv_of_pos, ENNReal.ofReal_ofNat, ENNReal.le_inv_iff_mul_le]
    rw [add_mul, mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one,
      ← mul_add_one, show (3 : ℝ≥0∞) + 1 = 4 by norm_num,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

/-- **The row of the inlined grammar at the hub has finite mean**: the finite blocks at `o` carry a
mean number of `o`-leaves `Σ_blk Q^{{o}}(blk|o)·c_blk(o)` of at most `4/9`, `Q^{{o}}` the block law
and `c_blk(o)` the number of `o`-leaves of the block `blk`, while the first-entrance mean
`M^{{o}}(o, o)` is infinite (`firstEntranceKernel_leavesLaw`). Here the law is that of the hub with
leaves on a climb. -/
theorem tsum_blockLaw_mul_blockMult_le :
    ∑' blk : hubLeaves.Block {0} 0,
        hubLeaves.blockLaw leavesLaw.rows {0} 0 blk * (hubLeaves.blockMult {0} blk 0 : ℝ≥0∞) ≤
      ENNReal.ofReal (4 / 9) := by
  simp_rw [coe_blockMult_eq_accumulatedCharge (G := hubLeaves) {0} (Set.mem_singleton 0)]
  refine (tsum_derivMass_mul_accumulatedCharge_le_mul _ comparison_le
    extinctionVector_comparisonRows_le 0).trans ?_
  calc comparisonFactor 0 * _ ≤ comparisonFactor 0 * ENNReal.ofReal (1 / 3) :=
        mul_le_mul' le_rfl expectedCharge_comparisonRows_le
    _ = ENNReal.ofReal (4 / 9) := by
        rw [comparisonFactor, ← ENNReal.ofReal_mul (by norm_num)]
        norm_num

end HubLeavesWitness

end CountableSkeleton

end PricedGrammars
