/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Law
public import PricedGrammars.Countable.LawRates
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.Analysis.ENNRealSeries
import PricedGrammars.Classical.NonnegKernel.GlobalRateIrreducible
import PricedGrammars.Classical.NonnegKernel.Subinvariant
import PricedGrammars.Classical.NonnegKernel.TabooAction

/-!
# A witness: an infinite block mean puts the global rate above the local and block rates

Three rules `o`, `a`, `d` with `o → ε | ⟨o⟩⟨a⟩`, `a → ⟨d⟩^{2^k}` (`k ≥ 0`, countably many
productions) and `d → ε`, under the strictly positive law `Q(ε | o) = Q(⟨o⟩⟨a⟩ | o) = 1/2`,
`Q(⟨d⟩^{2^k} | a) = 2^{-(k+1)}`, `Q(ε | d) = 1`. The skeleton is productive. Rule `a` has an
infinite mean number of `d`-children (`Σ_k 2^{-(k+1)} 2^k = ∞`), so the block means at `o`
(nodes below an `o`-node reached without passing through `o` again) vanish from depth `3` on,
depth `2` carrying the infinite mean: the block growth rate at `o` is `0`. The local rate at
`o` is at most `1/2`. Every generation mean from `o` past depth `1` is infinite, so the global
rate at `o` is `∞`. Hence
`ρ_glob(o) = max(ρ_loc(o), ρ_blk(o))` (`CountableSkeleton.globalRate_eq_max`) needs its hypothesis
of finite block means.

## Main definitions

* `CountableSkeleton.InfiniteBlockMeanWitness.Rule` — the three rules.
* `CountableSkeleton.InfiniteBlockMeanWitness.skeleton` — the skeleton.
* `CountableSkeleton.InfiniteBlockMeanWitness.law` — the strictly positive law.

## Main results

* `CountableSkeleton.InfiniteBlockMeanWitness.productive_skeleton`,
  `CountableSkeleton.InfiniteBlockMeanWitness.isPositiveLaw_law` — the frame of the statement.
* `CountableSkeleton.InfiniteBlockMeanWitness.meanMatrix_a_d` — the infinite mean.
* `CountableSkeleton.InfiniteBlockMeanWitness.localRate_law_le`,
  `CountableSkeleton.InfiniteBlockMeanWitness.blockGrowthRate_law`,
  `CountableSkeleton.InfiniteBlockMeanWitness.globalRate_law` — the three rates at `o`.
* `CountableSkeleton.InfiniteBlockMeanWitness.globalRate_ne_max` — the global rate at `o` is not
  the larger of the local rate and the block growth rate.

## Modeling decisions

* The rows are written as the law's own rows; nothing is priced here (a read law).

## Scope

* Only the stated values are proved; the local rate is bounded, not computed.

## Tags

witness, countable skeleton, global rate, local rate, block growth rate, infinite mean
-/

@[expose] public section

noncomputable section

open scoped ENNReal

open PowerSeries Filter NonnegKernel

namespace PricedGrammars

namespace CountableSkeleton

namespace InfiniteBlockMeanWitness

/-- The three rules. -/
inductive Rule
  | o
  | a
  | d
  deriving DecidableEq

open Rule

/-- The three rules form a finite type. -/
instance : Fintype Rule := ⟨{o, a, d}, fun x => by cases x <;> simp⟩

/-- The productions of each rule: two at `o` (`false` is `ε`, `true` is `⟨o⟩⟨a⟩`), one per
`k : ℕ` at `a` (the references `⟨d⟩^{2^k}`), one at `d` (`ε`). -/
def Prod : Rule → Type
  | o => Bool
  | a => ℕ
  | d => Unit

/-- Each rule has countably many productions. -/
instance (R : Rule) : Countable (Prod R) := by cases R <;> (unfold Prod; infer_instance)

/-- Each rule has a production. -/
instance (R : Rule) : Nonempty (Prod R) := by cases R <;> (unfold Prod; infer_instance)

/-- The reference multisets. -/
def mult : ∀ R, Prod R → Rule →₀ ℕ
  | o, (b : Bool) => if b then Finsupp.single o 1 + Finsupp.single a 1 else 0
  | a, (k : ℕ) => Finsupp.single d (2 ^ k)
  | d, _ => 0

/-- **The skeleton** `o → ε | ⟨o⟩⟨a⟩`, `a → ⟨d⟩^{2^k}` (`k ≥ 0`), `d → ε`. -/
def skeleton : CountableSkeleton Rule where
  Production := Prod
  countable := inferInstance
  nonempty := inferInstance
  mult := mult

/-- The rows of the law. -/
def rows : ∀ R, Prod R → ℝ≥0∞
  | o, _ => 2⁻¹
  | a, (k : ℕ) => 2⁻¹ ^ (k + 1)
  | d, _ => 1

theorem tsum_rows (R : Rule) : ∑' p, rows R p = 1 := by
  cases R with
  | o =>
    change ∑' b : Bool, (2⁻¹ : ℝ≥0∞) = 1
    rw [tsum_fintype, Fintype.sum_bool, ENNReal.inv_two_add_inv_two]
  | a => exact ENNReal.tsum_inv_two_pow_add_one
  | d =>
    change ∑' _ : Unit, (1 : ℝ≥0∞) = 1
    rw [tsum_fintype, Fintype.sum_unique]

/-- **The law**: `1/2` on each production of `o`, `2^{-(k+1)}` on `⟨d⟩^{2^k}`, `1` on `d → ε`. -/
def law : skeleton.ProperLaw :=
  ⟨fun R => ⟨rows R, ENNReal.summable.hasSum_iff.mpr (tsum_rows R)⟩⟩

theorem law_rows (R : Rule) (p : skeleton.Production R) : law.rows R p = rows R p := rfl

/-- The law `InfiniteBlockMeanWitness.law` is strictly positive. -/
theorem isPositiveLaw_law : IsPositiveLaw law := fun R p => by
  change 0 < rows R p
  cases R with
  | o => simp [rows]
  | a => exact ENNReal.pow_pos (by simp) _
  | d => simp [rows]

/-- The skeleton `InfiniteBlockMeanWitness.skeleton` is productive. -/
theorem productive_skeleton : skeleton.Productive := by
  have hd : skeleton.IsProductive d := .step (show Prod d from ()) fun S h => by
    exact (h (by simp [skeleton, mult])).elim
  have ha : skeleton.IsProductive a := .step (show Prod a from (0 : ℕ)) fun S h => by
    have : S = d := by
      by_contra hS
      exact h (by simp [skeleton, mult, Ne.symm hS])
    exact this ▸ hd
  have ho : skeleton.IsProductive o := .step (show Prod o from false) fun S h => by
    exact (h (by simp [skeleton, mult])).elim
  intro R
  cases R
  · exact ho
  · exact ha
  · exact hd

theorem meanMatrix_o (S : Rule) :
    (skeleton.meanMatrix law.rows) o S = 2⁻¹ * (if S = o then 1 else 0) +
    2⁻¹ * (if S = a then 1 else 0) := by
  rw [meanMatrix_apply]
  change ∑' b : Bool, (2⁻¹ : ℝ≥0∞) * ((mult o b S : ℕ) : ℝ≥0∞) = _
  rw [tsum_fintype, Fintype.sum_bool]
  cases S <;> simp [mult]

/-- **The infinite mean**: `M_Q(a, d) = Σ_k 2^{-(k+1)} 2^k = ∞`. Here the law `Q` is
`InfiniteBlockMeanWitness.law` on `InfiniteBlockMeanWitness.skeleton`. -/
theorem meanMatrix_a_d : (skeleton.meanMatrix law.rows) a d = ⊤ := by
  rw [meanMatrix_apply]
  change ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 1) * ((mult a k d : ℕ) : ℝ≥0∞) = ⊤
  have h : ∀ k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 1) * ((mult a k d : ℕ) : ℝ≥0∞) = 2⁻¹ := fun k => by
    simp only [mult, Finsupp.single_eq_same, Nat.cast_pow, Nat.cast_ofNat]
    rw [pow_succ, mul_right_comm, ← mul_pow, ENNReal.inv_mul_cancel two_ne_zero
      ENNReal.ofNat_ne_top, one_pow, one_mul]
  rw [tsum_congr h]
  exact ENNReal.tsum_const_eq_top_of_ne_zero (by simp)

theorem meanMatrix_a_of_ne {S : Rule} (hS : S ≠ d) : (skeleton.meanMatrix law.rows) a S = 0 := by
  rw [meanMatrix_apply]
  refine ENNReal.tsum_eq_zero.2 fun (k : ℕ) => ?_
  change (2⁻¹ : ℝ≥0∞) ^ (k + 1) * ((mult a k S : ℕ) : ℝ≥0∞) = 0
  simp [mult, Ne.symm hS]

theorem meanMatrix_d (S : Rule) : (skeleton.meanMatrix law.rows) d S = 0 := by
  rw [meanMatrix_apply]
  refine ENNReal.tsum_eq_zero.2 fun p => ?_
  change (1 : ℝ≥0∞) * ((mult d p S : ℕ) : ℝ≥0∞) = 0
  simp [mult]

theorem smul_apply_o (w : Rule → ℝ≥0∞) :
    ((skeleton.meanMatrix law.rows) • w) o = 2⁻¹ * w o + 2⁻¹ * w a := by
  rw [smul_apply, tsum_fintype]
  change ∑ S ∈ Finset.univ, (skeleton.meanMatrix law.rows) o S * w S = _
  rw [show (Finset.univ : Finset Rule) = {o, a, d} from rfl]
  simp [meanMatrix_o]

theorem smul_apply_a (w : Rule → ℝ≥0∞) : ((skeleton.meanMatrix law.rows) • w) a = ⊤ * w d := by
  rw [smul_apply, tsum_fintype]
  rw [show (Finset.univ : Finset Rule) = {o, a, d} from rfl]
  simp [meanMatrix_a_d, meanMatrix_a_of_ne]

theorem smul_apply_d (w : Rule → ℝ≥0∞) : ((skeleton.meanMatrix law.rows) • w) d = 0 := by
  rw [smul_apply]
  simp [meanMatrix_d]

/-- **The local rate at `o` is at most `1/2`.** Here the law is `InfiniteBlockMeanWitness.law` on
`InfiniteBlockMeanWitness.skeleton`. -/
theorem localRate_law_le : skeleton.localRate law.rows o ≤ 2⁻¹ := by
  rw [localRate_eq]
  refine convergenceNorm_le_of_smul_le (x := fun S => if S = o then 1 else 0) (fun S => ?_)
    (by simp) (by simp)
  cases S
  · simp [smul_apply_o]
  · simp [smul_apply_a]
  · simp [smul_apply_d]

theorem taboo_smul_apply_o (w : Rule → ℝ≥0∞) :
    (taboo (skeleton.meanMatrix law.rows) {o} • w) o = 2⁻¹ * w a := by
  rw [taboo_smul_eq_smul_indicator_compl, smul_apply_o, Set.indicator_of_notMem (by simp),
    Set.indicator_of_mem (by simp)]
  simp

theorem taboo_smul_apply_a (w : Rule → ℝ≥0∞) :
    (taboo (skeleton.meanMatrix law.rows) {o} • w) a = ⊤ * w d := by
  rw [taboo_smul_eq_smul_indicator_compl, smul_apply_a, Set.indicator_of_mem (by simp)]

theorem taboo_smul_apply_d (w : Rule → ℝ≥0∞) :
    (taboo (skeleton.meanMatrix law.rows) {o} • w) d = 0 := by
  rw [taboo_smul_eq_smul_indicator_compl, smul_apply_d]

theorem coeff_tabooRowSumSeries_o {m : ℕ} (hm : 3 ≤ m) :
    coeff m (tabooRowSumSeries (skeleton.meanMatrix law.rows) o) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [coeff_tabooRowSumSeries, pow_add, mul_smul, (pow_succ_smul _ 2 _).2,
    (pow_succ_smul _ 1 _).2, pow_one, taboo_smul_apply_o, taboo_smul_apply_a, taboo_smul_apply_d,
    mul_zero, mul_zero]

/-- **The block growth rate at `o` is `0`.** Here the law is `InfiniteBlockMeanWitness.law` on
`InfiniteBlockMeanWitness.skeleton`. -/
theorem blockGrowthRate_law : skeleton.blockGrowthRate law.rows o = 0 := by
  rw [blockGrowthRate_eq, coeffGrowthRate]
  refine (limsup_congr ((eventually_ge_atTop 3).mono fun n hn => ?_)).trans (limsup_const 0)
  rw [coeff_tabooRowSumSeries_o hn]
  exact ENNReal.zero_rpow_of_pos (by have : (3 : ℝ) ≤ n := (by exact_mod_cast hn); positivity)

theorem pow_smul_one_apply_o {n : ℕ} (hn : 2 ≤ n) :
    ((skeleton.meanMatrix law.rows) ^ n • fun _ => (1 : ℝ≥0∞)) o = ⊤ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h2 : ((skeleton.meanMatrix law.rows) ^ 2 • fun _ => (1 : ℝ≥0∞)) o = ⊤ := by
    rw [(pow_succ_smul _ 1 _).2, pow_one, smul_apply_o, smul_apply_a, mul_one,
      ENNReal.mul_top (by simp)]
    simp
  have hoo : ((skeleton.meanMatrix law.rows) ^ k) o o ≠ 0 := by
    have h1 := pow_apply_self_pow_le (skeleton.meanMatrix law.rows) o 1 k
    rw [pow_one, one_mul] at h1
    have : (skeleton.meanMatrix law.rows) o o = 2⁻¹ := by rw [meanMatrix_o]; simp
    rw [this] at h1
    exact (lt_of_lt_of_le (ENNReal.pow_pos (by simp) k) h1).ne'
  have h := pow_apply_mul_le_pow_add_smul (skeleton.meanMatrix law.rows)
    (fun _ => (1 : ℝ≥0∞)) k 2 o o
  rw [h2, ENNReal.mul_top hoo] at h
  exact top_le_iff.1 h

/-- **The global rate at `o` is `∞`.** Here the law is `InfiniteBlockMeanWitness.law` on
`InfiniteBlockMeanWitness.skeleton`. -/
theorem globalRate_law : skeleton.globalRate law.rows o = ⊤ := by
  rw [globalRate_eq, rowGrowthRate]
  refine (limsup_congr ((eventually_ge_atTop 2).mono fun n hn => ?_)).trans (limsup_const ⊤)
  rw [pow_smul_one_apply_o hn]
  exact ENNReal.top_rpow_of_pos (by have : (2 : ℝ) ≤ n := (by exact_mod_cast hn); positivity)

/-- **The global rate at `o` is not the larger of the local rate and the block growth rate**: it is
`∞` (`globalRate_law`), while they are at most `1/2` (`localRate_law_le`) and `0`
(`blockGrowthRate_law`), on the productive skeleton `InfiniteBlockMeanWitness.skeleton` under the
strictly positive law `InfiniteBlockMeanWitness.law`. -/
theorem globalRate_ne_max :
    skeleton.Productive ∧ IsPositiveLaw law ∧
      skeleton.globalRate law.rows o ≠
        max (skeleton.localRate law.rows o) (skeleton.blockGrowthRate law.rows o) := by
  refine ⟨productive_skeleton, isPositiveLaw_law, ?_⟩
  rw [globalRate_law, blockGrowthRate_law, max_eq_left zero_le]
  exact (lt_of_le_of_lt localRate_law_le (by simp)).ne'

end InfiniteBlockMeanWitness

end CountableSkeleton

end PricedGrammars
