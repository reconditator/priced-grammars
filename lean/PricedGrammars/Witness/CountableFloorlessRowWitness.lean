/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Analysis.ENNRealSeries -- shake: keep (name)
public import PricedGrammars.Countable.CountSystem
public import PricedGrammars.Countable.Visitation
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Analysis.ENNRealScheffe
import PricedGrammars.Countable.Finishing

/-!
# Witness: without a charge floor the visits per draw must converge

At a positive charge whose expected value at the start is finite, and for counts of finite support
that conserve flow, are anchored at the start and converge per draw, the solved charges of the
counts converge to the expected charge of the limit law exactly when the charge per draw does
(`CountableSkeleton.tendsto_countSystemSolution_iff_tendsto_charge`).
At a visited rule the equivalence asks for a floor of the charge or for the convergence of the
visits per draw. Here is a law and counts with neither: the charge per draw converges to the law's
expected charge, and the solution at that rule converges to another value.

## Main definitions

* `CountableSkeleton.FloorlessRowWitness.skeleton`, `CountableSkeleton.FloorlessRowWitness.charge` —
  two rules with infinitely many productions each, and a positive charge with infimum zero at the
  second.
* `CountableSkeleton.FloorlessRowWitness.counts` — counts that move a vanishing mass of the start's
  row to one production with `2^n` references.

## Main results

* `CountableSkeleton.FloorlessRowWitness.counts_readings` — the charge per draw converges to the
  law's `5/3`, the visits per draw of the other rule tend to `3` in place of the law's `2`, and the
  solution there tends to `2/9` in place of `1/3`.

## Modeling decisions

* The counts are a sequence of count vectors for one draw (root mass one at the start), so the
  counts per draw are the counts themselves; their values are in `[0, ∞]`, finite at every
  production, and they are not drawn.

## Scope

* One skeleton, one law, one charge and one family of counts.

## Tags

witness, count system, plug-in estimate, charge per draw, charge floor, visits
-/

@[expose] public section

noncomputable section

open Filter Finset
open scoped ENNReal NNReal Topology

namespace PricedGrammars

namespace CountableSkeleton

namespace FloorlessRowWitness

/-- **The skeleton** with two rules, each with a production for every `k ∈ ℕ`: at the start
(`false`) the production `k` references the other rule (`true`) `k + 1` times, and the productions
of the other rule reference nothing. -/
abbrev skeleton : CountableSkeleton Bool where
  Production _ := ℕ
  countable _ := inferInstanceAs (Countable ℕ)
  nonempty _ := inferInstanceAs (Nonempty ℕ)
  mult R k := if R then 0 else Finsupp.single true (k + 1)

/-- **The charge**: one at the start, `2^{-(j+1)}` at the production `j` of the other rule, positive
everywhere and with infimum zero at that rule. -/
def charge : ∀ R, skeleton.Production R → ℝ≥0 := fun R (j : ℕ) => if R then 2⁻¹ ^ (j + 1) else 1

/-- **The law** `2^{-(k+1)}` at both rules. -/
def law : skeleton.ProperLaw where
  productionLaw _ := ⟨fun k : ℕ => 2⁻¹ ^ (k + 1),
    ENNReal.summable.hasSum_iff.2 ENNReal.tsum_inv_two_pow_add_one⟩

theorem law_rows (R : Bool) (k : ℕ) : law.rows R k = 2⁻¹ ^ (k + 1) := rfl

/-- `n·2^{-n} ≤ 1`. -/
theorem natCast_mul_inv_two_pow_le (n : ℕ) : (n : ℝ≥0∞) * 2⁻¹ ^ n ≤ 1 := by
  rw [← ENNReal.inv_pow, ← div_eq_mul_inv]
  refine ENNReal.div_le_of_le_mul ?_
  rw [one_mul]
  exact_mod_cast Nat.lt_two_pow_self.le

/-- `(n + 2)·2^{-n} → 0`. -/
theorem tendsto_add_two_mul_inv_two_pow :
    Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 2) * 2⁻¹ ^ n) atTop (𝓝 0) := by
  have h1 := tendsto_self_mul_const_pow_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)
  have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num)
    (by norm_num)).const_mul 2
  have h := ENNReal.tendsto_ofReal (h1.add h2)
  rw [mul_zero, add_zero, ENNReal.ofReal_zero] at h
  refine h.congr fun n => ?_
  rw [← add_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity)
    (by norm_num), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]

/-- `Σ_{k<n} (k+1)·2^{-(k+1)} + (n+2)·2^{-n} = 2`. -/
theorem sum_succ_mul_inv_two_pow (n : ℕ) :
    ∑ k ∈ range n, (2⁻¹ : ℝ≥0∞) ^ (k + 1) * (k + 1 : ℕ) + ((n : ℝ≥0∞) + 2) * 2⁻¹ ^ n = 2 := by
  have h2 : (2⁻¹ : ℝ≥0∞) * 2 = 1 := ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, add_assoc]
    refine Eq.trans (congrArg _ ?_) ih
    calc (2⁻¹ : ℝ≥0∞) ^ (n + 1) * (n + 1 : ℕ) + (((n + 1 : ℕ) : ℝ≥0∞) + 2) * 2⁻¹ ^ (n + 1)
        = ((n : ℝ≥0∞) + 2) * 2⁻¹ ^ n * (2⁻¹ * 2) := by push_cast; ring
      _ = _ := by rw [h2, mul_one]

/-- `Σ_k 2^{-(k+1)}·(k+1) = 2`: the start's mean number of references. -/
theorem tsum_inv_two_pow_mul_succ : ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 1) * (k + 1 : ℕ) = 2 := by
  refine tendsto_nhds_unique (ENNReal.tendsto_nat_tsum _)
    (ENNReal.tendsto_of_le_add_of_le_add tendsto_add_two_mul_inv_two_pow (fun n => ?_)
      fun n => (sum_succ_mul_inv_two_pow n).ge)
  exact (le_self_add.trans (sum_succ_mul_inv_two_pow n).le).trans le_self_add

theorem meanMatrix_apply_true (Q : ∀ R, skeleton.Production R → ℝ≥0∞) :
    skeleton.meanMatrix Q false true = ∑' k : ℕ, Q false k * (k + 1 : ℕ) := by
  rw [meanMatrix_apply]
  refine tsum_congr fun k : ℕ => ?_
  simp

theorem meanMatrix_true (Q : ∀ R, skeleton.Production R → ℝ≥0∞) (S : Bool) :
    skeleton.meanMatrix Q true S = 0 := by
  rw [meanMatrix_apply]
  exact ENNReal.tsum_eq_zero.2 fun k => by simp

theorem meanMatrix_false (Q : ∀ R, skeleton.Production R → ℝ≥0∞) (R : Bool) :
    skeleton.meanMatrix Q R false = 0 := by
  rw [meanMatrix_apply]
  exact ENNReal.tsum_eq_zero.2 fun k => by cases R <;> simp

/-- The visits of the law: one at the start, two at the other rule. -/
theorem treeLawVisitation_law (R : Bool) :
    skeleton.treeLawVisitation law.rows false R = if R then 2 else 1 := by
  have h0 : skeleton.treeLawVisitation law.rows false false = 1 := by
    rw [treeLawVisitation_eq_single_add, Pi.add_apply, Pi.single_eq_same, NonnegKernel.smul_apply]
    simp [NonnegKernel.transpose_apply, meanMatrix_false]
  cases R with
  | false => simpa using h0
  | true =>
    rw [treeLawVisitation_eq_single_add, Pi.add_apply, Pi.single_eq_of_ne (by decide),
      NonnegKernel.smul_apply, tsum_bool, h0]
    simp only [NonnegKernel.transpose_apply, meanMatrix_true, meanMatrix_apply_true, zero_mul,
      add_zero, zero_add, mul_one, if_true]
    exact tsum_inv_two_pow_mul_succ

/-- `Σ_j 2^{-(j+1)}·2^{-(j+1)} = 1/3`. -/
theorem tsum_inv_two_pow_mul_self :
    ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ (j + 1) * 2⁻¹ ^ (j + 1) = 3⁻¹ := by
  simp_rw [← mul_pow]
  rw [ENNReal.tsum_geometric_add_one]
  have h4 : (2⁻¹ : ℝ≥0∞) * 2⁻¹ = 4⁻¹ := by
    rw [← ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
    norm_num
  rw [h4, show (1 : ℝ≥0∞) - 4⁻¹ = 3 * 4⁻¹ by
    refine ENNReal.sub_eq_of_eq_add (by simp) ?_
    rw [← add_one_mul, show (3 : ℝ≥0∞) + 1 = 4 by norm_num]
    exact (ENNReal.mul_inv_cancel (by norm_num) (by norm_num)).symm,
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), inv_inv, mul_left_comm,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]

theorem charge_true (j : ℕ) : ((charge true j : ℝ≥0) : ℝ≥0∞) = 2⁻¹ ^ (j + 1) := by
  change (((2⁻¹ : ℝ≥0) ^ (j + 1) : ℝ≥0) : ℝ≥0∞) = _
  rw [ENNReal.coe_pow, ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat]

/-- A production charge at the other rule is the charge. -/
theorem prodCharge_true (x : Bool → ℝ≥0∞) (j : ℕ) :
    skeleton.prodCharge charge (R := true) x j = 2⁻¹ ^ (j + 1) := by
  rw [← charge_true]
  simp [prodCharge]

/-- **The law's expected charge** is `1/3` at the rule without a charge floor. -/
theorem expectedCharge_law_true : skeleton.expectedCharge charge law.rows true = 3⁻¹ := by
  rw [expectedCharge_eq_tsum_rows_mul_prodCharge]
  refine Eq.trans (tsum_congr fun k : ℕ => ?_) tsum_inv_two_pow_mul_self
  rw [prodCharge_true, law_rows]

/-- **The law's expected charge** at the start is `1 + 2·(1/3)`. -/
theorem expectedCharge_law_false :
    skeleton.expectedCharge charge law.rows false = 1 + 2 * 3⁻¹ := by
  rw [expectedCharge_eq, Pi.add_apply, NonnegKernel.smul_apply, tsum_bool, meanMatrix_false,
    zero_mul, zero_add, meanMatrix_apply_true, expectedCharge_law_true]
  congr 1
  · rw [chargePerNode_apply]
    refine Eq.trans (tsum_congr fun k => ?_) (law.tsum_rows false)
    simp [charge]
  · congr 1
    exact tsum_inv_two_pow_mul_succ

/-- **The counts** for one draw from the start: at the start the first `n` productions of the law
and the remaining `2^{-n}` at the production with `2^n` references; at the other rule twice the
first `n` productions of the law and the remaining `1 - n·2^{-n}` at the production `n`. -/
def counts (n : ℕ) : ∀ R, skeleton.Production R → ℝ≥0∞ := fun R (k : ℕ) =>
  if R then (if k < n then 2⁻¹ ^ k else if k = n then 1 - n * 2⁻¹ ^ n else 0)
  else (if k < n then 2⁻¹ ^ (k + 1) else if k = 2 ^ n - 1 then 2⁻¹ ^ n else 0)

theorem counts_true (n k : ℕ) : counts n true k =
    if k < n then (2⁻¹ : ℝ≥0∞) ^ k else if k = n then 1 - n * 2⁻¹ ^ n else 0 := rfl

theorem counts_false (n k : ℕ) : counts n false k =
    if k < n then (2⁻¹ : ℝ≥0∞) ^ (k + 1) else if k = 2 ^ n - 1 then 2⁻¹ ^ n else 0 := rfl

/-- A series over the counts of the other rule. -/
theorem tsum_counts_true_mul (n : ℕ) (f : ℕ → ℝ≥0∞) : ∑' k : ℕ, counts n true k * f k =
    ∑ k ∈ range n, 2⁻¹ ^ k * f k + (1 - n * 2⁻¹ ^ n) * f n := by
  rw [tsum_eq_sum (s := range (n + 1)) fun k hk => by
    rw [mem_range] at hk
    rw [counts_true, if_neg (by omega), if_neg (by omega), zero_mul], sum_range_succ]
  congr 1
  · exact sum_congr rfl fun k hk => by rw [counts_true, if_pos (mem_range.1 hk)]
  · rw [counts_true, if_neg (lt_irrefl n), if_pos rfl]

/-- A series over the counts of the start. -/
theorem tsum_counts_false_mul (n : ℕ) (f : ℕ → ℝ≥0∞) : ∑' k : ℕ, counts n false k * f k =
    ∑ k ∈ range n, 2⁻¹ ^ (k + 1) * f k + 2⁻¹ ^ n * f (2 ^ n - 1) := by
  have hn : n < 2 ^ n := Nat.lt_two_pow_self
  rw [tsum_eq_sum (s := insert (2 ^ n - 1) (range n)) fun k hk => by
    rw [Finset.mem_insert, mem_range, not_or] at hk
    rw [counts_false, if_neg hk.2, if_neg hk.1, zero_mul],
    sum_insert (by rw [mem_range]; omega), add_comm]
  congr 1
  · exact sum_congr rfl fun k hk => by rw [counts_false, if_pos (mem_range.1 hk)]
  · rw [counts_false, if_neg (by omega), if_pos rfl]

/-- `Σ_{k<n} 2^{-k} + 2·2^{-n} = 2`. -/
theorem sum_inv_two_pow (n : ℕ) : ∑ k ∈ range n, (2⁻¹ : ℝ≥0∞) ^ k + 2 * 2⁻¹ ^ n = 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, add_assoc]
    refine Eq.trans (congrArg _ ?_) ih
    rw [pow_succ', ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul,
      two_mul]

/-- The rule mass of the other rule: `3 - (n + 2)·2^{-n}`. Here the counts are `counts n`, on the
two-rule skeleton. -/
theorem ruleMass_counts_true_add (n : ℕ) :
    skeleton.ruleMass (counts n) true + ((n : ℝ≥0∞) + 2) * 2⁻¹ ^ n = 3 := by
  have h := tsum_counts_true_mul n 1
  simp only [Pi.one_apply, mul_one] at h
  rw [ruleMass_apply]
  change ∑' k : ℕ, counts n true k + _ = 3
  rw [h]
  calc ∑ k ∈ range n, (2⁻¹ : ℝ≥0∞) ^ k + (1 - n * 2⁻¹ ^ n) + ((n : ℝ≥0∞) + 2) * 2⁻¹ ^ n
      = (∑ k ∈ range n, (2⁻¹ : ℝ≥0∞) ^ k + 2 * 2⁻¹ ^ n) +
          ((1 - n * 2⁻¹ ^ n) + n * 2⁻¹ ^ n) := by ring
    _ = 3 := by
        rw [sum_inv_two_pow, tsub_add_cancel_of_le (natCast_mul_inv_two_pow_le n)]
        norm_num

/-- The rule mass of the start is one. Here the counts are `counts n`, on the two-rule skeleton. -/
theorem ruleMass_counts_false (n : ℕ) : skeleton.ruleMass (counts n) false = 1 := by
  have h := tsum_counts_false_mul n 1
  simp only [Pi.one_apply, mul_one] at h
  rw [ruleMass_apply]
  change ∑' k : ℕ, counts n false k = 1
  rw [h]
  have h2 : (2⁻¹ : ℝ≥0∞) * 2 = 1 := ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
  calc ∑ k ∈ range n, (2⁻¹ : ℝ≥0∞) ^ (k + 1) + 2⁻¹ ^ n
      = 2⁻¹ * (∑ k ∈ range n, 2⁻¹ ^ k + 2 * 2⁻¹ ^ n) := by
        rw [mul_add, mul_sum, ← mul_assoc, h2, one_mul]
        simp_rw [pow_succ']
    _ = 1 := by rw [sum_inv_two_pow, h2]

theorem add_two_mul_inv_two_pow_ne_top (n : ℕ) : ((n : ℝ≥0∞) + 2) * 2⁻¹ ^ n ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top n, ENNReal.ofNat_ne_top⟩)
    (ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 two_ne_zero))

/-- **The counts conserve flow** with root mass one at the start only. -/
theorem conservesFlow_counts (n : ℕ) :
    skeleton.ConservesFlow (counts n) (Pi.single false 1) := by
  intro R
  rw [countInflow, tsum_bool, meanMatrix_true, add_zero]
  cases R with
  | false => rw [meanMatrix_false, add_zero, Pi.single_eq_same, ruleMass_counts_false]
  | true =>
    rw [Pi.single_eq_of_ne (by decide), zero_add, meanMatrix_apply_true]
    refine (ENNReal.add_left_inj (add_two_mul_inv_two_pow_ne_top n)).1 ?_
    rw [ruleMass_counts_true_add, tsum_counts_false_mul n fun k => (k + 1 : ℕ),
      Nat.sub_add_cancel Nat.one_le_two_pow, add_right_comm, sum_succ_mul_inv_two_pow,
      Nat.cast_pow, Nat.cast_ofNat, ← ENNReal.inv_pow, ENNReal.inv_mul_cancel
        (pow_ne_zero _ two_ne_zero) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)]
    norm_num

/-- **The counts are anchored** at the start. -/
theorem isAnchored_counts (n : ℕ) : skeleton.IsAnchored (counts n) (Pi.single false 1) := by
  intro R _
  refine ⟨false, by simp, ?_⟩
  cases R with
  | false => exact Relation.ReflTransGen.refl
  | true =>
    refine Relation.ReflTransGen.single ⟨(2 ^ n - 1 : ℕ), ?_, by simp⟩
    have hn : n < 2 ^ n := Nat.lt_two_pow_self
    rw [counts_false, if_neg (by omega), if_pos rfl]
    exact pow_ne_zero _ (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top)

/-- The counts have finite support. -/
theorem finite_support_counts (n : ℕ) :
    {x : Σ R, skeleton.Production R | counts n x.1 x.2 ≠ 0}.Finite := by
  refine (((univ : Finset Bool).sigma fun _ => range (2 ^ n + 1)).finite_toSet).subset ?_
  rintro ⟨R, k⟩ h
  have hn : n < 2 ^ n := Nat.lt_two_pow_self
  simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_univ, true_and]
  refine mem_range.2 ?_
  by_contra hk
  refine h ?_
  change ℕ at k
  cases R with
  | false => exact (counts_false n k).trans (by rw [if_neg (by omega), if_neg (by omega)])
  | true => exact (counts_true n k).trans (by rw [if_neg (by omega), if_neg (by omega)])

theorem counts_ne_top (n : ℕ) (R : Bool) (k : skeleton.Production R) : counts n R k ≠ ⊤ := by
  have hp : ∀ m : ℕ, (2⁻¹ : ℝ≥0∞) ^ m ≠ ⊤ := fun m =>
    ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 two_ne_zero)
  simp only [counts]
  split_ifs <;> first | exact hp _ | exact ENNReal.zero_ne_top |
    exact ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self

/-- **The counts converge at every production** to the law's expected uses. -/
theorem tendsto_counts (R : Bool) (k : skeleton.Production R) :
    Tendsto (fun n => counts n R k) atTop
      (𝓝 (skeleton.treeLawExpectedUses law.rows false R k)) := by
  change ℕ at k
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop k] with n hn
  rw [treeLawExpectedUses_apply, treeLawVisitation_law]
  cases R with
  | false =>
    refine Eq.trans ?_ (counts_false n k).symm
    rw [if_pos hn, if_neg (by decide), one_mul]
    rfl
  | true =>
    refine Eq.trans ?_ (counts_true n k).symm
    rw [if_pos hn, if_pos rfl]
    change 2 * (2⁻¹ : ℝ≥0∞) ^ (k + 1) = 2⁻¹ ^ k
    rw [pow_succ', ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

/-- **The visits of the other rule tend to three**, not to the law's two (`treeLawVisitation_law`).
Here the counts are `counts n` and the law is `law`, on the two-rule skeleton.
-/
theorem tendsto_ruleMass_counts_true :
    Tendsto (fun n => skeleton.ruleMass (counts n) true) atTop (𝓝 3) :=
  ENNReal.tendsto_of_le_add_of_le_add tendsto_add_two_mul_inv_two_pow
    (fun n => (le_self_add.trans (ruleMass_counts_true_add n).le).trans le_self_add)
    fun n => (ruleMass_counts_true_add n).ge

/-- **The charge used at the other rule tends to `2/3`**, the law's: two visits
(`treeLawVisitation_law`) at `1/3` each (`expectedCharge_law_true`). Here the charge is `charge`,
the counts are `counts n` and the law is `law`, on the two-rule skeleton. -/
theorem tendsto_charge_counts_true :
    Tendsto (fun n => ∑' k : ℕ, counts n true k * 2⁻¹ ^ (k + 1)) atTop (𝓝 (2 * 3⁻¹)) := by
  have h1 : Tendsto (fun n : ℕ => ∑ k ∈ range n, (2⁻¹ : ℝ≥0∞) ^ k * 2⁻¹ ^ (k + 1)) atTop
      (𝓝 (2 * 3⁻¹)) := by
    have h := ENNReal.tendsto_nat_tsum fun k : ℕ => (2⁻¹ : ℝ≥0∞) ^ k * 2⁻¹ ^ (k + 1)
    have he : ∀ k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k * 2⁻¹ ^ (k + 1) =
        2 * (2⁻¹ ^ (k + 1) * 2⁻¹ ^ (k + 1)) := fun k => by
      rw [← mul_assoc]
      congr 1
      rw [pow_succ', ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    rwa [tsum_congr he, ENNReal.tsum_mul_left, tsum_inv_two_pow_mul_self] at h
  have h2 : Tendsto (fun n : ℕ => (1 - (n : ℝ≥0∞) * 2⁻¹ ^ n) * 2⁻¹ ^ (n + 1)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (2⁻¹ : ℝ≥0∞) < 1)).comp
        (tendsto_add_atTop_nat 1)) (fun _ => zero_le) fun n => ?_
    exact mul_le_of_le_one_left zero_le tsub_le_self
  have h := h1.add h2
  rw [add_zero] at h
  exact h.congr fun n => (tsum_counts_true_mul n fun k => 2⁻¹ ^ (k + 1)).symm

/-- **The solution of the count system at the other rule tends to `2/9`**, not to the law's `1/3`
(`expectedCharge_law_true`). Here the charge is `charge`, the counts are `counts n` and the law is
`law`, on the two-rule skeleton. -/
theorem tendsto_countSystemSolution_counts_true :
    Tendsto (fun n => skeleton.countSystemSolution charge (counts n) true) atTop
      (𝓝 (2 * 3⁻¹ / 3)) := by
  refine (ENNReal.Tendsto.div tendsto_charge_counts_true (Or.inr (by norm_num))
    tendsto_ruleMass_counts_true (Or.inl (by norm_num))).congr' ?_
  filter_upwards [tendsto_ruleMass_counts_true.eventually_ne (by norm_num : (3 : ℝ≥0∞) ≠ 0),
    tendsto_ruleMass_counts_true.eventually_ne (by norm_num : (3 : ℝ≥0∞) ≠ ⊤)] with n h0 ht
  have h := isCountSystemSolution_countSystemSolution charge (counts n) true h0 ht
  have h' : ∑' k, counts n true k * skeleton.prodCharge charge
      (skeleton.countSystemSolution charge (counts n)) k =
      ∑' k : ℕ, counts n true k * 2⁻¹ ^ (k + 1) :=
    tsum_congr fun k : ℕ => by rw [prodCharge_true]
  rw [← h', ← h, mul_comm, ENNReal.mul_div_cancel_right h0 ht]

/-- **The charge per draw tends to the law's expected charge** `5/3` at the start
(`expectedCharge_law_false`). Here the charge is `charge`, the counts are `counts n` and the law is
`law`, on the two-rule skeleton. -/
theorem tendsto_charge_counts :
    Tendsto (fun n => ∑' R, ∑' k, counts n R k * (charge R k : ℝ≥0∞)) atTop
      (𝓝 (skeleton.expectedCharge charge law.rows false)) := by
  rw [expectedCharge_law_false]
  refine ((tendsto_const_nhds (x := (1 : ℝ≥0∞))).add tendsto_charge_counts_true).congr fun n => ?_
  rw [tsum_bool]
  congr 1
  · rw [← ruleMass_counts_false n, ruleMass_apply]
    simp [charge]
  · exact tsum_congr fun k : ℕ => by rw [charge_true]

/-- **The equivalence needs a charge floor at the rule or the convergence of its visits**: at a
charge and a law positive on every production, anchored counts of finite support, conserving flow
with root mass one at the start only, converge at every production to the law's expected uses, and
their charge per draw converges to the law's finite expected charge at the start; the visits of the
other rule tend to `3` where the law's are `2`, and the solution there tends to `(2/3)/3` where the
law's expected charge is `1/3`. -/
theorem counts_readings :
    skeleton.IsPositiveCharge charge ∧ (∀ R k, law.rows R k ≠ 0) ∧
    (∀ n, skeleton.ConservesFlow (counts n) (Pi.single false 1) ∧
      skeleton.IsAnchored (counts n) (Pi.single false 1) ∧
      {x : Σ R, skeleton.Production R | counts n x.1 x.2 ≠ 0}.Finite ∧
      ∀ R k, counts n R k ≠ ⊤) ∧
    (∀ R k, Tendsto (fun n => counts n R k) atTop
      (𝓝 (skeleton.treeLawExpectedUses law.rows false R k))) ∧
    (skeleton.expectedCharge charge law.rows false ≠ ⊤ ∧
      Tendsto (fun n => ∑' R, ∑' k, counts n R k * (charge R k : ℝ≥0∞)) atTop
        (𝓝 (skeleton.expectedCharge charge law.rows false))) ∧
    (skeleton.treeLawVisitation law.rows false true = 2 ∧
      Tendsto (fun n => skeleton.ruleMass (counts n) true) atTop (𝓝 3)) ∧
    skeleton.expectedCharge charge law.rows true = 3⁻¹ ∧
    Tendsto (fun n => skeleton.countSystemSolution charge (counts n) true) atTop
      (𝓝 (2 * 3⁻¹ / 3)) ∧
    (2 * 3⁻¹ / 3 : ℝ≥0∞) ≠ 3⁻¹ := by
  refine ⟨fun R k => ?_, fun R k => ?_, fun n => ⟨conservesFlow_counts n, isAnchored_counts n,
    finite_support_counts n, counts_ne_top n⟩, tendsto_counts, ⟨?_, tendsto_charge_counts⟩,
    ⟨treeLawVisitation_law true, tendsto_ruleMass_counts_true⟩, expectedCharge_law_true,
    tendsto_countSystemSolution_counts_true, ?_⟩
  · simp only [charge]
    split_ifs <;> positivity
  · exact pow_ne_zero _ (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top)
  · rw [expectedCharge_law_false]
    finiteness
  · intro h
    have h3 := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_inv] at h3
    norm_num at h3

end FloorlessRowWitness

end CountableSkeleton

end PricedGrammars
