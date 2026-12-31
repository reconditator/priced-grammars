/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Irreducible
public import PricedGrammars.Classical.NonnegKernel.Rates
public import PricedGrammars.Classical.NonnegKernel.TabooSeries
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.NonnegKernel.Subinvariant
import PricedGrammars.Classical.NonnegKernel.TabooAction

/-!
# A witness: the larger of the two rates depends on the state of an irreducible kernel

On the states `o`, `a`, `s` and `d j` (`j : ℕ`) let `K o a = K a o = K o s = 1`, `K s (d j) = 1`
for every `j` (an infinite row with finite entries), `K (d j) o = 2^{-(j+1)}`, and every other entry
`0`. The kernel is irreducible. Paths from `o` that avoid `o` die after two steps, so the taboo row
sums at `o` vanish from depth `3` on and the taboo growth rate at `o` is `0`; the convergence norm
is at most `2` at every state. Paths from `a` that avoid `a` run around the cycle `o → s → d j → o`
and cross the infinite row at `s` at every third depth, so the taboo row sums at `a` are infinite at
every depth `3k + 3` and the taboo growth rate at `a` is `∞`. Hence the larger of the convergence
norm and the taboo growth rate is at most `2` at `o` and `∞` at `a`: without finite row sums the
maximum is not a class property (`NonnegKernel.IsIrreducible.rowGrowthRate_eq_max` needs its
hypothesis).

## Main definitions

* `Counterexample.TabooGrowth.State` — the states.
* `Counterexample.TabooGrowth.kernel` — the kernel.

## Main results

* `Counterexample.TabooGrowth.isIrreducible_kernel` — the kernel is irreducible.
* `Counterexample.TabooGrowth.convergenceNorm_kernel_le` — the convergence norm is at most `2`
  at every state.
* `Counterexample.TabooGrowth.coeffGrowthRate_tabooRowSumSeries_o` — the taboo growth rate at `o`
  is `0`; `Counterexample.TabooGrowth.coeffGrowthRate_tabooRowSumSeries_a` — at `a` it is `∞`.
* `Counterexample.TabooGrowth.max_ne_max` — the larger of the two rates differs between `o` and
  `a`.

## Modeling decisions

* Every entry is finite; only the row at `s` has an infinite sum.

## Scope

* Only the stated values are proved; the convergence norm is bounded, not computed.

## Tags

counterexample, witness, nonnegative kernel, irreducible, taboo kernel, growth rate
-/

@[expose] public section

noncomputable section

open scoped ENNReal

open PowerSeries Filter NonnegKernel

namespace Counterexample

namespace TabooGrowth

/-- The states: `o`, `a`, `s` and the countably many `d j`. -/
inductive State
  | o
  | a
  | s
  | d (j : ℕ)
  deriving DecidableEq

open State

/-- The witness kernel: `o → a`, `a → o`, `o → s` with entry `1`, `s → d j` with entry `1`,
`d j → o` with entry `2^{-(j+1)}`, every other entry `0`. -/
def kernel : NonnegKernel State := fun i k =>
  match i, k with
  | o, a => 1
  | a, o => 1
  | o, s => 1
  | s, d _ => 1
  | d j, o => 2⁻¹ ^ (j + 1)
  | _, _ => 0

theorem tsum_d (w : State → ℝ≥0∞) (f : ℕ → ℝ≥0∞) (hw : ∀ k, (∀ j, k ≠ d j) → w k = 0)
    (hf : ∀ j, w (d j) = f j) : ∑' k, w k = ∑' j, f j := by
  rw [← (show Function.Injective d from fun _ _ h => State.d.inj h).tsum_eq]
  · exact tsum_congr hf
  · intro k hk
    by_contra hr
    exact hk (hw k fun j hj => hr ⟨j, hj.symm⟩)

theorem smul_apply_o (w : State → ℝ≥0∞) : (kernel • w) o = w a + w s := by
  rw [smul_apply, tsum_eq_sum (s := {a, s}) fun k hk => by
    cases k <;> simp_all [kernel]]
  rw [Finset.sum_pair (by decide)]
  simp [kernel]

theorem smul_apply_a (w : State → ℝ≥0∞) : (kernel • w) a = w o := by
  rw [smul_apply, tsum_eq_single o fun k hk => by cases k <;> simp_all [kernel]]
  simp [kernel]

theorem smul_apply_s (w : State → ℝ≥0∞) : (kernel • w) s = ∑' j, w (d j) := by
  rw [smul_apply]
  exact tsum_d _ _ (fun k hk => by cases k <;> simp_all [kernel]) fun j => by simp [kernel]

theorem smul_apply_d (w : State → ℝ≥0∞) (j : ℕ) : (kernel • w) (d j) = 2⁻¹ ^ (j + 1) * w o := by
  rw [smul_apply, tsum_eq_single o fun k hk => by cases k <;> simp_all [kernel]]
  simp [kernel]

/-- **The kernel is irreducible.** -/
theorem isIrreducible_kernel : kernel.IsIrreducible := by
  have r : ∀ i k, kernel i k ≠ 0 → Relation.TransGen (fun x y => kernel x y ≠ 0) i k :=
    fun _ _ h => Relation.TransGen.single h
  have hoa : kernel o a ≠ 0 := by simp [kernel]
  have hao : kernel a o ≠ 0 := by simp [kernel]
  have hos : kernel o s ≠ 0 := by simp [kernel]
  have hsd : ∀ j, kernel s (d j) ≠ 0 := fun j => by simp [kernel]
  have hdo : ∀ j, kernel (d j) o ≠ 0 := fun j => by simp [kernel]
  have hto : ∀ i, Relation.TransGen (fun x y => kernel x y ≠ 0) i o := fun i => by
    cases i with
    | o => exact (r _ _ hoa).tail hao
    | a => exact r _ _ hao
    | s => exact (r _ _ (hsd 0)).tail (hdo 0)
    | d j => exact r _ _ (hdo j)
  have hfrom : ∀ k, Relation.TransGen (fun x y => kernel x y ≠ 0) o k := fun k => by
    cases k with
    | o => exact (r _ _ hoa).tail hao
    | a => exact r _ _ hoa
    | s => exact r _ _ hos
    | d j => exact (r _ _ hos).tail (hsd j)
  exact fun i k => (hto i).trans (hfrom k)

/-- **The convergence norm is at most `2` at every state.** -/
theorem convergenceNorm_kernel_le (i : State) : convergenceNorm kernel i ≤ 2 := by
  let x : State → ℝ≥0∞ := fun k => match k with
    | d j => 2⁻¹ ^ (j + 1)
    | _ => 1
  have hx0 : x i ≠ 0 := by cases i <;> simp [x]
  have hxt : x i ≠ ⊤ := by
    cases i <;> simp [x, ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 two_ne_zero)]
  refine convergenceNorm_le_of_smul_le (fun k => ?_) hx0 hxt
  simp only [Pi.smul_apply, smul_eq_mul]
  cases k with
  | o => rw [smul_apply_o]; norm_num [x]
  | a => rw [smul_apply_a]; simp [x]
  | s =>
    rw [smul_apply_s]
    have hh : ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ (j + 1) = 1 := by
      simp_rw [pow_succ]
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
        ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
    simp only [x, hh, mul_one]
    norm_num
  | d j =>
    rw [smul_apply_d]
    simp only [x, mul_one]
    exact le_mul_of_one_le_left zero_le (by norm_num)

theorem taboo_o_smul_apply_a (w : State → ℝ≥0∞) : (taboo kernel {o} • w) a = 0 := by
  rw [taboo_smul_eq_smul_indicator_compl, smul_apply_a, Set.indicator_of_notMem (by simp)]

theorem taboo_o_smul_apply_d (w : State → ℝ≥0∞) (j : ℕ) : (taboo kernel {o} • w) (d j) = 0 := by
  rw [taboo_smul_eq_smul_indicator_compl, smul_apply_d, Set.indicator_of_notMem (by simp), mul_zero]

theorem taboo_o_pow_smul_apply_o (w : State → ℝ≥0∞) : (taboo kernel {o} ^ 3 • w) o = 0 := by
  rw [(pow_succ_smul _ 2 w).2, (pow_succ_smul _ 1 w).2, pow_one,
    taboo_smul_eq_smul_indicator_compl _ _ (_ • _),
    smul_apply_o, Set.indicator_of_mem (by simp), Set.indicator_of_mem (by simp),
    taboo_o_smul_apply_a, zero_add, taboo_smul_eq_smul_indicator_compl _ _ (_ • w), smul_apply_s]
  refine ENNReal.tsum_eq_zero.2 fun j => ?_
  rw [Set.indicator_of_mem (by simp), taboo_o_smul_apply_d]

theorem coeff_tabooRowSumSeries_o {m : ℕ} (hm : 3 ≤ m) :
    coeff m (tabooRowSumSeries kernel o) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [coeff_tabooRowSumSeries, pow_add, mul_smul, taboo_o_pow_smul_apply_o]

/-- **The taboo growth rate at `o` is `0`.** -/
theorem coeffGrowthRate_tabooRowSumSeries_o : coeffGrowthRate (tabooRowSumSeries kernel o) = 0 := by
  rw [coeffGrowthRate]
  refine (limsup_congr ((eventually_ge_atTop 3).mono fun n hn => ?_)).trans (limsup_const 0)
  rw [coeff_tabooRowSumSeries_o hn]
  exact ENNReal.zero_rpow_of_pos (by have : (3 : ℝ) ≤ n := (by exact_mod_cast hn); positivity)

theorem taboo_a_smul_apply_a (w : State → ℝ≥0∞) : (taboo kernel {a} • w) a = w o := by
  rw [taboo_smul_eq_smul_indicator_compl, smul_apply_a, Set.indicator_of_mem (by simp)]

theorem taboo_a_smul_apply_o (w : State → ℝ≥0∞) : (taboo kernel {a} • w) o = w s := by
  rw [taboo_smul_eq_smul_indicator_compl, smul_apply_o, Set.indicator_of_notMem (by simp),
    Set.indicator_of_mem (by simp),
    zero_add]

theorem taboo_a_smul_apply_s (w : State → ℝ≥0∞) : (taboo kernel {a} • w) s = ∑' j, w (d j) := by
  rw [taboo_smul_eq_smul_indicator_compl, smul_apply_s]
  exact tsum_congr fun j => Set.indicator_of_mem (by simp) _

theorem taboo_a_smul_apply_d (w : State → ℝ≥0∞) (j : ℕ) :
    (taboo kernel {a} • w) (d j) = 2⁻¹ ^ (j + 1) * w o := by
  rw [taboo_smul_eq_smul_indicator_compl, smul_apply_d, Set.indicator_of_mem (by simp)]

theorem taboo_a_pow_three_smul_apply_s (w : State → ℝ≥0∞) :
    (taboo kernel {a} ^ 3 • w) s = w s := by
  rw [(pow_succ_smul _ 2 w).2, (pow_succ_smul _ 1 w).2, pow_one, taboo_a_smul_apply_s]
  simp_rw [taboo_a_smul_apply_d, taboo_a_smul_apply_o]
  have hh : ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ (j + 1) = 1 := by
    simp_rw [pow_succ]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
  rw [ENNReal.tsum_mul_right, hh, one_mul]

theorem taboo_a_pow_smul_one_apply_s (k : ℕ) :
    (taboo kernel {a} ^ (3 * k + 1) • fun _ => (1 : ℝ≥0∞)) s = ⊤ := by
  induction k with
  | zero =>
    rw [mul_zero, zero_add, pow_one, taboo_a_smul_apply_s]
    exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
  | succ k ih =>
    rw [show 3 * (k + 1) + 1 = 3 + (3 * k + 1) by ring, pow_add, mul_smul,
      taboo_a_pow_three_smul_apply_s, ih]

theorem coeff_tabooRowSumSeries_a (k : ℕ) :
    coeff (3 * k + 3) (tabooRowSumSeries kernel a) = ⊤ := by
  rw [coeff_tabooRowSumSeries, show 3 * k + 3 = (3 * k + 1) + 1 + 1 by ring,
    (pow_succ_smul _ _ _).2, taboo_a_smul_apply_a, (pow_succ_smul _ _ _).2, taboo_a_smul_apply_o,
    taboo_a_pow_smul_one_apply_s]

/-- **The taboo growth rate at `a` is `∞`.** -/
theorem coeffGrowthRate_tabooRowSumSeries_a :
    coeffGrowthRate (tabooRowSumSeries kernel a) = ⊤ := by
  refine top_le_iff.1 (le_limsup_of_frequently_le ?_ (by isBoundedDefault))
  refine frequently_atTop.2 fun N => ⟨3 * N + 3, by omega, ?_⟩
  rw [coeff_tabooRowSumSeries_a]
  exact (ENNReal.top_rpow_of_pos (by positivity)).ge

/-- **The larger of the convergence norm and the taboo growth rate differs between two states of
an irreducible kernel**: it is at most `2` at `o` and `∞` at `a`. -/
theorem max_ne_max :
    kernel.IsIrreducible ∧
      max (convergenceNorm kernel o) (coeffGrowthRate (tabooRowSumSeries kernel o)) ≤ 2 ∧
      max (convergenceNorm kernel a) (coeffGrowthRate (tabooRowSumSeries kernel a)) = ⊤ := by
  refine ⟨isIrreducible_kernel, ?_, ?_⟩
  · rw [coeffGrowthRate_tabooRowSumSeries_o]
    exact max_le (convergenceNorm_kernel_le o) zero_le
  · rw [coeffGrowthRate_tabooRowSumSeries_a]
    exact max_eq_right le_top

end TabooGrowth

end Counterexample
