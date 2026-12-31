/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.GlobalRate
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.NonnegKernel.GlobalRateIrreducible

/-!
# A witness: the row growth rate above both factors of the last-visit factorization

On three states `0, 1, 2` let `K 0 0 = 1`, `K 0 1 = 1`, `K 1 2 = ∞` and every other entry `0`.
The taboo row sums at `0` are `1, 1, ∞, 0, 0, …`, so the taboo growth rate at `0` is `0`; the
return masses `(K ^ n) 0 0` are all `1`, so the convergence norm at `0` is `1`; yet every row sum
`(K ^ n • 1) 0` with `n ≥ 2` is `∞`, so the row growth rate at `0` is `∞`. The identity
"row growth rate = the larger of the convergence norm and the taboo growth rate"
(`NonnegKernel.rowGrowthRate_eq_max`) therefore needs its hypothesis of finite taboo row
sums.

## Main definitions

* `Counterexample.LastVisitFactorization.kernel` — the kernel on `Fin 3`.

## Main results

* `Counterexample.LastVisitFactorization.convergenceNorm_kernel` — the convergence norm at `0`
  is `1`.
* `Counterexample.LastVisitFactorization.coeffGrowthRate_tabooRowSumSeries` — the taboo growth
  rate at `0` is `0`.
* `Counterexample.LastVisitFactorization.rowGrowthRate_kernel` — the row growth rate at `0` is
  `∞`.
* `Counterexample.LastVisitFactorization.rowGrowthRate_ne_max` — the row growth rate at `0` is
  not the larger of the two rates.

## Modeling decisions

* One infinite entry carries the failure.

## Scope

* Only the stated values are proved; the other states are not examined.

## Tags

counterexample, witness, nonnegative kernel, growth rate, taboo kernel
-/

@[expose] public section

noncomputable section

open scoped ENNReal

open PowerSeries Filter NonnegKernel

namespace Counterexample

namespace LastVisitFactorization

/-- The witness kernel on `Fin 3`: `K 0 0 = 1`, `K 0 1 = 1`, `K 1 2 = ∞`, every other entry `0`. -/
def kernel : NonnegKernel (Fin 3) := fun i j =>
  if i = 0 ∧ j = 0 then 1 else if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 2 then ⊤ else 0

theorem pow_kernel_apply_zero (n : ℕ) : (kernel ^ n) 0 0 = 1 := by
  induction n with
  | zero => exact one_apply_self 0
  | succ n ih =>
    rw [pow_succ, mul_apply, tsum_fintype, Fin.sum_univ_three]
    simp [kernel, ih]

/-- **The convergence norm of the witness kernel at `0` is `1`.** -/
theorem convergenceNorm_kernel : convergenceNorm kernel 0 = 1 := by
  simp [convergenceNorm, pow_kernel_apply_zero]

theorem taboo_kernel_apply (i j : Fin 3) :
    taboo kernel {0} i j = if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 2 then ⊤ else 0 := by
  fin_cases i <;> fin_cases j <;> simp [taboo, kernel, Set.indicator]

theorem taboo_kernel_pow_three : taboo kernel {0} ^ 3 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_succ, mul_apply, tsum_fintype, Fin.sum_univ_three, taboo_kernel_apply, zero_apply]

theorem coeff_tabooRowSumSeries_kernel {m : ℕ} (hm : 3 ≤ m) :
    coeff m (tabooRowSumSeries kernel 0) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [coeff_tabooRowSumSeries, pow_add, taboo_kernel_pow_three, zero_mul, NonnegKernel.smul_apply]
  simp [zero_apply]

/-- **The taboo growth rate of the witness kernel at `0` is `0`.** -/
theorem coeffGrowthRate_tabooRowSumSeries : coeffGrowthRate (tabooRowSumSeries kernel 0) = 0 := by
  rw [coeffGrowthRate]
  refine (limsup_congr ((eventually_ge_atTop 3).mono fun n hn => ?_)).trans (limsup_const 0)
  rw [coeff_tabooRowSumSeries_kernel hn]
  exact ENNReal.zero_rpow_of_pos (by have : (3 : ℝ) ≤ n := (by exact_mod_cast hn); positivity)

theorem pow_two_kernel_smul_one : (kernel ^ 2 • fun _ : Fin 3 => (1 : ℝ≥0∞)) 0 = ⊤ := by
  simp [NonnegKernel.smul_apply, pow_two, mul_apply, tsum_fintype, Fin.sum_univ_three, kernel]

theorem pow_kernel_smul_one {n : ℕ} (hn : 2 ≤ n) :
    (kernel ^ n • fun _ : Fin 3 => (1 : ℝ≥0∞)) 0 = ⊤ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h := pow_apply_mul_le_pow_add_smul kernel (fun _ : Fin 3 => (1 : ℝ≥0∞)) k 2 0 0
  rw [pow_kernel_apply_zero, one_mul, pow_two_kernel_smul_one] at h
  exact top_le_iff.1 h

/-- **The row growth rate of the witness kernel at `0` is `∞`.** -/
theorem rowGrowthRate_kernel : rowGrowthRate kernel 0 = ⊤ := by
  rw [rowGrowthRate]
  refine (limsup_congr ((eventually_ge_atTop 2).mono fun n hn => ?_)).trans (limsup_const ⊤)
  rw [pow_kernel_smul_one hn]
  exact ENNReal.top_rpow_of_pos (by have : (2 : ℝ) ≤ n := (by exact_mod_cast hn); positivity)

/-- **The row growth rate at `0` is not the larger of the convergence norm and the taboo growth
rate**: it is `∞`, while they are `1` and `0`. -/
theorem rowGrowthRate_ne_max :
    rowGrowthRate kernel 0 ≠
      max (convergenceNorm kernel 0) (coeffGrowthRate (tabooRowSumSeries kernel 0)) := by
  rw [rowGrowthRate_kernel, convergenceNorm_kernel, coeffGrowthRate_tabooRowSumSeries]
  simp

end LastVisitFactorization

end Counterexample
