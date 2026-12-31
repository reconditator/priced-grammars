/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.TabooSeries

/-!
# First-passage masses from a vector harmonic off the target

For a nonnegative kernel `K` on any index type, a state `o` and a vector `y` with `y o = 1` that
is harmonic off `o` (`(K • y) i = y i` for `i ≠ o`), the first-passage mass `F_io(1)` into `o`
equals `y i` at every state `i ≠ o` where the taboo remainder `(taboo K {o} ^ N • y) i` tends to
zero. Splitting the action of `K` at `o` gives `y i = Σ_{k<N} f_{k+1}(i) + (taboo K {o} ^ N • y) i`
for every `N`, with `f_{k+1}(i)` the first-passage coefficients; the remainder vanishing in the
limit leaves `y i = F_io(1)`.

## Main results

* `NonnegKernel.eq_sum_range_add_taboo_pow_smul` — the splitting identity above, for every `N`.
* `NonnegKernel.evalENNReal_firstPassageSeries_one_eq_of_harmonic` — `F_io(1) = y i` when the
  remainder tends to zero.

## Modeling decisions

* Entries and vectors are in `[0, ∞]`; the remainder condition is stated at the one state `i`.
* Without the remainder condition the identity gives only `F_io(1) ≤ y i`; the minimality
  `NonnegKernel.evalENNReal_firstPassageSeries_mul_le` gives that bound for superharmonic `y`.

## Scope

* Only the point `z = 1` is treated.

## Tags

nonnegative kernel, first passage, taboo kernel, harmonic vector
-/

@[expose] public section

noncomputable section

open scoped ENNReal

open Filter Topology PowerSeries

namespace NonnegKernel

variable {ι : Type*}

/-- **The splitting identity**: for `y` with `y o = 1`, harmonic off `o`, and `i ≠ o`,
`y i = Σ_{k<N} f_{k+1}(i) + (taboo K {o} ^ N • y) i` for every `N`. -/
theorem eq_sum_range_add_taboo_pow_smul (K : NonnegKernel ι) {o : ι} {y : ι → ℝ≥0∞}
    (hyo : y o = 1) (hy : ∀ j, j ≠ o → (K • y) j = y j) {i : ι} (hi : i ≠ o) (N : ℕ) :
    y i = ∑ k ∈ Finset.range N, coeff (k + 1) (firstPassageSeries K o i) +
      (taboo K {o} ^ N • y) i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [ih, Finset.sum_range_succ, add_assoc]
    congr 1
    have hw : (taboo K {o} ^ N • y) i =
        (taboo K {o} ^ N • (taboo K {o} • y + fun j => K j o * y o)) i := by
      rw [smul_apply, smul_apply]
      refine tsum_congr fun j => ?_
      by_cases hj : j = o
      · subst hj
        rcases Nat.eq_zero_or_pos N with rfl | hN
        · rw [pow_zero, one_apply_of_ne hi, zero_mul, zero_mul]
        · rw [taboo_pow_apply_self_eq_zero K j i hN.ne', zero_mul, zero_mul]
      · rw [← smul_eq_taboo_smul_add, hy j hj]
    rw [hw, smul_add, Pi.add_apply, ← mul_smul, ← pow_succ, add_comm, hyo]
    congr 1
    rw [coeff_succ_firstPassageSeries, smul_apply, mul_apply]
    simp only [mul_one]

/-- **First-passage masses from a harmonic vector**: if `y o = 1`, `y` is harmonic off `o`, and
`(taboo K {o} ^ N • y) i → 0`, then the first-passage mass `F_io(1)` is `y i`. -/
theorem evalENNReal_firstPassageSeries_one_eq_of_harmonic (K : NonnegKernel ι) {o : ι}
    {y : ι → ℝ≥0∞} (hyo : y o = 1) (hy : ∀ j, j ≠ o → (K • y) j = y j) {i : ι} (hi : i ≠ o)
    (hdec : Tendsto (fun N => (taboo K {o} ^ N • y) i) atTop (𝓝 0)) :
    evalENNReal (firstPassageSeries K o i) 1 = y i := by
  have hF : evalENNReal (firstPassageSeries K o i) 1 =
      ∑' k, coeff (k + 1) (firstPassageSeries K o i) := by
    rw [evalENNReal_apply, tsum_eq_zero_add' ENNReal.summable, coeff_zero_firstPassageSeries]
    simp
  have hlim : Tendsto (fun N => ∑ k ∈ Finset.range N, coeff (k + 1) (firstPassageSeries K o i) +
      (taboo K {o} ^ N • y) i) atTop (𝓝 (evalENNReal (firstPassageSeries K o i) 1 + 0)) := by
    rw [hF]
    exact ENNReal.tendsto_nat_tsum _ |>.add hdec
  rw [add_zero] at hlim
  refine tendsto_nhds_unique hlim ?_
  simp_rw [← eq_sum_range_add_taboo_pow_smul K hyo hy hi]
  exact tendsto_const_nhds

end NonnegKernel
