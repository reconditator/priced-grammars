/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.TabooSeries

/-!
# The taboo series at a state, counted at a weight

Let `K` be a nonnegative kernel on a type `ι`, `o` a state and `d : ι → [0, ∞]` a weight on the
states. The weighted taboo series at `o` has coefficient `m` equal to `(K_{¬o} ^ m • d) o`, the
`d`-mass of the paths of length `m` from `o` that do not re-enter `o`, `K_{¬o}` the taboo kernel
`NonnegKernel.taboo K {o}`. At `d = 1` it is the taboo row-sum series. The weighted series of the
powers at `o` factors through the last visit to `o`:
`∑ₙ (K ^ n • d)(o) zⁿ = P_oo(z) · B^d_o(z) = (1 - F_o(z))⁻¹ · B^d_o(z)`.

## Main definitions

* `NonnegKernel.weightedTabooSeries K o d` — the series `∑ₘ (K_{¬o} ^ m • d)(o) Xᵐ`.

## Main results

* `NonnegKernel.weightedTabooSeries_one` — at the weight `1` it is
  `NonnegKernel.tabooRowSumSeries K o`.
* `NonnegKernel.mk_pow_smul_apply_eq_mul` — the last-visit factorization counted at a weight:
  `∑ₙ (K ^ n • d)(o) Xⁿ = P_oo · B^d_o`, for every kernel, state and weight;
  `NonnegKernel.mk_pow_smul_apply_eq_add_mul` — its renewal form `Σ^d = B^d_o + F_o · Σ^d`, where
  `Σ^d` is the weighted series of the powers at `o` and `F_o` the first-return series;
  `NonnegKernel.evalENNReal_mk_pow_smul_apply` — at every `z ∈ [0, ∞]`,
  `Σ^d(z) = (1 - F_o(z))⁻¹ · B^d_o(z)` (truncated subtraction).
* `NonnegKernel.evalENNReal_weightedTabooSeries_le_mul` and
  `NonnegKernel.mul_evalENNReal_tabooRowSumSeries_le` — a weight bounded above (below) by a
  constant `c` gives `B^d_o ≤ c · B_o` (`c · B_o ≤ B^d_o`) at every point.

## Modeling decisions

* The weight is any `d : ι → [0, ∞]`, infinite values allowed; the series lives in
  `PowerSeries ℝ≥0∞` and is evaluated by `PowerSeries.evalENNReal`.
* The weighted series of the powers is written out as `PowerSeries.mk fun n => (K ^ n • d) o`
  rather than named; at `d = 1` it is `NonnegKernel.rowSumSeries K o`.

## Scope

* The taboo set is the single state `o`.
* No growth rate of the weighted series is stated; only its values are compared with those of the
  taboo row-sum series.

## References

E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer 1981, ch. 6 (taboo
probabilities, last-exit decompositions).

## Tags

nonnegative kernel, taboo kernel, last-exit decomposition, weighted series, renewal
-/

@[expose] public section

noncomputable section

open scoped ENNReal

open PowerSeries

namespace NonnegKernel

variable {ι : Type*}

/-- The **taboo series at `o` counted at the weight `d`**: coefficient `m` is
`(taboo K {o} ^ m • d) o`, the `d`-mass of the paths of length `m` from `o` that do not re-enter
`o`. -/
def weightedTabooSeries (K : NonnegKernel ι) (o : ι) (d : ι → ℝ≥0∞) : PowerSeries ℝ≥0∞ :=
  mk fun m => (taboo K {o} ^ m • d) o

theorem coeff_weightedTabooSeries (K : NonnegKernel ι) (o : ι) (d : ι → ℝ≥0∞) (m : ℕ) :
    coeff m (weightedTabooSeries K o d) = (taboo K {o} ^ m • d) o := coeff_mk _ _

theorem coeff_zero_weightedTabooSeries (K : NonnegKernel ι) (o : ι) (d : ι → ℝ≥0∞) :
    coeff 0 (weightedTabooSeries K o d) = d o := by
  rw [coeff_weightedTabooSeries, pow_zero, one_smul]

/-- At the weight `1` the weighted taboo series is the taboo row-sum series. -/
theorem weightedTabooSeries_one (K : NonnegKernel ι) (o : ι) :
    weightedTabooSeries K o (fun _ => 1) = tabooRowSumSeries K o := rfl

/-- **The last-visit factorization counted at a weight**: `∑ₙ (K ^ n • d)(o) Xⁿ = P_oo · B^d_o`, for
every kernel, state and weight, where `P_oo` is the transition series at `o` and `B^d_o` the taboo
series at `o` at the weight `d`. -/
theorem mk_pow_smul_apply_eq_mul (K : NonnegKernel ι) (o : ι) (d : ι → ℝ≥0∞) :
    (mk fun n => (K ^ n • d) o) = transitionSeries K o o * weightedTabooSeries K o d := by
  ext n
  rw [coeff_mk, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun p q => coeff p (transitionSeries K o o) * coeff q (weightedTabooSeries K o d)),
    Finset.sum_range_succ', coeff_transitionSeries, coeff_weightedTabooSeries, pow_zero,
    one_apply_self, one_mul, Nat.sub_zero, pow_smul_eq_lastExit K o _ n, Pi.add_apply,
    Finset.sum_apply, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [pow_smul_column, coeff_transitionSeries, coeff_weightedTabooSeries,
    show n - (k + 1) = n - 1 - k by omega]

/-- The weighted last-visit factorization through the renewal series of the first returns. -/
theorem mk_pow_smul_apply_eq_renewalSeries_mul (K : NonnegKernel ι) (o : ι) (d : ι → ℝ≥0∞) :
    (mk fun n => (K ^ n • d) o) =
      renewalSeries (firstReturnSeries K o) * weightedTabooSeries K o d := by
  rw [mk_pow_smul_apply_eq_mul, transitionSeries_self_eq_renewalSeries]

/-- The weighted last-visit factorization in renewal form: `Σ^d = B^d_o + F_o · Σ^d`, where `Σ^d` is
the weighted series of the powers at `o`, `B^d_o` the weighted taboo series and `F_o` the
first-return series. -/
theorem mk_pow_smul_apply_eq_add_mul (K : NonnegKernel ι) (o : ι) (d : ι → ℝ≥0∞) :
    (mk fun n => (K ^ n • d) o) = weightedTabooSeries K o d +
      firstReturnSeries K o * mk fun n => (K ^ n • d) o := by
  rw [mk_pow_smul_apply_eq_renewalSeries_mul]
  nth_rewrite 1 [renewalSeries_eq_one_add_mul]
  ring

/-- The weighted last-visit factorization at a point: `Σ^d(z) = (1 - F_o(z))⁻¹ · B^d_o(z)`, with the
truncated subtraction of `[0, ∞]`, where `Σ^d` is the weighted series of the powers at `o`, `B^d_o`
the weighted taboo series and `F_o` the first-return series. -/
theorem evalENNReal_mk_pow_smul_apply (K : NonnegKernel ι) (o : ι) (d : ι → ℝ≥0∞)
    (z : ℝ≥0∞) :
    evalENNReal (mk fun n => (K ^ n • d) o) z =
      (1 - evalENNReal (firstReturnSeries K o) z)⁻¹ *
        evalENNReal (weightedTabooSeries K o d) z := by
  rw [mk_pow_smul_apply_eq_renewalSeries_mul, evalENNReal_mul, evalENNReal_renewalSeries_eq_inv]

theorem weightedTabooSeries_coeff_mono (K : NonnegKernel ι) (o : ι) {d e : ι → ℝ≥0∞}
    (hde : d ≤ e) (m : ℕ) :
    coeff m (weightedTabooSeries K o d) ≤ coeff m (weightedTabooSeries K o e) := by
  rw [coeff_weightedTabooSeries, coeff_weightedTabooSeries]
  exact smul_mono_right _ hde o

theorem coeff_weightedTabooSeries_const_mul (K : NonnegKernel ι) (o : ι) (c : ℝ≥0∞) (m : ℕ) :
    coeff m (weightedTabooSeries K o fun _ => c) = c * coeff m (tabooRowSumSeries K o) := by
  rw [coeff_weightedTabooSeries, coeff_tabooRowSumSeries,
    show (fun _ : ι => c) = c • fun _ : ι => (1 : ℝ≥0∞) by funext; simp, smul_comm]
  rfl

/-- A weight bounded by `c` gives `B^d_o(z) ≤ c · B_o(z)` at every point, `B^d_o` the weighted taboo
series and `B_o` the taboo row-sum series at `o`. -/
theorem evalENNReal_weightedTabooSeries_le_mul (K : NonnegKernel ι) (o : ι) {d : ι → ℝ≥0∞}
    {c : ℝ≥0∞} (hd : ∀ i, d i ≤ c) (z : ℝ≥0∞) :
    evalENNReal (weightedTabooSeries K o d) z ≤ c * evalENNReal (tabooRowSumSeries K o) z := by
  rw [evalENNReal_apply, evalENNReal_apply, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun m => ?_
  rw [← mul_assoc, ← coeff_weightedTabooSeries_const_mul]
  gcongr
  exact weightedTabooSeries_coeff_mono K o (fun i => hd i) m

/-- A weight bounded below by `c` gives `c · B_o(z) ≤ B^d_o(z)` at every point, `B^d_o` the weighted
taboo series and `B_o` the taboo row-sum series at `o`. -/
theorem mul_evalENNReal_tabooRowSumSeries_le (K : NonnegKernel ι) (o : ι) {d : ι → ℝ≥0∞}
    {c : ℝ≥0∞} (hd : ∀ i, c ≤ d i) (z : ℝ≥0∞) :
    c * evalENNReal (tabooRowSumSeries K o) z ≤ evalENNReal (weightedTabooSeries K o d) z := by
  rw [evalENNReal_apply, evalENNReal_apply, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun m => ?_
  rw [← mul_assoc, ← coeff_weightedTabooSeries_const_mul]
  gcongr
  exact weightedTabooSeries_coeff_mono K o (fun i => hd i) m

end NonnegKernel
