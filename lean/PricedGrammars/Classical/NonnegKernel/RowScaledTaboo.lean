/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.TabooSeries
import PricedGrammars.Classical.NonnegKernel.LastVisitFactorization

/-!
# Scaling the row of one state: the taboo row sums and the first returns

Two nonnegative kernels `K`, `K'` on any index type agree off the row of a state `o`, and on that
row agree up to a factor `a` off the column of `o` (`K'(o, S) = a · K(o, S)` for `S ≠ o`; the
entry `K'(o, o)` is free). Paths that avoid `o` after their first step use the row of `o` once,
so every taboo power from `o` and every first return to `o` after two or more steps scale by `a`.
Hence the taboo row-sum series at `o` keeps its growth rate and the finiteness of its values when
`a ∉ {0, ∞}`, and the first-return series moves only through `K'(o, o)`.

## Main results

* `NonnegKernel.taboo_pow_succ_apply_of_rowScale` — `(taboo K' {o})^{n+1}(R, S) =
  c(R) (taboo K {o})^{n+1}(R, S)`, `c(o) = a`, `c = 1` elsewhere.
* `NonnegKernel.coeff_succ_tabooRowSumSeries_of_rowScale`,
  `NonnegKernel.coeff_add_two_firstReturnSeries_of_rowScale` — the coefficients scale by `a`.
* `NonnegKernel.coeffGrowthRate_tabooRowSumSeries_of_rowScale` — `a ∉ {0, ∞}`: same growth rate of
  the taboo row sums.
* `NonnegKernel.evalENNReal_tabooRowSumSeries_eq_top_iff_of_rowScale` — `a ∉ {0, ∞}`: the value at
  any `z` is infinite for one kernel iff for the other.
* `NonnegKernel.evalENNReal_firstReturnSeries_add_of_rowScale` — at every `z`:
  `F'_o(z) + a K(o, o) z = K'(o, o) z + a F_o(z)`.

## Modeling decisions

* The hypotheses name only what the paths use: the rows off `o` agree, and the row of `o` scales
  off the column of `o`.

## Scope

* Nothing is said about the powers of `K'` themselves, only about the taboo powers at `o` and the
  first returns to `o`.

## Tags

nonnegative kernel, taboo kernel, first return, row scaling
-/

@[expose] public section

noncomputable section

open scoped ENNReal
open PowerSeries

namespace NonnegKernel

variable {ι : Type*} {K K' : NonnegKernel ι} {o : ι} {a : ℝ≥0∞}

/-- A taboo power at `o` of positive order has a zero column at `o`. -/
theorem taboo_pow_succ_apply_self (K : NonnegKernel ι) (o : ι) (n : ℕ) (R : ι) :
    (taboo K {o} ^ (n + 1)) R o = 0 := by
  rw [pow_succ, mul_apply]
  exact ENNReal.tsum_eq_zero.mpr fun y => by
    rw [taboo_apply_of_mem _ (Set.mem_singleton o), mul_zero]

open Classical in
/-- **The taboo powers at `o` scale on the row of `o` only**: if `K'` agrees with `K` off the row
of `o` and is `a` times `K` on that row off the column of `o`, then
`(taboo K' {o})^{n+1}(R, S) = c(R) (taboo K {o})^{n+1}(R, S)` with `c(o) = a`, `c = 1`
elsewhere. -/
theorem taboo_pow_succ_apply_of_rowScale (hrow : ∀ R, R ≠ o → ∀ S, K' R S = K R S)
    (hself : ∀ S, S ≠ o → K' o S = a * K o S) (n : ℕ) (R S : ι) :
    (taboo K' {o} ^ (n + 1)) R S = (if R = o then a else 1) * (taboo K {o} ^ (n + 1)) R S := by
  have h1 : ∀ R S, taboo K' {o} R S = (if R = o then a else 1) * taboo K {o} R S := by
    intro R S
    by_cases hS : S = o
    · subst hS
      rw [taboo_apply_of_mem _ (Set.mem_singleton S), taboo_apply_of_mem _ (Set.mem_singleton S),
        mul_zero]
    · rw [taboo_apply_of_notMem _ (by simpa using hS), taboo_apply_of_notMem _ (by simpa using hS)]
      by_cases hR : R = o
      · subst hR; rw [if_pos rfl, hself S hS]
      · rw [if_neg hR, one_mul, hrow R hR S]
  induction n generalizing R S with
  | zero => simpa using h1 R S
  | succ n ih =>
    rw [pow_succ', mul_apply, pow_succ' (taboo K {o}), mul_apply, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun y => ?_
    rw [h1, ih]
    by_cases hy : y = o
    · subst hy
      rw [taboo_apply_of_mem _ (Set.mem_singleton y), mul_zero, zero_mul, zero_mul, mul_zero]
    · rw [if_neg hy, one_mul, mul_assoc]

/-- **The taboo row sums at `o` of positive order scale by `a`.** Here `K'` agrees with `K` off the
row of `o` and is `a` times `K` on that row off the column of `o`. -/
theorem coeff_succ_tabooRowSumSeries_of_rowScale (hrow : ∀ R, R ≠ o → ∀ S, K' R S = K R S)
    (hself : ∀ S, S ≠ o → K' o S = a * K o S) (n : ℕ) :
    coeff (n + 1) (tabooRowSumSeries K' o) = a * coeff (n + 1) (tabooRowSumSeries K o) := by
  rw [coeff_tabooRowSumSeries, coeff_tabooRowSumSeries, NonnegKernel.smul_apply,
    NonnegKernel.smul_apply, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun S => ?_
  rw [taboo_pow_succ_apply_of_rowScale hrow hself, if_pos rfl, mul_assoc]

/-- **The first returns to `o` after at least two steps scale by `a`.** Here `K'` agrees with `K`
off the row of `o` and is `a` times `K` on that row off the column of `o`. -/
theorem coeff_add_two_firstReturnSeries_of_rowScale (hrow : ∀ R, R ≠ o → ∀ S, K' R S = K R S)
    (hself : ∀ S, S ≠ o → K' o S = a * K o S) (n : ℕ) :
    coeff (n + 2) (firstReturnSeries K' o) = a * coeff (n + 2) (firstReturnSeries K o) := by
  rw [firstReturnSeries, firstReturnSeries, coeff_succ_firstPassageSeries,
    coeff_succ_firstPassageSeries, mul_apply, mul_apply, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun y => ?_
  rw [taboo_pow_succ_apply_of_rowScale hrow hself, if_pos rfl]
  by_cases hy : y = o
  · subst hy
    rw [taboo_pow_succ_apply_self, mul_zero, zero_mul, zero_mul, mul_zero]
  · rw [hrow y hy, mul_assoc]

/-- **Scaling the row of `o` by `a ∉ {0, ∞}` keeps the growth rate of the taboo row sums at `o`.**
Here `K'` agrees with `K` off the row of `o` and is `a` times `K` on that row off the column of `o`.
-/
theorem coeffGrowthRate_tabooRowSumSeries_of_rowScale (hrow : ∀ R, R ≠ o → ∀ S, K' R S = K R S)
    (hself : ∀ S, S ≠ o → K' o S = a * K o S) (ha0 : a ≠ 0) (hat : a ≠ ⊤) :
    coeffGrowthRate (tabooRowSumSeries K' o) = coeffGrowthRate (tabooRowSumSeries K o) := by
  have heq : coeffGrowthRate (tabooRowSumSeries K' o) =
      coeffGrowthRate (tabooRowSumSeries K o * C a) := by
    unfold coeffGrowthRate
    congr 1
    funext n
    rcases n with _ | n
    · simp
    · rw [coeff_mul_C, coeff_succ_tabooRowSumSeries_of_rowScale hrow hself, mul_comm]
  rw [heq]
  refine le_antisymm ?_ (coeffGrowthRate_le_mul_right _ (by rwa [coeff_zero_C]))
  calc coeffGrowthRate (tabooRowSumSeries K o * C a)
      ≤ coeffGrowthRate (tabooRowSumSeries K o * C a * C a⁻¹) :=
        coeffGrowthRate_le_mul_right _ (by rw [coeff_zero_C]; exact ENNReal.inv_ne_zero.mpr hat)
    _ = coeffGrowthRate (tabooRowSumSeries K o) := by
        rw [mul_assoc, ← map_mul, ENNReal.mul_inv_cancel ha0 hat, map_one, mul_one]

/-- The value of a series is its constant coefficient plus the rest. -/
theorem _root_.PowerSeries.evalENNReal_eq_coeff_zero_add (f : PowerSeries ℝ≥0∞) (z : ℝ≥0∞) :
    evalENNReal f z = coeff 0 f + ∑' n, coeff (n + 1) f * z ^ (n + 1) := by
  rw [evalENNReal_apply, tsum_eq_zero_add' ENNReal.summable, pow_zero, mul_one]

/-- **Scaling the row of `o` by `a ∉ {0, ∞}` keeps the finiteness of the taboo row-sum series** at
every point. Here `K'` agrees with `K` off the row of `o` and is `a` times `K` on that row off the
column of `o`. -/
theorem evalENNReal_tabooRowSumSeries_eq_top_iff_of_rowScale
    (hrow : ∀ R, R ≠ o → ∀ S, K' R S = K R S) (hself : ∀ S, S ≠ o → K' o S = a * K o S)
    (ha0 : a ≠ 0) (hat : a ≠ ⊤) (z : ℝ≥0∞) :
    evalENNReal (tabooRowSumSeries K' o) z = ⊤ ↔ evalENNReal (tabooRowSumSeries K o) z = ⊤ := by
  rw [evalENNReal_eq_coeff_zero_add, evalENNReal_eq_coeff_zero_add, coeff_zero_tabooRowSumSeries,
    coeff_zero_tabooRowSumSeries]
  simp_rw [coeff_succ_tabooRowSumSeries_of_rowScale hrow hself, mul_assoc]
  rw [ENNReal.tsum_mul_left, ENNReal.add_eq_top, ENNReal.add_eq_top, ENNReal.mul_eq_top]
  simp [ha0, hat]

/-- **Scaling the row of `o` moves the first-return series only through `K'(o, o)`**: at every
point, `F'_o(z) + a K(o, o) z = K'(o, o) z + a F_o(z)`. Here `K'` agrees with `K` off the row of `o`
and is `a` times `K` on that row off the column of `o`. -/
theorem evalENNReal_firstReturnSeries_add_of_rowScale (hrow : ∀ R, R ≠ o → ∀ S, K' R S = K R S)
    (hself : ∀ S, S ≠ o → K' o S = a * K o S) (z : ℝ≥0∞) :
    evalENNReal (firstReturnSeries K' o) z + a * (K o o * z) =
      K' o o * z + a * evalENNReal (firstReturnSeries K o) z := by
  have hsplit : ∀ L : NonnegKernel ι, evalENNReal (firstReturnSeries L o) z =
      L o o * z + ∑' n, coeff (n + 2) (firstReturnSeries L o) * z ^ (n + 2) := fun L => by
    rw [evalENNReal_eq_coeff_zero_add, firstReturnSeries, coeff_zero_firstPassageSeries, zero_add,
      tsum_eq_zero_add' ENNReal.summable, coeff_succ_firstPassageSeries, pow_zero, one_mul,
      zero_add, pow_one]
  rw [hsplit, hsplit]
  simp_rw [coeff_add_two_firstReturnSeries_of_rowScale hrow hself, mul_assoc]
  rw [ENNReal.tsum_mul_left, mul_add]
  ring

end NonnegKernel
