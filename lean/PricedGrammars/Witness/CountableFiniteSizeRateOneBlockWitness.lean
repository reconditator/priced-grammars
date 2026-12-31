/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableFiniteSizeRateOneWitness
import PricedGrammars.Classical.NonnegKernel.FirstReturnCrossing
import PricedGrammars.Countable.GlobalRateFactorization

/-!
# The binary walk with a boundary rule: block growth rate one, finite block series at one

The witness law `Q_{1/10}` of `PricedGrammars.Witness.CountableFiniteSizeRateOneWitness`
(`R_0 → a | ⟨R_1⟩` at `(9/10, 1/10)`, `R_n → ⟨R_{n−1}⟩⟨R_{n−1}⟩ | ⟨R_{n+1}⟩⟨R_{n+1}⟩ | a` at
`(1/2, 1/8, 3/8)`) has finite expected size, so at `R_0` the first-return mass is below one and
the block generating function `bg_{R_0}` is finite at one
(`CountableSkeleton.expectedSize_ne_top_iff`).
Its block growth rate at `R_0` is exactly one. It is at most one since `bg_{R_0}(1)` is finite.
It is at least one: the mean matrix is R-transient at local rate one, so the first-return series at
`R_0` is infinite beyond one
(`NonnegKernel.evalENNReal_firstReturnSeries_eq_top_of_isRTransient`), and every first return
through `R_1` is a block path followed by a step of mean at most one into `R_0`, so the first-return
series is at most `z·bg_{R_0}(z)`.

## Main results

All names are in the witness namespace `PricedGrammars.CountableSkeleton.FiniteSizeRateOneWitness`.

* `firstReturnMass_law_lt_one`, `evalENNReal_tabooRowSumSeries_law_one_ne_top` — at `R_0`,
  `frm_{R_0}(1) < 1` and `bg_{R_0}(1) < ∞`.
* `evalENNReal_firstReturnSeries_law_le` — the first-return series at `R_0` is at most
  `z·bg_{R_0}(z)`.
* `blockGrowthRate_law_zero` — `ρ_blk(R_0) = 1`.

## Modeling decisions

* The block growth rate is `CountableSkeleton.blockGrowthRate`, the growth rate of the taboo row
  sums at `R_0`; its radius is read through `PowerSeries.radiusENNReal`.

## Scope

A witness, at one law and the core rule `R_0`. The values of `frm_{R_0}(1)` and `bg_{R_0}(1)` are
not computed here (only `bg_{R_0}(1)/(1 − frm_{R_0}(1))`, the expected size `7/4`, is proved, in the
witness module this one extends).

## Tags

witness, countable skeleton, walk, boundary, block growth rate, first return, R-transient
-/

@[expose] public section

noncomputable section

open PowerSeries

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace FiniteSizeRateOneWitness

/-- **At `R_0` the first-return mass is below one** (finite expected size). Here the law has the
boundary row `(9/10, 1/10)` and the interior rows `(1/2, 1/8, 3/8)` on the binary walk with a
boundary rule. -/
theorem firstReturnMass_law_lt_one : binaryBoundaryWalk.firstReturnMass law.rows 0 < 1 :=
  ((expectedSize_ne_top_iff law.rows 0).1 (expectedSize_law_ne_top 0)).1

/-- **At `R_0` the block generating function is finite at one** (finite expected size). Here the law
has the boundary row `(9/10, 1/10)` and the interior rows `(1/2, 1/8, 3/8)` on the binary walk with
a boundary rule. -/
theorem evalENNReal_tabooRowSumSeries_law_one_ne_top :
    ((binaryBoundaryWalk.meanMatrix law.rows).tabooRowSumSeries 0).evalENNReal 1 ≠ ⊤ :=
  ((expectedSize_ne_top_iff law.rows 0).1 (expectedSize_law_ne_top 0)).2

theorem meanMatrix_law_apply_zero_le_one (j : ℕ) :
    binaryBoundaryWalk.meanMatrix law.rows j 0 ≤ 1 := by
  rcases j with _ | n
  · rw [law, meanMatrix_apply_zero, if_neg (by omega)]
    exact zero_le_one
  · rw [law, meanMatrix_apply_succ, if_neg (show (0 : ℕ) ≠ n + 2 by omega), add_zero]
    split_ifs <;> simp

/-- **A first return is a block path and a step into `R_0`**: the first-return series at `R_0` is at
most `z·bg_{R_0}(z)`. Here the law has the boundary row `(9/10, 1/10)` and the interior rows
`(1/2, 1/8, 3/8)` on the binary walk with a boundary rule. -/
theorem evalENNReal_firstReturnSeries_law_le (z : ℝ≥0∞) :
    evalENNReal ((binaryBoundaryWalk.meanMatrix law.rows).firstReturnSeries 0) z ≤
      z * evalENNReal ((binaryBoundaryWalk.meanMatrix law.rows).tabooRowSumSeries 0) z := by
  set K := binaryBoundaryWalk.meanMatrix law.rows
  rw [evalENNReal_apply, tsum_eq_zero_add' ENNReal.summable, NonnegKernel.firstReturnSeries,
    NonnegKernel.coeff_zero_firstPassageSeries, zero_mul, zero_add, evalENNReal_apply,
    ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [NonnegKernel.coeff_succ_firstPassageSeries, NonnegKernel.coeff_tabooRowSumSeries,
    NonnegKernel.mul_apply, NonnegKernel.smul_apply, pow_succ]
  calc (∑' j, (K.taboo {0} ^ n) 0 j * K j 0) * (z ^ n * z)
      ≤ (∑' j, (K.taboo {0} ^ n) 0 j * 1) * (z ^ n * z) :=
        mul_le_mul' (ENNReal.tsum_le_tsum fun j =>
          mul_le_mul' le_rfl (meanMatrix_law_apply_zero_le_one j)) le_rfl
    _ = z * ((∑' j, (K.taboo {0} ^ n) 0 j * 1) * z ^ n) := by ring

/-- **The block growth rate at `R_0` is one.** Here the law has the boundary row `(9/10, 1/10)` and
the interior rows `(1/2, 1/8, 3/8)` on the binary walk with a boundary rule. -/
theorem blockGrowthRate_law_zero : binaryBoundaryWalk.blockGrowthRate law.rows 0 = 1 := by
  set K := binaryBoundaryWalk.meanMatrix law.rows
  set b := K.tabooRowSumSeries 0
  have hb1 := evalENNReal_tabooRowSumSeries_law_one_ne_top
  have hfin : ∀ n, coeff n b ≠ ⊤ := fun n => by
    refine ne_top_of_le_ne_top hb1 ?_
    have h := ENNReal.le_tsum (f := fun n => coeff n b * (1 : ℝ≥0∞) ^ n) n
    rwa [one_pow, mul_one] at h
  have hlo : 1 ≤ radiusENNReal b := le_radiusENNReal_of_evalENNReal_ne_top hb1
  have hhi : radiusENNReal b ≤ 1 := by
    refine le_of_forall_gt_imp_ge_of_dense fun z hz => ?_
    rcases eq_or_ne z ⊤ with rfl | hzt
    · exact le_top
    have hρ : (NonnegKernel.convergenceNorm K 0)⁻¹ = 1 := by
      rw [← localRate_eq, localRate_law, inv_one]
    have htop := NonnegKernel.evalENNReal_firstReturnSeries_eq_top_of_isRTransient
      (isRTransient_law 0) (by rwa [hρ])
    refine radiusENNReal_le_of_evalENNReal_eq_top hfin ?_
    by_contra hne
    have h := evalENNReal_firstReturnSeries_law_le z
    rw [htop, top_le_iff] at h
    exact ENNReal.mul_ne_top hzt hne h
  have hr : radiusENNReal b = 1 := le_antisymm hhi hlo
  rw [blockGrowthRate_eq, ← inv_inv (coeffGrowthRate b), ← radiusENNReal, hr, inv_one]

end FiniteSizeRateOneWitness

end CountableSkeleton

end PricedGrammars
