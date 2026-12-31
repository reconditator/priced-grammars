/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Analysis.ENNRealPowerSeries
import PricedGrammars.Classical.NonnegKernel.GlobalRate
import PricedGrammars.Classical.NonnegKernel.TabooGap

/-!
# Growth rates of sums and products of power series in `[0, ∞]`

The coefficient growth rate `PowerSeries.coeffGrowthRate` (the `limsup` of the `n`-th roots of
the coefficients) is monotone in the coefficients, and for series with finite coefficients the
growth rate of a sum, of a finite sum and of a product is at most the largest growth rate.

## Main results

* `PowerSeries.coeffGrowthRate_mono` — monotone in the coefficients.
* `PowerSeries.coeffGrowthRate_add_le`, `PowerSeries.coeffGrowthRate_sum_le` — a sum, a finite
  sum: at most the largest growth rate, finite coefficients.
* `PowerSeries.coeffGrowthRate_mul_le` — a product: at most the larger growth rate, finite
  coefficients, no condition on the constant terms.

## Modeling decisions

* Coefficients lie in `[0, ∞]`; the bounds go through the radius `PowerSeries.radiusENNReal`, the
  inverse of the growth rate.

## Scope

* Upper bounds only; equality is not claimed.

## Tags

power series, growth rate, radius of convergence, ENNReal
-/

@[expose] public section

noncomputable section

open scoped ENNReal
open PowerSeries Filter

namespace PowerSeries

/-- The growth rate is monotone in the coefficients. -/
theorem coeffGrowthRate_mono {a b : PowerSeries ℝ≥0∞} (h : ∀ n, coeff n a ≤ coeff n b) :
    coeffGrowthRate a ≤ coeffGrowthRate b :=
  ENNReal.limsup_rpow_le_of_le_shift one_ne_zero 0 fun n => ⟨0, le_rfl, by simpa using h n⟩

/-- **The growth rate of a sum is at most the larger growth rate**, for finite coefficients. -/
theorem coeffGrowthRate_add_le {a b : PowerSeries ℝ≥0∞} (ha : ∀ n, coeff n a ≠ ⊤)
    (hb : ∀ n, coeff n b ≠ ⊤) :
    coeffGrowthRate (a + b) ≤ max (coeffGrowthRate a) (coeffGrowthRate b) := by
  have h : min (radiusENNReal a) (radiusENNReal b) ≤ radiusENNReal (a + b) := by
    refine le_of_forall_lt_imp_le_of_dense fun z hz => le_radiusENNReal_of_evalENNReal_ne_top ?_
    rw [evalENNReal_add]
    exact ENNReal.add_ne_top.2 ⟨evalENNReal_ne_top_of_lt_radiusENNReal ha (lt_min_iff.1 hz).1,
      evalENNReal_ne_top_of_lt_radiusENNReal hb (lt_min_iff.1 hz).2⟩
  simp only [radiusENNReal] at h
  rcases le_total (coeffGrowthRate a) (coeffGrowthRate b) with hab | hab
  · rw [min_eq_right (ENNReal.inv_le_inv.2 hab), ENNReal.inv_le_inv] at h
    exact h.trans (le_max_right _ _)
  · rw [min_eq_left (ENNReal.inv_le_inv.2 hab), ENNReal.inv_le_inv] at h
    exact h.trans (le_max_left _ _)

/-- **The growth rate of a product is at most the larger growth rate**, for finite coefficients
(no condition on the constant terms). -/
theorem coeffGrowthRate_mul_le {a b : PowerSeries ℝ≥0∞} (ha : ∀ n, coeff n a ≠ ⊤)
    (hb : ∀ n, coeff n b ≠ ⊤) :
    coeffGrowthRate (a * b) ≤ max (coeffGrowthRate a) (coeffGrowthRate b) := by
  have h := min_le_radiusENNReal_mul ha hb
  simp only [radiusENNReal] at h
  rcases le_total (coeffGrowthRate a) (coeffGrowthRate b) with hab | hab
  · rw [min_eq_right (ENNReal.inv_le_inv.2 hab), ENNReal.inv_le_inv] at h
    exact h.trans (le_max_right _ _)
  · rw [min_eq_left (ENNReal.inv_le_inv.2 hab), ENNReal.inv_le_inv] at h
    exact h.trans (le_max_left _ _)

/-- **The growth rate of a finite sum is at most the largest growth rate**, for finite
coefficients. -/
theorem coeffGrowthRate_sum_le {κ : Type*} (s : Finset κ) (f : κ → PowerSeries ℝ≥0∞)
    (hf : ∀ k ∈ s, ∀ n, coeff n (f k) ≠ ⊤) :
    coeffGrowthRate (∑ k ∈ s, f k) ≤ s.sup fun k => coeffGrowthRate (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sup_empty]
    exact coeffGrowthRate_le_of_coeff_le_mul_pow (C := 0) ENNReal.zero_ne_top fun m => by simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sup_insert]
    have hs : ∀ n, coeff n (∑ k ∈ s, f k) ≠ ⊤ := fun n => by
      rw [map_sum]
      exact ENNReal.sum_ne_top.2 fun k hk => hf k (Finset.mem_insert_of_mem hk) n
    exact (coeffGrowthRate_add_le (hf x (Finset.mem_insert_self x s)) hs).trans
      (max_le_max le_rfl (ih fun k hk => hf k (Finset.mem_insert_of_mem hk)))

end PowerSeries

end
