/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.GlobalRate
import PricedGrammars.Classical.NonnegKernel.LastVisitFactorization

/-!
# A finite potential of the constant one, read off the row growth rate

For a nonnegative kernel `K` on any index type and an index `i` at which every row sum
`(K^n 𝟙)(i)` is finite, the potential `Σ_n (K^n 𝟙)(i)` of the constant one is finite exactly when
the row growth rate at `i` is below one, or equal to one and attained (the row-sum series converges
at its radius).

## Main results

* `NonnegKernel.potential_one_ne_top_iff_rowGrowthRate` — finite row sums at `i`:
  `Σ_n (K^n 𝟙)(i) < ∞ ⇔ ρ_glob(i) < 1 ∨ (ρ_glob(i) = 1 ∧ attained at i)`.

## Modeling decisions

* The potential, the row growth rate and its attainment are the existing
  `NonnegKernel.potential`, `NonnegKernel.rowGrowthRate` and `NonnegKernel.IsRowGrowthRateAttained`;
  everything lies in `[0, ∞]`.

## Scope

* The finiteness of every row sum at `i` is a hypothesis of the theorem.

## Tags

nonnegative kernel, potential, row growth rate, radius of convergence
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace NonnegKernel

variable {ι : Type*}

/-- **A finite potential of the constant one is a row growth rate below one, or one and attained**:
at an index where every row sum `(K^n 𝟙)(i)` is finite, `Σ_n (K^n 𝟙)(i) < ∞` exactly when the row
growth rate at `i` is below one, or equal to one and attained. -/
theorem potential_one_ne_top_iff_rowGrowthRate (K : NonnegKernel ι) (i : ι)
    (h : ∀ n, (K ^ n • fun _ => (1 : ℝ≥0∞)) i ≠ ⊤) :
    K.potential 1 i ≠ ⊤ ↔
      K.rowGrowthRate i < 1 ∨ (K.rowGrowthRate i = 1 ∧ K.IsRowGrowthRateAttained i) := by
  have hc : ∀ n, PowerSeries.coeff n (K.rowSumSeries i) ≠ ⊤ := fun n => by
    rw [coeff_rowSumSeries]; exact h n
  rw [potential_one_eq_evalENNReal_rowSumSeries, isRowGrowthRateAttained_iff,
    rowGrowthRate_eq_coeffGrowthRate]
  constructor
  · intro hfin
    have hr : 1 ≤ (K.rowSumSeries i).radiusENNReal :=
      PowerSeries.le_radiusENNReal_of_evalENNReal_ne_top hfin
    rw [PowerSeries.radiusENNReal, ENNReal.one_le_inv] at hr
    rcases hr.lt_or_eq with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, by rw [heq, inv_one]; exact hfin⟩
  · rintro (hlt | ⟨heq, hatt⟩)
    · refine PowerSeries.evalENNReal_ne_top_of_lt_radiusENNReal hc ?_
      rw [PowerSeries.radiusENNReal, ENNReal.one_lt_inv]
      exact hlt
    · rwa [heq, inv_one] at hatt

end NonnegKernel
