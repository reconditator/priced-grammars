/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.RClassification
public import PricedGrammars.Countable.LawRates
import PricedGrammars.Classical.NonnegKernel.GenerationMeans

/-!
# The rates of a law at an infinite value

For a row function `Q` on a countable skeleton (any rows, irreducible or not) and a rule `o`: where
the local rate is infinite the mean matrix is R-transient at `o` (its return series converges at
its radius `1/ρ_loc = 0`); where the global rate is infinite it is attained, the series
`Σ_k ρ_glob^{-k}(M_Q^k 𝟙)(o)` at `ρ_glob^{-1} = 0` being `1`.

## Main results

* `CountableSkeleton.isRTransient_and_isGlobalRateAttained_of_eq_top` — both facts, rule by rule,
  for any row function.

## Modeling decisions

* The rates are `CountableSkeleton.localRate` and `CountableSkeleton.globalRate`; R-transience is
  `NonnegKernel.IsRTransient` of the mean matrix and attainment is
  `CountableSkeleton.IsGlobalRateAttained`.

## Scope

* Nothing is said about least share scales here; the facts are about the series at radius `0`.

## Tags

countable skeleton, local rate, global rate, R-transient, infinite rate
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*}

/-- **At an infinite local rate the mean matrix is R-transient; at an infinite global rate the
global rate is attained and the series `Σ_k ρ_glob^{-k}(M_Q^k 𝟙)(o)` is `1`**, for any row
function, rule by rule. -/
theorem isRTransient_and_isGlobalRateAttained_of_eq_top (G : CountableSkeleton V)
    (Q : ∀ R, G.Production R → ℝ≥0∞) (o : V) :
    (G.localRate Q o = ⊤ → (G.meanMatrix Q).IsRTransient o) ∧
      (G.globalRate Q o = ⊤ → G.IsGlobalRateAttained Q o ∧
        ((G.meanMatrix Q).rowSumSeries o).evalENNReal (G.globalRate Q o)⁻¹ = 1) :=
  ⟨fun h => NonnegKernel.isRTransient_of_convergenceNorm_eq_top h,
    fun h => ⟨NonnegKernel.isRowGrowthRateAttained_of_rowGrowthRate_eq_top h,
      NonnegKernel.evalENNReal_rowSumSeries_eq_one_of_rowGrowthRate_eq_top h⟩⟩

end CountableSkeleton

end PricedGrammars
