/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Census
public import PricedGrammars.Countable.FlatLaw
import PricedGrammars.Classical.SingularityAnalysis.ExpGrowthRadius

/-!
# The census and the counting series: the singular point is `exp` of minus the census growth

On a countable skeleton the derivations of one size from a start are counted twice: by the census
`CountableSkeleton.census`, the stratum sum at order zero of a row function, and by
`CountableSkeleton.exactCount`, the coefficients of the counting series. The two counts are equal,
so the census does not depend on the rows. Where every size has finitely many derivations, the
singular point `x_G` of the counting series is `e^{−b}`, `b` the census growth.

## Main results

* `CountableSkeleton.census_eq_exactCount`, `CountableSkeleton.censusGrowth_rows_eq` — the
  census at any rows is the exact count, and the census growth is the same at any two rows.
* `CountableSkeleton.flatSingularPoint_eq_exp_neg_censusGrowth` — with finitely many derivations of
  every size from `s`, `x_G = exp (−b)`.

## Modeling decisions

* The growth is in `EReal` and the singular point in `[0, ∞]`; `exp` is `EReal.exp`, so, with
  finitely many derivations of every size, a start with no growth at all (`b = −∞`) has `x_G = ∞`.
  Without that finiteness it can fail:
  `CountableSkeleton.LeastFixedPointWitness.flatSingularPoint_censusGrowth_terminalSkeleton` has
  `b = −∞` and `x_G = 0`.

## Scope

* The finiteness hypothesis is needed: on one rule with infinitely many terminal productions
  `x_G = 0` and `b = −∞`
  (`CountableSkeleton.LeastFixedPointWitness.flatSingularPoint_censusGrowth_terminalSkeleton`).
* Nothing is said of the counting series at the singular point.

## Tags

countable skeleton, census, counting series, singular point, exponential growth rate
-/

@[expose] public section

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} (G : CountableSkeleton V)

/-- **The census is the exact count**: at any row function the census at size `n` is the number of
derivations of size `n` from `s`. -/
theorem census_eq_exactCount (P : ∀ R, G.Production R → ℝ≥0∞) (s : V) (n : ℕ) :
    G.census P s n = G.exactCount s n := by
  simp only [census, strataSum, exactCount, ENNReal.rpow_zero]

/-- **The census growth is the growth rate of the exact counts.** -/
theorem censusGrowth_eq_expGrowthSup_exactCount (P : ∀ R, G.Production R → ℝ≥0∞) (s : V) :
    G.censusGrowth P s = ExpGrowth.expGrowthSup (G.exactCount s) :=
  congrArg ExpGrowth.expGrowthSup (funext fun n => G.census_eq_exactCount P s n)

/-- **The census growth does not depend on the rows.** -/
theorem censusGrowth_rows_eq (P P' : ∀ R, G.Production R → ℝ≥0∞) (s : V) :
    G.censusGrowth P s = G.censusGrowth P' s := by
  rw [censusGrowth_eq_expGrowthSup_exactCount, censusGrowth_eq_expGrowthSup_exactCount]

/-- **The singular point is the exponential of minus the census growth**: where the derivations of
every size from `s` are finitely many, `x_G = exp (−b)`. -/
theorem flatSingularPoint_eq_exp_neg_censusGrowth (P : ∀ R, G.Production R → ℝ≥0∞) {s : V}
    (hfin : ∀ n, G.exactCount s n ≠ ⊤) :
    G.flatSingularPoint s = EReal.exp (-G.censusGrowth P s) := by
  rw [censusGrowth_eq_expGrowthSup_exactCount,
    ← ExpGrowth.biSup_tsum_mul_pow_ne_top_eq_exp_neg hfin, flatSingularPoint]
  simp only [countingSeries_eq_tsum_exactCount]

end CountableSkeleton

end PricedGrammars
