/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ConductanceSeries
import PricedGrammars.Countable.ConductanceSeriesModulus
import PricedGrammars.Countable.GreatestFixedPoint

/-!
# The two iterates meet where the conductance series diverges

Under the positive rule floor, at unnormalised shares, let the conductance series diverge at a rule
where the least fixed point is finite. Then the iterates of the charged operator from `∞` and from
`0` have a difference that tends to `0` at that rule.

## Main results

* `CountableSkeleton.tendsto_iterate_top_sub_iterate_zero_of_conductanceSeries_eq_top` — the
  difference of the two iterates at depth `N` tends to `0`, under the positive rule floor, at
  unnormalised shares, at a rule where the conductance series is `∞` and the least fixed point
  finite. The skeleton need not be productive.

## Modeling decisions

* The start `∞` is the constant `⊤`; the difference is the truncated one of `[0, ∞]`.

## Scope

* No rate is stated here. Nothing is said at a rule where the conductance series is finite or the
  least fixed point is `∞`.

## Tags

countable skeleton, conductance series, truncation, least fixed point, greatest fixed point
-/

@[expose] public section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

/-- **Where the conductance series diverges the two iterates meet**: at unnormalised shares under
the positive rule floor, at a rule `R` where the conductance series is `∞` and the least fixed point
is finite, the difference of the `N`-th iterates of the charged operator from `∞` and from `0` tends
to `0`. -/
theorem tendsto_iterate_top_sub_iterate_zero_of_conductanceSeries_eq_top {V : Type*}
    {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞}
    (hm : G.IsUnnormalizedShares m) (hRF : G.HasPositiveRuleFloor γ m) {R : V}
    (hR : G.conductanceSeries γ m R = ⊤) (hfin : G.chargedLfp γ m R ≠ ⊤) :
    Tendsto (fun N => (G.chargedPhiAtShares γ m)^[N] ⊤ R - (G.chargedPhiAtShares γ m)^[N] 0 R)
      atTop (𝓝 0) := by
  have h := ENNReal.Tendsto.sub (tendsto_iterate_top_gfp γ m R)
    (tendsto_iterate_zero_chargedLfp hRF R) (Or.inr hfin)
  rwa [gfp_apply_eq_chargedLfp_of_conductanceSeries_eq_top hm hRF hR, tsub_self] at h

end CountableSkeleton

end PricedGrammars
