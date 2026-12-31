/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The `(ln n)/n` penalty decays

A model-selection score that adds a penalty proportional to `(ln n)/n`, in the sample size `n`,
approaches the unpenalised score as the sample grows, because that penalty tends to zero. This file
records the decay.

## Main results

* `tendsto_log_div_natCast` — `(ln n)/n → 0` as `n → ∞` over the natural numbers.

## Modeling decisions

* The sample size is a natural number `n`, cast to `ℝ`; `ln` is the natural logarithm.
  At `n = 0` the quotient is the junk value `0`, which does not affect the limit.

## Scope

* Only the limit is stated: no rate of convergence and no threshold `n` is given.
* No score, coding rate or selection rule is defined here; the statement is the decay of the
  penalty factor alone.

## Tags

data rate, model selection, penalty
-/

@[expose] public section

open scoped BigOperators Topology

namespace Real

open Filter

/-! ### The penalty -/

/-- **The `(ln n)/n` penalty decays.** -/
theorem tendsto_log_div_natCast :
    Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) :=
  (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop

end Real
