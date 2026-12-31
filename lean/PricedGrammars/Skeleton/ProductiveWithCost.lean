/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Skeleton.ProductiveDepth
public import PricedGrammars.Skeleton.RefSetWithCost

/-!
# Productivity does not see the costs

`Skeleton.withCost G κ hκ` keeps the productions and multiplicities of a skeleton
`G` and replaces its costs by a nonnegative cost vector `κ`. Productivity is defined from the
productions and multiplicities alone, so it transfers from `G` to every re-costed skeleton. This is
the uniformity in the cost vector that a cost-independent fence on the mean matrix of the
`κ`-costed harmonic system reads.

## Main results

* `Skeleton.productive_withCost` — if `G` is productive, so is `withCost G κ hκ`, for every
  nonnegative cost vector `κ`.

## Modeling decisions

* The cost vector is varied through `Skeleton.withCost`, which keeps `Production` and `mult`;
  nonnegativity of `κ` is the hypothesis `withCost` itself asks.

## Scope

* Only the transfer of productivity is proved here. No spectral bound on a mean matrix, no
  closed-form fence and no statement uniform in the cost vector beyond productivity is made in
  this module.

## Tags

fence, productivity, cost vector
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

open PricedGrammars PricedGrammars.Skeleton
open PricedGrammars.Skeleton
open PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Uniformity in the cost vector -/

omit [DecidableEq V] in
/-- **Productivity does not see the costs.** `withCost` keeps `Production` and
`mult`, which is everything the productive set is defined from. -/
theorem productive_withCost {G : Skeleton V} (hG : G.Productive)
    (κ : ∀ R, G.Production R → ℝ) (hκ : ∀ R p, 0 ≤ κ R p) :
    (withCost G κ hκ).Productive := by
  intro R
  induction hG R with
  | step p _ ih => exact IsProductive.step p fun S hS => ih S hS

end Skeleton

end PricedGrammars
