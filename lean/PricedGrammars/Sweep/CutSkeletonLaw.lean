/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.CutSkeletonChoice
public import PricedGrammars.Pricing.PricingOutput
import PricedGrammars.Pricing.CutSkeletonChartRadius

/-!
# Subcritical laws on the skeleton chosen by the cut flag

A nonnegative subcritical law on a grammar stays subcritical when read on its priced skeleton
`G.cutIf cut`.

## Main results

* `Skeleton.isSubcriticalLaw_cutIf` — for either value of the flag `cut : Bool`, a
  nonnegative subcritical law on `G` is subcritical on `G.cutIf cut`.

## Modeling decisions

* The law is the same production function on both skeletons; only the skeleton changes.

## Scope

* Subcriticality only; properness and positivity on the skeleton chosen by the cut flag are not
  stated here.

## Tags

sweep, skeleton, subcritical
-/

@[expose] public section

namespace PricedGrammars.Skeleton

open scoped ENNReal Matrix in
/-- A nonnegative subcritical law on the grammar is subcritical on its priced skeleton
`G.cutIf cut`, for either value of the cut flag. -/
theorem isSubcriticalLaw_cutIf {V : Type*} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) (cut : Bool) {Q : G.ProdFun}
    (hQ : ∀ (R : V) (p : G.Production R), (0 : ℝ) ≤ Q R p) (hsub : G.IsSubcriticalLaw Q) :
    (G.cutIf cut).IsSubcriticalLaw Q := by
  cases cut
  · exact hsub
  · exact (G.isSubcriticalLaw_cutGraph_iff hQ).mpr hsub

end PricedGrammars.Skeleton
