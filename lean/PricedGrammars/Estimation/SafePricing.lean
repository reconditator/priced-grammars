/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Estimation.ShareEstimators
public import PricedGrammars.Pricing.ChartCoordinates

/-!
# Pricing safely, and pricing by the support mask

What a caller asks of a charge and a share vector before an output is used, as two predicates. A
share vector prices *safely* when the solve from zero is a fixed point and the rows it gives are a
proper, strictly positive, subcritical law. A closed share vector, some of whose shares may be zero,
prices *by its mask* when its support is a kept set, the grammar masked to the support is productive
and solved, and the re-priced output is a proper, subcritical law, strictly positive on the support.
Both are read on the grammar itself or on its cut skeleton (`Skeleton.cutIf`).

## Main definitions

* `Skeleton.PricesSafely` — the solve from zero is a fixed point, and the drawn rows are proper,
  strictly positive and subcritical.
* `Skeleton.PricesByMask` — the same through the support mask of a closed share vector.

## Main results

* `Skeleton.pricesSafely_false` — on the grammar itself, pricing safely says that the grammar's
  solve from zero is a fixed point and that its chart is proper, strictly positive and subcritical.

## Modeling decisions

* The Boolean `cut` selects the priced skeleton: the grammar at `false`, its cut skeleton at `true`;
  the law is read on the grammar in both cases.
* Predicates on built objects: nothing is installed by them, and no hypothesis on `γ` or `m` is part
  of them.

## Scope

Definitions. That the drawn rows at a share vector of an admissible grammar are proper, strictly
positive and subcritical is proved with the pricing theory (`Skeleton.drawnChart_safe`), not here.

## Tags

pricing output, share vector, support mask, subcritical law
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Prices safely** on the priced skeleton at a charge `γ` and shares `m`: the from-zero solve is
a nonnegative fixed point of the charged operator, and the drawn rows are proper, strictly positive
and subcritical on `G`. -/
def PricesSafely (G : Skeleton V) (cut : Bool) (γ m : G.ProdFun) : Prop :=
  (G.cutIf cut).IsNonnegFixedPoint γ m ((G.cutIf cut).chargedLfp γ m) ∧
    G.IsProperLaw (G.drawnChart cut γ m) ∧ G.IsPositiveLaw (G.drawnChart cut γ m) ∧
    G.IsSubcriticalLaw (G.drawnChart cut γ m)

/-- **Prices by its mask** at a charge `γ`, for a closed share vector `m`: the support mask is a
kept set of the priced skeleton and the grammar masked to it is productive, the from-zero solve of
the mask is a nonnegative fixed point, and the re-priced output (the chart's) is proper, strictly
positive on the support and subcritical on `G`. -/
def PricesByMask (G : Skeleton V) (cut : Bool) (γ m : G.ProdFun) : Prop :=
  ∃ hK : (G.cutIf cut).IsKeptSet ((G.cutIf cut).supportMask m),
    ((G.cutIf cut).maskSub ((G.cutIf cut).supportOf m hK)).Productive ∧
    ((G.cutIf cut).maskSub ((G.cutIf cut).supportOf m hK)).IsNonnegFixedPoint
      ((G.cutIf cut).maskCharge γ ((G.cutIf cut).supportOf m hK))
      ((G.cutIf cut).maskSubShares ((G.cutIf cut).supportOf m hK)
        ((G.cutIf cut).faceShares m hK))
      ((G.cutIf cut).repricedChargedLfp γ m) ∧
    G.IsProperLaw ((G.cutIf cut).repricedOutput γ m) ∧
    (∀ R (p : G.Production R), 0 < m R p → 0 < (G.cutIf cut).repricedOutput γ m R p) ∧
    G.IsSubcriticalLaw ((G.cutIf cut).repricedOutput γ m)

/-- **Pricing safely on the grammar itself**: at `cut = false` the solve and the rows are those of
`G`: the solve from zero is a fixed point and the chart is proper, strictly positive and
subcritical. -/
theorem pricesSafely_false (G : Skeleton V) (γ m : G.ProdFun) :
    G.PricesSafely false γ m ↔
      G.IsNonnegFixedPoint γ m (G.chargedLfp γ m) ∧ G.IsProperLaw (G.chart γ m) ∧
        G.IsPositiveLaw (G.chart γ m) ∧ G.IsSubcriticalLaw (G.chart γ m) :=
  Iff.rfl

end Skeleton

end PricedGrammars
