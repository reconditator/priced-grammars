/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ConductanceSeries
import PricedGrammars.Countable.ConductanceSeriesModulus
import PricedGrammars.Countable.GreatestFixedPointAgreement

/-!
# Values of the fixed points of the charged operator

On a countable skeleton, at a charge `γ` and shares `m`, the charged operator
`Φ = G.chargedPhiAtShares γ m` acts on vectors in `[0, ∞]`. Two readings of its fixed points:
where `Φ` sends the top vector to itself, its greatest fixed point is the top vector; and at a rule
where the conductance series diverges (unnormalised shares, the positive rule floor), every fixed
point takes there the value of the least fixed point `Γ̄ = G.chargedLfp γ m`.

## Main results

- `CountableSkeleton.gfp_chargedPhiAtShares_eq_top_of_apply_top`: if `Φ ⊤ = ⊤` then
  `OrderHom.gfp Φ = ⊤`; no hypothesis on the skeleton, the charge or the shares.
- `CountableSkeleton.apply_eq_chargedLfp_of_conductanceSeries_eq_top`: at unnormalised shares under
  the positive rule floor, at a rule `R` where the conductance series is `⊤`, every fixed point
  `x` of `Φ` has `x R = Γ̄(R)`.

## Modeling decisions

- A fixed point is any `x : V → ℝ≥0∞` with `Φ x = x`; no positivity or finiteness is asked of it,
  so the second result covers every fixed point, solved charges and the value `⊤` included.
- The second result reads the greatest fixed point's value at `R` from
  `gfp_apply_eq_chargedLfp_of_conductanceSeries_eq_top` and places every fixed point between the
  least and the greatest one (`chargedLfp_le_and_le_gfp`).

## Scope

- The second result is a statement at the one rule `R` where the series diverges; at other rules
  nothing is said here about the fixed points.
- The converse of the first result (`OrderHom.gfp Φ = ⊤` forcing `Φ ⊤ = ⊤`) is not stated here.

## Tags

greatest fixed point, least fixed point, conductance series, countable skeleton
-/

@[expose] public section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞}

/-- **The greatest fixed point is the top vector when the operator fixes the top vector**: if
`Φ ⊤ = ⊤` then `OrderHom.gfp Φ = ⊤`. -/
theorem gfp_chargedPhiAtShares_eq_top_of_apply_top (h : G.chargedPhiAtShares γ m ⊤ = ⊤) :
    OrderHom.gfp (G.chargedPhiAtShares γ m) = ⊤ :=
  top_unique (OrderHom.le_gfp _ h.ge)

/-- **Where the conductance series diverges, every fixed point takes the least fixed point's
value**: at unnormalised shares under the positive rule floor, if the conductance series is `⊤`
at `R`, then every fixed point `x` of the charged operator has `x R = Γ̄(R)`. -/
theorem apply_eq_chargedLfp_of_conductanceSeries_eq_top (hm : G.IsUnnormalizedShares m)
    (hRF : G.HasPositiveRuleFloor γ m) {R : V} (hR : G.conductanceSeries γ m R = ⊤)
    {x : V → ℝ≥0∞} (hx : G.chargedPhiAtShares γ m x = x) :
    x R = G.chargedLfp γ m R :=
  le_antisymm
    (((chargedLfp_le_and_le_gfp hx).2 R).trans_eq
      (gfp_apply_eq_chargedLfp_of_conductanceSeries_eq_top hm hRF hR))
    ((chargedLfp_le_and_le_gfp hx).1 R)

end CountableSkeleton

end PricedGrammars
