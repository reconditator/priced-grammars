/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.ZeroChargeChart

/-!
# The inverse of the chart at a terminal-positive charge

At a charge `γ ≥ 0` that is positive on every production referencing no rule, on a productive
skeleton, the chart read at the fixed point is a bijection from share vectors onto the proper,
strictly positive, subcritical laws, and its inverse is the read-off
`m_p = n_R·Q(p|R)·Γ̄_Q(p)/Γ̄_Q(R)` (`Skeleton.chartInv`). This module states the inverse as one
theorem: for every such law the read-off is a share vector, it prices back to the law, and it is
the only share vector that does.

## Main results

* `ZeroCharge.chartInv_isInverse` — on a productive skeleton at a terminal-positive charge `γ`, for
  a proper, strictly positive, subcritical `Q`: the read-off is a share vector, the chart at the
  fixed point of it is `Q`, and every share vector with chart `Q` is the read-off.

## Modeling decisions

* The shares are the library's normalised ones (summing to the production count at each rule); a
  family of shares up to a positive factor per rule is represented by its normalisation.
* The read-off is the library's `Skeleton.chartInv`, the expected charge `Γ̄_Q` being its
  `expectedCharge`.
* The theorem restates `ZeroCharge.chartAtFixedPoint_chartInv` and
  `ZeroCharge.bijOn_chartAtFixedPoint` as the inverse.

## Scope

Finite skeletons; the charge must be nonnegative and positive on the productions that reference
no rule.
-/

@[expose] public section

namespace PricedGrammars

namespace ZeroCharge

open Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The inverse of the chart.** For a proper, strictly positive, subcritical law `Q` on a
productive skeleton at a terminal-positive charge `γ`, the shares
`m_p = n_R·Q(p|R)·Γ̄_Q(p)/Γ̄_Q(R)` form a share vector, their chart is `Q`, and they are the only
share vector with chart `Q`. -/
theorem chartInv_isInverse {γ Q : G.ProdFun} (hG : G.Productive)
    (hγ : IsTerminalPositive G γ) (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (hsub : G.IsSubcriticalLaw Q) :
    G.IsShareVector (G.chartInv γ Q) ∧ chartAtFixedPoint γ (G.chartInv γ Q) = Q ∧
      ∀ m, G.IsShareVector m → chartAtFixedPoint γ m = Q → m = G.chartInv γ Q := by
  refine ⟨isShareVector_chartInv hG hγ hQ hpos hsub,
    chartAtFixedPoint_chartInv hG hγ hQ hpos hsub, fun m hm h => ?_⟩
  rw [← h, chartInv_chartAtFixedPoint hG hγ hm]

end ZeroCharge

end PricedGrammars

end
