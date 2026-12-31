/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.Moments

/-!
# The implied charge: inverting the production charge at a fixed state

The production charge of a production `p : G.Production R` at a charge `γ` and a state `x` is

    `γ_x(p) = γ_p + Σ_S c_p(S)·x(S)`   (`Skeleton.prodCharge γ x p`).

At a fixed state `x` this is an affine bijection between charges and values through the productions,
whose inverse is the **implied charge**

    `γ^x_w(p) = w_p − Σ_S c_p(S)·x(S)`   (`Skeleton.impliedCharge x w`):

the charge that a production must carry for its production charge at `x` to equal a prescribed value
`w_p`.

## Main definitions

* `Skeleton.impliedCharge` — the implied charge of values `w` through the productions at the state
  `x`.

## Main results

* `prodCharge_impliedCharge` — the production charge of the implied charge is the prescribed value.
* `impliedCharge_prodCharge` — the implied charge of the production charge of `γ` is `γ`.

## Modeling decisions

The state `x` and the values `w` through the productions are unconstrained real-valued
functions; no positivity, normalization or fixed-point hypothesis enters the definition.
The charge is indexed exactly as in `prodCharge` (`∀ R, G.Production R → ℝ`), so the two maps
compose without reindexing.

## Scope

This file is the pointwise algebra of one affine map and its inverse; it says nothing about
whether the implied charge makes `x` a fixed point of the charge-general charged operator.
In particular the round trip `impliedCharge_prodCharge` holds at every `x`, fixed point or not:
the fixed-point property of `x` plays no role in it.

## Tags

skeleton, charge, production charge, inverse
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- **The implied charge** `γ^x_w(p) = w_p − Σ_S c_p(S)·x(S)`: the charge at which the production
charge of `p` at the state `x` equals the prescribed value `w_p` (the argument `Γp`). -/
noncomputable def impliedCharge (x : V → ℝ) (Γp : ∀ R, G.Production R → ℝ) : ∀ R, G.Production R → ℝ
    :=
  fun R p => Γp R p - ∑ S, (G.mult R p S : ℝ) * x S

/-- **Inverse identity.** The production charge of the implied charge at `x` is the prescribed
value through the production. -/
theorem prodCharge_impliedCharge (x : V → ℝ) (Γp : ∀ R, G.Production R → ℝ) {R : V} (p :
    G.Production
    R) :
    G.prodCharge (G.impliedCharge x Γp) x p = Γp R p := by
  simp only [prodCharge, impliedCharge, sub_add_cancel]

/-- **Round trip.** The implied charge at `x` of the production charge of `γ` at `x` is `γ`. -/
theorem impliedCharge_prodCharge (γ : ∀ R, G.Production R → ℝ) (x : V → ℝ) :
    G.impliedCharge x (fun _R p => G.prodCharge γ x p) = γ := by
  funext R p
  simp only [impliedCharge, prodCharge, add_sub_cancel_right]

end Skeleton

end PricedGrammars
