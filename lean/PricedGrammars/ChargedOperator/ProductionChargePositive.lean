/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module
public import PricedGrammars.ChargedOperator.Moments


/-!
# A positive charge keeps the production charge positive

The production charge of a production `p` of rule `R` at a state `x` is `prodCharge γ x p`: its
charge `γ_p` plus the state summed over the production's children with multiplicity. When every
production is charged, `γ_p > 0`, the production charge is strictly positive at every nonnegative
state. This is the property that keeps the charged operator's production charges away from `0` along
any sequence of nonnegative states.

## Main results

* `Skeleton.prodCharge_pos_of_pos_charge` — if `γ_p > 0` for every production and
  `x ≥ 0` coordinatewise, then `prodCharge γ x p > 0` for every production `p`.

## Modeling decisions

* **A charge is any real function on productions**; the positivity of every production's
  charge is the one hypothesis, and the state is only required to be nonnegative.

## Scope

* The charge must be **strictly positive on every production**; a nonnegative function in
  place of the charge that vanishes somewhere is not covered.
* No statement about the charged operator's iterates, its supersolutions or its fixed
  points is made in this module.

## Tags

skeleton, charge, production charge, positivity
-/

@[expose] public section

open scoped BigOperators Topology

open Filter

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {H : Skeleton V}

/-! ### The production charge at a positive charge -/

section Descent

variable {γ γ' : ∀ R, H.Production R → ℝ} {x y x₀ : V → ℝ}

/-- A charge that is positive on every production makes the production charge positive
at every nonnegative state. -/
lemma prodCharge_pos_of_pos_charge (hγ : ∀ (R : V) (p : H.Production R), 0 < γ R p)
    (hx : ∀ S, 0 ≤ x S) {R : V} (p : H.Production R) :
    0 < H.prodCharge γ x p := by
  simp only [prodCharge]
  exact add_pos_of_pos_of_nonneg (hγ R p)
    (Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hx S))

end Descent

end Skeleton

end PricedGrammars
