/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Data.Fintype.Sigma
public import PricedGrammars.Skeleton.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# The product over the references, regrouped

For a vector `Z` on the rules and a production `p`, the product `∏_S Z(S)^{c_p(S)}` over the rules
equals the product of `Z` over the production's references. This is the form in which an
eigenfunction of an additive tilt is read over the references of a production.

## Main results

* `OffspringProduct.prod_pow_mult` — the product over the rules of a vector raised to a production's
  multiplicities, read over the index type of its references.

## Modeling decisions

* `Z` is an arbitrary real vector; no positivity or eigenfunction property is assumed.

## Scope

* An algebraic identity only; no tilt of a derivation law is defined or bounded here.

## Tags

references, product, exponential tilt
-/

@[expose] public section

namespace PricedGrammars.OffspringProduct

section

open PricedGrammars.Skeleton
variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- The product over the rules of a vector raised to a production's multiplicities, read over the
index type of its references. -/
theorem prod_pow_mult (Z : V → ℝ) {R : V} (p : G.Production R) :
    (∏ S : V, Z S ^ G.mult R p S)
      = ∏ c : Σ S : V, Fin (G.mult R p S), Z c.1 := by
  rw [Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun S _ => by simp

end

end PricedGrammars.OffspringProduct
