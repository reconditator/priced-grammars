/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Skeleton.ReferenceComponents

/-!
# What stands behind an exit: the off-component product is the whole product

An exit of a rule (`Condensation.IsExit`) is a production referencing nothing in its rule's own
component. For a real vector `e` indexed by the rules, `Condensation.below G e R p` is the product
of `e S ^ c_p(S)` over the rules `S` outside the component of `R`. This module proves that at an
exit it is the whole product of the vector's entries over the production's children. The
statement is about any real vector; nothing in it is specific to the Diversity family, whose
export vector is one such vector.

## Main results

* `PricedGrammars.Skeleton.below_eq_prod_of_isExit` — at an exit the off-component
  product is the whole product, at every real vector.

The criterion that a production making no children is an exit,
`PricedGrammars.Skeleton.isExit_of_forall_mult_eq_zero`, is in
`PricedGrammars.Skeleton.ReferenceComponents`.

## Modeling decisions

* **Exits.** An exit is read through `Condensation.IsExit`; at an exit the omitted in-component
  references carry multiplicity zero, which is why the off-component product is the whole
  product.
* **Over the reals.** The conventions are those of
  `PricedGrammars.DerivationLaw.Entropy.DiversityLedger`: every quantity here is real-valued.

## Scope

* `below_eq_prod_of_isExit` is a statement at exits only; at a production with an in-component
  child nothing is claimed.

## Tags

skeleton, charged base, exit
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### What stands behind an exit -/

/-- **At an exit the off-component product is the whole product.** An exit
references nothing in its own component, so the references the product omits carry
multiplicity zero and contribute the factor one. -/
theorem below_eq_prod_of_isExit (G : Skeleton V) (e : V → ℝ) {R : V}
    {p : G.Production R} (hp : Condensation.IsExit G R p) :
    Condensation.below G e R p = ∏ S : V, e S ^ G.mult R p S := by
  classical
  rw [Condensation.below]
  refine Finset.prod_subset (Finset.filter_subset _ _) fun S _ hS => ?_
  have hmem : S ∈ Condensation.component G R := by
    by_contra hcon
    exact hS (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hcon⟩)
  have hzero : G.mult R p S = 0 := by
    by_contra hne
    exact hp ⟨S, hmem, hne⟩
  rw [hzero, pow_zero]

end Skeleton

end PricedGrammars
