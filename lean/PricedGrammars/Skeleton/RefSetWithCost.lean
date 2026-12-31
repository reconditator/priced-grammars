/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Skeleton.Basic

/-!
# Productions referencing a rule, and a skeleton with its cost vector replaced

Two combinatorial objects of a `Skeleton`: the set of productions of a rule `R` that
reference a rule `S` (with nonzero multiplicity), and the same skeleton — same rules, productions
and multiplicities — carrying a different nonnegative cost vector `κ`.

## Main definitions

* `refSet` — the productions of `R` that reference `S`;
* `withCost` — the same combinatorics carrying a cost vector.

## Main results

The module states definitions only; it proves no theorem.

## Modeling decisions

* **Productions, not multiplicities.** `refSet G R S` collects the productions `p` of `R` with
  `mult R p S ≠ 0`; how many times `p` references `S` is not recorded.
* **Cost replacement.** `withCost G κ hκ` keeps the production type, its finiteness and the
  multiplicities of `G`, and replaces only the cost vector by `κ`, which must be nonnegative
  (`hκ`). It is the device for statements that vary the cost over a fixed set of rule shapes.

## Scope

No matrix, spectral or fixed-point statement is made in this module.

## Tags

skeleton, production, cost vector
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

open PricedGrammars PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-! ### Productions referencing a rule -/

/-- The productions of `R` that reference `S`. -/
def refSet (R S : V) : Finset (G.Production R) :=
  Finset.univ.filter fun p => G.mult R p S ≠ 0

/-! ### Replacing the cost vector -/

/-- The skeleton with its costs replaced by a nonnegative `κ`; rules, productions and references are
kept. -/
def withCost (κ : ∀ R, G.Production R → ℝ) (hκ : ∀ R p, 0 ≤ κ R p) :
    Skeleton V where
  Production := G.Production
  eFin := G.eFin
  nonempty := fun _ => inferInstance
  mult := G.mult
  cost := κ
  cost_nonneg := hκ

variable {G}

end Skeleton

end PricedGrammars
