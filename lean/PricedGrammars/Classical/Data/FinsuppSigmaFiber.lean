/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators

/-!
# Counting the copies of a finitely supported multiplicity over a fibre

A finitely supported `t : X →₀ ℕ` lists `t x` copies `(x, i)`, `i < t x`, of each `x` in its
support. For a map `g : X → Y` the copies whose `x` lies over `c` are `(t.mapDomain g)(c)` in
number.

## Main results

* `Finsupp.card_sigma_filter_eq_mapDomain` — the copies over `c` number `(t.mapDomain g)(c)`.

## Modeling decisions

* The copies are the finite type `Σ x : t.support, Fin (t x)`.

## Scope

* A cardinality identity only.

## Tags

finitely supported function, mapDomain, cardinality, sigma type
-/

@[expose] public section

noncomputable section



namespace Finsupp

/-- **The fibre of the copies over a value**: the pairs `(x, i)`, `x` in the support of `t` and
`i < t x`, with `g x = c` are `(t.mapDomain g)(c)` in number. -/
theorem card_sigma_filter_eq_mapDomain {X Y : Type*} [DecidableEq Y] (t : X →₀ ℕ) (g : X → Y)
    (c : Y) :
    (Finset.univ.filter fun w : Σ x : t.support, Fin (t x) => g w.1.1 = c).card =
      t.mapDomain g c := by
  rw [Finset.card_filter, Fintype.sum_sigma, Finsupp.mapDomain,
    Finsupp.sum_apply, Finsupp.sum, ← Finset.sum_coe_sort t.support]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finsupp.single_apply]
  split_ifs <;> simp


end Finsupp

end
