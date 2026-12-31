/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.ExportCharge

/-!
# The export-vector charge is antitone in the export vector, one hop down

The export-vector charge `Condensation.charge` of a production is the reciprocal of the product of
the vector's entries at the references the production makes outside its rule's component. At a
positive vector, raising those entries therefore lowers the charge.

## Main results

* `PricedGrammars.Skeleton.charge_le_charge_of_export_le` — at a positive export vector,
  a larger vector at a production's off-component references charges that production no more.

## Modeling decisions

* **The export vectors.** The comparison is on `Condensation.charge` at two real vectors `e`,
  `e'` indexed by the rules; the smaller vector `e` is positive, and the two are compared only where
  the production makes a reference outside its rule's component.

## Scope

* The statement is about the direct referents of one production: it compares two vectors only at
  the references that production makes, outside its rule's component, and nothing is claimed past
  one hop. It is a claim about this production's charge only, not about the component above as a
  whole.

## Tags

charge, export vector, monotonicity
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Raising a positive export vector one hop down does not raise the charge.** What stands below a
production is a product of the vector's entries at the references that production actually makes
outside its rule's component, so raising those entries raises that product and lowers its
reciprocal.

This is a statement about a **direct** referent of the production and about
nothing else. It is not a claim about the component above as a whole, and nothing is claimed past
one hop. -/
theorem charge_le_charge_of_export_le (G : Skeleton V) (e e' : V → ℝ)
    (he : ∀ S : V, 0 < e S) {R : V} (p : G.Production R)
    (hle : ∀ S : V, S ∉ Condensation.component G R → G.mult R p S ≠ 0 → e S ≤ e' S) :
    Condensation.charge G e' R p ≤ Condensation.charge G e R p := by
  have hbelow : Condensation.below G e R p ≤ Condensation.below G e' R p := by
    refine Finset.prod_le_prod (fun S _ => pow_nonneg (he S).le _) fun S hS => ?_
    rcases eq_or_ne (G.mult R p S) 0 with hm | hm
    · rw [hm, pow_zero, pow_zero]
    · exact pow_le_pow_left₀ (he S).le (hle S (Finset.mem_filter.mp hS).2 hm) _
  rw [Condensation.charge, Condensation.charge, inv_eq_one_div, inv_eq_one_div]
  exact one_div_le_one_div_of_le (Condensation.below_pos G e he R p) hbelow

end Skeleton

end PricedGrammars
