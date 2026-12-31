/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.NonRadicalEqualSharesWitness
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# The Galois group of the two quintics is the symmetric group on five letters

The solved-charge quintics `nonRadicalPoly` (equal shares, charges `(4,1)`, `(2,2,2)`) and
`unitPoly` (all charges one) are irreducible over `ℚ` of degree five with exactly three real
roots; hence their Galois groups over `ℚ` are isomorphic to `Equiv.Perm (Fin 5)`.

## Main results

* `NonRadical.galois_equiv_perm_of_five` — an irreducible rational quintic with three real roots
  has Galois group `S₅`.
* `NonRadical.nonRadicalPoly_gal_equiv_perm`, `NonRadical.unitPoly_gal_equiv_perm` — the two
  quintics.

## Modeling decisions

* The Galois group is Mathlib's `Polynomial.Gal` over `ℚ`; "isomorphic" is a `MulEquiv`.

## Scope

The general quintic statement and the two quintics of this family; no statement about other
grammars.

## Tags

witness, Galois group, symmetric group, quintic
-/

@[expose] public section

namespace PricedGrammars

namespace NonRadical

open Polynomial

/-- An irreducible rational quintic with exactly three real roots has Galois group `S₅`. -/
theorem galois_equiv_perm_of_five {p : ℚ[X]} (hirr : Irreducible p) (hdeg : p.natDegree = 5)
    (hreal : Fintype.card (p.rootSet ℝ) = 3) :
    Nonempty (p.Gal ≃* Equiv.Perm (Fin 5)) := by
  have hc : Fintype.card (p.rootSet ℂ) = 5 := by
    rw [card_rootSet_eq_natDegree hirr.separable (IsAlgClosed.splits _), hdeg]
  have hb := Polynomial.Gal.galActionHom_bijective_of_prime_degree' hirr
    (by rw [hdeg]; norm_num) (by rw [hreal, hc]; norm_num) (by rw [hreal, hc]; norm_num)
  exact ⟨(MulEquiv.ofBijective _ hb).trans
    (Equiv.permCongrHom (Fintype.equivFinOfCardEq hc))⟩

/-- **The Galois group of the quintic `nonRadicalPoly` is `S₅`.** -/
theorem nonRadicalPoly_gal_equiv_perm :
    Nonempty (nonRadicalPoly.Gal ≃* Equiv.Perm (Fin 5)) :=
  galois_equiv_perm_of_five irreducible_nonRadicalPoly natDegree_nonRadicalPoly
    card_rootSet_nonRadicalPoly.1

/-- **The Galois group of the all-charges-one quintic is `S₅`.** -/
theorem unitPoly_gal_equiv_perm :
    Nonempty (unitPoly.Gal ≃* Equiv.Perm (Fin 5)) :=
  galois_equiv_perm_of_five irreducible_unitPoly natDegree_unitPoly card_rootSet_unitPoly.1

end NonRadical

end PricedGrammars

end
