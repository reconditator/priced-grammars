/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Diversity.DiversityPricing
import PricedGrammars.Diversity.DiversityPricingTheory

/-!
# The Diversity export map is positive, the Diversity export vector is at least one, and its charge
lies in `(0,1]`

The export map sends an export vector to the diversity `exp H` of the derivation law of the rows it
prices. Under proper rows every derivation has likelihood in `[0,1]`, so every term of the entropy
family is nonnegative and the diversity is at least one. On a productive skeleton the Diversity rows
at any positive export vector and any share vector are proper, so the export map is at least one
there, and so are the Diversity export vector at any share vector and the Diversity export vector. A
charge is the reciprocal of the product of the exports it references outside its component, raised
to their multiplicities; when those exports are at least one the charge lies in `(0,1]`.

## Main results

* `Skeleton.exportMap_pos`, `Skeleton.exportIter_pos` — the export map lands in the positives at
  every pool (it is an exponential), so every iterate from a positive pool is positive, with no
  hypothesis on the skeleton or the shares.
* `Skeleton.one_le_exportMap` — the export map at a positive export vector and a share vector is at
  least one on a productive skeleton.
* `Skeleton.one_le_diversityExportVectorAt`, `Skeleton.one_le_diversityExportVector` — the Diversity
  export vector at any share vector, and the Diversity export vector, are at least one on a
  productive skeleton.
* `Skeleton.diversityChargeAt_pos_and_le_one`, `Skeleton.diversityCharge_le_one` — the charge at the
  Diversity export vector at any share vector, and the Diversity charge, lie in `(0,1]` on a
  productive skeleton (the second theorem states the upper bound).

## Modeling decisions

* **Pricing coordinates only.** The rows are the pricing output of the cut skeleton at the solved
  charges; the diversity is read from them.
* **Only the referenced exports are asked.** The charge bound asks the exports to be at least one
  only at the rules the production references outside its component; the others enter the count
  below with exponent zero.
* **Two general bounds are other modules' lemmas, used here.** Proper rows have diversity at least
  one (`Skeleton.one_le_derivationDiversity` of `PricedLaw`), and a production whose outside
  references all export at least one has count below at least one and charge in `(0,1]`
  (`Condensation.one_le_below`, `Condensation.charge_pos_and_le_one`, of `Condensation`).

## Scope

Positivity of the export map and its iterates holds on every skeleton. The bounds by one are global
statements: the skeleton is productive. The local form, which asks productivity only of the rules
reachable from a rule, is proved in another module (`Skeleton.one_le_exportMap_of_downClosure`,
`Skeleton.one_le_diversityExportVectorAt_of_downClosure`). Nothing here says when the diversity
equals one.

## Tags

diversity, export map, export vector, charge bound
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-! ### Positivity of the export map -/

/-- The export map is positive: its value at a rule is a diversity, the exponential of an
entropy. No hypothesis on the shares or the pool is needed. -/
theorem exportMap_pos (m : G.ProdFun) (pool : V → ℝ) (R : V) : 0 < G.exportMap m pool R := by
  rw [G.exportMap_apply, G.derivationDiversity_eq]
  exact Real.exp_pos _

/-- Every iterate of the export map from a positive pool is positive. -/
theorem exportIter_pos (m : G.ProdFun) (pool : V → ℝ) (hpool : ∀ S, 0 < pool S) (k : ℕ)
    (R : V) : 0 < G.exportIter m pool k R := by
  induction k with
  | zero => rw [G.exportIter_zero]; exact hpool R
  | succ k _ => rw [G.exportIter_succ]; exact G.exportMap_pos m _ R

/-! ### Lower bounds by one -/

/-- **The export map is at least one** at every positive export vector and share vector, on a
productive skeleton. -/
theorem one_le_exportMap (hG : G.Productive) {pool : V → ℝ}
    (hpool : ∀ S, 0 < pool S) {m : G.ProdFun} (hm : G.IsShareVector m) (R : V) :
    1 ≤ G.exportMap m pool R :=
  G.one_le_derivationDiversity (G.diversityRows_isProperLaw_and_summable hG hpool hm).1 R

/-- **The Diversity export vector at any share vector is at least one**,
on a productive skeleton. -/
theorem one_le_diversityExportVectorAt (hG : G.Productive) {m : G.ProdFun}
    (hm : G.IsShareVector m) (R : V) : 1 ≤ G.diversityExportVectorAt m R := by
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card V = k + 1 :=
    Nat.exists_eq_add_one.mpr (Fintype.card_pos_iff.mpr ⟨R⟩)
  rw [diversityExportVectorAt_eq, hk, exportIter_succ]
  exact G.one_le_exportMap hG (G.exportIter_pos m 1 (fun _ => one_pos) k) hm R

/-- **The Diversity export vector is at least one**, on a productive skeleton. -/
theorem one_le_diversityExportVector (hG : G.Productive) (R : V) :
    1 ≤ G.diversityExportVector R :=
  G.one_le_diversityExportVectorAt hG isShareVector_equalShares R

end Skeleton

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-- **The charge at the Diversity export vector at any share vector lies in `(0,1]`**, on a
productive skeleton. -/
theorem diversityChargeAt_pos_and_le_one (hG : G.Productive) {m : G.ProdFun}
    (hm : G.IsShareVector m) (R : V) (p : G.Production R) :
    0 < G.diversityChargeAt m R p ∧ G.diversityChargeAt m R p ≤ 1 :=
  Condensation.charge_pos_and_le_one G fun S _ _ => G.one_le_diversityExportVectorAt hG hm S

/-- **The Diversity charge is at most one**, on a productive skeleton. -/
theorem diversityCharge_le_one (hG : G.Productive) (R : V) (p : G.Production R) :
    G.diversityCharge R p ≤ 1 :=
  (G.diversityChargeAt_pos_and_le_one hG isShareVector_equalShares R p).2

end Skeleton

end PricedGrammars
