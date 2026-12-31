/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Size profiles of an offspring family

A size profile of an offspring family (the subtrees hanging below one node, one per reference)
indexed by a finite type `ι` is a map `ι → ℕ` with a prescribed total
`m`. Each of its values is at most `m`, so the profiles embed into the maps `ι → Fin (m + 1)`.

## Main results

* `OffspringProfile.lt_succ_of_profile` — every member of a size profile totalling `m` is at most
  `m`.
* `OffspringProfile.injective_profileFin` — the size profiles totalling `m` embed into the maps
  `ι → Fin (m + 1)`.

## Modeling decisions

* A profile is a subtype `{f : ι → ℕ // ∑ i, f i = m}`; `ι` is any finite type.

## Scope

* Counting facts only; no bound on the number of profiles beyond the embedding is stated.

## Tags

enumeration, size profile, offspring
-/

@[expose] public section

namespace PricedGrammars.OffspringProfile

section

variable {ι : Type*} [Fintype ι]

/-- Every member of a size profile totalling `m` is at most `m`. -/
theorem lt_succ_of_profile (m : ℕ) (f : {f : ι → ℕ // ∑ i, f i = m}) (i : ι) :
    f.val i < m + 1 :=
  Nat.lt_succ_of_le (le_trans (Finset.single_le_sum (f := f.val) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)) (le_of_eq f.property))

/-- **The size profiles of an offspring family are at most the maps into the sizes they may
take.** -/
theorem injective_profileFin (m : ℕ) :
    Function.Injective fun (f : {f : ι → ℕ // ∑ i, f i = m}) (i : ι) =>
      (⟨f.val i, lt_succ_of_profile m f i⟩ : Fin (m + 1)) := by
  intro f f' hff
  refine Subtype.ext (funext fun i => ?_)
  simpa [Fin.ext_iff] using congrFun hff i

end

end PricedGrammars.OffspringProfile
