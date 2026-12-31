/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Order.UpperLower.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Set.Finite.Range
import Mathlib.Order.Interval.Set.Nat

/-!
# Injective indexings whose range is an initial segment

An injective map `f : α → ℕ` whose range is closed downward (a lower set: with an index, every
smaller index is also taken) numbers the elements of `α` without gaps. Its range is then the
initial segment `{0, …, |α| − 1}` when `α` is finite, and all of `ℕ` when `α` is infinite.

## Main results

* `Order.range_eq_Iio_natCard` — on a finite type, an injective map to `ℕ` with a downward
  closed range has range `Set.Iio (Nat.card α)`.
* `Order.surjective_of_isLowerSet_range` — on an infinite type, an injective map to `ℕ` with a
  downward closed range is surjective.

## Modeling decisions

* **Downward closure is Mathlib's `IsLowerSet`.** The hypothesis is `IsLowerSet (Set.range f)`;
  `isLowerSet_iff_forall_lt` turns it into the strict form "every index below a taken index is
  taken".
* **The count is `Nat.card`.** On a finite type it is the number of elements; no `Fintype`
  instance is required.

## Scope

* Only the two cardinality cases are treated; no order-preservation of `f` is assumed or proved.
* The lower sets of `ℕ` are classified by Mathlib (`IsLowerSet.eq_univ_or_Iio`); the results here
  read that classification through the cardinality of the domain.

## Tags

injective, lower set, initial segment, enumeration, surjective
-/

@[expose] public section

namespace Order

/-- **A gapless injective indexing of a finite type takes the first `|α|` values.** An injective
map `f : α → ℕ` on a finite type whose range is a lower set has range `{0, …, |α| − 1}`. -/
theorem range_eq_Iio_natCard {α : Type*} [Finite α] {f : α → ℕ} (hf : Function.Injective f)
    (hlow : IsLowerSet (Set.range f)) : Set.range f = Set.Iio (Nat.card α) := by
  rcases hlow.eq_univ_or_Iio with h | ⟨a, h⟩
  · exact absurd (h ▸ Set.finite_range f : (Set.univ : Set ℕ).Finite) Set.infinite_univ
  · rw [h, ← Set.ncard_range_of_injective hf, h, Set.ncard_Iio_nat]

/-- **A gapless injective indexing of an infinite type is onto `ℕ`.** An injective map
`f : α → ℕ` on an infinite type whose range is a lower set is surjective. -/
theorem surjective_of_isLowerSet_range {α : Type*} [Infinite α] {f : α → ℕ}
    (hf : Function.Injective f) (hlow : IsLowerSet (Set.range f)) : Function.Surjective f := by
  rcases hlow.eq_univ_or_Iio with h | ⟨a, h⟩
  · exact Set.range_eq_univ.mp h
  · have hfin : Finite (Set.range f) := by
      rw [h]
      exact (Set.finite_lt_nat a).to_subtype
    have : Finite α := Finite.of_injective _ (Set.rangeFactorization_injective.mpr hf)
    exact absurd this (not_finite_iff_infinite.mpr ‹Infinite α›)

end Order
