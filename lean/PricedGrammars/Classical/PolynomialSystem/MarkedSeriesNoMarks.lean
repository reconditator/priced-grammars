/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.PolynomialSystem.MarkedSeries

/-!
# The marked least solution with no marks

When every monomial of a monotone polynomial system carries the mark count zero, the formal least
solution of the marked system is the constant one at every coordinate at which the least solution of
the system is one.

## Main results

* `MonotonePolySystem.markedLeastSolution_eq_one_of_mark_eq_zero` — at mark counts all zero, the
  formal least solution is `1` at a coordinate where the least solution of the system is `1`.

## Modeling decisions

* The mark counts are a function on the monomials of every coordinate, as in
  `MonotonePolySystem.markedEval`.

## Scope

* Only the constant zero mark count is treated.

## Tags

polynomial system, least solution, marked series
-/

@[expose] public section

namespace MonotonePolySystem

variable {V : Type*} [Fintype V] {F : MonotonePolySystem V}

omit [Fintype V] in
/-- No coordinate is emitting when every mark count is zero. -/
theorem not_isEmitting_of_mark_eq_zero {m : (R : V) → F.Monomial R → ℕ} (hm : ∀ R k, m R k = 0)
    (R : V) : ¬ F.IsEmitting m R := by
  intro h
  induction h with
  | marked k _ hk => exact absurd (hm _ k) hk.ne'
  | child _ _ _ _ ih => exact ih

/-- **With no marks the formal least solution is `1`** at every coordinate at which the least
solution of the system is `1`. -/
theorem markedLeastSolution_eq_one_of_mark_eq_zero {m : (R : V) → F.Monomial R → ℕ}
    (hm : ∀ R k, m R k = 0) {R : V} (h1 : F.leastSolution R = 1) :
    F.markedLeastSolution m R = 1 :=
  markedLeastSolution_eq_one_of_not_isEmitting (not_isEmitting_of_mark_eq_zero hm R) h1

end MonotonePolySystem
