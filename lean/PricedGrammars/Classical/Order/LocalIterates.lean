/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Data.Finset.Defs
public import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Finset.Union

/-!
# The iterates of a local operator read finitely many coordinates

Let an operator `F` on a product read, at the coordinate `i`, only the coordinates of a finite set
`nb i`. Then the `n`-th iterate at `i` is decided by `F` at finitely many coordinates: any operator
with the same values there has the same `n`-th iterate from the same start at `i`.

## Main results

* `Function.iterate_apply_eq_of_eqOn_finset` — a finite set of coordinates that decides the `n`-th
  iterate at `i`, for every start.

## Modeling decisions

* The product is dependent and carries no order. `F` agrees with `F'` at a coordinate `j` when
  `F' x j = F x j` for every `x`. The compared operator `F'` need not be local.

## Scope

* The size of the set is not bounded.
-/

public section

/-- **The iterates of a local operator read finitely many coordinates.** Here `F` reads at each
coordinate `i` only the finitely many coordinates `nb i`; for every `n` and `i` there is a finite
set `A` such that each `F′` agreeing with `F` on `A` has the same `n`-th iterate at `i` as `F`, from
every start. -/
theorem Function.iterate_apply_eq_of_eqOn_finset {ι : Type*} {β : ι → Type*}
    (F : (∀ i, β i) → ∀ i, β i) (nb : ι → Finset ι)
    (hloc : ∀ i (x x' : ∀ i, β i), (∀ j ∈ nb i, x' j = x j) → F x' i = F x i) (n : ℕ) (i : ι) :
    ∃ A : Finset ι, ∀ F' : (∀ i, β i) → ∀ i, β i, (∀ j ∈ A, ∀ x, F' x j = F x j) →
      ∀ x, F'^[n] x i = F^[n] x i := by
  classical
  induction n generalizing i with
  | zero => exact ⟨∅, fun _ _ _ => rfl⟩
  | succ n ih =>
    choose A hA using ih
    refine ⟨insert i ((nb i).biUnion A), fun F' hF' x => ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      hF' i (Finset.mem_insert_self _ _)]
    refine hloc i _ _ fun j hj => hA j F' (fun l hl => hF' l ?_) x
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨j, hj, hl⟩)
