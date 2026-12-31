/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Order.FixedPoints

/-!
# The least fixed point of a monotone map against its iterates

For a monotone map `f` on a complete lattice: a point `x` with `f^[k] x ≤ x` for some `k ≥ 1`
lies above the least fixed point, and every iterate `f^[n] ⊥` from the bottom lies below it.

## Main results

* `OrderHom.lfp_le_of_iterate_le` — `0 < k`, `f^[k] x ≤ x`: `lfp f ≤ x`.
* `OrderHom.iterate_bot_le_lfp` — `f^[n] ⊥ ≤ lfp f` for every `n`.

## Modeling decisions

* `f` is an `OrderHom` on a `CompleteLattice`; `lfp` is Mathlib's `OrderHom.lfp`.

## Scope

* Order bounds only; no continuity is assumed and the supremum of the iterates is not
  identified with the least fixed point here.

## Tags

least fixed point, monotone map, iterate, complete lattice
-/

@[expose] public section

noncomputable section



namespace OrderHom

/-- **A finite iterate below a point bounds the least fixed point**: if `f^[k] x ≤ x` with `k ≥ 1`,
then `lfp f ≤ x`. Here `f` is a monotone map on a complete lattice. -/
theorem lfp_le_of_iterate_le {α : Type*} [CompleteLattice α] (f : α →o α) {x : α}
    {k : ℕ} (hk : 0 < k) (h : f^[k] x ≤ x) : OrderHom.lfp f ≤ x := by
  set y := ⨅ m : Fin k, f^[m] x
  have hy : f y ≤ y := le_iInf fun m => by
    rcases Nat.eq_zero_or_pos m.1 with h0 | h0
    · have : f y ≤ f^[k] x := by
        rw [← Nat.sub_add_cancel hk, Function.iterate_succ_apply']
        exact f.monotone (iInf_le (fun m : Fin k => f^[m] x) ⟨k - 1, by omega⟩)
      simp only [h0, Function.iterate_zero, id_eq]
      exact this.trans h
    · obtain ⟨m', hm'⟩ : ∃ m', (m : ℕ) = m' + 1 := ⟨m - 1, by omega⟩
      rw [hm', Function.iterate_succ_apply']
      exact f.monotone (iInf_le (fun m : Fin k => f^[m] x) ⟨m', by omega⟩)
  exact (OrderHom.lfp_le f hy).trans (iInf_le_of_le ⟨0, hk⟩ le_rfl)

/-- The iterates from the bottom lie below the least fixed point, for a monotone map on a complete
lattice. -/
theorem iterate_bot_le_lfp {α : Type*} [CompleteLattice α] (f : α →o α) (n : ℕ) :
    f^[n] ⊥ ≤ OrderHom.lfp f := by
  induction n with
  | zero => exact bot_le
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← OrderHom.map_lfp f]
    exact f.monotone ih


end OrderHom

end
