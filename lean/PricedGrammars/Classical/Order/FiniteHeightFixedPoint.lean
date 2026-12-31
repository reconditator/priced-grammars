/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Order.FixedPoints
public import Mathlib.Order.KrullDimension
import Mathlib.Order.CompleteLatticeIntervals

/-!
# Kleene iteration in a lattice of finite height

For a monotone map `f` on a complete lattice, the iterates `f^[k] ⊥` increase and the iterates
`f^[k] ⊤` decrease. As soon as one step changes nothing, the iterate is the least (respectively
greatest) fixed point. In a lattice whose strict chains have at most `n` steps (Krull dimension at
most `n`) the iterates must stop changing within `n` steps, so `f^[n] ⊥ = lfp f` and
`f^[n] ⊤ = gfp f`; with only a chain condition the iterates still reach the fixed point after
finitely many steps. No continuity of `f` is assumed.

## Main results

* `Order.exists_le_eq_succ_of_monotone_of_krullDim_le` — a monotone sequence in an order of Krull
  dimension at most `n` repeats a value at some step `k ≤ n`;
* `OrderHom.iterate_bot_eq_lfp_of_iterate_succ_eq`,
  `OrderHom.iterate_top_eq_gfp_of_iterate_succ_eq` — once an iterate from `⊥` (from `⊤`) is
  unchanged by one more step, it and every later iterate is the least (greatest) fixed point;
* `OrderHom.iterate_bot_eq_lfp_of_krullDim_le`, `OrderHom.iterate_top_eq_gfp_of_krullDim_le` — in
  a complete lattice of Krull dimension at most `n`, `f^[n] ⊥ = lfp f` and `f^[n] ⊤ = gfp f`;
* `OrderHom.exists_iterate_bot_eq_lfp`, `OrderHom.exists_iterate_top_eq_gfp` — under the ascending
  (descending) chain condition some finite iterate from `⊥` (from `⊤`) is the least (greatest)
  fixed point.
* `MonotoneOn.exists_isFixedPt_of_monotoneOn_Icc` — Knaster–Tarski on an order interval: a map
  monotone on `[a, b]`, `a ≤ b`, in a conditionally complete lattice and mapping `[a, b]` into
  itself has a fixed point there.

## Modeling decisions

* Finite height is expressed through Mathlib's `Order.krullDim` (the supremum of the sizes of
  strict chains, in `WithBot ℕ∞`), compared with a natural number `n`; any `n` at least the
  height may be used.
* The chain conditions are Mathlib's `WellFoundedGT` (ascending) and `WellFoundedLT` (descending).

## Scope

The interval form of Knaster–Tarski gives existence only, with no iteration count. Only iteration
from `⊥` and from `⊤` is treated, not from an arbitrary pre- or post-fixed point.
The bound `n` is the Krull dimension; no map attaining it is exhibited, so no sharpness is
proved, and no bound in terms of the map is given. The chain-condition forms give existence of a
stopping step, without a bound.

## References

* B. A. Davey, H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, 2002, ch. 8.
* F. Nielson, H. R. Nielson, C. Hankin, *Principles of Program Analysis*, Springer, 1999,
  Appendix A.

## Tags

Kleene iteration, fixed point, finite height, Knaster–Tarski, chain condition
-/

@[expose] public section

namespace Order

variable {α : Type*} [PartialOrder α]

/-- **A monotone sequence in an order of finite height repeats.** If every strict chain of `α` has
at most `n` steps, a monotone sequence `u` satisfies `u (k + 1) = u k` for some `k ≤ n`. -/
theorem exists_le_eq_succ_of_monotone_of_krullDim_le {u : ℕ → α} (hu : Monotone u) {n : ℕ}
    (h : krullDim α ≤ n) : ∃ k ≤ n, u (k + 1) = u k := by
  by_contra hne
  push Not at hne
  have hlt : ∀ k ≤ n, u k < u (k + 1) := fun k hk =>
    lt_of_le_of_ne (hu k.le_succ) (hne k hk).symm
  let p : LTSeries α := LTSeries.mk (n + 1) (fun i => u i) (Fin.strictMono_iff_lt_succ.2
    fun i => by simpa using hlt i (Nat.lt_succ_iff.1 i.2))
  have h1 := LTSeries.length_le_krullDim p
  have h2 : ((n + 1 : ℕ) : WithBot ℕ∞) ≤ n := h1.trans h
  exact absurd (by exact_mod_cast h2 : n + 1 ≤ n) (by omega)

end Order

namespace OrderHom

variable {α : Type*} [CompleteLattice α] (f : α →o α)

/-- **Kleene iteration stops when stable, from `⊥`.** For a monotone map on a complete lattice, if
one more step leaves the `k`-th iterate from `⊥` unchanged, then every iterate from the `k`-th on is
the least fixed point. -/
theorem iterate_bot_eq_lfp_of_iterate_succ_eq {k : ℕ} (hk : f^[k + 1] ⊥ = f^[k] ⊥) {m : ℕ}
    (hm : k ≤ m) : f^[m] ⊥ = lfp f := by
  have hlow : ∀ j, f^[j] ⊥ ≤ lfp f := by
    intro j
    induction j with
    | zero => exact bot_le
    | succ j ih =>
      rw [Function.iterate_succ_apply', ← f.map_lfp]
      exact f.monotone ih
  have hfix : f^[k] ⊥ = lfp f := by
    refine le_antisymm (hlow k) (lfp_le f ?_)
    rw [← Function.iterate_succ_apply' f k ⊥, hk]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [add_comm, Function.iterate_add_apply, hfix]
  exact Function.iterate_fixed f.map_lfp j

/-- **Kleene iteration stops when stable, from `⊤`.** For a monotone map on a complete lattice, if
one more step leaves the `k`-th iterate from `⊤` unchanged, then every iterate from the `k`-th on is
the greatest fixed point. -/
theorem iterate_top_eq_gfp_of_iterate_succ_eq {k : ℕ} (hk : f^[k + 1] ⊤ = f^[k] ⊤) {m : ℕ}
    (hm : k ≤ m) : f^[m] ⊤ = gfp f := by
  have hlow : ∀ j, gfp f ≤ f^[j] ⊤ := by
    intro j
    induction j with
    | zero => exact le_top
    | succ j ih =>
      rw [Function.iterate_succ_apply', ← f.map_gfp]
      exact f.monotone ih
  have hfix : f^[k] ⊤ = gfp f := by
    refine le_antisymm (le_gfp f ?_) (hlow k)
    rw [← Function.iterate_succ_apply' f k ⊤, hk]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [add_comm, Function.iterate_add_apply, hfix]
  exact Function.iterate_fixed f.map_gfp j

/-- **Kleene iteration in finite height, least fixed point.** In a complete lattice whose strict
chains have at most `n` steps, the `n`-th iterate of a monotone map from `⊥` is its least fixed
point. -/
theorem iterate_bot_eq_lfp_of_krullDim_le {n : ℕ} (h : Order.krullDim α ≤ n) :
    f^[n] ⊥ = lfp f := by
  obtain ⟨k, hk, hstab⟩ := Order.exists_le_eq_succ_of_monotone_of_krullDim_le
    (f.monotone.monotone_iterate_of_le_map (bot_le : ⊥ ≤ f ⊥)) h
  exact f.iterate_bot_eq_lfp_of_iterate_succ_eq hstab hk

/-- **Kleene iteration in finite height, greatest fixed point.** In a complete lattice whose strict
chains have at most `n` steps, the `n`-th iterate of a monotone map from `⊤` is its greatest fixed
point. -/
theorem iterate_top_eq_gfp_of_krullDim_le {n : ℕ} (h : Order.krullDim α ≤ n) :
    f^[n] ⊤ = gfp f := by
  have hanti := f.monotone.antitone_iterate_of_map_le (le_top : f ⊤ ≤ ⊤)
  have hmono : Monotone (fun j => OrderDual.toDual (f^[j] ⊤) : ℕ → αᵒᵈ) :=
    fun _ _ hij => hanti hij
  have h' : Order.krullDim αᵒᵈ ≤ n := by rw [Order.krullDim_orderDual]; exact h
  obtain ⟨k, hk, hstab⟩ := Order.exists_le_eq_succ_of_monotone_of_krullDim_le hmono h'
  exact f.iterate_top_eq_gfp_of_iterate_succ_eq (OrderDual.toDual.injective hstab) hk

/-- **Kleene iteration under the ascending chain condition.** If a complete lattice `α` has no
infinite strictly ascending chain, some finite iterate of a monotone map from `⊥` is its least fixed
point. -/
theorem exists_iterate_bot_eq_lfp [WellFoundedGT α] : ∃ n, f^[n] ⊥ = lfp f := by
  obtain ⟨n, hn⟩ := WellFoundedGT.monotone_chain_condition
    ⟨fun j => f^[j] ⊥, f.monotone.monotone_iterate_of_le_map bot_le⟩
  exact ⟨n, f.iterate_bot_eq_lfp_of_iterate_succ_eq (hn (n + 1) n.le_succ).symm le_rfl⟩

/-- **Kleene iteration under the descending chain condition.** If a complete lattice `α` has no
infinite strictly descending chain, some finite iterate of a monotone map from `⊤` is its greatest
fixed point. -/
theorem exists_iterate_top_eq_gfp [WellFoundedLT α] : ∃ n, f^[n] ⊤ = gfp f := by
  obtain ⟨n, hn⟩ := WellFoundedLT.antitone_chain_condition
    (f.monotone.antitone_iterate_of_map_le (le_top : f ⊤ ≤ ⊤))
  exact ⟨n, f.iterate_top_eq_gfp_of_iterate_succ_eq (hn (n + 1) n.le_succ).symm le_rfl⟩

end OrderHom

namespace MonotoneOn

/-- **Knaster–Tarski on an order interval.** A map monotone on `[a, b]`, `a ≤ b`, in a conditionally
complete lattice and mapping `[a, b]` into itself has a fixed point in `[a, b]`. -/
theorem exists_isFixedPt_of_monotoneOn_Icc {α : Type*} [ConditionallyCompleteLattice α]
    {a b : α} (hab : a ≤ b) {f : α → α} (hmaps : Set.MapsTo f (Set.Icc a b) (Set.Icc a b))
    (hmono : MonotoneOn f (Set.Icc a b)) : ∃ x ∈ Set.Icc a b, f x = x := by
  have : Fact (a ≤ b) := ⟨hab⟩
  let g : Set.Icc a b →o Set.Icc a b :=
    ⟨fun x => ⟨f x, hmaps x.2⟩, fun x y h => hmono x.2 y.2 h⟩
  exact ⟨g.lfp.1, g.lfp.2, congrArg Subtype.val g.map_lfp⟩

end MonotoneOn
