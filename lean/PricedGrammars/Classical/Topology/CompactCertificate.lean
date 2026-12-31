/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Order.Real
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Compact single-vector certificates certify closed sets; mass one is closed iff the type is finite

A *single-vector certificate scheme* on a space `X` asks for one vector `y : κ → Y` with values in
a compact space `Y` such that, for every index `i`, the pair `(f i x, y|F i)` lies in a closed set
`C i`, where `f i` is a continuous reading of `x` and `F i` a set of coordinates. The points that
have such a certificate form a closed set: the conditions cut a closed set out of
`X × (κ → Y)`, the factor `κ → Y` is compact (Tychonoff), and the projection along a compact factor
is a closed map.

The second result places this in the product topology on `α → [0, ∞]`: the functions of total
mass one are a closed set exactly when `α` is finite. On an infinite type the point masses at an
injective sequence of points have total mass one and tend pointwise to `0`.

## Main results

* `isClosed_setOf_exists_certificate` — for `Y` compact, every `f i` continuous and every `C i`
  closed, `{x | ∃ y : κ → Y, ∀ i, (f i x, y|F i) ∈ C i}` is closed. No hypothesis on `X`, `ι`,
  `κ`, the coordinate sets `F i` (finite or not) or the metrizability of `Y`.
* `isClosed_setOf_tsum_eq_one_iff` — `{f : α → [0, ∞] | ∑' a, f a = 1}` is closed in the product
  topology iff `α` is finite.

## Modeling decisions

* **The certificate is one vector.** The existential quantifier ranges over all of `κ → Y`; the
  condition at `i` reads `y` only through its restriction to `F i`, written
  `fun j : F i => y j`.
* **Product topology.** `κ → Y` and `α → [0, ∞]` carry Mathlib's product topology; no topology is
  defined here.

## Scope

* Closedness only: nothing is said about which sets have a complete scheme of this form beyond
  the necessary condition that they be closed.
* The second result is about the ambient product space; inside the set of mass-one functions
  (the subspace topology) the first result applies with no finiteness.

## Tags

compact certificate, closed map, Tychonoff, product topology, probability mass function
-/

@[expose] public section

open Filter Topology

open scoped ENNReal

/-- **A compact single-vector certificate scheme certifies a closed set.** If `Y` is compact, each
reading `f i` is continuous and each condition `C i` is closed in `Z i × (F i → Y)`, then the set of
`x` for which some `y : κ → Y` meets every condition `(f i x, y|F i) ∈ C i` is closed; by a
projection along the compact factor `κ → Y`. -/
theorem isClosed_setOf_exists_certificate {X ι κ Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace Y] {Z : ι → Type*} [∀ i, TopologicalSpace (Z i)]
    (f : ∀ i, X → Z i) (hf : ∀ i, Continuous (f i)) (F : ι → Set κ)
    (C : ∀ i, Set (Z i × (F i → Y))) (hC : ∀ i, IsClosed (C i)) :
    IsClosed {x | ∃ y : κ → Y, ∀ i, (f i x, fun j : F i => y j) ∈ C i} := by
  have hS : IsClosed {p : X × (κ → Y) | ∀ i, (f i p.1, fun j : F i => p.2 j) ∈ C i} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun i => (hC i).preimage ?_
    exact ((hf i).comp continuous_fst).prodMk
      (continuous_pi fun j => (continuous_apply (j : κ)).comp continuous_snd)
  convert isClosedMap_fst_of_compactSpace _ hS using 1
  ext x
  simp

/-- **The mass functions are closed exactly on a finite type**: in the product topology on
`α → [0, ∞]`, the functions of total mass one form a closed set iff `α` is finite. -/
theorem isClosed_setOf_tsum_eq_one_iff {α : Type*} :
    IsClosed {f : α → ℝ≥0∞ | ∑' a, f a = 1} ↔ Finite α := by
  constructor
  · intro hcl
    by_contra hfin
    rw [not_finite_iff_infinite] at hfin
    classical
    let e := Infinite.natEmbedding α
    let g : ℕ → α → ℝ≥0∞ := fun k a => if a = e k then 1 else 0
    have hg : ∀ k, g k ∈ {f : α → ℝ≥0∞ | ∑' a, f a = 1} := fun k => by
      simp [g, tsum_ite_eq]
    have hlim : Tendsto g atTop (𝓝 0) := by
      rw [tendsto_pi_nhds]
      intro a
      refine tendsto_nhds_of_eventually_eq ?_
      by_cases ha : ∃ k0, e k0 = a
      · obtain ⟨k0, rfl⟩ := ha
        filter_upwards [eventually_gt_atTop k0] with k hk
        simp only [g, Pi.zero_apply, ite_eq_right_iff, one_ne_zero, imp_false]
        exact fun h => hk.ne' (e.injective h).symm
      · refine Eventually.of_forall fun k => ?_
        simp only [g, Pi.zero_apply, ite_eq_right_iff, one_ne_zero, imp_false]
        exact fun h => ha ⟨k, h.symm⟩
    have h0 := hcl.mem_of_tendsto hlim (Eventually.of_forall hg)
    simp at h0
  · intro hfin
    have := Fintype.ofFinite α
    simp only [tsum_fintype]
    exact isClosed_eq (continuous_finsetSum _ fun a _ => continuous_apply a) continuous_const

end
