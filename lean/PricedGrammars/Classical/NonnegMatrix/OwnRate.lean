/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.ClassBlockPerron
public import PricedGrammars.Classical.NonnegMatrix.RealRadius
public import PricedGrammars.Classical.NonnegMatrix.RowsOn
import PricedGrammars.Classical.NonnegMatrix.BlockOnReachConvex
import PricedGrammars.Classical.NonnegMatrix.BlockPowerSeries

/-!
# The own rate of an index

The own rate of an index is the radius of the matrix cut down to the index and the indices it
reaches. This module proves that it does not grow along walks and bounds the radius of every class
reached. The mechanism is that the radius of a principal block of a nonnegative matrix grows with
the set. It also records that no nonzero entry leads from an index of own rate at most `ρ` to one of
own rate above `ρ`.

## Main definitions

* `Matrix.ownRate` — the own rate of an index.

## Main results

* `Matrix.ownRate_le_of_reachable` — the own rate of a reached index is at most that of the index
  reaching it.
* `Matrix.realRadius_blockOn_le_ownRate` — the radius of a class that holds `R` or is reached from
  `R` is at most the own rate of `R`.
* `Matrix.IsClass.realRadius_blockOn_pos` — the block on a class has positive radius.
* `Matrix.apply_eq_zero_of_ownRate_le` — the entry from an index of own rate at most `ρ` to one of
  own rate above `ρ` is zero.
* `Matrix.apply_eq_zero_of_mulVec_apply_eq` — for a nonnegative `v`, a row `R` with
  `(M v) R = v R = 0` forces `v` to vanish at the indices where the entry of the row is positive.

## Modeling decisions

* `Matrix.Reachable` asks a walk of positive length through positive entries; the index itself is
  added where it is meant.

## Scope

* The results listed above take the matrix nonnegative.

## Tags

nonnegative matrix, spectral radius, class, reachability
-/

@[expose] public section

open scoped Matrix

namespace Matrix

section

variable {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}

/-- **The own rate of an index**: the radius of the matrix cut down to the index and the indices it
reaches. -/
noncomputable def ownRate (M : Matrix V V ℝ) (R : V) : ℝ := (reachedMatrix M R).realRadius

/-- The own rate is not negative. -/
theorem ownRate_nonneg (M : Matrix V V ℝ) (R : V) : 0 ≤ ownRate M R := ENNReal.toReal_nonneg

/-- The radius of the block on a set is at most that of the block on a larger set. Here `M` is
entrywise nonnegative. -/
theorem realRadius_blockOn_mono (hM : ∀ i j, 0 ≤ M i j) {U W : Set V} (h : U ⊆ W) :
    (M.blockOn U).realRadius ≤ (M.blockOn W).realRadius := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [Matrix.realRadius_eq_zero_of_isEmpty, Matrix.realRadius_eq_zero_of_isEmpty]
  refine Matrix.realRadius_mono (Matrix.blockOn_nonneg hM U) fun i j => ?_
  by_cases hi : i ∈ U
  · by_cases hj : j ∈ U
    · rw [Matrix.blockOn_of_mem hi hj, Matrix.blockOn_of_mem (h hi) (h hj)]
    · rw [Matrix.blockOn_of_notMem_right hj]; exact Matrix.blockOn_nonneg hM W i j
  · rw [Matrix.blockOn_of_notMem_left hi]; exact Matrix.blockOn_nonneg hM W i j

/-- **The own rate is nonincreasing along walks.** Here `M` is entrywise nonnegative. -/
theorem ownRate_le_of_reachable (hM : ∀ i j, 0 ≤ M i j) {R S : V} (h : M.Reachable R S) :
    ownRate M S ≤ ownRate M R := by
  unfold ownRate
  rw [reachedMatrix_eq_blockOn hM, reachedMatrix_eq_blockOn hM]
  exact realRadius_blockOn_mono hM
    (Finset.coe_subset.2 (Matrix.reachFinset_subset_of_reachable hM h))

/-- **The own rate is at least the radius of every class reached.** Here `M` is entrywise
nonnegative. -/
theorem realRadius_blockOn_le_ownRate (hM : ∀ i j, 0 ≤ M i j) {C : Set V} (hC : M.IsClass C)
    {R c : V} (hc : c ∈ C) (h : c = R ∨ M.Reachable R c) :
    (M.blockOn C).realRadius ≤ ownRate M R := by
  unfold ownRate
  rw [reachedMatrix_eq_blockOn hM]
  refine realRadius_blockOn_mono hM fun d hd => ?_
  refine Finset.mem_coe.2 (Matrix.mem_reachFinset.2 (Or.inr ?_))
  have hcd := hC.connected c hc d hd
  exact h.elim (fun e => e ▸ hcd) fun e => e.trans hM hcd

end

section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The block of a nonnegative matrix on a class has positive radius. -/
theorem IsClass.realRadius_blockOn_pos {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) {C : Set V}
    (hC : A.IsClass C) : 0 < (A.blockOn C).realRadius := by
  obtain ⟨c, hc⟩ := hC.nonempty
  obtain ⟨k, hk, hp⟩ := hC.connected c hc c hc
  have hB : ∀ i j, 0 ≤ A.blockOn C i j := Matrix.blockOn_nonneg hA C
  have hU : IsReachConvex A C := fun T hT X hX Y h1 h2 => hC.maximal Y ⟨X, hX, h2⟩ ⟨T, hT, h1⟩
  have h := Matrix.componentRadius_pos_of_pow_pos hB (C := Finset.univ)
    (fun i _ j _ => Finset.mem_coe.2 (Finset.mem_univ j)) (Finset.mem_univ c) hk.ne'
    (by rw [IsReachConvex.pow_blockOn_apply hA hU k hc hc]; exact hp)
  rwa [Matrix.componentRadius_eq, Finset.coe_univ, Matrix.blockOn_univ] at h

/-! ### Indices of bounded own rate -/

/-- No nonzero entry leads from an index of own rate at most `ρ` to one of own rate above `ρ`. Here
`M` is entrywise nonnegative. -/
theorem apply_eq_zero_of_ownRate_le {M : Matrix V V ℝ} (hM : ∀ i j, 0 ≤ M i j) {ρ : ℝ} {R S : V}
    (hR : ownRate M R ≤ ρ) (hS : ¬ ownRate M S ≤ ρ) : M R S = 0 := by
  by_contra h
  exact hS ((ownRate_le_of_reachable hM (Matrix.reachable_of_apply_pos
    (lt_of_le_of_ne (hM R S) (Ne.symm h)))).trans hR)

end

section

variable {V : Type*} [Fintype V]

/-- A nonnegative vector `v` with `(M v) R = v R = 0`, `M` nonnegative, is zero at every `S`
with a positive entry `(R, S)`. -/
theorem apply_eq_zero_of_mulVec_apply_eq {M : Matrix V V ℝ}
    (hM : ∀ i j, 0 ≤ M i j) {v : V → ℝ} (hv : ∀ S, 0 ≤ v S) {R S : V} (hR : (M *ᵥ v) R = v R)
    (h0 : v R = 0) (hRS : 0 < M R S) : v S = 0 := by
  rw [h0] at hR
  have h := (Finset.sum_eq_zero_iff_of_nonneg fun T _ => mul_nonneg (hM R T) (hv T)).1 hR S
    (Finset.mem_univ S)
  exact (mul_eq_zero.1 h).resolve_left hRS.ne'

end

end Matrix
