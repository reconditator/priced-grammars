/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.RealRadius
import PricedGrammars.Classical.NonnegKernel.ScaledRadius
import PricedGrammars.Classical.NonnegMatrix.AffineSolutionGap
import PricedGrammars.Classical.NonnegMatrix.PerronDirection

/-!
# The spectral radius of a lumped nonnegative matrix

Two nonnegative matrices `A` and `B` joined by a nonnegative matrix `L` with `L·A = B·L` have the
same spectral radius when every row and every column of `L` has a positive entry. An eigenvector of
`A` at its spectral radius is sent by `L` to one of `B`, and a positive vector that `A` sends below
`σ` times itself is sent to one that `B` does.

## Main results

* `Matrix.realRadius_eq_of_mul_eq_mul` — `ρ(A) = ρ(B)` for finite nonnegative matrices with
  `L·A = B·L`, where the nonnegative matrix `L` has a positive entry in every row and every column.

## Modeling decisions

* `L` is any nonnegative matrix without zero rows or columns; the classes of a partition of the
  indices are the case where every column of `L` has one entry `1` and zeros elsewhere.
* The spectral radius is `Matrix.realRadius`, of a real matrix on finitely many indices.

## Scope

Finite nonnegative matrices, irreducible or not. Nothing is said on the other eigenvalues.

## Tags

nonnegative matrix, spectral radius, lumping, intertwining matrix
-/

@[expose] public section

namespace Matrix

/-- **Lumped nonnegative matrices have the same spectral radius**: if `L·A = B·L` for nonnegative
matrices, with a positive entry in every column and in every row of `L`, then `ρ(A) = ρ(B)`. -/
theorem realRadius_eq_of_mul_eq_mul {P V : Type*} [Fintype P] [DecidableEq P] [Fintype V]
    [DecidableEq V] {A : Matrix P P ℝ} {B : Matrix V V ℝ} {L : Matrix V P ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j) (hL : ∀ i j, 0 ≤ L i j)
    (h : L * A = B * L) (hcol : ∀ p, ∃ v, 0 < L v p) (hrow : ∀ v, ∃ p, 0 < L v p) :
    A.realRadius = B.realRadius := by
  refine le_antisymm ?_ ?_
  · rcases isEmpty_or_nonempty P with hP | hP
    · rw [show A = 0 from Subsingleton.elim _ _]
      refine le_trans (le_of_eq ?_) (realRadius_nonneg B)
      simp [realRadius]
    obtain ⟨u, hu, hue⟩ := exists_mem_stdSimplex_mulVec_eq_realRadius_mul hA
    have hne : L.mulVec u ≠ 0 := by
      obtain ⟨p, hp⟩ : ∃ p, 0 < u p := by
        by_contra hne
        push Not at hne
        have : ∑ p, u p ≤ 0 := Finset.sum_nonpos fun p _ => hne p
        rw [hu.2] at this
        exact absurd this (by norm_num)
      obtain ⟨v, hv⟩ := hcol p
      intro h0
      have h1 : 0 < L.mulVec u v := Finset.sum_pos' (fun q _ => mul_nonneg (hL _ _) (hu.1 q))
        ⟨p, Finset.mem_univ _, mul_pos hv hp⟩
      rw [h0] at h1
      exact lt_irrefl _ h1
    have h0 : ∀ v, 0 ≤ L.mulVec u v :=
      fun v => Finset.sum_nonneg fun q _ => mul_nonneg (hL _ _) (hu.1 q)
    refine le_realRadius_of_smul_le_mulVec_of_nonneg hB h0 hne
      (realRadius_nonneg _) fun v => le_of_eq ?_
    have h1 : A.mulVec u = A.realRadius • u := funext hue
    rw [mulVec_mulVec, ← h, ← mulVec_mulVec, h1, mulVec_smul, Pi.smul_apply, smul_eq_mul]
  · refine le_of_forall_gt fun σ hσ => ?_
    have hσ0 : 0 < σ := (realRadius_nonneg A).trans_lt hσ
    obtain ⟨u, hu, hue⟩ := (realRadius_lt_iff_exists_pos_mulVec_lt hA hσ0).1 hσ
    refine (realRadius_lt_iff_exists_pos_mulVec_lt hB hσ0).2 ⟨L.mulVec u, fun v => ?_, fun v => ?_⟩
    · obtain ⟨p, hp⟩ := hrow v
      exact Finset.sum_pos' (fun q _ => mul_nonneg (hL _ _) (hu q).le)
        ⟨p, Finset.mem_univ _, mul_pos hp (hu p)⟩
    · obtain ⟨p, hp⟩ := hrow v
      rw [mulVec_mulVec, ← h, ← mulVec_mulVec, ← smul_eq_mul, ← Pi.smul_apply, ← mulVec_smul]
      exact Finset.sum_lt_sum (fun q _ => mul_le_mul_of_nonneg_left (hue q).le (hL _ _))
        ⟨p, Finset.mem_univ _, mul_lt_mul_of_pos_left (hue p) hp⟩

end Matrix
