/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.ClassBlockPerron
public import PricedGrammars.Classical.NonnegMatrix.RealRadius
import PricedGrammars.Classical.NonnegMatrix.AffineSolutionGap
import PricedGrammars.Classical.NonnegMatrix.ClassBlockDual
import PricedGrammars.Classical.NonnegMatrix.ClassLinearCertificates
import PricedGrammars.Classical.NonnegMatrix.OwnRate
import PricedGrammars.Classical.NonnegMatrix.PerronDirection
import PricedGrammars.Classical.NonnegMatrix.ReachabilityByPowers
import PricedGrammars.Classical.NonnegMatrix.Subinvariance

/-!
# The eigenvectors when one class alone carries the spectral radius

Let `ρ > 0` be the spectral radius of a nonnegative matrix and suppose that exactly one class `C`
has a block of radius `ρ`. Then the matrix with `C` cut out has a smaller radius, a nonzero
nonnegative right eigenvector at `ρ` is positive on `C` and zero at the indices strictly below it,
and there are nonnegative left and right eigenvectors at `ρ` with product one.

## Main results

* `realRadius_blockOn_compl_lt_of_unique` — the radius off the one class of radius `ρ` is
  below `ρ`.
* `pos_and_eq_zero_of_mulVec_eq` — the signs of a nonnegative right eigenvector.
* `exists_vecMul_mulVec_eq_of_unique` — the two eigenvectors exist.

## Modeling decisions

* A class is `Matrix.IsClass`: nonempty, any two of its indices reach each other, and maximal.
* The radius off `C` is that of the block of the matrix on the indices outside `C`.

## Scope

* Finite index sets, nonnegative matrices, and one class of radius `ρ`. No hypothesis on the
  period of the class.

## Tags

nonnegative matrix, spectral radius, class, Perron vector
-/

@[expose] public section

open scoped Matrix

namespace Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ} {C : Set V}

/-- **The radius off the one class that carries it**: if `ρ(M) > 0` and `C` is the only class whose
block has radius `ρ(M)`, the block of `M` off `C` has a smaller radius. Here `M` is entrywise
nonnegative. -/
theorem realRadius_blockOn_compl_lt_of_unique (hM : ∀ i j, 0 ≤ M i j) (hρ : 0 < M.realRadius)
    (honly : ∀ D, M.IsClass D → (M.blockOn D).realRadius = M.realRadius → D = C) :
    (M.blockOn Cᶜ).realRadius < M.realRadius := by
  have : Nonempty V := nonempty_of_realRadius_pos hρ
  have hB := blockOn_nonneg hM Cᶜ
  refine lt_of_le_of_ne (realRadius_mono hB (blockOn_le hM _)) fun he => ?_
  obtain ⟨D, hD, hDr⟩ := exists_isClass_componentRadius_eq_realRadius hB (by rwa [he])
  obtain ⟨d, hd⟩ := hD.nonempty
  have hdd := hD.connected d hd d hd
  have hdC : d ∈ Cᶜ := by
    obtain ⟨k, hk, hkd⟩ := hdd
    by_contra hno
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [Nat.succ_eq_add_one, pow_succ', Matrix.mul_apply] at hkd
    exact hkd.ne' (Finset.sum_eq_zero fun j _ => by
      rw [show M.blockOn Cᶜ d j = 0 by simp only [blockOn, of_apply]; exact if_neg fun h => hno h.1,
        zero_mul])
  have hcl := isClass_setOf_reachable hM (reachable_of_reachable_blockOn hM _ hdd)
  have hsub : (D : Set V) ⊆ {y | M.Reachable d y ∧ M.Reachable y d} := fun y hy =>
    ⟨reachable_of_reachable_blockOn hM _ (hD.connected d hd y hy),
      reachable_of_reachable_blockOn hM _ (hD.connected y hy d hd)⟩
  have hle : M.realRadius ≤ (M.blockOn {y | M.Reachable d y ∧ M.Reachable y d}).realRadius := by
    rw [← he, ← hDr, componentRadius_eq]
    exact (realRadius_mono (blockOn_nonneg hB _) fun i j => by
        simp only [blockOn, of_apply]
        split_ifs <;> first | exact le_rfl | exact hM i j).trans
      (realRadius_blockOn_mono hM hsub)
  have heq := honly _ hcl
    (le_antisymm (realRadius_mono (blockOn_nonneg hM _) (blockOn_le hM _)) hle)
  exact hdC (heq ▸ hsub hd)

/-- **The signs of a right eigenvector at the radius**: if the block of `M` off the class `C` has a
radius below `ρ`, a nonnegative `v ≠ 0` with `M v = ρ v` is positive on `C` and zero at every index
outside `C` that `C` reaches. Here `M` is entrywise nonnegative and `ρ > 0`. -/
theorem pos_and_eq_zero_of_mulVec_eq (hM : ∀ i j, 0 ≤ M i j) (hC : M.IsClass C) {ρ : ℝ}
    (hρ : 0 < ρ) (hoff : (M.blockOn Cᶜ).realRadius < ρ) {v : V → ℝ} (hv : ∀ i, 0 ≤ v i)
    (hv0 : v ≠ 0) (hvm : M *ᵥ v = ρ • v) :
    (∀ i ∈ C, 0 < v i) ∧ ∀ c ∈ C, ∀ i ∉ C, M.Reachable c i → v i = 0 := by
  have hB := blockOn_nonneg hM Cᶜ
  have key : ∀ p : V → ℝ, (∀ i, 0 ≤ p i) → (∀ i, ρ * p i ≤ (M.blockOn Cᶜ *ᵥ p) i) → p = 0 :=
    fun p hp h => by
      by_contra hne
      exact absurd (le_realRadius_of_smul_le_mulVec_of_nonneg hB hp hne hρ.le h) (not_le.2 hoff)
  have heq : ∀ i, ∑ j, M i j * v j = ρ * v i := fun i => congrFun hvm i
  refine ⟨fun c hc => (hv c).lt_of_ne fun h0 => hv0 ?_, fun c hc => ?_⟩
  · have hz : ∀ j ∈ C, v j = 0 := fun j hj => by
      obtain ⟨k, -, hk⟩ := hC.connected c hc j hj
      have hpow : ∀ k : ℕ, (M ^ k) *ᵥ v = ρ ^ k • v := fun k => by
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ, ← mulVec_mulVec, hvm, mulVec_smul, ih, smul_smul, pow_succ']
      have h1 : ∑ i, (M ^ k) c i * v i = 0 := by
        have h := congrFun (hpow k) c
        rwa [Pi.smul_apply, ← h0, smul_zero] at h
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        mul_nonneg (pow_apply_nonneg hM k c i) (hv i)).1 h1 j (Finset.mem_univ j)
      exact (mul_eq_zero.1 h2).resolve_left hk.ne'
    refine key v hv fun i => ?_
    by_cases hi : i ∈ C
    · rw [hz i hi, mul_zero]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (hB i j) (hv j)
    · rw [← heq i]
      refine Finset.sum_le_sum fun j _ => ?_
      change M i j * v j ≤ M.blockOn Cᶜ i j * v j
      by_cases hj : j ∈ C
      · rw [hz j hj, mul_zero, mul_zero]
      · rw [show M.blockOn Cᶜ i j = M i j by simp [blockOn, hi, hj]]
  · classical
    have hp := key (fun i => if i ∉ C ∧ M.Reachable c i then v i else 0)
      (fun i => by split_ifs <;> [exact hv i; exact le_rfl]) fun i => ?_
    · intro i hi hci
      have h := congrFun hp i
      rwa [if_pos ⟨hi, hci⟩] at h
    · by_cases hi : i ∉ C ∧ M.Reachable c i
      · rw [if_pos hi, ← heq i]
        refine Finset.sum_le_sum fun j _ => ?_
        change M i j * v j ≤ M.blockOn Cᶜ i j * if j ∉ C ∧ M.Reachable c j then v j else 0
        rcases (hM i j).eq_or_lt with h0 | h0
        · rw [← h0, zero_mul]
          exact mul_nonneg (hB i j) (by split_ifs <;> [exact hv j; exact le_rfl])
        · have hcj := hi.2.trans hM (reachable_of_apply_pos h0)
          have hj : j ∉ C := fun hj =>
            hi.1 (hC.maximal i ⟨j, hj, reachable_of_apply_pos h0⟩ ⟨c, hc, hi.2⟩)
          rw [if_pos ⟨hj, hcj⟩, show M.blockOn Cᶜ i j = M i j by simp [blockOn, hi.1, hj]]
      · rw [if_neg hi, mul_zero]
        refine Finset.sum_nonneg fun j _ => mul_nonneg (hB i j) ?_
        change 0 ≤ if j ∉ C ∧ M.Reachable c j then v j else 0
        split_ifs <;> [exact hv j; exact le_rfl]

/-- **The two eigenvectors at the radius**: if `ρ(M) > 0` and `C` is the only class whose block has
radius `ρ(M)`, there are `u, v ≥ 0` with `u M = ρ(M) u`, `M v = ρ(M) v` and `u · v = 1`. Here `M` is
entrywise nonnegative. -/
theorem exists_vecMul_mulVec_eq_of_unique (hM : ∀ i j, 0 ≤ M i j) (hρ : 0 < M.realRadius)
    (hC : M.IsClass C)
    (honly : ∀ D, M.IsClass D → (M.blockOn D).realRadius = M.realRadius → D = C) :
    ∃ u v : V → ℝ, (∀ i, 0 ≤ u i) ∧ (∀ i, 0 ≤ v i) ∧ u ᵥ* M = M.realRadius • u ∧
      M *ᵥ v = M.realRadius • v ∧ u ⬝ᵥ v = 1 := by
  have : Nonempty V := nonempty_of_realRadius_pos hρ
  have hoff := realRadius_blockOn_compl_lt_of_unique hM hρ honly
  obtain ⟨u, hu, hum⟩ := exists_mem_stdSimplex_vecMul_eq_realRadius_mul hM
  obtain ⟨v, hv, hvm⟩ := exists_mem_stdSimplex_mulVec_eq_realRadius_mul hM
  have hne : ∀ w ∈ stdSimplex ℝ V, w ≠ 0 := fun w hw h0 => by
    have h := hw.2
    simp [h0] at h
  have hv' := (pos_and_eq_zero_of_mulVec_eq hM hC hρ hoff hv.1 (hne v hv) (funext hvm)).1
  have hoffT : (Mᵀ.blockOn Cᶜ).realRadius < M.realRadius := by
    rwa [blockOn_transpose, realRadius, transpose_map, spectralRadius_transpose, ← realRadius]
  have hu' := (pos_and_eq_zero_of_mulVec_eq (M := Mᵀ) (fun i j => hM j i) (isClass_transpose hC)
    hρ hoffT hu.1 (hne u hu) (by rw [mulVec_transpose]; exact funext hum)).1
  obtain ⟨c, hc⟩ := hC.nonempty
  have hpos : 0 < u ⬝ᵥ v := Finset.sum_pos' (fun i _ => mul_nonneg (hu.1 i) (hv.1 i))
    ⟨c, Finset.mem_univ c, mul_pos (hu' c hc) (hv' c hc)⟩
  refine ⟨u, (u ⬝ᵥ v)⁻¹ • v, hu.1, fun i => mul_nonneg (inv_nonneg.2 hpos.le) (hv.1 i),
    funext hum, ?_, ?_⟩
  · rw [mulVec_smul, show M *ᵥ v = M.realRadius • v from funext hvm, smul_comm]
  · rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hpos.ne']

end Matrix
