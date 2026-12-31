/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.ClassBlockPerron
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegMatrix.BlockClass
import PricedGrammars.Classical.NonnegMatrix.Primitive
import PricedGrammars.Classical.NonnegMatrix.SpectralRadius

/-!
# The right Perron vector of a class block, normalised against the left one

`Matrix.exists_class_left_eigenvector` gives the **left** Perron vector of the
block of a nonnegative matrix `M` on a class `C`. This file supplies the **right** vector at
the same root, normalised against the left one, by reversing the arrows: a class of `M` is a
class of `Mᵀ`, and two nonnegative vectors positive on `C` have strictly positive overlap. It also
proves that a nonnegative `d ≤ M d` on a strongly connected set closed under successors in
`{d > 0}` is fixed there when the spectral radius of `M` is at most one.

## Main results

* `blockOn_transpose`, `isClass_transpose` — blocking commutes with reversal, and a class
  of `M` is a class of `Mᵀ`.
* `dotProduct_pos` — two nonnegative vectors positive on a nonempty `C` have strictly
  positive overlap.
* `exists_class_perron_pair` — for `M ≥ 0` entrywise and `C` a class, the class block has a
  left and a right eigenvector at one root `ρ > 0`, both positive on `C` and zero off it,
  normalised by `u·v = 1`.
* `mulVec_eq_of_le_of_spectralRadius_le_one` — for `M ≥ 0` of spectral radius at most one,
  `d ≥ 0` and a strongly connected set `K`, closed under successors in `{d > 0}`, with `d ≤ M d`
  on `K`: `M d = d` on `K`.

## Modeling decisions

* Reversing the arrows exchanges the two vectors: the right `ρ`-eigenvector of the block of
  `M` on `C` is the left `ρ`-eigenvector of the block of `Mᵀ` (`blockOn_transpose`), and a
  class of `M` is a class of `Mᵀ` (`isClass_transpose`), so the left-vector theorem applied
  to `Mᵀ` delivers the right vector.
* Both vectors vanish off `C`, so the overlap `u·v` is a sum over `C` alone, strictly
  positive there, and the normalisation `u·v = 1` is a choice of scale on `C`, never a
  constraint that could fail.
* The left and right roots of the class block are not assumed equal: pairing the left
  equation against the right one gives `ρ'(u·v) = ρ(u·v)` with `u·v > 0`.

## Scope

* The pair is for the block of `M` on the class `C` only; no Perron pair of the whole
  reducible matrix `M` is constructed here, and no strict-dominance hypothesis appears.
* Uniqueness of the pair up to scale is not stated here.

## References

* E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer, 1981, ch. 1.
* A. Berman and R. J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*, SIAM, 1994,
  ch. 2.

## Tags

Perron vector, reducible matrix, transpose, reachability, normalisation
-/

@[expose] public section

open scoped BigOperators Topology ENNReal

open Matrix

namespace Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Reversal transports every hypothesis -/

omit [Fintype V] [DecidableEq V] in
/-- Blocking commutes with reversal. -/
theorem blockOn_transpose (M : Matrix V V ℝ) (S : Set V) :
    blockOn Mᵀ S = (blockOn M S)ᵀ := by
  ext i j
  rw [Matrix.transpose_apply]
  by_cases hi : i ∈ S
  · by_cases hj : j ∈ S
    · rw [blockOn_of_mem hi hj, blockOn_of_mem hj hi, Matrix.transpose_apply]
    · rw [blockOn_of_notMem_right hj, blockOn_of_notMem_left hj]
  · rw [blockOn_of_notMem_left hi, blockOn_of_notMem_right hi]

/-- **A class of `M` is a class of `Mᵀ`.** Every clause of `IsClass` is a
statement about mutual reachability, which reversal preserves. -/
theorem isClass_transpose {M : Matrix V V ℝ} {C : Set V} (hcl : IsClass M C) :
    IsClass Mᵀ C where
  nonempty := hcl.nonempty
  connected := fun i hi j hj => Matrix.reachable_transpose_iff.mpr (hcl.connected j hj i hi)
  maximal := fun v hto hfrom =>
    hcl.maximal v (hfrom.imp fun _ hc => ⟨hc.1, Matrix.reachable_transpose_iff.mp hc.2⟩)
      (hto.imp fun _ hc => ⟨hc.1, Matrix.reachable_transpose_iff.mp hc.2⟩)

/-! ### The overlap -/

omit [DecidableEq V] in
/-- **The overlap is strictly positive.** Both vectors are nonnegative and both are positive on the
nonempty set `C`, so the diagonal pairing there cannot be cancelled. -/
theorem dotProduct_pos {C : Set V} {l r : V → ℝ} (hCne : C.Nonempty)
    (hl : ∀ i, 0 ≤ l i) (hr : ∀ i, 0 ≤ r i) (hlC : ∀ i ∈ C, 0 < l i)
    (hrC : ∀ i ∈ C, 0 < r i) : 0 < l ⬝ᵥ r := by
  obtain ⟨c₀, hc₀⟩ := hCne
  rw [dotProduct]
  exact Finset.sum_pos' (fun i _ => mul_nonneg (hl i) (hr i))
    ⟨c₀, Finset.mem_univ c₀, mul_pos (hlC c₀ hc₀) (hrC c₀ hc₀)⟩

/-! ### The class block's Perron pair -/

/-- **The class block of a nonnegative matrix carries a left *and* a right Perron vector at one
root, normalised.** The right vector is the left vector of the reversed block, and the roots are
forced to agree by pairing the two eigen-equations against each other — legitimate exactly because
the overlap is positive. -/
theorem exists_class_perron_pair {M : Matrix V V ℝ} {C : Set V}
    (hM : ∀ i j, 0 ≤ M i j) (hcl : IsClass M C) :
    ∃ (u v : V → ℝ) (rho : ℝ), 0 < rho ∧ (∀ i ∈ C, 0 < u i) ∧ (∀ i ∈ C, 0 < v i) ∧
      (∀ i, i ∉ C → u i = 0) ∧ (∀ i, i ∉ C → v i = 0) ∧
      u ᵥ* blockOn M C = rho • u ∧ blockOn M C *ᵥ v = rho • v ∧ u ⬝ᵥ v = 1 := by
  obtain ⟨u, rho, hrho, hupos, huzero, hueig⟩ := exists_class_left_eigenvector hM hcl
  obtain ⟨v₀, rho', hrho', hvpos, hvzero, hveig₀⟩ :=
    exists_class_left_eigenvector (M := Mᵀ) (fun i j => hM j i) (isClass_transpose hcl)
  rw [blockOn_transpose] at hveig₀
  have hveig : blockOn M C *ᵥ v₀ = rho' • v₀ :=
    (Matrix.vecMul_transpose (blockOn M C) v₀).symm.trans hveig₀
  have hpos : 0 < u ⬝ᵥ v₀ := dotProduct_pos hcl.nonempty
    (fun i => by by_cases hi : i ∈ C
                 · exact (hupos i hi).le
                 · rw [huzero i hi])
    (fun i => by by_cases hi : i ∈ C
                 · exact (hvpos i hi).le
                 · rw [hvzero i hi])
    hupos hvpos
  have hroot : rho' = rho := by
    have h1 : u ⬝ᵥ (blockOn M C *ᵥ v₀) = u ᵥ* blockOn M C ⬝ᵥ v₀ :=
      Matrix.dotProduct_mulVec u (blockOn M C) v₀
    rw [hveig, hueig, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      smul_eq_mul] at h1
    exact mul_right_cancel₀ hpos.ne' h1
  subst hroot
  refine ⟨u, (u ⬝ᵥ v₀)⁻¹ • v₀, rho', hrho', hupos,
    fun i hi => smul_pos (inv_pos.mpr hpos) (hvpos i hi), huzero,
    fun i hi => by rw [Pi.smul_apply, hvzero i hi, smul_zero], hueig, ?_, ?_⟩
  · rw [Matrix.mulVec_smul, hveig, smul_comm]
  · rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hpos.ne']

/-! ### Equality on a strongly connected set at spectral radius at most one -/

/-- **Equality on a strongly connected set at spectral radius at most one.** Let `M ≥ 0` have
spectral radius at most one, let `d ≥ 0`, and let the block of `M` on `K` be strongly connected,
where `K` contains every successor `j`, with `d(j) > 0`, of its members and `d ≤ M d` on `K`.
Then `(M d)(i) = d(i)` at every `i ∈ K`. -/
theorem mulVec_eq_of_le_of_spectralRadius_le_one {n : Type*} [Fintype n]
    [DecidableEq n] {M : Matrix n n ℝ} {d : n → ℝ} {K : Finset n}
    (hM : ∀ i j, 0 ≤ M i j) (hρ : spectralRadius ℂ (M.map Complex.ofReal) ≤ 1)
    (hd : ∀ i, 0 ≤ d i) (hclos : ∀ i ∈ K, ∀ j, 0 < d j → 0 < M i j → j ∈ K)
    (hconn : StronglyConnectedOn (blockOn M (↑K : Set n)) (↑K : Set n))
    (hle : ∀ i ∈ K, d i ≤ (M *ᵥ d) i) : ∀ i ∈ K, (M *ᵥ d) i = d i := by
  classical
  intro i₁ hi₁
  have hKne : K.Nonempty := ⟨i₁, hi₁⟩
  have : Nonempty n := ⟨i₁⟩
  -- on the set, the block sees the whole average of `d`
  have hBd : ∀ i ∈ K, (blockOn M (↑K : Set n) *ᵥ d) i = (M *ᵥ d) i := by
    intro i hi
    rw [Matrix.mulVec_apply_eq_sum, Matrix.mulVec_apply_eq_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ K
    · rw [blockOn_of_mem (Finset.mem_coe.mpr hi) (Finset.mem_coe.mpr hj)]
    · rw [blockOn_of_notMem_right (fun h => hj (Finset.mem_coe.mp h)), zero_mul]
      rcases (hd j).lt_or_eq with hj0 | hj0
      · rw [le_antisymm (not_lt.mp fun h => hj (hclos i hi j hj0 h)) (hM i j), zero_mul]
      · rw [← hj0, mul_zero]
  -- a left eigenvector of the block, at a root at most one
  have hBC : IsBlockClass Mᵀ (↑K : Set n) := by
    refine ⟨Finset.coe_nonempty.mpr hKne, fun i hi j hj => ?_⟩
    rw [Matrix.blockOn_transpose]
    exact reachable_transpose_iff.mpr (hconn j hj i hi)
  obtain ⟨v, r, hr, hvpos, hvout, heig, -⟩ :=
    exists_blockOn_eigenvector (fun i j => hM j i) hBC
  have hvnn : ∀ i, 0 ≤ v i := by
    intro i
    by_cases hi : i ∈ (↑K : Set n)
    · exact (hvpos i hi).le
    · rw [hvout i hi]
  have hleft : ∀ j, (v ᵥ* blockOn M (↑K : Set n)) j = r * v j := by
    intro j
    rw [← Matrix.mulVec_transpose, ← Matrix.blockOn_transpose]
    exact heig j
  obtain ⟨i₀, hi₀⟩ := hKne
  have hr1 : r ≤ 1 := by
    have h1 := le_spectralRadius_of_le_vecMul (blockOn_nonneg hM _) hvnn
      (hvpos i₀ (Finset.mem_coe.mpr hi₀)) hr.le fun j => (hleft j).ge
    have h2 := spectralRadius_le_of_entrywise_le (blockOn_nonneg hM (↑K : Set n))
      (blockOn_le hM (↑K : Set n))
    exact ENNReal.ofReal_le_one.mp ((h1.trans h2).trans hρ)
  have hBdle : ∀ i ∈ K, d i ≤ (blockOn M (↑K : Set n) *ᵥ d) i := fun i hi => by
    rw [hBd i hi]
    exact hle i hi
  have hvd : 0 ≤ v ⬝ᵥ d := Finset.sum_nonneg fun i _ => mul_nonneg (hvnn i) (hd i)
  have heq : ∀ i ∈ K, (M *ᵥ d) i = d i := by
    intro i hi
    rw [← hBd i hi]
    refine Matrix.mulVec_eq_of_vecMul_eq_smul_of_le (ρ := r) hvnn (funext hleft)
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) hvd) (fun j hj => hBdle j ?_) i
      (hvpos i (Finset.mem_coe.mpr hi))
    by_contra h
    exact hj.ne' (hvout j fun h' => h (Finset.mem_coe.mp h'))
  exact heq i₁ hi₁

end Matrix
