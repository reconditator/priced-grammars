/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.Basic
public import PricedGrammars.Classical.NonnegMatrix.Reachability
import PricedGrammars.Classical.NonnegMatrix.NeumannInverse
import PricedGrammars.Classical.NonnegMatrix.NeumannSolvePruning
import PricedGrammars.Classical.NonnegMatrix.Subinvariance

/-!
# Neumann solves of nonnegative principal blocks: comparison, and continuity of the resolvent

For a square matrix `A` and a finite set `C` of indices, the principal block `A_C` keeps the
entries of `A` on `C × C` and zeroes the rest (`Matrix.blockOn`), and the Neumann solve
`Σ_k A_C^k·d` is `Matrix.neumannSolve`. This module compares such solves when the matrix and the
source are only known up to an interval on `C`, and proves that the solve and the resolvent
`(1 − M)⁻¹` depend continuously on the matrix and the source.

A nonnegative matrix dominated entrywise by a matrix with summable powers has summable powers, and
its Neumann solve against a smaller nonnegative source is smaller. On a principal block both
comparisons only need the inequalities on `C`, because the block reads a source only on `C`.
Splitting a source of either sign into its positive and negative parts, an interval
`M̲ ≤ M ≤ M̄` of nonnegative matrices on `C` and an interval `b̲ ≤ b ≤ b̄` of sources on `C` then
enclose the solve:
`(I − M̲_C)⁻¹ b̲⁺ − (I − M̄_C)⁻¹ b̲⁻ ≤ (I − M_C)⁻¹ b ≤ (I − M̄_C)⁻¹ b̄⁺ − (I − M̲_C)⁻¹ b̄⁻` on `C`.
The summability of the upper block is certified by a vector `z > 0` on `C` with
`Σ_{j ∈ C} M̄(i, j)·z(j) < z(i)` at every `i ∈ C`.

For continuity, the passage from `Aₙ → A⋆` to `Σ_k Aₙ^k·dₙ → Σ_k A⋆^k·d⋆` goes through the literal
resolvent: `PricedGrammars.Classical.NonnegMatrix.NeumannInverse` identifies `neumannSolve M d` with
`(1 − M)⁻¹·d`, and `(1 − M)⁻¹` is a continuous function of `M` wherever `1 − M` is invertible
(Cramer: the inverse is `(det)⁻¹ • adjugate`, and the determinant is nonzero exactly at the units).
Invertibility at the limit gives the continuity of the inverse, and summability of the powers of the
limit implies it (`Matrix.isUnit_one_sub_of_summable_pow_entry`); the solve needs in addition
summable powers of the terms from some `n` on.

## Main results

Continuity of the resolvent and of the solve:
* `Matrix.tendsto_inv_one_sub_atTop` — `M̂ₙ → M⋆` gives `(1 − M̂ₙ)⁻¹ → (1 − M⋆)⁻¹` when
  `1 − M⋆` is invertible.
* `Matrix.tendsto_neumannSolve_of_entries` — joint continuity of the Neumann solve in the matrix and
  the source, when the powers of the limit are entrywise summable and those of the terms are so
  eventually.
* `Matrix.tendsto_neumannSolve_blockOn` — the same on a principal block, from convergence
  on the block.

Comparison and enclosure on a principal block:
* `Matrix.summable_pow_blockOn_of_mulVec_lt` — a strictly contracted positive vector on `C`
  certifies summable powers of a principal block that is nonnegative on `C × C`.
* `Matrix.neumannSolve_le_neumannSolve` — monotonicity of the solve in a nonnegative matrix
  and a nonnegative source.
* `Matrix.neumannSolve_blockOn_le` — the same on a principal block, from inequalities on `C`.
* `Matrix.neumannSolve_eq_sub` — the solve splits over the positive and negative parts of
  the source.
* `Matrix.neumannSolve_blockOn_interval` — the sign-split enclosure of the solve.

## Modeling decisions

* **Matrices over `ℝ`, indexed by a finite type.** The Neumann solve is `Matrix.neumannSolve`,
  the entrywise sum `Σ_k A^k·d`; summability of the powers is entrywise.
* **Blocks are the zero-padded principal blocks** `Matrix.blockOn`, so no restriction to a
  subtype is needed; a source is compared only on the block's index set.
* **The positive and negative parts are `max b 0` and `max (−b) 0`**, so `b = b⁺ − b⁻` exactly.
* **Summability is a hypothesis of the comparisons, of the sign split and of the continuity of the
  solve**, entry by entry on the powers, which is what makes the Neumann solve equal to the
  resolvent against the source.
* **Convergence is entrywise and sequential**, indexed by `ℕ`.

## Scope

Nothing here computes an inverse, bounds the width of the enclosure, or claims the enclosure is
tight. Continuity is sequential only, with no rate and no uniformity:
`Matrix.tendsto_inv_one_sub_atTop` needs invertibility of `1 − M⋆`;
`Matrix.tendsto_neumannSolve_of_entries` needs summable powers at the limit and eventually along the
sequence, and lets the source vary along the sequence. The matrices are any convergent sequence.

## References

* A. Berman and R. J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*, SIAM, 1994,
  ch. 6 (M-matrices).
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013, ch. 5
  (the Neumann series).

## Tags

nonnegative matrix, principal block, Neumann series, interval enclosure, resolvent, continuity,
subcriticality
-/

@[expose] public section
section ResolventContinuity

open scoped BigOperators Topology

open Filter Matrix

namespace Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Continuity of the resolvent -/

/-- **The resolvent is continuous at an invertible point.** If `1 − M_true` is a
unit and `M̂ₙ → M_true`, then `(1 − M̂ₙ)⁻¹ → (1 − M_true)⁻¹`. -/
theorem tendsto_inv_one_sub_atTop {M : ℕ → Matrix V V ℝ} {Mstar : Matrix V V ℝ}
    (hunit : IsUnit (1 - Mstar))
    (hM : Tendsto M atTop (𝓝 Mstar)) :
    Tendsto (fun n => (1 - M n)⁻¹) atTop (𝓝 ((1 - Mstar)⁻¹)) := by
  have hdet : (1 - Mstar).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  have hinv : ContinuousAt Ring.inverse (1 - Mstar).det := by
    have : (Ring.inverse : ℝ → ℝ) = fun x => x⁻¹ := by
      funext x
      exact Ring.inverse_eq_inv x
    rw [this]
    exact continuousAt_inv₀ hdet
  have hcont : ContinuousAt (fun A : Matrix V V ℝ => A⁻¹) (1 - Mstar) :=
    continuousAt_matrix_inv (1 - Mstar) hinv
  exact hcont.tendsto.comp (tendsto_const_nhds.sub hM)

open Topology in
/-- **Joint continuity of the Neumann solve.** If `A_n → A⋆` and `d_n → d⋆` entrywise, the powers
of `A⋆` are summable and, from some `n` on, so are the powers of `A_n`, then
`Σ_k A_n^k·d_n → Σ_k A⋆^k·d⋆` at every index. -/
theorem tendsto_neumannSolve_of_entries {V : Type*} [Fintype V] [DecidableEq V]
    {A : ℕ → Matrix V V ℝ} {Astar : Matrix V V ℝ} {d : ℕ → V → ℝ} {dstar : V → ℝ}
    (hAstar : ∀ (i j : V), Summable fun k ↦ (Astar ^ k) i j)
    (hA : ∀ᶠ (n : ℕ) in Filter.atTop, ∀ (i j : V), Summable fun k ↦ (A n ^ k) i j)
    (hAt : ∀ (i j : V), Filter.Tendsto (fun n ↦ A n i j) Filter.atTop (nhds (Astar i j)))
    (hdt : ∀ (i : V), Filter.Tendsto (fun n ↦ d n i) Filter.atTop (nhds (dstar i))) (i : V) :
    Filter.Tendsto (fun n ↦ (A n).neumannSolve (d n) i) Filter.atTop (nhds (Astar.neumannSolve dstar
    i)) := by
  have hM : Tendsto A atTop (𝓝 Astar) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => hAt i j
  have hinv := Matrix.tendsto_inv_one_sub_atTop
    (Matrix.isUnit_one_sub_of_summable_pow_entry hAstar) hM
  have hd : Tendsto d atTop (𝓝 dstar) := tendsto_pi_nhds.2 hdt
  have hcont : Continuous fun q : Matrix V V ℝ × (V → ℝ) => (q.1 *ᵥ q.2) i :=
    (continuous_apply i).comp (continuous_fst.matrix_mulVec continuous_snd)
  have hmv : Tendsto (fun n => ((1 - A n)⁻¹ *ᵥ d n) i) atTop
      (𝓝 (((1 - Astar)⁻¹ *ᵥ dstar) i)) :=
    (hcont.tendsto _).comp (hinv.prodMk_nhds hd)
  rw [← Matrix.inv_one_sub_mulVec_eq_neumannSolve hAstar]
  refine hmv.congr' ?_
  filter_upwards [hA] with n hn
  rw [Matrix.inv_one_sub_mulVec_eq_neumannSolve hn]

end Matrix

end ResolventContinuity

section BlockComparison

open Filter Topology
open scoped BigOperators Matrix

namespace Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **A strictly contracted positive vector certifies a principal block.** If `B ≥ 0` on
`C × C` and `z > 0` on `C` with `Σ_{j ∈ C} B(i, j)·z(j) < z(i)` at every `i ∈ C`, the powers of
the principal block `B_C` are entrywise summable. -/
theorem summable_pow_blockOn_of_mulVec_lt {B : Matrix V V ℝ} {C : Finset V} {z : V → ℝ}
    (hB : ∀ i ∈ C, ∀ j ∈ C, 0 ≤ B i j) (hz : ∀ i ∈ C, 0 < z i)
    (hBz : ∀ i ∈ C, ∑ j ∈ C, B i j * z j < z i) (i j : V) :
    Summable fun k => (B.blockOn (C : Set V) ^ k) i j := by
  have : Nonempty V := ⟨i⟩
  set v : V → ℝ := fun l => if l ∈ C then z l else 1 with hv_def
  have hv : ∀ l, 0 < v l := fun l => by
    by_cases hl : l ∈ C
    · simp only [hv_def, if_pos hl]; exact hz l hl
    · simp only [hv_def, if_neg hl]; exact one_pos
  have hmul : ∀ l, ((B.blockOn (C : Set V)) ^ 1 *ᵥ v) l < v l := by
    intro l
    rw [pow_one, Matrix.mulVec, dotProduct]
    by_cases hl : l ∈ C
    · have hsum : ∑ m, B.blockOn (C : Set V) l m * v m = ∑ m ∈ C, B l m * z m := by
        rw [← Finset.sum_subset (Finset.subset_univ C) fun m _ hm => by
          simp only [Matrix.blockOn, Matrix.of_apply, Finset.mem_coe, hm, and_false, if_false,
            zero_mul]]
        refine Finset.sum_congr rfl fun m hm => ?_
        simp only [Matrix.blockOn, Matrix.of_apply, Finset.mem_coe, hv_def, if_pos hm,
          if_pos (And.intro hl hm)]
      rw [hsum]
      simp only [hv_def, if_pos hl]
      exact hBz l hl
    · have hsum : ∑ m, B.blockOn (C : Set V) l m * v m = 0 := by
        refine Finset.sum_eq_zero fun m _ => ?_
        simp only [Matrix.blockOn, Matrix.of_apply, Finset.mem_coe, hl, false_and, if_false,
          zero_mul]
      rw [hsum]
      exact hv l
  exact Matrix.summable_pow_apply_of_spectralRadius_lt_one
    (Matrix.spectralRadius_lt_one_of_pow_mulVec_lt (Matrix.blockOn_nonneg_of_nonneg_on hB) hv
      one_pos hmul) i j

/-- **The Neumann solve is monotone in a nonnegative matrix and a nonnegative source.** If
`0 ≤ A ≤ B` entrywise, the powers of `B` are summable and `0 ≤ d ≤ e`, then
`Σ_k A^k·d ≤ Σ_k B^k·e`. -/
theorem neumannSolve_le_neumannSolve {A B : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hAB : ∀ i j, A i j ≤ B i j) (hB : ∀ i j, Summable fun k => (B ^ k) i j) {d e : V → ℝ}
    (hd : ∀ i, 0 ≤ d i) (hde : ∀ i, d i ≤ e i) (i : V) :
    A.neumannSolve d i ≤ B.neumannSolve e i := by
  have hAs := Matrix.summable_pow_of_le hA hAB hB
  rw [Matrix.neumannSolve_eq_sum_visitation d hAs, Matrix.neumannSolve_eq_sum_visitation e hB]
  refine Finset.sum_le_sum fun j _ => mul_le_mul ?_ (hde j) (hd j) ?_
  · exact Summable.tsum_le_tsum (fun k => Matrix.pow_apply_le_of_entrywise_le hA hAB k i j)
      (hAs i j) (hB i j)
  · exact tsum_nonneg fun k => (Matrix.pow_apply_nonneg hA k i j).trans
      (Matrix.pow_apply_le_of_entrywise_le hA hAB k i j)

/-- **A principal block reads a source only on its index set**: sources agreeing on `C` have the
same Neumann solve on `C`. -/
theorem neumannSolve_blockOn_congr (A : Matrix V V ℝ) (C : Finset V) {d d' : V → ℝ}
    (h : ∀ i ∈ C, d i = d' i) {i : V} (hi : i ∈ C) :
    (A.blockOn (C : Set V)).neumannSolve d i = (A.blockOn (C : Set V)).neumannSolve d' i := by
  refine Matrix.neumannSolve_eq_of_eqOn_of_closed (fun R _ S hS => ?_)
    (fun _ _ _ => rfl) h hi
  by_contra hSC
  apply hS
  simp only [Matrix.blockOn, Matrix.of_apply, Finset.mem_coe, hSC, and_false, if_false]

/-- **Monotonicity on a principal block, from inequalities on the block.** If `0 ≤ A ≤ B` on
`C × C`, the powers of the block `B_C` are summable, and `0 ≤ d ≤ e` on `C`, then
`Σ_k A_C^k·d ≤ Σ_k B_C^k·e` on `C`. -/
theorem neumannSolve_blockOn_le {A B : Matrix V V ℝ} {C : Finset V}
    (hA : ∀ i ∈ C, ∀ j ∈ C, 0 ≤ A i j) (hAB : ∀ i ∈ C, ∀ j ∈ C, A i j ≤ B i j)
    (hB : ∀ i j, Summable fun k => (B.blockOn (C : Set V) ^ k) i j) {d e : V → ℝ}
    (hd : ∀ i ∈ C, 0 ≤ d i) (hde : ∀ i ∈ C, d i ≤ e i) {i : V} (hi : i ∈ C) :
    (A.blockOn (C : Set V)).neumannSolve d i ≤ (B.blockOn (C : Set V)).neumannSolve e i := by
  rw [neumannSolve_blockOn_congr A C (d' := fun l => if l ∈ C then d l else 0)
      (fun l hl => by simp only [if_pos hl]) hi,
    neumannSolve_blockOn_congr B C (d' := fun l => if l ∈ C then e l else 0)
      (fun l hl => by simp only [if_pos hl]) hi]
  refine neumannSolve_le_neumannSolve (Matrix.blockOn_nonneg_of_nonneg_on hA)
    (Matrix.blockOn_le_blockOn hAB) hB (fun l => ?_) (fun l => ?_) i
  · by_cases hl : l ∈ C
    · simp only [if_pos hl]; exact hd l hl
    · simp only [if_neg hl, le_refl]
  · by_cases hl : l ∈ C
    · simp only [if_pos hl]; exact hde l hl
    · simp only [if_neg hl, le_refl]

/-- **The solve splits over the sign of the source**: with summable powers,
`Σ_k M^k·b = Σ_k M^k·b⁺ − Σ_k M^k·b⁻`, `b⁺ = max b 0`, `b⁻ = max (−b) 0`. -/
theorem neumannSolve_eq_sub {M : Matrix V V ℝ} (hM : ∀ i j, Summable fun k => (M ^ k) i j)
    (b : V → ℝ) (i : V) :
    M.neumannSolve b i =
      M.neumannSolve (fun j => max (b j) 0) i - M.neumannSolve (fun j => max (-b j) 0) i := by
  rw [Matrix.neumannSolve_eq_sum_visitation _ hM, Matrix.neumannSolve_eq_sum_visitation _ hM,
    Matrix.neumannSolve_eq_sum_visitation _ hM, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_sub, max_zero_sub_max_neg_zero_eq_self]

/-- **The sign-split enclosure of a Neumann solve on a principal block.** Let
`0 ≤ M̲ ≤ M ≤ M̄` on `C × C`, with the powers of the blocks `M_C` and `M̄_C` summable, and let
`b̲ ≤ b ≤ b̄` on `C`. Then on `C`,
`(I − M̲_C)⁻¹ b̲⁺ − (I − M̄_C)⁻¹ b̲⁻ ≤ (I − M_C)⁻¹ b ≤ (I − M̄_C)⁻¹ b̄⁺ − (I − M̲_C)⁻¹ b̄⁻`,
every inverse read as the Neumann solve of the block. -/
theorem neumannSolve_blockOn_interval {Mlo M Mhi : Matrix V V ℝ} {C : Finset V}
    (hlo : ∀ i ∈ C, ∀ j ∈ C, 0 ≤ Mlo i j) (hloM : ∀ i ∈ C, ∀ j ∈ C, Mlo i j ≤ M i j)
    (hMhi : ∀ i ∈ C, ∀ j ∈ C, M i j ≤ Mhi i j)
    (hM : ∀ i j, Summable fun k => (M.blockOn (C : Set V) ^ k) i j)
    (hMhi' : ∀ i j, Summable fun k => (Mhi.blockOn (C : Set V) ^ k) i j)
    {blo b bhi : V → ℝ} (hblo : ∀ i ∈ C, blo i ≤ b i) (hbhi : ∀ i ∈ C, b i ≤ bhi i)
    {i : V} (hi : i ∈ C) :
    (Mlo.blockOn (C : Set V)).neumannSolve (fun j => max (blo j) 0) i -
        (Mhi.blockOn (C : Set V)).neumannSolve (fun j => max (-blo j) 0) i ≤
      (M.blockOn (C : Set V)).neumannSolve b i ∧
    (M.blockOn (C : Set V)).neumannSolve b i ≤
      (Mhi.blockOn (C : Set V)).neumannSolve (fun j => max (bhi j) 0) i -
        (Mlo.blockOn (C : Set V)).neumannSolve (fun j => max (-bhi j) 0) i := by
  have hM0 : ∀ i ∈ C, ∀ j ∈ C, 0 ≤ M i j := fun i hi j hj => (hlo i hi j hj).trans (hloM i hi j hj)
  rw [neumannSolve_eq_sub hM b i]
  refine ⟨sub_le_sub ?_ ?_, sub_le_sub ?_ ?_⟩
  · exact neumannSolve_blockOn_le hlo hloM hM (fun _ _ => le_max_right _ _)
      (fun j hj => max_le_max (hblo j hj) le_rfl) hi
  · exact neumannSolve_blockOn_le hM0 hMhi hMhi' (fun _ _ => le_max_right _ _)
      (fun j hj => max_le_max (neg_le_neg (hblo j hj)) le_rfl) hi
  · exact neumannSolve_blockOn_le hM0 hMhi hMhi' (fun _ _ => le_max_right _ _)
      (fun j hj => max_le_max (hbhi j hj) le_rfl) hi
  · exact neumannSolve_blockOn_le hlo hloM hM (fun _ _ => le_max_right _ _)
      (fun j hj => max_le_max (neg_le_neg (hbhi j hj)) le_rfl) hi

/-- **Joint continuity of the Neumann solve of a principal block**, from convergence on the block:
if `A_n → A⋆` on `C × C` and `d_n → d⋆` on `C`, the powers of the block `A⋆_C` are summable and,
from some `n` on, so are those of `(A_n)_C`, then `Σ_k (A_n)_C^k·d_n → Σ_k A⋆_C^k·d⋆` on `C`. -/
theorem tendsto_neumannSolve_blockOn {C : Finset V} {A : ℕ → Matrix V V ℝ}
    {Astar : Matrix V V ℝ} {d : ℕ → V → ℝ} {dstar : V → ℝ}
    (hAstar : ∀ i j, Summable fun k => (Astar.blockOn (C : Set V) ^ k) i j)
    (hA : ∀ᶠ n in atTop, ∀ i j, Summable fun k => ((A n).blockOn (C : Set V) ^ k) i j)
    (hAt : ∀ i ∈ C, ∀ j ∈ C, Tendsto (fun n => A n i j) atTop (𝓝 (Astar i j)))
    (hdt : ∀ i ∈ C, Tendsto (fun n => d n i) atTop (𝓝 (dstar i))) {i : V} (hi : i ∈ C) :
    Tendsto (fun n => ((A n).blockOn (C : Set V)).neumannSolve (d n) i) atTop
      (𝓝 ((Astar.blockOn (C : Set V)).neumannSolve dstar i)) := by
  rw [neumannSolve_blockOn_congr Astar C (d' := fun l => if l ∈ C then dstar l else 0)
    (fun l hl => by simp only [if_pos hl]) hi]
  refine Tendsto.congr (fun n => (neumannSolve_blockOn_congr (A n) C
    (d' := fun l => if l ∈ C then d n l else 0) (fun l hl => by simp only [if_pos hl]) hi).symm)
    (Matrix.tendsto_neumannSolve_of_entries hAstar hA (fun a b => ?_) (fun l => ?_) i)
  · by_cases h : a ∈ C ∧ b ∈ C
    · simp only [Matrix.blockOn, Matrix.of_apply, Finset.mem_coe, if_pos h]
      exact hAt a h.1 b h.2
    · simp only [Matrix.blockOn, Matrix.of_apply, Finset.mem_coe, if_neg h]
      exact tendsto_const_nhds
  · by_cases hl : l ∈ C
    · simp only [if_pos hl]
      exact hdt l hl
    · simp only [if_neg hl]
      exact tendsto_const_nhds

end Matrix

end BlockComparison
