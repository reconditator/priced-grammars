/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailReducible
import PricedGrammars.Classical.NonnegMatrix.BlockOnReachConvex
import PricedGrammars.Classical.NonnegMatrix.BlockPowerSeries
import PricedGrammars.Classical.NonnegMatrix.BlockTriangular
import PricedGrammars.Classical.NonnegMatrix.ClassBlockDual
import PricedGrammars.Classical.NonnegMatrix.Subinvariance
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalHeightSteps
import PricedGrammars.DerivationLaw.Growth.PowerLimits

/-!
# Critical classes of a transposed block and the columns no critical class reaches

This module records two facts about a nonnegative matrix and a set of rules closed under
references. The critical classes of the transpose of its block are critical classes of the matrix.
At radius at most one, the entries of the powers that end at a rule no critical class of the set
reaches are geometrically small.

## Main results

* `IsCriticalClass.of_transpose_blockOn` — a critical class of the transposed block on a forward
  closed set is a critical class of the matrix inside the set.
* `exists_pow_apply_le_geometric_of_not_reachable` — at radius at most one, `(A ^ n) R T ≤ K q ^ n`
  with `q < 1` for `R` in a forward closed set `U` and `T` reached by no critical class inside `U`.

## Modeling decisions

* A set is forward closed when no positive entry leaves it.

## Scope

* The matrix is nonnegative.

## Tags

nonnegative matrix, critical class, transpose, geometric decay
-/

@[expose] public section

open Matrix

namespace PricedGrammars.DepthTail

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **A critical class of the transpose of the block on a forward closed set** `U` is a critical
class of the matrix and lies in `U`. Here the matrix is nonnegative. -/
theorem IsCriticalClass.of_transpose_blockOn {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {U : Set V} (hU : A.ForwardClosed U) {C : Set V}
    (hC : DepthTail.IsCriticalClass (A.blockOn U).transpose C) :
    DepthTail.IsCriticalClass A C ∧ C ⊆ U := by
  have h1 : (A.blockOn U).IsClass C := by
    have h := Matrix.isClass_transpose hC.1
    rwa [Matrix.transpose_transpose] at h
  have hsub : C ⊆ U := fun c hc => by
    by_contra hcU
    obtain ⟨k, hk, hpos⟩ := h1.connected c hc c hc
    rw [pow_blockOn_apply_of_notMem hcU hk] at hpos
    exact lt_irrefl _ hpos
  have hreach : ∀ {a b : V}, a ∈ U → A.Reachable a b → (A.blockOn U).Reachable a b :=
    fun {a b} ha ⟨k, hk, hpos⟩ =>
      ⟨k, hk, by rw [Matrix.pow_blockOn_apply_of_forwardClosed hA hU k ha]; exact hpos⟩
  refine ⟨⟨⟨h1.nonempty, fun i hi j hj =>
      Matrix.reachable_of_reachable_blockOn hA U (h1.connected i hi j hj),
      fun v ⟨c, hc, hvc⟩ ⟨c', hc', hcv⟩ => ?_⟩, ?_⟩, hsub⟩
  · have hvU : v ∈ U := by
      obtain ⟨k, -, hpos⟩ := hcv
      exact hU.mem_of_pow_pos hA k (hsub hc') hpos
    exact h1.maximal v ⟨c, hc, hreach hvU hvc⟩ ⟨c', hc', hreach (hsub hc') hcv⟩
  · have h2 := hC.2
    rw [Matrix.blockOn_transpose, Matrix.blockOn_blockOn_of_subset A hsub, Matrix.transpose_map,
      Matrix.spectralRadius_transpose] at h2
    exact h2

/-- **The columns that no critical class reaches.** At radius at most one and `U` forward closed,
there are `K ≥ 0` and `q ∈ (0, 1)` with `(A ^ n) R T ≤ K q ^ n` for every `R ∈ U`, every `n` and
every `T` that no critical class inside `U` reaches. Here `A` is nonnegative. -/
theorem exists_pow_apply_le_geometric_of_not_reachable {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hrad : spectralRadius ℂ (A.map Complex.ofReal) ≤ 1) {U : Set V} (hU : A.ForwardClosed U) :
    ∃ K q : ℝ, 0 ≤ K ∧ 0 < q ∧ q < 1 ∧ ∀ T,
      (∀ C, DepthTail.IsCriticalClass A C → C ⊆ U → ∀ c ∈ C, ¬ A.Reachable c T) →
      ∀ R ∈ U, ∀ n, (A ^ n) R T ≤ K * q ^ n := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨0, 1 / 2, le_rfl, by norm_num, by norm_num, fun T => isEmptyElim T⟩
  have hB : ∀ i j, 0 ≤ (A.blockOn U).transpose i j := fun i j => Matrix.blockOn_nonneg hA U j i
  have hradB : spectralRadius ℂ ((A.blockOn U).transpose.map Complex.ofReal) ≤ 1 := by
    rw [Matrix.transpose_map, Matrix.spectralRadius_transpose]
    exact (Matrix.spectralRadius_blockOn_le hA U).trans hrad
  obtain ⟨K, q, hK, hq0, hq1, h⟩ := exists_pow_apply_le_geometric hB hradB
  refine ⟨K, q, hK, hq0, hq1, fun T hT R hR n => ?_⟩
  have hnd : ruleHeight (A.blockOn U).transpose T ≤ 0 := by
    by_contra hd
    obtain ⟨C, hC, c, hc, hTc⟩ := (one_le_ruleHeight_iff hB).1 (show 1 ≤ ruleHeight _ T by omega)
    obtain ⟨hCA, hCU⟩ := IsCriticalClass.of_transpose_blockOn hA hU hC
    exact hT C hCA hCU c hc (Matrix.reachable_of_reachable_blockOn hA U
      (Matrix.reachable_transpose_iff.1 hTc))
  have h3 := h T hnd R n
  rwa [← Matrix.transpose_pow, Matrix.transpose_apply,
    Matrix.pow_blockOn_apply_of_forwardClosed hA hU n hR] at h3

end PricedGrammars.DepthTail
