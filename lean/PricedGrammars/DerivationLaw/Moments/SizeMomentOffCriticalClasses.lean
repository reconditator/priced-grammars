/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailReducible
public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
public import PricedGrammars.DerivationLaw.BranchingProcess.Tail
import PricedGrammars.ChargedOperator.AssignMatrixPattern
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailShiftedBelow
import PricedGrammars.DerivationLaw.BranchingProcess.TiltSupersolution

/-!
# The size of a derivation from a rule that reaches no critical class

Let `Q` be a proper law whose mean matrix has spectral radius at most one. From a rule that reaches
no critical class the size of a derivation has a finite exponential moment, whatever the critical
classes elsewhere in the grammar are and whether they reach each other: the rules it reaches form a
set closed under references on which the block of the mean matrix has spectral radius below one.

## Main results

* `PricedGrammars.Skeleton.exists_mgf_rowsLaw_ne_top_of_forall_not_reachable` — one `z > 1` with
  `Σ_τ P(τ) z^{|τ|}` finite at every rule that reaches no critical class.

## Modeling decisions

* A class of the mean matrix is critical when the block of the matrix on it has spectral radius
  one; "reaches" is by a path of positive length, so a rule of a critical class reaches that class.
* The proof reads the law on the skeleton in which every other rule has lost its references; there
  the whole mean matrix has spectral radius below one.

## Scope

The multiplier `z` is not computed. Nothing is said at a rule that reaches a critical class.

## Tags

derivation size, exponential moment, critical class
-/

@[expose] public section

open PricedGrammars.DepthTail
open scoped ENNReal

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : G.ProdFun}

/-- **An exponential moment of the size below the critical classes.** Let `Q` be a proper law whose
mean matrix has spectral radius at most one. There is `z > 1` such that `Σ_τ P(τ) z^{|τ|}`, the sum
over the derivations from `R`, is finite at every rule `R` that reaches no critical class. -/
theorem exists_mgf_rowsLaw_ne_top_of_forall_not_reachable (hQ : G.IsProperLaw Q)
    (hrad : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) ≤ 1) :
    ∃ z : ℝ, 1 < z ∧ ∀ R, (¬ ∃ C, IsCriticalClass (G.meanMatrix Q) C ∧
      ∃ c ∈ C, Matrix.Reachable (G.meanMatrix Q) R c) →
        DerivationLaw.mgf (G.rowsLaw Q hQ) (ENNReal.ofReal z) R ≠ ⊤ := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨2, one_lt_two, fun R => hV.elim R⟩
  set M := G.meanMatrix Q with hMdef
  have hM : ∀ i j, 0 ≤ M i j := fun i j => by
    rw [hMdef, G.meanMatrix_apply]
    exact Finset.sum_nonneg fun p _ => mul_nonneg (hQ.1 i p) (Nat.cast_nonneg _)
  set N : Set V := noCrit M with hN
  have hNR : ∀ {R}, (¬ ∃ C, IsCriticalClass M C ∧ ∃ c ∈ C, Matrix.Reachable M R c) → R ∈ N :=
    fun h C hC c hc hr => h ⟨C, hC, c, hc, hr⟩
  -- a production of positive probability of a rule of `N` references rules of `N` only
  have hclosed : ∀ R ∈ N, ∀ p, Q R p ≠ 0 → ∀ S, G.mult R p S ≠ 0 → S ∈ N := by
    intro R hR p hp S hS C hC c hc hr
    refine hR C hC c hc ((Matrix.reachable_of_apply_pos ?_).trans hM hr)
    rw [hMdef]
    exact meanMatrix_pos_of_pos_of_mult_ne_zero (hQ.1 R) ((hQ.1 R p).lt_of_ne' hp) hS
  -- the skeleton in which the rules off `N` have lost their references
  let H : Skeleton V := { G with mult := fun R p S => if R ∈ N then G.mult R p S else 0 }
  have hHM : H.meanMatrix Q = Matrix.blockOn M N := by
    ext i j
    rw [H.meanMatrix_apply]
    by_cases hi : i ∈ N
    · have h1 : ∑ p, Q i p * (H.mult i p j : ℝ) = M i j := by
        rw [hMdef, G.meanMatrix_apply]
        exact Finset.sum_congr rfl fun p _ => by simp [H, hi]
      by_cases hj : j ∈ N
      · rw [Matrix.blockOn_of_mem hi hj]; exact h1
      · rw [Matrix.blockOn_of_notMem_right hj]
        refine Finset.sum_eq_zero fun p _ => ?_
        by_contra hne
        have hp : Q i p ≠ 0 := left_ne_zero_of_mul hne
        have hm : G.mult i p j ≠ 0 := by
          have := right_ne_zero_of_mul hne
          simpa [H, hi] using this
        exact hj (hclosed i hi p hp j hm)
    · rw [Matrix.blockOn_of_notMem_left hi]
      exact Finset.sum_eq_zero fun p _ => by simp [H, hi]
  have hsub : spectralRadius ℂ ((H.meanMatrix Q).map Complex.ofReal) < 1 := by
    rw [hHM]
    refine spectralRadius_blockOn_notReach_lt_one hM hrad fun C hC c hc hcN => ?_
    exact hcN C hC c hc (hC.1.connected c hc c hc)
  obtain ⟨z, hz, Z, hZ1, hZ⟩ := TiltSupersolution.exists_tiltSupersolution_assign (G := H) Q
    hQ.1 hQ.2 hsub
  refine ⟨z, hz, fun R hR => ?_⟩
  -- on `N` the supersolution of `H` is one of `G`; off `N` the value `⊤` is one
  have hy : DerivationLaw.IsTiltSupersolution (G.rowsLaw Q hQ) (ENNReal.ofReal z)
      (fun S => if S ∈ N then ENNReal.ofReal (Z S) else ⊤) := by
    intro T
    by_cases hT : T ∈ N
    · simp only [if_pos hT]
      have hreal := hZ T
      rw [tiltOp] at hreal
      refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal hreal)
      rw [ENNReal.ofReal_sum_of_nonneg fun p _ => mul_nonneg
        (mul_nonneg (hQ.1 T p) (by linarith)) (Finset.prod_nonneg fun S _ =>
          pow_nonneg (zero_le_one.trans (hZ1 S)) _)]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : Q T p = 0
      · simp [rowsLaw_productionLaw_apply, hp]
      · rw [rowsLaw_productionLaw_apply, ENNReal.ofReal_mul (mul_nonneg (hQ.1 T p) (by linarith)),
          ENNReal.ofReal_mul (hQ.1 T p), ENNReal.ofReal_prod_of_nonneg fun S _ =>
            pow_nonneg (zero_le_one.trans (hZ1 S)) _]
        congr 1
        refine Finset.prod_congr rfl fun S _ => ?_
        rw [ENNReal.ofReal_pow (zero_le_one.trans (hZ1 S))]
        have hm : H.mult T p S = G.mult T p S := by simp [H, hT]
        rw [hm]
        by_cases hS : S ∈ N
        · rw [if_pos hS]
        · have h0 : G.mult T p S = 0 := by
            by_contra hne
            exact hS (hclosed T hT p hp S hne)
          simp [h0]
    · simp only [if_neg hT, le_top]
  refine ne_top_of_le_ne_top ?_ (DerivationLaw.mgf_le _ _ hy R)
  rw [if_pos (hNR hR)]
  exact ENNReal.ofReal_ne_top

end PricedGrammars.Skeleton
