/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Topology.Instances.Matrix
public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
public import PricedGrammars.DerivationLaw.Entropy.DiversityLedger
import PricedGrammars.Classical.NonnegMatrix.NeumannInverse
import PricedGrammars.Classical.NonnegMatrix.RealRadiusContinuity
import PricedGrammars.DerivationLaw.Entropy.DerivationEntropyLedger

/-!
# A law of greatest entropy under a whole-grammar radius target

Fix a target `r < 1` for the spectral radius of the whole grammar's mean matrix. The proper laws
(rows `Q`) meeting it form a compact set: the rows lie in a product of unit intervals, and the
constraint is closed because the real spectral radius is continuous. On it the mean matrix is
subcritical, the entropy of the derivations from a start `s` is the visit-weighted row entropy
`Σ_R ((1 − M_Qᵀ)⁻¹ e_s)(R)·H_R(Q)`, which is continuous there, so when some law meets the target
a law of greatest entropy from `s` meeting it exists.

## Main results

* `Skeleton.continuous_meanMatrix` — the mean matrix depends continuously on the rows.
* `Skeleton.isCompact_setOf_realRadius_eq` — the proper laws with a prescribed real spectral
  radius form a compact set, on a grammar.
* `Skeleton.continuousOn_derivationEntropy` — the entropy from `s` is continuous on the
  proper laws of real spectral radius below one.
* `Skeleton.exists_maxEntropy_of_realRadius_eq` — the existence of a law of greatest
  entropy from `s` among the proper laws of real spectral radius `r < 1`, when some law has it.

## Modeling decisions

* **A law is its rows** `Q : G.ProdFun`, a finite product of reals with the product topology;
  it is proper (nonnegative rows summing to one at every rule); strict positivity is not asked.
* **The radius** is the `Matrix.realRadius` of `meanMatrix Q`; below one it makes the law
  subcritical (`Matrix.realRadius_lt_one_iff`).
* **The entropy** is the `derivationEntropy Q s`.

## Scope

Only existence is proved. Uniqueness and strict positivity of a maximiser are not claimed (they
are open). The start `s` need not reach every rule.

## Tags

maximum entropy, spectral radius, compactness, derivation entropy
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

omit [DecidableEq V] in
/-- **The mean matrix depends continuously on the rows.** -/
theorem continuous_meanMatrix : Continuous fun Q : G.ProdFun => G.meanMatrix Q := by
  refine continuous_pi fun R => continuous_pi fun S => ?_
  simp only [meanMatrix_apply]
  fun_prop

omit [DecidableEq V] in
/-- The rows of a proper law lie in `[0, 1]`. -/
theorem mem_Icc_of_isProperLaw {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (R : V)
    (p : G.Production R) : Q R p ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨hQ.1 R p, ?_⟩
  rw [← hQ.2 R]
  exact Finset.single_le_sum (fun q _ => hQ.1 R q) (Finset.mem_univ p)

/-- **The proper laws with a prescribed real spectral radius form a compact set**, on a grammar
with at least one rule. -/
theorem isCompact_setOf_realRadius_eq [Nonempty V] (r : ℝ) :
    IsCompact {Q : G.ProdFun | G.IsProperLaw Q ∧ Matrix.realRadius (G.meanMatrix Q) = r} := by
  have hbox : IsCompact (Set.univ.pi fun R : V => Set.univ.pi fun _ : G.Production R =>
      Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun R => isCompact_univ_pi fun _ => isCompact_Icc
  refine hbox.of_isClosed_subset ?_ fun Q ⟨hQ, _⟩ => ?_
  · refine IsClosed.inter ?_ ?_
    · refine IsClosed.inter ?_ ?_
      · change IsClosed {Q : G.ProdFun | ∀ R (p : G.Production R), 0 ≤ Q R p}
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun R => isClosed_iInter fun p =>
          isClosed_le continuous_const ((continuous_apply p).comp (continuous_apply R))
      · change IsClosed {Q : G.ProdFun | ∀ R, ∑ p : G.Production R, Q R p = 1}
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun R =>
          isClosed_eq (continuous_finsetSum _ fun p _ =>
            (continuous_apply p).comp (continuous_apply R)) continuous_const
    · exact isClosed_eq (Matrix.continuous_toReal_spectralRadius_real.comp
        continuous_meanMatrix) continuous_const
  · simp only [Set.mem_pi, Set.mem_univ, true_implies]
    exact fun R p => mem_Icc_of_isProperLaw hQ R p

/-- The entropy from `s` of a proper law of real spectral radius below one, as the
visit-weighted row entropy through the resolvent `(1 − M_Qᵀ)⁻¹`. -/
theorem derivationEntropy_eq_sum_inv_mulVec {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hρ : Matrix.realRadius (G.meanMatrix Q) < 1) (s : V) :
    G.derivationEntropy Q s =
      ∑ R, (Matrix.mulVec (1 - (G.meanMatrix Q).transpose)⁻¹ (Pi.single s 1)) R *
        DerivationLaw.ruleEntropy G Q R := by
  have hsub : G.IsSubcriticalLaw Q := (Matrix.realRadius_lt_one_iff _).1 hρ
  rw [EntropyLedger.derivationEntropy_eq_sum_neumannSolve_mul G hQ hsub s,
    Matrix.inv_one_sub_mulVec_eq_neumannSolve]
  intro i j
  exact (Matrix.summable_pow_apply_of_realRadius_lt_one hρ j i).congr fun k => by
    rw [← Matrix.transpose_pow, Matrix.transpose_apply]

/-- **The entropy from `s` is continuous on the proper laws of real spectral radius below one.** -/
theorem continuousOn_derivationEntropy (s : V) :
    ContinuousOn (fun Q : G.ProdFun => G.derivationEntropy Q s)
      {Q : G.ProdFun | G.IsProperLaw Q ∧ Matrix.realRadius (G.meanMatrix Q) < 1} := by
  intro Q ⟨hQ, hρ⟩
  refine ContinuousAt.continuousWithinAt ?_ |>.congr (fun Q' ⟨hQ', hρ'⟩ =>
    derivationEntropy_eq_sum_inv_mulVec hQ' hρ' s) (derivationEntropy_eq_sum_inv_mulVec hQ hρ s)
  have hA : Continuous fun Q : G.ProdFun => 1 - (G.meanMatrix Q).transpose :=
    continuous_const.sub continuous_meanMatrix.matrix_transpose
  have hunit : IsUnit (1 - (G.meanMatrix Q).transpose).det := by
    rw [← Matrix.transpose_one, ← Matrix.transpose_sub, Matrix.det_transpose]
    exact Matrix.isUnit_det_one_sub_of_realRadius_lt_one hρ
  obtain ⟨u, hu⟩ := hunit
  have hinv : ContinuousAt (fun Q : G.ProdFun => (1 - (G.meanMatrix Q).transpose)⁻¹) Q :=
    (continuousAt_matrix_inv _ (hu ▸ NormedRing.inverse_continuousAt u)).comp hA.continuousAt
  have hcoord : ∀ R, ContinuousAt (fun Q : G.ProdFun =>
      (Matrix.mulVec (1 - (G.meanMatrix Q).transpose)⁻¹ (Pi.single s 1)) R) Q := fun R => by
    simp only [Matrix.mulVec, dotProduct]
    refine tendsto_finsetSum _ fun j _ => ?_
    have h : ContinuousAt (fun Q : G.ProdFun => (1 - (G.meanMatrix Q).transpose)⁻¹ R j) Q :=
      (continuous_apply_apply (ρ := fun _ _ => ℝ) R j).continuousAt.comp hinv
    exact h.mul continuousAt_const
  have hH : ∀ R, Continuous fun Q : G.ProdFun => DerivationLaw.ruleEntropy G Q R := fun R => by
    simp only [DerivationLaw.ruleEntropy, InformationTheory.entropy]
    exact continuous_finsetSum _ fun p _ =>
      Real.continuous_negMulLog.comp ((continuous_apply p).comp (continuous_apply R))
  exact tendsto_finsetSum _ fun R _ => (hcoord R).mul (hH R).continuousAt

/-- **A law of greatest entropy under a whole-grammar radius target exists.** On a grammar,
for a target `r < 1` of the real spectral radius of the mean matrix that some
proper law meets, some proper law meeting it has entropy from `s` at least that of every proper
law meeting it. -/
theorem exists_maxEntropy_of_realRadius_eq (s : V) {r : ℝ} (hr : r < 1)
    (hfeas : ∃ Q : G.ProdFun, G.IsProperLaw Q ∧ Matrix.realRadius (G.meanMatrix Q) = r) :
    ∃ Q : G.ProdFun, G.IsProperLaw Q ∧ Matrix.realRadius (G.meanMatrix Q) = r ∧
      ∀ Q' : G.ProdFun, G.IsProperLaw Q' → Matrix.realRadius (G.meanMatrix Q') = r →
        G.derivationEntropy Q' s ≤ G.derivationEntropy Q s := by
  have : Nonempty V := ⟨s⟩
  have hK := isCompact_setOf_realRadius_eq (G := G) r
  have hcont := (continuousOn_derivationEntropy (G := G) s).mono
    fun Q (hQ : G.IsProperLaw Q ∧ Matrix.realRadius (G.meanMatrix Q) = r) => ⟨hQ.1, hQ.2 ▸ hr⟩
  obtain ⟨Q, hQK, hmax⟩ := hK.exists_isMaxOn hfeas hcont
  exact ⟨Q, hQK.1, hQK.2, fun Q' hQ' hρ' => hmax ⟨hQ', hρ'⟩⟩

end Skeleton

end PricedGrammars
