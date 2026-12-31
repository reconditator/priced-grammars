/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.EnumeratedPresentation
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.Analysis.ENNRealSeries
import PricedGrammars.Classical.NonnegKernel.FiniteApproximation
import PricedGrammars.Classical.PolynomialSystem.LeastSolution
import PricedGrammars.Countable.ComputableTreeSystem

/-!
# The tree total and the powers of the mean matrix on an enumerated presentation

On an enumerated presentation a rule may have infinitely many productions, so a value that sums
over the productions of a rule is not computed, only approached from below by cutting the rows at a
stage. This file does it for the tree total, which at the rows of a law is the finishing
probability, and for the powers of the mean matrix.

## Main results

* `CountableSkeleton.extinctionVector_iSup_of_monotone` — the tree total is continuous along
  increasing sequences of rows.
* `CountableSkeleton.EnumeratedPresentation.isLowerSemicomputable_extinctionVector` — on an
  enumerated presentation the tree total of a computable row is lower semicomputable, uniformly in
  the parameter and the rule.
* `CountableSkeleton.EnumeratedPresentation.cutSkeleton_meanMatrix`,
  `CountableSkeleton.EnumeratedPresentation.iSup_cutSkeleton_meanMatrix_pow` — the mean matrices of
  the cut skeletons increase, and their powers increase to the powers of the mean matrix.

## Modeling decisions

* The cut at stage `N` keeps the productions numbered at most `N`; it is the library's
  `EnumeratedPresentation.cutSkeleton`, which has finitely many productions at every rule and a
  computable presentation.
* Rows have any values in `[0, ∞]`; no law is asked.

## Scope

* Upper semicomputability of the tree total is not stated here; on the binary code chains, with
  finitely many productions at every rule, finishing is not computable as a predicate of the code
  (`CountableSkeleton.HaltingChainWitness.binaryLaw_finishing_hard`).

## Tags

countable skeleton, enumerated presentation, tree total, finishing probability, mean matrix
-/

@[expose] public section

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

section Continuity

variable {V : Type*} {G : CountableSkeleton V}

/-- The tree total does not decrease when the rows increase. -/
theorem extinctionVector_mono {Q Q' : ∀ R, G.Production R → ℝ≥0∞} (h : Q ≤ Q') :
    G.extinctionVector Q ≤ G.extinctionVector Q' :=
  OrderHom.lfp.monotone fun s R ↦ by
    simp only [generatingMap_apply]
    exact ENNReal.tsum_le_tsum fun p ↦ mul_le_mul' (h R p) le_rfl

/-- **The tree total is continuous along increasing sequences of rows**: the tree total of the
supremum of an increasing sequence of rows is the supremum of their tree totals. -/
theorem extinctionVector_iSup_of_monotone {Q : ℕ → ∀ R, G.Production R → ℝ≥0∞} (hQ : Monotone Q) :
    G.extinctionVector (fun R p ↦ ⨆ N, Q N R p) = ⨆ N, G.extinctionVector (Q N) := by
  have hmono : Monotone fun N ↦ G.extinctionVector (Q N) := fun _ _ h ↦
    extinctionVector_mono (hQ h)
  refine le_antisymm (extinctionVector_le_of_generatingMap_le fun R ↦ ?_)
    (iSup_le fun N ↦ extinctionVector_mono fun R p ↦ le_iSup (fun N ↦ Q N R p) N)
  have hprod : ∀ p : G.Production R, Monotone fun N ↦
      (G.mult R p).prod fun S k ↦ G.extinctionVector (Q N) S ^ k := fun p i j hij ↦ by
    simp only [Finsupp.prod]
    gcongr
    exact hmono hij _
  have hterm : ∀ p : G.Production R,
      (⨆ N, Q N R p) * (G.mult R p).prod (fun S k ↦ (⨆ N, G.extinctionVector (Q N)) S ^ k) =
        ⨆ N, Q N R p * (G.mult R p).prod fun S k ↦ G.extinctionVector (Q N) S ^ k := fun p ↦ by
    rw [← ENNReal.iSup_mul_iSup_of_monotone (fun i j hij ↦ hQ hij R p) (hprod p)]
    congr 1
    simp only [Finsupp.prod, iSup_apply]
    rw [← ENNReal.prod_iSup_of_monotone (f := fun S N ↦ G.extinctionVector (Q N) S ^ G.mult R p S)
      _ fun S i j hij ↦ pow_le_pow_left' (hmono hij S) _]
    refine Finset.prod_congr rfl fun S _ ↦ ?_
    exact ENNReal.iSup_pow _ _
  rw [generatingMap_apply]
  simp_rw [hterm]
  rw [ENNReal.tsum_iSup_of_monotone fun p i j hij ↦ mul_le_mul' (hQ hij R p) (hprod p hij),
    iSup_apply]
  refine iSup_mono fun N ↦ le_of_eq ?_
  rw [← generatingMap_apply]
  exact congrFun (OrderHom.map_lfp (G.generatingMap (Q N))) R

end Continuity

namespace EnumeratedPresentation

variable {α V : Type*} [Primcodable α] [Primcodable V] {G : α → CountableSkeleton V}
  (E : EnumeratedPresentation G)

include E

/-- **A sum over the productions of the cut skeleton is a sum over the kept productions**: for a
function of the reference counts, weighed by the row. -/
theorem sum_cutShares_mul (Q : ∀ a R, (G a).Production R → ℝ≥0∞) (q : α × ℕ) (R : V)
    (φ : (V →₀ ℕ) → ℝ≥0∞) :
    ∑' k, E.cutShares Q q R k * φ ((E.cutSkeleton q).mult R k) =
      ∑' p, (G q.1).keptShares (Q q.1) (E.keptSet q.1 q.2) R p * φ ((G q.1).mult R p) := by
  set e := E.prodEquiv q.1 R
  set f : (G q.1).Production R → ℝ≥0∞ := fun p ↦
    (G q.1).keptShares (Q q.1) (E.keptSet q.1 q.2) R p * φ ((G q.1).mult R p)
  set g : ℕ → ℝ≥0∞ := fun k ↦ if h : (E.enum q.1 (R, k)).isSome then f (e.symm ⟨k, h⟩) else 0
  have hg : ∀ k, q.2 < k → g k = 0 := fun k hk ↦ by
    simp only [g]
    split_ifs with h
    · simp only [f, keptShares_apply]
      rw [Set.indicator_of_notMem (by simp [keptSet, e]; omega), zero_mul]
    · rfl
  have hR : ∑' p, f p = ∑ k ∈ Finset.range (q.2 + 1), g k := by
    rw [← e.symm.tsum_eq f]
    have hsupp : Function.support g ⊆ Set.range (Subtype.val :
        {k : ℕ // (E.enum q.1 (R, k)).isSome} → ℕ) := fun k hk ↦ by
      by_contra hn
      refine hk ?_
      simp only [g]
      rw [dif_neg fun h ↦ hn ⟨⟨k, h⟩, rfl⟩]
    calc ∑' s, f (e.symm s) = ∑' s : {k : ℕ // (E.enum q.1 (R, k)).isSome}, g s.1 :=
          tsum_congr fun s ↦ by simp only [g, dif_pos s.2]
      _ = ∑' k, g k := Function.Injective.tsum_eq Subtype.val_injective hsupp
      _ = ∑ k ∈ Finset.range (q.2 + 1), g k :=
          tsum_eq_sum fun k hk ↦ hg k (by simpa using hk)
  rw [hR]
  change ∑' k : Fin (q.2 + 1), _ = _
  rw [tsum_fintype, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [g, cutShares]
  split_ifs with h
  · simp only [f, keptShares_apply]
    rw [Set.indicator_of_mem (by simp [keptSet, e]; omega)]
  · exact zero_mul _

/-- The tree total of the cut skeleton is the tree total at the kept rows. -/
theorem cutSkeleton_extinctionVector (Q : ∀ a R, (G a).Production R → ℝ≥0∞) (q : α × ℕ) :
    (E.cutSkeleton q).extinctionVector (E.cutShares Q q) =
      (G q.1).extinctionVector ((G q.1).keptShares (Q q.1) (E.keptSet q.1 q.2)) := by
  have h : (E.cutSkeleton q).generatingMap (E.cutShares Q q) =
      (G q.1).generatingMap ((G q.1).keptShares (Q q.1) (E.keptSet q.1 q.2)) := by
    ext s R
    rw [generatingMap_apply, generatingMap_apply]
    exact E.sum_cutShares_mul Q q R fun c ↦ c.prod fun S k ↦ s S ^ k
  rw [extinctionVector, extinctionVector, h]

/-- The rows are the supremum of the kept rows, which increase. -/
theorem monotone_keptShares_keptSet (Q : ∀ a R, (G a).Production R → ℝ≥0∞) (a : α) :
    (Monotone fun N ↦ (G a).keptShares (Q a) (E.keptSet a N)) ∧
      (fun R p ↦ ⨆ N, (G a).keptShares (Q a) (E.keptSet a N) R p) = Q a := by
  refine ⟨fun N N' h R p ↦ ?_, ?_⟩
  · simp only [keptShares_apply]
    exact Set.indicator_le_indicator_of_subset (E.keptSet_mono a h R) (fun _ ↦ bot_le) p
  · funext R p
    obtain ⟨N, hN⟩ := E.exists_mem_keptSet a R p
    refine le_antisymm (iSup_le fun N ↦ keptShares_le _ _ R p) (le_trans ?_ (le_iSup _ N))
    rw [keptShares_apply, Set.indicator_of_mem hN]

/-- **The tree total is lower semicomputable on an enumerated presentation**, for a computable row
with values in `[0, ∞]`, uniformly in the parameter and the rule. At the rows of a law it is the
finishing probability. A rule may have infinitely many productions. -/
theorem isLowerSemicomputable_extinctionVector {Q : ∀ a R, (G a).Production R → ℝ≥0∞}
    (hQ : E.IsComputableRow Q) :
    ENNReal.IsLowerSemicomputable fun q : α × V ↦ (G q.1).extinctionVector (Q q.1) q.2 := by
  have h := ENNReal.IsLowerSemicomputable.iSup (y := fun (q : α × V) (N : ℕ) ↦
    (E.cutSkeleton (q.1, N)).extinctionVector (E.cutShares Q (q.1, N)) q.2)
    ((E.cutPresentation.isLowerSemicomputable_extinctionVector
      (E.isComputableRow_cutShares hQ)).comp
        (((Computable.fst.comp Computable.fst).pair Computable.snd).pair
          (Computable.snd.comp Computable.fst)))
  convert h using 2 with q
  simp only [cutSkeleton_extinctionVector]
  obtain ⟨h1, h2⟩ := E.monotone_keptShares_keptSet Q q.1
  conv_lhs => rw [← h2, extinctionVector_iSup_of_monotone h1, iSup_apply]

/-- The mean matrix of the cut skeleton is the mean matrix at the kept rows. -/
theorem cutSkeleton_meanMatrix (Q : ∀ a R, (G a).Production R → ℝ≥0∞) (q : α × ℕ) :
    (E.cutSkeleton q).meanMatrix (E.cutShares Q q) =
      (G q.1).meanMatrix ((G q.1).keptShares (Q q.1) (E.keptSet q.1 q.2)) := by
  funext R S
  exact E.sum_cutShares_mul Q q R fun c ↦ (c S : ℝ≥0∞)

/-- **The powers of the mean matrix are approached from below by the cuts.** -/
theorem iSup_cutSkeleton_meanMatrix_pow (Q : ∀ a R, (G a).Production R → ℝ≥0∞) (a : α) (n : ℕ)
    (R S : V) : ⨆ N, ((E.cutSkeleton (a, N)).meanMatrix (E.cutShares Q (a, N)) ^ n) R S =
      ((G a).meanMatrix (Q a) ^ n) R S := by
  obtain ⟨h1, h2⟩ := E.monotone_keptShares_keptSet Q a
  simp only [cutSkeleton_meanMatrix]
  refine NonnegKernel.pow_apply_eq_iSup_of_monotone
    (fun N ↦ (G a).meanMatrix ((G a).keptShares (Q a) (E.keptSet a N)))
    (fun N N' h R S ↦ ENNReal.tsum_le_tsum fun p ↦ mul_le_mul' (h1 h R p) le_rfl)
    (fun R S ↦ ?_) n R S
  simp only [meanMatrix_apply]
  rw [← ENNReal.tsum_iSup_of_monotone (f := fun p N ↦
    (G a).keptShares (Q a) (E.keptSet a N) R p * ((G a).mult R p S : ℝ≥0∞))
      fun p i j hij ↦ mul_le_mul' (h1 hij R p) le_rfl]
  refine tsum_congr fun p ↦ ?_
  rw [← ENNReal.iSup_mul]
  exact congrArg (· * _) (congrFun (congrFun h2 R) p)

end EnumeratedPresentation

end CountableSkeleton

end PricedGrammars
