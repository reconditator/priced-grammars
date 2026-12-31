/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.SizeBiasedShares
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.SimpleRing.Principal
import PricedGrammars.Classical.NonnegMatrix.Perron
import PricedGrammars.Classical.NonnegMatrix.RealRadiusAlgebraic

/-!
# Algebraicity of the end shares at the wall of a strictly positive rational law

At a strictly positive law `Q` on a finite skeleton, a cyclic component `C` carries a right Perron
vector of the block of the mean matrix `M_Q` on `C`, unique up to a positive factor, and the
size-biased shares `m^sb_C(Q)` (the end shares at the wall of `C`) are read from it. When the law
and the block's spectral radius `ρ(M_Q|_C)` lie in a subfield `K` of `ℝ`, the kernel of
`ρ(M_Q|_C)·1 − M_Q|_C` is spanned by a vector with coordinates in `K`, so a Perron vector, and
hence the size-biased shares, can be taken in `K`. At a rational law the block's spectral radius is
an algebraic number, and with `K` the real algebraic numbers the end shares are algebraic.

## Main results

* `Skeleton.exists_isRightPerronVectorOn_mem` — at a strictly positive law with values in `K`
  and a cyclic component whose block radius lies in `K`, some right Perron vector of the block
  has every coordinate in `K`.
* `Skeleton.sizeBiasedShares_mem` — under the same hypotheses the size-biased shares lie in `K`
  at every production of every rule of `C`.
* `Skeleton.isAlgebraic_componentRadius_meanMatrix_of_rat` — the block radius of a law with
  nonnegative rational values is algebraic.
* `Skeleton.isAlgebraic_sizeBiasedShares_of_rat` — at a strictly positive rational law, the
  size-biased shares at every cyclic component are algebraic at every production of its rules.

## Modeling decisions

* **The end shares at the wall** of `C` are the library's `G.sizeBiasedShares Q C`; the block
  radius is `(G.meanMatrix Q).componentRadius C`, the spectral radius of the zero-padded block.
  No radius is fixed: the statements hold at any block radius, critical or not.
* **A subfield of `ℝ`** is Mathlib's `Subfield ℝ`; the real algebraic numbers are
  `(algebraicClosure ℚ ℝ).toSubfield`. A Perron vector in `K` is a real vector whose coordinates
  lie in `K`.

## Scope

* A strictly positive law and a cyclic component are asked, as for the size-biased shares
  themselves; nothing is claimed here off `C` or at a component without a cycle.
* Algebraicity is proved at rational laws; at a law with algebraic, non-rational values the
  field statement `Skeleton.sizeBiasedShares_mem` applies once the block radius is known to lie
  in the field, which is not proved here.

## Tags

wall, Perron vector, size-biased shares, algebraic number, subfield
-/

@[expose] public section

open Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **A Perron vector in the field of the law.** At a strictly positive law with values in a
subfield `K` of `ℝ`, on a cyclic component `C` whose block radius lies in `K`, some right Perron
vector of the block of the mean matrix on `C` has every coordinate in `K`. -/
theorem exists_isRightPerronVectorOn_mem (K : Subfield ℝ) {Q : G.ProdFun}
    (hQ : G.IsPositiveLaw Q) (hQK : ∀ R (p : G.Production R), Q R p ∈ K) {C : Finset V}
    (hC : C ∈ Condensation.cycComponents G) (hρK : (G.meanMatrix Q).componentRadius C ∈ K) :
    ∃ u : V → ℝ, (∀ R, u R ∈ K) ∧ G.IsRightPerronVectorOn Q C u := by
  classical
  set ρ := (G.meanMatrix Q).componentRadius C
  set f : K →+* ℝ := K.subtype
  obtain ⟨v, hv⟩ := exists_isRightPerronVectorOn hQ hC
  have hcl := isClass_meanMatrix hQ hC
  have hM : ∀ i j, 0 ≤ G.meanMatrix Q i j := G.meanMatrix_nonneg fun R p ↦ (hQ R p).le
  obtain ⟨c₀, hc₀⟩ := hcl.nonempty
  have : Nonempty ↥(C : Set V) := ⟨⟨c₀, hc₀⟩⟩
  set A := (G.meanMatrix Q).submatrix (fun x : ↥(C : Set V) ↦ (x : V))
    (fun x : ↥(C : Set V) ↦ (x : V)) with hA
  have hirr : ∀ a b : ↥(C : Set V), ∃ k, 0 < (A ^ k) a b := fun a b ↦ by
    obtain ⟨k, -, hk⟩ := hcl.connected a a.2 b b.2
    exact ⟨k, Matrix.IsClass.pow_pos_submatrix hM hcl k a b hk⟩
  have hsum : ∀ (x : V → ℝ) (a : ↥(C : Set V)),
      (A *ᵥ fun b ↦ x b) a = ∑ S ∈ C, G.meanMatrix Q a S * x S := fun x a ↦ by
    rw [Matrix.mulVec, dotProduct]
    exact (Finset.sum_subtype C (fun _ ↦ Iff.rfl) (fun S ↦ G.meanMatrix Q a S * x S)).symm
  have hAK : ∀ a b : ↥(C : Set V), A a b ∈ K := fun a b ↦ by
    simp only [hA, Matrix.submatrix_apply, meanMatrix, Matrix.of_apply]
    exact sum_mem fun p _ ↦ mul_mem (hQK _ p) (natCast_mem K _)
  set N : Matrix ↥(C : Set V) ↥(C : Set V) K := Matrix.of fun a b ↦ ⟨A a b, hAK a b⟩
  have hAN : N.map f = A := by ext a b; rfl
  set ρK : K := ⟨ρ, hρK⟩
  have hvA : (A *ᵥ fun b : ↥(C : Set V) ↦ v b) = ρ • fun b : ↥(C : Set V) ↦ v b := by
    funext a
    rw [hsum, hv.2 a a.2]
    rfl
  have h1 : (ρ • (1 : Matrix _ _ ℝ) - A) = (ρK • (1 : Matrix _ _ K) - N).map f := by
    rw [Matrix.map_sub _ (map_sub f), hAN]
    congr 1
    ext a b
    by_cases h : a = b <;> simp [h, ρK, f]
  have hdet : (ρ • (1 : Matrix _ _ ℝ) - A).det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨fun b : ↥(C : Set V) ↦ v b, fun h0 ↦ (hv.1 c₀ hc₀).ne' (congrFun h0 ⟨c₀, hc₀⟩), ?_⟩
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hvA, sub_self]
  have hdetK : (ρK • (1 : Matrix _ _ K) - N).det = 0 := by
    apply K.subtype_injective
    rw [map_zero, ← hdet, h1]
    exact RingHom.map_det f _
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdetK
  have hNw : N *ᵥ w = ρK • w := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hw
    exact hw.symm
  have hAw : ∀ a, (A *ᵥ fun b ↦ f (w b)) a = ρ * f (w a) := by
    intro a
    rw [← hAN]
    change (N.map f *ᵥ (f ∘ w)) a = _
    rw [← RingHom.map_mulVec, hNw]
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]
    rfl
  obtain ⟨t, ht⟩ := Matrix.eq_smul_of_mulVec_eq (A := A) (fun a b ↦ hM a b) hirr
    (z := fun b ↦ v b) (w := fun b ↦ f (w b)) (r := ρ)
    (fun a ↦ hv.1 a a.2) (fun a ↦ by rw [hsum]; exact hv.2 a a.2) hAw
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact hw0 (funext fun a ↦ K.subtype_injective ((ht a).trans (zero_mul _)))
  set σ : ℝ := if (0 : ℝ) < t then 1 else -1 with hσ
  have hσK : σ ∈ K := by
    rw [hσ]; split_ifs
    · exact one_mem K
    · exact neg_mem (one_mem K)
  have hst : 0 < σ * t := by
    rcases ht0.lt_or_gt with htn | htp
    · rw [hσ, if_neg (not_lt.2 htn.le)]; linarith
    · rw [hσ, if_pos htp]; linarith
  set we : V → ℝ := fun S ↦ if h : S ∈ C then f (w ⟨S, h⟩) else 0 with hwe_def
  have hwe : (fun b : ↥(C : Set V) ↦ we b) = fun b ↦ f (w b) := by
    funext b
    simp [we]
  refine ⟨σ • we, fun R ↦ ?_, fun R hR ↦ ?_, fun R hR ↦ ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, we]
    split_ifs
    · exact mul_mem hσK (w _).2
    · rw [mul_zero]; exact zero_mem K
  · simp only [Pi.smul_apply, smul_eq_mul, we, dif_pos hR]
    rw [ht ⟨R, hR⟩, ← mul_assoc]
    exact mul_pos hst (hv.1 R hR)
  · have h2 : ρ * f (w ⟨R, hR⟩) = ∑ S ∈ C, G.meanMatrix Q R S * we S := by
      have h := hsum we ⟨R, hR⟩
      rw [hwe, hAw] at h
      exact h
    have h3 : ∑ S ∈ C, G.meanMatrix Q R S * (σ * we S) =
        σ * ∑ S ∈ C, G.meanMatrix Q R S * we S := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun S _ ↦ by ring
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [h3, ← h2]
    simp only [we, dif_pos hR]
    ring

/-- **The end shares at the wall lie in the field of the law.** At a strictly positive law with
values in a subfield `K` of `ℝ`, on a cyclic component `C` whose block radius lies in `K`, the
size-biased shares `m^sb_C(Q)` lie in `K` at every production of every rule of `C`. -/
theorem sizeBiasedShares_mem (K : Subfield ℝ) {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q)
    (hQK : ∀ R (p : G.Production R), Q R p ∈ K) {C : Finset V}
    (hC : C ∈ Condensation.cycComponents G) (hρK : (G.meanMatrix Q).componentRadius C ∈ K)
    {R : V} (hR : R ∈ C) (p : G.Production R) : G.sizeBiasedShares Q C R p ∈ K := by
  obtain ⟨u, huK, hu⟩ := exists_isRightPerronVectorOn_mem K hQ hQK hC hρK
  change (G.n R : ℝ) * G.sizeBiasedLaw Q C R p ∈ K
  rw [sizeBiasedLaw_eq hQ hC hu hR p]
  exact mul_mem (natCast_mem K _) (div_mem (mul_mem (hQK R p)
    (sum_mem fun S _ ↦ mul_mem (natCast_mem K _) (huK S))) (mul_mem hρK (huK R)))

/-- **The block radius of a rational law is algebraic.** For rows `Q ≥ 0` with rational values and
any set `C` of rules, the spectral radius of the block of the mean matrix on `C` is an algebraic
number. -/
theorem isAlgebraic_componentRadius_meanMatrix_of_rat {Q : G.ProdFun}
    (hQ0 : ∀ R (p : G.Production R), 0 ≤ Q R p)
    (hQq : ∀ R (p : G.Production R), ∃ q : ℚ, Q R p = q) (C : Finset V) :
    IsAlgebraic ℚ ((G.meanMatrix Q).componentRadius C) := by
  classical
  choose q hq using hQq
  refine Matrix.isAlgebraic_realRadius_of_rat (fun i j ↦ ?_) (fun i j ↦ ?_)
  · by_cases hi : i ∈ (C : Set V)
    · by_cases hj : j ∈ (C : Set V)
      · rw [blockOn_of_mem hi hj]; exact G.meanMatrix_nonneg hQ0 i j
      · rw [blockOn_of_notMem_right hj]
    · rw [blockOn_of_notMem_left hi]
  · by_cases hi : i ∈ (C : Set V)
    · by_cases hj : j ∈ (C : Set V)
      · rw [blockOn_of_mem hi hj]
        exact ⟨∑ p : G.Production i, q i p * (G.mult i p j : ℚ), by simp [meanMatrix, hq]⟩
      · exact ⟨0, by rw [blockOn_of_notMem_right hj]; simp⟩
    · exact ⟨0, by rw [blockOn_of_notMem_left hi]; simp⟩

/-- **The end shares at the wall of a rational law are algebraic.** At a strictly positive law
with rational values, on every cyclic component `C`, the size-biased shares `m^sb_C(Q)` are
algebraic numbers at every production of every rule of `C`. -/
theorem isAlgebraic_sizeBiasedShares_of_rat {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q)
    (hQq : ∀ R (p : G.Production R), ∃ q : ℚ, Q R p = q) {C : Finset V}
    (hC : C ∈ Condensation.cycComponents G) {R : V} (hR : R ∈ C) (p : G.Production R) :
    IsAlgebraic ℚ (G.sizeBiasedShares Q C R p) := by
  refine mem_algebraicClosure_iff.1 (sizeBiasedShares_mem (algebraicClosure ℚ ℝ).toSubfield hQ
    (fun S p ↦ mem_algebraicClosure_iff.2 ?_) hC (mem_algebraicClosure_iff.2
      (isAlgebraic_componentRadius_meanMatrix_of_rat (fun S p ↦ (hQ S p).le) hQq C)) hR p)
  obtain ⟨q, hq⟩ := hQq S p
  rw [hq]
  exact isAlgebraic_algebraMap (R := ℚ) q

end Skeleton

end PricedGrammars
