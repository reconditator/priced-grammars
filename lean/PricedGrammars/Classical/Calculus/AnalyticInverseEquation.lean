/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Mul
import PricedGrammars.Classical.Calculus.ImplicitAnalytic

/-!
# An equation with an inverse in a Banach algebra has an analytic solution

For Banach algebras `E` and `F` over `ℝ` and continuous linear maps `A : E → F` with `A 1 = 1`,
`B : E → E` and `D : F → E`, the equation `(1 + u)·A((1 + k)·(1 + B h + D u)⁻¹) = 1` in `u ∈ F` has,
where `id - A ∘ D` is invertible, a solution `u = ψ(h, k)` real-analytic near `(h, k) = 0` with
`ψ 0 = 0`.

## Main results

* `ContinuousLinearMap.exists_analyticAt_one_add_mul_inverse_eq` — the analytic solution.
* `ContinuousLinearMap.analyticAt_one_add_mul_inverse` — the map
  `(h, k, u) ↦ (1 + k)·(1 + C u)·(1 + B h + D u)⁻¹ - 1` is analytic at zero.

## Modeling decisions

* The inverse is `Ring.inverse`, zero off the units.

## Scope

Only the solution near `u = 0` is described, for `(h, k)` near zero.

## Tags

Banach algebra, implicit function theorem, real-analytic, inverse
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace ContinuousLinearMap

variable {E F : Type*} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]
  [NormedRing F] [NormedAlgebra ℝ F] [CompleteSpace F]

theorem analyticAt_inverse_one_add_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Z : X →L[ℝ] E) : AnalyticAt ℝ (fun q => Ring.inverse (1 + Z q)) 0 := by
  refine AnalyticAt.comp_of_eq (g := (Ring.inverse : E → E)) (analyticAt_inverse (1 : Eˣ))
    (analyticAt_const.add (Z.analyticAt 0)) ?_
  simp

omit [CompleteSpace F] in
/-- The change of the quotient `(1 + k)·(1 + C u)·(1 + B h + D u)⁻¹` is analytic at zero. -/
theorem analyticAt_one_add_mul_inverse (B : E →L[ℝ] E) (D C : F →L[ℝ] E) :
    AnalyticAt ℝ (fun q : (E × E) × F =>
      (1 + q.1.2) * (1 + C q.2) * Ring.inverse (1 + (B q.1.1 + D q.2)) - 1) 0 := by
  have hZ := analyticAt_inverse_one_add_comp
    (B ∘L (fst ℝ E E) ∘L (fst ℝ (E × E) F) + D ∘L snd ℝ (E × E) F)
  have h2 : AnalyticAt ℝ (fun q : (E × E) × F => q.1.2) 0 :=
    ((snd ℝ E E) ∘L (fst ℝ (E × E) F)).analyticAt 0
  have h3 : AnalyticAt ℝ (fun q : (E × E) × F => C q.2) 0 := (C ∘L snd ℝ (E × E) F).analyticAt 0
  exact (((analyticAt_const.add h2).mul (analyticAt_const.add h3)).mul hZ).sub analyticAt_const

/-- **The analytic solution of an equation with an inverse.** With `A 1 = 1` and `id - A ∘ D`
invertible, there is `ψ`, analytic at zero with `ψ 0 = 0`, such that `u = ψ(h, k)` solves
`(1 + u)·A((1 + k)·(1 + B h + D u)⁻¹) = 1` for `(h, k)` near zero. -/
theorem exists_analyticAt_one_add_mul_inverse_eq (A : E →L[ℝ] F) (B : E →L[ℝ] E) (D : F →L[ℝ] E)
    (hA : A 1 = 1) (hinv : (ContinuousLinearMap.id ℝ F - A ∘L D).IsInvertible) :
    ∃ ψ : E × E → F, AnalyticAt ℝ ψ 0 ∧ ψ 0 = 0 ∧ ∀ᶠ hk in 𝓝 (0 : E × E),
      (1 + ψ hk) * A ((1 + hk.2) * Ring.inverse (1 + (B hk.1 + D (ψ hk)))) = 1 := by
  let f : (E × E) × F → F := fun q =>
    (1 + q.2) * A ((1 + q.1.2) * Ring.inverse (1 + (B q.1.1 + D q.2))) - 1
  have hf : AnalyticAt ℝ f 0 := by
    have hZ := analyticAt_inverse_one_add_comp
      (B ∘L (fst ℝ E E) ∘L (fst ℝ (E × E) F) + D ∘L snd ℝ (E × E) F)
    have h2 : AnalyticAt ℝ (fun q : (E × E) × F => q.1.2) 0 :=
      ((snd ℝ E E) ∘L (fst ℝ (E × E) F)).analyticAt 0
    exact ((analyticAt_const.add analyticAt_snd).mul ((A.analyticAt _).comp
      ((analyticAt_const.add h2).mul hZ))).sub analyticAt_const
  have hf0 : f 0 = 0 := by simp [f, hA]
  have hder : HasFDerivAt (fun u : F => f (0, u)) (ContinuousLinearMap.id ℝ F - A ∘L D) 0 := by
    have h1 : HasFDerivAt (fun u : F => 1 + D u) D 0 := D.hasFDerivAt.const_add 1
    have h2 : HasFDerivAt (Ring.inverse : E → E) (-ContinuousLinearMap.id ℝ E) (1 + D 0) := by
      have := (hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : Eˣ)).congr_fderiv
        (g' := -ContinuousLinearMap.id ℝ E) (by ext v; simp)
      rwa [map_zero, add_zero]
    have h3 : HasFDerivAt (fun u : F => A (Ring.inverse (1 + D u))) (-(A ∘L D)) 0 := by
      have h := (A.hasFDerivAt (x := Ring.inverse (1 + D 0))).comp (0 : F) (h2.comp (0 : F) h1)
      exact h.congr_fderiv (by ext v; simp)
    have h4 : HasFDerivAt (fun u : F => 1 + u) (ContinuousLinearMap.id ℝ F) 0 :=
      (hasFDerivAt_id (0 : F)).const_add 1
    have h5 := ((h4.mul' h3).sub_const (1 : F)).congr_fderiv
      (g' := ContinuousLinearMap.id ℝ F - A ∘L D) (by ext v; simp [hA, sub_eq_neg_add])
    refine h5.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
    simp [f]
  obtain ⟨ψ, hψ, hψ0, hψe, -⟩ := hf.exists_implicitFunction hder hinv
  refine ⟨ψ, hψ, hψ0, ?_⟩
  filter_upwards [hψe] with hk h
  exact sub_eq_zero.1 (h.trans hf0)

end ContinuousLinearMap
