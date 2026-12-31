/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.RealRadius
public import PricedGrammars.Pricing.PricingOutput
public import PricedGrammars.Skeleton.ComponentStructure
import PricedGrammars.Classical.NonnegMatrix.BlockTriangular
import PricedGrammars.DerivationLaw.Collision.PoweredDivergenceRoot
import PricedGrammars.DerivationLaw.Enumeration.ComponentCycleSpan
import PricedGrammars.Diversity.DiversityUnitReading
import PricedGrammars.Pricing.ChargedSolveAnalytic
import PricedGrammars.Pricing.LocalReadOffLimits
import PricedGrammars.Skeleton.ChargedDerivation

/-!
# The limit of the expected charge at a rule whose reachable blocks are all subcritical

At a positive charge, along rows converging to a law strictly positive on the rules reachable from
`R`, every reachable block of which has radius below one, the expected charge at `R` converges to
that of the limit.

## Main results

* `Skeleton.tendsto_expectedCharge_of_componentRadius_lt_one` — the convergence, along any
  filter.

## Modeling decisions

* The rows converge along an arbitrary filter, only on the rules reachable from `R`; the expected
  charge is `Skeleton.expectedCharge`.

## Scope

A positive charge on a finite skeleton; nothing is asked of the rows outside the rules reachable
from `R`.

## Tags

expected charge, subcritical block, continuity
-/

@[expose] public section

open Filter Topology
open scoped Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The expected charge at a rule whose reachable components are all subcritical converges** along
any approach: if `Q` is strictly positive on the rules reachable from `R`, every reachable block has
radius below one and the rows `P_t` converge to `Q` there, then `Γ^γ_{P_t}(R) → Γ^γ_Q(R)`. Here `γ`
is a positive charge. -/
theorem tendsto_expectedCharge_of_componentRadius_lt_one {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) {Q : G.ProdFun} {R : V}
    (hQ : ∀ T ∈ Condensation.downClosure G R, ∀ p : G.Production T, 0 < Q T p)
    (hrad : ∀ T ∈ Condensation.downClosure G R,
      (G.meanMatrix Q).componentRadius (Condensation.component G T) < 1)
    {ι : Type*} {l : Filter ι} {P : ι → G.ProdFun}
    (hP : ∀ T ∈ Condensation.downClosure G R, ∀ p : G.Production T,
      Tendsto (fun t => P t T p) l (𝓝 (Q T p))) :
    Tendsto (fun t => G.expectedCharge γ (P t) R) l (𝓝 (G.expectedCharge γ Q R)) := by
  classical
  have hV : Nonempty V := ⟨R⟩
  set D := Condensation.downClosure G R with hDdef
  have hRD : R ∈ D := (Condensation.mem_downClosure G R R).2 (Or.inl rfl)
  obtain ⟨W, hW, hWs⟩ := G.exists_isPositiveLaw_isSubcriticalLaw
  set f : G.ProdFun → G.ProdFun := fun X T q => if T ∈ D then X T q else W T q with hfdef
  have hfeq : ∀ X : G.ProdFun, G.expectedCharge γ X R = G.expectedCharge γ (f X) R := fun X =>
    expectedCharge_congr_of_eqOn_downClosure G (R := R) (fun T hT q => by
      simp only [hfdef]; rw [if_pos (show T ∈ D from hT)]) R hRD
  have hfQ : G.IsPositiveLaw (f Q) := fun T q => by
    by_cases hT : T ∈ D
    · simp only [hfdef, if_pos hT]; exact hQ T hT q
    · simp only [hfdef, if_neg hT]; exact hW T q
  have hMrow : ∀ T ∈ D, ∀ S, G.meanMatrix (f Q) T S = G.meanMatrix Q T S := fun T hT S => by
    simp only [meanMatrix_apply, hfdef, if_pos hT]
  have hMrowW : ∀ T ∉ D, ∀ S, G.meanMatrix (f Q) T S = G.meanMatrix W T S := fun T hT S => by
    simp only [meanMatrix_apply, hfdef, if_neg hT]
  have hblock : ∀ A : Finset V, A ⊆ D →
      (G.meanMatrix (f Q)).blockOn (A : Set V) = (G.meanMatrix Q).blockOn (A : Set V) := by
    intro A hA
    ext i j
    by_cases hi : i ∈ A
    · by_cases hj : j ∈ A
      · rw [Matrix.blockOn_of_mem (Finset.mem_coe.2 hi) (Finset.mem_coe.2 hj),
          Matrix.blockOn_of_mem (Finset.mem_coe.2 hi) (Finset.mem_coe.2 hj), hMrow i (hA hi)]
      · rw [Matrix.blockOn_of_notMem_right (fun h' => hj (Finset.mem_coe.1 h')),
          Matrix.blockOn_of_notMem_right (fun h' => hj (Finset.mem_coe.1 h'))]
    · rw [Matrix.blockOn_of_notMem_left (fun h' => hi (Finset.mem_coe.1 h')),
        Matrix.blockOn_of_notMem_left (fun h' => hi (Finset.mem_coe.1 h'))]
  -- the spliced law is subcritical
  have hnn : ∀ i j, 0 ≤ G.meanMatrix (f Q) i j := G.meanMatrix_nonneg fun T q => (hfQ T q).le
  have hDrad : (G.meanMatrix (f Q)).componentRadius D < 1 := by
    have h := PoweredDivergence.componentRadius_downClosure_lt_one (β := 1) (s := R) hfQ
      (fun C hC ⟨T, hTC, hTD⟩ => by
        rw [poweredMatrix_one]
        have hCD : C ⊆ D := fun S hS => mem_downClosure_of_mem_cycComponents hC hTC hTD hS
        rw [Matrix.componentRadius_eq, hblock C hCD, ← Matrix.componentRadius_eq,
          ← CensusShape.component_eq_of_mem_cycComponents hC hTC]
        exact hrad T hTD)
    rwa [poweredMatrix_one] at h
  have hfwd : (G.meanMatrix (f Q)).ForwardClosed (D : Set V) := by
    intro i hi j hij
    rw [meanMatrix_apply] at hij
    obtain ⟨q, hq⟩ : ∃ q : G.Production i, G.mult i q j ≠ 0 := by
      by_contra hall
      push Not at hall
      simp [hall] at hij
    exact PoweredDivergence.mem_downClosure_of_mult (Finset.mem_coe.1 hi) hq
  have hsub : G.IsSubcriticalLaw (f Q) := by
    unfold IsSubcriticalLaw
    rw [Matrix.spectralRadius_eq_max_of_forwardClosed hnn hfwd]
    refine max_lt ((Matrix.realRadius_lt_one_iff _).1 hDrad) ?_
    have hc : (G.meanMatrix (f Q)).blockOn (D : Set V)ᶜ =
        (G.meanMatrix W).blockOn (D : Set V)ᶜ := by
      ext i j
      by_cases hi : i ∈ (D : Set V)ᶜ
      · by_cases hj : j ∈ (D : Set V)ᶜ
        · rw [Matrix.blockOn_of_mem hi hj, Matrix.blockOn_of_mem hi hj,
            hMrowW i (fun h => hi (Finset.mem_coe.2 h))]
        · rw [Matrix.blockOn_of_notMem_right hj, Matrix.blockOn_of_notMem_right hj]
      · rw [Matrix.blockOn_of_notMem_left hi, Matrix.blockOn_of_notMem_left hi]
    rw [hc]
    exact lt_of_le_of_lt (Matrix.spectralRadius_blockOn_le
      (G.meanMatrix_nonneg fun T q => (hW T q).le) _) hWs
  -- continuity of the read-off at the spliced law
  have hcont := (ChargedSolveAnalytic.analyticAt_expectedCharge hγ hfQ hsub).continuousAt
  have hfP : Tendsto (fun t => f (P t)) l (𝓝 (f Q)) := by
    refine tendsto_pi_nhds.2 fun T => tendsto_pi_nhds.2 fun q => ?_
    by_cases hT : T ∈ D
    · simp only [hfdef, if_pos hT]; exact hP T hT q
    · simp only [hfdef, if_neg hT]; exact tendsto_const_nhds
  have h := tendsto_pi_nhds.1 (hcont.tendsto.comp hfP) R
  rw [hfeq Q]
  exact h.congr fun t => (hfeq (P t)).symm

end Skeleton

end PricedGrammars
