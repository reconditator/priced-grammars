/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.RealRadius
public import PricedGrammars.Pricing.PricingOutput
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.ChargedSolveDynamics

/-!
# The stop rate, and bounds on the spectral radius by one minus its extremes

On a productive skeleton, at a positive charge and a share vector `m`, with `P` the
pricing output, mean matrix `M`, charge per node `d(R) = Σ_p P(p|R)γ(p)` and solved charge `Γ̄`, the
stop rate `κ(R) = d(R)/Γ̄(R)` satisfies `0 < κ ≤ 1`, and `1 − max κ ≤ ρ(M) ≤ 1 − min κ`, with
equality when there is one rule.

## Main results

* `Skeleton.stopRate_pos_le_one` — `0 < κ ≤ 1` at every rule.
* `Skeleton.realRadius_meanMatrix_chart_bounds` — `1 − max κ ≤ ρ(M) ≤ 1 − min κ`.
* `Skeleton.realRadius_meanMatrix_chart_eq_of_subsingleton` — `ρ(M) = 1 − κ` on one rule.
* `Skeleton.stopRate_eq_one_of_mult_eq_zero` — the stop rate is one at a rule whose productions
  reference no rule.

## Modeling decisions

* Shares are a share vector `m` (positive, summing to the number of productions at each rule). The
  output is `Skeleton.chart γ m`.
* The radius is `Matrix.realRadius`.

## Scope

* The stop rate equals one at a rule with no references
  (`Skeleton.stopRate_eq_one_of_mult_eq_zero`), so `κ < 1` is not stated;
  `Skeleton.stopRate_pos_le_one` gives `κ ≤ 1` only.
* A positive charge, a share vector and a productive skeleton; a skeleton with no rule is excluded
  from the radius statements (`[Nonempty V]`).

## Tags

stop rate, spectral radius, Collatz–Wielandt
-/

@[expose] public section

open scoped BigOperators Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- The **stop rate** `κ(R) = d(R)/Γ̄(R)` of the pricing output at a charge and shares: the charge
per node `d(R) = Σ_p P(p|R)·γ(p)` of the chart divided by the solved charge. JUNK VALUE: `0` where
`Γ̄(R) = 0`. -/
noncomputable def stopRate (γ m : G.ProdFun) (R : V) : ℝ :=
  G.chargePerNode γ (G.chart γ m) R / G.chargedLfp γ m R

/-- The mean matrix of the chart moves the solved charge to `(1 − κ)·Γ̄`, where `0 < κ ≤ 1`
(`Skeleton.stopRate_pos_le_one`). Here `G` is productive, `γ` is a positive charge, `m` is a share
vector, `κ` the stop rate and `Γ̄` the solved charge. -/
theorem meanMatrix_chart_mulVec_solved (hpr : G.Productive) {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) (R : V) :
    (G.meanMatrix (G.chart γ m) *ᵥ G.chargedLfp γ m) R =
      (1 - G.stopRate γ m R) * G.chargedLfp γ m R := by
  have hfix := ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm.1 hpr
  have hpos := UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm.1 hfix
  have h := UnnormalizedSharePricing.chargePerNode_add_meanMatrix_mulVec hγ hfix R
  rw [hm.2 R, div_self (Nat.cast_ne_zero.2 (G.n_ne_zero R)), one_mul] at h
  rw [stopRate, chart_eq]
  field_simp [(hpos R).ne']
  linarith

/-- **The stop rate lies in `(0, 1]`** (it equals one at a rule with no references). Here `G` is
productive, `γ` a positive charge and `m` a share vector. -/
theorem stopRate_pos_le_one (hpr : G.Productive) {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) (R : V) :
    0 < G.stopRate γ m R ∧ G.stopRate γ m R ≤ 1 := by
  have hfix := ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm.1 hpr
  have hpos := UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm.1 hfix
  have hP := UnnormalizedSharePricing.isProperLaw_pricingOutput hγ hm.1 hfix
  have hd := G.chargePerNode_pos hγ hP R
  have hMv := meanMatrix_chart_mulVec_solved hpr hγ hm R
  have hnn : 0 ≤ (G.meanMatrix (G.chart γ m) *ᵥ G.chargedLfp γ m) R :=
    Finset.sum_nonneg fun S _ => mul_nonneg (G.meanMatrix_nonneg hP.1 R S) (hpos S).le
  refine ⟨div_pos hd (hpos R), ?_⟩
  rw [hMv] at hnn
  by_contra hc
  push Not at hc
  nlinarith [hpos R]

/-- **The radius is bracketed by the stop rates.** With `M` the mean matrix of the pricing output
`P_γ`, `κ(R) = d(R)/Γ̄(R)`: `1 − max_R κ(R) ≤ ρ(M) ≤ 1 − min_R κ(R)`. Here `G` is productive, `γ` a
positive charge and `m` a share vector. -/
theorem realRadius_meanMatrix_chart_bounds [DecidableEq V] [Nonempty V] (hpr : G.Productive)
    {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) :
    1 - Finset.univ.sup' Finset.univ_nonempty (G.stopRate γ m) ≤
        (G.meanMatrix (G.chart γ m)).realRadius ∧
      (G.meanMatrix (G.chart γ m)).realRadius ≤
        1 - Finset.univ.inf' Finset.univ_nonempty (G.stopRate γ m) := by
  have hfix := ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm.1 hpr
  have hpos := UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm.1 hfix
  have hP := UnnormalizedSharePricing.isProperLaw_pricingOutput hγ hm.1 hfix
  have hM := G.meanMatrix_nonneg hP.1
  have hk := stopRate_pos_le_one hpr hγ hm
  have hsup : Finset.univ.sup' Finset.univ_nonempty (G.stopRate γ m) ≤ 1 :=
    Finset.sup'_le _ _ fun R _ => (hk R).2
  have hinf : Finset.univ.inf' Finset.univ_nonempty (G.stopRate γ m) ≤ 1 :=
    (Finset.inf'_le _ (Finset.mem_univ (Classical.arbitrary V))).trans
      (hk (Classical.arbitrary V)).2
  refine ⟨Matrix.le_realRadius_of_le_mulVec hM hpos (by linarith) fun i => ?_,
    Matrix.realRadius_le_of_mulVec_le hM hpos (by linarith) fun i => ?_⟩
  · rw [meanMatrix_chart_mulVec_solved hpr hγ hm i]
    exact mul_le_mul_of_nonneg_right
      (by linarith [Finset.le_sup' (G.stopRate γ m) (Finset.mem_univ i)]) (hpos i).le
  · rw [meanMatrix_chart_mulVec_solved hpr hγ hm i]
    exact mul_le_mul_of_nonneg_right
      (by linarith [Finset.inf'_le (G.stopRate γ m) (Finset.mem_univ i)]) (hpos i).le

/-- **One rule: equality.** With a single rule, `ρ(M) = 1 − κ`. Here `G` is productive, `γ` a
positive charge and `m` a share vector. -/
theorem realRadius_meanMatrix_chart_eq_of_subsingleton [DecidableEq V] [Nonempty V]
    [Subsingleton V] (hpr : G.Productive) {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hm : G.IsShareVector m) (R : V) :
    (G.meanMatrix (G.chart γ m)).realRadius = 1 - G.stopRate γ m R := by
  obtain ⟨h₁, h₂⟩ := realRadius_meanMatrix_chart_bounds hpr hγ hm
  have e₁ : Finset.univ.sup' Finset.univ_nonempty (G.stopRate γ m) = G.stopRate γ m R :=
    le_antisymm (Finset.sup'_le _ _ fun S _ => by rw [Subsingleton.elim S R])
      (Finset.le_sup' (G.stopRate γ m) (Finset.mem_univ R))
  have e₂ : Finset.univ.inf' Finset.univ_nonempty (G.stopRate γ m) = G.stopRate γ m R :=
    le_antisymm (Finset.inf'_le (G.stopRate γ m) (Finset.mem_univ R))
      (Finset.le_inf' _ _ fun S _ => by rw [Subsingleton.elim S R])
  rw [e₁] at h₁
  rw [e₂] at h₂
  exact le_antisymm h₂ h₁

/-- **The stop rate is one at a rule that references no rule.** If every production of `R` has all
multiplicities zero, the stop rate of the pricing output of a positive charge at a share vector is
`1` at `R`. Here `G` is productive. -/
theorem stopRate_eq_one_of_mult_eq_zero (hpr : G.Productive) {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) {R : V}
    (h : ∀ (p : G.Production R) S, G.mult R p S = 0) : G.stopRate γ m R = 1 := by
  have hfix := ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm.1 hpr
  have hpos := UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm.1 hfix
  have hMv := meanMatrix_chart_mulVec_solved hpr hγ hm R
  have h0 : (G.meanMatrix (G.chart γ m) *ᵥ G.chargedLfp γ m) R = 0 := by
    refine Finset.sum_eq_zero fun S _ => ?_
    simp [meanMatrix_apply, h]
  rw [h0] at hMv
  have := (mul_eq_zero.1 hMv.symm).resolve_right (hpos R).ne'
  linarith

end Skeleton

end PricedGrammars
