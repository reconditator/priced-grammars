/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Law
import PricedGrammars.Countable.LeastShareScaleByClass

/-!
# A dial vector lies above the least charge times the discounted expected charge at the unit charge

For a row function `Q` on a countable skeleton, a charge `γ` and a share scale `𝔰`, every `y` with
`d^γ_Q + M_Q y ≤ 𝔰y` (in particular every dial vector at `𝔰`) lies above the discounted expected
charge `Γ̄^{γ,𝔰}_Q`, and so above `γ_min · Γ̄^{γ_u,𝔰}_Q`, the least charge times the discounted
expected charge at the unit charge. For a law `Γ̄^{γ_u,𝔰}_Q(R) = Σ_k 𝔰^{−(k+1)}(M_Q^k 𝟙)(R)`
(`CountableSkeleton.discountedExpectedCharge_unitCharge_apply`).

## Main results

* `CountableSkeleton.leastCharge_mul_chargePerNode_unitCharge_le` — `γ_min · d^{γ_u}_Q ≤ d^γ_Q` at
  every rule, for every row function and every charge.
* `CountableSkeleton.discountedExpectedCharge_le_of_le` — `d^γ_Q + M_Q y ≤ 𝔰y` gives
  `Γ̄^{γ,𝔰}_Q ≤ y`, at every share scale `𝔰 ∈ [0, ∞]`.
* `CountableSkeleton.leastCharge_mul_discountedExpectedCharge_unitCharge_le` —
  `d^γ_Q + M_Q y ≤ 𝔰y` gives `γ_min · Γ̄^{γ_u,𝔰}_Q(R) ≤ y(R)` at every rule, at every share scale,
  every row function and every charge.

## Modeling decisions

* `Q` is any row function `∀ R, G.Production R → [0, ∞]`; a law is the case of proper rows, where
  `d^{γ_u}_Q = 𝟙`. The charge is any `γ ≥ 0`, and `γ_min` is `CountableSkeleton.leastCharge` (in
  `[0, ∞]`): no floor is assumed, and at `γ_min = 0` the lower bound is trivial.
* Only the inequality `d^γ_Q + M_Q y ≤ 𝔰y` is used: neither positivity nor finiteness of `y`, so
  the statements apply to every dial vector (`CountableSkeleton.IsDialVector`).
* The share scale ranges over all of `[0, ∞]`: the statements carry no hypothesis `𝔰 ≠ 0` or
  `𝔰 ≠ ∞`, so the end points `𝔰 = 0` and `𝔰 = ∞` are included.

## Scope

* The bounds are one-sided: no statement here says when `Γ̄^{γ,𝔰}_Q` or `Γ̄^{γ_u,𝔰}_Q` is finite.

## Tags

dial vector, discounted expected charge, least charge, minimal solution

-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

open NonnegKernel

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **The charge per node dominates the least charge times the unit charge's charge per node**:
`γ_min · d^{γ_u}_Q ≤ d^γ_Q` at every rule, for every row function `Q` and every charge `γ`. -/
theorem leastCharge_mul_chargePerNode_unitCharge_le (γ : ∀ R, G.Production R → ℝ≥0)
    (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V) :
    G.leastCharge γ * G.chargePerNode G.unitCharge Q R ≤ G.chargePerNode γ Q R := by
  rw [chargePerNode_apply, chargePerNode_apply, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun p => ?_
  simp only [unitCharge, ENNReal.coe_one, mul_one]
  rw [mul_comm]
  gcongr
  exact iInf₂_le (f := fun R (p : G.Production R) => (γ R p : ℝ≥0∞)) R p

/-- **Every supersolution lies above the discounted expected charge**: `d^γ_Q + M_Q y ≤ 𝔰y`
gives `Γ̄^{γ,𝔰}_Q ≤ y`, at every share scale `𝔰 ∈ [0, ∞]`. -/
theorem discountedExpectedCharge_le_of_le {γ : ∀ R, G.Production R → ℝ≥0}
    {Q : ∀ R, G.Production R → ℝ≥0∞} {s : ℝ≥0∞} {y : V → ℝ≥0∞}
    (hy : G.chargePerNode γ Q + G.meanMatrix Q • y ≤ s • y) :
    G.discountedExpectedCharge γ Q s ≤ y := by
  have hzero : ∀ K : NonnegKernel V, K.potential 0 ≤ y := fun K =>
    (potential_le_of_le K (d := 0) (y := 0) (by simp)).trans zero_le
  rcases eq_or_ne s 0 with rfl | hs0
  · have hd : G.chargePerNode γ Q = 0 := by
      funext R
      have h := hy R
      rw [zero_smul, Pi.add_apply, Pi.zero_apply, nonpos_iff_eq_zero, add_eq_zero] at h
      exact h.1
    rw [discountedExpectedCharge, hd, smul_zero]
    exact hzero _
  rcases eq_or_ne s ⊤ with rfl | hs
  · rw [discountedExpectedCharge, ENNReal.inv_top, zero_smul, zero_smul]
    exact hzero _
  exact (isLeast_discountedExpectedCharge_of_le γ Q hs0 hs).2 hy

/-- **A dial vector lies above the least charge times the unit charge's discounted expected
charge**: `d^γ_Q + M_Q y ≤ 𝔰y` gives `γ_min · Γ̄^{γ_u,𝔰}_Q(R) ≤ y(R)` at every rule, for every
row function, every charge and every share scale. -/
theorem leastCharge_mul_discountedExpectedCharge_unitCharge_le
    {γ : ∀ R, G.Production R → ℝ≥0} {Q : ∀ R, G.Production R → ℝ≥0∞} {s : ℝ≥0∞}
    {y : V → ℝ≥0∞} (hy : G.chargePerNode γ Q + G.meanMatrix Q • y ≤ s • y) (R : V) :
    G.leastCharge γ * G.discountedExpectedCharge G.unitCharge Q s R ≤ y R :=
  (mul_discountedExpectedCharge_le_of_mul_chargePerNode_le s
    (leastCharge_mul_chargePerNode_unitCharge_le γ Q) R).trans
    (discountedExpectedCharge_le_of_le hy R)

end CountableSkeleton

end PricedGrammars
