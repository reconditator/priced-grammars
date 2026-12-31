/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Law
import PricedGrammars.Classical.NonnegKernel.FirstReturnCrossing
import PricedGrammars.Countable.WallAbelLimit

/-!
# The discounted expected charge is continuous in the share scale where it is finite

At a rule `R`, the discounted expected charge `Γ̄^{γ,𝔰}_Q(R)` is `𝔰⁻¹` times a power series with
coefficients in `[0, ∞]` evaluated at `𝔰⁻¹`
(`CountableSkeleton.discountedExpectedCharge_eq_inv_mul_evalENNReal`). A power series with
nonnegative coefficients is continuous below every point where it is finite
(`PowerSeries.continuousOn_evalENNReal`), so the discounted expected charge at `R` is continuous in
the share scale on every ray `[𝔰₀, ∞]`, `𝔰₀ ≠ 0`, at whose foot it is finite.

## Main results

* `CountableSkeleton.continuousOn_discountedExpectedCharge` — if `Γ̄^{γ,𝔰₀}_Q(R)` is finite at
  some `𝔰₀ ≠ 0`, then `𝔰 ↦ Γ̄^{γ,𝔰}_Q(R)` is continuous on `[𝔰₀, ∞]`, at every charge and every
  row function.

## Modeling decisions

* The share scale and the discounted expected charge are valued in `[0, ∞]` with its order
  topology; the ray `[𝔰₀, ∞]` includes `𝔰 = ∞`.

## Scope

* Continuity is claimed only on a ray at whose foot the value is finite; at share scales where
  the value is infinite nothing is claimed.

## Tags

discounted expected charge, share scale, continuity, power series
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

open Filter Topology Set

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **The discounted expected charge at a rule is continuous in the share scale** on the ray
`[𝔰₀, ∞]` when it is finite at `𝔰₀ ≠ 0`. -/
theorem continuousOn_discountedExpectedCharge (γ : ∀ R, G.Production R → ℝ≥0)
    (Q : ∀ R, G.Production R → ℝ≥0∞) {s₀ : ℝ≥0∞} (hs₀ : s₀ ≠ 0) {R : V}
    (h : G.discountedExpectedCharge γ Q s₀ R ≠ ⊤) :
    ContinuousOn (fun s => G.discountedExpectedCharge γ Q s R) (Ici s₀) := by
  by_cases htop : s₀ = ⊤
  · rw [htop, Ici_top]
    exact continuousOn_singleton _ _
  set a : PowerSeries ℝ≥0∞ := PowerSeries.mk fun k => (G.meanMatrix Q ^ k • G.chargePerNode γ Q) R
  have heq : (fun s => G.discountedExpectedCharge γ Q s R) = fun s => s⁻¹ * a.evalENNReal s⁻¹ :=
    funext fun s => discountedExpectedCharge_eq_inv_mul_evalENNReal γ Q s R
  rw [heq]
  rw [discountedExpectedCharge_eq_inv_mul_evalENNReal] at h
  have ha : a.evalENNReal s₀⁻¹ ≠ ⊤ := fun h' =>
    h (by rw [h', ENNReal.mul_top (ENNReal.inv_ne_zero.mpr htop)])
  have hcont := PowerSeries.continuousOn_evalENNReal ha
  intro s hs
  have hle : s⁻¹ ≤ s₀⁻¹ := ENNReal.inv_le_inv.mpr hs
  have hinv : ContinuousWithinAt (fun s : ℝ≥0∞ => s⁻¹) (Ici s₀) s :=
    continuous_inv.continuousWithinAt
  have hev : ContinuousWithinAt (fun s : ℝ≥0∞ => a.evalENNReal s⁻¹) (Ici s₀) s :=
    (hcont _ hle).comp hinv fun t ht => ENNReal.inv_le_inv.mpr ht
  refine ENNReal.Tendsto.mul hinv (Or.inr ?_) hev (Or.inr ?_)
  · exact ne_top_of_le_ne_top ha (PowerSeries.evalENNReal_mono_right a hle)
  · exact ne_top_of_le_ne_top (ENNReal.inv_ne_top.mpr hs₀) hle

end CountableSkeleton

end PricedGrammars
