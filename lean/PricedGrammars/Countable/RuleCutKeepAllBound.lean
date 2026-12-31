/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.RuleCutSolvedChargeCorrespondence

/-!
# The rule cut that keeps every production: the cut-output bounds at every vector

When the kept set is every production of every rule, the cut productions are none, so the cut
output `c_x(R) = Σ_{p ∉ A(R)} P_x(p|R)` is `0` at every vector `x`. The two cut-output bounds of
`PricedGrammars.Countable.RuleCutSolvedChargeCorrespondence` then ask nothing of the vector: a
vector `θ` is a lower, and an upper, cut-output bound at `x` exactly when it is at least one at
every rule and does not increase along references. In particular the constant `1` is both bounds
at every vector, on every countable skeleton, at every charge and every share vector.

## Main results

* `CountableSkeleton.isLowerCutOutputBound_univ_iff` — with every production kept, `θ` is a lower
  cut-output bound at `y` iff `1 ≤ θ R` at every rule and `θ S ≤ θ R` whenever `R` refers to `S`.
* `CountableSkeleton.isUpperCutOutputBound_univ_iff` — the same characterisation of an upper
  cut-output bound at `x`.
* `CountableSkeleton.isLowerCutOutputBound_univ_one`,
  `CountableSkeleton.isUpperCutOutputBound_univ_one` — the constant `1` is a lower and an upper
  cut-output bound at every vector.

## Modeling decisions

* The kept set is `fun _ ↦ Set.univ`; the charge `γ` and the shares `m` are arbitrary (no
  positivity, no normalisation), and so is the vector at which a bound is read.

## Scope

* Only the kept set of every production is treated here; no characterisation is given in this
  module for another kept set.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞}

/-- With every production kept, the cut output is `0` at every vector. -/
theorem tsum_indicator_compl_univ_pricingOutput (x : V → ℝ≥0∞) (R : V) :
    ∑' p, ((fun _ ↦ Set.univ : ∀ R, Set (G.Production R)) R)ᶜ.indicator
      (G.pricingOutput γ m x R) p = 0 := by
  simp

/-- **With every production kept, a lower cut-output bound is a vector at least one that does
not increase along references**, whatever the vector it is read at. -/
theorem isLowerCutOutputBound_univ_iff (y θ : V → ℝ≥0∞) :
    G.IsLowerCutOutputBound γ m (fun _ ↦ Set.univ) y θ ↔
      (∀ R, 1 ≤ θ R) ∧ ∀ R S, G.Refs R S → θ S ≤ θ R := by
  simp only [IsLowerCutOutputBound, tsum_indicator_compl_univ_pricingOutput, add_zero, one_mul]
  exact ⟨fun h ↦ ⟨fun R ↦ (h R).1, fun R S ↦ (h R).2 S⟩, fun h R ↦ ⟨h.1 R, h.2 R⟩⟩

/-- **With every production kept, an upper cut-output bound is a vector at least one that does
not increase along references**, whatever the vector it is read at. -/
theorem isUpperCutOutputBound_univ_iff (x θ : V → ℝ≥0∞) :
    G.IsUpperCutOutputBound γ m (fun _ ↦ Set.univ) x θ ↔
      (∀ R, 1 ≤ θ R) ∧ ∀ R S, G.Refs R S → θ S ≤ θ R := by
  simp only [IsUpperCutOutputBound, tsum_indicator_compl_univ_pricingOutput, tsub_zero, mul_one]
  exact ⟨fun h ↦ ⟨fun R ↦ (h R).1, fun R S ↦ (h R).2 S⟩, fun h R ↦ ⟨h.1 R, h.2 R⟩⟩

/-- **With every production kept, the constant `1` is a lower cut-output bound at every
vector.** -/
theorem isLowerCutOutputBound_univ_one (y : V → ℝ≥0∞) :
    G.IsLowerCutOutputBound γ m (fun _ ↦ Set.univ) y (fun _ ↦ 1) :=
  (isLowerCutOutputBound_univ_iff y _).2 ⟨fun _ ↦ le_rfl, fun _ _ _ ↦ le_rfl⟩

/-- **With every production kept, the constant `1` is an upper cut-output bound at every
vector.** -/
theorem isUpperCutOutputBound_univ_one (x : V → ℝ≥0∞) :
    G.IsUpperCutOutputBound γ m (fun _ ↦ Set.univ) x (fun _ ↦ 1) :=
  (isUpperCutOutputBound_univ_iff x _).2 ⟨fun _ ↦ le_rfl, fun _ _ _ ↦ le_rfl⟩

end CountableSkeleton

end PricedGrammars
