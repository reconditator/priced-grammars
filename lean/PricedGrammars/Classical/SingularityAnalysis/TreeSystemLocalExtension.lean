/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import PricedGrammars.Classical.SingularityAnalysis.TreeSystemFunction
import Mathlib.Analysis.Analytic.Constructions
import PricedGrammars.Classical.NonnegMatrix.CirculationCriticality
import PricedGrammars.Classical.SingularityAnalysis.TreeFunctionCircle

/-!
# The rescaled tree function of an irreducible system away from `1`

Let `𝔉` be a monotone polynomial system (nonnegative coefficients) on a finite set `V` of types and
`(ρ, τ)` a characteristic point: `ρ > 0`, `τ > 0`, `ρ 𝔉(τ) = τ`, the matrix `A = ρ 𝔉′(τ)`
irreducible with strictly positive `ℓ A = ℓ`, and `𝔉` nonlinear (a monomial of degree at least two
with positive coefficient). This module proves two facts used on the way to the Δ-domain of the tree
function: `𝔉` commutes with complex conjugation, and `z ↦ y(ρ z)` continues across every point `≠ 1`
of the unit circle.

## Main results

* `MonotonePolySystem.exists_local_extension_treeFunction_comp_ofReal_mul` — with aperiodicity
  in coefficient form (every coordinate `R` has `n` with `[zⁿ] y_R > 0` and `[zⁿ⁺¹] y_R > 0`),
  the rescaled tree function continues across every point `≠ 1` of the unit circle.
* `MonotonePolySystem.evalComplex_conj` — `𝔉` commutes with complex conjugation.

## Modeling decisions

* Aperiodicity is stated through the tree function's coefficients, as in
  `PricedGrammars/Classical/SingularityAnalysis/TreeSystemFunction.lean`.

## Scope

* Irreducible systems only. Nonlinearity and the characteristic point are hypotheses.
* Nothing at the point `1` is proved here.

## Tags

polynomial system, tree function, analytic continuation, unit circle
-/

@[expose] public section

open Asymptotics Filter Metric Set Matrix
open scoped Topology

noncomputable section

namespace MonotonePolySystem

variable {V : Type*} [Fintype V] [DecidableEq V] {F : MonotonePolySystem V}

omit [DecidableEq V] in
/-- A monotone polynomial system has real coefficients: it commutes with complex conjugation. -/
theorem evalComplex_conj (y : V → ℂ) (R : V) :
    F.evalComplex (fun S => (starRingEnd ℂ) (y S)) R = (starRingEnd ℂ) (F.evalComplex y R) := by
  simp [evalComplex, map_sum, map_prod, map_pow, Complex.conj_ofReal]

/-- **The rescaled tree function across the unit circle.** At the characteristic point
(irreducible, strictly positive `ℓ ᵥ* (ρ 𝔉′(τ)) = ℓ`, nonlinear), with every coordinate of the
tree function having two consecutive positive coefficients, `z ↦ y(ρ z)` continues analytically
across every point `z₀ ≠ 1` of the unit circle: the circle hypothesis of
`Complex.exists_analyticOnNhd_deltaDomain_of_local_extensions`. -/
theorem exists_local_extension_treeFunction_comp_ofReal_mul {ρ : ℝ} {τ : V → ℝ} (hρ : 0 < ρ)
    (hτ : ∀ S, 0 < τ S) (hfix : ∀ R, ρ * F.evalReal τ R = τ R)
    (hirr : (ρ • F.jacobian τ).IsIrreducible) {ℓ : V → ℝ} (hℓ : ∀ S, 0 < ℓ S)
    (hℓA : ℓ ᵥ* (ρ • F.jacobian τ) = ℓ)
    (hnl : ∃ R k, 0 < F.coeff R k ∧ 2 ≤ ∑ S, F.exponent R k S)
    (haper : ∀ R, ∃ n, 0 < F.treeCoeff R n ∧ 0 < F.treeCoeff R (n + 1)) :
    ∀ z₀ : ℂ, ‖z₀‖ = 1 → z₀ ≠ 1 → ∃ r > 0, ∃ g : ℂ → V → ℂ, AnalyticOnNhd ℂ g (ball z₀ r) ∧
      EqOn (fun z => F.treeFunction (ρ * z)) g (ball z₀ r ∩ ball 0 1) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact fun _ _ _ => ⟨1, one_pos, fun _ => 0, analyticOnNhd_const,
      fun _ _ => Subsingleton.elim _ _⟩
  have hrad : spectralRadius ℂ ((ρ • F.jacobian τ).map Complex.ofReal) ≤ 1 :=
    (Matrix.spectralRadius_eq_one_of_isIrreducible_vecMul_eq hirr hℓ hℓA).le
  exact Complex.exists_local_extension_comp_ofReal_mul hρ fun z₀ hz₀ hne =>
    exists_local_extension_treeFunction hρ hτ hfix hirr hrad hnl haper hz₀ hne

end MonotonePolySystem
