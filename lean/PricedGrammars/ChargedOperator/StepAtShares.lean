/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import PricedGrammars.Skeleton.Basic

/-!
# The operator at shares

The charged operator with a per-production unnormalised share inside the harmonic mean, and the
root `(√17 − 1)/4` of the quadratic `2x² + x − 2 = 0`, the value fixed by the scalar recursion
`x ↦ (2 + 4x)/(5 + 2x)` of a one-rule witness grammar with an exit production and a doubling
production carrying unnormalised shares `1` and `4`.

## Main definitions

* `Skeleton.PhiAtShares` — the operator at shares `Φ_m(x)(R) = n_R / Σ_p m_p·γ_x(p)⁻¹`.
* `Skeleton.sqrt17SolvedCharge` — the value `(√17 − 1)/4`.

## Main results

* `Skeleton.one_half_lt_sqrt17SolvedCharge`, `Skeleton.sqrt17SolvedCharge_pos`,
  `Skeleton.sqrt17SolvedCharge_sq_add_sub_eq_zero` — `(√17 − 1)/4` exceeds `1/2`, is
  positive, and solves `2x² + x − 2 = 0`.

## Modeling decisions

* The unnormalised share vector `m : ∀ R, G.Production R → ℝ` sits where a share vector sits in the
  pricing formula: it scales each production's term `γ_x(p)⁻¹` inside the harmonic mean. No
  normalisation and no positivity is imposed on `m` by the definition; `m ≡ 1` recovers `Φ`.
* The production charge is the one of `Skeleton.stepProdCharge`, i.e. the step
  charge `1 + cost` plus the children's values.

## Scope

* The number `(√17 − 1)/4` belongs to one witness grammar (one rule with an exit production and
  a doubling production at unnormalised shares `1` and `4`); nothing about it is a result about
  every admissible grammar.
* `(√17 − 1)/4` is a real number with three arithmetic facts; no statement that it is a fixed
  point of `PhiAtShares` on any skeleton is made here.
* General properties of the operator at unnormalised shares (monotonicity, bounds, divergence)
  are not proved here; see `PricedGrammars.ChargedOperator.StepAtSharesPersistence` and
  `PricedGrammars.ChargedOperator.StepAtSharesSchedules`.

## Tags

witness, skeleton, weighted harmonic mean
-/

@[expose] public section

open scoped BigOperators Topology

open Filter

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- The **operator at shares** `Φ_m(x)(R) = n_R / Σ_p m_p·γ_x(p)⁻¹` (`m ≡ 1` recovers `Φ`), where
`γ_x(p)` is the production charge at the step charge `1 + cost`. JUNK VALUE: a production with
`γ_x(p) = 0` enters the sum as `0`, not `⊤`. -/
noncomputable def PhiAtShares (m : ∀ R, G.Production R → ℝ) (x : V → ℝ) (R : V) : ℝ :=
  (G.n R : ℝ) / ∑ p : G.Production R, m R p * (G.stepProdCharge x
      p)⁻¹

/-!
### The `√17` value

The fixed point `(√17 − 1)/4` of `x ↦ (2 + 4x)/(5 + 2x)`.
-/

/-- The fixed-point value `Γ̄ = (√17 − 1)/4 ≈ 0.7808` of the recursion `x ↦ (2 + 4x)/(5 + 2x)`, that
of a one-rule witness grammar whose exit and doubling productions carry unnormalised shares `1` and
`4`. -/
noncomputable def sqrt17SolvedCharge : ℝ := (Real.sqrt 17 - 1) / 4

/-- The numeric bound `3 < √17`. -/
lemma three_lt_sqrt17 : (3 : ℝ) < Real.sqrt 17 := by
  have h : (3 : ℝ) = Real.sqrt 9 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
  rw [h]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- `1/2 < Γ̄`: the doubling production is heavy. -/
lemma one_half_lt_sqrt17SolvedCharge : 1 / 2 < sqrt17SolvedCharge := by
  rw [sqrt17SolvedCharge]
  linarith [three_lt_sqrt17]

/-- The fixed-point value `Γ̄ = (√17 − 1)/4` is positive. -/
lemma sqrt17SolvedCharge_pos : 0 < sqrt17SolvedCharge :=
    lt_trans (by norm_num) one_half_lt_sqrt17SolvedCharge

/-- The fixed-point value `Γ̄ = (√17 − 1)/4` solves the quadratic `2Γ̄² + Γ̄ − 2 = 0`. -/
lemma sqrt17SolvedCharge_sq_add_sub_eq_zero : 2 * sqrt17SolvedCharge ^ 2 + sqrt17SolvedCharge
    - 2 = 0 := by
  have h17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  rw [sqrt17SolvedCharge]
  nlinarith [h17]

end Skeleton

end PricedGrammars
