/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CountSystem

/-!
# The least solution of a count system at a general count vector

At every count vector the count system is solved by its Neumann series, and the series lies below
every solution at every rule whose rule total is finite. A count vector with finite entries has
finite rule totals on a skeleton with finitely many productions at every rule.

## Main results

* `CountableSkeleton.ruleMass_ne_top_of_hasFiniteProductions` — finitely many productions at every
  rule and finite entries give finite rule totals.
* `CountableSkeleton.countSystemSolution_le_of_ruleMass_ne_top` — the least solution lies below
  every solution at every rule of finite rule total, a rule of total zero included.

## Modeling decisions

* A count vector is a function on the productions with values in `[0, ∞]`; its rule total is
  `CountableSkeleton.ruleMass`; the count system is read at the rules of positive finite total
  (`CountableSkeleton.IsCountSystemSolution`).

## Scope

* Whether the least solution is finite is not treated here.

## Tags

countable skeleton, count vector, count system, Neumann series
-/

@[expose] public section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **Finitely many productions and finite entries give finite rule totals.** -/
theorem ruleMass_ne_top_of_hasFiniteProductions (hG : G.HasFiniteProductions)
    {N : ∀ R, G.Production R → ℝ≥0∞} (hN : ∀ R p, N R p ≠ ⊤) (R : V) : G.ruleMass N R ≠ ⊤ := by
  have := hG R
  have := Fintype.ofFinite (G.Production R)
  rw [ruleMass_apply, tsum_fintype]
  exact ENNReal.sum_ne_top.2 fun p _ => hN R p

/-- **The least solution lies below every solution of the count system** at every rule of finite
rule total. -/
theorem countSystemSolution_le_of_ruleMass_ne_top {γ : ∀ R, G.Production R → ℝ≥0}
    {N : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞} (hx : G.IsCountSystemSolution γ N x) {R : V}
    (hR : G.ruleMass N R ≠ ⊤) : G.countSystemSolution γ N R ≤ x R := by
  by_cases h0 : G.ruleMass N R = 0
  · rw [countSystemSolution_eq_zero h0]
    exact zero_le
  · exact countSystemSolution_le hx h0 hR

end CountableSkeleton

end PricedGrammars
