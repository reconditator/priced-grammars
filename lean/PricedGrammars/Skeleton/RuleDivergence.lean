/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Skeleton.Basic
import PricedGrammars.Skeleton.GrammarSkeleton

/-!
# The uniform row at a rule

At a rule `R` with `n_R` productions, the *uniform row* puts mass `1/n_R` on every production.
It is the flat reference row against which the divergence of a pricing output at one rule is
read (for instance through `VisitKL.rowKL` at the harmonic row `Skeleton.P` against it).
This file defines the row and shows that it is a probability row at every rule.

## Main definitions

* `uniformRow` — the uniform row `1/n_R` at a rule `R`.

## Main results

* `sum_uniformRow` — at every rule the uniform row sums to one.

## Modeling decisions

* `uniformRow` is the flat row `1/n_R`, a reference row for a divergence, not
  the pricing output of a charge and a share vector.

## Scope

* No divergence, mean or fixed-point statement is made in this module; it only supplies the
  reference row and its normalisation.

## Tags

uniform row, reference row, skeleton
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace RuleDivergence

open PricedGrammars PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- The uniform row at `R`: mass `1/n_R` on every production. -/
noncomputable def uniformRow (R : V) : G.Production R → ℝ := fun _ => ((G.n R : ℝ))⁻¹

variable {G}

section

variable {R : V}

/-- The uniform row is a probability row. -/
theorem sum_uniformRow :
    ∑ _p : G.Production R, uniformRow G R _p = 1 := by
  have hn : ((G.n R : ℝ)) ≠ 0 := Nat.cast_ne_zero.2 (G.n_ne_zero R)
  simp only [uniformRow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [show (Fintype.card (G.Production R) : ℝ) = (G.n R : ℝ) from rfl]
  exact mul_inv_cancel₀ hn

end

end RuleDivergence

end PricedGrammars
