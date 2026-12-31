/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Irreducible
public import PricedGrammars.Countable.LawRates
import PricedGrammars.Classical.NonnegKernel.CollatzWielandtAttained

/-!
# The bounded Collatz–Wielandt number of a law is attained

On a countable skeleton with finitely many productions at every rule, the rows of the mean matrix
have finite support. So at an irreducible mean matrix the bounded Collatz–Wielandt number `ρ_1c` is
finite exactly when some positive finite function `y` on the rules has `(M_Q y)(R)/y(R) = ρ_1c` at
every rule `R`.

## Main results

* `CountableSkeleton.finite_support_meanMatrix` — the rows of the mean matrix.
* `CountableSkeleton.boundedCollatzWielandt_ne_top_iff_exists` — the attainment.

## Modeling decisions

* `Q` is any finite row function; its rows need not sum to one.

## Scope

* Finitely many productions at every rule and an irreducible mean matrix, on any number of rules.
  The function `y` may be unbounded.

## Tags

countable skeleton, mean matrix, Collatz–Wielandt number, eigenvector
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- With finitely many productions at every rule, each rule's row of the mean matrix has finite
support. -/
theorem finite_support_meanMatrix (hG : G.HasFiniteProductions) (Q : ∀ R, G.Production R → ℝ≥0∞)
    (R : V) : (Function.support (G.meanMatrix Q R)).Finite := by
  have := hG R
  refine (Set.finite_iUnion fun p : G.Production R => (G.mult R p).support.finite_toSet).subset ?_
  intro S hS
  by_contra h
  refine hS (ENNReal.tsum_eq_zero.mpr fun p => ?_)
  have h1 : G.mult R p S = 0 := by
    by_contra h2
    exact h (Set.mem_iUnion.mpr ⟨p, Finsupp.mem_support_iff.mpr h2⟩)
  rw [h1, Nat.cast_zero, mul_zero]

/-- **The bounded Collatz–Wielandt number of a law is attained where every rule has finitely many
productions**: on a skeleton with finitely many productions at every rule, on any number of rules,
at a finite row function `Q` with an irreducible mean matrix, `ρ_1c` is finite exactly when some
`y`, positive and finite at every rule, has `(M_Q y)(R)/y(R) = ρ_1c` at every rule. -/
theorem boundedCollatzWielandt_ne_top_iff_exists (hG : G.HasFiniteProductions)
    {Q : ∀ R, G.Production R → ℝ≥0∞} (hQ : ∀ R p, Q R p ≠ ⊤)
    (hirr : (G.meanMatrix Q).IsIrreducible) (R₀ : V) :
    G.boundedCollatzWielandt Q R₀ ≠ ⊤ ↔ ∃ y : V → ℝ≥0∞, (∀ R, 0 < y R) ∧ (∀ R, y R ≠ ⊤) ∧
      ∀ R, (G.meanMatrix Q • y) R / y R = G.boundedCollatzWielandt Q R₀ := by
  refine hirr.boundedCollatzWielandt_ne_top_iff_exists (fun R S => ?_)
    (finite_support_meanMatrix hG Q) R₀
  have := hG R
  have := Fintype.ofFinite (G.Production R)
  rw [meanMatrix_apply, tsum_fintype]
  exact ENNReal.sum_ne_top.mpr fun p _ => ENNReal.mul_ne_top (hQ R p) (ENNReal.natCast_ne_top _)

end CountableSkeleton

end PricedGrammars

end

end
