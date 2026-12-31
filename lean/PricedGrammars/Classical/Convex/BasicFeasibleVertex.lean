/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Convex.BasicFeasibleSolution

/-!
# A maximising vertex with few positive entries

For real matrices `A : Matrix κ ι ℝ`, `C : Matrix μ ι ℝ` and vectors `b`, `c`, a linear objective
`x ↦ w ⬝ᵥ x` bounded above on the nonempty polyhedron `{x ≥ 0 : A x = b, C x ≤ c}` attains its
supremum at one extreme point which has at most `|κ| + |μ|` positive entries: the maximiser is
both a vertex and a basic feasible solution.

## Main results

* `BasicFeasibleSolution.exists_mem_extremePoints_isMaxOn_card_pos_le` — a nonempty polyhedron on
  which the objective is bounded above has an extreme point maximising the objective with at most
  `|κ| + |μ|` positive entries.

## Modeling decisions

* The polyhedron is `BasicFeasibleSolution.feasibleSet A b C c`, its vertices Mathlib's
  `Set.extremePoints ℝ`; attainment is `IsMaxOn`; the positive entries are counted as
  `(Finset.univ.filter fun i => 0 < x i).card`.

## Scope

Only real scalars and polyhedra in the nonnegative orthant, and only objectives bounded above;
the count `|κ| + |μ|` is the crude bound by all rows, not by the rows active at the maximiser.

## Tags

linear programming, basic feasible solution, extreme point, vertex
-/

@[expose] public section

namespace BasicFeasibleSolution

variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]

/-- **A maximising vertex with at most `|κ| + |μ|` positive entries.** If the polyhedron
`{x ≥ 0 : A x = b, C x ≤ c}` is nonempty and `x ↦ w ⬝ᵥ x` is bounded above on it, some extreme
point maximises the objective and has at most as many positive entries as there are rows. -/
theorem exists_mem_extremePoints_isMaxOn_card_pos_le (A : Matrix κ ι ℝ) (b : κ → ℝ)
    (C : Matrix μ ι ℝ) (c : μ → ℝ) (w : ι → ℝ) (hne : (feasibleSet A b C c).Nonempty)
    (hbdd : BddAbove ((fun y => w ⬝ᵥ y) '' feasibleSet A b C c)) :
    ∃ x ∈ Set.extremePoints ℝ (feasibleSet A b C c),
      IsMaxOn (fun y => w ⬝ᵥ y) (feasibleSet A b C c) x ∧
      (Finset.univ.filter fun i => 0 < x i).card ≤ Fintype.card κ + Fintype.card μ := by
  obtain ⟨x, hx, hmax⟩ := exists_mem_extremePoints_isMaxOn w hne hbdd
  exact ⟨x, hx, hmax, (card_pos_le_of_mem_extremePoints hx).trans
    (Nat.add_le_add_left (Finset.card_le_univ _) _)⟩

end BasicFeasibleSolution
