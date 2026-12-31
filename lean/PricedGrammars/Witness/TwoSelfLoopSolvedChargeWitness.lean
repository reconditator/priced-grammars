/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module
public import Mathlib.Analysis.Real.Sqrt


/-!
# A three-rule witness with two cyclic components: the closed-form solved charges

The numbers of a three-rule witness grammar whose two recursive rules are independent
self-loops of different out-degree,

    `S → ⟨A⟩ | ⟨B⟩`,   `A → ⟨A⟩ | ε`,   `B → b₁⟨B⟩ | b₂⟨B⟩ | e₁ | e₂ | e₃`,

with all traversal surcharges (`cost`) zero. The closed-form solved-charge vector named for it, at
the unit charge and equal shares, is `(Γ̄_S, √2, √15/3)`, with `Γ̄_S` the harmonic mean of `1 + √2`
and `1 + √15/3`. This file names those three numbers and proves their positivity and the algebraic
characterization of the `B` coordinate.

It is a shared object: `TiedBranchSizeWitness` reads these numbers as the solved charges of its
unit base.

## Main definitions

* `solvedChargeA`, `solvedChargeB`, `solvedChargeS`, `twoSelfLoopSolvedCharge` — the
  closed-form solved-charge vector `(Γ̄(S), Γ̄(A), Γ̄(B))`.

## Main results

* `solvedChargeA_pos`, `solvedChargeB_pos`, `solvedChargeS_pos` — the three coordinates
  are positive.
* `solvedChargeB_sq` — `3·Γ̄(B)² = 5`, the algebraic characterization of the `B`
  coordinate.

## Modeling decisions

* The coordinates are real numbers given in closed form: `Γ̄(A) = √2`, `Γ̄(B) = √15/3`, and
  `solvedChargeS` is *defined* by the harmonic-mean formula of the start symbol, since the
  start symbol is not recursive and its coordinate is determined by the other two.

## Scope

* This module works one hand-built grammar (`S → ⟨A⟩ | ⟨B⟩`, `A → ⟨A⟩ | ε`,
  `B → b₁⟨B⟩ | b₂⟨B⟩ | e₁ | e₂ | e₃`); nothing here is a result about every admissible grammar.
* The grammar itself is not built here, and no statement here says that the vector is a fixed
  point of a harmonic system, or computes a recursion probability, a mean matrix or a spectral
  radius: the file holds the numbers and their elementary properties only.
* Nothing here is a statement about other skeletons, other charges or share vectors.

## Tags

skeleton, harmonic system, solved charge, self-loop, witness
-/

@[expose] public section

open scoped BigOperators ENNReal

open Matrix

namespace PricedGrammars

namespace NonDegeneracyWitness

/-! ### The harmonic solved-charge vector -/

/-- At the unit charge and equal shares on the three-rule witness grammar, the solved charge of `A`,
whose cyclic component is `{A}`. -/
noncomputable def solvedChargeA : ℝ := Real.sqrt 2

/-- At the unit charge and equal shares on the three-rule witness grammar, the solved charge of `B`,
whose cyclic component is `{B}`. -/
noncomputable def solvedChargeB : ℝ := Real.sqrt 15 / 3

/-- The solved charge of the start symbol in the three-rule witness grammar at the unit charge and
equal shares, the harmonic mean of `1 + Γ̄(A)` and `1 + Γ̄(B)`:
`Γ̄(S) = 2/(1/(1 + Γ̄(A)) + 1/(1 + Γ̄(B)))`. -/
noncomputable def solvedChargeS : ℝ := 2 / (1 / (1 + solvedChargeA) + 1 / (1 + solvedChargeB))

/-- The harmonic solved-charge vector `(Γ̄(S), Γ̄(A), Γ̄(B))` of the three-rule witness grammar at
the unit charge and equal shares. -/
noncomputable def twoSelfLoopSolvedCharge : Fin 3 → ℝ := ![solvedChargeS,
    solvedChargeA, solvedChargeB]

/-- **The solved charge of `A` in the three-rule witness grammar is positive.** -/
theorem solvedChargeA_pos : 0 < solvedChargeA := Real.sqrt_pos.mpr (by norm_num)

/-- **The solved charge of `B` in the three-rule witness grammar is positive.** -/
theorem solvedChargeB_pos : 0 < solvedChargeB :=
  div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)

/-- The algebraic characterization of the solved charge of `B` in the three-rule witness grammar:
`3·Γ̄(B)² = 5`. -/
theorem solvedChargeB_sq : 3 * solvedChargeB ^ 2 = 5 := by
  have h : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  rw [solvedChargeB, div_pow, h]
  norm_num

/-- **The solved charge of the start symbol in the three-rule witness grammar is positive.** -/
theorem solvedChargeS_pos : 0 < solvedChargeS := by
  have hA := solvedChargeA_pos
  have hB := solvedChargeB_pos
  refine div_pos (by norm_num) (by positivity)

end NonDegeneracyWitness

end PricedGrammars
