/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.RadicalsWitness

/-!
# The radicals witness has integer data

The charge `RadicalsWitness.radicalsWitnessCharge` (`(1, 2, 3)`, `(3, 2, 1)`) and the shares
`RadicalsWitness.radicalsWitnessShares` (`(1, 1, 1)`, `(2, 2, 1)`) of the two-rule witness
`RadicalsWitness.radicalsWitness` take an integer value at every production.

## Main results

* `RadicalsWitness.radicalsWitnessCharge_int` — every value of the charge is the cast of an
  integer.
* `RadicalsWitness.radicalsWitnessShares_int` — every value of the shares is the cast of an
  integer.

## Modeling decisions

* "Integer value" is `∃ z : ℤ, f R p = z`, the cast from `ℤ` to `ℝ`.

## Scope

* Only the data of this one witness are treated in this module.

## Tags

witness
-/

@[expose] public section

namespace PricedGrammars

namespace RadicalsWitness

/-- **The charge of the radicals witness has integer values.** -/
theorem radicalsWitnessCharge_int :
    ∀ R (p : radicalsWitness.Production R), ∃ z : ℤ, radicalsWitnessCharge R p = z := by
  intro R p
  refine ⟨(![![1, 2, 3], ![3, 2, 1]] : Fin 2 → Fin 3 → ℤ) R p, ?_⟩
  change (![![1, 2, 3], ![3, 2, 1]] : Fin 2 → Fin 3 → ℝ) R p = _
  fin_cases R <;> fin_cases p <;> simp

/-- **The shares of the radicals witness have integer values.** -/
theorem radicalsWitnessShares_int :
    ∀ R (p : radicalsWitness.Production R), ∃ z : ℤ, radicalsWitnessShares R p = z := by
  intro R p
  refine ⟨(![![1, 1, 1], ![2, 2, 1]] : Fin 2 → Fin 3 → ℤ) R p, ?_⟩
  change (![![1, 1, 1], ![2, 2, 1]] : Fin 2 → Fin 3 → ℝ) R p = _
  fin_cases R <;> fin_cases p <;> simp

end RadicalsWitness

end PricedGrammars
