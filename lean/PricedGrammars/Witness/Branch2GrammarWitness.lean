/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Data.Fin.VecNotation
public import PricedGrammars.Skeleton.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring.RingNF

/-!
# The two-rule branching grammar `branch2`

The two-rule branching grammar

```text
branch2 = { A → ⟨A⟩⟨B⟩ | ε ; B → ⟨B⟩ | ε }
```

as a `Skeleton (Fin 2)` with the `cost` field zero, with its reference multiplicities
and the offspring aggregate `∏_S Z_S ^ mult` of each of its four productions. `A → ⟨A⟩⟨B⟩` carries
two rule occurrences, so `branch2` is a branching (not linear) grammar with a self-loop of the
dependency graph at each rule.

It is a shared object: `CensusGapBothSignsWitness` reads it to show that the census gap takes both
signs.

## Main definitions

* `branch2Mult`, `branch2` — the two-rule branching grammar
  `{A → ⟨A⟩⟨B⟩ | ε; B → ⟨B⟩ | ε}` and its reference multiplicities, with the `cost` field
  zero.
* `branch2E` — a production of `branch2` named by its index.

## Main results

* `branch2_n` — each rule has exactly two productions.
* `branch2_sum_production` — every real total over a rule's productions is a two-term total.
* `prod_mult_one_stay`, `prod_mult_one_exit`, `prod_mult_zero_stay`,
  `prod_mult_zero_exit` — the offspring aggregate of each of the four productions.

## Modeling decisions

* Rule `0` is `A`, rule `1` is `B`; production `0` of a rule is its recursive production and
  production `1` its reference-free production.
* `branch2` carries the `cost` field zero on every production; any charge or law on it is
  supplied by the general constructions of the library, not fixed here.

## Scope

* This module works one hand-built grammar (`branch2`: `A → ⟨A⟩⟨B⟩ | ε`, `B → ⟨B⟩ | ε`); nothing
  here is a result about every admissible grammar.
* This module fixes one concrete grammar and its combinatorics; it states no pricing,
  probability, spectral or census-gap result about it.

## Tags

witness, skeleton, census transfer, spectral radius, pressure, gap certificate

-/

@[expose] public section

open scoped BigOperators

open Matrix

namespace PricedGrammars

namespace CensusGapPositive

open PricedGrammars PricedGrammars.Skeleton

/-! ### The skeleton -/

/-- The reference multiplicities of `branch2`, rule by rule: rule `0` is
`A` with productions `⟨A⟩⟨B⟩`, `ε`; rule `1` is `B` with productions `⟨B⟩`, `ε`. -/
def branch2Mult : Fin 2 → Fin 2 → Fin 2 → ℕ :=
  ![![![1, 1], ![0, 0]],
    ![![0, 1], ![0, 0]]]

/-- **`branch2`** — the two-rule branching grammar `{A → ⟨A⟩⟨B⟩ | ε; B → ⟨B⟩ | ε}` with the `cost`
field zero. -/
def branch2 : Skeleton (Fin 2) where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult := branch2Mult
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- Naming a production by its index (a bare numeral does not elaborate at the
definitionally-`Fin 2` type `branch2.Production R`). -/
def branch2E (R : Fin 2) (k : Fin 2) : branch2.Production R := k

/-- Every rule of `branch2` has exactly two productions. -/
lemma branch2_n (R : Fin 2) : branch2.n R = 2 := rfl

/-- Both rules have exactly two productions, so every sum over `branch2.Production R`
is a two-term sum. -/
lemma branch2_sum_production (R : Fin 2) (f : branch2.Production R → ℝ) :
    ∑ p : branch2.Production R, f p = f (branch2E R 0) + f (branch2E R 1) :=
  Fin.sum_univ_two f

/-- The production `A → ⟨A⟩⟨B⟩` references `A` once. -/
lemma branch2Mult_apply_zero_zero_zero : branch2.mult 0 (branch2E 0 0) 0 = 1 := rfl
/-- The production `A → ⟨A⟩⟨B⟩` references `B` once. -/
lemma branch2Mult_apply_zero_zero_one : branch2.mult 0 (branch2E 0 0) 1 = 1 := rfl
/-- The production `A → ε` does not reference `A`. -/
lemma branch2Mult_apply_zero_one_zero : branch2.mult 0 (branch2E 0 1) 0 = 0 := rfl
/-- The production `A → ε` does not reference `B`. -/
lemma branch2Mult_apply_zero_one_one : branch2.mult 0 (branch2E 0 1) 1 = 0 := rfl
/-- The production `B → ⟨B⟩` does not reference `A`. -/
lemma branch2Mult_apply_one_zero_zero : branch2.mult 1 (branch2E 1 0) 0 = 0 := rfl
/-- The production `B → ⟨B⟩` references `B` once. -/
lemma branch2Mult_apply_one_zero_one : branch2.mult 1 (branch2E 1 0) 1 = 1 := rfl
/-- The production `B → ε` does not reference `A`. -/
lemma branch2Mult_apply_one_one_zero : branch2.mult 1 (branch2E 1 1) 0 = 0 := rfl
/-- The production `B → ε` does not reference `B`. -/
lemma branch2Mult_apply_one_one_one : branch2.mult 1 (branch2E 1 1) 1 = 0 := rfl

/-- The offspring aggregate `∏_S Z_S ^ mult` of `B → ⟨B⟩`. -/
lemma prod_mult_one_stay (Z : Fin 2 → ℝ) :
    (∏ S : Fin 2, Z S ^ branch2.mult 1 (branch2E 1 0) S) = Z 1 := by
  rw [Fin.prod_univ_two (fun S => Z S ^ branch2.mult 1 (branch2E 1 0) S),
    branch2Mult_apply_one_zero_zero, branch2Mult_apply_one_zero_one]
  ring

/-- The production `B → ε` of `branch2` references nothing, so its offspring aggregate
`∏_S Z_S ^ mult` is `1` for every vector `Z`. -/
lemma prod_mult_one_exit (Z : Fin 2 → ℝ) :
    (∏ S : Fin 2, Z S ^ branch2.mult 1 (branch2E 1 1) S) = 1 := by
  rw [Fin.prod_univ_two (fun S => Z S ^ branch2.mult 1 (branch2E 1 1) S),
    branch2Mult_apply_one_one_zero, branch2Mult_apply_one_one_one]
  ring

/-- The offspring aggregate `∏_S Z_S ^ mult` of `A → ⟨A⟩⟨B⟩`. -/
lemma prod_mult_zero_stay (Z : Fin 2 → ℝ) :
    (∏ S : Fin 2, Z S ^ branch2.mult 0 (branch2E 0 0) S) = Z 0 * Z 1 := by
  rw [Fin.prod_univ_two (fun S => Z S ^ branch2.mult 0 (branch2E 0 0) S),
    branch2Mult_apply_zero_zero_zero, branch2Mult_apply_zero_zero_one]
  ring

/-- The production `A → ε` of `branch2` references nothing, so its offspring aggregate
`∏_S Z_S ^ mult` is `1` for every vector `Z`. -/
lemma prod_mult_zero_exit (Z : Fin 2 → ℝ) :
    (∏ S : Fin 2, Z S ^ branch2.mult 0 (branch2E 0 1) S) = 1 := by
  rw [Fin.prod_univ_two (fun S => Z S ^ branch2.mult 0 (branch2E 0 1) S),
    branch2Mult_apply_zero_one_zero, branch2Mult_apply_zero_one_one]
  ring

end CensusGapPositive

end PricedGrammars
