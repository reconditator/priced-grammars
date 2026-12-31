/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegMatrix.CirculationCriticality

/-!
# A tight critical law: one rule, branch or halt, at even odds

The refusal of a law whose mean matrix is not subcritical is not vacuous at the boundary. This
file exhibits the boundary case: the one-rule skeleton whose two productions are "branch into two
copies of the rule" and "halt" (`S → ⟨S⟩⟨S⟩ | ε`), carrying the law that gives each production the
value one half.

The law is proper and strictly positive on a skeleton that derives everywhere, its
mean matrix is the one-by-one matrix `[1]` and therefore has spectral radius one — the law is
critical, not subcritical — and yet the derivation from the rule terminates with probability one:
the law is *tight* (Chi–Geman; "consistent" in Booth–Thompson's term), a property that admits
critical laws. So the refusal at spectral radius one is a refusal of laws whose derivations
do finish; criticality is refused on its own account, not because the datum is defective.

Tightness here is algebra, not branching theory: the unconditional recursion for the total mass of
the finite derivations reads `q = ½·q² + ½`, the unconditional bound `q ≤ 1` makes `q` finite, and
the quadratic has the double root `1`.

It guards the subcriticality hypothesis of
`Skeleton.isProbabilityMeasure_derivationMeasure` (a proper, subcritical law gives a
probability law on the derivations): that hypothesis is sufficient, not necessary, for the
derivations to finish, and a critical law it excludes can still be tight.

## Main definitions

* `CriticalPair.branchOrHalt` — the one-rule skeleton with the productions "branch into two" and
  "halt".
* `CriticalPair.branchOrHaltLaw` — the law that gives each of the two productions the value one
  half.

## Main results

* `CriticalPair.branchOrHalt_productive` — the skeleton derives.
* `CriticalPair.isProperLaw_branchOrHaltLaw`, `CriticalPair.isPositiveLaw_branchOrHaltLaw` — the
  law is proper and strictly positive.
* `CriticalPair.meanMatrix_branchOrHaltLaw`,
  `CriticalPair.spectralRadius_meanMatrix_branchOrHaltLaw` — the mean matrix is `[1]` and its
  spectral radius is one.
* `CriticalPair.mass_rowsLaw_eq`, `CriticalPair.mass_rowsLaw_branchOrHaltLaw` — the fixed-point
  equation for the mass of the finite derivations, and its solution: the mass is one.

## Modeling decisions

* **The skeleton is a datum, not a family.** It is exhibited to show that the critical boundary is
  populated by a tight law; nothing general is derived from it, and no statement elsewhere is
  narrowed to it.
* **Criticality is the spectral radius of the mean matrix**, read through the complexification,
  exactly as subcriticality is; it is not read off a generating function.
* **Tightness is the total mass of the finite derivations** under the rows of the law, read as an
  offspring law; no almost-sure statement about an infinite object is formed.

## Scope

This module is a witness: a hand-built grammar on which a critical law is tight, so the refusal at
spectral radius one is not vacuous; nothing here is a result about every admissible grammar.
This file proves nothing about laws in general. It does not show that every critical single-type
law is tight, nor that criticality and tightness are related in either direction beyond this one
skeleton; the mass computation uses the two production multiplicities explicitly.

## Tags

critical law, witness, spectral radius, tightness, extinction mass, skeleton
-/

@[expose] public section

open scoped ENNReal BigOperators Matrix

namespace PricedGrammars

namespace CriticalPair

open Skeleton DerivationLaw

/-- **The one-rule skeleton "branch or halt"**: the single rule has two productions, production
`0` referring to the rule twice and production `1` referring to nothing. -/
@[reducible] def branchOrHalt : Skeleton Unit where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ p _ := if (p : ℕ) = 0 then 2 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **The even-odds law on "branch or halt"**: each of the two productions has value one half. -/
@[reducible] noncomputable def branchOrHaltLaw : branchOrHalt.ProdFun := fun _ _ => 1 / 2


/-- The skeleton "branch or halt" derives: the halting production refers to nothing. -/
theorem branchOrHalt_productive : branchOrHalt.Productive := fun _ =>
  IsProductive.step (1 : Fin 2) (fun _ hS => absurd rfl hS)

/-- The even-odds law on "branch or halt" is proper: nonnegative, with a row summing to one. -/
theorem isProperLaw_branchOrHaltLaw : branchOrHalt.IsProperLaw branchOrHaltLaw := by
  constructor
  · intro R p; norm_num [branchOrHaltLaw]
  · intro R
    change ∑ _p : Fin 2, (1 / 2 : ℝ) = 1
    norm_num

/-- The even-odds law on "branch or halt" is strictly positive on both productions. -/
theorem isPositiveLaw_branchOrHaltLaw : branchOrHalt.IsPositiveLaw branchOrHaltLaw := by
  intro R p; norm_num [branchOrHaltLaw]

/-- **The mean matrix is the one-by-one matrix `[1]`**: half of two references plus half of none.
Here the law is the even-odds law on "branch or halt". -/
theorem meanMatrix_branchOrHaltLaw :
    branchOrHalt.meanMatrix branchOrHaltLaw = Matrix.of fun _ _ => (1 : ℝ) := by
  funext R S
  rw [meanMatrix_apply]
  change ∑ p : Fin 2, (1 / 2 : ℝ) * ((if (p : ℕ) = 0 then 2 else 0 : ℕ) : ℝ) = 1
  norm_num

/-- **The law is critical**: the spectral radius of its mean matrix is one. Here the law is the
even-odds law on "branch or halt". -/
theorem spectralRadius_meanMatrix_branchOrHaltLaw :
    spectralRadius ℂ ((branchOrHalt.meanMatrix branchOrHaltLaw).map Complex.ofReal) = 1 := by
  refine Matrix.spectralRadius_eq_one_of_isIrreducible_vecMul_eq ?_
    (x := fun _ => 1) (fun _ => one_pos) ?_
  · rw [meanMatrix_branchOrHaltLaw]
    refine (Matrix.isIrreducible_iff_exists_pow_pos ?_).mpr fun i j => ⟨1, one_pos, ?_⟩
    · intro i j; simp
    · rw [pow_one]; simp
  · funext j
    rw [meanMatrix_branchOrHaltLaw]
    simp [Matrix.vecMul, dotProduct]

/-- Both productions have probability one half in the offspring law of the rows. Here the law is the
even-odds law on "branch or halt". -/
theorem productionLaw_rowsLaw (R : Unit) (p : branchOrHalt.Production R) :
    (branchOrHalt.rowsLaw branchOrHaltLaw isProperLaw_branchOrHaltLaw).productionLaw R p =
      1 / 2 := by
  change ENNReal.ofReal (1 / 2 : ℝ) = 1 / 2
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

/-- **The fixed-point equation for the mass of the finite derivations**, unconditionally:
`q = ½·q² + ½`. Here the law is the even-odds law on "branch or halt". -/
theorem mass_rowsLaw_eq :
    mass (branchOrHalt.rowsLaw branchOrHaltLaw isProperLaw_branchOrHaltLaw) () =
      1 / 2 * mass (branchOrHalt.rowsLaw branchOrHaltLaw isProperLaw_branchOrHaltLaw) () ^ 2 +
        1 / 2 := by
  have h := isProperLaw_branchOrHaltLaw
  change mass (branchOrHalt.rowsLaw branchOrHaltLaw h) () =
    1 / 2 * mass (branchOrHalt.rowsLaw branchOrHaltLaw h) () ^ 2 + 1 / 2
  have h2 : branchOrHalt.mult () (0 : Fin 2) () = 2 := rfl
  have h0 : branchOrHalt.mult () (1 : Fin 2) () = 0 := rfl
  conv_lhs => rw [mass_recursion _]
  rw [show (∑ p : branchOrHalt.Production (),
      (branchOrHalt.rowsLaw branchOrHaltLaw h).productionLaw () p
      *
        ∏ S, mass (branchOrHalt.rowsLaw branchOrHaltLaw h) S ^ branchOrHalt.mult () p S)
      = ((branchOrHalt.rowsLaw branchOrHaltLaw h).productionLaw () 0 *
          ∏ S, mass (branchOrHalt.rowsLaw branchOrHaltLaw h) S ^ branchOrHalt.mult () 0 S)
        + ((branchOrHalt.rowsLaw branchOrHaltLaw h).productionLaw () 1 *
          ∏ S, mass (branchOrHalt.rowsLaw branchOrHaltLaw h) S ^ branchOrHalt.mult () 1 S) from
      Fin.sum_univ_two _]
  rw [productionLaw_rowsLaw () 0, productionLaw_rowsLaw () 1]
  have e2 : (∏ S, mass (branchOrHalt.rowsLaw branchOrHaltLaw h) S ^ branchOrHalt.mult () 0 S)
      = mass (branchOrHalt.rowsLaw branchOrHaltLaw h) () ^ 2 := by
    rw [Fintype.prod_unique, h2]
  have e0 : (∏ S, mass (branchOrHalt.rowsLaw branchOrHaltLaw h) S ^ branchOrHalt.mult () 1 S)
      = 1 := by
    rw [Fintype.prod_unique, h0, pow_zero]
  rw [e2, e0, mul_one]

/-- **The critical law is tight**: the finite derivations from the rule carry total mass one. The
quadratic `q = ½·q² + ½` has the double root `1`, and the unconditional bound `q ≤ 1` admits nothing
else. Here the law is the even-odds law on "branch or halt". -/
theorem mass_rowsLaw_branchOrHaltLaw :
    mass (branchOrHalt.rowsLaw branchOrHaltLaw isProperLaw_branchOrHaltLaw) () = 1 := by
  have h := isProperLaw_branchOrHaltLaw
  change mass (branchOrHalt.rowsLaw branchOrHaltLaw h) () = 1
  set q : ℝ≥0∞ := mass (branchOrHalt.rowsLaw branchOrHaltLaw h) () with hq
  have hne : q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (mass_le_one _ ())
  have hsq : q ^ 2 ≠ ⊤ := by rw [pow_two]; exact ENNReal.mul_ne_top hne hne
  have hhalf : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hprod : (1 / 2 : ℝ≥0∞) * q ^ 2 ≠ ⊤ := ENNReal.mul_ne_top hhalf hsq
  have hreal : q.toReal = 1 / 2 * q.toReal ^ 2 + 1 / 2 := by
    conv_lhs => rw [hq, mass_rowsLaw_eq]
    rw [ENNReal.toReal_add hprod hhalf, ENNReal.toReal_mul, ENNReal.toReal_pow]
    norm_num
  have hone : q.toReal = 1 := by nlinarith [hreal, sq_nonneg (q.toReal - 1)]
  calc q = ENNReal.ofReal q.toReal := (ENNReal.ofReal_toReal hne).symm
    _ = 1 := by rw [hone, ENNReal.ofReal_one]

end CriticalPair

end PricedGrammars
