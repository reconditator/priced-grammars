/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import PricedGrammars.Countable.ChargeTilt
public import PricedGrammars.Countable.Visitation
import PricedGrammars.Countable.DerivationLawIdentification
import PricedGrammars.Countable.TableConditionedLaw

/-!
# Two laws that do not finish, with the same mass on every finished derivation

The grammar `R_0 → ⟨R_1⟩⟨R_2⟩ | a`, `R_1 → ⟨R_1⟩⟨R_1⟩ | a`, `R_2 → ⟨R_2⟩⟨R_2⟩ | a` has three rules
and two productions at each. The law `Q` branches with probability `1/2` at `R_0`, `2/3` at `R_1`
and `1/3` at `R_2`; the law `Q'` is `Q` with the rows of `R_1` and `R_2` exchanged. Every finished
derivation from `R_0` has the same mass under both, and the rows differ at `R_1`, a rule `Q` visits.
What is missing is finishing: `Q` does not finish from `R_0`. The mass of a derivation from `R_0`
holds a factor from `R_1` and a factor from `R_2` only through their product, and a constant can
move from the one to the other: the masses of `Q'` from `R_1` are twice those of `Q`, and from `R_2`
half.

## Main definitions

* `branchingPair` — the grammar; `branchingPairLaw A` — the law that branches with probability
  `1/2` at `R_0`, `2/3` at the rule `A` and `1/3` at the other.

## Main results

* `derivMass_eq_and_rows_ne` — the grammar is productive, `Q` and `Q'` are strictly positive, `Q`
  does not finish from `R_0`, every finished derivation from `R_0` has the same mass under both, `Q`
  visits `R_1`, and the rows at `R_1` differ.

## Modeling decisions

* The rules are `Fin 3`, with `R_i = i`; the production `true` branches and `false` is the terminal
  `a`. `Q` is `branchingPairLaw 1` and `Q'` is `branchingPairLaw 2`.
* The rows of `Q'` are those of `Q` read through the vector `(1, 1/2, 2)` by
  `CountableSkeleton.fixedPointDualRows`; that the masses then telescope is
  `CountableSkeleton.derivMass_fixedPointDualRows`.

## Scope

This module is a witness: one hand-built grammar with two laws. It shows that finishing from the
start cannot be dropped from `CountableSkeleton.derivMass_eq_iff_rows_eq_on_visited`. The value of
the finishing probability from `R_0` is not computed here.

## Tags

witness, finite grammar, identifiability, derivation law, finishing, conditioned rows
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace BranchingPairWitness

/-- **The grammar** `R_0 → ⟨R_1⟩⟨R_2⟩ | a`, `R_1 → ⟨R_1⟩⟨R_1⟩ | a`, `R_2 → ⟨R_2⟩⟨R_2⟩ | a`; the
production `true` branches, `false` is the terminal `a`. -/
def branchingPair : CountableSkeleton (Fin 3) where
  Production _ := Bool
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult R p := if p then
    (if R = 0 then Finsupp.single 1 1 + Finsupp.single 2 1 else Finsupp.single R 2) else 0

/-- The probability of the branching production at a rule: `1/2` at `R_0`, `2/3` at the rule `A`,
`1/3` at the other. -/
def branchProb (A R : Fin 3) : ℝ≥0 := if R = 0 then 1 / 2 else if R = A then 2 / 3 else 1 / 3

/-- The probability of the terminal production at a rule: `1/2` at `R_0`, `1/3` at the rule `A`,
`2/3` at the other. -/
def stopProb (A R : Fin 3) : ℝ≥0 := if R = 0 then 1 / 2 else if R = A then 1 / 3 else 2 / 3

/-- **The law that branches with probability** `1/2` at `R_0`, `2/3` at the rule `A` and `1/3` at
the other. -/
def branchingPairLaw (A : Fin 3) : branchingPair.ProperLaw where
  productionLaw R := PMF.ofFintype (α := Bool)
    (fun p => if p then (branchProb A R : ℝ≥0∞) else (stopProb A R : ℝ≥0∞)) (by
      rw [Fintype.sum_bool]
      simp only [if_true, Bool.false_eq_true, if_false]
      norm_cast
      apply NNReal.eq
      simp only [branchProb, stopProb]
      split_ifs <;> norm_num)

theorem branchingPairLaw_rows_true (A R : Fin 3) :
    (branchingPairLaw A).rows R true = (branchProb A R : ℝ≥0∞) := rfl

theorem branchingPairLaw_rows_false (A R : Fin 3) :
    (branchingPairLaw A).rows R false = (stopProb A R : ℝ≥0∞) := rfl

/-- Every rule of `branchingPair` is productive: `a` is terminal. -/
theorem productive_branchingPair : branchingPair.Productive := fun _ =>
  .step (G := branchingPair) false fun _ h => absurd rfl h

/-- **The law `branchingPairLaw A` is strictly positive** for every rule `A`. Here the grammar is
`R_0 → ⟨R_1⟩⟨R_2⟩ | a`, `R_1 → ⟨R_1⟩⟨R_1⟩ | a`, `R_2 → ⟨R_2⟩⟨R_2⟩ | a`. -/
theorem isPositiveLaw_branchingPairLaw (A : Fin 3) : IsPositiveLaw (branchingPairLaw A) := by
  intro R p
  change 0 < (branchingPairLaw A).rows R p
  cases p
  · rw [branchingPairLaw_rows_false, ENNReal.coe_pos, stopProb]
    split_ifs <;> norm_num
  · rw [branchingPairLaw_rows_true, ENNReal.coe_pos, branchProb]
    split_ifs <;> norm_num

/-- The vector `(1, 1/2, 2)` on the rules that carries the rows of `Q` to those of `Q'`. Here `Q` is
`branchingPairLaw 1` and `Q'` is `branchingPairLaw 2`. -/
def massFactor (R : Fin 3) : ℝ≥0 := if R = 0 then 1 else if R = 1 then 1 / 2 else 2

/-- The rows of `Q'` are the rows of `Q` read through the vector `(1, 1/2, 2)`. Here `Q` is
`branchingPairLaw 1` and `Q'` is `branchingPairLaw 2`, on the grammar `branchingPair`. -/
theorem branchingPairLaw_rows_eq_fixedPointDualRows :
    (branchingPairLaw 2).rows = branchingPair.fixedPointDualRows (branchingPairLaw 1).rows
      fun R => (massFactor R : ℝ≥0∞) := by
  have hne : ∀ R, (massFactor R : ℝ≥0∞) ≠ 0 := fun R => by
    rw [ENNReal.coe_ne_zero, massFactor]
    split_ifs <;> norm_num
  funext R p
  rw [fixedPointDualRows_apply, ENNReal.eq_div_iff (hne R) ENNReal.coe_ne_top]
  cases p
  · rw [branchingPairLaw_rows_false, branchingPairLaw_rows_false]
    change _ = _ * (0 : Fin 3 →₀ ℕ).prod _
    rw [Finsupp.prod_zero_index, mul_one]
    norm_cast
    apply NNReal.eq
    fin_cases R <;> norm_num [stopProb, massFactor, Fin.ext_iff]
  · rw [branchingPairLaw_rows_true, branchingPairLaw_rows_true]
    by_cases hR : R = 0
    · subst hR
      change _ = _ * (Finsupp.single (1 : Fin 3) 1 + Finsupp.single (2 : Fin 3) 1).prod _
      rw [Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]),
        Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp), pow_one, pow_one]
      norm_cast
      apply NNReal.eq
      norm_num [branchProb, massFactor, Fin.ext_iff]
    · have hm : branchingPair.mult R true = Finsupp.single R 2 := by simp [branchingPair, hR]
      rw [hm, Finsupp.prod_single_index (by simp)]
      norm_cast
      apply NNReal.eq
      fin_cases R <;>
        first | exact absurd rfl hR | norm_num [branchProb, massFactor, Fin.ext_iff]

/-- **The masses from `R_0` agree** on the grammar `branchingPair` under `branchingPairLaw 1` and
`branchingPairLaw 2`, derivation by derivation. -/
theorem derivMass_branchingPairLaw_eq (τ : branchingPair.Derivation 0) :
    branchingPair.derivMass (branchingPairLaw 1).rows τ =
      branchingPair.derivMass (branchingPairLaw 2).rows τ := by
  rw [branchingPairLaw_rows_eq_fixedPointDualRows, derivMass_fixedPointDualRows _ _
    (fun R => by
      rw [ENNReal.coe_ne_zero, massFactor]
      split_ifs <;> norm_num)
    fun _ => ENNReal.coe_ne_top]
  simp [massFactor]

/-- **Finishing is needed for the identification**: on the productive grammar
`R_0 → ⟨R_1⟩⟨R_2⟩ | a`, `R_1 → ⟨R_1⟩⟨R_1⟩ | a`, `R_2 → ⟨R_2⟩⟨R_2⟩ | a`, the strictly positive laws
`branchingPairLaw 1` and `branchingPairLaw 2`, the first of which does not finish from `R_0`, give
every finished derivation from `R_0` the same mass, and their rows differ at `R_1`, a rule the first
visits from `R_0`. -/
theorem derivMass_eq_and_rows_ne :
    branchingPair.Productive ∧ IsPositiveLaw (branchingPairLaw 1) ∧
      IsPositiveLaw (branchingPairLaw 2) ∧
      branchingPair.extinctionVector (branchingPairLaw 1).rows 0 ≠ 1 ∧
      (∀ τ : branchingPair.Derivation 0,
        branchingPair.derivMass (branchingPairLaw 1).rows τ =
          branchingPair.derivMass (branchingPairLaw 2).rows τ) ∧
      branchingPair.treeLawVisitation (branchingPairLaw 1).rows 0 1 ≠ 0 ∧
      (branchingPairLaw 1).rows 1 ≠ (branchingPairLaw 2).rows 1 := by
  have hv : branchingPair.treeLawVisitation (branchingPairLaw 1).rows 0 1 ≠ 0 :=
    treeLawVisitation_ne_zero_of_mem_support (treeLawVisitation_self_ne_zero _ 0) (p := true)
      (isPositiveLaw_branchingPairLaw 1 0 true).ne' (by
        change (Finsupp.single (1 : Fin 3) 1 + Finsupp.single (2 : Fin 3) 1 : Fin 3 →₀ ℕ) 1 ≠ 0
        simp)
  have hne : (branchingPairLaw 1).rows 1 ≠ (branchingPairLaw 2).rows 1 := fun h => by
    have := congrFun h true
    rw [branchingPairLaw_rows_true, branchingPairLaw_rows_true, ENNReal.coe_inj] at this
    have := congrArg NNReal.toReal this
    norm_num [branchProb, Fin.ext_iff] at this
  exact ⟨productive_branchingPair, isPositiveLaw_branchingPairLaw 1,
    isPositiveLaw_branchingPairLaw 2,
    fun e => hne ((derivMass_eq_iff_rows_eq_on_visited _ _ e).1 derivMass_branchingPairLaw_eq 1 hv),
    derivMass_branchingPairLaw_eq, hv, hne⟩

end BranchingPairWitness

end CountableSkeleton

end PricedGrammars
