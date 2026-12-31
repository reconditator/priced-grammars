/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CountSystem
public import PricedGrammars.Countable.Visitation

/-!
# A circulation on a rule no derivation enters

Two linear skeletons on the rules `s` (`false`) and `R` (`true`), with `s → a`:
* the *loop*, `R → ⟨R⟩` alone: every law is strictly positive, and `R` is not productive;
* the *loop with an exit*, `s → a | a′`, `R → ⟨R⟩ | b`: productive, at the law `a` at `s` and
  `(1, 0)` at `R`, which is not strictly positive.

In both, the vector with one use of `s → a` and one use of `R → ⟨R⟩` conserves flow with root mass
`𝟙_s`, has the rows of the law and finite total `2`, yet its mass at `R` is `1` while the
tree-law visitation of `R` from `s` is `0`. So the statement that on a linear skeleton a finite
total forces the rule masses to be the tree-law visitation needs both a productive skeleton and
strictly positive rows (`CountableSkeleton.ruleMass_eq_treeLawVisitation_of_tsum_ruleMass_ne_top`).

## Main definitions

* `CountableSkeleton.UnreachedCirculationWitness.loopSkeleton`,
  `CountableSkeleton.UnreachedCirculationWitness.exitSkeleton` — the two skeletons.
* `CountableSkeleton.UnreachedCirculationWitness.loopLaw`,
  `CountableSkeleton.UnreachedCirculationWitness.exitLaw` — their laws.

## Main results

* `CountableSkeleton.UnreachedCirculationWitness.loop_counterexample` — on the loop: linear,
  strictly positive law, not productive, and a flow-conserving vector with the law's rows and
  finite total whose rule masses are not the visitation.
* `CountableSkeleton.UnreachedCirculationWitness.exit_counterexample` — on the loop with an
  exit: linear, productive, and the same failure at a law that is not strictly positive.

## Modeling decisions

* Rules are `Bool` (`false` is `s`, `true` is `R`); the loop's rules have one production each;
  on the loop with an exit every rule has two, so that the production type is the same at both
  rules (`s` gains a second terminal `a′`, which the law does not use).

## Scope

Two witnesses with two rules each.

## Tags

witness, countable skeleton, circulation, flow conservation, productive, strictly positive
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace UnreachedCirculationWitness

/-! ### The loop `s → a`, `R → ⟨R⟩` -/

/-- **The loop**: `s → a`, `R → ⟨R⟩`; one production at each rule. -/
abbrev loopSkeleton : CountableSkeleton Bool where
  Production _ := Unit
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult R _ := if R then Finsupp.single true 1 else 0

/-- **The law of the loop** (each rule has one production). -/
def loopLaw : loopSkeleton.ProperLaw where
  productionLaw _ := PMF.pure ()

/-- **The circulation** on the loop: one use of each production. -/
def loopFlow : ∀ R, loopSkeleton.Production R → ℝ≥0∞ := fun _ _ => 1

theorem loopLaw_rows (R : Bool) (p : Unit) : loopLaw.rows R p = 1 := by
  simp [loopLaw, ProperLaw.rows_apply]

/-- `R` is not productive on the loop. -/
theorem not_isProductive_loop : ¬ loopSkeleton.IsProductive true := by
  intro h
  generalize hR : true = R at h
  induction h with
  | step p _ ih =>
    subst hR
    exact ih true (by simp) rfl

theorem loop_ruleMass (R : Bool) : loopSkeleton.ruleMass loopFlow R = 1 := by
  simp [ruleMass_apply, loopFlow]

theorem loop_meanMatrix (T S : Bool) :
    loopSkeleton.meanMatrix loopLaw.rows T S = if T ∧ S then 1 else 0 := by
  rw [meanMatrix_apply, tsum_fintype, Fintype.sum_unique, loopLaw_rows]
  cases T <;> cases S <;> simp

/-- The tree-law visitation of `R` from `s` on the loop is `0`. -/
theorem loop_treeLawVisitation : loopSkeleton.treeLawVisitation loopLaw.rows false true = 0 := by
  rw [treeLawVisitation_apply, NonnegKernel.green_apply]
  refine ENNReal.tsum_eq_zero.2 fun n => ?_
  cases n with
  | zero => exact NonnegKernel.one_apply_of_ne (by decide)
  | succ n =>
    rw [pow_succ', NonnegKernel.mul_apply]
    exact ENNReal.tsum_eq_zero.2 fun j => by rw [loop_meanMatrix]; simp

/-- **On the loop a finite total does not force the tree-law visitation**: the skeleton is linear
and not productive, the law strictly positive, and the circulation conserves flow with root mass
`𝟙_s` and has the law's rows and a finite total, while its rule masses are not the tree-law
visitation from `s`. -/
theorem loop_counterexample :
    loopSkeleton.RefsBoundedBy 1 ∧ ¬ loopSkeleton.Productive ∧ IsPositiveLaw loopLaw ∧
      (∀ R p, loopFlow R p = loopSkeleton.ruleMass loopFlow R * loopLaw.rows R p) ∧
      loopSkeleton.ConservesFlow loopFlow (Pi.single false 1) ∧
      ∑' R, loopSkeleton.ruleMass loopFlow R ≠ ⊤ ∧
      loopSkeleton.ruleMass loopFlow ≠ loopSkeleton.treeLawVisitation loopLaw.rows false := by
  refine ⟨fun R p => ?_, fun h => not_isProductive_loop (h true), fun R p => ?_,
    fun R p => by rw [loop_ruleMass, loopLaw_rows, one_mul]; rfl, fun R => ?_, ?_, fun h => ?_⟩
  · cases R <;> simp [refCount]
  · have := loopLaw_rows R p
    rw [ProperLaw.rows_apply] at this
    rw [this]
    exact one_pos
  · rw [loop_ruleMass, countInflow, tsum_bool]
    cases R <;> simp [meanMatrix_apply, loopFlow]
  · simp [loop_ruleMass]
  · have := congrFun h true
    rw [loop_ruleMass, loop_treeLawVisitation] at this
    exact one_ne_zero this

/-! ### The loop with an exit `s → a`, `R → ⟨R⟩ | b` -/

/-- **The loop with an exit**: `s → a | a′`, `R → ⟨R⟩ | b`; at every rule production `true` is
the loop at `R` (`a′` at `s`, a terminal) and `false` the terminal. -/
abbrev exitSkeleton : CountableSkeleton Bool where
  Production _ := Bool
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult R b := if R ∧ b then Finsupp.single true 1 else 0

/-- **The law of the loop with an exit**: `a` at `s`, the loop always at `R` (the row `(1, 0)`
there). -/
def exitLaw : exitSkeleton.ProperLaw where
  productionLaw R := PMF.pure R

/-- **The circulation** on the loop with an exit: one use of `s → a` and one of `R → ⟨R⟩`. -/
def exitFlow : ∀ R, exitSkeleton.Production R → ℝ≥0∞ := fun R b => if b = R then 1 else 0

theorem exitLaw_rows (R b : Bool) : exitLaw.rows R b = if b = R then 1 else 0 := by
  simp [exitLaw, ProperLaw.rows_apply, PMF.pure_apply]

theorem exit_ruleMass (R : Bool) : exitSkeleton.ruleMass exitFlow R = 1 := by
  cases R <;> simp [ruleMass_apply, exitFlow]

/-- **The loop with an exit is productive.** -/
theorem exit_productive : exitSkeleton.Productive := fun R =>
  .step false fun S hS => absurd (by simp) hS

theorem exit_meanMatrix (T S : Bool) :
    exitSkeleton.meanMatrix exitLaw.rows T S = if T ∧ S then 1 else 0 := by
  rw [meanMatrix_apply, tsum_bool, exitLaw_rows, exitLaw_rows]
  cases T <;> cases S <;> simp

/-- The tree-law visitation of `R` from `s` under the law of the loop with an exit is `0`. -/
theorem exit_treeLawVisitation : exitSkeleton.treeLawVisitation exitLaw.rows false true = 0 := by
  rw [treeLawVisitation_apply, NonnegKernel.green_apply]
  refine ENNReal.tsum_eq_zero.2 fun n => ?_
  cases n with
  | zero => exact NonnegKernel.one_apply_of_ne (by decide)
  | succ n =>
    rw [pow_succ', NonnegKernel.mul_apply]
    exact ENNReal.tsum_eq_zero.2 fun j => by rw [exit_meanMatrix]; simp

/-- **On the loop with an exit a finite total does not force the tree-law visitation at a law that
is not strictly positive**: the skeleton is linear and productive, and the circulation conserves
flow with root mass `𝟙_s` and has the law's rows and a finite total, while its rule masses are not
the tree-law visitation from `s`. -/
theorem exit_counterexample :
    exitSkeleton.RefsBoundedBy 1 ∧ exitSkeleton.Productive ∧ ¬ IsPositiveLaw exitLaw ∧
      (∀ R p, exitFlow R p = exitSkeleton.ruleMass exitFlow R * exitLaw.rows R p) ∧
      exitSkeleton.ConservesFlow exitFlow (Pi.single false 1) ∧
      ∑' R, exitSkeleton.ruleMass exitFlow R ≠ ⊤ ∧
      exitSkeleton.ruleMass exitFlow ≠ exitSkeleton.treeLawVisitation exitLaw.rows false := by
  refine ⟨fun R p => ?_, exit_productive, fun h => ?_, fun R p => ?_, fun R => ?_, ?_, fun h => ?_⟩
  · cases R <;> cases p <;> simp [refCount]
  · have := h true false
    have h0 := exitLaw_rows true false
    rw [ProperLaw.rows_apply] at h0
    rw [h0] at this
    simp at this
  · rw [exit_ruleMass, one_mul, exitLaw_rows]
    rfl
  · rw [exit_ruleMass, countInflow, tsum_bool]
    cases R <;> simp [meanMatrix_apply, exitFlow]
  · simp [exit_ruleMass]
  · have := congrFun h true
    rw [exit_ruleMass, exit_treeLawVisitation] at this
    exact one_ne_zero this

end UnreachedCirculationWitness

end CountableSkeleton

end PricedGrammars
