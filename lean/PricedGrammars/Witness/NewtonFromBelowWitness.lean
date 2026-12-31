/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Solver.NewtonFromBelow
public import PricedGrammars.Witness.PathRuleSpreadWitness
import PricedGrammars.Classical.NonnegMatrix.BlockPowerSeries
import PricedGrammars.Classical.NonnegMatrix.NeumannInverse

/-!
# Witness: above share scale one the step from below can be negative

At share scale at most one Newton's step from below takes every nonnegative state to a subsolution,
at a positive charge and positive shares where the pricing equation has a nonnegative solution
(`Skeleton.isSubsolution_newtonStepBelow_and_le_of_shareScale_le_one`). Above share scale one a
state must be tested first. On `A → ⟨A⟩ | ε` at the unit charge and shares `4` at both productions,
whose share scale is `4`, the reciprocal tangent map at the state `9` is `81/50 > 1`, and the step
from there is negative, so it is no subsolution.

## Main results

* `NewtonFromBelowWitness.one_lt_realRadius` — `ρ(K_x) > 1` at the state `9`.
* `NewtonFromBelowWitness.newtonStepBelow_neg` — the step from the state `9` is negative.

## Modeling decisions

* The grammar is `PathRuleSpreadWitness.stayRule 1`; its production `true` references `A` once and
  `false` stops.

## Scope

* One state of one grammar. For share scales above one but near it nothing is said.

## Tags

witness, Newton step, share scale, reciprocal pricing map
-/

@[expose] public section

noncomputable section

open Matrix

namespace PricedGrammars

namespace NewtonFromBelowWitness

open Skeleton PathRuleSpreadWitness

/-- The unit charge on `A → ⟨A⟩ | ε`. -/
abbrev charge : (stayRule 1).ProdFun := fun _ _ => 1

/-- The shares: `4` at both productions of `A → ⟨A⟩ | ε`. -/
abbrev shares : (stayRule 1).ProdFun := fun _ _ => 4

/-- The state `9`. -/
abbrev state : Unit → ℝ := fun _ => 9

theorem prodCharge_state (p : Bool) :
    (stayRule 1).prodCharge (R := ()) charge state p = if p then 10 else 1 := by
  rw [prodCharge]
  cases p <;> norm_num

theorem reciprocalTangentMap_state (R S : Unit) :
    reciprocalTangentMap charge shares state R S = 81 / 50 := by
  rw [reciprocalTangentMap, Matrix.of_apply]
  change ((Fintype.card Bool : ℕ) : ℝ)⁻¹ * ∑ p : Bool, _ = _
  rw [Fintype.sum_bool, prodCharge_state, prodCharge_state]
  norm_num

theorem reciprocalTangentConst_state (R : Unit) :
    reciprocalTangentConst charge shares state R = 101 / 50 := by
  rw [reciprocalTangentConst]
  change ((Fintype.card Bool : ℕ) : ℝ)⁻¹ * ∑ p : Bool, _ = _
  rw [Fintype.sum_bool, prodCharge_state, prodCharge_state]
  norm_num

/-- **The reciprocal tangent map is supercritical** at the state `9` of `A → ⟨A⟩ | ε` at the unit
charge and shares `4` at both productions. -/
theorem one_lt_realRadius : 1 < (reciprocalTangentMap charge shares state).realRadius := by
  have hK : ∀ i j, 0 ≤ reciprocalTangentMap charge shares state i j := fun i j => by
    rw [reciprocalTangentMap_state]; norm_num
  have h := Matrix.componentRadius_le_realRadius hK {()}
  rw [Matrix.componentRadius_singleton hK, reciprocalTangentMap_state] at h
  exact lt_of_lt_of_le (by norm_num) h

/-- **The step from the state `9` is negative** on `A → ⟨A⟩ | ε`, at the unit charge and shares `4`
at both productions. -/
theorem newtonStepBelow_neg : newtonStepBelow charge shares state () < 0 := by
  have hdet : IsUnit (1 - reciprocalTangentMap charge shares state).det := by
    rw [Matrix.det_unique, Matrix.sub_apply, Matrix.one_apply_eq, reciprocalTangentMap_state]
    norm_num
  have h := congrFun (Matrix.inv_one_sub_mulVec_eq_add hdet
    (reciprocalTangentConst charge shares state)) ()
  obtain ⟨v, hv⟩ : ∃ v : Unit → ℝ, v = (1 - reciprocalTangentMap charge shares state)⁻¹ *ᵥ
    reciprocalTangentConst charge shares state := ⟨_, rfl⟩
  rw [← hv, Pi.add_apply, Matrix.mulVec, dotProduct, Fintype.sum_unique,
    reciprocalTangentMap_state, reciprocalTangentConst_state] at h
  change v () = 101 / 50 + 81 / 50 * v () at h
  rw [newtonStepBelow, ← hv]
  exact inv_lt_zero.2 (by linarith)

end NewtonFromBelowWitness

end PricedGrammars

end
