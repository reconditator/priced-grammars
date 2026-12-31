/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Classical.NonnegMatrix.RealRadius
public import PricedGrammars.Pricing.PricingOutput
public import PricedGrammars.Solver.SolverCalculus
import PricedGrammars.Witness.HubWitness

/-!
# A one-rule skeleton where the tangent step abstains at the start state

The Newton–policy step is defined through the inverse of `1 − D_x`, and the monotone theory of
that step needs the tangent map at `x` to be subcritical. This file exhibits a one-rule admissible
skeleton where subcriticality fails at the very state a from-below run starts from, the zero
state: one rule with two productions, the first rewriting to three copies of the rule and the
second terminal, at the unit charge and equal shares. There `Φ(0) = 1`, the tangent map is the
`1 × 1` matrix `3/2`, so its radius is `3/2 ≥ 1`, and the step returns `−2`, which is not a
supersolution — it is not even nonnegative. So the subcriticality hypothesis of the step is a
genuine side condition and not a stipulation.

## Main results

* `AbstentionWitness.abstention` — the skeleton.
* `AbstentionWitness.abstention_isAdmissibleGrammar` — it is admissible at its single rule and the
  unit charge.
* `AbstentionWitness.chargedPhiAtShares_abstention_zero`,
  `AbstentionWitness.tangentMap_abstention_zero`, `AbstentionWitness.tangentConst_abstention_zero` —
  `Φ(0) = 1`, `D_0 = 3/2`, `k_0 = 1`.
* `AbstentionWitness.realRadius_tangentMap_abstention_zero` and
  `AbstentionWitness.one_le_realRadius_tangentMap_abstention_zero` — the radius is `3/2`, so it
  is at least `1`.
* `AbstentionWitness.newtonStep_abstention_zero` — the step is `−2`.
* `AbstentionWitness.not_isSupersolution_newtonStep_abstention_zero` — hence not a supersolution.

## Modeling decisions

* **The rule type is `Unit`** and the productions are `Fin 2`; the reference multiplicity of
  the first production is `3`, which is what makes the tangent map exceed `1` at the origin.
* **The charge is the unit charge and the shares are equal**, so the skeleton is admissible and the
  shares are a share vector with no further choice to make.
* **"Undefined" is read as failure of the conclusion.** The matrix `1 − D_0` is invertible here,
  so Mathlib's inverse returns a genuine value; the point is that the value it returns is
  negative, hence not a supersolution, and the monotone theory does not start.
* **The radius is read on the `1 × 1` matrix** by the one-rule identification of the real
  spectral radius with the single entry.

## Scope

This module is a witness: a hand-built admissible grammar showing that
`PricedGrammars.Skeleton.isSupersolution_newtonStep` fails without its hypothesis
that the tangent map at the state has radius below one; nothing here is a result about every
admissible grammar.

This is one skeleton and one state. Nothing here says how large the set of states with
`ρ(D_x) ≥ 1` is, how many iterations of the from-below run are needed before the radius drops
below `1`, or that the failure persists at any other charge or share vector.

## Tags

witness, abstention, tangent map, spectral radius, Newton step
-/

@[expose] public section

open scoped BigOperators Matrix

namespace PricedGrammars

namespace AbstentionWitness

open Skeleton

/-- **The abstention skeleton**: one rule with two productions, the first rewriting to three
copies of the rule and the second terminal. -/
@[reducible] def abstention : Skeleton Unit where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ p _ := if (p : ℕ) = 0 then 3 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **The abstention skeleton is productive**: its second production references nothing. -/
theorem abstention_productive : abstention.Productive := fun _ =>
  IsProductive.step (1 : Fin 2) fun _ hS => absurd (by simp) hS

/-- **The abstention skeleton is preconditioned** at its single rule. -/
theorem abstention_isPreconditioned : abstention.IsPreconditioned () :=
  fun _ => CountFlow.UsedReaches.refl

/-- **The abstention skeleton is an admissible grammar** at its single rule and the unit charge. -/
theorem abstention_isAdmissibleGrammar :
    abstention.IsAdmissibleGrammar () abstention.unitCharge where
  preconditioned := abstention_isPreconditioned
  productive := abstention_productive
  activeCharge := fun _ _ _ => one_pos

/-- Every production of the abstention skeleton has production charge `1` at the unit charge and the
zero state. -/
theorem abstention_prodCharge (R : Unit) (p : abstention.Production R) :
    abstention.prodCharge abstention.unitCharge 0 p = 1 := by
  simp [prodCharge, unitCharge]

/-- **The operator at the zero state is `1`**, on the abstention skeleton at the unit charge and
equal shares. -/
theorem chargedPhiAtShares_abstention_zero (R : Unit) :
    abstention.chargedPhiAtShares abstention.unitCharge abstention.equalShares 0 R = 1 := by
  have hn : abstention.n R = 2 := HubWitness.hub_n 1 R
  rw [chargedPhiAtShares_apply, hn]
  simp [abstention_prodCharge, equalShares, unitCharge]

/-- **The tangent map at the zero state is the `1 × 1` matrix `3/2`**, on the abstention skeleton at
the unit charge and equal shares. -/
theorem tangentMap_abstention_zero (R S : Unit) :
    abstention.tangentMap abstention.unitCharge abstention.equalShares 0 R S = 3 / 2 := by
  have hn : abstention.n R = 2 := HubWitness.hub_n 1 R
  rw [tangentMap_apply, chargedPhiAtShares_abstention_zero, hn]
  simp [abstention_prodCharge, equalShares, unitCharge]
  norm_num

/-- **The tangent constant at the zero state is `1`**, on the abstention skeleton at the unit charge
and equal shares. -/
theorem tangentConst_abstention_zero (R : Unit) :
    abstention.tangentConst abstention.unitCharge abstention.equalShares 0 R = 1 := by
  have hn : abstention.n R = 2 := HubWitness.hub_n 1 R
  rw [tangentConst_apply, chargedPhiAtShares_abstention_zero, hn]
  simp [abstention_prodCharge, equalShares, unitCharge]

/-- **The real spectral radius of the tangent map at the zero state is `3/2`**, on the abstention
skeleton at the unit charge and equal shares. -/
theorem realRadius_tangentMap_abstention_zero :
    Matrix.realRadius (abstention.tangentMap abstention.unitCharge abstention.equalShares 0)
      = 3 / 2 := by
  rw [Matrix.realRadius_unit (by rw [tangentMap_abstention_zero]; norm_num),
    tangentMap_abstention_zero]

/-- **The tangent map at the zero state is not subcritical**, on the abstention skeleton at the unit
charge and equal shares. -/
theorem one_le_realRadius_tangentMap_abstention_zero :
    1 ≤ Matrix.realRadius (abstention.tangentMap abstention.unitCharge abstention.equalShares 0)
        := by
  rw [realRadius_tangentMap_abstention_zero]
  norm_num

/-- `1 − D_0` is invertible on the abstention skeleton at the unit charge and equal shares. -/
theorem isUnit_det_one_sub_tangentMap_abstention_zero :
    IsUnit (1 - abstention.tangentMap abstention.unitCharge abstention.equalShares 0).det := by
  rw [Matrix.det_unique, Matrix.sub_apply, Matrix.one_apply_eq, tangentMap_abstention_zero]
  rw [isUnit_iff_ne_zero]
  norm_num

/-- **The tangent step at the zero state returns `−2`**, on the abstention skeleton at the unit
charge and equal shares. -/
theorem newtonStep_abstention_zero (R : Unit) :
    abstention.newtonStep abstention.unitCharge abstention.equalShares 0 R = -2 := by
  have h := congrFun
    (abstention.newtonStep_eq_tangentAffine isUnit_det_one_sub_tangentMap_abstention_zero) R
  rw [tangentAffine_eq] at h
  simp only [Pi.add_apply] at h
  rw [tangentConst_abstention_zero] at h
  have hmv : (abstention.tangentMap abstention.unitCharge abstention.equalShares 0).mulVec
      (abstention.newtonStep abstention.unitCharge abstention.equalShares 0) R
      = 3 / 2 * abstention.newtonStep abstention.unitCharge abstention.equalShares 0 R := by
    simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Finset.sum_singleton,
      tangentMap_abstention_zero]
  rw [hmv] at h
  linarith

/-- **The tangent step at the zero state is not a supersolution**, on the abstention skeleton at the
unit charge and equal shares: it is negative. -/
theorem not_isSupersolution_newtonStep_abstention_zero :
    ¬ abstention.IsSupersolution abstention.unitCharge abstention.equalShares
      (abstention.newtonStep abstention.unitCharge abstention.equalShares 0) := by
  intro h
  have := h.1 ()
  rw [newtonStep_abstention_zero] at this
  norm_num at this

end AbstentionWitness

end PricedGrammars
