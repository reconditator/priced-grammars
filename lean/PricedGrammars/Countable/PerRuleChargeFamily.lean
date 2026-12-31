/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Riesz
public import PricedGrammars.Countable.Law
import PricedGrammars.Countable.FamilyOfALaw

/-!
# A subinvariant vector is a point of the law's family at a per-rule charge

Let `Q` be a proper law and `y` a vector finite and positive at every rule. Then `M_Q y ≤ y` exactly
when some nonnegative function `κ` of the rule solves `κ + M_Q y = y`: with `κ(R)` in place of the
charge of every production of `R`, `y` solves the expected-charge equation of `Q`. The family of `Q`
at that charge and at `y` has share scale one at every rule, and where `κ(R) = 0` every terminal
production of `R` has share zero there.

## Main results

* `CountableSkeleton.isExcessive_iff_exists_perRuleCharge` — the equivalence.
* `CountableSkeleton.shareScale_lawFamily_perRuleCharge_eq_one` — the share scale one.
* `CountableSkeleton.lawFamily_perRuleCharge_eq_zero` — the share zero.

## Modeling decisions

* `κ` has values in `[0, ∞)` and is read as the charge `fun R _ => κ R`. It may vanish, so it is
  not a positive charge.

## Scope

* The existence of a subinvariant vector is not treated here.
-/

@[expose] public section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- The charge per node of a proper law at a charge that depends on the rule alone. -/
theorem chargePerNode_perRule (Q : G.ProperLaw) (κ : V → ℝ≥0) :
    G.chargePerNode (fun R _ => κ R) Q.rows = fun R => (κ R : ℝ≥0∞) := by
  funext R
  rw [chargePerNode_apply, ENNReal.tsum_mul_right, Q.tsum_rows, one_mul]

/-- **A subinvariant vector solves the expected-charge equation at a per-rule charge**, and
conversely: for a law `Q` and `y` finite at every rule, `M_Q y ≤ y` iff `κ + M_Q y = y` for some
nonnegative `κ` of the rule. -/
theorem isExcessive_iff_exists_perRuleCharge (Q : G.ProperLaw) {y : V → ℝ≥0∞}
    (htop : ∀ R, y R ≠ ⊤) :
    (G.meanMatrix Q.rows).IsExcessive y ↔
      ∃ κ : V → ℝ≥0, G.chargePerNode (fun R _ => κ R) Q.rows + G.meanMatrix Q.rows • y = y := by
  refine ⟨fun h => ⟨fun R => (y R - (G.meanMatrix Q.rows • y) R).toNNReal, funext fun R => ?_⟩,
    fun ⟨κ, h⟩ R => ?_⟩
  · rw [chargePerNode_perRule, Pi.add_apply,
      ENNReal.coe_toNNReal (ENNReal.sub_ne_top (htop R)), tsub_add_cancel_of_le (h R)]
  · exact le_add_self.trans_eq (congrFun h R)

/-- **The family of a law `Q` has share scale one** at the charge `κ(R)` and at `y`, for `y` finite
and positive at every rule with `κ + M_Q y = y`. -/
theorem shareScale_lawFamily_perRuleCharge_eq_one (Q : G.ProperLaw) {y : V → ℝ≥0∞}
    (hpos : ∀ R, 0 < y R) (htop : ∀ R, y R ≠ ⊤) {κ : V → ℝ≥0}
    (h : G.chargePerNode (fun R _ => κ R) Q.rows + G.meanMatrix Q.rows • y = y) (R : V) :
    G.shareScale (G.lawFamily (fun R _ => κ R) Q y) R = 1 := by
  rw [shareScale_lawFamily, h, ENNReal.div_self (hpos R).ne' (htop R)]

/-- **Where the per-rule charge vanishes a terminal production has share zero** in the family of a
law `Q` at that charge, at every vector `y`. -/
theorem lawFamily_perRuleCharge_eq_zero (Q : G.ProperLaw) (y : V → ℝ≥0∞) {κ : V → ℝ≥0} {R : V}
    (h0 : κ R = 0) {p : G.Production R} (hp : G.IsTerminal p) :
    G.lawFamily (fun R _ => κ R) Q y R p = 0 := by
  rw [lawFamily_apply, prodCharge, show G.mult R p = 0 from hp]
  simp [h0]

end CountableSkeleton

end PricedGrammars
