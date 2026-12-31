/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.PricingOutput
public import PricedGrammars.Witness.BottleneckWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedLfp

/-!
# The loop with an exit near the wall

The loop with an exit `A → a | ⟨A⟩` (`BottleneckWitness.loopExit`), at the unit charge and the
shares `(ε, 2 − ε)` on the exit and the stay, `0 < ε < 2`, has the solved charge

`Γ̄(A) = √(2/ε)`,

and the pricing output gives the exit the probability `√(ε/2)`. At `ε = 2^{−L}` the solved charge
is `√(2^{L+1})` and the exit's probability `1/√(2^{L+1})`: as the share of the exit goes to `0`
the solved charge grows without bound, and the exit's probability is `√(ε/2)`.

## Main definitions

* `LoopExitWallWitness.shares` — the shares `(ε, 2 − ε)` on the exit and the stay.

## Main results

* `LoopExitWallWitness.chargedLfp_eq` — for `0 < ε < 2`, the least fixed point at the unit
  charge and `shares ε` is `√(2/ε)`.
* `LoopExitWallWitness.pricingOutput_exit` — the exit's output probability is `√(ε/2)`.
* `LoopExitWallWitness.chargedLfp_two_pow` — at `ε = 2^{−L}` the solved charge is
  `√(2^{L+1})`.
* `LoopExitWallWitness.pricingOutput_exit_two_pow` — at `ε = 2^{−L}` the exit's output
  probability is `1/√(2^{L+1})`.

## Modeling decisions

* The skeleton is `BottleneckWitness.loopExit`: one rule, productions `Bool`, `true` the exit
  (no reference) and `false` the stay (one reference to the rule).
* The charge is the unit charge; the closed form follows from `ε·Γ̄² = 2`, the fixed-point
  equation `Γ̄·(ε + (2 − ε)/(1 + Γ̄)) = 2` cleared of denominators.

## Scope

One witness, on one skeleton at the unit charge. The share `ε` ranges over `(0, 2)`; the values
at the shares of the form `2^{−L}` are the instances at those shares. The module states no rate of
an iteration and no complexity bound.

## Tags

solved charge, loop, wall, witness
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace PricedGrammars

namespace LoopExitWallWitness

open Skeleton BottleneckWitness

/-- **The shares near the wall** on the loop with an exit: `ε` on the exit, `2 − ε` on the stay. -/
def shares (ε : ℝ) : loopExit.ProdFun := fun _ p => if (show Bool from p) then ε else 2 - ε

/-- The shares `(ε, 2 − ε)` form a share vector on the loop with an exit for `0 < ε < 2`. -/
theorem shares_isShareVector {ε : ℝ} (h0 : 0 < ε) (h2 : ε < 2) :
    loopExit.IsShareVector (shares ε) := by
  refine ⟨fun _ p => ?_, fun R => ?_⟩
  · cases p
    · simp [shares]; linarith
    · simpa [shares] using h0
  · rw [show (∑ p : loopExit.Production R, shares ε R p)
      = shares ε R true + shares ε R false from Fintype.sum_bool _]
    simp only [shares, Skeleton.n, if_true, Bool.false_eq_true, if_false]
    rw [show Fintype.card (loopExit.Production R) = 2 from Fintype.card_bool]
    push_cast
    ring

/-- On the loop with an exit at the unit charge, the exit has charge `1` and the stay `1 + x`, `x`
the value at the rule. -/
theorem prodCharge_loopExit (x : Unit → ℝ) (b : Bool) :
    loopExit.prodCharge loopExit.unitCharge x (R := ()) b = 1 + (if b then 0 else x ()) := by
  cases b <;> simp [prodCharge, loopExit, unitCharge]

/-- **The closed form is the fixed point**: `√(2/ε)` is a nonnegative fixed point of the
charged operator at the unit charge and the shares `(ε, 2 − ε)`. -/
theorem isNonnegFixedPoint_sqrt {ε : ℝ} (h0 : 0 < ε) (h2 : ε < 2) :
    loopExit.IsNonnegFixedPoint loopExit.unitCharge (shares ε) (fun _ => √(2 / ε)) := by
  have hn : loopExit.n () = 2 := Fintype.card_bool
  refine ⟨fun _ => Real.sqrt_nonneg _, fun R => ?_⟩
  obtain rfl : R = () := rfl
  rw [chargedPhiAtShares, hn]
  change ((2 : ℕ) : ℝ) / ∑ p : Bool, shares ε () p *
    (loopExit.prodCharge loopExit.unitCharge (fun _ => √(2 / ε)) (R := ()) p)⁻¹ = √(2 / ε)
  rw [Fintype.sum_bool, prodCharge_loopExit, prodCharge_loopExit]
  have hs : √(2 / ε) ^ 2 = 2 / ε := Real.sq_sqrt (by positivity)
  have hs0 : 0 < √(2 / ε) := Real.sqrt_pos.2 (by positivity)
  have hεs : ε * √(2 / ε) ^ 2 = 2 := by rw [hs]; field_simp
  simp only [shares, if_true, if_false, Bool.false_eq_true, add_zero]
  have hpos : 0 < ε + (2 - ε) / (1 + √(2 / ε)) := by
    have : 0 < 2 - ε := by linarith
    positivity
  rw [inv_one, mul_one, ← div_eq_mul_inv, div_eq_iff hpos.ne']
  field_simp
  push_cast
  nlinarith [hεs]

/-- **The solved charge near the wall is `√(2/ε)`** for `0 < ε < 2`, on the loop with an exit at the
unit charge and `shares ε`. -/
theorem chargedLfp_eq {ε : ℝ} (h0 : 0 < ε) (h2 : ε < 2) :
    loopExit.chargedLfp loopExit.unitCharge (shares ε) () = √(2 / ε) := by
  exact congrFun (ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint (fun _ _ => one_pos)
    (shares_isShareVector h0 h2).1 (isNonnegFixedPoint_sqrt h0 h2)) ()

/-- **The exit's output probability is `√(ε/2)`** for `0 < ε < 2`. -/
theorem pricingOutput_exit {ε : ℝ} (h0 : 0 < ε) (h2 : ε < 2) :
    loopExit.pricingOutput loopExit.unitCharge (shares ε)
        (loopExit.chargedLfp loopExit.unitCharge (shares ε)) ()
        (show loopExit.Production () from true) = √(ε / 2) := by
  rw [pricingOutput_apply, prodCharge_loopExit, chargedLfp_eq h0 h2,
    show loopExit.n () = 2 from Fintype.card_bool]
  simp only [shares, if_true, add_zero]
  rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_div' _ h0.le]
  have h2s : 0 < √(2 : ℝ) := by positivity
  have hes : 0 < √ε := Real.sqrt_pos.2 h0
  have hε : √ε ^ 2 = ε := Real.sq_sqrt h0.le
  have h22 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp
  push_cast
  nlinarith [hε, h22]

/-- **At the share `2^{−L}` on the exit the solved charge is `√(2^{L+1})`.** Here the grammar is the
loop with an exit, at the unit charge and `shares ε` with `ε = 2^{−L}`. -/
theorem chargedLfp_two_pow (L : ℕ) :
    loopExit.chargedLfp loopExit.unitCharge (shares ((2 : ℝ) ^ L)⁻¹) ()
      = √((2 : ℝ) ^ (L + 1)) := by
  have h0 : 0 < ((2 : ℝ) ^ L)⁻¹ := by positivity
  have h2 : ((2 : ℝ) ^ L)⁻¹ < 2 :=
    (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))).trans_lt (by norm_num)
  rw [chargedLfp_eq h0 h2, div_inv_eq_mul, pow_succ, mul_comm]

/-- **At the share `2^{−L}` on the exit the exit's output probability is `1/√(2^{L+1})`.** Here the
grammar is the loop with an exit, at the unit charge and `shares ε` with `ε = 2^{−L}`. -/
theorem pricingOutput_exit_two_pow (L : ℕ) :
    loopExit.pricingOutput loopExit.unitCharge (shares ((2 : ℝ) ^ L)⁻¹)
        (loopExit.chargedLfp loopExit.unitCharge (shares ((2 : ℝ) ^ L)⁻¹)) ()
        (show loopExit.Production () from true) = 1 / √((2 : ℝ) ^ (L + 1)) := by
  have h0 : 0 < ((2 : ℝ) ^ L)⁻¹ := by positivity
  have h2 : ((2 : ℝ) ^ L)⁻¹ < 2 :=
    (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))).trans_lt (by norm_num)
  rw [pricingOutput_exit h0 h2, one_div, ← Real.sqrt_inv, pow_succ, mul_inv, div_eq_mul_inv]

end LoopExitWallWitness

end PricedGrammars
