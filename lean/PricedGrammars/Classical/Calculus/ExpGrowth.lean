/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Asymptotics.ExpGrowth

/-!
# Exponential growth rates of sequences under exponential bounds

A sequence in `[0, ∞]` eventually below a finite constant times `exp(a·n)` has upper exponential
growth rate at most `a`, a constant factor in `(0, ∞)` leaves the rate unchanged, and the
extended-real exponential of a real rate read at a natural index is the real exponential.

## Main results

* `ExpGrowth.expGrowthSup_le_of_le_const_mul_exp` — eventual `u n ≤ C·exp(a n)`, `C ≠ ⊤`,
  gives `expGrowthSup u ≤ a`.
* `ExpGrowth.exp_coe_mul_natCast` — `exp(b·n)` in `EReal` is `ENNReal.ofReal (exp (b n))`.
* `ExpGrowth.expGrowthSup_const_mul` — for `c ≠ 0` and `c ≠ ⊤`,
  `expGrowthSup (c·u) = expGrowthSup u`.

## Modeling decisions

* Rates are `EReal`, sequences `[0, ∞]`-valued, as in Mathlib's `ExpGrowth`.

## Scope

* Only upper rates are treated.

## Tags

exponential growth rate, exponential bound
-/

@[expose] public section

namespace ExpGrowth

open ExpGrowth Filter in
open scoped ENNReal in
/-- A sequence eventually under a finite constant times an exponential has growth rate at most
the exponent. -/
theorem expGrowthSup_le_of_le_const_mul_exp {u : ℕ → ENNReal} {C : ENNReal} {a : EReal} (hC : C ≠ ⊤)
    (h : ∀ᶠ (n : ℕ) in Filter.atTop, u n ≤ C * (a * (↑n : EReal)).exp) : ExpGrowth.expGrowthSup u ≤
    a :=
  (expGrowthSup_le_of_eventually_le hC h).trans_eq expGrowthSup_exp

open ExpGrowth Filter in
open scoped ENNReal in
/-- **The exponential of a real rate read at a natural index**, in the real form. -/
theorem exp_coe_mul_natCast (b : ℝ) (n : ℕ) : ((↑b : EReal) * (↑n : EReal)).exp = ENNReal.ofReal
    (Real.exp (b * (↑n : ℝ))) := by
  rw [← EReal.coe_natCast, ← EReal.coe_mul, EReal.exp_coe]

end ExpGrowth

namespace ExpGrowth

open Filter Topology in
open scoped ENNReal in
/-- **A constant factor does not change the exponential growth rate**: for `0 < c < ∞`, the
sequences `c·u_n` and `u_n` grow at the same rate. -/
theorem expGrowthSup_const_mul {u : ℕ → ENNReal} {c : ENNReal} (h0 : c ≠ (0 : ENNReal))
    (htop : c ≠ ⊤) : (ExpGrowth.expGrowthSup fun n ↦ c * u n) = ExpGrowth.expGrowthSup u :=
  le_antisymm
    (ExpGrowth.expGrowthSup_le_of_eventually_le htop (Eventually.of_forall fun _ => le_rfl))
    (ExpGrowth.expGrowthSup_of_eventually_ge h0 (Eventually.of_forall fun _ => le_rfl))

end ExpGrowth
