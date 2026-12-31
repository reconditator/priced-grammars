/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Rates
public import PricedGrammars.Classical.NonnegKernel.TabooSeries
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.NonnegKernel.GlobalRate
import PricedGrammars.Classical.NonnegKernel.RClassification

/-!
# The first-return mass at one and the convergence norm

For a nonnegative kernel `K` on any index type and an index `o`, the first-return generating
function `F_oo(z) = Σ_n f_n z^n` (`f_0 = 0`, `f_n` the mass of the paths returning to `o` for the
first time at step `n`) satisfies `F_oo(1) ≤ 1` exactly when the convergence norm of `K` at `o`
(`limsup ((K^n) o o)^{1/n}`) is at most one.

## Main results

* `NonnegKernel.evalENNReal_firstReturnSeries_le_mul` — for `z ≤ 1`, `F_oo(z) ≤ z·F_oo(1)`.
* `NonnegKernel.evalENNReal_firstReturnSeries_one_le_one_iff` — `F_oo(1) ≤ 1` iff the convergence
  norm at `o` is at most one; no hypothesis on `K`.
* `NonnegKernel.convergenceNorm_eq_apply_of_subsingleton` — on an index type with at most one
  element the convergence norm is the entry.

## Modeling decisions

* Entries and series are in `[0, ∞]`; the kernel may have infinite entries and infinite rows.
* The proof reads the renewal identity `P_oo(z) = Σ_k F_oo(z)^k` and the radius of `P_oo`, the
  inverse of the convergence norm.

## Scope

* Only the threshold one is treated; the scaled form `F_oo(z) ≤ 1` at other `z` is
  `NonnegKernel.evalENNReal_firstReturnSeries_le_one` at `z` the inverse convergence norm.

## Tags

nonnegative kernel, first return, renewal, convergence norm
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace NonnegKernel

variable {ι : Type*}

/-- **The first-return function up to one is at most linear**: for `z ≤ 1`, `F_oo(z) ≤ z·F_oo(1)`,
since the series has no constant term. -/
theorem evalENNReal_firstReturnSeries_le_mul (K : NonnegKernel ι) (o : ι) {z : ℝ≥0∞}
    (hz : z ≤ 1) :
    (firstReturnSeries K o).evalENNReal z ≤ z * (firstReturnSeries K o).evalENNReal 1 := by
  rw [PowerSeries.evalENNReal_apply, PowerSeries.evalENNReal_apply, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [firstReturnSeries, coeff_zero_firstPassageSeries, zero_mul, zero_mul, mul_zero]
  · rw [one_pow, mul_one, mul_comm z]
    exact mul_le_mul' le_rfl (pow_le_of_le_one zero_le hz hn.ne')

/-- **The first-return mass at one is at most one iff the convergence norm is**: `F_oo(1) ≤ 1` iff
`limsup ((K^n) o o)^{1/n} ≤ 1`; no hypothesis on the kernel. -/
theorem evalENNReal_firstReturnSeries_one_le_one_iff (K : NonnegKernel ι) (o : ι) :
    (firstReturnSeries K o).evalENNReal 1 ≤ 1 ↔ convergenceNorm K o ≤ 1 := by
  constructor
  · intro h
    rw [← ENNReal.one_le_inv, ← radiusENNReal_transitionSeries]
    refine le_of_forall_lt fun z hz => ?_
    obtain ⟨w, hzw, hw⟩ := exists_between hz
    by_contra hle
    push Not at hle
    have htop := PowerSeries.evalENNReal_eq_top_of_radiusENNReal_lt (hle.trans_lt hzw)
    have hF : (firstReturnSeries K o).evalENNReal w < 1 :=
      lt_of_le_of_lt (evalENNReal_firstReturnSeries_le_mul K o hw.le)
        (lt_of_le_of_lt (mul_le_of_le_one_right' h) hw)
    rw [evalENNReal_transitionSeries_self, ENNReal.tsum_geometric] at htop
    exact (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hF).ne') htop
  · intro h
    calc (firstReturnSeries K o).evalENNReal 1
        ≤ (firstReturnSeries K o).evalENNReal (convergenceNorm K o)⁻¹ :=
          PowerSeries.evalENNReal_mono_right _ (ENNReal.one_le_inv.2 h)
      _ ≤ 1 := evalENNReal_firstReturnSeries_le_one K o

/-- **On one index the convergence norm is the entry**: on an index type with at most one element,
`limsup ((K^n) i i)^{1/n} = K i i`. -/
theorem convergenceNorm_eq_apply_of_subsingleton [Subsingleton ι] (K : NonnegKernel ι) (i : ι) :
    convergenceNorm K i = K i i := by
  have hpow : ∀ n : ℕ, (K ^ (n + 1)) i i = K i i ^ (n + 1) := by
    intro n
    induction n with
    | zero => rw [zero_add, pow_one, pow_one]
    | succ n ih =>
      rw [pow_succ, mul_apply, tsum_eq_single i fun j hj => absurd (Subsingleton.elim j i) hj, ih,
        pow_succ (K i i) (n + 1)]
  rw [convergenceNorm]
  refine (Filter.limsup_congr (v := fun _ => K i i)
    (Filter.eventually_atTop.2 ⟨1, fun n hn => ?_⟩)).trans (Filter.limsup_const _)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [hpow, one_div]
  exact ENNReal.pow_rpow_inv_natCast (Nat.succ_ne_zero m) _

end NonnegKernel
