/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.GlobalRate
public import PricedGrammars.Classical.NonnegKernel.RClassification
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegKernel.GlobalRateIrreducible
import PricedGrammars.Classical.NonnegKernel.LastVisitFactorization

/-!
# Row sums of the powers: finiteness along an irreducible kernel, infinite rates, growth rate one

For a nonnegative kernel `K` on an arbitrary type `ι` (`NonnegKernel`, entries in `[0, ∞]`), the
row sums of the powers `(K ^ n • 1) i` are finite at every state of an irreducible kernel as soon as
they are finite at one state. At an infinite convergence norm the kernel is R-transient at the
state (the transition series at radius `0` is its constant term `1`); at an infinite row growth
rate the row-sum series at radius `0` is `1`, so the rate is attained. Two growth-rate bounds for
sequences in `[0, ∞]` close the module: terms at most `1` give a growth rate at most `1`, and terms
at least an inverse square give a growth rate at least `1`.

## Main results

* `NonnegKernel.IsIrreducible.pow_smul_one_ne_top` — irreducible `K`, finite row sums of the
  powers at one state: finite at every state.
* `NonnegKernel.isRTransient_of_convergenceNorm_eq_top` — any kernel, infinite convergence norm
  at `o`: R-transient at `o`.
* `NonnegKernel.evalENNReal_rowSumSeries_eq_one_of_rowGrowthRate_eq_top`,
  `NonnegKernel.isRowGrowthRateAttained_of_rowGrowthRate_eq_top` — any kernel, infinite row growth
  rate at `o`: the row-sum series at the inverse rate is `1` and the rate is attained.
* `ENNReal.limsup_rpow_one_div_le_one` — terms at most `1`: `limsup xⱼ^{1/j} ≤ 1`.
* `ENNReal.one_le_limsup_rpow_one_div` — terms at least `c / (j + a + 1)²` with `c > 0`:
  `1 ≤ limsup xⱼ^{1/j}`.

## Modeling decisions

* Row sums are `K ^ n • fun _ => 1`, the coefficients of `NonnegKernel.rowSumSeries`; the growth
  rates are `limsup` of `j`-th roots in `[0, ∞]`, as in `NonnegKernel.rowGrowthRate`.

## Scope

* The lower growth bound is stated for an inverse-square floor only; other polynomial floors are
  not treated.

## Tags

nonnegative kernel, irreducible, row sums, R-transient, growth rate, polynomial decay
-/

@[expose] public section

noncomputable section

open scoped ENNReal

open Filter PowerSeries

namespace ENNReal

/-- **Terms at most one have growth rate at most one.** -/
theorem limsup_rpow_one_div_le_one {x : ℕ → ℝ≥0∞} (h : ∀ j, x j ≤ 1) :
    limsup (fun j : ℕ => x j ^ (1 / (j : ℝ))) atTop ≤ 1 :=
  limsup_le_of_le (by isBoundedDefault)
    (Eventually.of_forall fun j => ENNReal.rpow_le_one (h j) (by positivity))

/-- **Terms above an inverse square have growth rate at least one.** -/
theorem one_le_limsup_rpow_one_div {x : ℕ → ℝ≥0∞} {c : ℝ} (hc : 0 < c) (a : ℕ)
    (h : ∀ j : ℕ, ENNReal.ofReal (c / ((j : ℝ) + a + 1) ^ 2) ≤ x j) :
    1 ≤ limsup (fun j : ℕ => x j ^ (1 / (j : ℝ))) atTop := by
  refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
  have hrt : r ≠ ⊤ := ne_top_of_lt hr
  set ρ := r.toReal with hρ
  have hρ0 : 0 ≤ ρ := ENNReal.toReal_nonneg
  have hρ1 : ρ < 1 := by
    rw [hρ, ← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal hrt ENNReal.one_ne_top).2 hr
  have ht := tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 (by rwa [abs_of_nonneg hρ0])
  have hev : ∀ᶠ j : ℕ in atTop, (j : ℝ) ^ 2 * ρ ^ j < c / ((a : ℝ) + 2) ^ 2 :=
    ht.eventually (gt_mem_nhds (by positivity))
  refine le_limsup_of_frequently_le ?_ (by isBoundedDefault)
  refine ((hev.and (eventually_ge_atTop 1)).mono fun j ⟨hj, hj1⟩ => ?_).frequently
  have hj0 : j ≠ 0 := by omega
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hpos : (0 : ℝ) < (j : ℝ) + a + 1 := by positivity
  have hle : ((j : ℝ) + a + 1) ^ 2 ≤ ((a : ℝ) + 2) ^ 2 * (j : ℝ) ^ 2 := by
    have : (j : ℝ) + a + 1 ≤ ((a : ℝ) + 2) * j := by nlinarith
    calc ((j : ℝ) + a + 1) ^ 2 ≤ (((a : ℝ) + 2) * j) ^ 2 := by gcongr
      _ = _ := by ring
  have hbound : ρ ^ j ≤ c / ((j : ℝ) + a + 1) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have h2 : (0 : ℝ) < ((a : ℝ) + 2) ^ 2 := by positivity
    have := (lt_div_iff₀ h2).1 hj
    nlinarith [pow_nonneg hρ0 j]
  have hrj : r ^ j ≤ x j := by
    calc r ^ j = ENNReal.ofReal (ρ ^ j) := by
          rw [ENNReal.ofReal_pow hρ0, hρ, ENNReal.ofReal_toReal hrt]
      _ ≤ ENNReal.ofReal (c / ((j : ℝ) + a + 1) ^ 2) := ENNReal.ofReal_le_ofReal hbound
      _ ≤ x j := h j
  calc r = (r ^ j) ^ (1 / (j : ℝ)) := by rw [one_div, ENNReal.pow_rpow_inv_natCast hj0]
    _ ≤ x j ^ (1 / (j : ℝ)) := by gcongr

end ENNReal

namespace NonnegKernel

variable {ι : Type*}

/-- **At an irreducible kernel, finite row sums of the powers at one state are finite at every
state.** -/
theorem IsIrreducible.pow_smul_one_ne_top {K : NonnegKernel ι} (hK : K.IsIrreducible) {o : ι}
    (ho : ∀ n, (K ^ n • fun _ => (1 : ℝ≥0∞)) o ≠ ⊤) (R : ι) (n : ℕ) :
    (K ^ n • fun _ => (1 : ℝ≥0∞)) R ≠ ⊤ := by
  obtain ⟨a, ha⟩ := hK.exists_pow_apply_ne_zero o R
  have h := pow_apply_mul_le_pow_add_smul K (fun _ => (1 : ℝ≥0∞)) a n o R
  intro htop
  rw [htop, ENNReal.mul_top ha] at h
  exact ho (n + a) (top_le_iff.1 h)

/-- **At an infinite convergence norm the kernel is R-transient**: the transition series at radius
`0` is its constant term `1`. -/
theorem isRTransient_of_convergenceNorm_eq_top {K : NonnegKernel ι} {o : ι}
    (h : convergenceNorm K o = ⊤) : IsRTransient K o := by
  rw [isRTransient_iff_evalENNReal, h, ENNReal.inv_top, evalENNReal_zero_right,
    coeff_zero_transitionSeries_self]
  exact ENNReal.one_ne_top

/-- At an infinite row growth rate the row-sum series at the inverse rate `0` is `1`. -/
theorem evalENNReal_rowSumSeries_eq_one_of_rowGrowthRate_eq_top {K : NonnegKernel ι} {o : ι}
    (h : rowGrowthRate K o = ⊤) : evalENNReal (rowSumSeries K o) (rowGrowthRate K o)⁻¹ = 1 := by
  rw [h, ENNReal.inv_top, evalENNReal_zero_right, coeff_rowSumSeries, pow_zero, one_smul]

/-- **An infinite row growth rate is attained.** -/
theorem isRowGrowthRateAttained_of_rowGrowthRate_eq_top {K : NonnegKernel ι} {o : ι}
    (h : rowGrowthRate K o = ⊤) : IsRowGrowthRateAttained K o := by
  rw [isRowGrowthRateAttained_iff, evalENNReal_rowSumSeries_eq_one_of_rowGrowthRate_eq_top h]
  exact ENNReal.one_ne_top

end NonnegKernel
