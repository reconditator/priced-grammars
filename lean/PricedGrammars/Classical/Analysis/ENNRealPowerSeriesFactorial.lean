/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Analysis.ENNRealPowerSeries
import Mathlib.Topology.Algebra.Order.Floor

/-!
# A power series with factorial coefficients has radius zero

A power series with coefficients in `[0, ∞]`, all finite, whose coefficient of degree `n + 1` is
at least `c·n!` for a constant `0 < c < ∞`, diverges at every positive argument: its radius of
convergence is zero and the growth rate of its coefficients is `∞`.

## Main results

* `PowerSeries.evalENNReal_eq_top_of_mul_factorial_le` — such a series is `∞` at every finite
  positive argument.
* `PowerSeries.coeffGrowthRate_eq_top_of_mul_factorial_le` — its coefficient growth rate is `∞`.

## Modeling decisions

* The coefficients are read through `PowerSeries.coeffGrowthRate` and
  `PowerSeries.radiusENNReal`; the comparison with `n!` uses Mathlib's
  `FloorSemiring.tendsto_pow_div_factorial_atTop`.

## Scope

Only the lower bound by `c·n!` is treated; finer superexponential bounds are not.

## Tags

power series, radius of convergence, factorial, growth rate
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal

namespace PowerSeries

/-- **A series with coefficients at least `c·n!` is `∞` at every finite positive argument.** -/
theorem evalENNReal_eq_top_of_mul_factorial_le {a : PowerSeries ℝ≥0∞} {c : ℝ≥0∞} (hc0 : c ≠ 0)
    (hct : c ≠ ⊤) (h : ∀ n, c * n.factorial ≤ coeff (n + 1) a) {z : ℝ≥0∞} (hz0 : z ≠ 0)
    (hzt : z ≠ ⊤) : evalENNReal a z = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun M => ?_
  have hr : 0 < z.toReal := ENNReal.toReal_pos hz0 hzt
  have hc : 0 < c.toReal := ENNReal.toReal_pos hc0 hct
  have hb : 0 < c.toReal * z.toReal / ((M : ℝ) + 1) := by positivity
  obtain ⟨n, hn⟩ := ((FloorSemiring.tendsto_pow_div_factorial_atTop z.toReal⁻¹).eventually
    (gt_mem_nhds hb)).exists
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hkey : (M : ℝ) + 1 ≤ c.toReal * n.factorial * z.toReal ^ (n + 1) := by
    rw [div_lt_div_iff₀ hfac (by positivity), inv_pow, ← div_eq_inv_mul,
      div_lt_iff₀ (pow_pos hr n)] at hn
    have he : c.toReal * z.toReal * n.factorial * z.toReal ^ n =
        c.toReal * n.factorial * z.toReal ^ (n + 1) := by ring
    linarith
  have hne : c * n.factorial * z ^ (n + 1) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hct (by simp)) (ENNReal.pow_ne_top hzt)
  calc (M : ℝ≥0∞) ≤ c * n.factorial * z ^ (n + 1) := by
        rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_iff_le_toReal hne, ENNReal.toReal_mul,
          ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast]
        linarith
    _ ≤ coeff (n + 1) a * z ^ (n + 1) := by gcongr; exact h n
    _ ≤ evalENNReal a z := ENNReal.le_tsum (n + 1)

/-- **A series with finite coefficients at least `c·n!` has coefficient growth rate `∞`**, so
radius zero. -/
theorem coeffGrowthRate_eq_top_of_mul_factorial_le {a : PowerSeries ℝ≥0∞} {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hct : c ≠ ⊤) (ha : ∀ n, coeff n a ≠ ⊤)
    (h : ∀ n, c * n.factorial ≤ coeff (n + 1) a) : coeffGrowthRate a = ⊤ := by
  have hrad : radiusENNReal a = 0 := by
    by_contra hne
    obtain ⟨z, hz0, hz⟩ := exists_between (pos_iff_ne_zero.mpr hne)
    exact evalENNReal_ne_top_of_lt_radiusENNReal ha hz
      (evalENNReal_eq_top_of_mul_factorial_le hc0 hct h hz0.ne' (ne_top_of_lt hz))
  rwa [radiusENNReal, ENNReal.inv_eq_zero] at hrad

end PowerSeries

end
