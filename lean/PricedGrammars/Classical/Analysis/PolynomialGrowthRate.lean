/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Polynomially bounded sequences have growth rate at most one

A sequence `x : ℕ → [0, ∞]` bounded by a polynomial, `xⱼ ≤ C (j + a + 1)^k`, has growth rate
`limsup xⱼ^{1/j} ≤ 1`: a polynomial is eventually below every geometric sequence `rʲ` with
`r > 1`.

## Main results

* `ENNReal.limsup_rpow_one_div_le_one_of_le_pow` — terms at most `C (j + a + 1)^k`:
  `limsup xⱼ^{1/j} ≤ 1`.

## Modeling decisions

* The growth rate is the `limsup` of `j`-th roots in `[0, ∞]`, the form of
  `NonnegKernel.rowGrowthRate`; the polynomial bound is written through `ENNReal.ofReal`, so a
  negative constant `C` is allowed and gives the zero bound.

## Scope

* Only the upper bound is stated; with `ENNReal.one_le_limsup_rpow_one_div` (an inverse-square
  floor) it gives the growth rate exactly one.

## Tags

growth rate, limsup, root test, polynomial bound
-/

@[expose] public section

noncomputable section

open scoped ENNReal

open Filter

namespace ENNReal

/-- **Polynomially bounded terms have growth rate at most one**: `xⱼ ≤ C (j + a + 1)^k` for every
`j` gives `limsup xⱼ^{1/j} ≤ 1`. -/
theorem limsup_rpow_one_div_le_one_of_le_pow {x : ℕ → ℝ≥0∞} {C : ℝ} (a k : ℕ)
    (h : ∀ j : ℕ, x j ≤ ENNReal.ofReal (C * ((j : ℝ) + a + 1) ^ k)) :
    limsup (fun j : ℕ => x j ^ (1 / (j : ℝ))) atTop ≤ 1 := by
  refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
  rcases eq_or_ne r ⊤ with rfl | hrt
  · exact le_top
  set ρ := r.toReal with hρ
  have hρ1 : 1 < ρ := by
    rw [hρ, ← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hrt).2 hr
  set D : ℝ := max C 1 * ((a : ℝ) + 2) ^ k with hD
  have hDpos : 0 < D := by positivity
  have ht := tendsto_pow_const_div_const_pow_of_one_lt k hρ1
  have hev : ∀ᶠ j : ℕ in atTop, (j : ℝ) ^ k / ρ ^ j < 1 / D :=
    ht.eventually (gt_mem_nhds (by positivity))
  refine limsup_le_of_le (by isBoundedDefault) ?_
  refine (hev.and (eventually_ge_atTop 1)).mono fun j ⟨hj, hj1⟩ => ?_
  have hj0 : j ≠ 0 := by omega
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hρj : 0 < ρ ^ j := by positivity
  have hle : ((j : ℝ) + a + 1) ^ k ≤ ((a : ℝ) + 2) ^ k * (j : ℝ) ^ k := by
    rw [← mul_pow]
    gcongr
    nlinarith
  have hbound : C * ((j : ℝ) + a + 1) ^ k ≤ ρ ^ j := by
    have h1 : (j : ℝ) ^ k * D < ρ ^ j := by
      rw [div_lt_div_iff₀ hρj hDpos, one_mul] at hj
      linarith
    calc C * ((j : ℝ) + a + 1) ^ k ≤ max C 1 * ((j : ℝ) + a + 1) ^ k := by
          gcongr
          exact le_max_left _ _
      _ ≤ max C 1 * (((a : ℝ) + 2) ^ k * (j : ℝ) ^ k) := by gcongr
      _ = (j : ℝ) ^ k * D := by rw [hD]; ring
      _ ≤ ρ ^ j := h1.le
  have hxj : x j ≤ r ^ j := by
    calc x j ≤ ENNReal.ofReal (C * ((j : ℝ) + a + 1) ^ k) := h j
      _ ≤ ENNReal.ofReal (ρ ^ j) := ENNReal.ofReal_le_ofReal hbound
      _ = r ^ j := by
        rw [ENNReal.ofReal_pow (by positivity), hρ, ENNReal.ofReal_toReal hrt]
  calc x j ^ (1 / (j : ℝ)) ≤ (r ^ j) ^ (1 / (j : ℝ)) := by gcongr
    _ = r := by rw [one_div, ENNReal.pow_rpow_inv_natCast hj0]

end ENNReal
