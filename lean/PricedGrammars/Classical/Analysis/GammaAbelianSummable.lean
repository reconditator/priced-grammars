/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.PSeries
import PricedGrammars.Classical.Analysis.GammaAbelian

/-!
# The Abelian theorem at a complex exponent, with both series convergent

`Complex.norm_tsum_cpow_mul_exp_neg_mul_sub_Gamma_le` bounds the distance from the complex series
`Σ_{n≥1} n^(s-1)·e^{-εn}` to `Γ(s)·ε^{-s}` (`Γ` Euler's Gamma function) by a constant built from the
real series `Σ_{n≥1} n^(re s - 2)`. Both are `tsum`s, which read `0` on a divergent family. This
module states, beside the bound, that both series converge for `0 < re s < 1` and `ε > 0`: the
complex one by its exponential decay, the real one because its exponent is below `-1`.

## Main results

* `Real.summable_natCast_add_one_rpow_of_lt_one` — `Σ_{n≥1} n^(σ - 2)` converges for `σ < 1`.
* `Complex.summable_and_norm_tsum_cpow_mul_exp_neg_mul_sub_Gamma_le` — for `0 < re s < 1` and
  `ε > 0`: the series `Σ_{n≥1} n^(s-1)·e^{-εn}` and `Σ_{n≥1} n^(re s - 2)` converge, and
  `‖Σ_{n≥1} n^(s-1)·e^{-εn} - Γ(s)·ε^{-s}‖ ≤ 1/re s + 1 + ‖s - 1‖·Σ_{n≥1} n^(re s - 2)`.

## Modeling decisions

* As in `Complex.norm_tsum_cpow_mul_exp_neg_mul_sub_Gamma_le`, the series run over `n : ℕ` with
  terms at `n + 1`; convergence is `Summable` (in `ℂ` and in `ℝ`).

## Scope

* Only `0 < re s < 1` and `ε > 0`, the range of the bound; the complex series converges for every
  `re s ≤ 1` (`Complex.summable_cpow_mul_exp_neg_mul`), the real one is stated for `re s < 1`
  (`Real.summable_natCast_add_one_rpow_of_lt_one`).

## Tags

Abelian theorem, Gamma function, summability, complex power
-/

@[expose] public section

namespace Real

/-- `Σ_{n≥1} n^(σ - 2)` converges for `σ < 1`. -/
theorem summable_natCast_add_one_rpow_of_lt_one {σ : ℝ} (hσ : σ < 1) :
    Summable fun n : ℕ => ((n : ℝ) + 1) ^ (σ - 2) := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by linarith : σ - 2 < -1))
  simpa using h

end Real

namespace Complex

/-- **The Abelian theorem at a complex exponent, with both series convergent**: for
`0 < re s < 1` and `ε > 0`, the series `Σ_{n≥1} n^(s-1)·e^{-εn}` (in `ℂ`) and
`Σ_{n≥1} n^(re s - 2)` (in `ℝ`) converge, and
`‖Σ_{n≥1} n^(s-1)·e^{-εn} - Γ(s)·ε^{-s}‖ ≤ 1/re s + 1 + ‖s - 1‖·Σ_{n≥1} n^(re s - 2)`. -/
theorem summable_and_norm_tsum_cpow_mul_exp_neg_mul_sub_Gamma_le {s : ℂ} (hs0 : 0 < s.re)
    (hs1 : s.re < 1) {ε : ℝ} (hε : 0 < ε) :
    (Summable fun n : ℕ => ((n : ℂ) + 1) ^ (s - 1) * exp (-(ε * ((n : ℂ) + 1)))) ∧
    (Summable fun n : ℕ => ((n : ℝ) + 1) ^ (s.re - 2)) ∧
    ‖∑' n : ℕ, ((n : ℂ) + 1) ^ (s - 1) * exp (-(ε * ((n : ℂ) + 1))) -
        Gamma s * (ε : ℂ) ^ (-s)‖ ≤
      1 / s.re + 1 + ‖s - 1‖ * ∑' n : ℕ, ((n : ℝ) + 1) ^ (s.re - 2) :=
  ⟨summable_cpow_mul_exp_neg_mul hs1.le hε, Real.summable_natCast_add_one_rpow_of_lt_one hs1,
    norm_tsum_cpow_mul_exp_neg_mul_sub_Gamma_le hs0 hs1 hε⟩

end Complex
