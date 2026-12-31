/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ChainSkeleton
public import PricedGrammars.Countable.LawRates
import Mathlib.Algebra.Order.Star.Real

/-!
# A chain with superexponential means: an infinite global rate

The chain `R_n → ε | ⟨R_{n+1}⟩^{n+2}` (`n ≥ 0`) at the law `(1/2, 1/2)` at every rule. Its chain
mean at `R_n` is `(n+2)/2`, so the expected number of nodes at depth `k` below `R_0` is
`(M^k 𝟙)(R_0) = Π_{j<k}(j+2)/2`, which grows faster than every exponential: the global rate of the
law at `R_0` is infinite. The number of references per production is unbounded (`n + 2` references
at `R_n`), so no bound on the numbers of references bounds the rate.

## Main definitions

* `wideChain` — the chain skeleton, production `false` the terminal `ε`, production `true` the
  `n + 2` references to `R_{n+1}`.
* `wideHalfLaw` — the law `(1/2, 1/2)` at every rule.

## Main results

* `productive_wideChain`, `not_hasBoundedRefs` — every rule is productive; the number of references
  per production is not bounded.
* `chainMean_wideHalfLaw` — the chain mean at `R_n` is `(n+2)/2`.
* `meanMatrix_pow_smul_one_zero` — `(M^k 𝟙)(R_0) = Π_{j<k}(j+2)/2`.
* `globalRate_wideHalfLaw_zero` — the global rate of the law at `R_0` is `∞`.
(All names are in this module's witness namespace.)

## Modeling decisions

* **The chain builder** `CountableSkeleton.chain` at `Bool` productions with `(n+2)·b.toNat`
  references; the means are read through `CountableSkeleton.chain_meanMatrix_pow_smul_apply`.
* **The rate** is `CountableSkeleton.globalRate`, the row growth rate of the mean matrix; it is
  shown infinite by showing that the row-sum series diverges at every finite positive argument,
  so its radius is zero.

## Scope

This module is a witness: one hand-built chain grammar with infinitely many rules and one law;
nothing here is a result about every admissible grammar.

## Tags

witness, countable skeleton, chain grammar, global rate, unboundedly many references per production,
mean matrix
-/

@[expose] public section

noncomputable section

open Finset PowerSeries

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace SuperexponentialMeansWitness

/-- **The chain `R_n → ε | ⟨R_{n+1}⟩^{n+2}`**: at every level the productions are `Bool`, `false`
the terminal `ε` and `true` the `n + 2` references to `R_{n+1}`. -/
abbrev wideChain : CountableSkeleton ℕ := chain (fun _ => Bool) fun n b => (n + 2) * b.toNat

/-- **The law `(1/2, 1/2)`** at every rule of the chain `wideChain`. -/
def wideHalfLaw : wideChain.ProperLaw where
  productionLaw _ := ⟨fun _ => 2⁻¹, ENNReal.summable.hasSum_iff.mpr (by
    rw [tsum_bool, ENNReal.inv_two_add_inv_two])⟩

theorem wideHalfLaw_rows (n : ℕ) (b : wideChain.Production n) : wideHalfLaw.rows n b = 2⁻¹ := rfl

/-- **Every rule of the chain `wideChain` is productive**: each has the terminal production. -/
theorem productive_wideChain : wideChain.Productive := fun n =>
  (chain_isProductive_iff _).mpr ⟨n, le_rfl, false, by simp⟩

/-- **The number of references per production of the chain `wideChain` is not bounded**: the passing
production of `R_n` has `n + 2` references. -/
theorem not_hasBoundedRefs : ¬ wideChain.HasBoundedRefs := by
  rintro ⟨bd, hbd⟩
  have h := hbd bd true
  simp [refCount, Finsupp.degree_single] at h

/-- **The chain mean at `R_n` of the law `wideHalfLaw` is `(n+2)/2`.** -/
theorem chainMean_wideHalfLaw (n : ℕ) :
    chainMean (fun n b => (n + 2) * b.toNat) wideHalfLaw.rows n = ((n : ℝ≥0∞) + 2) / 2 := by
  rw [chainMean, tsum_bool, wideHalfLaw_rows, wideHalfLaw_rows]
  simp only [Bool.toNat_false, mul_zero, Nat.cast_zero, Bool.toNat_true, mul_one, zero_add]
  push_cast
  rw [ENNReal.div_eq_inv_mul]

/-- **The expected generation sizes below `R_0`** under the law `wideHalfLaw` on the chain
`wideChain`, with `M` the mean matrix of the law: `(M^k 𝟙)(R_0) = Π_{j<k}(j+2)/2`. -/
theorem meanMatrix_pow_smul_one_zero (k : ℕ) :
    ((wideChain.meanMatrix wideHalfLaw.rows) ^ k • fun _ => (1 : ℝ≥0∞)) 0 =
      ∏ j ∈ range k, ((j : ℝ≥0∞) + 2) / 2 := by
  rw [chain_meanMatrix_pow_smul_apply, mul_one]
  simp only [zero_add, chainMean_wideHalfLaw]

/-- The real terms `r^n·Π_{j<n}(j+2)/2` are unbounded at every `r > 0`. -/
theorem exists_le_pow_mul_prod {r : ℝ} (hr : 0 < r) (C : ℝ) :
    ∃ n, C ≤ r ^ n * ∏ j ∈ range n, ((j : ℝ) + 2) / 2 := by
  obtain ⟨m, hm⟩ := exists_nat_ge (4 / r)
  set b : ℕ → ℝ := fun n => r ^ n * ∏ j ∈ range n, ((j : ℝ) + 2) / 2 with hb
  have hbpos : ∀ n, 0 < b n := fun n => by positivity
  have hstep : ∀ k, 2 ^ k * b m ≤ b (m + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hrat : 2 ≤ r * (((m + k : ℕ) : ℝ) + 2) / 2 := by
        have h1 : 4 ≤ r * m := by rwa [div_le_iff₀ hr, mul_comm] at hm
        push_cast
        nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      have hbs : b (m + (k + 1)) = b (m + k) * (r * (((m + k : ℕ) : ℝ) + 2) / 2) := by
        simp only [hb, ← add_assoc, pow_succ, prod_range_succ]
        ring
      rw [hbs, pow_succ]
      nlinarith [hbpos (m + k), hbpos m]
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (C / b m) (by norm_num : (1 : ℝ) < 2)
  refine ⟨m + k, ?_⟩
  have := (div_lt_iff₀ (hbpos m)).mp hk
  exact le_trans this.le (hstep k)

/-- **The row-sum series diverges** at every finite positive argument. Here the series is that of
the mean matrix of the law `wideHalfLaw` on the chain `wideChain`, at `R_0`. -/
theorem evalENNReal_rowSumSeries_eq_top {z : ℝ≥0∞} (hz0 : z ≠ 0) (hzt : z ≠ ⊤) :
    ((wideChain.meanMatrix wideHalfLaw.rows).rowSumSeries 0).evalENNReal z = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun c => ?_
  have hr : 0 < z.toReal := ENNReal.toReal_pos hz0 hzt
  obtain ⟨n, hn⟩ := exists_le_pow_mul_prod hr c
  refine le_trans ?_ (ENNReal.le_tsum n)
  rw [NonnegKernel.coeff_rowSumSeries, meanMatrix_pow_smul_one_zero]
  have hne : (∏ j ∈ range n, ((j : ℝ≥0∞) + 2) / 2) * z ^ n ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.prod_ne_top fun j _ => ENNReal.div_ne_top (by simp) (by simp))
      (ENNReal.pow_ne_top hzt)
  rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_iff_le_toReal hne]
  rw [ENNReal.toReal_mul, ENNReal.toReal_prod, ENNReal.toReal_pow, mul_comm]
  convert hn using 2
  refine prod_congr rfl fun j _ => ?_
  rw [ENNReal.toReal_div, ENNReal.toReal_add (by simp) (by simp)]
  simp

/-- **The global rate of the law `wideHalfLaw` on the chain `wideChain` at `R_0` is infinite.** -/
theorem globalRate_wideHalfLaw_zero : wideChain.globalRate wideHalfLaw.rows 0 = ⊤ := by
  rw [globalRate_eq, NonnegKernel.rowGrowthRate_eq_coeffGrowthRate]
  set a := (wideChain.meanMatrix wideHalfLaw.rows).rowSumSeries 0
  have ha : ∀ n, coeff n a ≠ ⊤ := fun n => by
    rw [NonnegKernel.coeff_rowSumSeries, meanMatrix_pow_smul_one_zero]
    exact ENNReal.prod_ne_top fun j _ => ENNReal.div_ne_top (by simp) (by simp)
  have hrad : a.radiusENNReal = 0 := by
    by_contra h
    obtain ⟨z, hz0, hz⟩ := exists_between (pos_iff_ne_zero.mpr h)
    exact evalENNReal_ne_top_of_lt_radiusENNReal ha hz
      (evalENNReal_rowSumSeries_eq_top hz0.ne' (ne_top_of_lt hz))
  rwa [radiusENNReal, ENNReal.inv_eq_zero] at hrad

end SuperexponentialMeansWitness

end CountableSkeleton

end PricedGrammars

end
