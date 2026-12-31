/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import PricedGrammars.Classical.Analysis.KaramataTauberian
import PricedGrammars.Classical.Probability.GaltonWatson.WeightedProgeny

/-!
# The tail of a law on `ℕ` from its generating function at one

If the generating function of nonnegative summable weights `t` satisfies
`(1 − Σ t_n s^n) / (1 − s)^a → c` as `s ↑ 1` for some `0 < a < 1`, then the weights sum to one and
their tail is `Σ_{k > n} t_k ~ c / Γ(1 − a) · n^{-a}`. The tails are antitone and their generating
function is `(1 − Σ t_n s^n) / (1 − s)`, so this is Karamata's Tauberian theorem for a monotone
sequence.

## Main results

* `Tauberian.tsum_eq_one_of_tendsto_one_sub_div_rpow` — the weights sum to one.
* `Tauberian.tendsto_rpow_mul_tsum_tail` — the tail, for every exponent `0 < a < 1`.
* `Tauberian.tendsto_sqrt_mul_tsum_tail` — the case `a = 1/2`, where `Γ(1/2) = √π`.

## Modeling decisions

* The tail after `n` is `∑' k, t (k + (n + 1))`, the mass of the integers above `n`.
* The constant `c` may be zero; the statement then says that the tail is `o(n^{-a})`.

## Scope

No aperiodicity is asked of the weights, and no local statement on a single weight is made.

## References

* J. Karamata, *Über die Hardy–Littlewoodschen Umkehrungen des Abelschen Stetigkeitssatzes*,
  Math. Z. 32 (1930), 319–320.

## Tags

Tauberian theorem, generating function, tail, regular variation
-/

@[expose] public section

open Filter Topology

namespace Tauberian

/-- Weights whose generating function `g` has `(1 − g(s)) / (1 − s)^a` convergent at one, with
`a > 0`, sum to one. Here the weights are summable. -/
theorem tsum_eq_one_of_tendsto_one_sub_div_rpow {t : ℕ → ℝ} (hts : Summable t) {a c : ℝ}
    (ha : 0 < a)
    (h : Tendsto (fun s : ℝ => (1 - ∑' n, t n * s ^ n) / (1 - s) ^ a) (𝓝[<] 1) (𝓝 c)) :
    ∑' n, t n = 1 := by
  have hs0 : Tendsto (fun s : ℝ => (1 - s) ^ a) (𝓝[<] 1) (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => 1 - s) (𝓝 1) (𝓝 0) := by
      simpa using (tendsto_id (α := ℝ) (x := 𝓝 1)).const_sub 1
    simpa [Real.zero_rpow ha.ne'] using
      (h1.rpow_const (p := a) (Or.inr ha.le)).mono_left nhdsWithin_le_nhds
  have habel := Real.tendsto_tsum_powerSeries_nhdsWithin_lt hts.hasSum.tendsto_sum_nat
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub (h.mul hs0)
  simp only [mul_zero, sub_zero] at h1
  refine tendsto_nhds_unique habel (h1.congr' ?_)
  filter_upwards [eventually_mem_Ico_nhdsLT] with s hs
  have : (1 - s) ^ a ≠ 0 := (Real.rpow_pos_of_pos (by linarith [hs.2]) a).ne'
  field_simp
  ring

/-- **The tail of a law from its generating function at one.** If `(1 − Σ t_n s^n) / (1 − s)^a → c`
as `s ↑ 1`, with `0 < a < 1`, then `n^a · Σ_{k > n} t_k → c / Γ(1 − a)`. Here `t` is nonnegative and
summable. -/
theorem tendsto_rpow_mul_tsum_tail {t : ℕ → ℝ} (ht : ∀ n, 0 ≤ t n) (hts : Summable t) {a c : ℝ}
    (ha : 0 < a) (ha1 : a < 1)
    (h : Tendsto (fun s : ℝ => (1 - ∑' n, t n * s ^ n) / (1 - s) ^ a) (𝓝[<] 1) (𝓝 c)) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ a * ∑' k, t (k + (n + 1))) atTop
      (𝓝 (c / Real.Gamma (1 - a))) := by
  have hsum1 := tsum_eq_one_of_tendsto_one_sub_div_rpow hts ha h
  set T : ℕ → ℝ := fun n => ∑' k, t (k + (n + 1)) with hTdef
  have hT0 : ∀ n, 0 ≤ T n := fun n => tsum_nonneg fun k => ht _
  have hTeq : ∀ n, T n = 1 - ∑ k ∈ Finset.range (n + 1), t k := fun n => by
    have := Summable.sum_add_tsum_nat_add (n + 1) hts
    rw [hsum1] at this
    simp only [hTdef]; linarith
  have hTanti : Antitone T := antitone_nat_of_succ_le fun n => by
    rw [hTeq, hTeq, Finset.sum_range_succ _ (n + 1)]
    linarith [ht (n + 1)]
  have hTsum : ∀ s, 0 ≤ s → s < 1 → Summable fun n => T n * s ^ n := fun s hs0 hs1 =>
    Summable.of_nonneg_of_le (fun n => mul_nonneg (hT0 n) (pow_nonneg hs0 n))
      (fun n => mul_le_of_le_one_left (pow_nonneg hs0 n) (by
        rw [hTeq]
        linarith [Finset.sum_nonneg (s := Finset.range (n + 1)) fun k _ => ht k]))
      (summable_geometric_of_lt_one hs0 hs1)
  have hlim : Tendsto (fun s => (1 - s) ^ (1 - a) * ∑' n, T n * s ^ n) (𝓝[<] 1) (𝓝 c) := by
    refine h.congr' ?_
    filter_upwards [eventually_mem_Ico_nhdsLT] with s hs
    have h1s : 0 < 1 - s := by linarith [hs.2]
    have := Real.rpow_pos_of_pos h1s a
    rw [GaltonWatson.tsum_tail_mul_pow ht hts hsum1 hs.1 hs.2, Real.rpow_sub h1s, Real.rpow_one]
    field_simp
  have := tendsto_rpow_mul_of_tendsto_mul_tsum (sub_pos.2 ha1) hT0 hTanti hTsum hlim
  rwa [sub_sub_cancel] at this

/-- The case `a = 1/2`: a square root at one gives `√n · Σ_{k > n} t_k → c / √π`. Here `t` is
nonnegative and summable, and `(1 − Σ t_n s^n) / √(1 − s) → c` as `s ↑ 1`. -/
theorem tendsto_sqrt_mul_tsum_tail {t : ℕ → ℝ} (ht : ∀ n, 0 ≤ t n) (hts : Summable t) {c : ℝ}
    (h : Tendsto (fun s : ℝ => (1 - ∑' n, t n * s ^ n) / √(1 - s)) (𝓝[<] 1) (𝓝 c)) :
    Tendsto (fun n : ℕ => √(n : ℝ) * ∑' k, t (k + (n + 1))) atTop (𝓝 (c / √Real.pi)) := by
  simp only [Real.sqrt_eq_rpow] at h ⊢
  have := tendsto_rpow_mul_tsum_tail ht hts (by norm_num) (by norm_num) h
  rwa [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.Gamma_one_half_eq,
    Real.sqrt_eq_rpow] at this

end Tauberian

end
