/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.Moments.SubGaussian

/-!
# Hoeffding's inequality at a fixed prefix length

For an independent stream of `[0, 1]`-valued random variables with common mean `q`, the average of
the first `j` draws deviates from `q` by `t` or more with probability at most `2·exp(−2 j t²)`.
The centred draws are sub-Gaussian with parameter `1/4` (Hoeffding's lemma at range one), and the
one-sided bound for a sum of independent sub-Gaussian variables is the step in between.

## Main results

* `ProbabilityTheory.measure_abs_prefixAvg_sub_ge_le` — the two-sided bound at prefix length
  `j > 0`, for `t ≥ 0`.
* `ProbabilityTheory.hasSubgaussianMGF_sub` — `X − q` is sub-Gaussian with parameter `1/4`, for an
  `X` almost surely in `[0, 1]` of mean `q` under a probability measure.
* `ProbabilityTheory.measureReal_sum_ge_le` — the one-sided bound for a sum of `j` independent
  sub-Gaussian variables of parameter `1/4`.

## Modeling decisions

* The draws are mutually independent (`iIndepFun`), almost-everywhere measurable, almost surely
  in `[0, 1]`, under a probability measure, with the same mean `q`; they need not be identically
  distributed.

## Scope

* The bound is at one fixed prefix length; no uniform-in-`j` (maximal) inequality is stated.

## References

* W. Hoeffding, *Probability inequalities for sums of bounded random variables*, J. Amer. Statist.
  Assoc. 58 (1963).

## Tags

Hoeffding inequality, sub-Gaussian, concentration, prefix average
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory ProbabilityTheory in
open scoped ENNReal NNReal BigOperators in
/-- The centred draws of a `[0,1]`-valued stream of mean `q` are sub-Gaussian
with parameter `1/4` — Hoeffding's lemma at range one. -/
theorem hasSubgaussianMGF_sub {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {X : Ω → ℝ} {q : ℝ} (hmeas : AEMeasurable X μ)
    (hmem : ∀ᵐ (ω : Ω) ∂μ, X ω ∈ Set.Icc (0 : ℝ) (1 : ℝ)) (hmean : ∫ (x : Ω), X x ∂μ = q) :
    ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ X ω - q) (1 / 4 : NNReal) μ := by
  have h := hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := X) (a := 0) (b := 1) hmeas hmem
  rw [hmean] at h
  have hc : ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) = 1 / 4 := by
    norm_num
  rwa [hc] at h

open MeasureTheory ProbabilityTheory in
open scoped ENNReal NNReal BigOperators in
/-- **Hoeffding at a fixed prefix length, one-sided.** For independent `Z k`, each sub-Gaussian with
parameter `1/4`, and `0 ≤ t`, the sum of the first `j` is at least `j t` with probability at most
`exp (−2 j t²)`. -/
theorem measureReal_sum_ge_le {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    {Z : ℕ → Ω → ℝ} (hindep : ProbabilityTheory.iIndepFun Z μ)
    (hsub : ∀ (k : ℕ), ProbabilityTheory.HasSubgaussianMGF (Z k) (1 / 4 : NNReal) μ) (j : ℕ) {t : ℝ}
    (ht : (0 : ℝ) ≤ t) : μ.real {ω | (↑j : ℝ) * t ≤ ∑ k ∈ Finset.range j, Z k ω} ≤ Real.exp (-((2 :
    ℝ) * (↑j : ℝ) * t ^ (2 : ℕ))) := by
  have hε : (0 : ℝ) ≤ (j : ℝ) * t := mul_nonneg (Nat.cast_nonneg j) ht
  have h := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun (μ := μ) hindep
    (c := (1 / 4 : ℝ≥0)) (n := j) (fun i _ => hsub i) hε
  refine h.trans (le_of_eq ?_)
  congr 1
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    simp
  · have hj' : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
    push_cast
    field_simp
    ring

open MeasureTheory ProbabilityTheory in
open scoped ENNReal NNReal BigOperators in
/-- **Hoeffding at a fixed prefix length.** For an independent, a.e. `[0,1]`-valued stream with
common mean `q` (identical distribution is not assumed), the prefix average of the first `j` draws
deviates from `q` by `t` or more with probability at most `2 e^{−2 j t²}`. Here `j > 0`, `t ≥ 0` and
the measure is a probability measure. -/
theorem measure_abs_prefixAvg_sub_ge_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {q : ℝ}
    (hindep : ProbabilityTheory.iIndepFun X μ) (hmeas : ∀ (k : ℕ), AEMeasurable (X k) μ)
    (hmem : ∀ (k : ℕ), ∀ᵐ (ω : Ω) ∂μ, X k ω ∈ Set.Icc (0 : ℝ) (1 : ℝ))
    (hmean : ∀ (k : ℕ), ∫ (x : Ω), X k x ∂μ = q) {j : ℕ} (hj : (0 : ℕ) < j) {t : ℝ}
    (ht : (0 : ℝ) ≤ t) : (μ : Set Ω → ENNReal) {ω | t ≤ |(∑ k ∈ Finset.range j, X k ω) / (↑j : ℝ) -
    q|} ≤ ENNReal.ofReal ((2 : ℝ) * Real.exp (-((2 : ℝ) * (↑j : ℝ) * t ^ (2 : ℕ)))) := by
  classical
  have hj' : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hindepZ : iIndepFun (fun k ω => X k ω - q) μ := by
    have h := hindep.comp (fun _ : ℕ => fun x : ℝ => x - q)
      fun _ => measurable_id.sub_const q
    exact h
  have hindepN : iIndepFun (fun k ω => q - X k ω) μ := by
    have h := hindep.comp (fun _ : ℕ => fun x : ℝ => q - x)
      fun _ => measurable_const.sub measurable_id
    exact h
  have hsubZ : ∀ k, HasSubgaussianMGF (fun ω => X k ω - q) (1 / 4 : ℝ≥0) μ :=
    fun k => hasSubgaussianMGF_sub (hmeas k) (hmem k) (hmean k)
  have hsubN : ∀ k, HasSubgaussianMGF (fun ω => q - X k ω) (1 / 4 : ℝ≥0) μ := by
    intro k
    have h := (hsubZ k).neg
    have hfun : (-fun ω => X k ω - q) = fun ω => q - X k ω := by
      funext ω
      simp [neg_sub]
    rwa [hfun] at h
  have hsplit : {ω | t ≤ |(∑ k ∈ Finset.range j, X k ω) / (j : ℝ) - q|}
      ⊆ {ω | (j : ℝ) * t ≤ ∑ k ∈ Finset.range j, (X k ω - q)}
        ∪ {ω | (j : ℝ) * t ≤ ∑ k ∈ Finset.range j, (q - X k ω)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    have hsum : ∑ k ∈ Finset.range j, (X k ω - q)
        = (∑ k ∈ Finset.range j, X k ω) - (j : ℝ) * q := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hneg : ∑ k ∈ Finset.range j, (q - X k ω)
        = -∑ k ∈ Finset.range j, (X k ω - q) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    have hrw : (∑ k ∈ Finset.range j, X k ω) / (j : ℝ) - q
        = ((∑ k ∈ Finset.range j, X k ω) - (j : ℝ) * q) / (j : ℝ) := by
      field_simp
    rw [hrw, abs_div, abs_of_pos hj', le_div_iff₀ hj'] at hω
    have hkey : (j : ℝ) * t ≤ |∑ k ∈ Finset.range j, (X k ω - q)| := by
      rw [hsum]
      linarith [hω]
    rcases abs_cases (∑ k ∈ Finset.range j, (X k ω - q)) with ⟨he, _⟩ | ⟨he, _⟩
    · exact Or.inl (by rw [Set.mem_ofPred_eq]; rw [he] at hkey; exact hkey)
    · refine Or.inr ?_
      rw [Set.mem_ofPred_eq, hneg]
      rw [he] at hkey
      linarith [hkey]
  have hAle : μ {ω | (j : ℝ) * t ≤ ∑ k ∈ Finset.range j, (X k ω - q)}
      ≤ ENNReal.ofReal (Real.exp (-(2 * (j : ℝ) * t ^ 2))) := by
    have h := measureReal_sum_ge_le hindepZ hsubZ j ht
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal h
  have hBle : μ {ω | (j : ℝ) * t ≤ ∑ k ∈ Finset.range j, (q - X k ω)}
      ≤ ENNReal.ofReal (Real.exp (-(2 * (j : ℝ) * t ^ 2))) := by
    have h := measureReal_sum_ge_le hindepN hsubN j ht
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal h
  calc μ {ω | t ≤ |(∑ k ∈ Finset.range j, X k ω) / (j : ℝ) - q|}
      ≤ μ ({ω | (j : ℝ) * t ≤ ∑ k ∈ Finset.range j, (X k ω - q)}
          ∪ {ω | (j : ℝ) * t ≤ ∑ k ∈ Finset.range j, (q - X k ω)}) := measure_mono hsplit
    _ ≤ μ {ω | (j : ℝ) * t ≤ ∑ k ∈ Finset.range j, (X k ω - q)}
        + μ {ω | (j : ℝ) * t ≤ ∑ k ∈ Finset.range j, (q - X k ω)} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-(2 * (j : ℝ) * t ^ 2)))
        + ENNReal.ofReal (Real.exp (-(2 * (j : ℝ) * t ^ 2))) := add_le_add hAle hBle
    _ = ENNReal.ofReal (2 * Real.exp (-(2 * (j : ℝ) * t ^ 2))) := by
        rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]
        ring_nf

end ProbabilityTheory
