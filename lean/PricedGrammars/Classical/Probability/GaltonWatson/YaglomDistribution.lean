/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Exponential
public import PricedGrammars.Classical.Probability.GaltonWatson.Process
import Mathlib.MeasureTheory.Measure.Portmanteau
import PricedGrammars.Classical.Probability.GaltonWatson.YaglomLimit
import PricedGrammars.Classical.Probability.LaplaceContinuity

/-!
# Yaglom's limit law in distribution

For the single-type Galton–Watson process `Z` of
`PricedGrammars/Classical/Probability/GaltonWatson/Process.lean` (one
ancestor, offspring law `μ` on `ℕ` with point masses `p`) at mean `1` with finite positive
variance `σ ^ 2`, the law of `Z n / n` given `Z n > 0` converges weakly to the exponential law of
mean `σ ^ 2 / 2`, and `ℙ(Z n / n > x | Z n > 0) → exp (-2 x / σ ^ 2)` for every `x ≥ 0`.

## Main results

* `GaltonWatson.tendsto_cond_generationSize_div_expMeasure` — **Yaglom's limit law**: for
  `μ.real {k} = p k`, `HasSum (fun k ↦ k * p k) 1`, `HasSum (fun k ↦ k * (k - 1) * p k) (σ ^ 2)`
  and `σ ≠ 0`, any sequence `ν n` of probability measures on `ℝ` equal to the pushforwards of
  `P[|{Z n > 0}]` along `ω ↦ Z n ω / n` converges weakly to `expMeasure (2 / σ ^ 2)`.
* `GaltonWatson.tendsto_cond_generationSize_div_gt` — under the same hypotheses, for `x ≥ 0`,
  `ℙ(Z n / n > x | Z n > 0) → exp (-2 x / σ ^ 2)`.
* `GaltonWatson.isProbabilityMeasure_cond_generationSize_pos` — for every offspring law with
  `p 0 ≠ 1`, `P[|{Z n > 0}]` is a probability measure, so the sequence `ν` above exists.
* Facts on the exponential law of rate `r`: `ProbabilityTheory.ae_nonneg_expMeasure` (full mass
  on `[0, ∞)`), `ProbabilityTheory.expMeasure_singleton` (no atoms) and
  `ProbabilityTheory.measureReal_Ioi_expMeasure` (for `r > 0`, `x ≥ 0`, the tail beyond `x` is
  `exp (-(r x))`).

## Modeling decisions

* The process, its sample space of offspring arrays, the offspring law `μ` with
  `μ.real {k} = p k` and the moment hypotheses are those of

  `PricedGrammars/Classical/Probability/GaltonWatson/YaglomLimit.lean` (mean `1`, second factorial
  moment `σ ^ 2`,
  `σ ≠ 0`; no third moment).
* The conditional law of `Z n / n` given survival is the pushforward of Mathlib's
  `ProbabilityTheory.cond` `P[|{Z n > 0}]` along `ω ↦ Z n ω / n`. Weak convergence is the
  topology of `MeasureTheory.ProbabilityMeasure ℝ`, so the theorem takes the sequence `ν` of
  probability measures together with the equation identifying each `ν n` with that pushforward;
  `GaltonWatson.isProbabilityMeasure_cond_generationSize_pos` shows the pushforwards are
  probability measures (here `p 0 ≠ 1` follows from `σ ≠ 0`). At `n = 0`, `Z 0 / 0 = 0` by
  Lean's convention; only the limit `n → ∞` is claimed.
* The limit law is Mathlib's `ProbabilityTheory.expMeasure (2 / σ ^ 2)`, the exponential law of
  rate `2 / σ ^ 2`, that is of mean `σ ^ 2 / 2`, packaged as a probability measure.
* The proof combines the Laplace-transform form
  `GaltonWatson.tendsto_integral_cond_exp_neg_mul_generationSize_div_expMeasure` with the
  continuity theorem for Laplace transforms
  `MeasureTheory.ProbabilityMeasure.tendsto_of_tendsto_integral_exp_neg_mul_of_ae_nonneg`; the
  tails follow because the exponential law has no atoms.

## Scope

* Only the critical case with finite positive variance is covered; the infinite-variance critical
  case, the subcritical and the supercritical processes are not.
* Single-type processes from one ancestor only; the multitype Yaglom theorem is in
  `PricedGrammars/Classical/Probability/GaltonWatson/Multitype/YaglomLimit.lean` and, in vector
  form, `PricedGrammars/Classical/Probability/GaltonWatson/Multitype/YaglomVector.lean`.
* The tails are stated for `x ≥ 0` only; no rate of convergence and no local limit theorem for
  `ℙ(Z n = k | Z n > 0)` are stated.

## References

* A. M. Yaglom, *Certain limit theorems of the theory of branching random processes*, Doklady
  Akad. Nauk SSSR 56 (1947), 795–798.
* K. B. Athreya, P. E. Ney, *Branching Processes*, Springer, 1972, chapter I, section 9.

## Tags

Galton–Watson process, Yaglom's theorem, critical branching, conditioning on survival,
convergence in distribution, exponential law
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology ProbabilityTheory
open scoped ENNReal

namespace ProbabilityTheory

/-- The exponential law of rate `r` gives full mass to `[0, ∞)`. -/
theorem ae_nonneg_expMeasure (r : ℝ) : ∀ᵐ x ∂(expMeasure r), 0 ≤ x := by
  rw [expMeasure, gammaMeasure, ae_withDensity_iff (f := gammaPDF 1 r)
    (measurable_gammaPDFReal 1 r).ennreal_ofReal]
  refine ae_of_all _ fun x hx ↦ ?_
  by_contra hneg
  exact hx (gammaPDF_of_neg (not_le.1 hneg))

/-- The exponential law of rate `r` has no atoms. -/
theorem expMeasure_singleton (r x : ℝ) : expMeasure r {x} = 0 :=
  withDensity_absolutelyContinuous _ _ (Real.volume_singleton)

/-- **The tail of the exponential law**: for `r > 0` and `x ≥ 0`,
`(expMeasure r).real (x, ∞) = exp (-(r x))`. -/
theorem measureReal_Ioi_expMeasure {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    (expMeasure r).real (Ioi x) = Real.exp (-(r * x)) := by
  have := isProbabilityMeasure_expMeasure hr
  have hc := cdf_expMeasure_eq hr x
  rw [if_pos hx, cdf_eq_real] at hc
  rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, hc]
  ring

end ProbabilityTheory

namespace GaltonWatson

section Process

variable (μ : Measure ℕ) [IsProbabilityMeasure μ]

/-- Conditioning on survival to generation `n` gives a probability measure when the offspring
law is not the point mass at `0`. -/
theorem isProbabilityMeasure_cond_generationSize_pos {p : ℕ → ℝ} (hμ : ∀ k, μ.real {k} = p k)
    (hp0 : p 0 ≠ 1) (n : ℕ) :
    IsProbabilityMeasure ((offspringArrayLaw μ)[|{ω | 0 < generationSize n ω}]) := by
  have hp : ∀ k, 0 ≤ p k := fun k ↦ hμ k ▸ measureReal_nonneg
  have hp1 : HasSum p 1 := hasSum_of_measureReal_singleton_eq hμ
  refine cond_isProbabilityMeasure ?_
  rw [measure_generationSize_pos μ hμ n, ne_eq, ENNReal.ofReal_eq_zero, not_le, survivalProb,
    sub_pos]
  exact (iterate_genFun_mem_Ico hp hp1 hp0 ⟨le_rfl, zero_lt_one⟩ n).2

/-- **Yaglom's limit law**: at mean `1` and finite variance `σ ^ 2 ≠ 0`, the law of `Z n / n`
given `Z n > 0` converges weakly to the exponential law `expMeasure (2 / σ ^ 2)` of mean
`σ ^ 2 / 2`. -/
theorem tendsto_cond_generationSize_div_expMeasure {p : ℕ → ℝ} {σ : ℝ}
    (hμ : ∀ k, μ.real {k} = p k) (hmean : HasSum (fun k : ℕ ↦ (k : ℝ) * p k) 1)
    (hvar : HasSum (fun k : ℕ ↦ (k : ℝ) * (k - 1) * p k) (σ ^ 2)) (hσ : σ ≠ 0)
    (ν : ℕ → ProbabilityMeasure ℝ)
    (hν : ∀ n, (ν n : Measure ℝ) = ((offspringArrayLaw μ)[|{ω | 0 < generationSize n ω}]).map
      (fun ω ↦ (generationSize n ω : ℝ) / n)) :
    Tendsto ν atTop
      (𝓝 (⟨expMeasure (2 / σ ^ 2), isProbabilityMeasure_expMeasure (by positivity)⟩ :
        ProbabilityMeasure ℝ)) := by
  have hmeas : ∀ n : ℕ, Measurable fun ω ↦ (generationSize n ω : ℝ) / n := fun n ↦
    (measurable_from_nat (f := fun k : ℕ ↦ (k : ℝ) / n)).comp (measurable_generationSize n)
  refine ProbabilityMeasure.tendsto_of_tendsto_integral_exp_neg_mul_of_ae_nonneg
    (fun n ↦ ?_) (ae_nonneg_expMeasure _) fun t ht ↦ ?_
  · rw [hν n, ae_map_iff (hmeas n).aemeasurable measurableSet_Ici]
    exact ae_of_all _ fun ω ↦ by positivity
  · have h := tendsto_integral_cond_exp_neg_mul_generationSize_div_expMeasure μ hμ hmean hvar hσ
      ht.le
    refine h.congr fun n ↦ ?_
    rw [hν n, integral_map (hmeas n).aemeasurable (by fun_prop)]

/-- **Yaglom's limit law, tails**: at mean `1` and finite variance `σ ^ 2 ≠ 0`, for every `x ≥ 0`,
`ℙ(Z n / n > x | Z n > 0) → exp (-2 x / σ ^ 2)`. Here `Z n` is the size of generation `n`. -/
theorem tendsto_cond_generationSize_div_gt {p : ℕ → ℝ} {σ x : ℝ}
    (hμ : ∀ k, μ.real {k} = p k) (hmean : HasSum (fun k : ℕ ↦ (k : ℝ) * p k) 1)
    (hvar : HasSum (fun k : ℕ ↦ (k : ℝ) * (k - 1) * p k) (σ ^ 2)) (hσ : σ ≠ 0) (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ ↦ ((offspringArrayLaw μ)[|{ω | 0 < generationSize n ω}]).real
      {ω | x < generationSize n ω / n}) atTop (𝓝 (Real.exp (-2 * x / σ ^ 2))) := by
  have hp : ∀ k, 0 ≤ p k := fun k ↦ hμ k ▸ measureReal_nonneg
  have hp1 : HasSum p 1 := hasSum_of_measureReal_singleton_eq hμ
  have hp0 := (apply_zero_ne_one_and_apply_one_ne_one hp hp1 hvar (pow_ne_zero 2 hσ)).1
  have hmeas : ∀ n : ℕ, Measurable fun ω ↦ (generationSize n ω : ℝ) / n := fun n ↦
    (measurable_from_nat (f := fun k : ℕ ↦ (k : ℝ) / n)).comp (measurable_generationSize n)
  have hr : 0 < 2 / σ ^ 2 := by positivity
  let ν : ℕ → ProbabilityMeasure ℝ := fun n ↦
    have := isProbabilityMeasure_cond_generationSize_pos μ hμ hp0 n
    ⟨((offspringArrayLaw μ)[|{ω | 0 < generationSize n ω}]).map
      (fun ω ↦ (generationSize n ω : ℝ) / n), Measure.isProbabilityMeasure_map
        (hmeas n).aemeasurable⟩
  let ν₀ : ProbabilityMeasure ℝ := ⟨expMeasure (2 / σ ^ 2), isProbabilityMeasure_expMeasure hr⟩
  have hconv : Tendsto ν atTop (𝓝 ν₀) :=
    tendsto_cond_generationSize_div_expMeasure μ hμ hmean hvar hσ ν fun _ ↦ rfl
  have hlim := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto hconv
    (E := Ioi x) (by
      rw [frontier_Ioi]
      exact (ProbabilityMeasure.null_iff_toMeasure_null ν₀ {x}).2 (expMeasure_singleton _ _))
  have h := NNReal.tendsto_coe.2 hlim
  simp only [← ProbabilityMeasure.measureReal_eq_coe_coeFn] at h
  have h0 : (ν₀ : Measure ℝ).real (Ioi x) = Real.exp (-(2 / σ ^ 2 * x)) :=
    measureReal_Ioi_expMeasure hr hx
  rw [h0] at h
  convert h using 2 with n
  · change _ = (Measure.map _ _).real (Ioi x)
    rw [map_measureReal_apply (hmeas n) measurableSet_Ioi]
    rfl
  · ring_nf

end Process

end GaltonWatson
