/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.PerronDoeblin
public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.ManyToOne
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegKernel.PerronSummableSeries
import PricedGrammars.Classical.Probability.GaltonWatson.KestenStigumVariance
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.AdditiveMartingale
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.FixedPointDichotomy
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.KestenStigumDirection

/-!
# Harris's variance series at countably many types: its terms converge and `W ∈ L²`

For the marked branching process of `MarkedGaltonWatson.markArrayLaw` with countably many types,
`MarkedGaltonWatson.hasSum_variance_limitProcess_sum_generation_div` sums Harris's series
`∑_k ρ^{-2(k+1)} ∑_T M ^ k (R₀, T) σ²_T` to the variance of the limit `W` of the additive
martingale `⟨Z_n, v⟩ / ρ ^ n`. Both the inner sums and the variance are real readings that take a
junk value `0` off their domain (a non-summable family, a `W` outside `L²`). This module proves,
under the same hypotheses, that each inner sum is a summable series and that `W` is
square-integrable, and states the three facts together.

## Main results

* `MarkedGaltonWatson.memLp_limitProcess_sum_generation_div` — for a finite eigenvector
  `M • v = ρ • v` with `1 < ρ < ∞` and the second-moment bound
  `∫ ⟨c, v⟩² dμ_R ≤ (ρ v_R)² + K v_R` with one finite `K`, the limit `W` of the additive
  martingale is in `L²`.
* `MarkedGaltonWatson.summable_pow_apply_mul_variance_offspring` — under offspring counts at most
  `bd` and a bounded Perron vector with a finite eigenvalue, every inner series
  `T ↦ M ^ k (R₀, T) σ²_T` is summable, at every `k` and every root type `R₀`.
* `MarkedGaltonWatson.harris_variance_sum_generation_div_summable` — Harris's variance formula
  stated whole: under offspring counts at most `bd` and a bounded Perron vector with `ρ > 1`,
  every inner series is summable, `W ∈ L²`, and `Var W` is the sum of the series.

## Modeling decisions

* The objects are those of `MarkedGaltonWatson.hasSum_variance_limitProcess_sum_generation_div`:
  `W` is `MeasureTheory.Filtration.limitProcess` of the real martingale
  `(⟨Z_n, v⟩ / ρ ^ n).toReal`, `σ²_T` is `(∫ ⟨c_x, v⟩² dμ_T).toReal - (ρ v_T).toReal ^ 2`, the
  variance of `⟨c_x, v⟩` under `μ_T` (its mean is `ρ v_T`), and `M ^ k (R₀, T)` is read through
  `toReal`.
* Square-integrability is `MeasureTheory.MemLp W 2`, so the real variance is the variance of a
  square-integrable variable and not its junk value.
* The inner series is bounded termwise by a constant times `M ^ k (R₀, T)`, whose row is finite
  because the Perron vector is bounded below and its eigenvalue is finite
  (`NonnegKernel.BoundedPerronVector.summable_toReal_pow_apply_mul`).

## Scope

* The summability and the combined statement assume offspring counts at most `bd` and a bounded
  Perron vector, the hypotheses of the variance formula; the second-moment form of the offspring
  condition is covered only by the square-integrability statement.
* `ρ > 1` is assumed for `W ∈ L²` and for the formula; the critical and subcritical regimes are not
  treated here.

## References

* T. E. Harris, *The Theory of Branching Processes*, Springer, 1963.

## Tags

branching process, Harris's theorem, variance, square-integrable, summable, countably many types
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace MarkedGaltonWatson

universe u v

variable {V : Type u} {P : V → Type v} [∀ R, MeasurableSpace (P R)] {c : ∀ R, P R → V →₀ ℕ}
  (μ : ∀ R, Measure (P R)) [∀ R, IsProbabilityMeasure (μ R)]

/-- **The limit of the additive martingale is square-integrable**: for a finite eigenvector
`M • v = ρ • v` with `1 < ρ < ∞` and the second-moment bound `∫ ⟨c, v⟩² dμ_R ≤ (ρ v_R)² + K v_R`
with `K < ∞`, the limit `W` of `⟨Z_n, v⟩ / ρ ^ n` from `R₀` is in `L²`. Here `M` is the mean kernel
and every `μ R` is a probability law. -/
theorem memLp_limitProcess_sum_generation_div [Countable V] (hc : MeasurableChildren c)
    {v : V → ℝ≥0∞} {ρ K : ℝ≥0∞}
    (hv : MultitypeGaltonWatson.meanKernel (offspringLaw c μ) • v = ρ • v)
    (hvtop : ∀ S, v S ≠ ⊤)
    (h2 : ∀ R, ∫⁻ x, (∑' S, (c R x S : ℝ≥0∞) * v S) ^ 2 ∂μ R ≤ (ρ * v R) ^ 2 + K * v R)
    (hK : K ≠ ⊤) (hρ1 : 1 < ρ) (hρtop : ρ ≠ ⊤) (R₀ : V) :
    MemLp (filtration.limitProcess
      (fun n ω => ((∑ x ∈ generation c n R₀ ω, v (typeAt R₀ x)) / ρ ^ n).toReal)
      (markArrayLaw μ)) 2 (markArrayLaw μ) :=
  Filtration.memLp_limitProcess_of_integral_sq_le
    (memLp_sum_generation_div μ hc hv hvtop h2 hK hρ1 hρtop R₀)
    (integral_sq_sum_generation_div_le μ hc hv hvtop h2 hK hρ1 hρtop R₀)

/-- **The inner series of Harris's variance series are summable**: under offspring counts at most
`bd` and a bounded Perron vector `v` with a finite eigenvalue, at every `k` and every root type `R₀`
the series `∑_T M ^ k (R₀, T) σ²_T`, `σ²_T` the variance of `⟨c_x, v⟩` under `μ_T`, is summable.
Here `M` is the mean kernel and every `μ R` is a probability law. -/
theorem summable_pow_apply_mul_variance_offspring [Countable V] (hc : MeasurableChildren c)
    {bd : ℕ} (hbd : ∀ R x, (c R x).degree ≤ bd)
    (Pf : (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)).BoundedPerronVector)
    (hρ : Pf.radius ≠ ⊤) (k : ℕ) (R₀ : V) :
    Summable fun T => ((MultitypeGaltonWatson.meanKernel (offspringLaw c μ) ^ k) R₀ T).toReal *
      ((∫⁻ x, (∑' S, (c T x S : ℝ≥0∞) * Pf.vec S) ^ 2 ∂μ T).toReal -
        (Pf.radius * Pf.vec T).toReal ^ 2) := by
  obtain ⟨b, hvb⟩ := Pf.upper
  have hs : ∀ T, ∫⁻ x, (∑' S, (c T x S : ℝ≥0∞) * Pf.vec S) ^ 2 ∂μ T ≤
      ((bd : ℝ≥0∞) ^ 1 * b) ^ 2 := fun T => by
    rw [← lintegral_sq_sum_generation_one μ hc Pf.vec T]
    exact lintegral_le_const (ae_of_all _ fun ω => by
      gcongr; exact sum_generation_le_pow_mul hbd hvb 1 T ω)
  have hK : ((bd : ℝ≥0∞) ^ 1 * b) ^ 2 ≠ ⊤ := by finiteness
  have hρb : Pf.radius * b ≠ ⊤ := ENNReal.mul_ne_top hρ ENNReal.coe_ne_top
  refine Pf.summable_toReal_pow_apply_mul hρ k R₀
    (B := (((bd : ℝ≥0∞) ^ 1 * b) ^ 2).toReal + (Pf.radius * b).toReal ^ 2) fun T => ?_
  have hx := ENNReal.toReal_mono hK (hs T)
  have hy : (Pf.radius * Pf.vec T).toReal ^ 2 ≤ (Pf.radius * b).toReal ^ 2 :=
    pow_le_pow_left₀ ENNReal.toReal_nonneg
      (ENNReal.toReal_mono hρb (mul_le_mul_right (hvb T) _)) 2
  have h0 : 0 ≤ (∫⁻ x, (∑' S, (c T x S : ℝ≥0∞) * Pf.vec S) ^ 2 ∂μ T).toReal :=
    ENNReal.toReal_nonneg
  have h0' : 0 ≤ (Pf.radius * Pf.vec T).toReal ^ 2 := sq_nonneg _
  rw [abs_le]
  constructor <;> linarith

/-- **Harris's variance formula at countably many types, stated whole**: under offspring counts at
most `bd` and a bounded Perron vector `M • v = ρ • v` with `ρ > 1`, from the root type `R₀`, every
inner series `∑_T M ^ k (R₀, T) σ²_T` is summable (`σ²_T` the variance of `⟨c_x, v⟩` under `μ_T`),
the limit `W` of the additive martingale `⟨Z_n, v⟩ / ρ ^ n` is square-integrable, and
`Var W = ∑_k ρ^{-2(k+1)} ∑_T M ^ k (R₀, T) σ²_T`, the series converging. Here `M` is the mean kernel
and every `μ R` is a probability law. -/
theorem harris_variance_sum_generation_div_summable [Countable V] (hc : MeasurableChildren c)
    {bd : ℕ} (hbd : ∀ R x, (c R x).degree ≤ bd)
    (Pf : (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)).BoundedPerronVector)
    (hρ1 : 1 < Pf.radius) (R₀ : V) :
    (∀ k : ℕ, Summable fun T =>
      ((MultitypeGaltonWatson.meanKernel (offspringLaw c μ) ^ k) R₀ T).toReal *
        ((∫⁻ x, (∑' S, (c T x S : ℝ≥0∞) * Pf.vec S) ^ 2 ∂μ T).toReal -
          (Pf.radius * Pf.vec T).toReal ^ 2)) ∧
    MemLp (filtration.limitProcess
      (fun n ω => ((∑ x ∈ generation c n R₀ ω, Pf.vec (typeAt R₀ x)) / Pf.radius ^ n).toReal)
      (markArrayLaw μ)) 2 (markArrayLaw μ) ∧
    HasSum (fun k => (∑' T, ((MultitypeGaltonWatson.meanKernel (offspringLaw c μ) ^ k) R₀
        T).toReal * ((∫⁻ x, (∑' S, (c T x S : ℝ≥0∞) * Pf.vec S) ^ 2 ∂μ T).toReal -
          (Pf.radius * Pf.vec T).toReal ^ 2)) / Pf.radius.toReal ^ (2 * (k + 1)))
      (Var[filtration.limitProcess
        (fun n ω => ((∑ x ∈ generation c n R₀ ω, Pf.vec (typeAt R₀ x)) / Pf.radius ^ n).toReal)
        (markArrayLaw μ); markArrayLaw μ]) := by
  have : Nonempty V := ⟨R₀⟩
  have hρtop := radius_ne_top_of_degree_le μ hc hbd Pf
  obtain ⟨a, ha, hva⟩ := Pf.lower
  obtain ⟨b, hvb⟩ := Pf.upper
  refine ⟨fun k => summable_pow_apply_mul_variance_offspring μ hc hbd Pf hρtop k R₀,
    memLp_limitProcess_sum_generation_div μ hc Pf.eq Pf.vec_ne_top
      (lintegral_sq_sum_le_of_degree_le μ hbd (ENNReal.coe_pos.2 ha) ENNReal.coe_ne_top hva hvb
        Pf.radius)
      (ENNReal.div_ne_top (by finiteness) (by exact_mod_cast ha.ne')) hρ1 hρtop R₀,
    hasSum_variance_limitProcess_sum_generation_div μ hc hbd Pf hρ1 R₀⟩

end MarkedGaltonWatson
