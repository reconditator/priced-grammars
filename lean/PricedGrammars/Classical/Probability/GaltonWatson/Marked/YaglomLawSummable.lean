/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.Distributions.Exponential
public import PricedGrammars.Classical.NonnegKernel.PerronDoeblin
public import PricedGrammars.Classical.NonnegKernel.Transpose
public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.KolmogorovExpansion
import PricedGrammars.Classical.NonnegKernel.PerronSummableSeries
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.YaglomLaw

/-!
# Yaglom's theorem at countably many types, with its pairings convergent

`MarkedGaltonWatson.tendsto_integral_cond_generationVector_critical` (Yaglom's theorem for a
critical marked branching process with countably many types) reads two real series over the
types: the pairings `⟨u, f i⟩ = Σ_S u_S·f i S` of the left eigenvector with the test functions,
and the curvature constant `B = Σ_S u_S·𝔉″_S(𝟙)[v, v]/2`. Both are `tsum`s in `ℝ`, which read `0`
on a divergent family. This module states, beside the limit, that both series converge: `u` is
normalised against the bounded Perron vector `v` (`Σ_S u_S v_S = 1`, `v` bounded below), so `u`
has finite total mass, and the summands are bounded multiples of `u_S` (the test functions are
bounded, and `𝔉″_S(𝟙)[v, v] ≤ (bd·sup v)²` under the bound `bd` on the number of children).

## Main results

* `MarkedGaltonWatson.summable_toReal_mul_hessianOne` — with the bound `bd` on the number of
  children, a bounded Perron vector `v` and `Σ_S u_S v_S = 1`, the series
  `Σ_S u_S·𝔉″_S(𝟙)[v, v]/2` converges.
* `MarkedGaltonWatson.summable_and_tendsto_integral_cond_generationVector_critical` — under the
  hypotheses of `MarkedGaltonWatson.tendsto_integral_cond_generationVector_critical`: the series
  `⟨u, f i⟩` (every `i`) and `B` converge, and
  `𝔼[Φ((⟨Z_n, f i⟩ / n)_i) | Z_n ≠ 0] → ∫ Φ(w (⟨u, f i⟩)_i) d(expMeasure B⁻¹)(w)`.

## Modeling decisions

* The objects and hypotheses are those of
  `MarkedGaltonWatson.tendsto_integral_cond_generationVector_critical`: `u` takes values in
  `[0, ∞]` and is read in `ℝ` by `toReal`; convergence of a series is `Summable`.

## Scope

* The convergence of `B` uses only the bound on the number of children, the bounded Perron vector
  and the normalisation `Σ_S u_S v_S = 1`; that of `⟨u, f i⟩` uses only the normalisation against
  the bounded Perron vector and the bounds `0 ≤ f i ≤ F`. The limit is the one of
  `MarkedGaltonWatson.tendsto_integral_cond_generationVector_critical`, with its hypotheses.

## Tags

multitype branching process, countably many types, Yaglom's theorem, summability
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace MarkedGaltonWatson

variable {V : Type*} {P : V → Type*} [∀ R, MeasurableSpace (P R)] {c : ∀ R, P R → V →₀ ℕ}
  {μ : ∀ R, Measure (P R)} [∀ R, IsProbabilityMeasure (μ R)]

/-- With the bound `bd` on the number of children, a bounded Perron vector `v` of the mean kernel
and `Σ_S u_S v_S = 1`, the series `B = Σ_S u_S·𝔉″_S(𝟙)[v, v]/2` converges. -/
theorem summable_toReal_mul_hessianOne [Countable V] (hc : MeasurableChildren c) {bd : ℕ}
    (hbd : ∀ R x, (c R x).degree ≤ bd)
    (Pv : (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)).BoundedPerronVector)
    {u : V → ℝ≥0∞} (huv : ∑' R, u R * Pv.vec R = 1) :
    Summable fun S => (u S).toReal * hessianOne c μ (fun T => (Pv.vec T).toReal) S / 2 := by
  obtain ⟨b, hb⟩ := Pv.upper
  have hv0 : ∀ T, 0 ≤ (Pv.vec T).toReal := fun T => ENNReal.toReal_nonneg
  have hvb : ∀ T, (Pv.vec T).toReal ≤ b := fun T =>
    ENNReal.toReal_le_of_le_ofReal b.coe_nonneg (by simpa using hb T)
  have h := Pv.summable_toReal_mul_of_tsum_mul_eq_one huv
    (y := fun S => hessianOne c μ (fun T => (Pv.vec T).toReal) S) (B := ((bd : ℝ) * b) ^ 2)
    fun S => by
      rw [abs_of_nonneg (hessianOne_nonneg hv0 S)]
      exact hessianOne_le hc hbd hv0 hvb S
  exact h.div_const 2

/-- **Yaglom's theorem at countably many types, with its pairings convergent.** Under the hypotheses
of Kolmogorov's estimate for a marked branching process (countably many types, offspring vectors of
degree at most `bd`, a bounded Perron vector `v` of the mean kernel `M` at eigenvalue `1`, a Doeblin
condition for `M`, a finishing floor, and `u` with `uM = u` and `⟨u, v⟩ = 1`), with `Z_n` the
generation vector, for finitely many bounded test functions `f i ≥ 0` on the types and every root
type `R`, the series `⟨u, f i⟩ = Σ_S u_S·f i S` (every `i`) and `B = Σ_S u_S·𝔉″_S(𝟙)[v, v]/2`
converge, and for every bounded continuous `Φ`,
`𝔼[Φ((⟨Z_n, f i⟩ / n)_i) | Z_n ≠ 0] → ∫ Φ(w (⟨u, f i⟩)_i) d(expMeasure B⁻¹)(w)`. -/
theorem summable_and_tendsto_integral_cond_generationVector_critical [Countable V]
    (hc : MeasurableChildren c) {bd : ℕ} (hbd : ∀ R x, (c R x).degree ≤ bd)
    (Pv : (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)).BoundedPerronVector)
    (hρ : Pv.radius = 1) {n₀ : ℕ} {c₀ : ℝ≥0∞} {𝔡 : PMF V}
    (hD : (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)).IsDoeblin n₀ c₀ 𝔡)
    (hfloor : ∃ (m : ℕ) (q : ℝ≥0∞), 0 < q ∧ ∀ R, q ≤ (weightedGenFun c μ 1)^[m] 0 R)
    {u : V → ℝ≥0∞}
    (hu : (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)).transpose • u = u)
    (huv : ∑' R, u R * Pv.vec R = 1) (R : V) {ι : Type*} [Finite ι] {f : ι → V → ℝ}
    (hf0 : ∀ i S, 0 ≤ f i S) {F : ℝ} (hfF : ∀ i S, f i S ≤ F)
    (Φ : BoundedContinuousFunction (ι → ℝ) ℝ) :
    (∀ i, Summable fun S => (u S).toReal * f i S) ∧
    (Summable fun S => (u S).toReal * hessianOne c μ (fun T => (Pv.vec T).toReal) S / 2) ∧
    Tendsto (fun n : ℕ => ∫ ω, Φ (fun i => ((generationVector c n R ω).sum
        fun S k => (k : ℝ) * f i S) / n) ∂(markArrayLaw μ)[|{ω | generation c n R ω ≠ ∅}])
      atTop (𝓝 (∫ w, Φ (w • fun i => ∑' S, (u S).toReal * f i S)
        ∂(expMeasure (∑' S, (u S).toReal *
          hessianOne c μ (fun T => (Pv.vec T).toReal) S / 2)⁻¹))) :=
  ⟨fun i => Pv.summable_toReal_mul_of_tsum_mul_eq_one huv (B := F) fun S => by
      rw [abs_of_nonneg (hf0 i S)]; exact hfF i S,
    summable_toReal_mul_hessianOne hc hbd Pv huv,
    tendsto_integral_cond_generationVector_critical hc hbd Pv hρ hD hfloor hu huv R hf0 hfF Φ⟩

end MarkedGaltonWatson
