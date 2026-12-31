/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.PerronDoeblin
public import PricedGrammars.Classical.NonnegKernel.Transpose
public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.ManyToOne
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Analysis.ENNRealScheffe
import PricedGrammars.Classical.Analysis.ENNRealSeries
import PricedGrammars.Classical.Probability.GaltonWatson.KestenStigumVariance
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.AdditiveMartingale
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.FixedPointDichotomy
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.KestenStigumDirection

/-!
# The direction of Kesten–Stigum's limit in the weighted `ℓ¹` norm

For the marked branching process of `MarkedGaltonWatson.markArrayLaw` with countably many types
and offspring counts at most `bd`, a bounded Perron vector `M • v = ρ • v` of the mean kernel `M`
with `ρ > 1` (`0 < inf v ≤ sup v < ∞`), a Doeblin condition on `M` and a left eigenvector
`Mᵀ • u = ρ • u` normalised by `⟨u, v⟩ = 1`, the normalised generation `Z_n / ρ ^ n` converges
to `W u` in the `ℓ¹` norm over the types weighted by `v`:
`∑_S v(S) |Z_n(S) / ρ ^ n - W u(S)| → 0`, almost surely and in mean square. Here `W` is the limit
of the additive martingale `⟨Z_n, v⟩ / ρ ^ n`. The coordinatewise and test-function forms are
`MarkedGaltonWatson.ae_tendsto_generationVector_div` and
`MarkedGaltonWatson.ae_tendsto_sum_generation_div`.

## Main results

* `MarkedGaltonWatson.tsum_generationVector_mul` — pairing the generation vector with a function
  is the sum of the function over the nodes of the generation.
* `MarkedGaltonWatson.ae_tendsto_tsum_mul_abs_generationVector_div_sub` — under the hypotheses
  above, almost surely `∑_S v(S) |Z_n(S) / ρ ^ n - W u(S)| → 0`.
* `MarkedGaltonWatson.tendsto_lintegral_sq_tsum_mul_abs_generationVector_div_sub` — under the
  same hypotheses, `𝔼[(∑_S v(S) |Z_n(S) / ρ ^ n - W u(S)|)²] → 0`.
* `MarkedGaltonWatson.ae_tendsto_tsum_mul_ofReal_sub_generationVector_div` — under the same
  hypotheses, almost surely the negative parts `∑_S v(S) (W u(S) - Z_n(S) / ρ ^ n)⁺` tend to
  `0`.
* `MarkedGaltonWatson.tsum_mul_ofReal_generationVector_div`,
  `MarkedGaltonWatson.tsum_mul_ofReal_mul_toReal`, `ENNReal.mul_ofReal_abs_sub_eq`,
  `ENNReal.add_sq_le_two_mul_sq_add` — the identities and the inequality the proofs read:
  `∑_S v(S) Z_n(S) / ρ ^ n = ⟨Z_n, v⟩ / ρ ^ n`, `∑_S v(S) w u(S) = w`, `|x - y|` in `[0, ∞]`,
  and `(a + b)² ≤ 2 a² + 2 b²`.

## Modeling decisions

* The weighted `ℓ¹` distance is computed in `[0, ∞]` as `∑' S, v S * ENNReal.ofReal |…|`, so no
  summability side condition is hidden in the statement; `Z_n(S)` is
  `MarkedGaltonWatson.generationVector` read in `ℝ`, `W` is
  `MeasureTheory.Filtration.limitProcess` of the additive martingale, and `ρ`, `v` are the fields
  of `NonnegKernel.BoundedPerronVector`.
* The weights `v` lie between two positive constants (the fields
  `NonnegKernel.BoundedPerronVector.lower`, `NonnegKernel.BoundedPerronVector.upper` of the Perron
  vector), so the weighted distance is within constant factors of the unweighted `ℓ¹` distance.
* The route: `∑_S v(S) Z_n(S) / ρ ^ n` is the additive martingale, which converges to `W`, and
  `∑_S v(S) W u(S) = W`; with the coordinatewise convergence, Scheffé's lemma for series gives
  the almost sure statement, and the negative parts are dominated by `W`, which has a finite
  second moment.

## Scope

* Only the regime `ρ > 1`, bounded offspring counts and a Doeblin condition are treated (the
  hypotheses of the coordinatewise direction); the second-moment form of the offspring condition
  is not covered.
* No uniform-in-type relative statement (`Z_n(S) / (ρ ^ n u(S)) → W` uniformly in `S`) is made.

## References

* H. Kesten, B. P. Stigum, *A limit theorem for multidimensional Galton–Watson processes*,
  Ann. Math. Statist. 37 (1966).
* K. B. Athreya, P. E. Ney, *Branching Processes*, Springer, 1972, chapter V.

## Tags

branching process, Kesten–Stigum theorem, type direction, Scheffé's lemma, total variation,
countably many types
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal NNReal

namespace ENNReal

variable {α : Type*}

/-- `(a + b)² ≤ 2 a² + 2 b²` in `[0, ∞]`. -/
theorem add_sq_le_two_mul_sq_add (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · simp
  rcases eq_or_ne b ⊤ with rfl | hb
  · simp
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  norm_cast
  rw [← NNReal.coe_le_coe]
  push_cast
  nlinarith [sq_nonneg ((a : ℝ) - b)]

/-- For nonnegative reals, `w |x - y|` in `[0, ∞]` is `(w x - w y) + (w y - w x)`, at a finite
`w`. -/
theorem mul_ofReal_abs_sub_eq {w : ℝ≥0∞} (hw : w ≠ ∞) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    w * ENNReal.ofReal |x - y| =
      (w * ENNReal.ofReal x - w * ENNReal.ofReal y) +
        (w * ENNReal.ofReal y - w * ENNReal.ofReal x) := by
  have h : ENNReal.ofReal |x - y| = (ENNReal.ofReal x - ENNReal.ofReal y) +
      (ENNReal.ofReal y - ENNReal.ofReal x) := by
    rw [← ENNReal.ofReal_sub _ hy, ← ENNReal.ofReal_sub _ hx]
    rcases le_total x y with hxy | hxy
    · rw [abs_of_nonpos (sub_nonpos.2 hxy), ENNReal.ofReal_of_nonpos (sub_nonpos.2 hxy),
        zero_add, neg_sub]
    · rw [abs_of_nonneg (sub_nonneg.2 hxy), ENNReal.ofReal_of_nonpos (sub_nonpos.2 hxy),
        add_zero]
  rw [h, mul_add, ENNReal.mul_sub fun _ _ => hw, ENNReal.mul_sub fun _ _ => hw]

end ENNReal

namespace MarkedGaltonWatson

universe u v

variable {V : Type u} {P : V → Type v} [∀ R, MeasurableSpace (P R)] {c : ∀ R, P R → V →₀ ℕ}
  (μ : ∀ R, Measure (P R)) [∀ R, IsProbabilityMeasure (μ R)]

omit [∀ R, MeasurableSpace (P R)] in
/-- **Pairing the generation vector with a function**: `∑_S Z_n(S) f(S)` is the sum of `f` over
the types of the nodes of generation `n`. -/
theorem tsum_generationVector_mul (n : ℕ) (R₀ : V) (ω : Sample P) (f : V → ℝ≥0∞) :
    ∑' S, (generationVector c n R₀ ω S : ℝ≥0∞) * f S =
      ∑ x ∈ generation c n R₀ ω, f (typeAt R₀ x) := by
  classical
  simp_rw [← sum_generation_indicator_eq, Finset.sum_mul]
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [Set.indicator_apply]

omit [∀ R, MeasurableSpace (P R)] in
/-- The normalised generation vector paired with `v` is the additive martingale's term:
`∑_S v(S) Z_n(S) / ρ ^ n = ⟨Z_n, v⟩ / ρ ^ n`, at a finite nonzero `ρ`. -/
theorem tsum_mul_ofReal_generationVector_div (v : V → ℝ≥0∞) {ρ : ℝ≥0∞} (hρ0 : ρ ≠ 0)
    (hρtop : ρ ≠ ⊤) (n : ℕ) (R₀ : V) (ω : Sample P) :
    ∑' S, v S * ENNReal.ofReal ((generationVector c n R₀ ω S : ℝ) / ρ.toReal ^ n) =
      (∑ x ∈ generation c n R₀ ω, v (typeAt R₀ x)) / ρ ^ n := by
  have hρr : 0 < ρ.toReal := ENNReal.toReal_pos hρ0 hρtop
  have hterm : ∀ S, v S * ENNReal.ofReal ((generationVector c n R₀ ω S : ℝ) / ρ.toReal ^ n) =
      (generationVector c n R₀ ω S : ℝ≥0∞) * v S * (ρ ^ n)⁻¹ := fun S => by
    rw [ENNReal.ofReal_div_of_pos (pow_pos hρr n), ENNReal.ofReal_natCast,
      ← ENNReal.toReal_pow, ENNReal.ofReal_toReal (ENNReal.pow_ne_top hρtop), div_eq_mul_inv]
    ring
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_right, tsum_generationVector_mul, div_eq_mul_inv]

/-- `∑_S v(S) w u(S) = w` for `⟨u, v⟩ = 1`, `u` finite, in `[0, ∞]`, both sides being `0` when
`w < 0`. -/
theorem tsum_mul_ofReal_mul_toReal {u w : V → ℝ≥0∞} (hut : ∀ S, u S ≠ ⊤)
    (huw : ∑' S, u S * w S = 1) (x : ℝ) :
    ∑' S, w S * ENNReal.ofReal (x * (u S).toReal) = ENNReal.ofReal x := by
  have hterm : ∀ S, w S * ENNReal.ofReal (x * (u S).toReal) =
      ENNReal.ofReal x * (u S * w S) := fun S => by
    rw [ENNReal.ofReal_mul' ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hut S)]
    ring
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_left, huw, mul_one]

/-- **The type direction in the weighted `ℓ¹` norm, almost surely** (Kesten–Stigum's direction at
countably many types under a Doeblin condition): under offspring counts at most `bd`, a bounded
Perron vector `M • v = ρ • v` with `ρ > 1`, a Doeblin condition and a left eigenvector
`Mᵀ • u = ρ • u` with `⟨u, v⟩ = 1`, almost surely `∑_S v(S) |Z_n(S) / ρ ^ n - W u(S)| → 0`, `W` the
limit of the additive martingale. Here `M` is the mean kernel and every `μ R` is a probability law.
-/
theorem ae_tendsto_tsum_mul_abs_generationVector_div_sub [Countable V]
    (hc : MeasurableChildren c) {bd : ℕ} (hbd : ∀ R x, (c R x).degree ≤ bd)
    (Pf : (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)).BoundedPerronVector)
    (hρ1 : 1 < Pf.radius) {nD : ℕ} {cD : ℝ≥0∞} {𝔡 : PMF V}
    (hD : (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)).IsDoeblin nD cD 𝔡)
    {u : V → ℝ≥0∞}
    (hu : (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)).transpose • u = Pf.radius • u)
    (huv : ∑' S, u S * Pf.vec S = 1) (R₀ : V) :
    ∀ᵐ ω ∂markArrayLaw μ, Tendsto (fun n => ∑' S, Pf.vec S * ENNReal.ofReal
      |(generationVector c n R₀ ω S : ℝ) / Pf.radius.toReal ^ n - filtration.limitProcess
        (fun n ω => ((∑ x ∈ generation c n R₀ ω, Pf.vec (typeAt R₀ x)) / Pf.radius ^ n).toReal)
        (markArrayLaw μ) ω * (u S).toReal|) atTop (𝓝 0) := by
  have : Nonempty V := ⟨R₀⟩
  have hρtop := radius_ne_top_of_degree_le μ hc hbd Pf
  have hρ0 : Pf.radius ≠ 0 := (zero_lt_one.trans hρ1).ne'
  have hρr : 0 < Pf.radius.toReal := ENNReal.toReal_pos hρ0 hρtop
  obtain ⟨a', ha', hva'⟩ := Pf.lower
  have hut : ∀ S, u S ≠ ⊤ := fun S => ENNReal.ne_top_of_tsum_ne_top
    (tsum_ne_top_of_tsum_mul_eq_one (ENNReal.coe_pos.2 ha') hva' huv) S
  filter_upwards [ae_tendsto_generationVector_div μ hc hbd Pf hρ1 hD hu huv R₀,
    ae_tendsto_limitProcess_sum_generation_div μ hc Pf.eq Pf.vec_ne_top hρ0 hρtop R₀]
    with ω hdir hW
  set W := filtration.limitProcess
    (fun n ω => ((∑ x ∈ generation c n R₀ ω, Pf.vec (typeAt R₀ x)) / Pf.radius ^ n).toReal)
    (markArrayLaw μ) ω
  have hW0 : 0 ≤ W := ge_of_tendsto' hW fun n => ENNReal.toReal_nonneg
  have hx0 : ∀ n S, 0 ≤ (generationVector c n R₀ ω S : ℝ) / Pf.radius.toReal ^ n :=
    fun n S => by positivity
  have hy0 : ∀ S, 0 ≤ W * (u S).toReal := fun S => mul_nonneg hW0 ENNReal.toReal_nonneg
  set f : ℕ → V → ℝ≥0∞ := fun n S =>
    Pf.vec S * ENNReal.ofReal ((generationVector c n R₀ ω S : ℝ) / Pf.radius.toReal ^ n)
  set g : V → ℝ≥0∞ := fun S => Pf.vec S * ENNReal.ofReal (W * (u S).toReal)
  have hg : ∑' S, g S = ENNReal.ofReal W := tsum_mul_ofReal_mul_toReal hut huv W
  have hsum : Tendsto (fun n => ∑' S, f n S) atTop (𝓝 (∑' S, g S)) := by
    rw [hg]
    refine (ENNReal.tendsto_ofReal hW).congr fun n => ?_
    simp only [f]
    rw [tsum_mul_ofReal_generationVector_div Pf.vec hρ0 hρtop, ENNReal.ofReal_toReal
      (ENNReal.div_ne_top (ENNReal.sum_ne_top.2 fun _ _ => Pf.vec_ne_top _) (pow_ne_zero _ hρ0))]
  have hlim : ∀ S, Tendsto (fun n => f n S) atTop (𝓝 (g S)) := fun S =>
    ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal (hdir S)) (Or.inr (Pf.vec_ne_top S))
  have h := ENNReal.tendsto_tsum_tsub_add_tsub_of_tendsto_tsum (hg ▸ ENNReal.ofReal_ne_top) hsum
    hlim
  refine h.congr fun n => tsum_congr fun S => ?_
  exact (ENNReal.mul_ofReal_abs_sub_eq (Pf.vec_ne_top S) (hx0 n S) (hy0 S)).symm

/-- **The negative parts vanish almost surely**: under offspring counts at most `bd`, a bounded
Perron vector `M • v = ρ • v` with `ρ > 1`, a Doeblin condition and a left eigenvector
`Mᵀ • u = ρ • u` with `⟨u, v⟩ = 1`, almost surely `∑_S v(S) (W u(S) - Z_n(S) / ρ ^ n)⁺ → 0`, the
positive parts read in `[0, ∞]`. Here `M` is the mean kernel, `W` the limit of the additive
martingale, and every `μ R` is a probability law. -/
theorem ae_tendsto_tsum_mul_ofReal_sub_generationVector_div [Countable V]
    (hc : MeasurableChildren c) {bd : ℕ} (hbd : ∀ R x, (c R x).degree ≤ bd)
    (Pf : (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)).BoundedPerronVector)
    (hρ1 : 1 < Pf.radius) {nD : ℕ} {cD : ℝ≥0∞} {𝔡 : PMF V}
    (hD : (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)).IsDoeblin nD cD 𝔡)
    {u : V → ℝ≥0∞}
    (hu : (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)).transpose • u = Pf.radius • u)
    (huv : ∑' S, u S * Pf.vec S = 1) (R₀ : V) :
    ∀ᵐ ω ∂markArrayLaw μ, Tendsto (fun n => ∑' S, (Pf.vec S * ENNReal.ofReal
      (filtration.limitProcess
        (fun n ω => ((∑ x ∈ generation c n R₀ ω, Pf.vec (typeAt R₀ x)) / Pf.radius ^ n).toReal)
        (markArrayLaw μ) ω * (u S).toReal) - Pf.vec S *
          ENNReal.ofReal ((generationVector c n R₀ ω S : ℝ) / Pf.radius.toReal ^ n)))
      atTop (𝓝 0) := by
  obtain ⟨a', ha', hva'⟩ := Pf.lower
  have hut : ∀ S, u S ≠ ⊤ := fun S => ENNReal.ne_top_of_tsum_ne_top
    (tsum_ne_top_of_tsum_mul_eq_one (ENNReal.coe_pos.2 ha') hva' huv) S
  filter_upwards [ae_tendsto_generationVector_div μ hc hbd Pf hρ1 hD hu huv R₀] with ω hdir
  set W := filtration.limitProcess
    (fun n ω => ((∑ x ∈ generation c n R₀ ω, Pf.vec (typeAt R₀ x)) / Pf.radius ^ n).toReal)
    (markArrayLaw μ) ω
  have hg : ∑' S, Pf.vec S * ENNReal.ofReal (W * (u S).toReal) ≠ ⊤ := by
    rw [tsum_mul_ofReal_mul_toReal hut huv W]; exact ENNReal.ofReal_ne_top
  have h := ENNReal.tendsto_tsum_of_dominated_convergence hg
    (Eventually.of_forall fun n S => tsub_le_self)
    (fun S => ENNReal.Tendsto.sub tendsto_const_nhds
      (ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal (hdir S)) (Or.inr (Pf.vec_ne_top S)))
      (Or.inl (ENNReal.mul_ne_top (Pf.vec_ne_top S) ENNReal.ofReal_ne_top)))
  simpa using h

/-- **The type direction in the weighted `ℓ¹` norm, in mean square** (Kesten–Stigum's direction at
countably many types under a Doeblin condition): under offspring counts at most `bd`, a bounded
Perron vector `M • v = ρ • v` with `ρ > 1`, a Doeblin condition and a left eigenvector
`Mᵀ • u = ρ • u` with `⟨u, v⟩ = 1`, `𝔼[(∑_S v(S) |Z_n(S) / ρ ^ n - W u(S)|)²] → 0`, `W` the limit of
the additive martingale. Here `M` is the mean kernel and every `μ R` is a probability law. -/
theorem tendsto_lintegral_sq_tsum_mul_abs_generationVector_div_sub [Countable V]
    (hc : MeasurableChildren c) {bd : ℕ} (hbd : ∀ R x, (c R x).degree ≤ bd)
    (Pf : (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)).BoundedPerronVector)
    (hρ1 : 1 < Pf.radius) {nD : ℕ} {cD : ℝ≥0∞} {𝔡 : PMF V}
    (hD : (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)).IsDoeblin nD cD 𝔡)
    {u : V → ℝ≥0∞}
    (hu : (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)).transpose • u = Pf.radius • u)
    (huv : ∑' S, u S * Pf.vec S = 1) (R₀ : V) :
    Tendsto (fun n => ∫⁻ ω, (∑' S, Pf.vec S * ENNReal.ofReal
      |(generationVector c n R₀ ω S : ℝ) / Pf.radius.toReal ^ n - filtration.limitProcess
        (fun n ω => ((∑ x ∈ generation c n R₀ ω, Pf.vec (typeAt R₀ x)) / Pf.radius ^ n).toReal)
        (markArrayLaw μ) ω * (u S).toReal|) ^ 2 ∂markArrayLaw μ) atTop (𝓝 0) := by
  have : Nonempty V := ⟨R₀⟩
  have hρtop := radius_ne_top_of_degree_le μ hc hbd Pf
  have hρ0 : Pf.radius ≠ 0 := (zero_lt_one.trans hρ1).ne'
  obtain ⟨a', ha', hva'⟩ := Pf.lower
  obtain ⟨b', hvb'⟩ := Pf.upper
  have hut : ∀ S, u S ≠ ⊤ := fun S => ENNReal.ne_top_of_tsum_ne_top
    (tsum_ne_top_of_tsum_mul_eq_one (ENNReal.coe_pos.2 ha') hva' huv) S
  have h2 := lintegral_sq_sum_le_of_degree_le μ hbd (ENNReal.coe_pos.2 ha') ENNReal.coe_ne_top
    hva' hvb' Pf.radius
  have hK : ((bd : ℝ≥0∞) * b') ^ 2 / (a' : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.div_ne_top (by finiteness) (by exact_mod_cast ha'.ne')
  set W := filtration.limitProcess
    (fun n ω => ((∑ x ∈ generation c n R₀ ω, Pf.vec (typeAt R₀ x)) / Pf.radius ^ n).toReal)
    (markArrayLaw μ)
  set Wn : ℕ → Sample P → ℝ := fun n ω =>
    ((∑ x ∈ generation c n R₀ ω, Pf.vec (typeAt R₀ x)) / Pf.radius ^ n).toReal
  set x : ℕ → Sample P → V → ℝ := fun n ω S =>
    (generationVector c n R₀ ω S : ℝ) / Pf.radius.toReal ^ n
  set A : ℕ → Sample P → ℝ≥0∞ := fun n ω => ∑' S, (Pf.vec S * ENNReal.ofReal (W ω * (u S).toReal)
    - Pf.vec S * ENNReal.ofReal (x n ω S))
  have hWnm : ∀ m, Measurable (Wn m) := fun m =>
    ((measurable_sum_generation_div hc m R₀).mono (filtration.le m) le_rfl).ennreal_toReal
  have hWm : Measurable W := (Filtration.stronglyMeasurable_limitProcess.mono
    (iSup_le fun n => filtration.le n)).measurable
  have hxm : ∀ n S, Measurable fun ω => x n ω S := fun n S => by
    simp only [x]
    simp_rw [← toReal_sum_generation_indicator_div]
    exact ((measurable_sum_generation_div (v := ({S} : Set V).indicator 1) (ρ := Pf.radius) hc n
      R₀).mono (filtration.le n) le_rfl).ennreal_toReal
  have hAm : ∀ n, Measurable (A n) := fun n => Measurable.tsum fun S =>
    (((hWm.mul_const _).ennreal_ofReal).const_mul _).sub (((hxm n S).ennreal_ofReal).const_mul _)
  -- the mean square of the martingale's increments, and the second moment of `W`
  have hL2 : Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal ((Wn n ω - W ω) ^ 2) ∂markArrayLaw μ) atTop
      (𝓝 0) := tendsto_lintegral_ofReal_sq_sub_of_tendsto_eLpNorm
    (tendsto_eLpNorm_sum_generation_div_sub_limitProcess μ hc Pf.eq Pf.vec_ne_top h2 hK hρ1
      hρtop R₀)
  have hWL2 := Filtration.memLp_limitProcess_of_integral_sq_le (ℱ := filtration)
    (memLp_sum_generation_div μ hc Pf.eq Pf.vec_ne_top h2 hK hρ1 hρtop R₀)
    (integral_sq_sum_generation_div_le μ hc Pf.eq Pf.vec_ne_top h2 hK hρ1 hρtop R₀)
  have hWfin : ∫⁻ ω, ENNReal.ofReal (W ω ^ 2) ∂markArrayLaw μ ≠ ⊤ :=
    hWL2.integrable_sq.lintegral_lt_top.ne
  -- the negative parts, by dominated convergence
  have hAle : ∀ n ω, A n ω ^ 2 ≤ ENNReal.ofReal (W ω ^ 2) := fun n ω => by
    have h1 : A n ω ≤ ENNReal.ofReal (W ω) := by
      rw [← tsum_mul_ofReal_mul_toReal hut huv (W ω)]
      exact ENNReal.tsum_le_tsum fun S => tsub_le_self
    calc A n ω ^ 2 ≤ ENNReal.ofReal |W ω| ^ 2 := by
          gcongr; exact h1.trans (ENNReal.ofReal_le_ofReal (le_abs_self _))
      _ = ENNReal.ofReal (W ω ^ 2) := by rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have hA : Tendsto (fun n => ∫⁻ ω, A n ω ^ 2 ∂markArrayLaw μ) atTop (𝓝 0) := by
    have h := tendsto_lintegral_of_dominated_convergence (f := fun _ => 0)
      (fun ω => ENNReal.ofReal (W ω ^ 2)) (fun n => (hAm n).pow_const 2)
      (fun n => ae_of_all _ (hAle n)) hWfin (by
        filter_upwards [ae_tendsto_tsum_mul_ofReal_sub_generationVector_div μ hc hbd Pf hρ1 hD
          hu huv R₀] with ω hω
        have h := ((ENNReal.continuous_pow 2).tendsto 0).comp hω
        rw [zero_pow two_ne_zero] at h
        exact h)
    simpa using h
  -- the pathwise bound
  have hpt : ∀ᵐ ω ∂markArrayLaw μ, ∀ n, (∑' S, Pf.vec S * ENNReal.ofReal |x n ω S -
      W ω * (u S).toReal|) ^ 2 ≤
        2 * ENNReal.ofReal ((Wn n ω - W ω) ^ 2) + 8 * A n ω ^ 2 := by
    filter_upwards [ae_tendsto_limitProcess_sum_generation_div μ hc Pf.eq Pf.vec_ne_top hρ0 hρtop
      R₀] with ω hW n
    have hW0 : 0 ≤ W ω := ge_of_tendsto' hW fun n => ENNReal.toReal_nonneg
    have hx0 : ∀ S, 0 ≤ x n ω S := fun S => by positivity
    have hy0 : ∀ S, 0 ≤ W ω * (u S).toReal := fun S => mul_nonneg hW0 ENNReal.toReal_nonneg
    have hg : ∑' S, Pf.vec S * ENNReal.ofReal (W ω * (u S).toReal) = ENNReal.ofReal (W ω) :=
      tsum_mul_ofReal_mul_toReal hut huv (W ω)
    have hf : ∑' S, Pf.vec S * ENNReal.ofReal (x n ω S) = ENNReal.ofReal (Wn n ω) := by
      simp only [x, Wn]
      rw [tsum_mul_ofReal_generationVector_div Pf.vec hρ0 hρtop, ENNReal.ofReal_toReal
        (ENNReal.div_ne_top (ENNReal.sum_ne_top.2 fun _ _ => Pf.vec_ne_top _)
          (pow_ne_zero _ hρ0))]
    have hD : ∑' S, Pf.vec S * ENNReal.ofReal |x n ω S - W ω * (u S).toReal| ≤
        ENNReal.ofReal |Wn n ω - W ω| + 2 * A n ω := by
      have h := ENNReal.tsum_tsub_add_tsub_le (f := fun S => Pf.vec S * ENNReal.ofReal (x n ω S))
        (g := fun S => Pf.vec S * ENNReal.ofReal (W ω * (u S).toReal))
        (hg ▸ ENNReal.ofReal_ne_top)
      rw [hf, hg, ← ENNReal.ofReal_sub _ hW0] at h
      refine (le_of_eq (tsum_congr fun S => ?_)).trans (h.trans ?_)
      · exact ENNReal.mul_ofReal_abs_sub_eq (Pf.vec_ne_top S) (hx0 S) (hy0 S)
      · gcongr; exact le_abs_self _
    calc (∑' S, Pf.vec S * ENNReal.ofReal |x n ω S - W ω * (u S).toReal|) ^ 2
        ≤ (ENNReal.ofReal |Wn n ω - W ω| + 2 * A n ω) ^ 2 := by gcongr
      _ ≤ 2 * ENNReal.ofReal |Wn n ω - W ω| ^ 2 + 2 * (2 * A n ω) ^ 2 :=
          ENNReal.add_sq_le_two_mul_sq_add _ _
      _ = 2 * ENNReal.ofReal ((Wn n ω - W ω) ^ 2) + 8 * A n ω ^ 2 := by
          rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, mul_pow]; ring
  have hup : Tendsto (fun n => ∫⁻ ω, (2 * ENNReal.ofReal ((Wn n ω - W ω) ^ 2) + 8 * A n ω ^ 2)
      ∂markArrayLaw μ) atTop (𝓝 0) := by
    have e : ∀ n, ∫⁻ ω, (2 * ENNReal.ofReal ((Wn n ω - W ω) ^ 2) + 8 * A n ω ^ 2)
        ∂markArrayLaw μ = 2 * ∫⁻ ω, ENNReal.ofReal ((Wn n ω - W ω) ^ 2) ∂markArrayLaw μ +
          8 * ∫⁻ ω, A n ω ^ 2 ∂markArrayLaw μ := fun n => by
      have m1 : Measurable fun ω => ENNReal.ofReal ((Wn n ω - W ω) ^ 2) :=
        (((hWnm n).sub hWm).pow_const 2).ennreal_ofReal
      rw [lintegral_add_left (m1.const_mul 2), lintegral_const_mul _ m1,
        lintegral_const_mul _ ((hAm n).pow_const 2)]
    simp_rw [e]
    have h := (ENNReal.Tendsto.const_mul hL2 (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))).add
      (ENNReal.Tendsto.const_mul hA (Or.inr (by norm_num : (8 : ℝ≥0∞) ≠ ⊤)))
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun n => zero_le)
    fun n => lintegral_mono_ae ?_
  filter_upwards [hpt] with ω hω using hω n

end MarkedGaltonWatson
