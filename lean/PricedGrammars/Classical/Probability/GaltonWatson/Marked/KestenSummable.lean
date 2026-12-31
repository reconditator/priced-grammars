/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.PerronDoeblin
public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.ManyToOne
import Mathlib.Data.Finsupp.Encodable
import PricedGrammars.Classical.NonnegKernel.ScaledKernel
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.KolmogorovExpansion

/-!
# Kesten's total-variation sum is a convergent series

For the marked branching process of `MarkedGaltonWatson.markArrayLaw` with countably many types,
the series over the count vectors `j : V →₀ ℕ`

    `Σ_j |ℙ(Z_k = j | E) − ⟨j, v⟩ ℙ(Z_k = j) / v_R|`

whose limit is Kesten's theorem in total variation
(`MarkedGaltonWatson.tendsto_tsum_abs_cond_generationVector_sub_critical`) is summable, at every
conditioning event `E`, every depth `k` and every root type `R`, as soon as `v` is finite and the
mean `⟨Z_k, v⟩` from `R` is finite. A real `tsum` reads `0` on a divergent family; this module
shows the family read there is not divergent.

## Main results

* `MarkedGaltonWatson.summable_abs_cond_generationVector_sub` — for `v ∈ [0, ∞)^V` with
  `(M^k v)(R) < ∞`, the family `j ↦ |ℙ(Z_k = j | E) − ⟨j, v⟩ ℙ(Z_k = j) / v_R|` is summable, for
  every family of laws and every measurable or non-measurable event `E`.
* `MarkedGaltonWatson.summable_abs_cond_generationVector_sub_perron` — the same at a bounded Perron
  vector of the mean kernel with a finite eigenvalue, so in particular under the hypotheses of
  Kesten's limit (eigenvalue `1`) and at every `n` for `E = {generation n nonempty}`.

## Modeling decisions

* The notation follows `MarkedGaltonWatson.tendsto_tsum_abs_cond_generationVector_sub_critical`:
  conditioning is Mathlib's `ProbabilityTheory.cond`, read through `Measure.real`; a count vector
  is `j : V →₀ ℕ` and `⟨j, v⟩` is `j.sum fun S i => i * (v S).toReal`.
* The conditioning event is arbitrary: the conditioned law is a measure of total mass at most one
  (the zero measure on a null event), which is all the summability uses.
* `M` is the mean kernel `MultitypeGaltonWatson.meanKernel (offspringLaw c μ)`; the finiteness of
  `(M^k v)(R)` is the finiteness of the mean `𝔼⟨Z_k, v⟩` from `R` (many-to-one).

## Scope

* Only summability is stated; the limit of the series is Kesten's theorem, proved elsewhere under
  its own hypotheses.
* The vector `v` is assumed finite at every type; a vector with infinite entries is not treated.

## Tags

multitype branching process, countably many types, Kesten's tree, total variation, summability
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MarkedGaltonWatson

variable {V : Type*} {P : V → Type*} [∀ R, MeasurableSpace (P R)] {c : ∀ R, P R → V →₀ ℕ}
  {μ : ∀ R, Measure (P R)} [∀ R, IsProbabilityMeasure (μ R)]

/-- **Kesten's total-variation series converges**: for a vector `v` finite at every type with
`(M^k v)(R)` finite, the family `j ↦ |ℙ(Z_k = j | E) − ⟨j, v⟩ ℙ(Z_k = j) / v_R|` over the count
vectors is summable, for every event `E`. Here `M` is the mean kernel, `Z_k` the vector of
generation `k`, and every `μ R` is a probability law. -/
theorem summable_abs_cond_generationVector_sub [Countable V] (hc : MeasurableChildren c)
    {v : V → ℝ≥0∞} (hv : ∀ S, v S ≠ ⊤) (E : Set (Sample P)) (R : V) (k : ℕ)
    (hk : (MultitypeGaltonWatson.meanKernel (offspringLaw c μ) ^ k • v) R ≠ ⊤) :
    Summable fun j : V →₀ ℕ => |((markArrayLaw μ)[|E]).real {ω | generationVector c k R ω = j} -
      (j.sum fun S i => (i : ℝ) * (v S).toReal) *
        (markArrayLaw μ).real {ω | generationVector c k R ω = j} / (v R).toReal| := by
  classical
  set Pm := markArrayLaw μ (P := P)
  have hA : ∀ j, MeasurableSet {ω : Sample P | generationVector c k R ω = j} :=
    fun j => filtration.le _ _ (measurableSet_generationVector_eq hc k R j)
  have hd : Pairwise (Function.onFun Disjoint
      fun j : V →₀ ℕ => {ω : Sample P | generationVector c k R ω = j}) :=
    fun i j hij => Set.disjoint_left.2 fun ω hi hj => hij (hi.symm.trans hj)
  -- the conditioned masses: disjoint events under a finite measure
  have ha : Summable fun j : V →₀ ℕ => (Pm[|E]).real {ω | generationVector c k R ω = j} := by
    refine ENNReal.summable_toReal ?_
    rw [← measure_iUnion hd hA]
    exact measure_ne_top _ _
  -- the size-biased masses: their total is the mean `(M^k v)(R)`
  have hpt : ∀ ω, ∑' j : V →₀ ℕ,
      {ω : Sample P | generationVector c k R ω = j}.indicator
        (fun _ => j.sum fun S i => (i : ℝ≥0∞) * v S) ω =
      ∑ u ∈ generation c k R ω, v (typeAt R u) := by
    intro ω
    rw [tsum_eq_single (generationVector c k R ω) fun j hj =>
      Set.indicator_of_notMem (fun h => hj h.symm) _,
      Set.indicator_of_mem (show ω ∈ {ω' : Sample P |
        generationVector c k R ω' = generationVector c k R ω} from rfl), generationVector,
      ← Finsupp.sum_finsetSum_index (fun _ => by simp) fun _ _ _ => by push_cast; ring]
    exact Finset.sum_congr rfl fun u _ => by simp
  have hlin : ∫⁻ ω, ∑ u ∈ generation c k R ω, v (typeAt R u) ∂Pm =
      (MultitypeGaltonWatson.meanKernel (offspringLaw c μ) ^ k • v) R := by
    have h := lintegral_sum_generation μ hc (f := fun S (_ : P S) => v S)
      (fun _ => measurable_const) k R
    simp only [lintegral_const, measure_univ, mul_one] at h
    exact h
  have hE : ∑' j : V →₀ ℕ, (j.sum fun S i => (i : ℝ≥0∞) * v S) *
      Pm {ω | generationVector c k R ω = j} =
      (MultitypeGaltonWatson.meanKernel (offspringLaw c μ) ^ k • v) R := by
    rw [← hlin]
    simp_rw [← hpt]
    rw [lintegral_tsum fun j => (measurable_const.indicator (hA j)).aemeasurable]
    exact tsum_congr fun j => (lintegral_indicator_const (hA j) _).symm
  have hreal : ∀ j : V →₀ ℕ, ((j.sum fun S i => (i : ℝ≥0∞) * v S) *
      Pm {ω | generationVector c k R ω = j}).toReal =
        (j.sum fun S i => (i : ℝ) * (v S).toReal) *
          Pm.real {ω | generationVector c k R ω = j} := fun j => by
    rw [ENNReal.toReal_mul, ← measureReal_def, Finsupp.sum, Finsupp.sum,
      ENNReal.toReal_sum fun S _ => ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hv S)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast]
  have hb : Summable fun j : V →₀ ℕ => (j.sum fun S i => (i : ℝ) * (v S).toReal) *
      Pm.real {ω | generationVector c k R ω = j} / (v R).toReal := by
    refine Summable.div_const ?_ _
    simp_rw [← hreal]
    exact ENNReal.summable_toReal (by rw [hE]; exact hk)
  have hb0 : ∀ j : V →₀ ℕ, 0 ≤ (j.sum fun S i => (i : ℝ) * (v S).toReal) *
      Pm.real {ω | generationVector c k R ω = j} / (v R).toReal := fun j =>
    div_nonneg (mul_nonneg (Finsupp.sum_mul_nonneg j fun _ => ENNReal.toReal_nonneg)
      measureReal_nonneg) ENNReal.toReal_nonneg
  refine (ha.add hb).of_nonneg_of_le (fun _ => abs_nonneg _) fun j => ?_
  have h1 : 0 ≤ (Pm[|E]).real {ω | generationVector c k R ω = j} := measureReal_nonneg
  have h2 := hb0 j
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

/-- **Kesten's total-variation series converges at a Perron vector**: for a bounded Perron vector
`(v, ρ)` of the mean kernel with `ρ` finite, the family
`j ↦ |ℙ(Z_k = j | E) − ⟨j, v⟩ ℙ(Z_k = j) / v_R|` is summable, for every event `E`, root type `R` and
depth `k`. Here `Z_k` is the vector of generation `k` and every `μ R` is a probability law. -/
theorem summable_abs_cond_generationVector_sub_perron [Countable V] (hc : MeasurableChildren c)
    (Pv : (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)).BoundedPerronVector)
    (hρ : Pv.radius ≠ ⊤) (E : Set (Sample P)) (R : V) (k : ℕ) :
    Summable fun j : V →₀ ℕ => |((markArrayLaw μ)[|E]).real {ω | generationVector c k R ω = j} -
      (j.sum fun S i => (i : ℝ) * (Pv.vec S).toReal) *
        (markArrayLaw μ).real {ω | generationVector c k R ω = j} / (Pv.vec R).toReal| := by
  refine summable_abs_cond_generationVector_sub hc Pv.vec_ne_top E R k ?_
  rw [Pv.pow_smul_vec k, Pi.smul_apply, smul_eq_mul]
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top hρ) (Pv.vec_ne_top R)

end MarkedGaltonWatson
