/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.Process
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.KestenTreeSizes

/-!
# Kesten's total-variation series converges, finitely many types

For the multitype Galton–Watson process `MultitypeGaltonWatson.offspringArrayLaw μ` with finitely
many types and a finite mean matrix `M`, from one type-`R` individual, the series over the census
vectors `j : V → ℕ`

    `Σ_j |ℙ(Z_k = j | E) − ⟨j, v⟩ ℙ(Z_k = j) / v_R|`

is summable at every event `E`, every depth `k` and every real `v` with `M v = v`. A real `tsum`
reads `0` on a divergent family; with this, Kesten's limit in total variation
(`MultitypeGaltonWatson.tendsto_tsum_abs_cond_generationVector_eq_sub_critical`) is the limit of a
convergent series.

## Main results

* `MultitypeGaltonWatson.summable_abs_cond_generationVector_sub` — for `M v = v` (no sign
  condition on `v`), the family `j ↦ |ℙ(Z_k = j | E) − ⟨j, v⟩ ℙ(Z_k = j) / v_R|` is summable.
* `MultitypeGaltonWatson.tendsto_cond_generationVector_eq_critical_and_summable` — under the
  hypotheses of Kesten's limit (an irreducible critical mean matrix of a probabilistic polynomial
  system, positive `u`, `v` with `⟨u, v⟩ = 1`, a monomial of positive coefficient and degree at
  least two): the pointwise limit, and the total-variation series summable at every `n` with sum
  tending to `0`.

## Modeling decisions

* The notation is that of
  `MultitypeGaltonWatson.tendsto_tsum_abs_cond_generationVector_eq_sub_critical`:
  `Z_n` is `generationVector (Pi.single R 1) n`, conditioning is `ProbabilityTheory.cond` read
  through `Measure.real`, `⟨j, v⟩` is `(fun S => (j S : ℝ)) ⬝ᵥ v`.
* The conditioning event is arbitrary: the conditioned law has total mass at most one (the zero
  measure on a null event), which is all the summability uses.

## Scope

* Summability alone is new here; the limits are those of
  `PricedGrammars.Classical.Probability.GaltonWatson.Multitype.KestenTreeSizes`, under its
  hypotheses.

## Tags

multitype branching process, Kesten's tree, total variation, summability
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Matrix

namespace MultitypeGaltonWatson

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Kesten's total-variation series converges, finitely many types**: for a finite mean matrix
`M` and a real `v` with `M v = v`, from one type-`R` individual, the family
`j ↦ |ℙ(Z_k = j | E) − ⟨j, v⟩ ℙ(Z_k = j) / v_R|` over the census vectors is summable, for every
event `E` and depth `k`. -/
theorem summable_abs_cond_generationVector_sub {μ : V → Measure (V → ℕ)}
    [∀ R, IsProbabilityMeasure (μ R)] {M : Matrix V V ℝ} (hM : HasMeanMatrix μ M) (R : V)
    {v : V → ℝ} (hv : M *ᵥ v = v) (E : Set (ℕ → V × ℕ → V → ℕ)) (k : ℕ) :
    Summable fun j : V → ℕ => |((offspringArrayLaw μ)[|E]).real
        {ω | generationVector (Pi.single R 1) k ω = j} -
      ((fun S => (j S : ℝ)) ⬝ᵥ v) * (offspringArrayLaw μ).real
        {ω | generationVector (Pi.single R 1) k ω = j} / v R| := by
  have hA : ∀ j : V → ℕ, MeasurableSet {ω | generationVector (Pi.single R 1) k ω = j} :=
    fun j => measurable_generationVector _ k (measurableSet_singleton j)
  have hd : Pairwise (Function.onFun Disjoint
      fun j : V → ℕ => {ω | generationVector (Pi.single R 1) k ω = j}) :=
    fun i j hij => Set.disjoint_left.2 fun ω hi hj => hij (hi.symm.trans hj)
  have ha : Summable fun j : V → ℕ => ((offspringArrayLaw μ)[|E]).real
      {ω | generationVector (Pi.single R 1) k ω = j} := by
    refine ENNReal.summable_toReal ?_
    rw [← measure_iUnion hd hA]
    exact measure_ne_top _ _
  have hb := ((hasSum_dotProduct_mul_measureReal_generationVector_single hM R hv k).summable
    ).div_const (v R)
  exact summable_abs_iff.2 (ha.sub hb)

/-- **Kesten's tree at the level of generation sizes, with a summable total-variation series**: for
a probabilistic monotone polynomial system `F` at an irreducible mean matrix with positive left and
right eigenvectors `u`, `v` for the eigenvalue `1` (`u ⬝ᵥ v = 1`) and a monomial of positive
coefficient and degree at least two, from one type-`R` individual,
`ℙ(Z_k = j | Z_n ≠ 0) → ⟨j, v⟩ ℙ(Z_k = j) / v_R` for every `j`, and the family
`j ↦ |ℙ(Z_k = j | Z_n ≠ 0) − ⟨j, v⟩ ℙ(Z_k = j) / v_R|` is summable at every `n`, with sum tending to
`0`. -/
theorem tendsto_cond_generationVector_eq_critical_and_summable {F : MonotonePolySystem V}
    [∀ R, IsProbabilityMeasure (F.offspringMeasure R)] (hM : F.meanMatrix.IsIrreducible)
    {u v : V → ℝ} (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R) (hum : u ᵥ* F.meanMatrix = u)
    (hvm : F.meanMatrix *ᵥ v = v) (huv : u ⬝ᵥ v = 1)
    (hnl : ∃ R k, 0 < F.coeff R k ∧ 2 ≤ ∑ S, F.exponent R k S) (R : V) (k : ℕ) :
    (∀ j : V → ℕ, Tendsto (fun n => ((offspringArrayLaw F.offspringMeasure)[|{ω |
        generationVector (Pi.single R 1) n ω ≠ 0}]).real
        {ω | generationVector (Pi.single R 1) k ω = j}) atTop
      (𝓝 (((fun S => (j S : ℝ)) ⬝ᵥ v) * (offspringArrayLaw F.offspringMeasure).real
        {ω | generationVector (Pi.single R 1) k ω = j} / v R))) ∧
    (∀ n : ℕ, Summable fun j : V → ℕ => |((offspringArrayLaw F.offspringMeasure)[|{ω |
        generationVector (Pi.single R 1) n ω ≠ 0}]).real
        {ω | generationVector (Pi.single R 1) k ω = j} -
          ((fun S => (j S : ℝ)) ⬝ᵥ v) * (offspringArrayLaw F.offspringMeasure).real
            {ω | generationVector (Pi.single R 1) k ω = j} / v R|) ∧
    Tendsto (fun n => ∑' j : V → ℕ, |((offspringArrayLaw F.offspringMeasure)[|{ω |
        generationVector (Pi.single R 1) n ω ≠ 0}]).real
        {ω | generationVector (Pi.single R 1) k ω = j} -
          ((fun S => (j S : ℝ)) ⬝ᵥ v) * (offspringArrayLaw F.offspringMeasure).real
            {ω | generationVector (Pi.single R 1) k ω = j} / v R|) atTop (𝓝 0) :=
  ⟨tendsto_cond_generationVector_eq_critical hM hu hv hum hvm huv hnl R k,
    fun _ => summable_abs_cond_generationVector_sub F.hasMeanMatrix_offspringMeasure R hvm _ k,
    tendsto_tsum_abs_cond_generationVector_eq_sub_critical hM hu hv hum hvm huv hnl R k⟩

end MultitypeGaltonWatson
