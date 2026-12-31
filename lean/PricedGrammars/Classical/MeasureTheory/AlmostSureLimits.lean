/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import PricedGrammars.Classical.Probability.LaplaceContinuityPi

/-!
# Almost sure limits of random vectors

Facts of measure theory used to identify the limits of normalised random vectors: the Laplace
transform of a nonnegative variable at infinity, Fatou's bound for an almost sure limit, the means
of random coefficients on given vectors, the transfer of statements along a measure-preserving
map, the law of a random multiple of one vector read from its transform, and a criterion for a
random vector to have no single direction. No branching process or grammar is involved.

## Main results

* `tendsto_integral_exp_neg_mul_atTop`: the transform of a nonnegative variable tends, at
  infinity, to the mass of its zero set.
* `integrable_of_tendsto_of_integral_le`: nonnegative variables with means at most `a` have an
  integrable almost sure limit of mean at most `a`.
* `integral_eq_of_sum_mul_eq`: the means of random coefficients, from the mean of the vector.
* `toMeasure_eq_map_smul_of_integral_eq`: a law on the orthant with the transform of a random
  multiple of one vector is the law of that multiple.
* `not_exists_ae_eq_mul_of_disjoint`: two entries that are never both nonzero, each nonzero with
  positive probability, exclude a single direction.

## Modeling decisions

* The orthant is `V → ℝ≥0`, and its transform is taken at nonnegative real vectors.
* Transfer along a map is stated by the equation `P.map Φ = P'` with `Φ` measurable.

## Scope

* The statements of this module assume the almost sure limits or transforms they use; no limit of
  a generation is proved here.

## Tags

almost sure convergence, Laplace transform, Fatou, random direction
-/

@[expose] public section

open Filter
open scoped Matrix Topology MeasureTheory ProbabilityTheory NNReal

namespace MeasureTheory

/-- **The transform at infinity.** For a nonnegative variable `W` on a probability space, the
mean of `exp (-t W)` tends, as `t → ∞`, to the probability that `W = 0`. -/
theorem tendsto_integral_exp_neg_mul_atTop {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : Ω → ℝ} (hWm : AEStronglyMeasurable W P)
    (hW0 : ∀ᵐ ω ∂P, 0 ≤ W ω) :
    Tendsto (fun t : ℝ => ∫ ω, Real.exp (-t * W ω) ∂P) atTop (𝓝 (P.real {ω | W ω = 0})) := by
  obtain ⟨W', hW'm, hWW'⟩ := hWm
  have e1 : ∀ t : ℝ, ∫ ω, Real.exp (-t * W ω) ∂P = ∫ ω, Real.exp (-t * W' ω) ∂P := fun t =>
    integral_congr_ae (hWW'.mono fun ω h => by simp only [h])
  have e2 : P.real {ω | W ω = 0} = P.real {ω | W' ω = 0} :=
    measureReal_congr (hWW'.mono fun ω h => by
      change (W ω = 0) = (W' ω = 0)
      rw [h])
  simp only [e1, e2]
  have hW'0 : ∀ᵐ ω ∂P, 0 ≤ W' ω := by
    filter_upwards [hW0, hWW'] with ω h1 h2
    rwa [← h2]
  have hset : MeasurableSet {ω | W' ω = 0} := hW'm.measurable (measurableSet_singleton 0)
  rw [← integral_indicator_one hset]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ ?_
    (integrable_const _) ?_
  · exact Eventually.of_forall fun t =>
      Real.continuous_exp.comp_aestronglyMeasurable (hW'm.aestronglyMeasurable.const_mul (-t))
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    filter_upwards [hW'0] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (by nlinarith)
  · filter_upwards [hW'0] with ω hω
    by_cases h : W' ω = 0
    · have : ω ∈ {ω | W' ω = 0} := h
      rw [Set.indicator_of_mem this]
      simp [h]
    · have hpos : 0 < W' ω := lt_of_le_of_ne hω (Ne.symm h)
      have : ω ∉ {ω | W' ω = 0} := h
      rw [Set.indicator_of_notMem this]
      exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_mul_const hpos)

/-- **Fatou's bound for an almost sure limit.** Nonnegative integrable functions with integrals at
most `a` that converge almost everywhere have an integrable limit, of integral at most `a`. -/
theorem integrable_of_tendsto_of_integral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {W : Ω → ℝ} {a : ℝ} (hXi : ∀ n, Integrable (X n) P)
    (hXnn : ∀ n, ∀ᵐ ω ∂P, 0 ≤ X n ω) (hXa : ∀ n, ∫ ω, X n ω ∂P ≤ a)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (W ω))) :
    Integrable W P ∧ ∫ ω, W ω ∂P ≤ a := by
  have hWnn : 0 ≤ᵐ[P] W := by
    filter_upwards [hlim, ae_all_iff.2 hXnn] with ω h1 h2
    exact ge_of_tendsto' h1 h2
  have hWm : AEStronglyMeasurable W P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hXi n).aestronglyMeasurable) hlim
  have hle : ∫⁻ ω, ENNReal.ofReal (W ω) ∂P ≤ ENNReal.ofReal a := by
    calc ∫⁻ ω, ENNReal.ofReal (W ω) ∂P
        = ∫⁻ ω, liminf (fun n => ENNReal.ofReal (X n ω)) atTop ∂P :=
          lintegral_congr_ae (by
            filter_upwards [hlim] with ω h
            exact ((ENNReal.continuous_ofReal.tendsto _).comp h).liminf_eq.symm)
      _ ≤ liminf (fun n => ∫⁻ ω, ENNReal.ofReal (X n ω) ∂P) atTop :=
          lintegral_liminf_le' fun n => (hXi n).aestronglyMeasurable.aemeasurable.ennreal_ofReal
      _ ≤ ENNReal.ofReal a := by
          refine liminf_le_of_frequently_le' (Frequently.of_forall fun n => ?_)
          rw [← ofReal_integral_eq_lintegral_ofReal (hXi n) (hXnn n)]
          exact ENNReal.ofReal_le_ofReal (hXa n)
  have ha : 0 ≤ a := (integral_nonneg_of_ae (hXnn 0)).trans (hXa 0)
  refine ⟨⟨hWm, (hasFiniteIntegral_iff_ofReal hWnn).2 (hle.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hWnn hWm]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal ha)

/-- **The means of random coefficients, from the mean of the vector.** The vector `L` is almost
surely `∑ C, W C • w C` with `w C ≥ 0` nonzero, each `W C` is integrable of mean at most `a C`,
and the mean of `L` is `∑ C, a C • w C`. Then the mean of each `W C` is `a C`. -/
theorem integral_eq_of_sum_mul_eq {V : Type*} [Fintype V] {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {tops : Finset ι} {W : ι → Ω → ℝ} {w : ι → V → ℝ} {a : ι → ℝ}
    {L : Ω → V → ℝ} (hw : ∀ C ∈ tops, (∀ S, 0 ≤ w C S) ∧ 0 < ∑ S, w C S)
    (hWi : ∀ C ∈ tops, Integrable (W C) P ∧ ∫ ω, W C ω ∂P ≤ a C)
    (hL : ∀ S, ∫ ω, L ω S ∂P = ∑ C ∈ tops, a C * w C S)
    (hdec : ∀ᵐ ω ∂P, ∀ S, L ω S = ∑ C ∈ tops, W C ω * w C S) :
    ∀ C ∈ tops, ∫ ω, W C ω ∂P = a C := by
  have h1 : ∀ S, ∑ C ∈ tops, (∫ ω, W C ω ∂P) * w C S = ∑ C ∈ tops, a C * w C S := fun S => by
    rw [← hL S, integral_congr_ae (g := fun ω => ∑ C ∈ tops, W C ω * w C S)
      (by filter_upwards [hdec] with ω h using h S),
      integral_finsetSum _ fun C hC => (hWi C hC).1.mul_const _]
    exact Finset.sum_congr rfl fun C _ => (integral_mul_const _ _).symm
  have h2 : ∑ C ∈ tops, (a C - ∫ ω, W C ω ∂P) * ∑ S, w C S = 0 := by
    have h3 : ∑ S, ∑ C ∈ tops, (a C - ∫ ω, W C ω ∂P) * w C S = 0 :=
      Finset.sum_eq_zero fun S _ => by
        simp only [sub_mul, Finset.sum_sub_distrib]
        rw [h1 S, sub_self]
    rw [Finset.sum_comm] at h3
    rw [← h3]
    exact Finset.sum_congr rfl fun C _ => Finset.mul_sum _ _ _
  intro C hC
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun C hC =>
    mul_nonneg (sub_nonneg.2 (hWi C hC).2) (hw C hC).2.le).1 h2 C hC
  rcases mul_eq_zero.1 h4 with h | h
  · linarith
  · exact absurd h (hw C hC).2.ne'

/-- A property that holds almost surely under the image measure `P' = P.map Φ` holds almost
surely at `Φ ω` under `P`. -/
theorem ae_comp_of_map_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    {P' : Measure Ω'} {Φ : Ω → Ω'} (hΦ : Measurable Φ) (hmap : P.map Φ = P') {p : Ω' → Prop}
    (h : ∀ᵐ ω' ∂P', p ω') : ∀ᵐ ω ∂P, p (Φ ω) := by
  subst hmap
  exact ae_of_ae_map hΦ.aemeasurable h

/-- A function integrable under the image measure `P' = P.map Φ` is integrable after composition
with `Φ`. -/
theorem integrable_comp_of_map_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {Φ : Ω → Ω'} (hΦ : Measurable Φ) (hmap : P.map Φ = P')
    {f : Ω' → ℝ} (hf : Integrable f P') : Integrable (fun ω => f (Φ ω)) P := by
  subst hmap
  exact (integrable_map_measure hf.aestronglyMeasurable hΦ.aemeasurable).1 hf

/-- The integral of `f ∘ Φ` under `P` is the integral of the integrable `f` under the image
measure `P' = P.map Φ`. -/
theorem integral_comp_of_map_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {Φ : Ω → Ω'} (hΦ : Measurable Φ) (hmap : P.map Φ = P')
    {f : Ω' → ℝ} (hf : Integrable f P') : ∫ ω, f (Φ ω) ∂P = ∫ ω', f ω' ∂P' := by
  subst hmap
  exact (integral_map hΦ.aemeasurable hf.aestronglyMeasurable).symm

/-- Under a finite measure `P`, the preimage of a set under `Φ` has at most the measure that the
image measure `P' = P.map Φ` gives the set. -/
theorem measureReal_preimage_le_of_map_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsFiniteMeasure P] {P' : Measure Ω'} {Φ : Ω → Ω'} (hΦ : Measurable Φ)
    (hmap : P.map Φ = P') (A : Set Ω') : P.real (Φ ⁻¹' A) ≤ P'.real A := by
  subst hmap
  exact ENNReal.toReal_mono (measure_ne_top _ _) (Measure.le_map_apply hΦ.aemeasurable A)

section

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- The masses of the values of a census-valued map add up over any set of censuses. Here the
measure is finite. -/
theorem hasSum_indicator_measureReal_eq [Finite V] {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsFiniteMeasure ν] {X : Ω → V → ℕ} (hX : Measurable X) (A : Set (V → ℕ)) :
    HasSum (A.indicator fun j : V → ℕ => ν.real {ω | X ω = j}) (ν.real {ω | X ω ∈ A}) := by
  classical
  have hs : ∀ j : V → ℕ, MeasurableSet {ω | X ω = j} := fun j =>
    hX (measurableSet_singleton j)
  have hd : Pairwise (Function.onFun Disjoint fun j : V → ℕ => {ω | X ω = j}) :=
    fun i j hij => Set.disjoint_left.2 fun ω hi hj => hij (hi.symm.trans hj)
  have hU : (⋃ j : V → ℕ, {ω | X ω = j}) = Set.univ :=
    Set.iUnion_eq_univ_iff.2 fun ω => ⟨X ω, rfl⟩
  have hmA : MeasurableSet {ω | X ω ∈ A} := hX (MeasurableSet.of_discrete (s := A))
  have h := hasSum_integral_iUnion (μ := ν) hs hd
    (f := ({ω | X ω ∈ A}).indicator fun _ => (1 : ℝ))
    (((integrable_const (1 : ℝ)).indicator hmA).integrableOn)
  rw [hU, Measure.restrict_univ, integral_indicator hmA, setIntegral_const, smul_eq_mul,
    mul_one] at h
  have he : (A.indicator fun j : V → ℕ => ν.real {ω | X ω = j}) = fun j =>
      ∫ ω in {ω | X ω = j}, ({ω | X ω ∈ A}).indicator (fun _ => (1 : ℝ)) ω ∂ν := by
    funext j
    by_cases hj : j ∈ A
    · rw [Set.indicator_of_mem hj, setIntegral_congr_fun (hs j) (g := fun _ => (1 : ℝ))
        fun ω (hω : X ω = j) => Set.indicator_of_mem
          (show ω ∈ {ω | X ω ∈ A} from (show X ω ∈ A from hω ▸ hj)) _,
        setIntegral_const, smul_eq_mul, mul_one]
    · rw [Set.indicator_of_notMem hj, setIntegral_congr_fun (hs j) (g := fun _ => (0 : ℝ))
        fun ω (hω : X ω = j) => Set.indicator_of_notMem
          (show ω ∉ {ω | X ω ∈ A} from (show X ω ∉ A from hω ▸ hj)) _,
        setIntegral_const, smul_zero]
  rw [he]
  exact h

omit [DecidableEq V] in
/-- The transform of the law of a random multiple of one vector: for a law `μW` on `[0, ∞)` and a
vector `u ≥ 0`, the image of `μW` under `x ↦ x • u` has at `w` the transform of `μW` at
`⟨w, u⟩`. -/
theorem integral_exp_neg_dotProduct_map_smul {μW : Measure ℝ} (hW : ∀ᵐ x ∂μW, 0 ≤ x)
    {u : V → ℝ} (hu : ∀ S, 0 ≤ u S) (w : V → ℝ) :
    ∫ x, Real.exp (-(w ⬝ᵥ fun S => (x S : ℝ))) ∂(μW.map fun x S => (x * u S).toNNReal) =
      ∫ x, Real.exp (-(w ⬝ᵥ u) * x) ∂μW := by
  have hc : Continuous fun (x : ℝ) (S : V) => (x * u S).toNNReal := by fun_prop
  rw [integral_map hc.measurable.aemeasurable (by simp only [dotProduct]; fun_prop :
    Continuous fun x : V → ℝ≥0 =>
      Real.exp (-(w ⬝ᵥ fun S => (x S : ℝ)))).aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [hW] with x hx
  congr 1
  rw [neg_mul, neg_inj, dotProduct, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Real.coe_toNNReal _ (mul_nonneg hx (hu S))]
  ring

omit [DecidableEq V] in
/-- **A law on the orthant with the transform of a random multiple of one vector is the law of that
multiple.** `μ₀` is a law on the orthant, `μW` one on `[0, ∞)` and `u ≥ 0` a vector; if the
transform of `μ₀` at every `w ≥ 0` is that of `μW` at `⟨w, u⟩`, then `μ₀` is the image of `μW` under
`x ↦ x • u`. -/
theorem toMeasure_eq_map_smul_of_integral_eq {μ₀ : ProbabilityMeasure (V → ℝ≥0)}
    {μW : ProbabilityMeasure ℝ} (hW : ∀ᵐ x ∂(μW : Measure ℝ), 0 ≤ x) {u : V → ℝ}
    (hu : ∀ S, 0 ≤ u S)
    (h : ∀ w : V → ℝ, (∀ S, 0 ≤ w S) →
      ∫ x, Real.exp (-(w ⬝ᵥ fun S => (x S : ℝ))) ∂(μ₀ : Measure (V → ℝ≥0)) =
        ∫ x, Real.exp (-(w ⬝ᵥ u) * x) ∂(μW : Measure ℝ)) :
    (μ₀ : Measure (V → ℝ≥0)) =
      (μW : Measure ℝ).map (fun x S => (x * u S).toNNReal) := by
  have hc : Continuous fun (x : ℝ) (S : V) => (x * u S).toNNReal := by fun_prop
  have hlim : Tendsto (fun _ : ℕ => μ₀) atTop (𝓝 (μW.map hc.measurable.aemeasurable)) := by
    refine ProbabilityMeasure.tendsto_of_tendsto_integral_exp_neg_dotProduct fun w hw => ?_
    refine Tendsto.congr (fun _ => ?_) tendsto_const_nhds
    rw [h w hw]
    exact integral_exp_neg_dotProduct_map_smul hW hu w
  exact congrArg (fun μ : ProbabilityMeasure (V → ℝ≥0) => (μ : Measure (V → ℝ≥0)))
    (tendsto_nhds_unique tendsto_const_nhds hlim)

omit [DecidableEq V] in
/-- The pairing of a point of the orthant with a vector `w` is continuous in the point. -/
theorem continuous_dotProduct_coe (w : V → ℝ) :
    Continuous fun x : V → ℝ≥0 => (fun S => (x S : ℝ)) ⬝ᵥ w := by
  simp only [dotProduct]
  fun_prop

end

section

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Nonnegative integrable functions whose integrals are bounded by a summable sequence converge
to zero almost everywhere. -/
theorem ae_tendsto_zero_of_summable_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : ℕ → Ω → ℝ} {b : ℕ → ℝ} (hi : ∀ n, Integrable (g n) P) (h0 : ∀ n ω, 0 ≤ g n ω)
    (hb : ∀ n, ∫ ω, g n ω ∂P ≤ b n) (hs : Summable b) :
    ∀ᵐ ω ∂P, Tendsto (fun n => g n ω) atTop (𝓝 0) := by
  have hb0 : ∀ n, 0 ≤ b n := fun n => (integral_nonneg (h0 n)).trans (hb n)
  have hm : ∀ n, AEMeasurable (fun ω => ENNReal.ofReal (g n ω)) P :=
    fun n => (hi n).1.aemeasurable.ennreal_ofReal
  have hlin : ∫⁻ ω, ∑' n, ENNReal.ofReal (g n ω) ∂P ≠ ⊤ := by
    rw [lintegral_tsum hm]
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ∑' n, b n)) ?_
    rw [ENNReal.ofReal_tsum_of_nonneg hb0 hs]
    refine ENNReal.tsum_le_tsum fun n => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (ae_of_all _ (h0 n))]
    exact ENNReal.ofReal_le_ofReal (hb n)
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) hlin] with ω hω
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne)
  exact this.congr fun n => by simp [h0 n ω]

end

section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A function of nonzero integral is nonzero on a set of positive measure. -/
theorem measure_ne_zero_pos_of_integral_ne_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (h : ∫ ω, f ω ∂P ≠ 0) : 0 < P {ω | f ω ≠ 0} := by
  refine pos_iff_ne_zero.2 fun h0 => h (integral_eq_zero_of_ae ?_)
  exact (measure_eq_zero_iff_ae_notMem.1 h0).mono fun ω hω => not_not.1 hω

omit [Fintype V] [DecidableEq V] in
/-- **No one direction**: a random vector with two entries that are almost surely never both
nonzero, and each nonzero with positive probability, is almost surely a random multiple of no one
vector. -/
theorem not_exists_ae_eq_mul_of_disjoint {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → V → ℝ} {S₁ S₂ : V} (h₁ : 0 < P {ω | Y ω S₁ ≠ 0}) (h₂ : 0 < P {ω | Y ω S₂ ≠ 0})
    (hdis : ∀ᵐ ω ∂P, Y ω S₁ = 0 ∨ Y ω S₂ = 0) :
    ¬ ∃ (u : V → ℝ) (W : Ω → ℝ), ∀ᵐ ω ∂P, ∀ S, Y ω S = W ω * u S := by
  rintro ⟨u, W, hW⟩
  have key : ∀ S T, (∀ᵐ ω ∂P, Y ω S = 0 ∨ Y ω T = 0) → 0 < P {ω | Y ω S ≠ 0} → u T = 0 :=
    fun S T hd hS => by
      by_contra hu
      refine hS.ne' (measure_eq_zero_iff_ae_notMem.2 ?_)
      filter_upwards [hW, hd] with ω h1 h2 hne
      have h3 := h2.resolve_left hne
      rw [h1 T] at h3
      exact hne (by rw [h1 S, (mul_eq_zero.1 h3).resolve_right hu, zero_mul])
  have hu := key S₂ S₁ (hdis.mono fun _ h => h.symm) h₂
  refine h₁.ne' (measure_eq_zero_iff_ae_notMem.2 ?_)
  filter_upwards [hW] with ω h1 hne
  exact hne (by rw [h1 S₁, hu, mul_zero])

end

end MeasureTheory
