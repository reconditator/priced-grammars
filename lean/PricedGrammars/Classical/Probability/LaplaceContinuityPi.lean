/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.MeasureTheory.Measure.LevyConvergence
import PricedGrammars.Classical.Probability.LaplaceContinuity

/-!
# The continuity theorem for Laplace transforms on the nonnegative orthant

For a finite index type `V`, a sequence of probability measures on the orthant `V → ℝ≥0`
converges weakly to a probability measure `μ₀` as soon as its Laplace transforms
`w ↦ ∫ exp (-⟨w, x⟩) dμ n` converge at every `w ≥ 0` to the Laplace transform of `μ₀`;
conversely weak convergence gives convergence of the Laplace transforms. The theorem is stated
for laws on `V → ℝ≥0` and for laws on `V → ℝ` that give full mass to the orthant
`{x | 0 ≤ x}`. It is the multivariate form of
`MeasureTheory.ProbabilityMeasure.tendsto_of_tendsto_integral_exp_neg_mul`.

## Main results

* `MeasureTheory.ProbabilityMeasure.tendsto_of_tendsto_integral_exp_neg_dotProduct` — **the
  continuity theorem** on `V → ℝ≥0`: for probability measures `μ n`, `μ₀` on `V → ℝ≥0`, if
  `∫ exp (-⟨w, x⟩) dμ n → ∫ exp (-⟨w, x⟩) dμ₀` for every `w : V → ℝ` with `0 ≤ w`, then
  `μ n → μ₀` weakly.
* `MeasureTheory.ProbabilityMeasure.tendsto_iff_tendsto_integral_exp_neg_dotProduct` — the same
  as an equivalence.
* `MeasureTheory.ProbabilityMeasure.tendsto_of_tendsto_integral_exp_neg_dotProduct_of_ae_nonneg`,
  `MeasureTheory.ProbabilityMeasure.tendsto_iff_tendsto_integral_exp_neg_dotProduct_of_ae_nonneg`
  — the same for probability measures on `V → ℝ` with `0 ≤ x` almost everywhere for every
  `ν n` and for `ν₀`.
* `MeasureTheory.isTightMeasureSet_range_of_tendsto_integral_exp_neg_mul_sum` — tightness: a
  sequence of probability measures on `V → ℝ≥0` whose Laplace transforms along the diagonal,
  `∫ exp (-t ∑ S, x S)`, converge at every `t > 0` to a limit `L` with `L t → 1` as `t → 0⁺` is
  tight (`L` need not be a Laplace transform).
* `MeasureTheory.ext_of_integral_prod_pow` — finite measures on `I → ℕ`, `I` finite, are determined
  by their generating functions `s ↦ ∫ ∏ i, s i ^ x i` on the cube `[0, 1]^I`;
  `MeasureTheory.ext_of_integral_prod_pow_of_isProbabilityMeasure` — the case of probability
  measures, by the continuity theorem.
* Supporting statements: `MeasureTheory.exists_boundedContinuousFunction_exp_neg_dotProduct`
  (`x ↦ exp (-⟨w, x⟩)` is bounded continuous on `V → ℝ≥0` for `w ≥ 0`) and
  `MeasureTheory.tendsto_integral_exp_neg_mul_sum_nhdsGT_zero` (the diagonal Laplace transform
  of a probability measure on `V → ℝ≥0` tends to `1` as `t → 0⁺`).

## Modeling decisions

* The core theorem is about `ProbabilityMeasure (V → ℝ≥0)` with the topology of weak
  convergence: `V → ℝ≥0` is Polish, and `x ↦ exp (-⟨w, x⟩)` is a bounded continuous function on
  it for every `w ≥ 0`. Laws on `V → ℝ` carried by the orthant are reduced to it by pushing
  forward along the coordinatewise `Real.toNNReal` and back along the coordinatewise coercion;
  for such laws the two pushforwards are inverse to each other, so the two forms say the same
  thing.
* The Laplace transform at `w` is the Bochner integral `∫ x, Real.exp (-(w ⬝ᵥ x)) ∂μ` (on
  `V → ℝ≥0` the coordinates are cast to `ℝ`). The directions `w` range over the closed orthant
  `0 ≤ w` of `V → ℝ`, the coordinatewise order; at `w = 0` both sides equal `1`.
* The limit is assumed to be the Laplace transform of a given probability measure. The
  tightness statement uses only the diagonal directions `w = t • 1` and a limit function `L`.
* Sequences are indexed by `ℕ` with the filter `atTop`, as in
  `MeasureTheory.ProbabilityMeasure.tendsto_iff_tendsto_charFun`.

## Scope

* The existence half of the classical theorem — if the Laplace transforms converge to a function `L`
  continuous at `0`, then `L` is the Laplace transform of a probability measure — is not stated in
  this module (it is
  `MeasureTheory.ProbabilityMeasure.exists_tendsto_of_tendsto_integral_exp_neg_dotProduct`).
* Uniqueness of a law given its transform is stated for finite measures on vectors of counts and
  their generating functions; for a law on the orthant and its Laplace transform it is not stated as
  a separate theorem (it follows from the continuity theorem applied to a constant sequence).
* Full mass on the orthant is assumed for every measure of the sequence and for the limit, and
  convergence of the transforms at every `w ≥ 0`; convergence on the open orthant `0 < w` only,
  laws not carried by the orthant, rates of convergence and general filters are not covered.
* The index set `V` is finite.

## Implementation notes

Tightness comes from the one-dimensional tightness lemma
`MeasureTheory.isTightMeasureSet_range_of_tendsto_integral_exp_neg_mul` applied to the laws of
the coordinate sum, whose sublevel sets lie in compact boxes. The limit is then identified by
Mathlib's `MeasureTheory.ProbabilityMeasure.tendsto_of_tight_of_separatesPoints`, applied to the
star subalgebra generated by the functions `x ↦ exp (-⟨w, x⟩)`, `w ≥ 0`: they are closed under
products (`⟨w, x⟩ + ⟨w', x⟩ = ⟨w + w', x⟩`), so the subalgebra is their linear span, and the
coordinate directions `w = Pi.single S 1` separate points.

## References

* W. Feller, *An Introduction to Probability Theory and Its Applications*, vol. II, 2nd ed.,
  Wiley, 1971, chapter XIII, section 1, Theorem 2 (one dimension).
* O. Kallenberg, *Foundations of Modern Probability*, 2nd ed., Springer, 2002, chapter 5, the
  continuity theorem for Laplace transforms of laws on `ℝ₊ᵈ`.

## Tags

Laplace transform, continuity theorem, weak convergence, convergence in distribution, tightness,
multivariate, orthant
-/

@[expose] public section

noncomputable section

open Filter Set Topology NNReal BoundedContinuousFunction
open scoped ENNReal Matrix

namespace MeasureTheory

variable {V : Type*} [Fintype V]

/-- On the orthant `V → ℝ≥0`, `x ↦ exp (-⟨w, x⟩)` is a bounded continuous function for every
`w ≥ 0`. -/
theorem exists_boundedContinuousFunction_exp_neg_dotProduct {w : V → ℝ} (hw : 0 ≤ w) :
    ∃ f : (V → ℝ≥0) →ᵇ ℝ, ⇑f = fun x : V → ℝ≥0 ↦ Real.exp (-(w ⬝ᵥ fun S ↦ (x S : ℝ))) := by
  refine ⟨.ofNormedAddCommGroup (fun x : V → ℝ≥0 ↦ Real.exp (-(w ⬝ᵥ fun S ↦ (x S : ℝ))))
    (by fun_prop) 1 fun x ↦ ?_, rfl⟩
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
  exact dotProduct_nonneg_of_nonneg hw fun S ↦ (x S).coe_nonneg

/-- The Laplace transform of a probability measure on the orthant `V → ℝ≥0` along the diagonal
direction, `t ↦ ∫ exp (-t ∑ S, x S)`, tends to `1` as `t → 0⁺`. -/
theorem tendsto_integral_exp_neg_mul_sum_nhdsGT_zero (μ : Measure (V → ℝ≥0))
    [IsProbabilityMeasure μ] :
    Tendsto (fun t : ℝ ↦ ∫ x, Real.exp (-t * ∑ S, (x S : ℝ)) ∂μ) (𝓝[>] 0) (𝓝 1) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := 𝓝[>] (0 : ℝ))
    (F := fun t (x : V → ℝ≥0) ↦ Real.exp (-t * ∑ S, (x S : ℝ)))
    (f := fun x ↦ Real.exp (-0 * ∑ S, (x S : ℝ))) (fun _ ↦ 1)
    (Eventually.of_forall fun t ↦ (by fun_prop : Continuous fun x : V → ℝ≥0 ↦
      Real.exp (-t * ∑ S, (x S : ℝ))).aestronglyMeasurable) ?_ (integrable_const 1) ?_
  · simpa using h
  · filter_upwards [self_mem_nhdsWithin] with t ht
    refine ae_of_all _ fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    have := mul_nonneg (le_of_lt ht)
      (Finset.sum_nonneg (s := Finset.univ) fun S _ ↦ (x S).coe_nonneg)
    linarith
  · exact ae_of_all _ fun x ↦
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-t * ∑ S, (x S : ℝ))).tendsto 0).mono_left
        nhdsWithin_le_nhds

/-- **Tightness from the Laplace transforms** on the orthant: a sequence of probability measures
on `V → ℝ≥0` whose Laplace transforms along the diagonal, `∫ exp (-t ∑ S, x S)`, converge at every
`t > 0` to a limit `L` with `L t → 1` as `t → 0⁺` is tight. -/
theorem isTightMeasureSet_range_of_tendsto_integral_exp_neg_mul_sum
    {μ : ℕ → Measure (V → ℝ≥0)} [∀ n, IsProbabilityMeasure (μ n)] {L : ℝ → ℝ}
    (hL : Tendsto L (𝓝[>] 0) (𝓝 1))
    (h : ∀ t : ℝ, 0 < t →
      Tendsto (fun n ↦ ∫ x, Real.exp (-t * ∑ S, (x S : ℝ)) ∂(μ n)) atTop (𝓝 (L t))) :
    IsTightMeasureSet (Set.range μ) := by
  set σ : (V → ℝ≥0) → ℝ≥0 := fun x ↦ ∑ S, x S with hσ
  have hσc : Continuous σ := by fun_prop
  have hmap : ∀ n t, ∫ y, Real.exp (-t * y) ∂((μ n).map σ) =
      ∫ x, Real.exp (-t * ∑ S, (x S : ℝ)) ∂(μ n) := by
    intro n t
    rw [integral_map hσc.aemeasurable
      (by fun_prop : Continuous fun y : ℝ≥0 ↦ Real.exp (-t * y)).aestronglyMeasurable]
    simp [hσ]
  have : ∀ n, IsProbabilityMeasure ((μ n).map σ) := fun n ↦
    Measure.isProbabilityMeasure_map hσc.aemeasurable
  have ht := isTightMeasureSet_range_of_tendsto_integral_exp_neg_mul (μ := fun n ↦ (μ n).map σ)
    hL fun t ht ↦ by simpa only [hmap] using h t ht
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at ht ⊢
  intro ε hε
  obtain ⟨K, hK, hKε⟩ := ht ε hε
  obtain ⟨R, hR⟩ := hK.bddAbove
  refine ⟨Set.pi univ fun _ ↦ Icc 0 R, isCompact_univ_pi fun _ ↦ isCompact_Icc, ?_⟩
  rintro _ ⟨n, rfl⟩
  refine le_trans (measure_mono ?_) ((Measure.le_map_apply hσc.aemeasurable _).trans
    (hKε _ ⟨n, rfl⟩))
  intro x hx
  obtain ⟨S, hS⟩ : ∃ S, R < x S := by
    by_contra hcon
    push Not at hcon
    exact hx fun S _ ↦ ⟨(x S).2, hcon S⟩
  simp only [mem_preimage, mem_compl_iff]
  intro hxK
  have h1 : σ x ≤ R := hR hxK
  have h2 : x S ≤ σ x := Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_univ S)
  exact absurd (h2.trans h1) (not_le.2 hS)

namespace ProbabilityMeasure

/-- **The continuity theorem for Laplace transforms** on the orthant `V → ℝ≥0` (`V` finite): if
the Laplace transforms `w ↦ ∫ exp (-⟨w, x⟩)` of probability measures `μ n` converge at every
`w ≥ 0` to the Laplace transform of a probability measure `μ₀`, then `μ n → μ₀` weakly. -/
theorem tendsto_of_tendsto_integral_exp_neg_dotProduct {μ : ℕ → ProbabilityMeasure (V → ℝ≥0)}
    {μ₀ : ProbabilityMeasure (V → ℝ≥0)}
    (h : ∀ w : V → ℝ, 0 ≤ w → Tendsto (fun n ↦ ∫ x, Real.exp (-(w ⬝ᵥ fun S ↦ (x S : ℝ)))
      ∂(μ n : Measure (V → ℝ≥0))) atTop
      (𝓝 (∫ x, Real.exp (-(w ⬝ᵥ fun S ↦ (x S : ℝ))) ∂(μ₀ : Measure (V → ℝ≥0))))) :
    Tendsto μ atTop (𝓝 μ₀) := by
  classical
  have hdiag : ∀ (t : ℝ) (x : V → ℝ≥0),
      ((fun _ ↦ t) ⬝ᵥ fun S ↦ (x S : ℝ)) = t * ∑ S, (x S : ℝ) := by
    intro t x
    simp [dotProduct, Finset.mul_sum]
  have h_tight : IsTightMeasureSet {(μ n : Measure (V → ℝ≥0)) | n} :=
    isTightMeasureSet_range_of_tendsto_integral_exp_neg_mul_sum
      (tendsto_integral_exp_neg_mul_sum_nhdsGT_zero (μ₀ : Measure (V → ℝ≥0)))
      fun t ht ↦ by simpa only [hdiag, neg_mul] using h (fun _ ↦ t) fun _ ↦ ht.le
  set A : Set ((V → ℝ≥0) →ᵇ ℝ) := {f | ∃ w : V → ℝ, 0 ≤ w ∧
    ⇑f = fun x : V → ℝ≥0 ↦ Real.exp (-(w ⬝ᵥ fun S ↦ (x S : ℝ)))} with hAdef
  have hA : ∀ f ∈ A ∪ star A, f ∈ A := by
    rintro f (hf | hf)
    · exact hf
    · obtain ⟨w, hw, hfw⟩ := hf
      refine ⟨w, hw, funext fun x ↦ ?_⟩
      have := congrFun hfw x
      simpa using this
  have hclosure : ∀ f ∈ Submonoid.closure (A ∪ star A), f ∈ A := by
    intro f hf
    induction hf using Submonoid.closure_induction with
    | mem f hf => exact hA f hf
    | one => exact ⟨0, le_rfl, funext fun x ↦ by simp⟩
    | mul f g _ _ hf hg =>
      obtain ⟨w, hw, hfw⟩ := hf
      obtain ⟨w', hw', hgw⟩ := hg
      refine ⟨w + w', add_nonneg hw hw', funext fun x ↦ ?_⟩
      rw [coe_mul, Pi.mul_apply, hfw, hgw, ← Real.exp_add, add_dotProduct, neg_add]
  have hmem : ∀ g ∈ StarAlgebra.adjoin ℝ A, Tendsto (fun n ↦ ∫ x, g x ∂(μ n : Measure _))
      atTop (𝓝 (∫ x, g x ∂(μ₀ : Measure (V → ℝ≥0)))) := by
    intro g hg
    have hg' : g ∈ Submodule.span ℝ (Submonoid.closure (A ∪ star A) : Set ((V → ℝ≥0) →ᵇ ℝ)) := by
      rw [← Algebra.adjoin_eq_span]
      exact hg
    clear hg
    induction hg' using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨w, hw, hfw⟩ := hclosure f hf
      simpa [hfw] using h w hw
    | zero => simp
    | add f g _ _ hf hg =>
      simpa [integral_add (f.integrable _) (g.integrable _)] using hf.add hg
    | smul c f _ hf => simpa [integral_const_mul] using hf.const_mul c
  refine tendsto_of_tight_of_separatesPoints ℝ h_tight (A := StarAlgebra.adjoin ℝ A) ?_ hmem
  intro x y hxy
  obtain ⟨S, hS⟩ := Function.ne_iff.1 hxy
  have hw : (0 : V → ℝ) ≤ Pi.single S 1 := Pi.single_nonneg.2 zero_le_one
  obtain ⟨f, hf⟩ := exists_boundedContinuousFunction_exp_neg_dotProduct hw
  refine ⟨f, ⟨toContinuousMapStarₐ ℝ f, StarSubalgebra.mem_map.2
    ⟨f, StarAlgebra.subset_adjoin ℝ A ⟨_, hw, hf⟩, rfl⟩, rfl⟩, ?_⟩
  rw [hf]
  intro hxy'
  refine hS (NNReal.coe_injective ?_)
  simpa [single_dotProduct] using Real.exp_injective hxy'

/-- **The continuity theorem for Laplace transforms** on the orthant `V → ℝ≥0`, as an
equivalence: probability measures `μ n` converge weakly to `μ₀` if and only if their Laplace
transforms converge to that of `μ₀` at every `w ≥ 0`. -/
theorem tendsto_iff_tendsto_integral_exp_neg_dotProduct {μ : ℕ → ProbabilityMeasure (V → ℝ≥0)}
    {μ₀ : ProbabilityMeasure (V → ℝ≥0)} :
    Tendsto μ atTop (𝓝 μ₀) ↔
      ∀ w : V → ℝ, 0 ≤ w → Tendsto (fun n ↦ ∫ x, Real.exp (-(w ⬝ᵥ fun S ↦ (x S : ℝ)))
        ∂(μ n : Measure (V → ℝ≥0))) atTop
        (𝓝 (∫ x, Real.exp (-(w ⬝ᵥ fun S ↦ (x S : ℝ))) ∂(μ₀ : Measure (V → ℝ≥0)))) := by
  refine ⟨fun hμ w hw ↦ ?_, tendsto_of_tendsto_integral_exp_neg_dotProduct⟩
  obtain ⟨f, hf⟩ := exists_boundedContinuousFunction_exp_neg_dotProduct hw
  simpa [hf] using ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hμ f

/-- **The continuity theorem for Laplace transforms** for laws on `V → ℝ` carried by the
nonnegative orthant (`V` finite): if probability measures `ν n` and `ν₀` give full mass to
`{x | 0 ≤ x}` and the Laplace transforms `w ↦ ∫ exp (-⟨w, x⟩)` of the `ν n` converge to that of
`ν₀` at every `w ≥ 0`, then `ν n → ν₀` weakly. -/
theorem tendsto_of_tendsto_integral_exp_neg_dotProduct_of_ae_nonneg
    {ν : ℕ → ProbabilityMeasure (V → ℝ)} {ν₀ : ProbabilityMeasure (V → ℝ)}
    (hν : ∀ n, ∀ᵐ x ∂(ν n : Measure (V → ℝ)), 0 ≤ x)
    (hν₀ : ∀ᵐ x ∂(ν₀ : Measure (V → ℝ)), 0 ≤ x)
    (h : ∀ w : V → ℝ, 0 ≤ w →
      Tendsto (fun n ↦ ∫ x, Real.exp (-(w ⬝ᵥ x)) ∂(ν n : Measure (V → ℝ))) atTop
        (𝓝 (∫ x, Real.exp (-(w ⬝ᵥ x)) ∂(ν₀ : Measure (V → ℝ))))) :
    Tendsto ν atTop (𝓝 ν₀) := by
  set φ : (V → ℝ) → (V → ℝ≥0) := fun x S ↦ (x S).toNNReal with hφ
  have hm : Measurable φ := by fun_prop
  have hc : Continuous fun x : V → ℝ≥0 ↦ fun S ↦ (x S : ℝ) := by fun_prop
  have hid : ∀ x : V → ℝ, 0 ≤ x → (fun S ↦ ((φ x S : ℝ≥0) : ℝ)) = x := fun x hx ↦
    funext fun S ↦ Real.coe_toNNReal _ (hx S)
  have hback : ∀ ρ : ProbabilityMeasure (V → ℝ), (∀ᵐ x ∂(ρ : Measure (V → ℝ)), 0 ≤ x) →
      (ρ.map hm.aemeasurable).map hc.measurable.aemeasurable = ρ := by
    intro ρ hρ
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map hc.measurable hm]
    conv_rhs => rw [← Measure.map_id (μ := (ρ : Measure (V → ℝ)))]
    refine Measure.map_congr ?_
    filter_upwards [hρ] with x hx
    exact hid x hx
  have hlap : ∀ ρ : ProbabilityMeasure (V → ℝ), (∀ᵐ x ∂(ρ : Measure (V → ℝ)), 0 ≤ x) →
      ∀ w : V → ℝ, ∫ x, Real.exp (-(w ⬝ᵥ fun S ↦ (x S : ℝ)))
        ∂((ρ.map hm.aemeasurable : ProbabilityMeasure (V → ℝ≥0)) : Measure (V → ℝ≥0)) =
        ∫ x, Real.exp (-(w ⬝ᵥ x)) ∂(ρ : Measure (V → ℝ)) := by
    intro ρ hρ w
    rw [ProbabilityMeasure.toMeasure_map, integral_map hm.aemeasurable
      (by fun_prop : Continuous fun x : V → ℝ≥0 ↦
        Real.exp (-(w ⬝ᵥ fun S ↦ (x S : ℝ)))).aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [hρ] with x hx
    rw [hid x hx]
  have hlim := tendsto_of_tendsto_integral_exp_neg_dotProduct
    (μ := fun n ↦ (ν n).map hm.aemeasurable) (μ₀ := ν₀.map hm.aemeasurable) fun w hw ↦ by
      simpa only [hlap _ (hν _), hlap _ hν₀] using h w hw
  have h2 := tendsto_map_of_tendsto_of_continuous _ _ hlim hc
  simpa only [hback _ (hν _), hback _ hν₀] using h2

/-- **The continuity theorem for Laplace transforms** for laws on `V → ℝ` carried by the
nonnegative orthant, as an equivalence: for probability measures `ν n` and `ν₀` giving full mass
to `{x | 0 ≤ x}`, `ν n → ν₀` weakly if and only if the Laplace transforms converge at every
`w ≥ 0`. -/
theorem tendsto_iff_tendsto_integral_exp_neg_dotProduct_of_ae_nonneg
    {ν : ℕ → ProbabilityMeasure (V → ℝ)} {ν₀ : ProbabilityMeasure (V → ℝ)}
    (hν : ∀ n, ∀ᵐ x ∂(ν n : Measure (V → ℝ)), 0 ≤ x)
    (hν₀ : ∀ᵐ x ∂(ν₀ : Measure (V → ℝ)), 0 ≤ x) :
    Tendsto ν atTop (𝓝 ν₀) ↔
      ∀ w : V → ℝ, 0 ≤ w →
        Tendsto (fun n ↦ ∫ x, Real.exp (-(w ⬝ᵥ x)) ∂(ν n : Measure (V → ℝ))) atTop
          (𝓝 (∫ x, Real.exp (-(w ⬝ᵥ x)) ∂(ν₀ : Measure (V → ℝ)))) := by
  refine ⟨fun hlim w hw ↦ ?_, tendsto_of_tendsto_integral_exp_neg_dotProduct_of_ae_nonneg hν hν₀⟩
  obtain ⟨f, hf⟩ := exists_boundedContinuousFunction_exp_neg_dotProduct hw
  set g : (V → ℝ) →ᵇ ℝ := f.compContinuous ⟨fun x S ↦ (x S).toNNReal, by fun_prop⟩
  have hg : ∀ ρ : ProbabilityMeasure (V → ℝ), (∀ᵐ x ∂(ρ : Measure (V → ℝ)), 0 ≤ x) →
      ∫ x, g x ∂(ρ : Measure (V → ℝ)) = ∫ x, Real.exp (-(w ⬝ᵥ x)) ∂(ρ : Measure (V → ℝ)) := by
    intro ρ hρ
    refine integral_congr_ae ?_
    filter_upwards [hρ] with x hx
    have hx' : (fun S ↦ ((x S).toNNReal : ℝ)) = x := funext fun S ↦ Real.coe_toNNReal _ (hx S)
    simp only [g, compContinuous_apply, hf]
    simp only [ContinuousMap.coe_mk, hx']
  have := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim g
  simpa only [hg _ (hν _), hg _ hν₀] using this

end ProbabilityMeasure

end MeasureTheory

namespace MeasureTheory

/-! ### Laws on vectors of counts and their generating functions -/

section CountVectors

variable {I : Type*} [Fintype I]

/-- Two probability laws on vectors of counts with the same generating function on the cube are
equal. -/
theorem ext_of_integral_prod_pow_of_isProbabilityMeasure (μ ν : Measure (I → ℕ))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ s : I → ℝ, s ∈ Set.Icc (0 : I → ℝ) 1 →
      ∫ x, ∏ i, s i ^ x i ∂μ = ∫ x, ∏ i, s i ^ x i ∂ν) : μ = ν := by
  classical
  set c : (I → ℕ) → (I → ℝ) := fun j i => (j i : ℝ) with hc
  have hcm : Measurable c := Measurable.of_discrete
  have hcinj : Function.Injective c := fun a b h => funext fun i =>
    Nat.cast_injective (R := ℝ) (congrFun h i)
  have hp1 : IsProbabilityMeasure (μ.map c) := Measure.isProbabilityMeasure_map hcm.aemeasurable
  have hp2 : IsProbabilityMeasure (ν.map c) := Measure.isProbabilityMeasure_map hcm.aemeasurable
  have hexp : ∀ (w : I → ℝ) (j : I → ℕ), Real.exp (-(w ⬝ᵥ fun i => (j i : ℝ))) =
      ∏ i, Real.exp (-w i) ^ j i := fun w j => by
    rw [dotProduct, ← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Real.exp_nat_mul]
    ring_nf
  have hlap : ∀ w : I → ℝ, 0 ≤ w →
      ∫ x, Real.exp (-(w ⬝ᵥ x)) ∂(μ.map c) = ∫ x, Real.exp (-(w ⬝ᵥ x)) ∂(ν.map c) := by
    intro w hw
    rw [integral_map hcm.aemeasurable (by fun_prop), integral_map hcm.aemeasurable (by fun_prop)]
    simp only [hc, hexp]
    exact h (fun i => Real.exp (-w i))
      ⟨fun i => (Real.exp_pos _).le, fun i => Real.exp_le_one_iff.2 (neg_nonpos.2 (hw i))⟩
  have hae : ∀ μ : Measure (I → ℕ), ∀ᵐ x ∂(μ.map c), 0 ≤ x := fun μ =>
    (ae_map_iff hcm.aemeasurable (measurableSet_le measurable_const measurable_id)).2
      (ae_of_all _ fun j i => Nat.cast_nonneg _)
  let ν₁ : ProbabilityMeasure (I → ℝ) := ⟨_, hp1⟩
  let ν₂ : ProbabilityMeasure (I → ℝ) := ⟨_, hp2⟩
  have hν : ν₁ = ν₂ := tendsto_nhds_unique tendsto_const_nhds
    (ProbabilityMeasure.tendsto_of_tendsto_integral_exp_neg_dotProduct_of_ae_nonneg
      (ν := fun _ => ν₁) (ν₀ := ν₂) (fun _ => hae _) (hae _) fun w hw => by
        simp only [ν₁, ν₂, ProbabilityMeasure.coe_mk, hlap w hw]
        exact tendsto_const_nhds)
  have hmap := congrArg Subtype.val hν
  refine Measure.ext_iff_singleton.2 fun j => ?_
  have hpre : c ⁻¹' {c j} = {j} := by
    rw [← Set.image_singleton, hcinj.preimage_image]
  have h := congrArg (fun μ : Measure (I → ℝ) => μ {c j}) hmap
  change (μ.map c) {c j} = (ν.map c) {c j} at h
  rwa [Measure.map_apply hcm (measurableSet_singleton _),
    Measure.map_apply hcm (measurableSet_singleton _), hpre] at h

/-- **Finite measures on vectors of counts are determined by their generating functions** on the
cube `[0, 1]^I`. -/
theorem ext_of_integral_prod_pow (μ ν : Measure (I → ℕ)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ s : I → ℝ, s ∈ Set.Icc (0 : I → ℝ) 1 →
      ∫ x, ∏ i, s i ^ x i ∂μ = ∫ x, ∏ i, s i ^ x i ∂ν) : μ = ν := by
  have huniv : μ Set.univ = ν Set.univ := by
    have h1 := h 1 ⟨zero_le_one, le_rfl⟩
    simp only [Pi.one_apply, one_pow, Finset.prod_const_one, integral_const, smul_eq_mul,
      mul_one] at h1
    exact (measureReal_eq_measureReal_iff).1 h1
  rcases eq_or_ne (μ Set.univ) 0 with h0 | h0
  · have h0' : ν Set.univ = 0 := huniv ▸ h0
    rw [Measure.measure_univ_eq_zero.1 h0, Measure.measure_univ_eq_zero.1 h0']
  have htop : μ Set.univ ≠ ⊤ := measure_ne_top μ _
  have hp1 : IsProbabilityMeasure ((μ Set.univ)⁻¹ • μ) :=
    ⟨by rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h0 htop]⟩
  have hp2 : IsProbabilityMeasure ((μ Set.univ)⁻¹ • ν) :=
    ⟨by rw [Measure.smul_apply, smul_eq_mul, ← huniv, ENNReal.inv_mul_cancel h0 htop]⟩
  have key := ext_of_integral_prod_pow_of_isProbabilityMeasure ((μ Set.univ)⁻¹ • μ)
    ((μ Set.univ)⁻¹ • ν) fun s hs => by
      rw [integral_smul_measure, integral_smul_measure, h s hs]
  refine Measure.ext_iff_singleton.2 fun j => ?_
  have hj := congrArg (fun μ : Measure (I → ℕ) => μ {j}) key
  simp only [Measure.smul_apply, smul_eq_mul] at hj
  exact (ENNReal.mul_right_inj (ENNReal.inv_ne_zero.2 htop) (ENNReal.inv_ne_top.2 h0)).1 hj

end CountVectors

end MeasureTheory
