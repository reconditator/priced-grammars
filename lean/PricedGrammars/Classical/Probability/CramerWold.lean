/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.CentralLimitTheorem


/-!
# The Cramér–Wold device, and the multivariate central limit theorem

This file proves the Cramér–Wold device on a finite-dimensional real inner-product space `E`, in a
determination form and a convergence form, and derives from it the multivariate central limit
theorem from the one-dimensional one
(`ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum_sub`) and Lévy's continuity theorem
(`MeasureTheory.ProbabilityMeasure.tendsto_iff_tendsto_charFun`). The whole content is one
`charFun` identity for a linear functional,

    `charFun (μ.map ⟪·, a⟫) u = charFun μ (u • a)`,

with which weak convergence of every one-dimensional projection *is* pointwise convergence of
characteristic functions.

## Main results

* `ProbabilityTheory.charFun_map_inner_right` — the bridge, for any measure `μ` on any real
  inner-product space with its Borel σ-algebra (no finite dimension, no finiteness of `μ`).
* `MeasureTheory.Measure.ext_of_forall_map_inner_eq` — **Cramér–Wold, determination form**: two
  finite measures on a finite-dimensional real inner-product space with the same one-dimensional
  projections are equal.
* `ProbabilityTheory.tendstoInDistribution_of_forall_inner` — **Cramér–Wold, convergence form**: a
  sequence of a.e.-measurable random vectors (on a probability space) converges in distribution to
  an a.e.-measurable `Z` as soon as every one-dimensional projection converges to that of `Z`.
* `ProbabilityTheory.tendstoInDistribution_clt` — **the multivariate central limit theorem**: for
  an i.i.d. sequence of random vectors with `X 0` in `L²`, `(√n)⁻¹ · (∑_{k<n} X k − n · E[X 0])`
  converges in distribution to any a.e.-measurable random vector whose projection `⟪Z, a⟫` has law
  `gaussianReal 0 (Var ⟪X 0, a⟫)` for every `a`.

## Modeling decisions

* Random vectors are functions `Ω → E` on a probability space, and convergence in distribution is
  mathlib's `TendstoInDistribution` with the same law `P` at every index; the limit lives on its
  own probability space `Ω'`.
* A one-dimensional projection is the pairing `x ↦ ⟪x, a⟫` with a fixed vector on the right; every
  linear functional on a finite-dimensional `E` has this form, so quantifying over `a : E` is
  quantifying over all linear functionals.
* The limit of the central limit theorem is supplied as a random vector with prescribed
  projections rather than constructed. The projection hypothesis is exactly the statement that
  the limit is the centred Gaussian with the covariance form of `X 0`. The variance enters through
  `Real.toNNReal`, which is harmless since a variance is nonnegative.

## Scope

* The determination and convergence forms, and the central limit theorem, are stated in finite
  dimension only; infinite-dimensional versions are not considered here.
* The central limit theorem is for i.i.d. sequences with a finite second moment; no
  Lindeberg-type (non-identically distributed) version and no rate of convergence are given.
* No Gaussian limit vector is constructed here: the theorem is conditional on the existence of a
  `Z` with the prescribed projections (on `EuclideanSpace ℝ ι`, mathlib's
  `ProbabilityTheory.multivariateGaussian` is a candidate limit law).

## Implementation notes

* Everything is stated for a general `[NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]`, with `[CompleteSpace E]` added for
  the central limit theorem (where the Bochner mean `∫ X 0` appears); the bridge itself needs
  neither finite dimension nor completeness.

## References

* H. Cramér and H. Wold, *Some theorems on distribution functions*, J. London Math. Soc. **11**
  (1936), 290–294.
* P. Billingsley, *Probability and Measure*, 3rd ed., Wiley, 1995, §29.

## Tags

Cramér-Wold, characteristic function, central limit theorem, convergence in distribution
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Complex

open scoped Topology

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### The `charFun` bridge for a projection -/

omit [MeasurableSpace E] [BorelSpace E] in
/-- Pairing with a fixed vector on the right is continuous. -/
theorem continuous_inner_right (a : E) : Continuous fun x : E => (inner ℝ x a : ℝ) :=
  continuous_id.inner continuous_const

/-- Pairing with a fixed vector on the right is measurable. -/
theorem measurable_inner_right (a : E) : Measurable fun x : E => (inner ℝ x a : ℝ) :=
  (continuous_inner_right a).measurable

/-- **The one-dimensional projection of a characteristic function.** Pushing a measure forward
along `x ↦ ⟪x, a⟫` and evaluating its characteristic function at `u` is evaluating the original
characteristic function at `u • a`. This is the whole content of the Cramér–Wold device. -/
theorem charFun_map_inner_right (μ : Measure E) (a : E) (u : ℝ) :
    charFun (μ.map fun x : E => (inner ℝ x a : ℝ)) u = charFun μ (u • a) := by
  rw [charFun_apply_real, charFun_apply]
  rw [integral_map (measurable_inner_right a).aemeasurable]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have h : (inner ℝ x (u • a) : ℝ) = u * (inner ℝ x a : ℝ) := real_inner_smul_right x a u
    simp only
    rw [h]
    push_cast
    ring
  · exact (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable

/-- The characteristic function of a measure, read off its one-dimensional projections. -/
theorem charFun_eq_charFun_map_inner_right_one (μ : Measure E) (a : E) :
    charFun μ a = charFun (μ.map fun x : E => (inner ℝ x a : ℝ)) 1 := by
  rw [charFun_map_inner_right μ a 1, one_smul]

/-! ### Cramér–Wold, determination form -/

variable [FiniteDimensional ℝ E]

/-- **The Cramér–Wold device, determination form.** Two finite measures on a finite-dimensional
real inner-product space that have the same law under every linear functional `⟪·, a⟫` are
equal. -/
theorem _root_.MeasureTheory.Measure.ext_of_forall_map_inner_eq {μ ν : Measure E}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ a : E, (μ.map fun x : E => (inner ℝ x a : ℝ))
      = ν.map fun x : E => (inner ℝ x a : ℝ)) :
    μ = ν := by
  refine Measure.ext_of_charFun (funext fun a => ?_)
  rw [charFun_eq_charFun_map_inner_right_one μ a, charFun_eq_charFun_map_inner_right_one ν a, h a]

/-! ### Cramér–Wold, convergence form -/

/-- **The Cramér–Wold device.** A sequence of random vectors in a finite-dimensional real
inner-product space converges in distribution as soon as every one-dimensional projection does. -/
theorem tendstoInDistribution_of_forall_inner
    {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → E} {Z : Ω' → E}
    (hX : ∀ n, AEMeasurable (X n) P) (hZ : AEMeasurable Z P')
    (h : ∀ a : E, TendstoInDistribution (fun n ω => (inner ℝ (X n ω) a : ℝ)) atTop
        (fun ω => (inner ℝ (Z ω) a : ℝ)) (fun _ => P) P') :
    TendstoInDistribution X atTop Z (fun _ => P) P' := by
  refine ⟨hX, hZ, ?_⟩
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr fun t => ?_
  have hpush : ∀ n : ℕ, P.map (fun ω => (inner ℝ (X n ω) t : ℝ))
      = (P.map (X n)).map (fun x : E => (inner ℝ x t : ℝ)) :=
    fun n => (AEMeasurable.map_map_of_aemeasurable
      (measurable_inner_right t).aemeasurable (hX n)).symm
  have hpushZ : P'.map (fun ω => (inner ℝ (Z ω) t : ℝ))
      = (P'.map Z).map (fun x : E => (inner ℝ x t : ℝ)) :=
    (AEMeasurable.map_map_of_aemeasurable
      (measurable_inner_right t).aemeasurable hZ).symm
  have hchar := (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp (h t).tendsto) 1
  simp only [ProbabilityMeasure.coe_mk] at hchar
  rw [hpushZ] at hchar
  simp only [hpush] at hchar
  simpa only [charFun_map_inner_right, one_smul, ProbabilityMeasure.coe_mk] using hchar

/-! ### The multivariate central limit theorem -/

/-- **The multivariate central limit theorem**, by Cramér–Wold. For an i.i.d. square-integrable
sequence of random vectors, the centred and `√n`-scaled partial sums converge in distribution to
any random vector whose one-dimensional projections carry the matching centred Gaussian laws. -/
theorem tendstoInDistribution_clt [CompleteSpace E]
    {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → E} {Z : Ω' → E}
    (hZm : AEMeasurable Z P') (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hL2 : MemLp (X 0) 2 P)
    (hZ : ∀ a : E, HasLaw (fun ω => (inner ℝ (Z ω) a : ℝ))
      (gaussianReal 0 (Var[fun ω => (inner ℝ (X 0 ω) a : ℝ) ; P]).toNNReal) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ •
        (∑ k ∈ Finset.range n, X k ω - (n : ℝ) • (∫ ω, X 0 ω ∂P)))
      atTop Z (fun _ => P) P' := by
  have hint : Integrable (X 0) P := hL2.integrable (by norm_num)
  have hXm : ∀ n, AEMeasurable (X n) P := fun n => (hident n).aemeasurable_fst
  refine tendstoInDistribution_of_forall_inner ?_ hZm fun a => ?_
  · intro n
    have h1 : AEMeasurable (fun ω => ∑ k ∈ Finset.range n, X k ω) P := by
      have h := Finset.aemeasurable_sum (Finset.range n)
        fun k (_ : k ∈ Finset.range n) => hXm k
      have hfun : (∑ i ∈ Finset.range n, X i) = fun ω => ∑ k ∈ Finset.range n, X k ω := by
        funext ω; exact Finset.sum_apply ω (Finset.range n) X
      rwa [hfun] at h
    exact (h1.sub aemeasurable_const).const_smul ((Real.sqrt n)⁻¹)
  · set Y : ℕ → Ω → ℝ := fun k ω => (inner ℝ (X k ω) a : ℝ) with hYdef
    have hYm : Measurable fun x : E => (inner ℝ x a : ℝ) := measurable_inner_right a
    have hYindep : iIndepFun Y P :=
      hindep.comp (fun _ : ℕ => fun x : E => (inner ℝ x a : ℝ)) fun _ => hYm
    have hYident : ∀ i, IdentDistrib (Y i) (Y 0) P P := fun i => (hident i).comp hYm
    have hYL2 : MemLp (Y 0) 2 P := by
      refine MemLp.mono (hL2.const_smul (‖a‖ : ℝ)) ?_ ?_
      · exact (continuous_inner_right a).comp_aestronglyMeasurable hL2.aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun ω => ?_
        have hb : ‖(inner ℝ (X 0 ω) a : ℝ)‖ ≤ ‖(‖a‖ • X 0 ω : E)‖ := by
          rw [norm_smul]
          simp only [Real.norm_eq_abs, abs_norm]
          calc |(inner ℝ (X 0 ω) a : ℝ)| ≤ ‖X 0 ω‖ * ‖a‖ := abs_real_inner_le_norm _ _
            _ = ‖a‖ * ‖X 0 ω‖ := by ring
        exact hb
    have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub (X := Y)
      (Y := fun ω => (inner ℝ (Z ω) a : ℝ)) (hZ a) hYL2 hYindep hYident
    refine hclt.congr (fun n => Filter.Eventually.of_forall fun ω => ?_)
      (Filter.Eventually.of_forall fun ω => rfl)
    have hmean : P[Y 0] = (inner ℝ (∫ ω, X 0 ω ∂P) a : ℝ) := by
      rw [hYdef]
      simp only
      have h1 : ∀ ω, (inner ℝ (X 0 ω) a : ℝ) = (inner ℝ a (X 0 ω) : ℝ) :=
        fun ω => real_inner_comm _ _
      simp only [h1]
      rw [integral_inner hint a, real_inner_comm]
    rw [hYdef]
    simp only
    rw [real_inner_smul_left, inner_sub_left, sum_inner, real_inner_smul_left, hmean]

end ProbabilityTheory
