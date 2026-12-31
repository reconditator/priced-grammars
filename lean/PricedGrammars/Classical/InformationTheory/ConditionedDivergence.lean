/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.ConditionalProbability

/-!
# The divergence of a conditioned measure from its measure

Condition a finite measure `μ` on any measurable space on a measurable event `A` of positive
mass. The conditioned measure `μ[|A] = μ(A)⁻¹ · μ|_A` has density `μ(A)⁻¹` on `A` with respect to
`μ`, so its Kullback–Leibler divergence from `μ` is the surprise `−ln μ(A)` of the event, up to
the correction term `μ(Ω) − 1` that Mathlib's divergence carries between measures of different
total mass. For a probability measure the correction vanishes: conditioning on an event costs
exactly `−ln` of its probability, and the exponential of that cost is `1/μ(A)`, the mean number of
independent draws of `μ` until one lands in `A`.

## Main results

* `InformationTheory.klDiv_cond` — for a finite measure `μ` and a measurable `A` with
  `μ A ≠ 0`, `klDiv (μ[|A]) μ = ENNReal.ofReal (−ln μ(A) + μ(Ω) − 1)`.
* `InformationTheory.klDiv_cond_of_isProbabilityMeasure` — for a probability measure the
  divergence is `ENNReal.ofReal (−ln μ(A))`.
* `InformationTheory.inv_measure_eq_ofReal_exp_klDiv_cond` — for a probability measure,
  `μ(A)⁻¹` is the exponential of that divergence.

## Modeling decisions

* The divergence is Mathlib's `InformationTheory.klDiv`, valued in `[0, ∞]`, on an arbitrary
  measurable space: no countability of the carrier is assumed, so the statement covers laws of
  infinite objects (paths, trees) as well as laws on countable sets.
* The conditioned measure is Mathlib's `ProbabilityTheory.cond`. The real number `−ln μ(A)` is
  read from `μ(A)` by `toReal`.
* The countable-carrier form for the divergence `InformationTheory.discreteRelEntropy` is the
  separate theorem `InformationTheory.discreteRelEntropy_cond`; the two divergences are different
  objects and neither statement is an instance of the other.

## Scope

* The event must be measurable and of positive mass: at `μ(A) = 0` the conditioned measure is the
  zero measure and the identity is not claimed.
* The measure must be finite; a σ-finite measure of infinite mass is not treated.

## References

* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley, 2006, ch. 2.

## Tags

Kullback–Leibler divergence, conditional probability, rejection sampling
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InformationTheory

variable {α : Type*} [MeasurableSpace α]

/-- **The divergence of a conditioned finite measure from the measure.** For a finite measure `μ`
and a measurable event `A` of positive mass, `klDiv (μ[|A]) μ = −ln μ(A) + μ(Ω) − 1`. -/
theorem klDiv_cond (μ : Measure α) [IsFiniteMeasure μ] {A : Set α} (hA : MeasurableSet A)
    (h0 : μ A ≠ 0) :
    klDiv (μ[|A]) μ = ENNReal.ofReal (-Real.log (μ A).toReal + μ.real Set.univ - 1) := by
  have hc : μ[|A] = (μ A)⁻¹ • μ.restrict A := rfl
  have hinv : (μ A)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr h0
  have hac : μ[|A] ≪ μ := by
    rw [hc]
    exact Measure.AbsolutelyContinuous.smul_left
      Measure.restrict_le_self.absolutelyContinuous _
  have : IsProbabilityMeasure (μ[|A]) := cond_isProbabilityMeasure h0
  have hrn : (μ[|A]).rnDeriv μ =ᵐ[μ[|A]] fun _ => (μ A)⁻¹ := by
    have h1 := hac.ae_le (Measure.rnDeriv_smul_left_of_ne_top (μ.restrict A) μ hinv)
    have h2 := hac.ae_le (Measure.rnDeriv_restrict_self μ hA)
    filter_upwards [h1, h2, ae_cond_mem hA] with x hx1 hx2 hx3
    rw [hc, hx1, Pi.smul_apply, hx2, Set.indicator_of_mem hx3]
    simp
  have hllr : llr (μ[|A]) μ =ᵐ[μ[|A]] fun _ => -Real.log (μ A).toReal := by
    filter_upwards [hrn] with x hx
    rw [llr_def]
    simp only [hx, ENNReal.toReal_inv, Real.log_inv]
  rw [klDiv_of_ac_of_integrable hac ((integrable_congr hllr).mpr (integrable_const _)),
    integral_congr_ae hllr]
  simp

/-- **Conditioning costs the surprise of the event.** For a probability measure `μ` on any
measurable space and a measurable event `A` of positive probability, the Kullback–Leibler
divergence of `μ[|A]` from `μ` is `−ln μ(A)`. -/
theorem klDiv_cond_of_isProbabilityMeasure (μ : Measure α) [IsProbabilityMeasure μ] {A : Set α}
    (hA : MeasurableSet A) (h0 : μ A ≠ 0) :
    klDiv (μ[|A]) μ = ENNReal.ofReal (-Real.log (μ A).toReal) := by
  rw [klDiv_cond μ hA h0]
  simp

/-- **The inverse probability of an event is the exponential of the conditioning divergence.** For a
probability measure `μ` and a measurable event `A` of positive probability, `μ(A)⁻¹` is the
exponential of the divergence of `μ[|A]` from `μ`. -/
theorem inv_measure_eq_ofReal_exp_klDiv_cond (μ : Measure α) [IsProbabilityMeasure μ]
    {A : Set α} (hA : MeasurableSet A) (h0 : μ A ≠ 0) :
    (μ A)⁻¹ = ENNReal.ofReal (Real.exp (klDiv (μ[|A]) μ).toReal) := by
  have hAtop : μ A ≠ ∞ := measure_ne_top μ A
  have ha : 0 < (μ A).toReal := ENNReal.toReal_pos h0 hAtop
  have ha1 : (μ A).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := μ) (s := A))
  rw [klDiv_cond_of_isProbabilityMeasure μ hA h0,
    ENNReal.toReal_ofReal (neg_nonneg.mpr (Real.log_nonpos ha.le ha1)), Real.exp_neg,
    Real.exp_log ha, ENNReal.ofReal_inv_of_pos ha, ENNReal.ofReal_toReal hAtop]

end InformationTheory
