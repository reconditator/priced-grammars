/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ConditionalProbability
public import PricedGrammars.Classical.InformationTheory.DataProcessing

/-!
# The relative entropy of a conditional law

Condition a probability law `P` on a countable set on an event `A` of positive probability. The
conditional law `P(· | A)` has density `1/P(A)` on `A` and `0` off it, and its relative entropy
from `P` is `−ln P(A)`: the information an observer gains on learning that `A` happened. Its
exponential is `1/P(A)`, the mean number of independent draws of `P` until one lands in `A`.

## Main results

* `InformationTheory.discreteRelEntropy_cond` — for a probability law `P` on a countable set with
  measurable points and an event `A` with `0 < P(A)`, the relative entropy of `P(· | A)` from `P`
  is `ENNReal.ofReal (−ln P(A))`.
* `InformationTheory.inv_measure_eq_ofReal_exp_discreteRelEntropy_cond` — under the same
  hypotheses, `P(A)⁻¹` is the exponential of that relative entropy.

## Modeling decisions

* The relative entropy is `InformationTheory.discreteRelEntropy`, the sum over outcomes of the
  nonnegative integrand `klTerm q p = q·ln(q/p) − q + p`, in `[0, ∞]`. The outcomes off `A`
  contribute their whole `P`-mass to the sum, and the `−q + p` parts cancel only in total, since
  both laws have mass `1`.
* The conditional law is Mathlib's `ProbabilityTheory.cond`. The real number `−ln P(A)` is read
  in `ℝ` from `P(A)` by `toReal` and carried to `[0, ∞]` by `ENNReal.ofReal`; it is nonnegative
  because `P(A) ≤ 1`.

## Scope

* The law lives on a countable set with measurable points; general measurable spaces are not
  treated.
* The event must have positive probability: at `P(A) = 0` the conditional is the zero measure, and
  the identity is not claimed.

## Tags

relative entropy, conditional law, Kullback–Leibler divergence, rejection sampling
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InformationTheory

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T]

/-- **The relative entropy of a conditional law is the surprise of its event.** For a probability
law `P` on a countable set and an event `A` with `0 < P(A)`, the relative entropy of `P(· | A)`
from `P` is `−ln P(A)`. -/
theorem discreteRelEntropy_cond (P : Measure T) [IsProbabilityMeasure P] {A : Set T}
    (hA : 0 < P A) :
    discreteRelEntropy (P[|A]) P = ENNReal.ofReal (-Real.log (P A).toReal) := by
  set a := (P A).toReal with ha_def
  have hAtop : P A ≠ ∞ := measure_ne_top P A
  have ha : 0 < a := ENNReal.toReal_pos hA.ne' hAtop
  have ha1 : a ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have hAm : MeasurableSet A := (Set.to_countable A).measurableSet
  set C : ℝ≥0∞ := ENNReal.ofReal (a⁻¹ * Real.log a⁻¹ - a⁻¹ + 1) with hC
  have hterm : ∀ τ, klTerm ((P[|A]) {τ}).toReal (P {τ}).toReal =
      A.indicator (fun τ => P {τ}) τ * C + Aᶜ.indicator (fun τ => P {τ}) τ := by
    intro τ
    have hp : 0 ≤ (P {τ}).toReal := ENNReal.toReal_nonneg
    rw [cond_apply hAm]
    by_cases hτ : τ ∈ A
    · rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hτ), Set.indicator_of_mem hτ,
        Set.indicator_of_notMem (show τ ∉ Aᶜ from fun h => h hτ), add_zero, ENNReal.toReal_mul,
        ENNReal.toReal_inv, ← ha_def, klTerm_mul_self (inv_nonneg.mpr ha.le) hp,
        ENNReal.ofReal_mul hp, ENNReal.ofReal_toReal (measure_ne_top P _)]
    · rw [Set.inter_singleton_eq_empty.mpr hτ, measure_empty, mul_zero,
        Set.indicator_of_notMem hτ, Set.indicator_of_mem (show τ ∈ Aᶜ from hτ), zero_mul,
        zero_add, ENNReal.toReal_zero, klTerm_of_nonpos le_rfl,
        ENNReal.ofReal_toReal (measure_ne_top P _)]
  have hval : a * (a⁻¹ * Real.log a⁻¹ - a⁻¹ + 1) = -Real.log a - 1 + a := by
    rw [Real.log_inv]
    field_simp
  have hnn : 0 ≤ a * (a⁻¹ * Real.log a⁻¹ - a⁻¹ + 1) := by
    rw [hval]
    linarith [Real.log_le_sub_one_of_pos ha]
  rw [discreteRelEntropy_eq, discDiv, tsum_congr hterm,
    ENNReal.tsum_add, ENNReal.tsum_mul_right,
    Measure.tsum_indicator_apply_singleton P A hAm,
    Measure.tsum_indicator_apply_singleton P Aᶜ hAm.compl, prob_compl_eq_one_sub hAm,
    ← ENNReal.ofReal_toReal hAtop, ← ha_def, hC, ← ENNReal.ofReal_mul ha.le,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ ha.le, ← ENNReal.ofReal_add hnn (by linarith),
    hval]
  ring_nf

/-- **The inverse probability of an event is the exponential of the conditional law's relative
entropy.** For a probability law `P` on a countable set and an event `A` with `0 < P(A)`, `P(A)⁻¹`
is the exponential of the relative entropy of `P(· | A)` from `P`. -/
theorem inv_measure_eq_ofReal_exp_discreteRelEntropy_cond (P : Measure T)
    [IsProbabilityMeasure P] {A : Set T} (hA : 0 < P A) :
    (P A)⁻¹ = ENNReal.ofReal (Real.exp (discreteRelEntropy (P[|A]) P).toReal) := by
  have hAtop : P A ≠ ∞ := measure_ne_top P A
  have ha : 0 < (P A).toReal := ENNReal.toReal_pos hA.ne' hAtop
  have ha1 : (P A).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  rw [discreteRelEntropy_cond P hA,
    ENNReal.toReal_ofReal (neg_nonneg.mpr (Real.log_nonpos ha.le ha1)), Real.exp_neg,
    Real.exp_log ha, ENNReal.ofReal_inv_of_pos ha, ENNReal.ofReal_toReal hAtop]

end InformationTheory
