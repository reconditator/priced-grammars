/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Geometric contraction and Chebyshev at a rate

Two abstract steps for a contracting iteration measured with noise: a contracting real sequence is
at most a geometric envelope, and a second-moment bound at a rate `r` bounds the probability of a
norm of at least a multiple of `r`, uniformly in `r`.

## Main results

* `contract_le_pow` — for a real sequence with `a (t + 1) ≤ q·a t` and `0 ≤ q`,
  `a t ≤ q^t·a 0`.
* `measure_norm_ge_le_lintegral_sq_div` — Chebyshev at a normed-space-valued random variable:
  the measure of `{‖e‖ ≥ ε}` is at most the second moment over `ε²`, for `0 < ε < ⊤`.
* `measure_norm_ge_mul_le` — the same at a rate: a second moment at most `C·r²` (with `K > 0`,
  `r > 0`) bounds the measure of `{‖e‖ ≥ K·r}` by `C/K²`, uniformly in `r`.

## Modeling decisions

* **Abstract statements.** The contraction is about a real sequence `a` with a
  one-step bound `a (t + 1) ≤ q * a t`; the Chebyshev bounds are about a random variable in a
  normed space under an arbitrary measure.
* **Second moments in `ℝ≥0∞`.** The moment hypotheses are lower integrals of `‖e‖ₑ ^ 2`, so no
  integrability side condition is needed beyond almost-everywhere strong measurability.

## Scope

The contraction bound is an exhibited envelope, not a rate claim about any particular iteration, and
no round count to a target radius is stated. The Chebyshev bounds take the second-moment bound as
a hypothesis and do not derive it; no notion of boundedness in probability for a sequence of
random variables is defined here.

## References

* P. Billingsley, *Probability and Measure*, 3rd ed., Wiley, 1995.

## Tags

contraction, Chebyshev, second moment
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace MeasureTheory

/-! ### Geometric contraction -/

section Rounds

variable {a : ℕ → ℝ} {q : ℝ}

/-- **Geometric contraction.** A sequence contracting by `q` at every step is at most `q^t` times
its start. Here `0 ≤ q`. -/
theorem _root_.Real.contract_le_pow (hq : 0 ≤ q) (hstep : ∀ t, a (t + 1) ≤ q * a t) (t : ℕ) :
    a t ≤ q ^ t * a 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
      calc a (t + 1) ≤ q * a t := hstep t
        _ ≤ q * (q ^ t * a 0) := by
            exact mul_le_mul_of_nonneg_left ih hq
        _ = q ^ (t + 1) * a 0 := by ring

end Rounds

/-! ### Chebyshev -/

section Chebyshev

variable {Ω : Type*} [MeasurableSpace Ω] {E : Type*} [NormedAddCommGroup E]

/-- **Chebyshev, at a normed-space-valued random variable.** The measure of `{‖e‖ ≥ ε}` is at most
the second moment over `ε²`, for `0 < ε < ⊤`. -/
theorem measure_norm_ge_le_lintegral_sq_div (μ : Measure Ω) {e : Ω → E}
    (hmeas : AEStronglyMeasurable e μ) {ε : ℝ≥0∞} (hε0 : ε ≠ 0) (hεt : ε ≠ ⊤) :
    μ {ω | ε ≤ ‖e ω‖ₑ} ≤ (∫⁻ ω, ‖e ω‖ₑ ^ 2 ∂μ) / ε ^ 2 := by
  have hsub : {ω | ε ≤ ‖e ω‖ₑ} ⊆ {ω | ε ^ 2 ≤ ‖e ω‖ₑ ^ 2} := by
    intro ω h
    simp only [Set.mem_ofPred_eq] at h ⊢
    exact pow_le_pow_left' h 2
  refine le_trans (measure_mono hsub) ?_
  exact meas_ge_le_lintegral_div (hmeas.enorm.pow_const 2) (pow_ne_zero 2 hε0)
    (ENNReal.pow_ne_top hεt)

/-- **Chebyshev at a rate.** For `K > 0` and `r > 0`, if the second moment is at most `C·r²`, then
the measure of the event of a norm at least `K·r` is at most `C/K²` — uniformly in `r`, which is
what makes it an `O_p` statement rather than a bound at one sample size. -/
theorem measure_norm_ge_mul_le (μ : Measure Ω) {e : Ω → E}
    (hmeas : AEStronglyMeasurable e μ) {C K r : ℝ} (hK : 0 < K) (hr : 0 < r)
    (hsq : ∫⁻ ω, ‖e ω‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal (C * r ^ 2)) :
    μ {ω | ENNReal.ofReal (K * r) ≤ ‖e ω‖ₑ} ≤ ENNReal.ofReal (C / K ^ 2) := by
  have hKr : 0 < K * r := mul_pos hK hr
  have hε0 : ENNReal.ofReal (K * r) ≠ 0 := (ENNReal.ofReal_pos.mpr hKr).ne'
  have hsq2 : ENNReal.ofReal (K * r) ^ 2 = ENNReal.ofReal (K ^ 2 * r ^ 2) := by
    rw [← ENNReal.ofReal_pow (le_of_lt hKr)]
    congr 1
    ring
  calc μ {ω | ENNReal.ofReal (K * r) ≤ ‖e ω‖ₑ}
      ≤ (∫⁻ ω, ‖e ω‖ₑ ^ 2 ∂μ) / ENNReal.ofReal (K * r) ^ 2 :=
        measure_norm_ge_le_lintegral_sq_div μ hmeas hε0 ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (C * r ^ 2) / ENNReal.ofReal (K ^ 2 * r ^ 2) := by
        rw [hsq2]
        exact ENNReal.div_le_div_right hsq _
    _ = ENNReal.ofReal (C / K ^ 2) := by
        rw [← ENNReal.ofReal_div_of_pos (by positivity)]
        congr 1
        field_simp

end Chebyshev

end MeasureTheory
