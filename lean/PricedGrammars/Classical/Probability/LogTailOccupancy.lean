/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.SlowlyVaryingOccupancy

/-!
# Occupancy when minus the logarithm of the probability has a power tail

Let `P` be a probability law on a countable set whose values of positive probability have
`P{τ} = b e^{−X(τ)}`, `b > 0`, and let `x ^ a P(X > x) → c` as the real `x` tends to infinity, with
`a, c > 0`. Then the mass of the values of probability at most `1/x` is `~ c / (ln x) ^ a`. It
varies slowly, so by Karlin's occupancy theorem among `N` independent draws the number of distinct
values is `~ c N / (ln N) ^ a`, in mean and almost surely, and the new-value probability, that the
next draw is a value not seen before, is `~ c / (ln N) ^ a`.

## Main results

* `ProbabilityTheory.Occupancy.tendsto_log_rpow_mul_rareMass` — the mass of the rare values, for any
  limit `c`.
* `ProbabilityTheory.Occupancy.regularlyVarying_rareMass_of_tail` — its slow variation, at `c > 0`.
* `ProbabilityTheory.Occupancy.tendsto_distinctCount_of_log_tail`,
  `ProbabilityTheory.Occupancy.ae_tendsto_distinctCountUpto_of_log_tail`,
  `ProbabilityTheory.Occupancy.tendsto_newValueProb_of_log_tail` — the three limits.

## Modeling decisions

* The factor `b` lets the law be a law conditioned on an event, whose probabilities are those of the
  unconditioned law over a constant. It does not enter the limits.

## Scope

* The tail is a power with a constant limit `c > 0`; a power times a slowly varying function is not
  treated. No rate is given.
* For a law whose values of positive probability have probability `q ^ {X(τ)}`, `0 < q < 1`, with
  `X` in the natural numbers and `n ^ a P(X > n) → c`, the limits of the distinct count are in
  another module (`ProbabilityTheory.Occupancy.tendsto_distinctCount_mul_of_tail`).

## Tags

occupancy, distinct count, new-value probability, power tail, slowly varying
-/

@[expose] public section

open Filter MeasureTheory Topology RegularVariation

noncomputable section

namespace ProbabilityTheory.Occupancy

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T]
variable {P : Measure T} [IsProbabilityMeasure P] {X : T → ℝ} {a b c : ℝ}

omit [MeasurableSingletonClass T] [Countable T] in
/-- If `x ^ a P(X > x) → c` with `a > 0`, then `x ^ a P(X ≥ x) → c`. Here `P` is a probability law.
-/
theorem tendsto_rpow_mul_measureReal_le (ha : 0 < a)
    (h : Tendsto (fun x : ℝ => x ^ a * P.real {τ | x < X τ}) atTop (𝓝 c)) :
    Tendsto (fun x : ℝ => x ^ a * P.real {τ | x ≤ X τ}) atTop (𝓝 c) := by
  have hsub : Tendsto (fun x : ℝ => x - 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have hr : Tendsto (fun x : ℝ => (x / (x - 1)) ^ a) atTop (𝓝 1) := by
    have h1 : Tendsto (fun x : ℝ => 1 + (x - 1)⁻¹) atTop (𝓝 (1 + 0)) :=
      (tendsto_inv_atTop_zero.comp hsub).const_add 1
    rw [add_zero] at h1
    have h2 := (Real.continuousAt_rpow_const 1 a (Or.inr ha.le)).tendsto.comp h1
    rw [Real.one_rpow] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with x hx
    have : x - 1 ≠ 0 := by linarith
    simp only [Function.comp_apply]
    congr 1
    field_simp
    ring
  have hup := hr.mul (h.comp hsub)
  rw [one_mul] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h hup ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with x hx
    exact mul_le_mul_of_nonneg_left (measureReal_mono fun τ (hτ : x < X τ) => hτ.le)
      (Real.rpow_nonneg hx.le _)
  · filter_upwards [eventually_gt_atTop 1] with x hx
    have hx1 : 0 < x - 1 := by linarith
    simp only [Function.comp_apply]
    rw [Real.div_rpow (by linarith) hx1.le, ← mul_assoc,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos hx1 a).ne']
    refine mul_le_mul_of_nonneg_left (measureReal_mono fun τ (hτ : x ≤ X τ) => ?_)
      (Real.rpow_nonneg (by linarith) _)
    exact (sub_one_lt x).trans_le hτ

omit [MeasurableSingletonClass T] in
/-- The mass of the rare values as a tail of `X`: `ℓ(x) = P(X ≥ ln x + ln b)` at `x > 0`. Here `P`
is a probability law with `P{τ} = b e^{−X(τ)}` at its values of positive probability, and `b > 0`.
-/
theorem rareMass_eq (hb : 0 < b) (hX : ∀ τ, atomMass P τ ≠ 0 → atomMass P τ = b * Real.exp (-X τ))
    {x : ℝ} (hx : 0 < x) : rareMass P x = P.real {τ | Real.log x + Real.log b ≤ X τ} := by
  refine measureReal_congr ?_
  have hae : ∀ᵐ τ ∂P, atomMass P τ ≠ 0 := by
    rw [ae_iff, ← Set.biUnion_of_singleton {τ | ¬atomMass P τ ≠ 0},
      measure_biUnion_null_iff (Set.to_countable _)]
    intro τ hτ
    have : atomMass P τ = 0 := by simpa using hτ
    exact (ENNReal.toReal_eq_zero_iff _).1 this |>.resolve_right (measure_ne_top _ _)
  filter_upwards [hae] with τ hτ
  refine propext ?_
  change atomMass P τ ≤ 1 / x ↔ Real.log x + Real.log b ≤ X τ
  rw [hX τ hτ, ← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul hb.ne' (Real.exp_pos _).ne', Real.log_exp, one_div, Real.log_inv]
  constructor <;> intro h <;> linarith

omit [MeasurableSingletonClass T] in
/-- **The mass of the rare values**: `(ln x) ^ a P{τ : P{τ} ≤ 1/x} → c`. Here `P` is a probability
law with `P{τ} = b e^{−X(τ)}` at its values of positive probability, `a, b > 0`, and
`x ^ a P(X > x) → c` as `x → ∞`. -/
theorem tendsto_log_rpow_mul_rareMass (ha : 0 < a) (hb : 0 < b)
    (hX : ∀ τ, atomMass P τ ≠ 0 → atomMass P τ = b * Real.exp (-X τ))
    (h : Tendsto (fun x : ℝ => x ^ a * P.real {τ | x < X τ}) atTop (𝓝 c)) :
    Tendsto (fun x : ℝ => Real.log x ^ a * rareMass P x) atTop (𝓝 c) := by
  have hl : Tendsto (fun x : ℝ => Real.log x + Real.log b) atTop atTop :=
    tendsto_atTop_add_const_right _ _ Real.tendsto_log_atTop
  have hr : Tendsto (fun x : ℝ => (Real.log x / (Real.log x + Real.log b)) ^ a) atTop (𝓝 1) := by
    have h1 : Tendsto (fun x : ℝ => 1 - Real.log b * (Real.log x + Real.log b)⁻¹) atTop
        (𝓝 (1 - Real.log b * 0)) :=
      ((tendsto_inv_atTop_zero.comp hl).const_mul _).const_sub 1
    rw [mul_zero, sub_zero] at h1
    have h2 := (Real.continuousAt_rpow_const 1 a (Or.inr ha.le)).tendsto.comp h1
    rw [Real.one_rpow] at h2
    refine h2.congr' ?_
    filter_upwards [hl.eventually_gt_atTop 0] with x hx
    simp only [Function.comp_apply]
    congr 1
    field_simp
    ring
  have h3 := hr.mul ((tendsto_rpow_mul_measureReal_le ha h).comp hl)
  rw [one_mul] at h3
  refine h3.congr' ?_
  filter_upwards [hl.eventually_gt_atTop 0, Real.tendsto_log_atTop.eventually_gt_atTop 0,
    eventually_gt_atTop 0] with x hx hx1 hx0
  simp only [Function.comp_apply]
  rw [rareMass_eq hb hX hx0, Real.div_rpow hx1.le hx.le, ← mul_assoc,
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos hx a).ne']

omit [MeasurableSingletonClass T] in
/-- **The mass of the rare values varies slowly.** Here `P` is a probability law with
`P{τ} = b e^{−X(τ)}` at its values of positive probability, `a, b, c > 0`, and `x ^ a P(X > x) → c`
as `x → ∞`. -/
theorem regularlyVarying_rareMass_of_tail (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hX : ∀ τ, atomMass P τ ≠ 0 → atomMass P τ = b * Real.exp (-X τ))
    (h : Tendsto (fun x : ℝ => x ^ a * P.real {τ | x < X τ}) atTop (𝓝 c)) :
    RegularlyVarying (rareMass P) 0 := fun lam hlam => by
  have h1 := tendsto_log_rpow_mul_rareMass ha hb hX h
  have hl : Tendsto (fun x : ℝ => lam * x) atTop atTop := tendsto_id.const_mul_atTop hlam
  have hl2 : Tendsto (fun x : ℝ => Real.log (lam * x)) atTop atTop :=
    Real.tendsto_log_atTop.comp hl
  have hr : Tendsto (fun x : ℝ => (Real.log x / Real.log (lam * x)) ^ a) atTop (𝓝 1) := by
    have h2 : Tendsto (fun x : ℝ => 1 - Real.log lam * (Real.log (lam * x))⁻¹) atTop
        (𝓝 (1 - Real.log lam * 0)) :=
      ((tendsto_inv_atTop_zero.comp hl2).const_mul _).const_sub 1
    rw [mul_zero, sub_zero] at h2
    have h3 := (Real.continuousAt_rpow_const 1 a (Or.inr ha.le)).tendsto.comp h2
    rw [Real.one_rpow] at h3
    refine h3.congr' ?_
    filter_upwards [hl2.eventually_gt_atTop 0, eventually_gt_atTop 0] with x hx hx0
    simp only [Function.comp_apply]
    congr 1
    rw [eq_div_iff hx.ne', sub_mul, one_mul, mul_assoc, inv_mul_cancel₀ hx.ne', mul_one,
      Real.log_mul hlam.ne' hx0.ne', add_sub_cancel_left]
  have h4 := (hr.mul (h1.comp hl)).div h1 hc.ne'
  rw [one_mul, div_self hc.ne'] at h4
  rw [Real.rpow_zero]
  refine h4.congr' ?_
  filter_upwards [hl2.eventually_gt_atTop 0, Real.tendsto_log_atTop.eventually_gt_atTop 0]
    with x hx hx1
  simp only [Function.comp_apply, Pi.div_apply]
  rw [Real.div_rpow hx1.le hx.le, ← mul_assoc, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hx a).ne',
    mul_div_mul_left _ _ (Real.rpow_pos_of_pos hx1 a).ne']

section Limits

variable (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
  (hX : ∀ τ, atomMass P τ ≠ 0 → atomMass P τ = b * Real.exp (-X τ))
  (h : Tendsto (fun x : ℝ => x ^ a * P.real {τ | x < X τ}) atTop (𝓝 c))
include ha hb hc hX h

/-- **The mean number of distinct values**: `𝔼 U(N) · (ln N) ^ a / N → c`, where `U(N)` counts the
distinct values among `N` independent draws. Here `P` is a probability law with `P{τ} = b e^{−X(τ)}`
at its values of positive probability, `a, b, c > 0`, and `x ^ a P(X > x) → c` as `x → ∞`. -/
theorem tendsto_distinctCount_of_log_tail :
    Tendsto (fun N : ℕ => (∫ ω, ((distinctCount ω : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N => P)) *
      (Real.log N ^ a / N)) atTop (𝓝 c) := by
  have hRV := regularlyVarying_rareMass_of_tail ha hb hc hX h
  have h1 := (tendsto_integral_distinctCount_div_rareMass hRV).mul
    ((tendsto_log_rpow_mul_rareMass ha hb hX h).comp tendsto_natCast_atTop_atTop)
  rw [one_mul] at h1
  refine h1.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_pos_of_regularlyVarying hRV (rareMass_nonneg P))] with N hN
  simp only [Function.comp_apply]
  field_simp

/-- **The number of distinct values almost surely**: `U(N) · (ln N) ^ a / N → c` along almost every
sequence of independent draws. Here `P` is a probability law with `P{τ} = b e^{−X(τ)}` at its values
of positive probability, `a, b, c > 0`, and `x ^ a P(X > x) → c` as `x → ∞`. -/
theorem ae_tendsto_distinctCountUpto_of_log_tail :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun N : ℕ => distinctCountUpto N ω * (Real.log N ^ a / N)) atTop (𝓝 c) := by
  have hRV := regularlyVarying_rareMass_of_tail ha hb hc hX h
  filter_upwards [ae_tendsto_distinctCountUpto_div_rareMass hRV] with ω hω
  have h1 := hω.mul ((tendsto_log_rpow_mul_rareMass ha hb hX h).comp tendsto_natCast_atTop_atTop)
  rw [one_mul] at h1
  refine h1.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_pos_of_regularlyVarying hRV (rareMass_nonneg P))] with N hN
  simp only [Function.comp_apply]
  field_simp

/-- **The new-value probability** after `N` draws, times `(ln N) ^ a`, tends to `c`. Here `P` is a
probability law with `P{τ} = b e^{−X(τ)}` at its values of positive probability, `a, b, c > 0`, and
`x ^ a P(X > x) → c` as `x → ∞`. -/
theorem tendsto_newValueProb_of_log_tail :
    Tendsto (fun N : ℕ => Real.log N ^ a * newValueProb P N) atTop (𝓝 c) := by
  have hRV := regularlyVarying_rareMass_of_tail ha hb hc hX h
  have h1 := (tendsto_newValueProb_div_rareMass hRV).mul
    ((tendsto_log_rpow_mul_rareMass ha hb hX h).comp tendsto_natCast_atTop_atTop)
  rw [one_mul] at h1
  refine h1.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_pos_of_regularlyVarying hRV (rareMass_nonneg P))] with N hN
  simp only [Function.comp_apply]
  field_simp

end Limits

end ProbabilityTheory.Occupancy
