/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.StepAtSharesPersistence
public import PricedGrammars.Solver.NewtonFromBelow
public import PricedGrammars.Solver.OneBitEnvelope
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedSolveDynamics
import PricedGrammars.Classical.Calculus.QuadraticPhase
import PricedGrammars.Classical.NonnegMatrix.AffineSupersolutionCertificate
import PricedGrammars.Solver.ChargedNewton
import PricedGrammars.Solver.ChargedNewtonSchedule
import PricedGrammars.Solver.TangentSpectralMargin

/-!
# The rate of Newton's step from below, and the bracket closed from both sides

For a positive subsolution `x` of the pricing equation write `δ_R = Γ(R)/x(R) − 1` for the relative
error seen from below, measured against the state, and `ξ = max_R δ_R`. After Newton's step from
below in the reciprocal of the solved charge the relative error at `R` is at most
`δ_R(2ξ − δ_R)/(2ξ + 1)`, the same envelope as for the step from above with the roles of state and
solved charge exchanged. So the iteration from below gains at least one bit a step, doubles the
number of correct bits once the error is small, and has the step count of the iteration from above
(`Skeleton.errorNorm_newtonIter_structuralBound_le`). Run together, the two iterations close a
bracket of the solved charge from both sides.

## Main definitions

* `Skeleton.newtonIterBelow` — the iteration of Newton's step from below.

## Main results

At a positive charge and positive unnormalised shares, with `Γ` a nonnegative fixed point:

* `Skeleton.relError_newtonStepBelow_le_onebitEnvelope` — the envelope at each rule, from a positive
  subsolution.
* `Skeleton.errorNorm_newtonStepBelow_le_and_le_min` — the error `ξ` becomes at most
  `ξ²/(2ξ + 1) ≤ min(ξ/2, ξ²)`.
* `Skeleton.monotone_newtonIterBelow`, `Skeleton.newtonIterBelow_le`,
  `Skeleton.tendsto_newtonIterBelow` — from every subsolution, the state `0` included, the iteration
  is nondecreasing, stays below `Γ` and converges to it.
* `Skeleton.errorNorm_newtonIterBelow_le_inv_pow`,
  `Skeleton.errorNorm_newtonIterBelow_le_of_stepCount_le` — the error after `j` steps and the step
  count, from a positive subsolution.
* `Skeleton.newtonStepBelow_zero`, `Skeleton.isSubsolution_chargedPhiAtShares_zero` — the start:
  the step from the state `0` is `Φ(0)`, a positive subsolution.
* `Skeleton.errorNorm_newtonIterBelow_leastCharge_le` — at a share vector on a productive skeleton,
  started at the constant state of the least charge, an explicit number of steps reaches tolerance
  `0 < ε ≤ 1/2`.
* `Skeleton.newtonIter_bracket`, `Skeleton.newtonIter_le_mul_newtonIterBelow` — the two-sided
  bracket from a subsolution and a supersolution, and, from a positive subsolution, its relative
  width after enough steps on both sides.
* `Skeleton.inv_conductance_le_and_le_energy` — the bracket of one step on each side, read as the
  reciprocal of a conductance and an energy.

## Modeling decisions

* The error of a state below `Γ` is measured against the state: `errorNorm x Γ = max_R (Γ(R) −
  x(R))/x(R)`. The library's `errorNorm Γ y` measures a state above `Γ` against `Γ`. In both cases
  the smaller vector is the denominator.
* The envelope needs a positive state; the order and the limit do not.
* `Γ` is a hypothesised nonnegative fixed point; there is at most one, and a productive skeleton has
  one.

## Scope

* Exact arithmetic: rounding of the iterates from below is not treated here.
* The constant start is stated for share vectors. For unnormalised shares it can fail to be a
  subsolution (`Skeleton.not_isSubsolution_const_of_lt_sum`); the start `Φ(0)` serves there, and its
  step count is stated through its own error, not through the skeleton's constants.

## Tags

Newton iteration, quadratic convergence, step count, bracket, solved charge
-/

@[expose] public section

open Filter

open scoped BigOperators ENNReal Matrix Topology

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {γ m : G.ProdFun}

/-! ### The envelope -/

section Envelope

variable (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {Γ x : V → ℝ}
  (hΓ : G.IsNonnegFixedPoint γ m Γ) (hx : G.IsSubsolution γ m x) (hx0 : ∀ S, 0 < x S)

include hγ hm hΓ hx hx0 in
omit [DecidableEq V] in
/-- The relative error seen from below at a positive subsolution, against a nonnegative fixed point
`Γ`, lies between `0` and its norm, at a positive charge and positive unnormalised shares. -/
theorem relError_mem_of_isSubsolution (R : V) :
    0 ≤ relError x Γ R ∧ relError x Γ R ≤ errorNorm x Γ := by
  have hle := ChargedSolveBracket.le_of_isSubsolution_of_isSupersolution hγ hm hx
    hΓ.isSupersolution R
  have h0 : 0 ≤ relError x Γ R := div_nonneg (sub_nonneg.2 hle) (hx0 R).le
  refine ⟨h0, ?_⟩
  have h := Matrix.div_le_weightedSupNorm x (errorVec x Γ) R
  rwa [errorVec_apply, abs_of_nonneg (sub_nonneg.2 hle)] at h

include hγ hm hΓ hx hx0 in
/-- The envelope in the reciprocal coordinate: with `μ = errorNorm x Γ`,
`(2μ + 1)/x⁻(R) ≤ (2μ + 2)/x(R) − Γ(R)/x(R)²`, for a positive subsolution `x`, its step from below
`x⁻` and a nonnegative fixed point `Γ`, at a positive charge and positive unnormalised shares. -/
theorem inv_newtonStepBelow_le (R : V) :
    (newtonStepBelow γ m x R)⁻¹ ≤
      ((2 * errorNorm x Γ + 2) * (x R)⁻¹ - Γ R * (x R)⁻¹ ^ 2) / (2 * errorNorm x Γ + 1) := by
  set μ := errorNorm x Γ with hμ
  have hμ0 : 0 ≤ μ := Matrix.weightedSupNorm_nonneg _ _
  have hc : (0 : ℝ) < 2 * μ + 1 := by linarith
  have hΓpos : ∀ S, 0 < Γ S := UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm hΓ
  rw [newtonStepBelow, inv_inv]
  refine Matrix.inv_one_sub_mulVec_le_of_affine_le (reciprocalTangentMap_nonneg hm x)
    (realRadius_reciprocalTangentMap_lt_one hγ hm hx)
    (z := fun S => ((2 * μ + 2) * (x S)⁻¹ - Γ S * (x S)⁻¹ ^ 2) / (2 * μ + 1)) (fun R => ?_) R
  have hn : (0 : ℝ) < G.n R := by exact_mod_cast Nat.pos_of_ne_zero (G.n_ne_zero R)
  have hpx : ∀ p : G.Production R, 0 < G.prodCharge γ x p := fun p =>
    prodCharge_pos_of_pos_charge hγ hx.1 p
  have hpΓ : ∀ p : G.Production R, 0 < G.prodCharge γ Γ p := fun p =>
    prodCharge_pos_of_pos_charge hγ hΓ.1 p
  rw [reciprocalTangentConst_add_mulVec]
  have hprod : ∀ p : G.Production R, G.prodCharge γ (fun S => x S ^ 2 *
      (((2 * μ + 2) * (x S)⁻¹ - Γ S * (x S)⁻¹ ^ 2) / (2 * μ + 1))) p =
      ((2 * μ + 2) * G.prodCharge γ x p - G.prodCharge γ Γ p) / (2 * μ + 1) := by
    intro p
    have h : ∀ S, (G.mult R p S : ℝ) * (x S ^ 2 *
        (((2 * μ + 2) * (x S)⁻¹ - Γ S * (x S)⁻¹ ^ 2) / (2 * μ + 1))) =
        ((2 * μ + 2) * ((G.mult R p S : ℝ) * x S) - (G.mult R p S : ℝ) * Γ S) / (2 * μ + 1) := by
      intro S
      have := (hx0 S).ne'
      field_simp
    simp only [prodCharge]
    rw [Finset.sum_congr rfl fun S _ => h S, ← Finset.sum_div, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    field_simp
    ring
  set t := Γ R * (x R)⁻¹ with ht
  -- each production by the square `(γ_Γ(p) − t·γ_x(p))² ≥ 0`
  have hterm : ∀ p : G.Production R, m R p * G.prodCharge γ (fun S => x S ^ 2 *
      (((2 * μ + 2) * (x S)⁻¹ - Γ S * (x S)⁻¹ ^ 2) / (2 * μ + 1))) p / G.prodCharge γ x p ^ 2 ≤
      ((2 * μ + 2 - 2 * t) * (m R p * (G.prodCharge γ x p)⁻¹) +
        t ^ 2 * (m R p * (G.prodCharge γ Γ p)⁻¹)) / (2 * μ + 1) := by
    intro p
    have h1 := hpx p
    have h2 := hpΓ p
    rw [hprod p]
    have hsq : 0 ≤ m R p * ((G.prodCharge γ Γ p - t * G.prodCharge γ x p) ^ 2 /
        (G.prodCharge γ x p ^ 2 * G.prodCharge γ Γ p)) :=
      mul_nonneg (hm R p).le (div_nonneg (sq_nonneg _) (mul_pos (pow_pos h1 2) h2).le)
    have hid : ((2 * μ + 2 - 2 * t) * (m R p * (G.prodCharge γ x p)⁻¹) +
        t ^ 2 * (m R p * (G.prodCharge γ Γ p)⁻¹)) / (2 * μ + 1) -
        m R p * (((2 * μ + 2) * G.prodCharge γ x p - G.prodCharge γ Γ p) / (2 * μ + 1)) /
          G.prodCharge γ x p ^ 2 =
        m R p * ((G.prodCharge γ Γ p - t * G.prodCharge γ x p) ^ 2 /
        (G.prodCharge γ x p ^ 2 * G.prodCharge γ Γ p)) / (2 * μ + 1) := by
      field_simp
      ring
    have := div_nonneg hsq hc.le
    linarith
  have hg : (G.n R : ℝ)⁻¹ * ∑ p : G.Production R, m R p * (G.prodCharge γ x p)⁻¹ ≤ (x R)⁻¹ := by
    have h := inv_anti₀ (hx0 R) (hx.2 R)
    rwa [chargedPhiAtShares_apply, inv_div, div_eq_inv_mul] at h
  have hgΓ : (G.n R : ℝ)⁻¹ * ∑ p : G.Production R, m R p * (G.prodCharge γ Γ p)⁻¹ = (Γ R)⁻¹ := by
    have h : (G.chargedPhiAtShares γ m Γ R)⁻¹ = (Γ R)⁻¹ := by rw [hΓ.2 R]
    rw [chargedPhiAtShares_apply, inv_div, div_eq_inv_mul] at h
    exact h
  have hcoef : 0 ≤ 2 * μ + 2 - 2 * t := by
    have h := (relError_mem_of_isSubsolution hγ hm hΓ hx hx0 R).2
    have h3 : relError x Γ R = t - 1 := by
      have := (hx0 R).ne'
      rw [relError_apply, ht]
      field_simp
    rw [h3] at h
    linarith
  calc (G.n R : ℝ)⁻¹ * ∑ p : G.Production R, m R p * G.prodCharge γ (fun S => x S ^ 2 *
        (((2 * μ + 2) * (x S)⁻¹ - Γ S * (x S)⁻¹ ^ 2) / (2 * μ + 1))) p / G.prodCharge γ x p ^ 2
      ≤ (G.n R : ℝ)⁻¹ * ∑ p : G.Production R,
        ((2 * μ + 2 - 2 * t) * (m R p * (G.prodCharge γ x p)⁻¹) +
        t ^ 2 * (m R p * (G.prodCharge γ Γ p)⁻¹)) / (2 * μ + 1) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => hterm p) (inv_nonneg.2 hn.le)
    _ = ((2 * μ + 2 - 2 * t) * ((G.n R : ℝ)⁻¹ * ∑ p : G.Production R,
          m R p * (G.prodCharge γ x p)⁻¹) + t ^ 2 * ((G.n R : ℝ)⁻¹ * ∑ p : G.Production R,
          m R p * (G.prodCharge γ Γ p)⁻¹)) / (2 * μ + 1) := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        ring
    _ ≤ ((2 * μ + 2 - 2 * t) * (x R)⁻¹ + t ^ 2 * (Γ R)⁻¹) / (2 * μ + 1) := by
        rw [hgΓ]
        exact div_le_div_of_nonneg_right
          (add_le_add_left (mul_le_mul_of_nonneg_left hg hcoef) _) hc.le
    _ = _ := by
        have := (hΓpos R).ne'
        have := (hx0 R).ne'
        rw [ht]
        field_simp
        ring

include hγ hm hΓ hx hx0 in
/-- **The envelope of the step from below, at each rule.** With `δ_R = Γ(R)/x(R) − 1` and
`ξ = max_R δ_R`, the relative error `Γ(R)/x⁻(R) − 1` is at most `δ_R(2ξ − δ_R)/(2ξ + 1)`, for a
positive subsolution `x`, its step from below `x⁻` and a nonnegative fixed point `Γ`, at a positive
charge and positive unnormalised shares. -/
theorem relError_newtonStepBelow_le_onebitEnvelope (R : V) :
    relError (newtonStepBelow γ m x) Γ R ≤ onebitEnvelope (errorNorm x Γ) (relError x Γ R) := by
  have hμ0 : 0 ≤ errorNorm x Γ := Matrix.weightedSupNorm_nonneg _ _
  have hc : (0 : ℝ) < 2 * errorNorm x Γ + 1 := by linarith
  have hΓpos : ∀ S, 0 < Γ S := UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm hΓ
  have hy := newtonStepBelow_pos hγ hm hx R
  have h := mul_le_mul_of_nonneg_left (inv_newtonStepBelow_le hγ hm hΓ hx hx0 R) (hΓpos R).le
  have h1 : relError (newtonStepBelow γ m x) Γ R = Γ R * (newtonStepBelow γ m x R)⁻¹ - 1 := by
    rw [relError_apply]
    have := hy.ne'
    field_simp
  rw [h1]
  refine (sub_le_sub_right h 1).trans (le_of_eq ?_)
  have := (hx0 R).ne'
  rw [onebitEnvelope, relError_apply]
  field_simp
  ring

include hγ hm hΓ hx hx0 in
/-- **The rate of the step from below**: with `ξ` the greatest relative error of a positive
subsolution seen from below, against a nonnegative fixed point `Γ`, the error after the step is at
most `ξ²/(2ξ + 1)`, which is at most `min(ξ/2, ξ²)` and strictly below `ξ/2` when `ξ > 0`. The
charge is positive and the shares are positive and unnormalised. -/
theorem errorNorm_newtonStepBelow_le_and_le_min :
    errorNorm (newtonStepBelow γ m x) Γ ≤ errorNorm x Γ ^ 2 / (2 * errorNorm x Γ + 1) ∧
      errorNorm x Γ ^ 2 / (2 * errorNorm x Γ + 1) ≤ min (errorNorm x Γ / 2) (errorNorm x Γ ^ 2) ∧
      (0 < errorNorm x Γ →
        errorNorm x Γ ^ 2 / (2 * errorNorm x Γ + 1) < errorNorm x Γ / 2) := by
  set μ := errorNorm x Γ with hμ
  have hμ0 : 0 ≤ μ := Matrix.weightedSupNorm_nonneg _ _
  have hc : (0 : ℝ) < 2 * μ + 1 := by linarith
  refine ⟨?_, le_min ?_ ?_, fun h => ?_⟩
  · have hq : 0 ≤ μ ^ 2 / (2 * μ + 1) := div_nonneg (sq_nonneg _) hc.le
    refine (Matrix.weightedSupNorm_le_iff_div hq).2 fun R => ?_
    have hle := newtonStepBelow_le hγ hm hx hΓ R
    rw [errorVec_apply, abs_of_nonneg (sub_nonneg.2 hle)]
    refine (relError_newtonStepBelow_le_onebitEnvelope hγ hm hΓ hx hx0 R).trans ?_
    rw [onebitEnvelope, ← hμ]
    refine div_le_div_of_nonneg_right ?_ hc.le
    nlinarith [sq_nonneg (relError x Γ R - μ)]
  · rw [div_le_div_iff₀ hc two_pos]
    nlinarith
  · exact div_le_self (sq_nonneg _) (by linarith)
  · rw [div_lt_div_iff₀ hc two_pos]
    nlinarith

end Envelope

/-! ### The iteration -/

/-- **The iteration from below**: `j` steps of `newtonStepBelow` from `x`. -/
noncomputable def newtonIterBelow (γ m : G.ProdFun) (x : V → ℝ) (j : ℕ) : V → ℝ :=
  (newtonStepBelow γ m)^[j] x

/-- After no step the iteration is at the state `x`. -/
@[simp]
theorem newtonIterBelow_zero (x : V → ℝ) : newtonIterBelow γ m x 0 = x := rfl

/-- One more step of the iteration from below. -/
theorem newtonIterBelow_succ (x : V → ℝ) (j : ℕ) :
    newtonIterBelow γ m x (j + 1) = newtonStepBelow γ m (newtonIterBelow γ m x j) :=
  Function.iterate_succ_apply' _ _ _

section Iteration

variable (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {Γ x : V → ℝ}
  (hΓ : G.IsNonnegFixedPoint γ m Γ) (hx : G.IsSubsolution γ m x)

include hγ hm hx in
/-- Every iterate from a subsolution is a subsolution, at a positive charge and positive
unnormalised shares. -/
theorem isSubsolution_newtonIterBelow (j : ℕ) :
    G.IsSubsolution γ m (newtonIterBelow γ m x j) := by
  induction j with
  | zero => exact hx
  | succ j ih =>
    rw [newtonIterBelow_succ]
    exact isSubsolution_newtonStepBelow hγ hm ih

include hγ hm hx in
/-- **The iteration from a subsolution is nondecreasing**, at a positive charge and positive
unnormalised shares. -/
theorem monotone_newtonIterBelow : Monotone (newtonIterBelow γ m x) := by
  refine monotone_nat_of_le_succ fun j R => ?_
  rw [newtonIterBelow_succ]
  exact le_newtonStepBelow hγ hm (isSubsolution_newtonIterBelow hγ hm hx j) R

include hγ hm hx hΓ in
/-- **The iteration from a subsolution stays below the solved charge**, at a positive charge and
positive unnormalised shares. -/
theorem newtonIterBelow_le (j : ℕ) : newtonIterBelow γ m x j ≤ Γ :=
  ChargedSolveBracket.le_of_isSubsolution_of_isSupersolution hγ hm
    (isSubsolution_newtonIterBelow hγ hm hx j) hΓ.isSupersolution

include hγ hm hx in
/-- From a positive subsolution every iterate is positive, at a positive charge and positive
unnormalised shares. -/
theorem newtonIterBelow_pos (hx0 : ∀ S, 0 < x S) (j : ℕ) (R : V) :
    0 < newtonIterBelow γ m x j R :=
  (hx0 R).trans_le (monotone_newtonIterBelow hγ hm hx (Nat.zero_le j) R)

include hγ hm hΓ hx in
/-- **The error of the iteration from below** after `j` steps from a positive subsolution is at most
`((1 + 1/ξ)^{2^j} − 1)⁻¹`, `ξ` the error at the start, both against a nonnegative fixed point `Γ`,
at a positive charge and positive unnormalised shares. -/
theorem errorNorm_newtonIterBelow_le_inv_pow (hx0 : ∀ S, 0 < x S) (j : ℕ) :
    errorNorm (newtonIterBelow γ m x j) Γ ≤ ((1 + 1 / errorNorm x Γ) ^ (2 ^ j) - 1)⁻¹ := by
  have hnn : ∀ k, 0 ≤ errorNorm (newtonIterBelow γ m x k) Γ := fun k =>
    Matrix.weightedSupNorm_nonneg _ _
  have hstep : ∀ k, errorNorm (newtonIterBelow γ m x (k + 1)) Γ
      ≤ Real.quadStep (errorNorm (newtonIterBelow γ m x k) Γ) := by
    intro k
    rw [newtonIterBelow_succ]
    exact (errorNorm_newtonStepBelow_le_and_le_min hγ hm hΓ
      (isSubsolution_newtonIterBelow hγ hm hx k) (newtonIterBelow_pos hγ hm hx hx0 k)).1
  rcases eq_or_lt_of_le (hnn 0) with h0 | h0
  · have hvan : ∀ k, errorNorm (newtonIterBelow γ m x k) Γ = 0 := by
      intro k
      induction k with
      | zero => exact h0.symm
      | succ k ih =>
        refine le_antisymm ?_ (hnn (k + 1))
        have := hstep k
        rwa [ih, Real.quadStep, show (0 : ℝ) ^ 2 / (2 * 0 + 1) = 0 by norm_num] at this
    have hx00 : errorNorm x Γ = 0 := hvan 0
    rw [hvan j, hx00]
    norm_num
  · have hmaj := Real.le_quadMajorant hnn h0 hstep j
    rwa [Real.quadMajorant, one_div] at hmaj

include hγ hm hΓ hx in
/-- **The step count of the iteration from below**: from a positive subsolution with error `ξ`
against a nonnegative fixed point `Γ`, every index at least `stepCount ξ ε` has error at most
`ε > 0`, at a positive charge and positive unnormalised shares. -/
theorem errorNorm_newtonIterBelow_le_of_stepCount_le (hx0 : ∀ S, 0 < x S) {ε : ℝ} (hε : 0 < ε)
    {j : ℕ} (hj : stepCount (errorNorm x Γ) ε ≤ j) :
    errorNorm (newtonIterBelow γ m x j) Γ ≤ ε := by
  have hbound := errorNorm_newtonIterBelow_le_inv_pow hγ hm hΓ hx hx0 j
  rcases eq_or_lt_of_le (Matrix.weightedSupNorm_nonneg x (errorVec x Γ)) with h0 | h0
  · have hx00 : errorNorm x Γ = 0 := h0.symm
    rw [hx00] at hbound
    norm_num at hbound
    linarith
  · have hmaj : errorNorm (newtonIterBelow γ m x j) Γ ≤ Real.quadMajorant (errorNorm x Γ) j := by
      rwa [Real.quadMajorant, one_div]
    exact hmaj.trans (Real.quadMajorant_le_of_ceil_le h0 hε hj)

include hγ hm hx hΓ in
/-- **The iteration from below converges to the solved charge**, from every subsolution, the state
`0` included, at a positive charge and positive unnormalised shares. -/
theorem tendsto_newtonIterBelow : Tendsto (newtonIterBelow γ m x) atTop (𝓝 Γ) := by
  -- the plain iteration of the pricing map lies below and converges
  have hlow : ∀ (j : ℕ) (R : V), ((G.chargedPhiAtShares γ m)^[j] 0) R ≤
      newtonIterBelow γ m x j R := by
    intro j
    induction j with
    | zero => exact fun R => hx.1 R
    | succ j ih =>
      intro R
      rw [Function.iterate_succ_apply', newtonIterBelow_succ]
      exact (chargedPhiAtShares_mono_of_nonneg hγ hm (ChargedLfp.iterate_zero_nonneg
        (fun R p => (hγ R p).le) (fun R p => (hm R p).le) j) ih R).trans
        (chargedPhiAtShares_le_newtonStepBelow hγ hm (isSubsolution_newtonIterBelow hγ hm hx j) R)
  refine tendsto_pi_nhds.2 fun R => tendsto_of_tendsto_of_tendsto_of_le_of_le ?_
    tendsto_const_nhds (fun j => hlow j R) fun j => newtonIterBelow_le hγ hm hΓ hx j R
  rw [← congrFun (ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint hγ hm hΓ) R]
  exact ChargedLfp.tendsto_iterate_zero_apply_of_isSupersolution hγ hm hΓ.isSupersolution R

end Iteration

/-! ### The starts -/

section Start

omit [DecidableEq V] in
/-- **The start at unnormalised shares**: `Φ(0)`, the harmonic mean of the bare charges, is a
positive subsolution, at a positive charge and positive unnormalised shares. -/
theorem isSubsolution_chargedPhiAtShares_zero (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) :
    G.IsSubsolution γ m (G.chargedPhiAtShares γ m 0) ∧ ∀ R, 0 < G.chargedPhiAtShares γ m 0 R := by
  have h0 : ∀ S : V, (0 : ℝ) ≤ (0 : V → ℝ) S := fun _ => le_rfl
  have hpos : ∀ R, 0 < G.chargedPhiAtShares γ m 0 R := fun R =>
    chargedPhiAtShares_pos hm fun p => prodCharge_pos_of_pos_charge hγ h0 p
  exact ⟨⟨fun R => (hpos R).le, fun R =>
    chargedPhiAtShares_mono_of_nonneg hγ hm h0 (fun S => (hpos S).le) R⟩, hpos⟩

/-- **The step from the state `0`** is one operator step: `0⁻ = Φ(0)`, at a positive charge. -/
theorem newtonStepBelow_zero (hγ : G.IsPositiveCharge γ) :
    newtonStepBelow γ m (0 : V → ℝ) = G.chargedPhiAtShares γ m 0 := by
  have hK : reciprocalTangentMap γ m (0 : V → ℝ) = 0 := by
    ext R S
    simp [reciprocalTangentMap]
  funext R
  have h := reciprocalTangentConst_add_mulVec_inv (m := m) hγ (x := (0 : V → ℝ))
    (fun _ => le_rfl) R
  rw [hK, Matrix.zero_mulVec, Pi.zero_apply, add_zero] at h
  rw [newtonStepBelow, hK, sub_zero, inv_one, Matrix.one_mulVec, h, inv_inv]

omit [DecidableEq V] in
/-- **Where the constant start fails.** At a rule without references whose shares sum to more than
its number of productions and whose productions all carry the charge `c > 0`, the constant state `c`
is not a subsolution. -/
theorem not_isSubsolution_const_of_lt_sum {R : V} {c : ℝ} (hc : 0 < c)
    (href : ∀ (p : G.Production R) (S : V), G.mult R p S = 0) (hcR : ∀ p, γ R p = c)
    (hsum : (G.n R : ℝ) < ∑ p, m R p) : ¬ G.IsSubsolution γ m fun _ => c := by
  intro h
  have hn : (0 : ℝ) < G.n R := by exact_mod_cast Nat.pos_of_ne_zero (G.n_ne_zero R)
  have h1 := h.2 R
  have h2 : ∀ p : G.Production R, G.prodCharge γ (fun _ => c) p = c := fun p => by
    simp [prodCharge, href, hcR]
  simp only [chargedPhiAtShares_apply, h2] at h1
  rw [← Finset.sum_mul, le_div_iff₀ (mul_pos (hn.trans hsum) (inv_pos.2 hc)),
    show c * ((∑ p, m R p) * c⁻¹) = (∑ p, m R p) by field_simp] at h1
  linarith

/-- **The step count from the least charge.** On a productive skeleton, at a positive charge and a
share vector, start the iteration from below at the constant state of the least charge. At a
tolerance `0 < ε ≤ 1/2`, every index at least
`depth_max·log₂(n_max(1 + |c|_max)/m_min) + log₂(γ_max/γ_min) + log₂ ln(1/ε) + 3` has error at most
`ε` against a nonnegative fixed point `Γ`: the count of the iteration from above from its structural
start (`Skeleton.errorNorm_newtonIter_structuralBound_le`). -/
theorem errorNorm_newtonIterBelow_leastCharge_le [Nonempty ((R : V) × G.Production R)]
    (hG : G.Productive) (hm : G.IsShareVector m) (hγ : G.IsPositiveCharge γ) {Γ : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) {j : ℕ}
    (hj : (G.depthMax : ℝ) * Real.logb 2 ((G.maxDeg : ℝ) * (1 + (G.maxMult : ℝ)) / G.minMult m)
          + Real.logb 2 (G.maxCharge γ / G.leastCharge γ)
          + Real.logb 2 (Real.log (1 / ε)) + 3 ≤ (j : ℝ)) :
    errorNorm (newtonIterBelow γ m (fun _ => G.leastCharge γ) j) Γ ≤ ε := by
  obtain ⟨R₀, p₀⟩ : Nonempty ((R : V) × G.Production R) := inferInstance
  have hcpos : 0 < G.leastCharge γ := (leastCharge_pos_iff γ).2 hγ
  have hminpos : 0 < G.minMult m := G.minMult_pos m hm.1
  have hx : G.IsSubsolution γ m fun _ => G.leastCharge γ :=
    ChargedSolveBracket.isSubsolution_const_leastCharge hγ hm.1
      (IsShareSubnormalized.of_isShareNormalized hm.2)
  have hcΓ := ChargedSolveBracket.le_of_isSubsolution_of_isSupersolution hγ hm.1 hx
    hΓ.isSupersolution
  have hΓB := ChargedSolveBracket.le_of_isSubsolution_of_isSupersolution hγ hm.1 hΓ.isSubsolution
    (ChargedSolveBracket.isSupersolution_structuralBound hG hγ hm.1)
  set K : ℝ := (G.maxDeg : ℝ) * (1 + (G.maxMult : ℝ)) / G.minMult m with hK
  set M : ℝ := G.maxCharge γ / G.leastCharge γ * K ^ G.depthMax with hM
  have hMbd : Real.vectorMax (G.structuralBound γ m) / G.leastCharge γ ≤ M :=
    vectorMax_structuralBound_div_leastCharge_le hG hγ hm
  have hmaxpos : 0 < G.maxCharge γ := (hγ R₀ p₀).trans_le (G.le_maxCharge γ R₀ p₀)
  have hratio : 0 < G.maxCharge γ / G.leastCharge γ := div_pos hmaxpos hcpos
  have hKpos : 0 < K := div_pos (mul_pos
    (by exact_mod_cast (G.n_pos R₀).trans_le (G.n_le_maxDeg R₀)) (by positivity)) hminpos
  have hM1 : 1 ≤ M := by
    refine le_trans ?_ hMbd
    rw [le_div_iff₀ hcpos, one_mul]
    exact ((hcΓ R₀).trans (hΓB R₀)).trans (le_ciSup (Finite.bddAbove_range _) R₀)
  have hstart : errorNorm (fun _ => G.leastCharge γ) Γ ≤ M := by
    refine (Matrix.weightedSupNorm_le_iff_div (by linarith)).2 fun R => ?_
    rw [errorVec_apply, abs_of_nonneg (sub_nonneg.2 (hcΓ R))]
    refine le_trans (div_le_div_of_nonneg_right ?_ hcpos.le) hMbd
    have : G.structuralBound γ m R ≤ Real.vectorMax (G.structuralBound γ m) :=
      le_ciSup (Finite.bddAbove_range _) R
    linarith [hΓB R]
  have hlogM : Real.logb 2 M = Real.logb 2 (G.maxCharge γ / G.leastCharge γ)
      + (G.depthMax : ℝ) * Real.logb 2 K := by
    rw [hM, Real.logb_mul hratio.ne' (pow_pos hKpos _).ne', Real.logb_pow]
  have hμ0 : 0 ≤ errorNorm (fun _ => G.leastCharge γ) Γ := Matrix.weightedSupNorm_nonneg _ _
  have hmaxle : max 0 (Real.logb 2 (errorNorm (fun _ => G.leastCharge γ) Γ)) ≤ Real.logb 2 M := by
    refine max_le (Real.logb_nonneg (by norm_num) hM1) ?_
    rcases eq_or_lt_of_le hμ0 with h | h
    · rw [← h]
      simpa using Real.logb_nonneg (b := 2) (by norm_num) hM1
    · exact Real.logb_le_logb_of_le (by norm_num) h hstart
  have hcount : (stepCount (errorNorm (fun _ => G.leastCharge γ) Γ) ε : ℝ) ≤ (j : ℝ) := by
    have hbound := stepCount_le_logbPos_add hμ0 hε hε2
    rw [hlogM] at hmaxle
    linarith
  exact errorNorm_newtonIterBelow_le_of_stepCount_le hγ hm.1 hΓ hx (fun _ => hcpos) hε
    (by exact_mod_cast hcount)

end Start

/-! ### The bracket from both sides -/

section Bracket

variable (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {Γ x y : V → ℝ}
  (hΓ : G.IsNonnegFixedPoint γ m Γ) (hx : G.IsSubsolution γ m x) (hy : G.IsSupersolution γ m y)

include hγ hm hΓ hx hy in
/-- **The two-sided bracket of the solved charge.** From a subsolution `x` and a supersolution `y`
the two iterations of Newton's step satisfy `x_j ≤ Γ ≤ y_k` at every pair of indices, the left side
is nondecreasing, the right side is nonincreasing, and both converge to the nonnegative fixed point
`Γ`. The charge is positive and the shares are positive and unnormalised. -/
theorem newtonIter_bracket :
    (∀ j k, newtonIterBelow γ m x j ≤ Γ ∧ Γ ≤ G.newtonIter γ m y k) ∧
      Monotone (newtonIterBelow γ m x) ∧ Antitone (G.newtonIter γ m y) ∧
      Tendsto (newtonIterBelow γ m x) atTop (𝓝 Γ) ∧ Tendsto (G.newtonIter γ m y) atTop (𝓝 Γ) :=
  ⟨fun j k => ⟨newtonIterBelow_le hγ hm hΓ hx j, le_newtonIter hγ hm hΓ hy k⟩,
    monotone_newtonIterBelow hγ hm hx, antitone_newtonIter hγ hm hΓ hy,
    tendsto_newtonIterBelow hγ hm hΓ hx, tendsto_newtonIter hγ hm hΓ hy⟩

include hγ hm hΓ hx hy in
/-- **The width of the bracket.** Once each side has made its step count for `ε > 0`, the bracket
has relative width at most `(1 + ε)² − 1`: `y_k ≤ (1 + ε)²·x_j` at every rule. Here `x_j` and `y_k`
are the iterates from a positive subsolution `x` and a supersolution `y`, and the step counts are
read at the errors of `x` and of `y` against a nonnegative fixed point `Γ`. The charge is positive
and the shares are positive and unnormalised. -/
theorem newtonIter_le_mul_newtonIterBelow (hx0 : ∀ S, 0 < x S) {ε : ℝ} (hε : 0 < ε) {j k : ℕ}
    (hj : stepCount (errorNorm x Γ) ε ≤ j) (hk : stepCount (errorNorm Γ y) ε ≤ k) (R : V) :
    G.newtonIter γ m y k R ≤ (1 + ε) ^ 2 * newtonIterBelow γ m x j R := by
  have hΓpos : ∀ S, 0 < Γ S := UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm hΓ
  have hxj := newtonIterBelow_pos hγ hm hx hx0 j
  have h1 := (Matrix.weightedSupNorm_le_iff hxj hε.le).1
    (errorNorm_newtonIterBelow_le_of_stepCount_le hγ hm hΓ hx hx0 hε hj) R
  have h2 := (Matrix.weightedSupNorm_le_iff hΓpos hε.le).1
    (errorNorm_newtonIter_le_of_stepCount_le hγ hm hΓ hy hε hk) R
  rw [errorVec_apply] at h1 h2
  have h3 := (le_abs_self _).trans h1
  have h4 := (le_abs_self _).trans h2
  nlinarith

include hγ hm hΓ hx hy in
omit [DecidableEq V] in
/-- **The bracket of one step on each side, as a conductance and an energy.** At a subsolution `x`
and a supersolution `y`, `Φ(x) ≤ 1/C_{θ_x} ≤ Γ ≤ E_{Q_y} ≤ Φ(y)`, with `θ_x` the policy of descents
read at `x`, `Q_y` the law read at `y` and `Γ` a nonnegative fixed point, at a positive charge and
positive unnormalised shares. -/
theorem inv_conductance_le_and_le_energy (R : V) :
    ENNReal.ofReal (G.chargedPhiAtShares γ m x R) ≤
        (G.conductance γ m (statePolicy hγ hx.1) R)⁻¹ ∧
      (G.conductance γ m (statePolicy hγ hx.1) R)⁻¹ ≤ ENNReal.ofReal (Γ R) ∧
      ENNReal.ofReal (Γ R) ≤ G.energy (stateLaw γ m y) γ m R ∧
      G.energy (stateLaw γ m y) γ m R ≤ ENNReal.ofReal (G.chargedPhiAtShares γ m y R) := by
  classical
  have hρ := realRadius_tangentMap_lt_one_of_isSupersolution hγ hm hy
  have hpos := newtonStepBelow_pos hγ hm hx R
  rw [conductance_statePolicy hγ hm hx, energy_stateLaw hγ hm hy.1 hρ,
    ENNReal.ofReal_inv_of_pos hpos, inv_inv]
  exact ⟨ENNReal.ofReal_le_ofReal (chargedPhiAtShares_le_newtonStepBelow hγ hm hx R),
    ENNReal.ofReal_le_ofReal (newtonStepBelow_le hγ hm hx hΓ R),
    ENNReal.ofReal_le_ofReal (le_newtonStep hγ hm hΓ hy.1 hρ R),
    ENNReal.ofReal_le_ofReal (newtonStep_le_chargedPhiAtShares hm hy hρ R)⟩

end Bracket

end Skeleton

end PricedGrammars
