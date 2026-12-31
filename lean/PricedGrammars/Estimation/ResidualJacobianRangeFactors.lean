/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Charge.CutSkeletonChoice
public import PricedGrammars.Classical.LinearAlgebra.GaussNewtonCondition
public import PricedGrammars.Estimation.ShareTuning
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegMatrix.ClassBlockPerron
import PricedGrammars.Estimation.MomentMapDerivative
import PricedGrammars.Estimation.ResidualJacobianRank

/-!
# The identity in the factors on every skeleton: the gains of `J_res` away from its kernel

At a positive charge on a productive skeleton, the residual Jacobian
`J_res = ∂Γ̄/∂η` of the solved charges in the share logits factors as `(I − J)⁻¹·B`, where the
column of `B` at a production `⟨R, p⟩` is the one-hot vector of `R` carrying the logit source
`b R p = P(p|R)·(Γ̄(p) − Γ̄(R))` (`Skeleton.residualJacobian_eq_inv_mul`). The rows `b R` of
`B` have disjoint supports and sum to zero. This module shows that, on gauge-fixed directions
orthogonal to the kernel there, `J_res` acts as `K_S·diag ‖b R‖`, with `K = (I − J)⁻¹` and `K_S`
its columns at the rules `S` whose row is nonzero, and reads off the two-sided bound of the
squared condition number of `J_res` over its nonzero singular values by the squared spread of
the row norms. No restriction on the shape of the skeleton is made: any number of productions per
rule and any references.

## Main definitions

* `Skeleton.rangeGainSet` — the squared gains of a matrix on gauge-fixed directions
  orthogonal to the gauge-fixed directions it kills.
* `Skeleton.residualRangeCondSq` — the ratio of the largest to the least of those gains of
  `residualJacobian` on the priced skeleton `G.cutIf cut`: the squared condition number
  of `J_res` over its nonzero singular values on the gauge quotient.

## Main results

* `Skeleton.rangeGainSet_mul_blockRows` — for any `K` with a left inverse and any zero-sum
  rows `b R`, `rangeGainSet (K·B) = gainSet (K_S·diag ‖b R‖)` exactly, with
  `‖b R‖ = √(Σ_p b R p²)`.
* `Skeleton.eq_ruleMultiple_of_orthogonal`, `Skeleton.ruleMultiple_mem`,
  `Skeleton.mulVec_ruleMultiple` — the steps: for zero-sum rows, a gauge-fixed direction orthogonal
  to the gauge-fixed kernel is rule by rule a multiple of the row `b R`; every such multiple
  qualifies when `K` has a left inverse; and its gain is a gain of `K_S·diag ‖b R‖`.
* `Skeleton.cutIf_residualRangeCondSq_bounds` — at an admissible grammar, on either arm, at every
  logit vector, for every `0 < a ≤ ‖b R‖ ≤ A` on `S`:
  `κ(K_S)²·(a/A)² ≤ residualRangeCondSq ≤ κ(K_S)²·(A/a)²`.

## Modeling decisions

* Condition numbers enter squared: `Matrix.GaussNewton.condSq` is the ratio of the real
  supremum and infimum of the squared gains, and `residualRangeCondSq` the same ratio over
  `rangeGainSet`. Restricting to directions orthogonal (flat dot product) to the gauge-fixed
  kernel is what makes the least gain the least NONZERO singular value; without it a rule with
  three or more productions puts zero gains in the set.
* `K` is `(1 − J)⁻¹` at the softmax shares, invertible at a positive charge on a productive
  skeleton; `K_S` is `K.submatrix id Subtype.val` at the subtype
  `{R // ∃ p, b R p ≠ 0}`, and its left inverse is the matching rows of `1 − J`.
* The spread of the row norms enters through bounds `a ≤ ‖b R‖ ≤ A` on `S` with `a > 0`; at the
  extrema `A/a` is the spread itself.
* Decidable equality of productions and decidability of membership in `S` are classical.
* Junk values: when `S` is empty the gain sets are empty, both sides are Lean's `0` and the bound
  holds without content.

## Scope

* The bound is two-sided with the spread squared, not an equality; it is sharp in the sense of
  the identity `rangeGainSet (K·B) = gainSet (K_S·diag ‖b R‖)`, but `κ(K_S)` is not computed.
* The comparison is with the columns of `K` at `S`, not with all of `K`: on the witness of
  `RankOneWitness.rankOne_witness` the full `κ(K)` diverges while `residualRangeCondSq` stays `1`,
  so `κ(K)` gives no lower bound.
* Statements are at one logit vector; nothing is claimed about how the bound moves with `η`.
-/

@[expose] public section

open scoped BigOperators

open Matrix

namespace PricedGrammars

namespace Skeleton

open Matrix.GaussNewton

section RangeGains

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The squared gains of a matrix on the gauge quotient away from its kernel there**: the
quotients `(Jv·Jv)/(v·v)` over nonzero flat vectors `v` that are gauge-fixed and orthogonal (flat
dot product) to every gauge-fixed direction `J` kills. Classically their extremes are the squares of
the largest and the least nonzero singular values of `J` on the gauge quotient; that identification
is not proved here. -/
def rangeGainSet (H : Skeleton V) (J : Matrix V (Σ R : V, H.Production R) ℝ) : Set ℝ :=
  {t | ∃ v : (Σ R : V, H.Production R) → ℝ, v ≠ 0 ∧ H.IsGaugeFixed (Sigma.curry v) ∧
    (∀ w : (Σ R : V, H.Production R) → ℝ, H.IsGaugeFixed (Sigma.curry w) → J *ᵥ w = 0 →
      v ⬝ᵥ w = 0) ∧
    t = ((J *ᵥ v) ⬝ᵥ (J *ᵥ v)) / (v ⬝ᵥ v)}

open Classical in
/-- **The squared condition number of the residual Jacobian `J_res` over its nonzero singular values
on the gauge quotient**, on the priced skeleton `G.cutIf cut`, at a charge `γ` and logits `η`: the
ratio of the largest to the least squared gain of `residualJacobian` in `rangeGainSet`. JUNK VALUE:
`0` where `J_res` has no nonzero singular value. -/
noncomputable def residualRangeCondSq (G : Skeleton V) (cut : Bool) (γ η : G.ProdFun) :
    ℝ :=
  sSup (rangeGainSet (G.cutIf cut)
      ((G.cutIf cut).residualJacobian γ η)) /
    sInf (rangeGainSet (G.cutIf cut)
      ((G.cutIf cut).residualJacobian γ η))

end RangeGains

section BlockRows

variable {V : Type*} [Fintype V] [DecidableEq V] {H : Skeleton V}

/-- The matrix whose column at a production `⟨R, p⟩` is the one-hot vector of `R` carrying
`b R p`, applied to a flat vector, is rule by rule the dot product with the row `b R`. -/
theorem blockRows_mulVec (b : H.ProdFun) (v : (Σ R : V, H.Production R) → ℝ) :
    (Matrix.of fun (T : V) (a : Σ R : V, H.Production R) => (Pi.single a.1 (b a.1 a.2) : V → ℝ) T)
        *ᵥ
        v = fun R => ∑ p : H.Production R, b R p * v ⟨R, p⟩ := by
  funext T
  rw [mulVec, dotProduct, Fintype.sum_sigma, Finset.sum_eq_single T]
  · simp
  · intro R _ hR
    refine Finset.sum_eq_zero fun p _ => ?_
    simp [Pi.single_apply, Ne.symm hR]
  · simp

omit [DecidableEq V] in
/-- A rule-wise multiple `c R · b R p` of the rows, against any flat vector `w`, is `c` against
the rule-wise dot products of `w` with the rows. -/
theorem dotProduct_ruleMultiple (b : H.ProdFun) (c : V → ℝ) (w : (Σ R : V, H.Production R) → ℝ) :
    (fun a : Σ R : V, H.Production R => c a.1 * b a.1 a.2) ⬝ᵥ w =
      c ⬝ᵥ fun R => ∑ p : H.Production R, b R p * w ⟨R, p⟩ := by
  simp only [dotProduct, Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun R _ => Finset.sum_congr rfl fun p _ => ?_
  ring

open Classical in
/-- **A rule-wise multiple of the rows has the gain of the column-restricted resolvent.** For
`c : V → ℝ`, the flat vector `v = (c R · b R p)` and the vector `u = (c R · ‖b R‖)` on the rules
with a nonzero row, `‖b R‖ = √(Σ_p b R p²)`, satisfy `(K·B) v = (K_S·diag ‖b‖) u` and `v·v = u·u`,
where `B` carries the rows `b R` on disjoint supports and `K_S` is `K` at the columns of those
rules. -/
theorem mulVec_ruleMultiple (K : Matrix V V ℝ) (b : H.ProdFun) (c : V → ℝ) :
    (K * Matrix.of fun (T : V) (a : Σ R : V, H.Production R) => (Pi.single a.1 (b a.1 a.2) : V → ℝ)
        T)
        *ᵥ (fun a : Σ R : V, H.Production R => c a.1 * b a.1 a.2) =
      (K.submatrix id (Subtype.val : {R : V // ∃ p : H.Production R, b R p ≠ 0} → V) *
          diagonal fun R => Real.sqrt (∑ p : H.Production R.1, b R.1 p ^ 2)) *ᵥ
        (fun R => c R.1 * Real.sqrt (∑ p : H.Production R.1, b R.1 p ^ 2)) ∧
    (fun a : Σ R : V, H.Production R => c a.1 * b a.1 a.2) ⬝ᵥ
        (fun a : Σ R : V, H.Production R => c a.1 * b a.1 a.2) =
      (fun R : {R : V // ∃ p : H.Production R, b R p ≠ 0} =>
          c R.1 * Real.sqrt (∑ p : H.Production R.1, b R.1 p ^ 2)) ⬝ᵥ
        (fun R : {R : V // ∃ p : H.Production R, b R p ≠ 0} =>
          c R.1 * Real.sqrt (∑ p : H.Production R.1, b R.1 p ^ 2)) := by
  set q : V → ℝ := fun R => ∑ p : H.Production R, b R p ^ 2 with hq
  have hsq : ∀ R, Real.sqrt (q R) * Real.sqrt (q R) = q R := fun R =>
    Real.mul_self_sqrt (Finset.sum_nonneg fun p _ => sq_nonneg _)
  have hoff : ∀ R, ¬ (∃ p : H.Production R, b R p ≠ 0) → q R = 0 := fun R hR => by
    push Not at hR
    simp [hq, hR]
  have hB : (Matrix.of fun (T : V) (a : Σ R : V, H.Production R) =>
      (Pi.single a.1 (b a.1 a.2) : V → ℝ) T) *ᵥ (fun a : Σ R : V, H.Production R => c a.1 * b a.1
          a.2)
        = fun R => c R * q R := by
    rw [blockRows_mulVec]
    funext R
    simp only [hq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  constructor
  · rw [← mulVec_mulVec, hB, ← mulVec_mulVec]
    rw [show (diagonal fun R : {R : V // ∃ p : H.Production R, b R p ≠ 0} =>
        Real.sqrt (∑ p : H.Production R.1, b R.1 p ^ 2)) *ᵥ
          (fun R => c R.1 * Real.sqrt (∑ p : H.Production R.1, b R.1 p ^ 2)) =
        fun R => Real.sqrt (q R.1) * (c R.1 * Real.sqrt (q R.1)) from
      funext fun R => mulVec_diagonal _ _ R]
    funext T
    simp only [mulVec, dotProduct, submatrix_apply, id]
    rw [Matrix.sum_eq_sum_subtype (C := {R | ∃ p : H.Production R, b R p ≠ 0})]
    · refine Finset.sum_congr rfl fun R _ => ?_
      change K T R.1 * (c R.1 * q R.1) = K T R.1 * (Real.sqrt (q R.1) *
        (c R.1 * Real.sqrt (q R.1)))
      linear_combination (-(K T R.1 * c R.1)) * hsq R.1
    · intro R hR
      rw [hoff R hR, mul_zero, mul_zero]
  · simp only [dotProduct, Fintype.sum_sigma]
    rw [Matrix.sum_eq_sum_subtype (C := {R | ∃ p : H.Production R, b R p ≠ 0})]
    · refine Finset.sum_congr rfl fun R _ => ?_
      change ∑ p : H.Production R.1, c R.1 * b R.1 p * (c R.1 * b R.1 p) =
        c R.1 * Real.sqrt (q R.1) * (c R.1 * Real.sqrt (q R.1))
      have := hsq R.1
      calc ∑ p : H.Production R.1, c R.1 * b R.1 p * (c R.1 * b R.1 p) = c R.1 ^ 2 * q R.1 := by
            simp only [hq, Finset.mul_sum]
            exact Finset.sum_congr rfl fun p _ => by ring
        _ = _ := by linear_combination (-(c R.1 ^ 2)) * this
    · intro R hR
      simp only [Set.mem_ofPred_eq, not_exists, not_not] at hR
      simp [hR]

/-- **A gauge-fixed direction orthogonal to the gauge-fixed kernel of `K·B` is a rule-wise multiple
of the rows**, when every row `b R` sums to zero: with `B` the matrix carrying the rows `b R` on
disjoint supports, such a direction `v` is `(c R · b R p)` with `c R = (b R · v_R)/‖b R‖²`. -/
theorem eq_ruleMultiple_of_orthogonal {K : Matrix V V ℝ} {b : H.ProdFun}
    (hb : ∀ R, ∑ p, b R p = 0) {v : (Σ R : V, H.Production R) → ℝ}
    (hv : H.IsGaugeFixed (Sigma.curry v))
    (horth : ∀ w : (Σ R : V, H.Production R) → ℝ, H.IsGaugeFixed (Sigma.curry w) →
      (K * Matrix.of fun (T : V) (a : Σ R : V, H.Production R) =>
        (Pi.single a.1 (b a.1 a.2) : V → ℝ) T) *ᵥ w = 0 → v ⬝ᵥ w = 0) :
    v = fun a => (∑ p : H.Production a.1, b a.1 p * v ⟨a.1, p⟩) / (∑ p : H.Production a.1, b a.1 p ^
        2) *
      b a.1 a.2 := by
  set c : V → ℝ := fun R => (∑ p : H.Production R, b R p * v ⟨R, p⟩) / (∑ p : H.Production R, b R p
      ^ 2)
    with hc
  set w : (Σ R : V, H.Production R) → ℝ := fun a => v a - c a.1 * b a.1 a.2 with hw
  have hwg : H.IsGaugeFixed (Sigma.curry w) := fun R => by
    change ∑ p : H.Production R, (v ⟨R, p⟩ - c R * b R p) = 0
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hb R, mul_zero, sub_zero]
    exact hv R
  have hBw : ∀ R, ∑ p : H.Production R, b R p * w ⟨R, p⟩ = 0 := fun R => by
    change ∑ p : H.Production R, b R p * (v ⟨R, p⟩ - c R * b R p) = 0
    by_cases hq : ∑ p : H.Production R, b R p ^ 2 = 0
    · have h0 : ∀ p, b R p = 0 := fun p => by
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun p _ => sq_nonneg (b R p))).mp hq p
          (Finset.mem_univ p)
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      simp [h0]
    · simp only [mul_sub, Finset.sum_sub_distrib]
      have : ∑ p : H.Production R, b R p * (c R * b R p) = c R * ∑ p : H.Production R, b R p ^ 2
          := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => by ring
      rw [this, hc]
      field_simp
      ring
  have hker : (K * Matrix.of fun (T : V) (a : Σ R : V, H.Production R) =>
      (Pi.single a.1 (b a.1 a.2) : V → ℝ) T) *ᵥ w = 0 := by
    rw [← mulVec_mulVec, blockRows_mulVec]
    have : (fun R => ∑ p : H.Production R, b R p * w ⟨R, p⟩) = 0 := funext hBw
    rw [this, mulVec_zero]
  have hvw := horth w hwg hker
  have hcw : (fun a : Σ R : V, H.Production R => c a.1 * b a.1 a.2) ⬝ᵥ w = 0 := by
    rw [dotProduct_ruleMultiple]
    have : (fun R => ∑ p : H.Production R, b R p * w ⟨R, p⟩) = 0 := funext hBw
    rw [this, dotProduct_zero]
  have hww : w ⬝ᵥ w = 0 := by
    calc w ⬝ᵥ w = (v - fun a : Σ R : V, H.Production R => c a.1 * b a.1 a.2) ⬝ᵥ w := rfl
      _ = 0 := by rw [sub_dotProduct, hvw, hcw, sub_zero]
  have hw0 : w = 0 := dotProduct_self_eq_zero.mp hww
  funext a
  have := congrFun hw0 a
  simp only [hw, Pi.zero_apply, sub_eq_zero] at this
  exact this

/-- A rule-wise multiple of zero-sum rows is gauge-fixed and orthogonal to every direction `K·B`
kills, when `K` has a left inverse. Here `B` is the matrix that carries the rows on disjoint
supports. -/
theorem ruleMultiple_mem {K Z : Matrix V V ℝ} (hZ : Z * K = 1) {b : H.ProdFun}
    (hb : ∀ R, ∑ p, b R p = 0) (c : V → ℝ) :
    H.IsGaugeFixed (Sigma.curry fun a : Σ R : V, H.Production R => c a.1 * b a.1 a.2) ∧
      ∀ w : (Σ R : V, H.Production R) → ℝ,
        (K * Matrix.of fun (T : V) (a : Σ R : V, H.Production R) =>
          (Pi.single a.1 (b a.1 a.2) : V → ℝ) T) *ᵥ w = 0 →
        (fun a : Σ R : V, H.Production R => c a.1 * b a.1 a.2) ⬝ᵥ w = 0 := by
  refine ⟨fun R => ?_, fun w hw => ?_⟩
  · change ∑ p : H.Production R, c R * b R p = 0
    rw [← Finset.mul_sum, hb R, mul_zero]
  · rw [← mulVec_mulVec, blockRows_mulVec] at hw
    have h : (fun R => ∑ p : H.Production R, b R p * w ⟨R, p⟩) = 0 := by
      have := congrArg (Z *ᵥ ·) hw
      simpa only [mulVec_mulVec, hZ, one_mulVec, mulVec_zero] using this
    rw [dotProduct_ruleMultiple, h, dotProduct_zero]

open Classical in
/-- **The gains of `K·B` away from its kernel on the gauge quotient are the gains of
`K_S·diag ‖b‖`.** When `K` has a left inverse and `B` carries zero-sum rows `b R` on disjoint
supports (its column at `⟨R, p⟩` the one-hot vector of `R` carrying `b R p`), the squared gains
of `K·B` on gauge-fixed directions orthogonal to its gauge-fixed kernel are exactly the squared
gains of `K` at the columns `S` of the rules with a nonzero row, times the diagonal of the row
norms `‖b R‖ = √(Σ_p b R p²)`. -/
theorem rangeGainSet_mul_blockRows {K Z : Matrix V V ℝ} (hZ : Z * K = 1) {b : H.ProdFun}
    (hb : ∀ R, ∑ p, b R p = 0) :
    H.rangeGainSet (K * Matrix.of fun (T : V) (a : Σ R : V, H.Production R) =>
        (Pi.single a.1 (b a.1 a.2) : V → ℝ) T) =
      gainSet (K.submatrix id (Subtype.val : {R : V // ∃ p : H.Production R, b R p ≠ 0} → V) *
        diagonal fun R => Real.sqrt (∑ p : H.Production R.1, b R.1 p ^ 2)) := by
  ext t
  constructor
  · rintro ⟨v, hv0, hv, horth, rfl⟩
    have hveq := eq_ruleMultiple_of_orthogonal hb hv horth
    set c : V → ℝ := fun R => (∑ p : H.Production R, b R p * v ⟨R, p⟩) /
      (∑ p : H.Production R, b R p ^ 2)
    obtain ⟨h1, h2⟩ := mulVec_ruleMultiple K b c
    have hv' : v = fun a : Σ R : V, H.Production R => c a.1 * b a.1 a.2 := hveq
    rw [← hv'] at h1 h2
    refine ⟨_, ?_, by rw [h1, h2]⟩
    intro hu
    apply hv0
    rw [hu, zero_dotProduct] at h2
    exact dotProduct_self_eq_zero.mp h2
  · rintro ⟨u, hu0, rfl⟩
    set c : V → ℝ := fun R => if h : ∃ p : H.Production R, b R p ≠ 0 then
      u ⟨R, h⟩ / Real.sqrt (∑ p : H.Production R, b R p ^ 2) else 0 with hc
    have hcu : (fun R : {R : V // ∃ p : H.Production R, b R p ≠ 0} =>
        c R.1 * Real.sqrt (∑ p : H.Production R.1, b R.1 p ^ 2)) = u := by
      funext R
      have hpos : 0 < ∑ p : H.Production R.1, b R.1 p ^ 2 := by
        obtain ⟨p, hp⟩ := R.2
        exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum
          (fun q _ => sq_nonneg (b R.1 q)) (Finset.mem_univ p))
      have hs : Real.sqrt (∑ p : H.Production R.1, b R.1 p ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      simp only [hc, dif_pos R.2]
      field_simp
    obtain ⟨h1, h2⟩ := mulVec_ruleMultiple K b c
    rw [hcu] at h1 h2
    obtain ⟨hg, horth⟩ := ruleMultiple_mem hZ hb (H := H) c
    refine ⟨_, ?_, hg, fun w _ hw => horth w hw, by rw [h1, h2]⟩
    intro hv
    apply hu0
    rw [hv, zero_dotProduct] at h2
    exact dotProduct_self_eq_zero.mp h2.symm

end BlockRows

section Accepted

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- **The conditioning, at an admissible grammar, on either arm.** With `K = (I − J)⁻¹` the
resolvent of the solver Jacobian `J` at the softmax shares of logits `η`, `P` the drawn rows,
`Γ̄(p)` and `Γ̄(R)` the solved charges through a production and at a rule, `S` the rules whose
logit-source row `b R = (P(p|R)·(Γ̄(p) − Γ̄(R)))_p` is nonzero, `K_S` the columns of `K` at `S`, and
bounds `0 < a ≤ ‖b R‖ ≤ A` on `S`, the squared condition number of the residual Jacobian `J_res`
over its nonzero singular values on the gauge quotient (`residualRangeCondSq`) lies between
`κ(K_S)²·(a/A)²` and `κ(K_S)²·(A/a)²`. Every skeleton shape is covered: any number of productions
per rule, any references. -/
theorem cutIf_residualRangeCondSq_bounds (G : Skeleton V) (s : V) (γ : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (η : G.ProdFun) :
    ∀ a A : ℝ, 0 < a →
      (∀ R : V, (∃ p : G.Production R, (G.cutIf cut).logitSource γ
          ((G.cutIf cut).softmaxShare η) R p ≠ 0) →
        a ≤ Real.sqrt (∑ p : G.Production R, (G.cutIf cut).logitSource γ
          ((G.cutIf cut).softmaxShare η) R p ^ 2) ∧
        Real.sqrt (∑ p : G.Production R, (G.cutIf cut).logitSource γ
          ((G.cutIf cut).softmaxShare η) R p ^ 2) ≤ A) →
      residualRangeCondSq G cut γ η ≤ Matrix.GaussNewton.condSq
          (((1 - (G.cutIf cut).solverJacobian γ
            ((G.cutIf cut).softmaxShare η))⁻¹).submatrix id
            (Subtype.val : {R : V // ∃ p : G.Production R, (G.cutIf cut).logitSource γ
              ((G.cutIf cut).softmaxShare η) R p ≠ 0} → V)) * (A / a) ^ 2 ∧
        Matrix.GaussNewton.condSq
          (((1 - (G.cutIf cut).solverJacobian γ
            ((G.cutIf cut).softmaxShare η))⁻¹).submatrix id
            (Subtype.val : {R : V // ∃ p : G.Production R, (G.cutIf cut).logitSource γ
              ((G.cutIf cut).softmaxShare η) R p ≠ 0} → V)) * (a / A) ^ 2 ≤
          residualRangeCondSq G cut γ η := by
  intro a A ha hab
  set H := G.cutIf cut
  have hp : H.Productive := G.cutIf_productive cut hadm.productive
  have hγ : H.IsPositiveCharge γ := hadm.charge_pos
  have hZ := Matrix.mul_nonsing_inv _ (isUnit_det_one_sub_solverJacobian hp hγ η)
  have hcond : residualRangeCondSq G cut γ η = condSq
      (((1 - H.solverJacobian γ (H.softmaxShare η))⁻¹).submatrix id
          (Subtype.val : {R : V // ∃ p : H.Production R,
            H.logitSource γ (H.softmaxShare η) R p ≠ 0} → V) *
        diagonal fun R => Real.sqrt (∑ p : H.Production R.1,
          H.logitSource γ (H.softmaxShare η) R.1 p ^ 2)) := by
    rw [residualRangeCondSq, residualJacobian_eq_inv_mul hp hγ η,
      rangeGainSet_mul_blockRows hZ (sum_logitSource hp hγ η)]
    rfl
  have hZS : ((1 - H.solverJacobian γ (H.softmaxShare η)).submatrix
      (Subtype.val : {R : V // ∃ p : H.Production R,
        H.logitSource γ (H.softmaxShare η) R p ≠ 0} → V) id) *
      ((1 - H.solverJacobian γ (H.softmaxShare η))⁻¹).submatrix id
        (Subtype.val : {R : V // ∃ p : H.Production R,
          H.logitSource γ (H.softmaxShare η) R p ≠ 0} → V) = 1 := by
    rw [← submatrix_mul _ _ _ id _ Function.bijective_id, hZ,
      submatrix_one _ Subtype.val_injective]
  rw [hcond]
  exact condSq_mul_diagonal_bounds hZS ha fun R => by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact hab R.1 R.2

end Accepted

end Skeleton


end PricedGrammars
