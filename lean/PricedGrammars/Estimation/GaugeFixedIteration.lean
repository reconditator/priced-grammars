/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.Charge.CutSkeletonChoice
public import PricedGrammars.Estimation.ShareTuning
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.DotProduct
import PricedGrammars.Classical.LinearAlgebra.DotProductNorm
import PricedGrammars.Classical.LinearAlgebra.GaussNewtonCondition
import PricedGrammars.Estimation.MomentMapDerivative

/-!
# Gauge-fixed solves and the linearised second-order iteration

A tuning run solves the damped normal equations `(J_resᵀJ_res + μ·I)·z = b` in the gauge-fixed
form `(J_resᵀJ_res + μ·I + Π)·z = b` (`gaugeFixedSolve`), `Π` the orthogonal projector onto the
per-rule logit shifts. This file proves what that solve does on gauge-fixed right-hand sides, and
the rates of the linearised iteration `noisyIterate` about a logit vector where the residual
Jacobian has full column rank on the gauge quotient.

## Main results

* `Skeleton.gaugeProjector_mulVec_apply`, `gaugeProjector_mulVec_eq_zero_iff`,
  `gaugeProjector_transpose`, `gaugeProjector_mulVec_mulVec`, `dotProduct_gaugeProjector_mulVec` —
  the gauge projector averages over each rule, kills exactly the gauge-fixed directions, and is a
  symmetric idempotent.
* `Skeleton.mulVec_gaugeProjector_mulVec_eq_zero`,
  `gaugeProjector_mulVec_transpose_mulVec` — a matrix whose rule columns sum to zero kills the
  gauge directions, and its transpose lands in the gauge-fixed directions.
* `Skeleton.isUnit_det_normalMatrix`, `normalSolve_spec` — the damped gauge-fixed normal matrix is
  invertible at nonnegative damping under full rank on the gauge quotient, and, when the rule
  columns sum to zero, its solve of a gauge-fixed right-hand side is gauge-fixed and solves the
  damped normal equations.
* `Skeleton.isUnit_det_normalMatrix_zero_iff` — at zero damping it is invertible exactly under full
  rank on the gauge quotient.
* `Skeleton.normalRound_bound` (for a matrix whose rule columns sum to zero), `noisyIterate_bound`
  (for the residual Jacobian, at full rank on the gauge quotient) — at damping `μ ≥ 0` and gain
  `0 < α ≤ 1`, one round of the linearised iteration from a gauge-fixed point contracts the
  Euclidean length by `1 − α·s/(s + μ)` up to `(α/√s)·‖ξ_t‖`, `s > 0` the least squared gain on the
  gauge quotient.
* `Skeleton.noisyIterate_zero_zero_eq` — undamped and noiseless, under full rank on the gauge
  quotient, the iteration is exactly `(1 − α)^t·δ₀` on gauge-fixed starts.
* `Skeleton.quotientGainSet_eq_image`, `isCompact_quotientGainSet`, `exists_gradientStep_slow` — the
  squared gains form a compact set, and, when the least one is positive, every first-order step
  multiplies the length of some nonzero gauge-fixed direction by at least `(κ − 1)/(κ + 1)`, `κ` the
  ratio of the largest to the least.
* `Skeleton.cutIf_linearized_rates` — the three linearised rates on a skeleton at any charge, on
  either arm, about logits of full rank on the gauge quotient.

## Modeling decisions

* **Pricing coordinates.** The iteration moves share logits and reads solved charges; the Jacobian
  is the derivative of the solved charges in the logits. No probability is an argument or a
  result.
* **Flat Euclidean lengths.** Lengths of flat vectors are read through `WithLp.toLp 2`
  (`EuclideanSpace`); dot products are the flat ones of the definitions.
* **Only the rule-column identity of the Jacobian.** The linear-algebra statements are proved for an
  arbitrary matrix, whose columns sum to zero over each rule where that is used; the
  residual Jacobian satisfies it at every charge and all logits (`Skeleton.sum_residualJacobian`).

## Scope

Linear algebra of the linearised iteration only: no statement about the nonlinear iteration (see the
local convergence module) and no rate without full column rank on the gauge quotient.
-/

@[expose] public section

open scoped BigOperators Matrix

open Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] (H : Skeleton V)

/-! ### The gauge projector -/

/-- The gauge projector averages a flat vector over the productions of each rule. -/
theorem gaugeProjector_mulVec_apply (x : (Σ R : V, H.Production R) → ℝ) (a : Σ R : V, H.Production
    R) :
    (H.gaugeProjector *ᵥ x) a = (∑ p : H.Production a.1, x ⟨a.1, p⟩) / (H.n a.1 : ℝ) := by
  simp only [mulVec, dotProduct, gaugeProjector_apply, Fintype.sum_sigma, ite_mul, zero_mul]
  rw [Finset.sum_eq_single a.1]
  · simp [Finset.mul_sum, div_eq_inv_mul]
  · intro R _ hR
    simp [Ne.symm hR]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The gauge projector kills a flat vector exactly when its logit reading is gauge-fixed. -/
theorem gaugeProjector_mulVec_eq_zero_iff (x : (Σ R : V, H.Production R) → ℝ) :
    H.gaugeProjector *ᵥ x = 0 ↔ H.IsGaugeFixed (Sigma.curry x) := by
  constructor
  · intro h R
    obtain ⟨p⟩ : Nonempty (H.Production R) := inferInstance
    have hx := congrFun h ⟨R, p⟩
    rw [gaugeProjector_mulVec_apply] at hx
    have hn : (H.n R : ℝ) ≠ 0 := by
      have : 0 < H.n R := Fintype.card_pos_iff.mpr ⟨p⟩
      exact_mod_cast this.ne'
    rw [Pi.zero_apply, div_eq_zero_iff] at hx
    exact hx.resolve_right hn
  · intro h
    funext a
    rw [gaugeProjector_mulVec_apply, Pi.zero_apply]
    have ha : ∑ p : H.Production a.1, x ⟨a.1, p⟩ = 0 := h a.1
    rw [ha, zero_div]

/-- The gauge projector is symmetric. -/
theorem gaugeProjector_transpose : H.gaugeProjectorᵀ = H.gaugeProjector := by
  ext a b
  rw [transpose_apply, gaugeProjector_apply, gaugeProjector_apply]
  by_cases h : a.1 = b.1
  · rw [if_pos h.symm, if_pos h, h]
  · rw [if_neg (Ne.symm h), if_neg h]

/-- The gauge projector is idempotent. -/
theorem gaugeProjector_mulVec_mulVec (x : (Σ R : V, H.Production R) → ℝ) :
    H.gaugeProjector *ᵥ (H.gaugeProjector *ᵥ x) = H.gaugeProjector *ᵥ x := by
  funext a
  rw [gaugeProjector_mulVec_apply]
  simp only [gaugeProjector_mulVec_apply]
  have hn : (H.n a.1 : ℝ) ≠ 0 := by
    have : 0 < H.n a.1 := Fintype.card_pos_iff.mpr ⟨a.2⟩
    exact_mod_cast this.ne'
  change (∑ _q : H.Production a.1, (∑ p : H.Production a.1, x ⟨a.1, p⟩) / (H.n a.1 : ℝ)) /
    (H.n a.1 : ℝ) = _
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change (H.n a.1 : ℝ) * _ / _ = _
  field_simp

/-- The quadratic form of the gauge projector is the squared length of the projection. -/
theorem dotProduct_gaugeProjector_mulVec (x : (Σ R : V, H.Production R) → ℝ) :
    x ⬝ᵥ (H.gaugeProjector *ᵥ x) = (H.gaugeProjector *ᵥ x) ⬝ᵥ (H.gaugeProjector *ᵥ x) := by
  conv_lhs => rw [← gaugeProjector_mulVec_mulVec]
  rw [dotProduct_mulVec, ← mulVec_transpose, gaugeProjector_transpose]

/-! ### Matrices whose rule columns sum to zero -/

section Columns

variable {H} (J : Matrix V (Σ R : V, H.Production R) ℝ)

/-- A matrix whose columns sum to zero over the productions of every rule kills the gauge
directions. -/
theorem mulVec_gaugeProjector_mulVec_eq_zero (hJ : ∀ S R, ∑ p : H.Production R, J S ⟨R, p⟩ = 0)
    (x : (Σ R : V, H.Production R) → ℝ) : J *ᵥ (H.gaugeProjector *ᵥ x) = 0 := by
  funext S
  rw [Pi.zero_apply, mulVec, dotProduct, Fintype.sum_sigma]
  refine Finset.sum_eq_zero fun R _ => ?_
  have h : ∀ p : H.Production R, J S ⟨R, p⟩ * (H.gaugeProjector *ᵥ x) ⟨R, p⟩ =
      J S ⟨R, p⟩ * ((∑ q : H.Production R, x ⟨R, q⟩) / (H.n R : ℝ)) := fun p => by
    rw [gaugeProjector_mulVec_apply]
  rw [Finset.sum_congr rfl fun p _ => h p, ← Finset.sum_mul, hJ, zero_mul]

/-- The transpose of a matrix whose rule columns sum to zero lands in the gauge-fixed
directions. -/
theorem gaugeProjector_mulVec_transpose_mulVec (hJ : ∀ S R, ∑ p : H.Production R, J S ⟨R, p⟩ = 0)
    (y : V → ℝ) : H.gaugeProjector *ᵥ (Jᵀ *ᵥ y) = 0 := by
  rw [gaugeProjector_mulVec_eq_zero_iff]
  intro R
  change ∑ p : H.Production R, ∑ S, Jᵀ ⟨R, p⟩ S * y S = 0
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun S _ => ?_
  simp_rw [transpose_apply]
  rw [← Finset.sum_mul, hJ, zero_mul]

variable [DecidableEq (Σ R : V, H.Production R)]

/-- The quadratic form of the damped, gauge-fixed normal matrix `JᵀJ + μ·I + Π` of a matrix `J`,
with `μ` the damping and `Π` the gauge projector, is `(J·x)·(J·x) + μ·(x·x) + (Π·x)·(Π·x)` at a flat
vector `x`. -/
theorem dotProduct_normalMatrix_mulVec (μ : ℝ) (x : (Σ R : V, H.Production R) → ℝ) :
    x ⬝ᵥ ((Jᵀ * J + μ • 1 + H.gaugeProjector) *ᵥ x) =
      (J *ᵥ x) ⬝ᵥ (J *ᵥ x) + μ * (x ⬝ᵥ x) +
        (H.gaugeProjector *ᵥ x) ⬝ᵥ (H.gaugeProjector *ᵥ x) := by
  rw [add_mulVec, add_mulVec, ← mulVec_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
    dotProduct_add, dotProduct_smul, dotProduct_gaugeProjector_mulVec, dotProduct_mulVec,
    vecMul_transpose, smul_eq_mul]

/-- **The damped, gauge-fixed normal matrix is invertible** when the matrix `J` kills no nonzero
gauge-fixed direction and the damping is nonnegative. -/
theorem isUnit_det_normalMatrix
    (hrank : ∀ v : (Σ R : V, H.Production R) → ℝ, H.IsGaugeFixed (Sigma.curry v) → J *ᵥ v = 0 → v
        = 0)
    {μ : ℝ} (hμ : 0 ≤ μ) : IsUnit (Jᵀ * J + μ • 1 + H.gaugeProjector).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv, hMv⟩ := exists_mulVec_eq_zero_iff.mpr hdet
  have hq := dotProduct_normalMatrix_mulVec J μ v
  rw [hMv, dotProduct_zero] at hq
  have h1 := Matrix.GaussNewton.dotProduct_self_nonneg (J *ᵥ v)
  have h2 := mul_nonneg hμ (Matrix.GaussNewton.dotProduct_self_nonneg v)
  have h3 := Matrix.GaussNewton.dotProduct_self_nonneg (H.gaugeProjector *ᵥ v)
  have hJv : (J *ᵥ v) ⬝ᵥ (J *ᵥ v) = 0 := by linarith
  have hPv : (H.gaugeProjector *ᵥ v) ⬝ᵥ (H.gaugeProjector *ᵥ v) = 0 := by linarith
  rw [dotProduct_self_eq_zero] at hJv hPv
  exact hv (hrank v ((gaugeProjector_mulVec_eq_zero_iff H v).mp hPv) hJv)

/-- **The undamped, gauge-fixed normal matrix is invertible exactly at full rank**: `JᵀJ + Π`, `Π`
the gauge projector, has an inverse exactly when the matrix `J` kills no nonzero gauge-fixed
direction. -/
theorem isUnit_det_normalMatrix_zero_iff :
    IsUnit (Jᵀ * J + (0 : ℝ) • 1 + H.gaugeProjector).det ↔
      ∀ v : (Σ R : V, H.Production R) → ℝ, H.IsGaugeFixed (Sigma.curry v) → J *ᵥ v = 0 →
        v = 0 := by
  refine ⟨fun hM v hv hJv => ?_, fun h => isUnit_det_normalMatrix J h le_rfl⟩
  by_contra hne
  refine hM.ne_zero (exists_mulVec_eq_zero_iff.mp ⟨v, hne, ?_⟩)
  rw [add_mulVec, add_mulVec, ← mulVec_mulVec, hJv, mulVec_zero, zero_smul, zero_mulVec,
    (gaugeProjector_mulVec_eq_zero_iff H v).mpr hv, add_zero, add_zero]

/-- **The gauge-fixed solve of the damped normal equations.** When the columns of the matrix `J` sum
to zero over the productions of every rule, the damping `μ` is nonnegative, the damped, gauge-fixed
normal matrix is invertible and the right-hand side `b` is gauge-fixed, the solve
`z = (JᵀJ + μ·I + Π)⁻¹·b`, with `Π` the gauge projector, is gauge-fixed and solves the damped normal
equations `JᵀJ·z + μ·z = b`.
-/
theorem normalSolve_spec (hJ : ∀ S R, ∑ p : H.Production R, J S ⟨R, p⟩ = 0) {μ : ℝ} (hμ : 0 ≤ μ)
    (hM : IsUnit (Jᵀ * J + μ • 1 + H.gaugeProjector).det) {b : (Σ R : V, H.Production R) → ℝ}
    (hb : H.gaugeProjector *ᵥ b = 0) :
    H.gaugeProjector *ᵥ ((Jᵀ * J + μ • 1 + H.gaugeProjector)⁻¹ *ᵥ b) = 0 ∧
      Jᵀ *ᵥ (J *ᵥ ((Jᵀ * J + μ • 1 + H.gaugeProjector)⁻¹ *ᵥ b)) +
          μ • ((Jᵀ * J + μ • 1 + H.gaugeProjector)⁻¹ *ᵥ b) = b := by
  set z := (Jᵀ * J + μ • 1 + H.gaugeProjector)⁻¹ *ᵥ b with hz
  have hMz : (Jᵀ * J + μ • 1 + H.gaugeProjector) *ᵥ z = b := by
    rw [hz, mulVec_mulVec, mul_nonsing_inv _ hM, one_mulVec]
  have hexp : (Jᵀ * J + μ • 1 + H.gaugeProjector) *ᵥ z =
      Jᵀ *ᵥ (J *ᵥ z) + μ • z + H.gaugeProjector *ᵥ z := by
    rw [add_mulVec, add_mulVec, ← mulVec_mulVec, smul_mulVec, one_mulVec]
  have hPz : H.gaugeProjector *ᵥ z = 0 := by
    have h : H.gaugeProjector *ᵥ ((Jᵀ * J + μ • 1 + H.gaugeProjector) *ᵥ z) =
        H.gaugeProjector *ᵥ b := by rw [hMz]
    rw [hb, hexp, mulVec_add, mulVec_add, gaugeProjector_mulVec_transpose_mulVec J hJ,
      mulVec_smul, gaugeProjector_mulVec_mulVec, zero_add] at h
    have h' : (μ + 1) • H.gaugeProjector *ᵥ z = 0 := by rw [add_smul, one_smul]; exact h
    exact (smul_eq_zero.mp h').resolve_left (by linarith)
  refine ⟨hPz, ?_⟩
  rw [← hMz, hexp, hPz, add_zero]

omit [DecidableEq (Σ R : V, H.Production R)] in
/-- **The least squared gain bounds the gain of every gauge-fixed direction**:
`inf (quotientGainSet J)·(w·w) ≤ (Jw)·(Jw)` for a matrix `J` and a flat vector `w` with `Π·w = 0`,
`Π` the gauge projector. -/
theorem sInf_quotientGainSet_mul_le {w : (Σ R : V, H.Production R) → ℝ}
    (hw : H.gaugeProjector *ᵥ w = 0) :
    sInf (H.quotientGainSet J) * (w ⬝ᵥ w) ≤ (J *ᵥ w) ⬝ᵥ (J *ᵥ w) := by
  by_cases h0 : w = 0
  · subst h0
    simp
  · have hpos : 0 < w ⬝ᵥ w := Matrix.GaussNewton.dotProduct_self_pos h0
    have hmem : (J *ᵥ w) ⬝ᵥ (J *ᵥ w) / (w ⬝ᵥ w) ∈ H.quotientGainSet J :=
      ⟨w, h0, (gaugeProjector_mulVec_eq_zero_iff H w).mp hw, rfl⟩
    have hbdd : BddBelow (H.quotientGainSet J) := by
      refine ⟨0, fun t ht => ?_⟩
      obtain ⟨v, _, _, rfl⟩ := ht
      exact div_nonneg (Matrix.GaussNewton.dotProduct_self_nonneg _)
        (Matrix.GaussNewton.dotProduct_self_nonneg _)
    have h := csInf_le hbdd hmem
    rwa [le_div_iff₀ hpos] at h

end Columns

/-! ### Euclidean lengths of flat vectors -/

section Euclid

variable {ι : Type*} [Fintype ι]

end Euclid

/-! ### One round of the linearised iteration -/

section Round

variable {H} [DecidableEq (Σ R : V, H.Production R)] (J : Matrix V (Σ R : V, H.Production R) ℝ)

/-- **One round of the linearised, gauge-fixed Levenberg–Marquardt iteration.** Let `J` have rule
columns summing to zero, the damped normal matrix be invertible, `s > 0` the least squared gain of
`J` on the gauge quotient, with damping `μ ≥ 0`, gain `0 < α ≤ 1` and `Π` the gauge projector. From
a gauge-fixed `x`, at any noise `ξ`, the round `x' = x − α·(JᵀJ + μ·I + Π)⁻¹·Jᵀ(J·x + ξ)` is
gauge-fixed and `‖x'‖ ≤ (1 − α·s/(s + μ))·‖x‖ + (α/√s)·‖ξ‖` in Euclidean lengths. -/
theorem normalRound_bound (hJ : ∀ S R, ∑ p : H.Production R, J S ⟨R, p⟩ = 0) {μ α : ℝ} (hμ : 0 ≤ μ)
    (hM : IsUnit (Jᵀ * J + μ • 1 + H.gaugeProjector).det) (hs : 0 < sInf (H.quotientGainSet J))
    (hα0 : 0 < α) (hα1 : α ≤ 1) {x : (Σ R : V, H.Production R) → ℝ} (hx : H.gaugeProjector *ᵥ x = 0)
    (ξ : V → ℝ) :
    H.gaugeProjector *ᵥ
        (x - α • ((Jᵀ * J + μ • 1 + H.gaugeProjector)⁻¹ *ᵥ (Jᵀ *ᵥ (J *ᵥ x + ξ)))) = 0 ∧
      ‖WithLp.toLp 2
          (x - α • ((Jᵀ * J + μ • 1 + H.gaugeProjector)⁻¹ *ᵥ (Jᵀ *ᵥ (J *ᵥ x + ξ))))‖ ≤
        (1 - α * sInf (H.quotientGainSet J) / (sInf (H.quotientGainSet J) + μ)) *
            ‖WithLp.toLp 2 x‖ +
          α / Real.sqrt (sInf (H.quotientGainSet J)) * ‖WithLp.toLp 2 ξ‖ := by
  set M := Jᵀ * J + μ • 1 + H.gaugeProjector with hMdef
  set s := sInf (H.quotientGainSet J) with hsdef
  obtain ⟨hPz1, hz1⟩ :=
    normalSolve_spec J hJ hμ hM (gaugeProjector_mulVec_transpose_mulVec J hJ (J *ᵥ x))
  obtain ⟨hPz2, hz2⟩ :=
    normalSolve_spec J hJ hμ hM (gaugeProjector_mulVec_transpose_mulVec J hJ ξ)
  set z1 := M⁻¹ *ᵥ (Jᵀ *ᵥ (J *ᵥ x)) with hz1def
  set z2 := M⁻¹ *ᵥ (Jᵀ *ᵥ ξ) with hz2def
  have hsplit : M⁻¹ *ᵥ (Jᵀ *ᵥ (J *ᵥ x + ξ)) = z1 + z2 := by
    rw [mulVec_add, mulVec_add]
  rw [hsplit]
  refine ⟨?_, ?_⟩
  · rw [mulVec_sub, mulVec_smul, mulVec_add, hx, hPz1, hPz2]
    simp
  -- the deterministic part `w = x − z1` solves `JᵀJw + μw = μx`
  set w := x - z1 with hwdef
  have hPw : H.gaugeProjector *ᵥ w = 0 := by rw [hwdef, mulVec_sub, hx, hPz1, sub_zero]
  have hw : Jᵀ *ᵥ (J *ᵥ w) + μ • w = μ • x := by
    rw [hwdef, mulVec_sub, mulVec_sub, smul_sub]
    calc Jᵀ *ᵥ (J *ᵥ x) - Jᵀ *ᵥ (J *ᵥ z1) + (μ • x - μ • z1)
        = (Jᵀ *ᵥ (J *ᵥ z1) + μ • z1) - Jᵀ *ᵥ (J *ᵥ z1) + (μ • x - μ • z1) := by rw [hz1]
      _ = μ • x := by abel
  have hq : ∀ v : (Σ R : V, H.Production R) → ℝ,
      v ⬝ᵥ (Jᵀ *ᵥ (J *ᵥ v) + μ • v) = (J *ᵥ v) ⬝ᵥ (J *ᵥ v) + μ * (v ⬝ᵥ v) := by
    intro v
    rw [dotProduct_add, dotProduct_mulVec, vecMul_transpose, dotProduct_smul, smul_eq_mul]
  have hs0 : 0 ≤ s := le_of_lt hs
  -- bound on `w`
  have hwn : (s + μ) * ‖WithLp.toLp 2 w‖ ≤ μ * ‖WithLp.toLp 2 x‖ := by
    have h1 := hq w
    rw [hw, dotProduct_smul, smul_eq_mul] at h1
    have h2 := sInf_quotientGainSet_mul_le J hPw
    have h3 := EuclideanSpace.dotProduct_le_norm_toLp_mul w x
    have hww := EuclideanSpace.norm_toLp_sq w
    have hnw : 0 ≤ ‖WithLp.toLp 2 w‖ := norm_nonneg _
    have hnx : 0 ≤ ‖WithLp.toLp 2 x‖ := norm_nonneg _
    have key : (s + μ) * ‖WithLp.toLp 2 w‖ * ‖WithLp.toLp 2 w‖ ≤
        μ * ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 w‖ := by
      have : (s + μ) * (w ⬝ᵥ w) ≤ μ * (w ⬝ᵥ x) := by nlinarith
      rw [← hww] at this
      nlinarith [mul_le_mul_of_nonneg_left h3 hμ]
    rcases eq_or_lt_of_le hnw with h0 | hpos
    · rw [← h0, mul_zero]
      exact mul_nonneg hμ hnx
    · exact le_of_mul_le_mul_right key hpos
  -- bound on `z2`
  have hz2n : Real.sqrt s * ‖WithLp.toLp 2 z2‖ ≤ ‖WithLp.toLp 2 ξ‖ := by
    have h1 := hq z2
    rw [hz2, dotProduct_mulVec, vecMul_transpose] at h1
    have h2 := sInf_quotientGainSet_mul_le J hPz2
    have h3 := EuclideanSpace.dotProduct_le_norm_toLp_mul (J *ᵥ z2) ξ
    have hJJ := EuclideanSpace.norm_toLp_sq (J *ᵥ z2)
    have hzz := EuclideanSpace.norm_toLp_sq z2
    have hnJ : 0 ≤ ‖WithLp.toLp 2 (J *ᵥ z2)‖ := norm_nonneg _
    have hnξ : 0 ≤ ‖WithLp.toLp 2 ξ‖ := norm_nonneg _
    have hnz : 0 ≤ ‖WithLp.toLp 2 z2‖ := norm_nonneg _
    have hμz := mul_nonneg hμ (Matrix.GaussNewton.dotProduct_self_nonneg z2)
    have hJle : ‖WithLp.toLp 2 (J *ᵥ z2)‖ ≤ ‖WithLp.toLp 2 ξ‖ := by
      have : ‖WithLp.toLp 2 (J *ᵥ z2)‖ * ‖WithLp.toLp 2 (J *ᵥ z2)‖ ≤
          ‖WithLp.toLp 2 ξ‖ * ‖WithLp.toLp 2 (J *ᵥ z2)‖ := by nlinarith
      rcases eq_or_lt_of_le hnJ with h0 | hpos
      · rw [← h0]
        exact hnξ
      · exact le_of_mul_le_mul_right this hpos
    have hsq : (Real.sqrt s * ‖WithLp.toLp 2 z2‖) ^ 2 ≤ ‖WithLp.toLp 2 ξ‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hs0, hzz]
      nlinarith
    exact (pow_le_pow_iff_left₀ (mul_nonneg (Real.sqrt_nonneg _) hnz) hnξ two_ne_zero).mp hsq
  -- assemble
  have hx' : x - α • (z1 + z2) = (1 - α) • x + α • w - α • z2 := by
    rw [hwdef, smul_add, smul_sub, sub_smul, one_smul]
    abel
  rw [hx', WithLp.toLp_sub, WithLp.toLp_add, WithLp.toLp_smul, WithLp.toLp_smul,
    WithLp.toLp_smul]
  have htri := norm_sub_le ((1 - α) • WithLp.toLp 2 x + α • WithLp.toLp 2 w)
    (α • WithLp.toLp 2 z2)
  have htri2 := norm_add_le ((1 - α) • WithLp.toLp 2 x) (α • WithLp.toLp 2 w)
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - α),
    abs_of_pos hα0] at htri htri2
  have hsμ : 0 < s + μ := by linarith
  have hsqrt : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hwb : ‖WithLp.toLp 2 w‖ ≤ μ / (s + μ) * ‖WithLp.toLp 2 x‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hsμ]
    linarith
  have hzb : ‖WithLp.toLp 2 z2‖ ≤ ‖WithLp.toLp 2 ξ‖ / Real.sqrt s := by
    rw [le_div_iff₀ hsqrt]
    linarith
  have hcoef : 1 - α * s / (s + μ) = (1 - α) + α * (μ / (s + μ)) := by
    field_simp
    ring
  rw [hcoef]
  calc ‖(1 - α) • WithLp.toLp 2 x + α • WithLp.toLp 2 w - α • WithLp.toLp 2 z2‖
      ≤ (1 - α) * ‖WithLp.toLp 2 x‖ + α * ‖WithLp.toLp 2 w‖ + α * ‖WithLp.toLp 2 z2‖ := by
        linarith
    _ ≤ (1 - α) * ‖WithLp.toLp 2 x‖ + α * (μ / (s + μ) * ‖WithLp.toLp 2 x‖) +
          α * (‖WithLp.toLp 2 ξ‖ / Real.sqrt s) := by
        gcongr
    _ = ((1 - α) + α * (μ / (s + μ))) * ‖WithLp.toLp 2 x‖ +
          α / Real.sqrt s * ‖WithLp.toLp 2 ξ‖ := by ring

end Round

/-! ### The linearised iteration -/

section Iterate

variable {H} [DecidableEq (Σ R : V, H.Production R)]

omit [DecidableEq (Σ R : V, H.Production R)] in
/-- A logit direction is gauge-fixed exactly when the gauge projector kills its flat reading. -/
theorem isGaugeFixed_iff_gaugeProjector_mulVec (δ : H.ProdFun) :
    H.IsGaugeFixed δ ↔ H.gaugeProjector *ᵥ Sigma.uncurry δ = 0 := by
  rw [gaugeProjector_mulVec_eq_zero_iff, Sigma.curry_uncurry]

/-- **The undamped, noiseless linearised iteration is an exact geometric contraction.** When the
Jacobian kills no nonzero gauge-fixed direction, the linearised Gauss–Newton iteration with gain
`α` and zero noise, from a gauge-fixed start `δ₀`, is `(1 − α)^t·δ₀`. -/
theorem noisyIterate_zero_zero_eq (γ ηc : H.ProdFun) (hrank : H.IsQuotientFullRank γ ηc)
    (α : ℝ) {δ₀ : H.ProdFun} (hδ₀ : H.IsGaugeFixed δ₀) (t : ℕ) :
    H.noisyIterate γ ηc 0 α δ₀ (fun _ => 0) t = (1 - α) ^ t • δ₀ := by
  set J := H.residualJacobian γ ηc with hJdef
  have hM := isUnit_det_normalMatrix J hrank (le_refl (0 : ℝ))
  have hP : H.gaugeProjector *ᵥ Sigma.uncurry δ₀ = 0 :=
    (isGaugeFixed_iff_gaugeProjector_mulVec δ₀).mp hδ₀
  have hsolve : (Jᵀ * J + (0 : ℝ) • 1 + H.gaugeProjector)⁻¹ *ᵥ
      (Jᵀ *ᵥ (J *ᵥ Sigma.uncurry δ₀)) = Sigma.uncurry δ₀ := by
    have hMu : (Jᵀ * J + (0 : ℝ) • 1 + H.gaugeProjector) *ᵥ Sigma.uncurry δ₀ =
        Jᵀ *ᵥ (J *ᵥ Sigma.uncurry δ₀) := by
      rw [add_mulVec, add_mulVec, ← mulVec_mulVec, hP, zero_smul, zero_mulVec, add_zero,
        add_zero]
    rw [← hMu, mulVec_mulVec, nonsing_inv_mul _ hM, one_mulVec]
  have hflat : ∀ t, Sigma.uncurry (H.noisyIterate γ ηc 0 α δ₀ (fun _ => 0) t) =
      (1 - α) ^ t • Sigma.uncurry δ₀ := by
    intro t
    induction t with
    | zero => rw [noisyIterate_zero, pow_zero, one_smul]
    | succ t ih =>
      change Sigma.uncurry (H.noisyIterate γ ηc 0 α δ₀ (fun _ => 0) t) -
          α • ((Jᵀ * J + (0 : ℝ) • 1 + H.gaugeProjector)⁻¹ *ᵥ
            (Jᵀ *ᵥ (J *ᵥ Sigma.uncurry (H.noisyIterate γ ηc 0 α δ₀ (fun _ => 0) t) + 0))) = _
      rw [ih, add_zero, mulVec_smul, mulVec_smul, mulVec_smul, hsolve, smul_smul, ← sub_smul,
        pow_succ]
      congr 1
      ring
  rw [← Sigma.curry_uncurry (H.noisyIterate γ ηc 0 α δ₀ (fun _ => 0) t), hflat t]
  rfl

/-- **The linearised iteration contracts by `1 − α·s/(s + μ)` up to the noise.** When the Jacobian
kills no nonzero gauge-fixed direction and its least squared gain `s` on the gauge quotient is
positive, then for damping `μ ≥ 0`, gain `0 < α ≤ 1`, noise `ξ_t` and a gauge-fixed start, every
iterate is gauge-fixed and every round satisfies `‖δ_{t+1}‖ ≤ (1 − α·s/(s + μ))·‖δ_t‖ +
(α/√s)·‖ξ_t‖` in Euclidean lengths. -/
theorem noisyIterate_bound (γ ηc : H.ProdFun)
    (hrank : H.IsQuotientFullRank γ ηc)
    (hs : 0 < sInf (H.quotientGainSet (H.residualJacobian γ ηc))) {μ α : ℝ} (hμ : 0 ≤ μ)
    (hα0 : 0 < α) (hα1 : α ≤ 1) {δ₀ : H.ProdFun} (hδ₀ : H.IsGaugeFixed δ₀) (ξ : ℕ → V → ℝ)
    (t : ℕ) :
    H.IsGaugeFixed (H.noisyIterate γ ηc μ α δ₀ ξ t) ∧
      ‖WithLp.toLp 2 (Sigma.uncurry (H.noisyIterate γ ηc μ α δ₀ ξ (t + 1)))‖ ≤
        (1 - α * sInf (H.quotientGainSet (H.residualJacobian γ ηc)) /
            (sInf (H.quotientGainSet (H.residualJacobian γ ηc)) + μ)) *
            ‖WithLp.toLp 2 (Sigma.uncurry (H.noisyIterate γ ηc μ α δ₀ ξ t))‖ +
          α / Real.sqrt (sInf (H.quotientGainSet (H.residualJacobian γ ηc))) *
            ‖WithLp.toLp 2 (ξ t)‖ := by
  have hJ := sum_residualJacobian γ ηc
  have hM := isUnit_det_normalMatrix (H.residualJacobian γ ηc) hrank hμ
  have hfix : ∀ t, H.IsGaugeFixed (H.noisyIterate γ ηc μ α δ₀ ξ t) := by
    intro t
    induction t with
    | zero => exact hδ₀
    | succ t ih =>
      rw [isGaugeFixed_iff_gaugeProjector_mulVec]
      exact (normalRound_bound _ hJ hμ hM hs hα0 hα1
        ((isGaugeFixed_iff_gaugeProjector_mulVec _).mp ih) (ξ t)).1
  refine ⟨hfix t, ?_⟩
  exact (normalRound_bound _ hJ hμ hM hs hα0 hα1
    ((isGaugeFixed_iff_gaugeProjector_mulVec _).mp (hfix t)) (ξ t)).2

end Iterate

/-! ### The first-order step and the condition number -/

section SoftmaxVisitation

variable {H} (J : Matrix V (Σ R : V, H.Production R) ℝ)

/-- The squared gains of a matrix `J` on the gauge quotient are the values of `v ↦ (Jv)·(Jv)` on the
gauge-fixed unit sphere. -/
theorem quotientGainSet_eq_image :
    H.quotientGainSet J = (fun v => (J *ᵥ v) ⬝ᵥ (J *ᵥ v)) ''
      {v | H.gaugeProjector *ᵥ v = 0 ∧ v ⬝ᵥ v = 1} := by
  ext t
  constructor
  · rintro ⟨v, hv, hfix, rfl⟩
    have hpos : 0 < v ⬝ᵥ v := Matrix.GaussNewton.dotProduct_self_pos hv
    set c := (Real.sqrt (v ⬝ᵥ v))⁻¹ with hc
    have hc2 : c * c * (v ⬝ᵥ v) = 1 := by
      rw [hc, ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
    refine ⟨c • v, ⟨?_, ?_⟩, ?_⟩
    · rw [mulVec_smul, (gaugeProjector_mulVec_eq_zero_iff H v).mpr hfix, smul_zero]
    · rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, hc2]
    · simp only
      rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc,
        eq_div_iff hpos.ne', mul_comm, ← mul_assoc, mul_comm (v ⬝ᵥ v), hc2, one_mul]
  · rintro ⟨v, ⟨hfix, hone⟩, rfl⟩
    have hv : v ≠ 0 := by
      rintro rfl
      simp at hone
    exact ⟨v, hv, (gaugeProjector_mulVec_eq_zero_iff H v).mp hfix, by rw [hone, div_one]⟩

omit [DecidableEq V] in
/-- The squared gains on the gauge quotient form a compact set (the gauge-fixed unit sphere is
compact and the gain is continuous). -/
theorem isCompact_quotientGainSet : IsCompact (H.quotientGainSet J) := by
  classical
  rw [quotientGainSet_eq_image]
  have hcont : Continuous fun v : (Σ R : V, H.Production R) → ℝ => (J *ᵥ v) ⬝ᵥ (J *ᵥ v) :=
    (continuous_const.matrix_mulVec continuous_id).dotProduct
      (continuous_const.matrix_mulVec continuous_id)
  refine IsCompact.image ?_ hcont
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · refine IsClosed.inter ?_ ?_
    · exact isClosed_eq (continuous_const.matrix_mulVec continuous_id) continuous_const
    · exact isClosed_eq (continuous_id.dotProduct continuous_id) continuous_const
  · refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨1, fun v hv => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun a => ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, Real.sqrt_le_one]
    have h1 : v a * v a ≤ v ⬝ᵥ v :=
      Finset.single_le_sum (f := fun b => v b * v b) (fun b _ => mul_self_nonneg (v b))
        (Finset.mem_univ a)
    rw [hv.2] at h1
    nlinarith

omit [DecidableEq V] in
/-- **A first-order step along a unit direction contracts it by no more than its gain allows**: for
a matrix `J`, a step size `h` and a flat vector `v` with `v·v = 1`,
`(1 − h·(Jv)·(Jv))² ≤ ‖v − h·JᵀJ·v‖²`. -/
theorem sq_le_dotProduct_gradientStep (h : ℝ) {v : (Σ R : V, H.Production R) → ℝ}
    (hv : v ⬝ᵥ v = 1) :
    (1 - h * ((J *ᵥ v) ⬝ᵥ (J *ᵥ v))) ^ 2 ≤
      (v - h • (Jᵀ * J) *ᵥ v) ⬝ᵥ (v - h • (Jᵀ * J) *ᵥ v) := by
  set a := (J *ᵥ v) ⬝ᵥ (J *ᵥ v) with ha
  have hAv : h • (Jᵀ * J) *ᵥ v = h • (Jᵀ *ᵥ (J *ᵥ v)) := by
    rw [← mulVec_mulVec]
  have hva : v ⬝ᵥ (Jᵀ *ᵥ (J *ᵥ v)) = a := by
    rw [dotProduct_mulVec, vecMul_transpose]
  have hexp : (v - h • (Jᵀ * J) *ᵥ v) ⬝ᵥ (v - h • (Jᵀ * J) *ᵥ v) =
      v ⬝ᵥ v - 2 * h * a + h ^ 2 * ((Jᵀ *ᵥ (J *ᵥ v)) ⬝ᵥ (Jᵀ *ᵥ (J *ᵥ v))) := by
    rw [hAv, sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_smul, smul_dotProduct,
      smul_dotProduct, dotProduct_smul, hva, dotProduct_comm (Jᵀ *ᵥ (J *ᵥ v)) v, hva,
      smul_eq_mul, smul_eq_mul]
    ring
  rw [hexp, hv]
  have hcs := EuclideanSpace.dotProduct_le_norm_toLp_mul v (Jᵀ *ᵥ (J *ᵥ v))
  have hnv : ‖WithLp.toLp 2 v‖ = 1 := by
    have h1 := EuclideanSpace.norm_toLp_sq v
    rw [hv] at h1
    have h2 : 0 ≤ ‖WithLp.toLp 2 v‖ := norm_nonneg _
    nlinarith
  rw [hva, hnv, one_mul] at hcs
  have ha0 : 0 ≤ a := Matrix.GaussNewton.dotProduct_self_nonneg _
  have hsq := EuclideanSpace.norm_toLp_sq (Jᵀ *ᵥ (J *ᵥ v))
  have hb : a ^ 2 ≤ (Jᵀ *ᵥ (J *ᵥ v)) ⬝ᵥ (Jᵀ *ᵥ (J *ᵥ v)) := by
    rw [← hsq]
    exact pow_le_pow_left₀ ha0 hcs 2
  nlinarith [sq_nonneg h]

omit [DecidableEq V] in
/-- **The first-order step inherits the condition number.** If the least squared gain of a matrix
`J` on the gauge quotient is positive, then for every step size `h` the gradient step
`δ ↦ δ − h·JᵀJ·δ` multiplies the length of some nonzero gauge-fixed direction `δ` by at least
`(κ − 1)/(κ + 1)`, with `κ = sup/inf` of the squared gains:
`((κ − 1)/(κ + 1))²·‖δ‖² ≤ ‖δ − h·JᵀJ·δ‖²`. -/
theorem exists_gradientStep_slow (hs : 0 < sInf (H.quotientGainSet J)) (h : ℝ) :
    ∃ δ : (Σ R : V, H.Production R) → ℝ, δ ≠ 0 ∧ H.IsGaugeFixed (Sigma.curry δ) ∧
      ((sSup (H.quotientGainSet J) / sInf (H.quotientGainSet J) - 1) /
          (sSup (H.quotientGainSet J) / sInf (H.quotientGainSet J) + 1)) ^ 2 * (δ ⬝ᵥ δ) ≤
        (δ - h • (Jᵀ * J) *ᵥ δ) ⬝ᵥ (δ - h • (Jᵀ * J) *ᵥ δ) := by
  classical
  set S := H.quotientGainSet J with hSdef
  have hK := isCompact_quotientGainSet J
  have hne : S.Nonempty := by
    by_contra h0
    rw [Set.not_nonempty_iff_eq_empty] at h0
    rw [h0, Real.sInf_empty] at hs
    exact lt_irrefl 0 hs
  have hmin := hK.sInf_mem hne
  have hmax := hK.sSup_mem hne
  have hle : sInf S ≤ sSup S := le_csSup hK.bddAbove hmin
  set s := sInf S with hsdef
  set L := sSup S with hLdef
  have hL : 0 < L := lt_of_lt_of_le hs hle
  have hq : (L / s - 1) / (L / s + 1) = (L - s) / (L + s) := by
    field_simp
  have hq0 : 0 ≤ (L - s) / (L + s) := div_nonneg (by linarith) (by linarith)
  rw [hq]
  have pick : ∀ r ∈ S, (L - s) / (L + s) ≤ |1 - h * r| →
      ∃ δ : (Σ R : V, H.Production R) → ℝ, δ ≠ 0 ∧ H.IsGaugeFixed (Sigma.curry δ) ∧
        ((L - s) / (L + s)) ^ 2 * (δ ⬝ᵥ δ) ≤
          (δ - h • (Jᵀ * J) *ᵥ δ) ⬝ᵥ (δ - h • (Jᵀ * J) *ᵥ δ) := by
    intro r hr hbound
    rw [hSdef, quotientGainSet_eq_image] at hr
    obtain ⟨v, ⟨hfix, hone⟩, rfl⟩ := hr
    have hv : v ≠ 0 := by
      rintro rfl
      simp at hone
    refine ⟨v, hv, (gaugeProjector_mulVec_eq_zero_iff H v).mp hfix, ?_⟩
    rw [hone, mul_one]
    refine le_trans ?_ (sq_le_dotProduct_gradientStep J h hone)
    rw [← sq_abs (1 - _)]
    exact pow_le_pow_left₀ hq0 hbound 2
  by_cases hcase : h * (s + L) ≤ 2
  · refine pick s hmin ?_
    refine le_trans ?_ (le_abs_self _)
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  · rw [not_le] at hcase
    refine pick L hmax ?_
    refine le_trans ?_ (neg_le_abs _)
    rw [div_le_iff₀ (by linarith)]
    nlinarith

end SoftmaxVisitation

/-! ### The rates on either arm -/

section Rates

/-- **Rates of the linearised second-order iteration**, on a skeleton at any charge `γ` and on
either arm (the priced skeleton `G.cutIf cut`), about logits `ηtrue` at which the residual Jacobian
has full column rank on the gauge quotient with least gain `σ_J > 0`:

* the undamped, noiseless iteration with gain `α ∈ (0, 1]` from a gauge-fixed start is exactly
  `(1 − α)^t·δ₀`, and so is its image under every affine change of coordinates, whose errors about
  the image of `ηtrue` carry the same factor;
* with damping `μ > 0`, gain `α ∈ (0, 1]` and no noise, from a gauge-fixed start, every round
  contracts the squared Euclidean length by `(1 − α·σ_J²/(σ_J² + μ))²`;
* for every step size `h > 0` the first-order step `δ ↦ δ − h·J_resᵀJ_res·δ` multiplies the length
  of some nonzero gauge-fixed direction by at least `(κ − 1)/(κ + 1)`, `κ` the ratio of the largest
  to the least squared gain on the gauge quotient. -/
theorem cutIf_linearized_rates (G : Skeleton V) (γ : G.ProdFun) (cut : Bool)
    [DecidableEq (Σ R : V, (G.cutIf cut).Production R)] (ηtrue : G.ProdFun)
    (hrank : (G.cutIf cut).IsQuotientFullRank γ ηtrue)
    (hσ : 0 < (G.cutIf cut).quotientMinGain γ ηtrue) :
    (∀ α : ℝ, ∀ δ₀ : G.ProdFun, G.IsGaugeFixed δ₀ → ∀ t : ℕ,
      (G.cutIf cut).noisyIterate γ ηtrue 0 α δ₀ (fun _ => 0) t = (1 - α) ^ t • δ₀ ∧
        ∀ A : G.ProdFun →ᵃ[ℝ] G.ProdFun,
          A (fun R p => ηtrue R p +
              (G.cutIf cut).noisyIterate γ ηtrue 0 α δ₀ (fun _ => 0) t R p) - A ηtrue =
            (1 - α) ^ t • (A (ηtrue + δ₀) - A ηtrue)) ∧
    (∀ α μ : ℝ, 0 < α → α ≤ 1 → 0 < μ → ∀ δ₀ : G.ProdFun, G.IsGaugeFixed δ₀ → ∀ t : ℕ,
      Sigma.uncurry ((G.cutIf cut).noisyIterate γ ηtrue μ α δ₀ (fun _ => 0) (t + 1)) ⬝ᵥ
          Sigma.uncurry ((G.cutIf cut).noisyIterate γ ηtrue μ α δ₀ (fun _ => 0) (t + 1)) ≤
        (1 - α * (G.cutIf cut).quotientMinGain γ ηtrue ^ 2 /
            ((G.cutIf cut).quotientMinGain γ ηtrue ^ 2 + μ)) ^ 2 *
          (Sigma.uncurry ((G.cutIf cut).noisyIterate γ ηtrue μ α δ₀ (fun _ => 0) t) ⬝ᵥ
            Sigma.uncurry ((G.cutIf cut).noisyIterate γ ηtrue μ α δ₀ (fun _ => 0) t))) ∧
    (∀ h : ℝ, ∃ δ : (Σ R : V, (G.cutIf cut).Production R) → ℝ, δ ≠ 0 ∧
      (G.cutIf cut).IsGaugeFixed (Sigma.curry δ) ∧
      ((sSup ((G.cutIf cut).quotientGainSet
            ((G.cutIf cut).residualJacobian γ ηtrue)) /
          sInf ((G.cutIf cut).quotientGainSet
            ((G.cutIf cut).residualJacobian γ ηtrue)) - 1) /
        (sSup ((G.cutIf cut).quotientGainSet
            ((G.cutIf cut).residualJacobian γ ηtrue)) /
          sInf ((G.cutIf cut).quotientGainSet
            ((G.cutIf cut).residualJacobian γ ηtrue)) + 1)) ^ 2 * (δ ⬝ᵥ δ) ≤
        (δ - h • (((G.cutIf cut).residualJacobian γ ηtrue)ᵀ *
            (G.cutIf cut).residualJacobian γ ηtrue) *ᵥ δ) ⬝ᵥ
          (δ - h • (((G.cutIf cut).residualJacobian γ ηtrue)ᵀ *
            (G.cutIf cut).residualJacobian γ ηtrue) *ᵥ δ)) := by
  have hs : 0 < sInf ((G.cutIf cut).quotientGainSet
      ((G.cutIf cut).residualJacobian γ ηtrue)) := Real.sqrt_pos.mp hσ
  have hσsq : (G.cutIf cut).quotientMinGain γ ηtrue ^ 2 =
      sInf ((G.cutIf cut).quotientGainSet
        ((G.cutIf cut).residualJacobian γ ηtrue)) := Real.sq_sqrt hs.le
  refine ⟨?_, ?_, ?_⟩
  · intro α δ₀ hδ₀ t
    have h : (G.cutIf cut).noisyIterate γ ηtrue 0 α δ₀ (fun _ => 0) t = (1 - α) ^ t • δ₀ :=
      noisyIterate_zero_zero_eq (H := G.cutIf cut) γ ηtrue hrank α hδ₀ t
    refine ⟨h, fun A => ?_⟩
    have hA : ∀ v : G.ProdFun, A (ηtrue + v) - A ηtrue = A.linear v := fun v => by
      rw [add_comm, ← vadd_eq_add, A.map_vadd, vadd_eq_add, add_sub_cancel_right]
    rw [h, hA, ← map_smul]
    exact hA _
  swap
  · intro h
    exact exists_gradientStep_slow _ hs h
  intro α μ hα0 hα1 hμ δ₀ hδ₀ t
  have hb := (noisyIterate_bound (H := G.cutIf cut) γ ηtrue hrank hs hμ.le hα0 hα1
    hδ₀ (fun _ => 0) t).2
  rw [hσsq, ← EuclideanSpace.norm_toLp_sq, ← EuclideanSpace.norm_toLp_sq, ← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) (hb.trans (le_of_eq ?_)) 2
  simp

section

open Filter
open scoped Topology
variable {V : Type*} [Fintype V] [DecidableEq V] {H : Skeleton V}
  [DecidableEq (Σ R : V, H.Production R)]

/-- The damped gauge-fixed normal matrix dominates the damping `μ` times the identity as a quadratic
form. -/
theorem mul_dotProduct_le_normalMatrix (J : Matrix V (Σ R : V, H.Production R) ℝ) {μ : ℝ}
    (x : (Σ R : V, H.Production R) → ℝ) :
    μ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (Jᵀ * J + μ • 1 + H.gaugeProjector) *ᵥ x := by
  rw [dotProduct_normalMatrix_mulVec]
  have h1 := Matrix.GaussNewton.dotProduct_self_nonneg (J *ᵥ x)
  have h2 := Matrix.GaussNewton.dotProduct_self_nonneg (H.gaugeProjector *ᵥ x)
  linarith

section

variable {V : Type*} [Fintype V] [DecidableEq V] {H : Skeleton V}
  [DecidableEq (Σ R : V, H.Production R)]

/-- The damped gauge-fixed normal matrix is invertible at every positive damping. -/
theorem isUnit_det_normalMatrix_of_pos (J : Matrix V (Σ R : V, H.Production R) ℝ) {μ : ℝ}
    (hμ : 0 < μ) : IsUnit (Jᵀ * J + μ • 1 + H.gaugeProjector).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hMv⟩ := (Matrix.exists_mulVec_eq_zero_iff).2 h0
  have h := mul_dotProduct_le_normalMatrix (H := H) J (μ := μ) v
  rw [hMv, dotProduct_zero] at h
  have hv0 := Matrix.GaussNewton.dotProduct_self_nonneg v
  have hvv : v ⬝ᵥ v = 0 := le_antisymm (by nlinarith) hv0
  exact hv (dotProduct_self_eq_zero.1 hvv)

section

variable {V : Type*} [Fintype V] [DecidableEq V] {H : Skeleton V}
  [DecidableEq (Σ R : V, H.Production R)]

/-- The solve of the damped gauge-fixed normal equations solves them, at every positive damping. -/
theorem normalMatrix_mulVec_normalSolve (J : Matrix V (Σ R : V, H.Production R) ℝ) {μ : ℝ}
    (hμ : 0 < μ) (b : (Σ R : V, H.Production R) → ℝ) :
    (Jᵀ * J + μ • 1 + H.gaugeProjector) *ᵥ ((Jᵀ * J + μ • 1 + H.gaugeProjector)⁻¹ *ᵥ b) = b := by
  rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_det_normalMatrix_of_pos J hμ), one_mulVec]

section

variable {V : Type*} [Fintype V] [DecidableEq V] {H : Skeleton V}
  [DecidableEq (Σ R : V, H.Production R)]

/-- At positive damping `μ`, the solve `z` of the damped gauge-fixed normal equations at a
right-hand side `b` satisfies `μ·(z·z) ≤ b·z`. -/
theorem mul_dotProduct_normalSolve_le (J : Matrix V (Σ R : V, H.Production R) ℝ) {μ : ℝ}
    (hμ : 0 < μ) (b : (Σ R : V, H.Production R) → ℝ) :
    μ * (((Jᵀ * J + μ • 1 + H.gaugeProjector)⁻¹ *ᵥ b) ⬝ᵥ
        ((Jᵀ * J + μ • 1 + H.gaugeProjector)⁻¹ *ᵥ b)) ≤
      b ⬝ᵥ ((Jᵀ * J + μ • 1 + H.gaugeProjector)⁻¹ *ᵥ b) := by
  have h := mul_dotProduct_le_normalMatrix (H := H) J (μ := μ)
    ((Jᵀ * J + μ • 1 + H.gaugeProjector)⁻¹ *ᵥ b)
  rw [normalMatrix_mulVec_normalSolve J hμ] at h
  exact h.trans_eq (dotProduct_comm _ _)

section

variable {V : Type*} [Fintype V] [DecidableEq V] {H : Skeleton V}
  [DecidableEq (Σ R : V, H.Production R)]

/-- At positive damping `μ`, the solve `z` of the damped gauge-fixed normal equations at a
right-hand side `b` satisfies `μ·‖z‖ ≤ ‖b‖` in Euclidean lengths. -/
theorem mul_norm_normalSolve_le (J : Matrix V (Σ R : V, H.Production R) ℝ) {μ : ℝ}
    (hμ : 0 < μ) (b : (Σ R : V, H.Production R) → ℝ) :
    μ * ‖WithLp.toLp 2 ((Jᵀ * J + μ • 1 + H.gaugeProjector)⁻¹ *ᵥ b)‖ ≤ ‖WithLp.toLp 2 b‖ := by
  set z := (Jᵀ * J + μ • 1 + H.gaugeProjector)⁻¹ *ᵥ b
  have h1 := mul_dotProduct_normalSolve_le (H := H) J hμ b
  have h2 := EuclideanSpace.dotProduct_le_norm_toLp_mul b z
  have h3 := EuclideanSpace.norm_toLp_sq z
  have hz : 0 ≤ ‖WithLp.toLp 2 z‖ := norm_nonneg _
  have hb : 0 ≤ ‖WithLp.toLp 2 b‖ := norm_nonneg _
  rcases hz.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]
    exact hb
  · have : μ * ‖WithLp.toLp 2 z‖ * ‖WithLp.toLp 2 z‖ ≤ ‖WithLp.toLp 2 b‖ * ‖WithLp.toLp 2 z‖ := by
      nlinarith
    exact le_of_mul_le_mul_right this hpos

end

end

end

end

end

end Rates

end Skeleton

end PricedGrammars
