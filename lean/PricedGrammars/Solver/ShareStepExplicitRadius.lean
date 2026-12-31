/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.Solver.ResolveChange
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.ChargedRate
import PricedGrammars.ChargedOperator.ChargedSolveDynamics
import PricedGrammars.Classical.NonnegMatrix.AffineSupersolutionCertificate
import PricedGrammars.Pricing.ChargedSolveAnalytic
import PricedGrammars.Solver.TangentCalculus
import PricedGrammars.Solver.TangentSpectralMargin

/-!
# An explicit radius of share steps for the inflated predictor

Fix a productive skeleton, a positive charge `γ` and a share vector `m`, and let
`Γ̄ = Γ̄_{γ,m}` be the from-zero solve, `J` the tangent map at `Γ̄` and `k` the tangent
constant at `Γ̄` (`Skeleton.solverConst`). The tangent margin is
`θ = min_R k(R)/Γ̄(R)`. After a step of the shares `m → m'` the first-order predictor
`Γ̄ + dΓ̄` (`Skeleton.shareStepPredictor`) is inflated by a factor `1 + a`, `a > 0`, and
offered to the one-epoch check `Φ_{γ,m'}(x) ≤ x`. This module gives an explicit size of share
step for which the check passes: every step changing each share by at most the fraction `r` of
its old value, with `64 (1 + a) r² ≤ a θ²`.

## Main results

* `ShareStepExplicitRadius.isSupersolution_inflated_shareStepPredictor_of_radius` — on a productive
  skeleton, at a positive charge and a share vector `m`, for `a > 0` and every
  production function `m'` with `|m'_p − m_p| ≤ r·m_p` on every production and
  `64 (1 + a) r² ≤ a θ²`, the inflated predictor `(1 + a)·(Γ̄ + dΓ̄)` is a supersolution of
  `Φ_{γ,m'}`; and the floor modulus `υ_min` of `Γ̄` is at most `θ`.
* `ShareStepExplicitRadius.chargedFloorModulus_le_iInf_tangentConst_div` — at a positive charge,
  positive unnormalised shares and any nonnegative reference state `x`, the floor modulus
  `min_R Φ_{γ,m}(0)(R)/x(R)` is at most `min_R k_x(R)/x(R)`, with `k_x` the tangent constant at
  `x`.
* `ShareStepExplicitRadius.iInf_solverConst_div_eq_one_sub` — on a productive skeleton with a rule,
  at a positive charge and positive unnormalised shares, `0 < θ ≤ 1` and `θ = 1 − ‖J‖` in the
  operator norm weighted by `Γ̄` (`solvedChargeOpNorm`).
* `ShareStepExplicitRadius.abs_shareStepDifferential_le` — if every share changes by at most the
  fraction `r` of itself, the first-order change of the solved charges is at most `(r/θ)·Γ̄` in
  absolute value, for any `θ > 0` with `θ·Γ̄ ≤ k`; on a productive skeleton, at a positive charge
  and positive unnormalised shares.
* `ShareStepExplicitRadius.tangent_sum_le_inflated` — the same bound, one rule at a time, as an
  inequality between finite sums over the productions of that rule.
* `ShareStepExplicitRadius.inflated_margin_scalar` and
  `ShareStepExplicitRadius.eight_mul_le_of_radius` — the real inequality behind the constant `64`.

## Modeling decisions

* The tangent margin is written out as the real infimum
  `⨅ R, G.solverConst γ m R / G.chargedLfp γ m R`; on an empty rule type it is `0`.
* The step is relative and per production: `|m'_p − m_p| ≤ r·m_p`. The new production function
  `m'` is not assumed normalised; positivity of `m'` follows from the radius condition, which
  forces `8 r ≤ θ ≤ 1`.
* "Passes the one-epoch check" is `Skeleton.IsSupersolution γ m'`, which also asks for a
  nonnegative state.
* The charge `γ` is held fixed; only the shares move. Only the positivity part of the share
  vector hypothesis on `m` is used.

## Scope

* The radius reads `θ`, which is computed from the solution `Γ̄` at the old shares: it is an a
  posteriori radius, not one in terms of the charge and the skeleton alone.
* No lower bound on the true radius is proved.
* The inflation is by `a > 0`: the radius is of order `θ·√(a/(1 + a))`, which vanishes with `a`, and
  nothing is claimed at `a = 0`.
* A joint step of the charge and the shares is not treated.
-/

@[expose] public section

noncomputable section

namespace PricedGrammars

namespace ShareStepExplicitRadius

open Skeleton
open scoped Matrix

/-- The radius condition `64 (1 + a) r² ≤ a θ²` forces `8 r ≤ θ`, for `a > 0`, `r ≥ 0` and `θ ≥ 0`.
-/
theorem eight_mul_le_of_radius {a r θ : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (hθ : 0 ≤ θ)
    (hrad : 64 * (1 + a) * r ^ 2 ≤ a * θ ^ 2) : 8 * r ≤ θ := by
  have ha1 : 0 < 1 + a := by linarith
  have h8sq : (8 * r) ^ 2 ≤ θ ^ 2 := by
    have : 64 * r ^ 2 * (1 + a) ≤ θ ^ 2 * (1 + a) := by nlinarith [sq_nonneg θ]
    nlinarith [le_of_mul_le_mul_right this ha1]
  exact (pow_le_pow_iff_left₀ (by positivity) hθ two_ne_zero).1 h8sq

/-- **The scalar margin of the inflated predictor.** With `a > 0`, `r ≥ 0`, `|t| ≤ r`, `|β| ≤ r/θ`,
`|x₁| ≤ r·(r/θ)`, `|x₂| ≤ r·κ`, `θ ≤ κ`, `0 < θ ≤ 1` and `64 (1 + a) r² ≤ a θ²`, the cubic
`(1 + a)(1 + β − t)(1 + t)²` dominates `(1 + a)(1 + t) + (1 + a)(β + x₁) − a(κ + x₂)`. -/
theorem inflated_margin_scalar {a r θ t β κ x₁ x₂ : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (hθ : 0 < θ)
    (hθ1 : θ ≤ 1) (hrad : 64 * (1 + a) * r ^ 2 ≤ a * θ ^ 2) (ht : |t| ≤ r) (hκ : θ ≤ κ)
    (hβ : |β| ≤ r / θ) (hx₁ : |x₁| ≤ r * (r / θ)) (hx₂ : |x₂| ≤ r * κ) :
    (1 + a) * (1 + t) + (1 + a) * (β + x₁) - a * (κ + x₂) ≤
      (1 + a) * (1 + β - t) * (1 + t) ^ 2 := by
  have ha1 : 0 < 1 + a := by linarith
  have h8 : 8 * r ≤ θ := eight_mul_le_of_radius ha hr hθ.le hrad
  have hr8 : r ≤ 1 / 8 := by linarith
  obtain ⟨ht1, ht2⟩ := abs_le.1 ht
  have hrθ : r ≤ r / θ := (le_div_iff₀ hθ).2 (by nlinarith)
  have hq : 64 * ((1 + a) * (r * (r / θ))) ≤ a * θ := by
    have he : (1 + a) * (r * (r / θ)) * θ = (1 + a) * r ^ 2 := by field_simp
    have : 64 * ((1 + a) * (r * (r / θ))) * θ ≤ a * θ * θ := by nlinarith
    exact le_of_mul_le_mul_right this hθ
  -- the four error terms
  have e1 : t ^ 2 * (1 + t) ≤ r * (r / θ) * (9 / 8) := by
    have : t ^ 2 ≤ r ^ 2 := by nlinarith
    have h1 : t ^ 2 * (1 + t) ≤ r ^ 2 * (9 / 8) := by nlinarith [sq_nonneg t]
    have h2 : r ^ 2 ≤ r * (r / θ) := by nlinarith
    nlinarith
  have e2 : -(β * t * (2 + t)) ≤ r / θ * r * (17 / 8) := by
    have h : |β * t * (2 + t)| ≤ r / θ * r * (17 / 8) := by
      rw [abs_mul, abs_mul]
      have h2t : |2 + t| ≤ 17 / 8 := abs_le.2 ⟨by linarith, by linarith⟩
      gcongr
    linarith [neg_abs_le (β * t * (2 + t))]
  have e3 : x₁ ≤ r * (r / θ) := (le_abs_self _).trans hx₁
  have e4 : -x₂ ≤ r * κ := (neg_le_abs _).trans hx₂
  have hκ0 : 0 < κ := hθ.trans_le hκ
  have key : (1 + a) * (1 + β - t) * (1 + t) ^ 2 -
      ((1 + a) * (1 + t) + (1 + a) * (β + x₁) - a * (κ + x₂)) =
      -(1 + a) * (t ^ 2 * (1 + t)) + a * κ + (1 + a) * (β * t * (2 + t)) + a * x₂ -
        (1 + a) * x₁ := by ring
  have f1 := mul_le_mul_of_nonneg_left e1 ha1.le
  have f2 := mul_le_mul_of_nonneg_left e2 ha1.le
  have f3 := mul_le_mul_of_nonneg_left e3 ha1.le
  have f4 := mul_le_mul_of_nonneg_left e4 ha.le
  have f5 : a * (r * κ) ≤ a * κ / 8 := by nlinarith [mul_pos ha hκ0]
  have f6 : a * θ ≤ a * κ := by nlinarith
  nlinarith

/-- A step `|m'_p − m_p| ≤ r·m_p` on every unnormalised share moves the sum `Σ_p m_p / u_p`, with
every `u_p` positive, by at most `r` times that sum. -/
theorem abs_sum_sub_div_le {ι : Type*} [Fintype ι] {m m' u : ι → ℝ} {r : ℝ}
    (hu : ∀ p, 0 < u p) (hstep : ∀ p, |m' p - m p| ≤ r * m p) :
    |∑ p, (m' p - m p) / u p| ≤ r * ∑ p, m p / u p := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [abs_div, abs_of_pos (hu p), mul_div_assoc']
  exact div_le_div_of_nonneg_right (hstep p) (hu p).le

/-- **The inflated tangent bound, one rule at a time.** Read `u_p` as the production charges of the
productions of one rule at a fixed point `x` of the charged operator with unnormalised shares `m`
(`n / Σ_p m_p/u_p = x`), `δ_p` as the production charge change of a state increment with
`|δ_p| ≤ (r/θ)·u_p`, and `m'` as a step of the unnormalised shares of relative size at most `r`.
When the tangent constant `(x²/n)·Σ_p m_p γ_p/u_p²` is at least `θ·x` and `64 (1 + a) r² ≤ a θ²`,
the tangent affine bound at the new unnormalised shares, evaluated at the production charges
`c_p = (1 + a)(u_p + δ_p) − a γ_p`, is at most `(1 + a)(x + D)` with
`D = Σ_p −(x²/(n u_p))·(m'_p − m_p) + (x²/n)·Σ_p m_p δ_p/u_p²`. Here `n`, `x`, `a`, every `u_p` and
every `m_p` are positive, `γ_p ≥ 0`, `r ≥ 0` and `0 < θ ≤ 1`. -/
theorem tangent_sum_le_inflated {ι : Type*} [Fintype ι] {m m' u γ δ c : ι → ℝ}
    {n x a r θ D : ℝ} (hn : 0 < n) (hx : 0 < x) (hu : ∀ p, 0 < u p) (hγ : ∀ p, 0 ≤ γ p)
    (hm : ∀ p, 0 < m p) (hstep : ∀ p, |m' p - m p| ≤ r * m p)
    (hδ : ∀ p, |δ p| ≤ r / θ * u p) (hfix : n / ∑ p, m p * (u p)⁻¹ = x)
    (hk : θ * x ≤ x ^ 2 / n * ∑ p, m p * γ p / u p ^ 2)
    (hc : ∀ p, c p = (1 + a) * (u p + δ p) - a * γ p)
    (hD : D = ∑ p, -(x ^ 2 / (n * u p)) * (m' p - m p) +
      x ^ 2 / n * ∑ p, m p * δ p / u p ^ 2)
    (ha : 0 < a) (hr : 0 ≤ r) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hrad : 64 * (1 + a) * r ^ 2 ≤ a * θ ^ 2) :
    (n / ∑ p, m' p * (u p)⁻¹) ^ 2 / n * ∑ p, m' p * c p / u p ^ 2 ≤ (1 + a) * (x + D) := by
  simp_rw [← div_eq_mul_inv] at hfix ⊢
  set S1 := ∑ p, m p / u p with hS1def
  set A := ∑ p, (m' p - m p) / u p with hAdef
  set B := ∑ p, m p * δ p / u p ^ 2 with hBdef
  set K := ∑ p, m p * γ p / u p ^ 2 with hKdef
  set X1 := ∑ p, (m' p - m p) * δ p / u p ^ 2 with hX1def
  set X2 := ∑ p, (m' p - m p) * γ p / u p ^ 2 with hX2def
  have hu0 : ∀ p, u p ≠ 0 := fun p => (hu p).ne'
  -- the sums
  have hS' : ∑ p, m' p / u p = S1 + A := by
    rw [hS1def, hAdef, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  have hT : ∑ p, m' p * c p / u p ^ 2 = (1 + a) * (S1 + A) + (1 + a) * (B + X1) - a * (K + X2) := by
    have hpt : ∀ p, m' p * c p / u p ^ 2 = (1 + a) * (m p / u p) + (1 + a) * ((m' p - m p) / u p)
        + (1 + a) * (m p * δ p / u p ^ 2) + (1 + a) * ((m' p - m p) * δ p / u p ^ 2)
        - a * (m p * γ p / u p ^ 2) - a * ((m' p - m p) * γ p / u p ^ 2) := fun p => by
      rw [hc p]; field_simp [hu0 p]; ring
    rw [Finset.sum_congr rfl fun p _ => hpt p]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  have hb : ∑ p, -(x ^ 2 / (n * u p)) * (m' p - m p) = -(x ^ 2 / n * A) := by
    rw [hAdef, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun p _ => by field_simp [hu0 p]
  -- the bounds
  have hS1pos : 0 < S1 := by
    have h0 : 0 ≤ S1 := Finset.sum_nonneg fun p _ => div_nonneg (hm p).le (hu p).le
    rcases h0.eq_or_lt with h | h
    · rw [← h, div_zero] at hfix; linarith
    · exact h
  have hS1 : S1 = n / x := by
    rw [← hfix]; field_simp
  have hA : |A| ≤ r * S1 := abs_sum_sub_div_le hu hstep
  have hB : |B| ≤ r / θ * S1 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [abs_div, abs_mul, abs_of_pos (hm p), abs_of_pos (pow_pos (hu p) 2)]
    rw [div_le_iff₀ (pow_pos (hu p) 2)]
    have := mul_le_mul_of_nonneg_left (hδ p) (hm p).le
    have he : r / θ * (m p / u p) * u p ^ 2 = m p * (r / θ * u p) := by field_simp [hu0 p]
    linarith
  have hX1 : |X1| ≤ r * (r / θ) * S1 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [abs_div, abs_mul, abs_of_pos (pow_pos (hu p) 2)]
    rw [div_le_iff₀ (pow_pos (hu p) 2)]
    have := mul_le_mul (hstep p) (hδ p) (abs_nonneg _) (mul_nonneg hr (hm p).le)
    have he : r * (r / θ) * (m p / u p) * u p ^ 2 = r * m p * (r / θ * u p) := by
      field_simp [hu0 p]
    linarith
  have hX2 : |X2| ≤ r * K := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [abs_div, abs_mul, abs_of_nonneg (hγ p), abs_of_pos (pow_pos (hu p) 2), mul_div_assoc',
      ← mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hstep p) (hγ p)) (by positivity)
  -- normalise by `S1`
  set t := A / S1 with htdef
  set β := B / S1 with hβdef
  set κ := K / S1 with hκdef
  set x₁ := X1 / S1 with hx₁def
  set x₂ := X2 / S1 with hx₂def
  have hS1ne : S1 ≠ 0 := hS1pos.ne'
  have ht : |t| ≤ r := by
    rw [htdef, abs_div, abs_of_pos hS1pos, div_le_iff₀ hS1pos]; exact hA
  have hβ : |β| ≤ r / θ := by
    rw [hβdef, abs_div, abs_of_pos hS1pos, div_le_iff₀ hS1pos]; exact hB
  have hx₁ : |x₁| ≤ r * (r / θ) := by
    rw [hx₁def, abs_div, abs_of_pos hS1pos, div_le_iff₀ hS1pos]; exact hX1
  have hx₂ : |x₂| ≤ r * κ := by
    rw [hx₂def, abs_div, abs_of_pos hS1pos, hκdef, mul_div_assoc', div_le_div_iff_of_pos_right
      hS1pos]
    exact hX2
  have hκ : θ ≤ κ := by
    rw [hκdef, le_div_iff₀ hS1pos, hS1]
    have h1 : θ * x * (n / x ^ 2) ≤ x ^ 2 / n * K * (n / x ^ 2) :=
      mul_le_mul_of_nonneg_right hk (by positivity)
    have e1 : θ * x * (n / x ^ 2) = θ * (n / x) := by field_simp
    have e2 : x ^ 2 / n * K * (n / x ^ 2) = K := by field_simp
    linarith
  have hmain := inflated_margin_scalar ha hr hθ hθ1 hrad ht hκ hβ hx₁ hx₂
  have h1t : 0 < 1 + t := by
    linarith [(abs_le.1 ht).1, eight_mul_le_of_radius ha hr hθ.le hrad]
  -- rewrite the goal in the normalised quantities
  have eA : A = S1 * t := by rw [htdef]; field_simp
  have eB : B = S1 * β := by rw [hβdef]; field_simp
  have eK : K = S1 * κ := by rw [hκdef]; field_simp
  have eX1 : X1 = S1 * x₁ := by rw [hx₁def]; field_simp
  have eX2 : X2 = S1 * x₂ := by rw [hx₂def]; field_simp
  rw [hS', hT, hD, hb, eA, eB, eK, eX1, eX2, hS1]
  have hL : (n / (n / x + n / x * t)) ^ 2 / n * ((1 + a) * (n / x + n / x * t) +
      (1 + a) * (n / x * β + n / x * x₁) - a * (n / x * κ + n / x * x₂)) =
      x * (((1 + a) * (1 + t) + (1 + a) * (β + x₁) - a * (κ + x₂)) / (1 + t) ^ 2) := by
    field_simp
  have hR : (1 + a) * (x + (-(x ^ 2 / n * (n / x * t)) + x ^ 2 / n * (n / x * β))) =
      x * ((1 + a) * (1 + β - t)) := by
    field_simp
    ring
  rw [hL, hR]
  refine mul_le_mul_of_nonneg_left ?_ hx.le
  rw [div_le_iff₀ (by positivity)]
  exact hmain

/-- **The floor modulus is at most the tangent margin.** At a positive charge, positive
unnormalised shares and a nonnegative reference state `x`, `min_R Φ_{γ,m}(0)(R)/x(R)` is at most
`min_R Φ^lin_x(0)(R)/x(R)`, because `Φ_{γ,m}(0)` lies below the tangent constant at `x`. -/
theorem chargedFloorModulus_le_iInf_tangentConst_div {V : Type*} [Fintype V]
    {G : Skeleton V} {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {x : V → ℝ} (hx : ∀ S, 0 ≤ x S) :
    G.chargedFloorModulus γ m x ≤ ⨅ R, G.tangentConst γ m x R / x R := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [chargedFloorModulus_eq, Real.iInf_of_isEmpty]
  refine le_ciInf fun R => (ChargedRate.chargedFloorModulus_le_div γ m x R).trans ?_
  refine div_le_div_of_nonneg_right ?_ (hx R)
  have h := chargedPhiAtShares_le_tangentAffine hγ hm hx (z := 0) (fun _ => le_refl 0) R
  rwa [tangentAffine_eq, Matrix.mulVec_zero, add_zero] at h

/-- **The tangent margin is one minus the weighted norm of the solver Jacobian.** On a productive
skeleton with a rule, at a positive charge and positive unnormalised shares, with `Γ̄` the from-zero
solve, `J` the tangent map and `k` the tangent constant there: `θ = min_R k(R)/Γ̄(R)` lies in
`(0, 1]` and is `1 − max_R Σ_S J(R,S)·Γ̄(S)/Γ̄(R)`, because `Γ̄ = k + JΓ̄`. -/
theorem iInf_solverConst_div_eq_one_sub {V : Type*} [Fintype V] [Nonempty V]
    {G : Skeleton V} (hG : G.Productive) {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) :
    0 < (⨅ R, G.solverConst γ m R / G.chargedLfp γ m R) ∧
      (⨅ R, G.solverConst γ m R / G.chargedLfp γ m R) ≤ 1 ∧
      (⨅ R, G.solverConst γ m R / G.chargedLfp γ m R) =
        1 - solvedChargeOpNorm (G.chargedLfp γ m) (G.solverJacobian γ m) := by
  set Γ := G.chargedLfp γ m
  have hfix : G.IsNonnegFixedPoint γ m Γ := ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hG
  have hΓpos : ∀ R, 0 < Γ R := UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm hfix
  have hΓ0 : ∀ R, 0 ≤ Γ R := fun R => (hΓpos R).le
  have hk : ∀ R, 0 < G.solverConst γ m R := fun R => tangentConst_pos hγ hm hΓ0
  have hJ0 : ∀ R S, 0 ≤ G.solverJacobian γ m R S := fun R S =>
    ChargedSolveAnalytic.tangentMap_nonneg (fun T q => (hm T q).le) Γ R S
  have hsum : ∀ R, ∑ S, |G.solverJacobian γ m R S| * Γ S = Γ R - G.solverConst γ m R := fun R => by
    have h := congrFun (tangentAffine_self γ m Γ) R
    rw [hfix.2 R] at h
    have h' : G.solverConst γ m R + ∑ S, G.solverJacobian γ m R S * Γ S = Γ R := h
    rw [Finset.sum_congr rfl fun S _ => by rw [abs_of_nonneg (hJ0 R S)]]
    linarith
  set θ := ⨅ R, G.solverConst γ m R / Γ R
  have hθle : ∀ R, θ ≤ G.solverConst γ m R / Γ R := fun R =>
    ciInf_le (Set.finite_range _).bddBelow R
  obtain ⟨R₀, hR₀⟩ := exists_eq_ciInf_of_finite (f := fun R => G.solverConst γ m R / Γ R)
  have hle : ∀ R, G.solverConst γ m R ≤ Γ R := fun R => by
    have := hsum R
    have h0 : 0 ≤ ∑ S, |G.solverJacobian γ m R S| * Γ S :=
      Finset.sum_nonneg fun S _ => mul_nonneg (abs_nonneg _) (hΓ0 S)
    linarith
  have hpos : 0 < θ := by
    change 0 < ⨅ R, G.solverConst γ m R / Γ R
    rw [← hR₀]
    exact div_pos (hk R₀) (hΓpos R₀)
  have hone : θ ≤ 1 := (hθle R₀).trans ((div_le_one (hΓpos R₀)).2 (hle R₀))
  refine ⟨hpos, hone, ?_⟩
  have habs : ∀ R, |∑ S, |G.solverJacobian γ m R S| * Γ S| = Γ R - G.solverConst γ m R := by
    intro R
    rw [hsum R, abs_of_nonneg (sub_nonneg.2 (hle R))]
  have h1 : solvedChargeOpNorm Γ (G.solverJacobian γ m) ≤ 1 - θ := by
    rw [solvedChargeOpNorm_eq, Matrix.weightedSupNorm_le_iff hΓpos (by linarith)]
    intro R
    rw [habs R]
    have := (le_div_iff₀ (hΓpos R)).1 (hθle R)
    linarith
  have h2 : 1 - θ ≤ solvedChargeOpNorm Γ (G.solverJacobian γ m) := by
    have h := (Matrix.weightedSupNorm_le_iff (W := Γ)
      (v := fun R => ∑ S, |G.solverJacobian γ m R S| * Γ S) hΓpos
      (Matrix.weightedSupNorm_nonneg _ _)).1 le_rfl R₀
    rw [habs R₀] at h
    have h0 : θ * Γ R₀ = G.solverConst γ m R₀ := by
      change (⨅ R, G.solverConst γ m R / Γ R) * Γ R₀ = _
      rw [← hR₀]
      exact div_mul_cancel₀ _ (hΓpos R₀).ne'
    rw [solvedChargeOpNorm_eq]
    exact le_of_mul_le_mul_right (by linarith) (hΓpos R₀)
  linarith

/-- **The share differential at a fixed point** is, at the rule `R`, the sum
`Σ_p −(Γ(R)²/(n_R·γ_Γ(p)))·Δ_p`. -/
private theorem shareDifferential_eq_sum_of_isNonnegFixedPoint {V : Type*} [Fintype V]
    {G : Skeleton V} {γ m : G.ProdFun} {Γ : V → ℝ} (hfix : G.IsNonnegFixedPoint γ m Γ)
    (Δ : G.ProdFun) (R : V) :
    G.shareDifferential γ m Γ Δ R =
      ∑ p, -(Γ R ^ 2 / (G.n R * G.prodCharge γ Γ p)) * Δ R p := by
  rw [shareDifferential_apply]
  exact Finset.sum_congr rfl fun p _ => by rw [sharePartial_of_isNonnegFixedPoint _ hfix]

/-- **The first-order change of the solved charges under a relative share step.** On a productive
skeleton, at a positive charge `γ` and positive unnormalised shares `m`, let `Γ̄` be the from-zero
solve, `k` the tangent constant at `Γ̄`, and `θ > 0` with `θ·Γ̄ ≤ k` at every rule. If
`|m'_p − m_p| ≤ r·m_p` on every production, then `|dΓ̄| ≤ (r/θ)·Γ̄` at every rule. -/
theorem abs_shareStepDifferential_le {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}
    (hG : G.Productive) {γ m m' : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {r θ : ℝ}
    (hstep : ∀ R (p : G.Production R), |m' R p - m R p| ≤ r * m R p) (hθpos : 0 < θ)
    (hθW : ∀ R, θ * G.chargedLfp γ m R ≤ G.solverConst γ m R) (R : V) :
    |G.shareStepDifferential γ m m' R| ≤ r / θ * G.chargedLfp γ m R := by
  set Γ := G.chargedLfp γ m with hΓdef
  have hfix : G.IsNonnegFixedPoint γ m Γ :=
    ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hG
  have hΓpos : ∀ R, 0 < Γ R := UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm hfix
  have hΓ0 : ∀ R, 0 ≤ Γ R := fun R => (hΓpos R).le
  have hr : ∀ R : V, 0 ≤ r := fun R => by
    obtain ⟨p⟩ := G.nonempty R
    have h := (abs_nonneg _).trans (hstep R p)
    exact (mul_nonneg_iff_of_pos_right (hm R p)).1 h
  -- the source `b`, the change `d` and the tangent map `J`
  set J := G.tangentMap γ m Γ with hJdef
  set b := G.shareDifferential γ m Γ (fun R p => m' R p - m R p) with hbdef
  set d := G.shareStepDifferential γ m m' with hddef
  have hd_eq : d = (1 - J)⁻¹ *ᵥ b := rfl
  have hJnn : ∀ i j, 0 ≤ J i j :=
    ChargedSolveAnalytic.tangentMap_nonneg (fun R p => (hm R p).le) Γ
  have hρ := realRadius_tangentMap_lt_one_of_isSupersolution hγ hm hfix.isSupersolution
  have hu : ∀ R (p : G.Production R), 0 < G.prodCharge γ Γ p := fun R p =>
    ChargedSolveDynamics.prodCharge_pos hγ hΓ0 p
  have hb_abs : ∀ R, |b R| ≤ r * Γ R := by
    intro R
    have hnR : (0 : ℝ) < G.n R := Nat.cast_pos.2 (Nat.pos_of_ne_zero (G.n_ne_zero R))
    have hbR : b R =
        ∑ p, -(Γ R ^ 2 / (G.n R * G.prodCharge γ Γ p)) * (m' R p - m R p) :=
      shareDifferential_eq_sum_of_isNonnegFixedPoint hfix _ R
    have e : ∑ p, -(Γ R ^ 2 / (G.n R * G.prodCharge γ Γ p)) * (m' R p - m R p) =
        -(Γ R ^ 2 / G.n R) * ∑ p, (m' R p - m R p) / G.prodCharge γ Γ p := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by field_simp [(hu R p).ne']
    have hS : ∑ p, m R p / G.prodCharge γ Γ p = G.n R / Γ R := by
      have h : (G.n R : ℝ) / ∑ p, m R p * (G.prodCharge γ Γ p)⁻¹ = Γ R := hfix.2 R
      simp_rw [← div_eq_mul_inv] at h
      have hS0 : ∑ p, m R p / G.prodCharge γ Γ p ≠ 0 := by
        intro h0; rw [h0, div_zero] at h; exact (hΓpos R).ne' h.symm
      rw [← h]; field_simp
    rw [hbR, e, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
    have hA := abs_sum_sub_div_le (hu R) (hstep R)
    rw [hS] at hA
    calc Γ R ^ 2 / G.n R * |∑ p, (m' R p - m R p) / G.prodCharge γ Γ p|
        ≤ Γ R ^ 2 / G.n R * (r * (G.n R / Γ R)) := mul_le_mul_of_nonneg_left hA (by positivity)
      _ = r * Γ R := by field_simp
  -- the affine certificate for `±b`
  have hz : ∀ v : V → ℝ, (∀ i, v i ≤ r * Γ i) →
      ∀ i, v i + (J *ᵥ (r / θ) • Γ) i ≤ ((r / θ) • Γ) i := by
    intro v hv i
    rw [Matrix.mulVec_smul, tangentMap_mulVec_eq_sub γ m Γ]
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [hfix.2 i]
    have hrk : r * Γ i ≤ r / θ * G.tangentConst γ m Γ i := by
      have := mul_le_mul_of_nonneg_left (hθW i) (div_nonneg (hr i) hθpos.le)
      rwa [← mul_assoc, div_mul_cancel₀ _ hθpos.ne'] at this
    nlinarith [hv i]
  have h1 := Matrix.inv_one_sub_mulVec_le_of_affine_le hJnn hρ
    (hz b fun i => (le_abs_self _).trans (hb_abs i)) R
  have h2 := Matrix.inv_one_sub_mulVec_le_of_affine_le hJnn hρ
    (hz (-b) fun i => (neg_le_abs _).trans (hb_abs i)) R
  rw [Matrix.mulVec_neg, ← hd_eq] at h2
  rw [← hd_eq] at h1
  simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at h1 h2
  exact abs_le.2 ⟨by linarith, h1⟩

/-- **An explicit radius of share steps for the inflated predictor.** On a productive skeleton,
at a positive charge `γ` and a share vector `m`, let `Γ̄ = Γ̄_{γ,m}`, let
`θ = min_R k(R)/Γ̄(R)` be the tangent margin (`k` the tangent constant at `Γ̄`), and let `a > 0`.
For every production function `m'` whose change on every production is at most the fraction
`r` of the old share, `|m'_p − m_p| ≤ r·m_p`, with `64 (1 + a) r² ≤ a θ²`, the inflated
first-order predictor `(1 + a)·(Γ̄ + dΓ̄)` is a supersolution of `Φ_{γ,m'}`; and the floor
modulus `υ_min` of `Γ̄` is at most `θ`. The route is concavity of `Φ_{γ,m'}` in the state, with
the tangent taken at `Γ̄`, and the bound `|dΓ̄| ≤ (r/θ)·Γ̄` from an affine supersolution
certificate for `(1 − J)⁻¹`. -/
theorem isSupersolution_inflated_shareStepPredictor_of_radius {V : Type*} [Fintype V]
    [DecidableEq V] {G : Skeleton V} (hG : G.Productive)
    {γ m m' : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) {a r : ℝ}
    (ha : 0 < a) (hstep : ∀ R (p : G.Production R), |m' R p - m R p| ≤ r * m R p)
    (hrad : 64 * (1 + a) * r ^ 2 ≤
      a * (⨅ R, G.solverConst γ m R / G.chargedLfp γ m R) ^ 2) :
    G.IsSupersolution γ m' (fun R => (1 + a) * G.shareStepPredictor γ m m' R) ∧
      G.chargedFloorModulus γ m (G.chargedLfp γ m) ≤
        ⨅ R, G.solverConst γ m R / G.chargedLfp γ m R := by
  set Γ := G.chargedLfp γ m with hΓdef
  have hfix : G.IsNonnegFixedPoint γ m Γ :=
    ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm.1 hG
  have hΓpos : ∀ R, 0 < Γ R := UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm.1 hfix
  have hΓ0 : ∀ R, 0 ≤ Γ R := fun R => (hΓpos R).le
  refine ⟨?_, chargedFloorModulus_le_iInf_tangentConst_div hγ hm.1 hΓ0⟩
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨fun R => hV.elim R, fun R => hV.elim R⟩
  set θ := ⨅ R, G.solverConst γ m R / Γ R with hθdef
  -- the tangent margin
  have hkpos : ∀ R, 0 < G.solverConst γ m R := fun R => tangentConst_pos hγ hm.1 hΓ0
  have hkle : ∀ R, G.solverConst γ m R ≤ Γ R := fun R =>
    (tangentConst_le_chargedPhiAtShares hm.1 hΓ0 R).trans (hfix.2 R).le
  have hθle : ∀ R, θ ≤ G.solverConst γ m R / Γ R := fun R =>
    ciInf_le (Set.finite_range _).bddBelow R
  obtain ⟨R0, hR0⟩ := exists_eq_ciInf_of_finite (f := fun R => G.solverConst γ m R / Γ R)
  have hθpos : 0 < θ := by rw [hθdef, ← hR0]; exact div_pos (hkpos R0) (hΓpos R0)
  have hθ1 : θ ≤ 1 := (hθle R0).trans ((div_le_one (hΓpos R0)).2 (hkle R0))
  have hθW : ∀ R, θ * Γ R ≤ G.solverConst γ m R := fun R => (le_div_iff₀ (hΓpos R)).1 (hθle R)
  -- the step size
  have hn0 : ∀ R, 0 < G.n R := fun R => Nat.pos_of_ne_zero (G.n_ne_zero R)
  have hr : 0 ≤ r := by
    obtain ⟨p⟩ : Nonempty (G.Production R0) := Fintype.card_pos_iff.1 (hn0 R0)
    have h := (abs_nonneg _).trans (hstep R0 p)
    exact (mul_nonneg_iff_of_pos_right (hm.1 R0 p)).1 h
  have h8 := eight_mul_le_of_radius ha hr hθpos.le hrad
  have hm' : G.IsUnnormalizedShares m' := fun R p => by
    have := (abs_le.1 (hstep R p)).1
    nlinarith [hm.1 R p]
  have hrθ : r / θ ≤ 1 := (div_le_one hθpos).2 (by linarith)
  have hrθ0 : 0 ≤ r / θ := div_nonneg hr hθpos.le
  -- the source `b`, the change `d` and the tangent map `J`
  set J := G.tangentMap γ m Γ with hJdef
  set b := G.shareDifferential γ m Γ (fun R p => m' R p - m R p) with hbdef
  set d := G.shareStepDifferential γ m m' with hddef
  have hd_eq : d = (1 - J)⁻¹ *ᵥ b := rfl
  have hu : ∀ R (p : G.Production R), 0 < G.prodCharge γ Γ p := fun R p =>
    ChargedSolveDynamics.prodCharge_pos hγ hΓ0 p
  have hbR : ∀ R, b R =
      ∑ p, -(Γ R ^ 2 / (G.n R * G.prodCharge γ Γ p)) * (m' R p - m R p) :=
    shareDifferential_eq_sum_of_isNonnegFixedPoint hfix _
  have hd_abs : ∀ R, |d R| ≤ r / θ * Γ R :=
    abs_shareStepDifferential_le hG hγ hm.1 hstep hθpos hθW
  -- `d = b + J d`
  have hdb : ∀ R, d R = b R + (J *ᵥ d) R := by
    have hunit : IsUnit (1 - J) := ChargedSolveAnalytic.isUnit_one_sub_tangentMap hγ hm.1 hfix
    have h1 : (1 - J) *ᵥ d = b := by
      rw [hd_eq, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hunit), Matrix.one_mulVec]
    intro R
    have := congrFun h1 R
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply] at this
    linarith
  -- the production charge changes `δ`
  set δ : ∀ R, G.Production R → ℝ := fun R p => ∑ S, (G.mult R p S : ℝ) * d S with hδdef
  have hJd : ∀ R, (J *ᵥ d) R =
      Γ R ^ 2 / G.n R * ∑ p, m R p * δ R p / G.prodCharge γ Γ p ^ 2 := by
    intro R
    have h := congrFun (G.tangentAffine_eq γ m Γ d) R
    rw [Pi.add_apply, tangentAffine_apply, tangentConst_apply, hfix.2 R] at h
    have hsplit : ∑ p, m R p * G.prodCharge γ d p / G.prodCharge γ Γ p ^ 2 =
        ∑ p, m R p * γ R p / G.prodCharge γ Γ p ^ 2 +
          ∑ p, m R p * δ R p / G.prodCharge γ Γ p ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [prodCharge, hδdef]
      ring
    rw [hsplit, mul_add] at h
    linarith
  have hδ_abs : ∀ R (p : G.Production R), |δ R p| ≤ r / θ * G.prodCharge γ Γ p := by
    intro R p
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∑ S, |(G.mult R p S : ℝ) * d S| ≤ r / θ * ∑ S, (G.mult R p S : ℝ) * Γ S := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun S _ => ?_
      rw [abs_mul, Nat.abs_cast]
      have := mul_le_mul_of_nonneg_left (hd_abs S) (Nat.cast_nonneg (G.mult R p S))
      linarith
    have h2 : r / θ * ∑ S, (G.mult R p S : ℝ) * Γ S ≤ r / θ * G.prodCharge γ Γ p := by
      refine mul_le_mul_of_nonneg_left ?_ hrθ0
      simp only [prodCharge]
      linarith [hγ R p]
    exact h1.trans h2
  -- the inflated predictor
  have hy : ∀ R, (1 + a) * G.shareStepPredictor γ m m' R = (1 + a) * (Γ R + d R) := fun R => rfl
  have hy0 : ∀ R, 0 ≤ (1 + a) * G.shareStepPredictor γ m m' R := by
    intro R
    rw [hy]
    have := (abs_le.1 (hd_abs R)).1
    have : r / θ * Γ R ≤ Γ R := by nlinarith [hΓpos R]
    exact mul_nonneg (by linarith) (by linarith)
  refine ⟨hy0, fun R => ?_⟩
  have hnR : (0 : ℝ) < G.n R := Nat.cast_pos.2 (hn0 R)
  refine (chargedPhiAtShares_le_tangentAffine hγ hm' hΓ0 hy0 R).trans ?_
  rw [tangentAffine_apply, chargedPhiAtShares]
  beta_reduce
  rw [hy]
  refine tangent_sum_le_inflated hnR (hΓpos R) (hu R) (fun p => (hγ R p).le) (hm.1 R)
    (hstep R) (hδ_abs R) (hfix.2 R) ?_ (fun p => ?_) ?_ ha hr hθpos hθ1 hrad
  · have := hθW R
    rwa [show G.solverConst γ m R = G.tangentConst γ m Γ R from rfl, tangentConst_apply,
      hfix.2 R] at this
  · simp only [prodCharge, hδdef]
    have e : ∑ S, (G.mult R p S : ℝ) * ((1 + a) * G.shareStepPredictor γ m m' S) =
        (1 + a) * (∑ S, (G.mult R p S : ℝ) * Γ S + ∑ S, (G.mult R p S : ℝ) * d S) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun S _ => by rw [hy]; ring
    rw [e]
    ring
  · rw [hdb R, hbR R, hJd R]

end ShareStepExplicitRadius

end PricedGrammars
