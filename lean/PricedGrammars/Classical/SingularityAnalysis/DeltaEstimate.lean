/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import PricedGrammars.Classical.SingularityAnalysis.DeltaTransfer
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import PricedGrammars.Classical.ContourIntegral.DeltaDeform

/-!
# The Δ-domain estimates: the ray pieces of the Hankel contour, and the transfer for `α < 1`

`PricedGrammars.Classical.SingularityAnalysis.DeltaTransfer` proves the `O`-transfer on the
**slit disc** using a keyhole centred at the origin, and shows why that contour cannot give the
transfer on a fixed **Δ-domain**: its gap angle must be `≍ 1/n`, while a Δ-domain of half-angle `φ`
contains the contour only for `n < 1/φ`. The classical remedy is to move the rays' origin from `0`
to the singularity `1`, which is exactly the contour `Complex.deltaHankelPath R ε φ'` of
`PricedGrammars.Classical.ContourIntegral.DeltaContour`.

This file supplies the analytic estimates on the four pieces of that contour, the transfer
conditional on the deformation identity of the coefficient circle onto it, and — with that identity
supplied by `Complex.contourIntegral_circle_eq_deltaHankel` — the Flajolet–Odlyzko `O`-transfer on a
Δ-domain at a **fixed** half-angle `φ`, for exponents `0 ≤ α < 1`.

## Main definitions

* `Real.dampRate` — the exponential damping rate along a ray leaving `1`.
* `Complex.deltaShell` — the part of a Δ-domain at distance `≥ 1 - ε` from the origin; the whole
  Δ-contour lies in it, and for `ε < 1` the coefficient integrand of an `f` holomorphic on the
  Δ-domain is holomorphic on it.
* `Complex.deltaPiecesConstGamma`, `Complex.deltaTransferConstGamma` — the explicit constants.

## Main results

* `Real.integral_rpow_neg_mul_exp_le` — the incomplete Γ-estimate
  `∫₀^T t^(-α) e^(-k t) dt ≤ Γ(1-α) / k^(1-α)`, for `α < 1`, `k > 0`, `T ≥ 0`.
* `Complex.exp_dampRate_le_norm_circleMap_one`, `Complex.inv_pow_norm_circleMap_one_le` — the
  damping along a ray leaving `1` at an angle of positive cosine, uniform for `0 ≤ t ≤ T`.
* `Complex.norm_contourIntegral_segment_ray_le_of_lt_one` — the ray-piece bound, for `α < 1`,
  `C ≥ 0`, `n > 0`, under the growth bound on a set containing the ray piece.
* `Complex.norm_contourIntegral_smallCircle_coeff_le` — the small circle about the singularity, for
  `0 < ε < 1`, `0 < φ' < π/2` and `C ≥ 0`, under the growth bound on a set containing the arc.
* `Complex.contourIntegral_deltaHankelPath_coeffIntegrand` — the four-piece unwinding of the
  coefficient integral, for `f` holomorphic on the Δ-domain, with continuity used only on the shell.
* `Complex.norm_pieces_deltaHankelPath_le_of_lt_one` — the four pieces together, `≤ K n^(α-1)`, for
  `0 ≤ α < 1`, `n ≥ 2`, `0 < φ < φ' < π/2` and `1 + 1/n < R < R₂`, under the growth bound on
  `deltaDomain R₂ φ`.
* `Complex.norm_seriesCoeff_le_of_deltaDeform` — the Δ-domain transfer at fixed `φ`, with the
  deformation of `|z| = r` onto the Δ-contour taken as the hypothesis `hdeform`.
* `Complex.norm_seriesCoeff_le_of_deltaDomain_of_lt_one` — **the Δ-domain transfer at fixed `φ`**:
  `f` holomorphic on `deltaDomain R₂ φ` with `‖f z‖ ≤ C ‖1 - z‖^(-α)` there, `0 ≤ α < 1`,
  `0 < φ < φ' < π/2`, `1 + 1/n < R < R₂`, `n ≥ 3`, a complete target space; then
  `‖[z^n] f‖ ≤ deltaTransferConstGamma C α φ' R · n^(α-1)`.
* `Real.inv_pow_one_sub_one_div_le_four` — `(1 − 1/n)^(-n) ≤ 4` for `n ≥ 2`, the constant `4`
  in place of `8`; that `4` is attained is not stated.
* `Complex.le_abs_arg_iff_re_le` — the order form of `Complex.cos_arg`.

## Modeling decisions

* **The domain.** `Complex.deltaDomain R₂ φ` (from
  `PricedGrammars.Classical.ContourIntegral.DeltaContour`) is the disc of radius `R₂` with
  a notch of half-angle `φ` removed at `1`; the singularity is normalised to `z = 1`, the classical
  reduction by rescaling.
* **The growth hypothesis** is `‖f z‖ ≤ C ‖1 - z‖ ^ (-α)` on the whole domain, with `α` real and
  `Real.rpow` carrying the power; this is the `O`-form of the classical hypothesis.
* **The coefficient** is `seriesCoeff f 0 n`, the `n`-th power-series coefficient at the origin,
  and the integrand is `Complex.coeffIntegrand f n = f z / z^(n+1)`; the target is any complex
  Banach space `E` (`CompleteSpace E` where the Cauchy formula is used).
* **The contour.** The small circle about `1` has radius `1/n`, and the notch edges leave `1` at
  angle `φ'` with `φ < φ' < π/2`; `φ'` and `R` are free parameters of the conclusion, which is what
  makes the constant explicit.
* **The shell.** The coefficient integrand has a pole at the origin, an interior point of every
  Δ-domain, so the unwinding is stated on `Complex.deltaShell`, which contains the contour and
  misses the origin; the identity is the same, only the domain of the continuity hypothesis moves.
* **Junk values at `α = 1`.** Both sides of the incomplete Γ-estimate evaluate to `0` at `α = 1`
  (`Real.Gamma 0 = 0`, `(0 : ℝ) ^ (-1 : ℝ) = 0`), so the failure there is recorded as
  non-integrability, not as a false inequality.

## Scope

* **Only `0 ≤ α < 1`.** The Γ-estimate needs `1 - α > 0`; the exponents `α ≥ 1` are covered by
  `PricedGrammars.Classical.SingularityAnalysis.DeltaTransferGeneral`, not here.
* **Only an `O`-bound.** No asymptotic equivalence, no lower bound, and no `o`-transfer is stated;
  the bound is one-sided and its constant is explicit but not optimal.
* **Index range.** The explicit-constant transfer holds for `n ≥ 3` with `1 + 1/n < R`. The form
  with some constant at every `n ≥ 1` is `Complex.exists_norm_seriesCoeff_le_of_deltaDomain` of
  `PricedGrammars.Classical.SingularityAnalysis.DeltaTransferGeneral`, not here.
* **One singularity.** The domain has a single notch at `1`; several dominant singularities on the
  circle of convergence are not treated.

## Implementation notes

### Why a ray leaving `1` is different

On the ray `z = 1 + t e^{iφ'}` with `cos φ' > 0`:

* the distance to the singularity is **exactly** `t`, so the growth hypothesis reads
  `‖f z‖ ≤ C t^(-α)` with the *integration variable* in it — on a ray leaving the origin the
  distance is bounded below only by `ρ sin δ`, a constant;
* the modulus satisfies `‖z‖² = 1 + 2 t cos φ' + t² ≥ 1`, so `‖z‖^(-n)` is genuinely damped:
  `Complex.exp_dampRate_le_norm_circleMap_one` gives `‖z‖ ≥ exp (k t)` with an explicit
  `k = dampRate (cos φ') T > 0`, uniformly for `t ≤ T`.

The product is `C t^(-α) e^(-k n t)`, whose incomplete Γ-integral is at most
`Γ(1-α) / (k n)^(1-α) = O(n^(α-1))`; that estimate is `Real.integral_rpow_neg_mul_exp_le`.

### The exponent `α = 1`

At `α = 1` the integrand `t^(-1) e^(-kt)` is **not** integrable at `0` (the `example` after
`Real.integral_rpow_neg_mul_exp_le`), while both sides of the claimed bound evaluate to `0` under
mathlib's junk conventions, so the inequality would be true and empty. The refutation is therefore
placed at the integrability, not at the inequality.

## References

* P. Flajolet and A. Odlyzko, *Singularity analysis of generating functions*, SIAM J. Discrete
  Math. 3 (1990), Theorem 1 and §3.
* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Chapter VI.3.

## Tags

singularity analysis, Delta-domain, Hankel contour, incomplete Gamma integral
-/

@[expose] public section

open Filter Topology Set Metric MeasureTheory

noncomputable section

namespace Real

/-! ## Two elementary bounds on `exp` -/

/-- `exp y ≤ 1 / (1 - y)` for `y < 1`, the reciprocal companion of `1 + y ≤ exp y`. -/
theorem exp_le_one_div_one_sub {y : ℝ} (hy : y < 1) : Real.exp y ≤ 1 / (1 - y) := by
  have h1 : (0 : ℝ) < 1 - y := by linarith
  have h2 : -y + 1 ≤ Real.exp (-y) := Real.add_one_le_exp (-y)
  rw [Real.exp_neg] at h2
  rw [le_div_iff₀ h1]
  have h3 : (1 - y) * Real.exp y ≤ (Real.exp y)⁻¹ * Real.exp y :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos y).le
  rw [inv_mul_cancel₀ (Real.exp_ne_zero y)] at h3
  linarith

/-- **The damping rate along a ray leaving `1`.**  On the ray `1 + t e^{iθ}` with
`cos θ = c > 0`, cut off at `t ≤ T`, the modulus grows at least like `exp (dampRate c T · t)`.
The rate degrades as `T` grows because the bound is uniform on `[0, T]`. -/
def dampRate (c T : ℝ) : ℝ := c / (1 + 2 * T * c)

/-- The damping rate is positive for `c > 0` and `T ≥ 0`. -/
theorem dampRate_pos {c T : ℝ} (hc : 0 < c) (hT : 0 ≤ T) : 0 < dampRate c T := by
  have : (0 : ℝ) < 1 + 2 * T * c := by positivity
  exact div_pos hc this

/-! ## The constant-`4` form of the `(1 - 1/n)^(-n)` bound -/

/-- `e ^ (4/3) ≤ 4`. -/
theorem exp_four_thirds_le_four : Real.exp (4 / 3) ≤ 4 := by
  have he := Real.exp_one_lt_d9
  have hpos : (0 : ℝ) < Real.exp (4 / 3) := Real.exp_pos _
  have hcube : Real.exp (4 / 3) ^ 3 = Real.exp 1 ^ 4 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    norm_num
  have he0 : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hsq : Real.exp 1 ^ 2 ≤ 7.4 := by nlinarith [he, he0]
  have h4 : Real.exp 1 ^ 4 ≤ 64 := by
    have hrw : Real.exp 1 ^ 4 = (Real.exp 1 ^ 2) ^ 2 := by ring
    rw [hrw]
    nlinarith [hsq, sq_nonneg (Real.exp 1)]
  by_contra hcon
  push Not at hcon
  have hcube4 : (4 : ℝ) ^ 3 < Real.exp (4 / 3) ^ 3 := by
    exact pow_lt_pow_left₀ hcon (by norm_num) (by norm_num)
  rw [hcube] at hcube4
  nlinarith [hcube4, h4]

/-- **The constant `4`.**  `(1 - 1/n) ^ (-n) ≤ 4` for `n ≥ 2`, improving the constant `8` of
`Real.inv_pow_one_sub_one_div_le_eight`.  That `4` is attained at `n = 2` is not stated. -/
theorem inv_pow_one_sub_one_div_le_four {n : ℕ} (hn : 2 ≤ n) :
    ((1 - 1 / (n : ℝ)) ^ n)⁻¹ ≤ 4 := by
  rcases Nat.lt_or_ge n 4 with hlt | hge
  · interval_cases n <;> norm_num
  · have hm : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge
    have hm0 : (0 : ℝ) < (n : ℝ) := by linarith
    have h1 : (0 : ℝ) < 1 - 1 / (n : ℝ) := by
      rw [sub_pos, div_lt_one hm0]; linarith
    have hn1 : (n : ℝ) - 1 ≠ 0 := by intro h; linarith [h]
    have h3 : (1 - 1 / (n : ℝ))⁻¹ = 1 + 1 / ((n : ℝ) - 1) := by
      rw [inv_eq_iff_eq_inv]
      field_simp
      rw [sub_add_cancel, div_self (by linarith : (n : ℝ) ≠ 0)]
    have h2 : (1 - 1 / (n : ℝ))⁻¹ ≤ Real.exp (1 / ((n : ℝ) - 1)) := by
      rw [h3]
      have h := Real.add_one_le_exp (1 / ((n : ℝ) - 1))
      linarith
    rw [← inv_pow]
    calc ((1 - 1 / (n : ℝ))⁻¹) ^ n
        ≤ Real.exp (1 / ((n : ℝ) - 1)) ^ n := pow_le_pow_left₀ (by positivity) h2 n
      _ = Real.exp ((n : ℝ) / ((n : ℝ) - 1)) := by
          rw [← Real.exp_nat_mul]; congr 1; field_simp
      _ ≤ Real.exp (4 / 3) := by
          refine Real.exp_le_exp.2 ?_
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]
          linarith
      _ ≤ 4 := exp_four_thirds_le_four

/-! ## The incomplete Γ-estimate -/

/-- The integrand `t ^ (-α) · e^(-k t)` is interval-integrable up to the singular endpoint `0`
as soon as `α < 1`.  This is the hypothesis the `α = 1` case destroys. -/
theorem intervalIntegrable_rpow_neg_mul_exp {α k T : ℝ} (hα1 : α < 1) :
    IntervalIntegrable (fun t : ℝ => t ^ (-α) * Real.exp (-(k * t))) volume 0 T :=
  (intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_continuousOn (by fun_prop)

/-- The integrand is nonnegative on the positive axis. -/
theorem rpow_neg_mul_exp_nonneg {t : ℝ} (ht : 0 ≤ t) (α k : ℝ) :
    0 ≤ t ^ (-α) * Real.exp (-(k * t)) :=
  mul_nonneg (Real.rpow_nonneg ht _) (Real.exp_pos _).le

/-- The whole Γ-integral dominates every initial segment of it: `∫₀^S u^(-α) e^(-u) du ≤ Γ(1-α)` for
`α < 1` and `S ≥ 0`. -/
theorem integral_rpow_neg_mul_exp_le_Gamma {α S : ℝ} (hα1 : α < 1) (hS : 0 ≤ S) :
    (∫ u in (0:ℝ)..S, u ^ (-α) * Real.exp (-u)) ≤ Real.Gamma (1 - α) := by
  have hs : (0 : ℝ) < 1 - α := by linarith
  have hconv : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ ((1 - α) - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent hs
  have hfun : (fun x : ℝ => Real.exp (-x) * x ^ ((1 - α) - 1))
      = fun x : ℝ => x ^ (-α) * Real.exp (-x) := by
    funext x; rw [mul_comm]; ring_nf
  rw [hfun] at hconv
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] fun x : ℝ => x ^ (-α) * Real.exp (-x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact rpow_neg_mul_exp_nonneg (le_of_lt hx) α 1 |>.trans_eq (by rw [one_mul])
  have hsub : Ioc (0:ℝ) S ≤ᵐ[volume] Ioi (0:ℝ) :=
    Filter.Eventually.of_forall (fun x hx => hx.1)
  have hmono := setIntegral_mono_set hconv hnn hsub
  rw [intervalIntegral.integral_of_le hS]
  refine hmono.trans (le_of_eq ?_)
  rw [Real.Gamma_eq_integral hs, ← hfun]

/-- **The incomplete Γ-estimate.** For `α < 1`, `k > 0` and `T ≥ 0`,
`∫₀^T t^(-α) e^(-k t) dt ≤ Γ(1-α) / k^(1-α)`. The exponent `α = 1` is out of scope: the integrand is
then not integrable at `0` (the `example` below), and the right-hand side degenerates to `0` because
`Real.Gamma 0 = 0`. -/
theorem integral_rpow_neg_mul_exp_le {α k T : ℝ} (hα1 : α < 1) (hk : 0 < k)
    (hT : 0 ≤ T) :
    (∫ t in (0:ℝ)..T, t ^ (-α) * Real.exp (-(k * t)))
      ≤ Real.Gamma (1 - α) / k ^ (1 - α) := by
  have hkT : (0 : ℝ) ≤ k * T := by positivity
  have hsub : (∫ t in (0:ℝ)..T, (k * t) ^ (-α) * Real.exp (-(k * t)))
      = k⁻¹ • ∫ u in (k * 0)..(k * T), u ^ (-α) * Real.exp (-u) :=
    intervalIntegral.integral_comp_mul_left (fun u : ℝ => u ^ (-α) * Real.exp (-u))
      (ne_of_gt hk)
  have hpt : ∀ t ∈ Set.uIcc (0:ℝ) T,
      (k * t) ^ (-α) * Real.exp (-(k * t))
        = k ^ (-α) * (t ^ (-α) * Real.exp (-(k * t))) := by
    intro t ht
    rw [Set.uIcc_of_le hT] at ht
    rw [Real.mul_rpow hk.le ht.1]
    ring
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_const_mul,
    mul_zero] at hsub
  have hkα : (0 : ℝ) < k ^ (-α) := Real.rpow_pos_of_pos hk _
  have hval : (∫ t in (0:ℝ)..T, t ^ (-α) * Real.exp (-(k * t)))
      = k ^ α * (k⁻¹ * ∫ u in (0:ℝ)..(k * T), u ^ (-α) * Real.exp (-u)) := by
    have hc := congrArg (fun z : ℝ => k ^ α * z) hsub
    simp only [smul_eq_mul] at hc
    rw [Real.rpow_neg hk.le, ← mul_assoc,
      mul_inv_cancel₀ (ne_of_gt (Real.rpow_pos_of_pos hk α)), one_mul] at hc
    exact hc
  rw [hval]
  have hbound := integral_rpow_neg_mul_exp_le_Gamma hα1 hkT
  have hnn : (0 : ℝ) ≤ k ^ α * k⁻¹ := by positivity
  have hstep : k ^ α * (k⁻¹ * ∫ u in (0:ℝ)..(k * T), u ^ (-α) * Real.exp (-u))
      ≤ k ^ α * (k⁻¹ * Real.Gamma (1 - α)) := by
    have : (0 : ℝ) ≤ k ^ α * k⁻¹ := hnn
    nlinarith [hbound, Real.rpow_pos_of_pos hk α, inv_pos.2 hk]
  refine hstep.trans (le_of_eq ?_)
  have h1 : k ^ (-1 : ℝ) = k⁻¹ := by rw [Real.rpow_neg hk.le, Real.rpow_one]
  have h2 : k ^ α * k ^ (-1 : ℝ) = k ^ (α - 1) := by rw [← Real.rpow_add hk]; ring_nf
  rw [div_eq_mul_inv, ← Real.rpow_neg hk.le, show -(1 - α) = α - 1 by ring, ← h1,
    ← mul_assoc, h2]
  ring

/-- **The refutation.**  At `α = 1` the integrand `t^(-1) e^(-t)` is not interval-integrable
across the singular endpoint `0`, so the incomplete Γ-estimate has no content there: the
hypothesis `α < 1` of `Real.integral_rpow_neg_mul_exp_le` is load-bearing at the level of the
integral existing at all. -/
example :
    ¬ IntervalIntegrable (fun t : ℝ => t ^ (-(1 : ℝ)) * Real.exp (-t)) volume 0 1 := by
  intro h
  have hmul : IntervalIntegrable
      (fun t : ℝ => t ^ (-(1 : ℝ)) * Real.exp (-t) * Real.exp t) volume 0 1 :=
    h.mul_continuousOn (by fun_prop)
  have hfun : (fun t : ℝ => t ^ (-(1 : ℝ)) * Real.exp (-t) * Real.exp t)
      = fun t : ℝ => t⁻¹ := by
    funext t
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one,
      show (-(1 : ℝ)) = ((-1 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    simp
  rw [hfun, intervalIntegrable_inv_iff] at hmul
  rcases hmul with h1 | h2
  · norm_num at h1
  · exact h2 (by rw [Set.uIcc_of_le zero_le_one]; exact ⟨le_rfl, zero_le_one⟩)

/-! ## The arithmetic of the four pieces

These four are purely real inequalities — the arithmetic that puts each contour piece's bound
into the `n ^ (α - 1)` scale — so they live in the `Real` namespace; the stem names the piece
whose arithmetic each one is. -/

/-- `(1 - 1/n)^(-(n+1)) ≤ 16` for `n ≥ 2`. -/
theorem inv_pow_succ_one_sub_one_div_le {n : ℕ} (hn : 2 ≤ n) :
    ((1 - 1 / (n : ℝ)) ^ (n + 1))⁻¹ ≤ 16 := by
  have hm : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hr : (0 : ℝ) < 1 - 1 / (n : ℝ) := by
    rw [sub_pos, div_lt_one hm0]; linarith
  have hrh : (1 : ℝ) / 2 ≤ 1 - 1 / (n : ℝ) := by
    have h : 1 / (n : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hm0 (by norm_num)]; linarith
    linarith
  have h8 : ((1 - 1 / (n : ℝ)) ^ n)⁻¹ ≤ 8 := Real.inv_pow_one_sub_one_div_le_eight hn
  have h2 : (1 - 1 / (n : ℝ))⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hr (by norm_num)]
    linarith
  have hpos : (0 : ℝ) < ((1 - 1 / (n : ℝ)) ^ n)⁻¹ := by positivity
  rw [pow_succ, mul_inv]
  nlinarith [h8, h2, hpos, inv_pos.2 hr]

/-- The ray bound, in the `n ^ (α - 1)` scale. Here `k > 0` and `n ≥ 1`. -/
theorem ray_bound_le {C α k : ℝ} {n : ℕ} (hk : 0 < k) (hn : 1 ≤ n) :
    C * (Real.Gamma (1 - α) / (k * (n : ℝ)) ^ (1 - α))
      ≤ C * (Real.Gamma (1 - α) / k ^ (1 - α)) * (n : ℝ) ^ (α - 1) := by
  have hm1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hkα : (0 : ℝ) < k ^ (1 - α) := Real.rpow_pos_of_pos hk _
  have hnα : (0 : ℝ) < (n : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos hm0 _
  have hmul : (k * (n : ℝ)) ^ (1 - α) = k ^ (1 - α) * (n : ℝ) ^ (1 - α) :=
    Real.mul_rpow hk.le hm0.le
  have hinv : ((n : ℝ) ^ (1 - α))⁻¹ = (n : ℝ) ^ (α - 1) := by
    rw [← Real.rpow_neg hm0.le, show -(1 - α) = α - 1 by ring]
  rw [hmul]
  refine le_of_eq ?_
  field_simp
  rw [← hinv]
  field_simp

/-- The small-circle bound, in the `n ^ (α - 1)` scale, at `ε = 1/n`. Here `C ≥ 0` and `n ≥ 2`. -/
theorem smallCircle_bound_le {C α : ℝ} {n : ℕ} (hC : 0 ≤ C) (hn : 2 ≤ n) :
    C * (1 / (n : ℝ)) ^ (-α) / (1 - 1 / (n : ℝ)) ^ (n + 1) * (2 * Real.pi * (1 / (n : ℝ)))
      ≤ 32 * Real.pi * C * (n : ℝ) ^ (α - 1) := by
  have hπ := Real.pi_pos
  have hm : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hr : (0 : ℝ) < 1 - 1 / (n : ℝ) := by
    rw [sub_pos, div_lt_one hm0]; linarith
  have hrn : (0 : ℝ) < (1 - 1 / (n : ℝ)) ^ (n + 1) := by positivity
  have h16 : ((1 - 1 / (n : ℝ)) ^ (n + 1))⁻¹ ≤ 16 := inv_pow_succ_one_sub_one_div_le hn
  have hpow : (1 / (n : ℝ)) ^ (-α) = (n : ℝ) ^ α := Real.one_div_rpow_neg_eq_rpow hm0
  have hα0 : (0 : ℝ) ≤ (n : ℝ) ^ α := Real.rpow_nonneg hm0.le α
  have he : C * (1 / (n : ℝ)) ^ (-α) / (1 - 1 / (n : ℝ)) ^ (n + 1)
        * (2 * Real.pi * (1 / (n : ℝ)))
      = (2 * Real.pi * C * ((n : ℝ) ^ α / (n : ℝ))) * ((1 - 1 / (n : ℝ)) ^ (n + 1))⁻¹ := by
    rw [hpow]; field_simp
  rw [he, Real.rpow_div_self_eq_rpow_sub_one hm0]
  have hbase : (0 : ℝ) ≤ 2 * Real.pi * C * (n : ℝ) ^ (α - 1) := by
    have : (0 : ℝ) ≤ (n : ℝ) ^ (α - 1) := Real.rpow_nonneg hm0.le _
    positivity
  nlinarith [h16, hbase]

end Real

namespace Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-! ## The damping of `‖z‖ ^ (-n)` along a ray leaving `1` -/

/-- **The exponential lower bound on the modulus along a ray.**  If the ray leaves `1` at an
angle of positive cosine `c` and is cut off at `t ≤ T`, then
`exp (dampRate c T · t) ≤ ‖1 + t e^{iθ}‖`.  This is what turns `‖z‖ ^ (-n)` into a genuine
exponential damping, and it is the step that has no analogue on a ray leaving the origin. -/
theorem exp_dampRate_le_norm_circleMap_one {c T t θ : ℝ} (hc : 0 < c) (hcθ : Real.cos θ = c)
    (ht : 0 ≤ t) (htT : t ≤ T) :
    Real.exp (Real.dampRate c T * t) ≤ ‖circleMap 1 t θ‖ := by
  have hT : (0 : ℝ) ≤ T := le_trans ht htT
  have hk0 : 0 < Real.dampRate c T := Real.dampRate_pos hc hT
  have hden : (0 : ℝ) < 1 + 2 * T * c := by positivity
  have hkey : Real.dampRate c T * t * 2 < 1 := by
    rw [Real.dampRate, div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_one hden]
    nlinarith [hc, ht, htT]
  have hexp : Real.exp (Real.dampRate c T * t * 2) ≤ 1 / (1 - Real.dampRate c T * t * 2) :=
    Real.exp_le_one_div_one_sub hkey
  have hpos : (0 : ℝ) < 1 - Real.dampRate c T * t * 2 := by linarith
  have hprod : 1 / (1 - Real.dampRate c T * t * 2) ≤ 1 + 2 * t * c := by
    rw [div_le_iff₀ hpos]
    have h2 : Real.dampRate c T * (1 + 2 * t * c) ≤ c := by
      rw [Real.dampRate, div_mul_eq_mul_div, div_le_iff₀ hden]
      nlinarith [mul_le_mul_of_nonneg_left htT (mul_nonneg hc.le hc.le), hc, ht]
    nlinarith [h2, ht, hc]
  have hsq : Real.exp (Real.dampRate c T * t) ^ 2 ≤ ‖circleMap 1 t θ‖ ^ 2 := by
    rw [← Real.exp_nat_mul, norm_circleMap_one_sq, hcθ]
    calc Real.exp ((2 : ℕ) * (Real.dampRate c T * t))
        = Real.exp (Real.dampRate c T * t * 2) := by ring_nf
      _ ≤ 1 + 2 * t * c := le_trans hexp hprod
      _ ≤ 1 + 2 * t * c + t ^ 2 := by nlinarith [sq_nonneg t]
  have h1 : (0 : ℝ) ≤ Real.exp (Real.dampRate c T * t) := (Real.exp_pos _).le
  nlinarith [hsq, h1, norm_nonneg (circleMap 1 t θ)]

/-- **The damping lemma needs `cos φ' > 0`.**  On the ray leaving `1` in the direction `-1`
(that is, `θ = π`, where `cos θ = -1 < 0`) the modulus at `t = 1/2` is `1/2 < 1`: the ray goes
*into* the unit disc, `‖z‖^(-n)` grows instead of decaying, and no bound of the form
`exp (k n t) ≤ ‖z‖` with `k > 0` can hold. -/
theorem norm_circleMap_one_lt_one_of_cos_neg :
    ‖circleMap 1 (1 / 2 : ℝ) Real.pi‖ < 1 := by
  have h := Complex.norm_circleMap_one_sq (1 / 2 : ℝ) Real.pi
  rw [Real.cos_pi] at h
  norm_num at h
  nlinarith [norm_nonneg (circleMap 1 (1 / 2 : ℝ) Real.pi), h]

/-- The same witness, read against the damping lemma's conclusion: at `t = 1/2` and any
`k > 0` the inequality `exp (k t) ≤ ‖z‖` fails, because `exp` of a positive number exceeds
`1` while the modulus is below it. -/
example {k : ℝ} (hk : 0 < k) :
    ¬ Real.exp (k * (1 / 2 : ℝ)) ≤ ‖circleMap 1 (1 / 2 : ℝ) Real.pi‖ := by
  intro h
  have h1 : (1 : ℝ) < Real.exp (k * (1 / 2 : ℝ)) := by
    have hb := Real.add_one_le_exp (k * (1 / 2 : ℝ))
    nlinarith [hb, hk]
  linarith [norm_circleMap_one_lt_one_of_cos_neg]

/-- **The damping bound.** Along a ray leaving `1` at an angle of positive cosine `c`, for
`0 ≤ t ≤ T`, `‖z‖ ^ (-(n+1)) ≤ exp (-(dampRate c T · n · t))`: the modulus is at least `1`, so the
extra power costs nothing, and the remaining `n` powers are damped exponentially in `t`. -/
theorem inv_pow_norm_circleMap_one_le {c T t θ : ℝ} {n : ℕ} (hc : 0 < c)
    (hcθ : Real.cos θ = c) (ht : 0 ≤ t) (htT : t ≤ T) :
    (‖circleMap 1 t θ‖ ^ (n + 1))⁻¹ ≤ Real.exp (-(Real.dampRate c T * (n : ℝ) * t)) := by
  have hT : (0 : ℝ) ≤ T := le_trans ht htT
  have hk0 : 0 < Real.dampRate c T := Real.dampRate_pos hc hT
  have hone : (1 : ℝ) ≤ ‖circleMap 1 t θ‖ := by
    have h := norm_circleMap_one_sq t θ
    rw [hcθ] at h
    nlinarith [norm_nonneg (circleMap 1 t θ), h, ht, hc, sq_nonneg t]
  have hexp := exp_dampRate_le_norm_circleMap_one hc hcθ ht htT
  have hpow : Real.exp (Real.dampRate c T * (n : ℝ) * t) ≤ ‖circleMap 1 t θ‖ ^ (n + 1) := by
    calc Real.exp (Real.dampRate c T * (n : ℝ) * t)
        = Real.exp (Real.dampRate c T * t) ^ n := by
          rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ ‖circleMap 1 t θ‖ ^ n := by
          exact pow_le_pow_left₀ (Real.exp_pos _).le hexp n
      _ ≤ ‖circleMap 1 t θ‖ ^ (n + 1) := by
          rw [pow_succ]
          nlinarith [pow_nonneg (le_trans zero_le_one hone) n, hone,
            one_le_pow₀ hone (n := n)]
  rw [Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos _) hpow

/-! ## The order form of `Complex.cos_arg` -/

/-- **The `↔` companion of `Complex.le_abs_arg_of_re_le`.**  For `w ≠ 0` and `0 ≤ ψ ≤ π`,
the argument is at least `ψ` exactly when the real part is at most `‖w‖ cos ψ` — the cone
description of a sector and its `arg` description are the same thing.

`Complex.mem_deltaDomain_iff` in `PricedGrammars.Classical.ContourIntegral.DeltaContour`
is the Δ-domain instance of this equivalence. -/
theorem le_abs_arg_iff_re_le {w : ℂ} {ψ : ℝ} (hw : w ≠ 0) (hψ0 : 0 ≤ ψ)
    (hψπ : ψ ≤ Real.pi) : ψ ≤ |w.arg| ↔ w.re ≤ ‖w‖ * Real.cos ψ := by
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  refine ⟨fun h => ?_, le_abs_arg_of_re_le hw hψπ⟩
  have hcos : Real.cos |w.arg| ≤ Real.cos ψ :=
    Real.cos_le_cos_of_nonneg_of_le_pi hψ0 (Complex.abs_arg_le_pi w) h
  rw [Real.cos_abs, cos_arg hw, div_le_iff₀ hn] at hcos
  linarith

/-! ## The ray pieces of the Δ-contour -/

/-- The straight segment between two points of the same ray leaving `1` is the radial
parametrisation of that ray. -/
theorem lineMap_circleMap_one (ε T θ t : ℝ) :
    AffineMap.lineMap (circleMap 1 ε θ) (circleMap 1 T θ) t
      = circleMap 1 ((T - ε) * t + ε) θ := by
  rw [AffineMap.lineMap_apply_module']
  simp only [circleMap, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_mul]
  ring

/-- **The bound on a ray piece of the Δ-contour.**  Along the ray `1 + t e^{iθ}` the distance
to the singularity is exactly `t`, so the growth hypothesis gives `C t^(-α)`, while the
damping lemma gives `‖z‖^(-(n+1)) ≤ exp (-(k n t))` with `k = dampRate (cos θ) T`.  The
incomplete Γ-estimate then produces `O(n^(α-1))`, with an explicit constant.

This is the estimate that a keyhole centred at the *origin* cannot reproduce: there the distance to
the singularity along a radial segment is bounded below only by `ρ sin δ`, with no `t`-dependence to
integrate against. Here `α < 1`, `C ≥ 0`, `0 < ε ≤ T`, `n > 0`, the cosine `c` of `θ` is positive,
and `‖f z‖ ≤ C ‖1 - z‖ ^ (-α)` on a set containing the ray piece from `t = ε` to `t = T`. -/
theorem norm_contourIntegral_segment_ray_le_of_lt_one {f : ℂ → E} {S : Set ℂ}
    {C α c T ε θ : ℝ} {n : ℕ}
    (hα1 : α < 1) (hC : 0 ≤ C) (hc : 0 < c) (hcθ : Real.cos θ = c)
    (hε : 0 < ε) (hεT : ε ≤ T) (hn : 0 < n)
    (hmem : ∀ t ∈ Icc ε T, circleMap 1 t θ ∈ S)
    (hbd : ∀ z ∈ S, ‖f z‖ ≤ C * ‖1 - z‖ ^ (-α)) :
    ‖contourIntegral (Path.segment (circleMap 1 ε θ) (circleMap 1 T θ)) (coeffIntegrand f n)‖
      ≤ C * (Real.Gamma (1 - α) / (Real.dampRate c T * (n : ℝ)) ^ (1 - α)) := by
  have hT : (0 : ℝ) ≤ T := le_trans hε.le hεT
  have hk : 0 < Real.dampRate c T := Real.dampRate_pos hc hT
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hkn : 0 < Real.dampRate c T * (n : ℝ) := mul_pos hk hnR
  have hΓ : 0 ≤ Real.Gamma (1 - α) := Real.Gamma_nonneg_of_nonneg (by linarith)
  have hgoal0 : (0 : ℝ)
      ≤ C * (Real.Gamma (1 - α) / (Real.dampRate c T * (n : ℝ)) ^ (1 - α)) := by
    have : (0 : ℝ) < (Real.dampRate c T * (n : ℝ)) ^ (1 - α) := Real.rpow_pos_of_pos hkn _
    positivity
  -- the pointwise bound along the ray
  have hray : ∀ t ∈ Icc ε T, ‖coeffIntegrand f n (circleMap 1 t θ)‖
      ≤ C * (t ^ (-α) * Real.exp (-(Real.dampRate c T * (n : ℝ) * t))) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := lt_of_lt_of_le hε ht.1
    rw [norm_coeffIntegrand]
    have hdist : ‖1 - circleMap 1 t θ‖ = t := by
      rw [norm_sub_rev, norm_circleMap_one_sub, abs_of_pos ht0]
    have h1 : ‖f (circleMap 1 t θ)‖ ≤ C * t ^ (-α) := by
      have := hbd _ (hmem t ht)
      rwa [hdist] at this
    have h2 : (‖circleMap 1 t θ‖ ^ (n + 1))⁻¹
        ≤ Real.exp (-(Real.dampRate c T * (n : ℝ) * t)) :=
      inv_pow_norm_circleMap_one_le hc hcθ ht0.le ht.2
    have h3 : (0 : ℝ) ≤ ‖f (circleMap 1 t θ)‖ := norm_nonneg _
    rw [div_eq_mul_inv]
    calc ‖f (circleMap 1 t θ)‖ * (‖circleMap 1 t θ‖ ^ (n + 1))⁻¹
        ≤ (C * t ^ (-α)) * Real.exp (-(Real.dampRate c T * (n : ℝ) * t)) := by
          exact mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = C * (t ^ (-α) * Real.exp (-(Real.dampRate c T * (n : ℝ) * t))) := by ring
  rcases eq_or_lt_of_le hεT with rfl | hlt
  · rw [contourIntegral_segment]
    simp only [sub_self, zero_smul, intervalIntegral.integral_zero, norm_zero]
    exact hgoal0
  · have hd0 : (0 : ℝ) < T - ε := by linarith
    have hdiff : circleMap 1 T θ - circleMap 1 ε θ
        = ((T - ε : ℝ) : ℂ) * Complex.exp (θ * Complex.I) := by
      simp only [circleMap]
      push_cast
      ring
    have hnormd : ‖circleMap 1 T θ - circleMap 1 ε θ‖ = T - ε := by
      rw [hdiff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hd0]
    have hkey : ∀ s ∈ Ioc (0 : ℝ) 1,
        ‖(circleMap 1 T θ - circleMap 1 ε θ) •
            coeffIntegrand f n
              (AffineMap.lineMap (circleMap 1 ε θ) (circleMap 1 T θ) s)‖
          ≤ (T - ε) * (C * (((T - ε) * s + ε) ^ (-α) *
              Real.exp (-(Real.dampRate c T * (n : ℝ) * ((T - ε) * s + ε))))) := by
      intro s hs
      rw [norm_smul, hnormd, lineMap_circleMap_one]
      exact mul_le_mul_of_nonneg_left
        (hray _ ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩) hd0.le
    have hcont : ContinuousOn (fun s : ℝ => (T - ε) * (C * (((T - ε) * s + ε) ^ (-α) *
        Real.exp (-(Real.dampRate c T * (n : ℝ) * ((T - ε) * s + ε)))))) (Set.uIcc 0 1) := by
      refine continuousOn_const.mul (continuousOn_const.mul (ContinuousOn.mul ?_ (by fun_prop)))
      refine ContinuousOn.rpow_const (by fun_prop) fun s hs => ?_
      rw [Set.uIcc_of_le zero_le_one] at hs
      left
      have : 0 < (T - ε) * s + ε := by nlinarith [hs.1, hs.2]
      exact ne_of_gt this
    rw [contourIntegral_segment]
    refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Filter.Eventually.of_forall hkey) hcont.intervalIntegrable).trans ?_
    -- undo the affine substitution
    have hsubst : (∫ s in (0:ℝ)..1, (T - ε) * (C * (((T - ε) * s + ε) ^ (-α) *
          Real.exp (-(Real.dampRate c T * (n : ℝ) * ((T - ε) * s + ε))))))
        = C * ∫ t in ε..T, t ^ (-α) *
            Real.exp (-(Real.dampRate c T * (n : ℝ) * t)) := by
      have h := intervalIntegral.integral_comp_mul_add (a := (0:ℝ)) (b := (1:ℝ))
        (f := fun t : ℝ => t ^ (-α) * Real.exp (-(Real.dampRate c T * (n : ℝ) * t)))
        (ne_of_gt hd0) ε
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h]
      simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul]
      field_simp
    rw [hsubst]
    -- extend the integral down to 0 and apply the Γ-estimate
    have hint0 : IntervalIntegrable
        (fun t : ℝ => t ^ (-α) * Real.exp (-(Real.dampRate c T * (n : ℝ) * t))) volume 0 ε :=
      Real.intervalIntegrable_rpow_neg_mul_exp hα1
    have hintε : IntervalIntegrable
        (fun t : ℝ => t ^ (-α) * Real.exp (-(Real.dampRate c T * (n : ℝ) * t))) volume ε T :=
      (Real.intervalIntegrable_rpow_neg_mul_exp hα1).symm.trans
        (Real.intervalIntegrable_rpow_neg_mul_exp hα1)
    have hadd := intervalIntegral.integral_add_adjacent_intervals hint0 hintε
    have hnn0 : (0 : ℝ) ≤ ∫ t in (0:ℝ)..ε,
        t ^ (-α) * Real.exp (-(Real.dampRate c T * (n : ℝ) * t)) := by
      refine intervalIntegral.integral_nonneg hε.le fun t ht => ?_
      exact Real.rpow_neg_mul_exp_nonneg ht.1 α _
    have hle : (∫ t in ε..T, t ^ (-α) * Real.exp (-(Real.dampRate c T * (n : ℝ) * t)))
        ≤ ∫ t in (0:ℝ)..T, t ^ (-α) * Real.exp (-(Real.dampRate c T * (n : ℝ) * t)) := by
      linarith [hadd, hnn0]
    have hΓbound := Real.integral_rpow_neg_mul_exp_le (T := T) hα1 hkn hT
    exact mul_le_mul_of_nonneg_left (le_trans hle hΓbound) hC

/-! ## The small circle about the singularity -/

/-- **The bound on the small circle.** On `|z - 1| = ε` the distance to the singularity is exactly
`ε` and the modulus is at least `1 - ε`, so the piece contributes `C ε^(1-α) · (1-ε)^(-(n+1)) · 2π`.
Here `C ≥ 0`, `0 < ε < 1`, `0 < φ' < π/2`, and `‖f z‖ ≤ C ‖1 - z‖ ^ (-α)` on a set containing the
arc of angles from `φ'` to `2π - φ'`. -/
theorem norm_contourIntegral_smallCircle_coeff_le {f : ℂ → E} {S : Set ℂ} {C α ε φ' : ℝ}
    {n : ℕ}
    (hC : 0 ≤ C) (hε : 0 < ε) (hε1 : ε < 1) (hφ'0 : 0 < φ')
    (hφ'2 : φ' < Real.pi / 2)
    (hmem : ∀ θ ∈ Icc φ' (2 * Real.pi - φ'), circleMap 1 ε θ ∈ S)
    (hbd : ∀ z ∈ S, ‖f z‖ ≤ C * ‖1 - z‖ ^ (-α)) :
    ‖contourIntegral (Path.arc 1 ε φ' (2 * Real.pi - φ')) (coeffIntegrand f n)‖
      ≤ C * ε ^ (-α) / (1 - ε) ^ (n + 1) * (2 * Real.pi * ε) := by
  have hπ := Real.pi_gt_three
  have hle : φ' ≤ 2 * Real.pi - φ' := by linarith
  have hone : (0 : ℝ) < 1 - ε := by linarith
  have hM : (0 : ℝ) ≤ C * ε ^ (-α) / (1 - ε) ^ (n + 1) := by positivity
  refine (norm_contourIntegral_arc_le_of_angle (M := C * ε ^ (-α) / (1 - ε) ^ (n + 1))
    hle fun θ hθ => ?_).trans ?_
  · rw [norm_coeffIntegrand]
    have hdist : ‖1 - circleMap 1 ε θ‖ = ε := by
      rw [norm_sub_rev, norm_circleMap_one_sub, abs_of_pos hε]
    have h1 : ‖f (circleMap 1 ε θ)‖ ≤ C * ε ^ (-α) := by
      have := hbd _ (hmem θ hθ)
      rwa [hdist] at this
    have h2 : 1 - ε ≤ ‖circleMap 1 ε θ‖ := by
      have h := norm_sub_norm_le (1 : ℂ) (1 - circleMap 1 ε θ)
      rw [hdist] at h
      simpa using h
    have h3 : (1 - ε) ^ (n + 1) ≤ ‖circleMap 1 ε θ‖ ^ (n + 1) :=
      pow_le_pow_left₀ hone.le h2 _
    have hz0 : (0 : ℝ) < ‖circleMap 1 ε θ‖ := lt_of_lt_of_le hone h2
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact mul_le_mul h1 h3 (by positivity) (by positivity)
  · rw [abs_of_pos hε]
    have : (2 * Real.pi - φ' - φ') * ε ≤ 2 * Real.pi * ε := by nlinarith [hφ'0, hε]
    exact mul_le_mul_of_nonneg_left this hM

/-! ## Membership of the Δ-contour's pieces -/

/-- A point at distance `t` from `1` on a notch edge ray, `cos θ = cos φ'`, lies in
`deltaDomain R₂ φ`, for `0 < t ≤ deltaRadius R φ'`, `1 < R < R₂` and `0 < φ < φ' < π/2`. -/
theorem circleMap_one_ray_mem_deltaDomain {R₂ R φ φ' θ t : ℝ} (hR : 1 < R) (hRR₂ : R < R₂)
    (hφ0 : 0 < φ) (hφφ' : φ < φ') (hφ'2 : φ' < Real.pi / 2)
    (hcθ : Real.cos θ = Real.cos φ') (ht : 0 < t) (htT : t ≤ deltaRadius R φ') :
    circleMap 1 t θ ∈ deltaDomain R₂ φ :=
  circleMap_one_mem_deltaDomain hφ0 hφφ' hφ'2 ht (le_of_eq hcθ)
    (lt_of_le_of_lt (norm_circleMap_ray_le hR (hφ0.trans hφφ') hφ'2 ht.le htT hcθ) hRR₂)

/-- A point of the circle of radius `ε` about the singularity, at an angle from `φ'` to `2π - φ'`,
lies in `deltaDomain R₂ φ`, for `ε > 0`, `1 + ε < R < R₂` and `0 < φ < φ' < π/2`. -/
theorem circleMap_one_small_mem_deltaDomain {R₂ R φ φ' ε θ : ℝ} (hRR₂ : R < R₂)
    (hφ0 : 0 < φ) (hφφ' : φ < φ') (hφ'2 : φ' < Real.pi / 2) (hε : 0 < ε)
    (hε1 : 1 + ε < R) (h1 : φ' ≤ θ) (h2 : θ ≤ 2 * Real.pi - φ') :
    circleMap 1 ε θ ∈ deltaDomain R₂ φ := by
  have hφ'0 : 0 < φ' := hφ0.trans hφφ'
  refine circleMap_one_mem_deltaDomain hφ0 hφφ' hφ'2 hε
    (Real.cos_le_cos_of_le_of_le_two_pi_sub hφ'0.le h1 h2) ?_
  exact lt_of_le_of_lt (norm_circleMap_one_le hε.le) (by linarith)

/-! ## The four pieces of the Δ-contour, together -/

/-- The explicit constant of the four-piece Δ-contour bound. -/
def deltaPiecesConstGamma (C α φ' R : ℝ) : ℝ :=
  C * (2 * Real.pi * (R - 1) ^ (-α - 1)
    + 2 * (Real.Gamma (1 - α) / Real.dampRate (Real.cos φ') (deltaRadius R φ') ^ (1 - α))
    + 32 * Real.pi)

/-- The explicit constant of the Δ-domain transfer: `deltaPiecesConstGamma` divided by `2π`,
rounded up. -/
def deltaTransferConstGamma (C α φ' R : ℝ) : ℝ :=
  C * ((R - 1) ^ (-α - 1)
    + Real.Gamma (1 - α) / Real.dampRate (Real.cos φ') (deltaRadius R φ') ^ (1 - α) + 16)

/-- **The four pieces of the Δ-contour, bounded together.** With the small circle's radius taken to
be `1/n`, every piece of `Complex.deltaHankelPath R (1/n) φ'` contributes `O(n^(α-1))`: the outer
arc because `R^(-n)` is exponentially small, the two notch edges because the distance to the
singularity along them is the parameter itself and the modulus damps exponentially, and the small
circle because it is short and close in. Here `1 < R < R₂`, `0 ≤ α < 1`, `n ≥ 2`,
`0 < φ < φ' < π/2`, `1 + 1/n < R`, and `‖f z‖ ≤ C ‖1 - z‖ ^ (-α)` on `deltaDomain R₂ φ`. -/
theorem norm_pieces_deltaHankelPath_le_of_lt_one {f : ℂ → E} {R₂ R C α φ φ' : ℝ} {n : ℕ}
    (hR : 1 < R) (hRR₂ : R < R₂) (hα0 : 0 ≤ α) (hα1 : α < 1) (hn : 2 ≤ n)
    (hφ0 : 0 < φ) (hφφ' : φ < φ') (hφ'2 : φ' < Real.pi / 2)
    (hεR : 1 + 1 / (n : ℝ) < R)
    (hbd : ∀ z ∈ deltaDomain R₂ φ, ‖f z‖ ≤ C * ‖1 - z‖ ^ (-α)) :
    ‖contourIntegral (Path.arc 0 R (deltaAngle R φ') (2 * Real.pi - deltaAngle R φ'))
        (coeffIntegrand f n)‖
      + ‖contourIntegral (Path.segment (circleMap 0 R (2 * Real.pi - deltaAngle R φ'))
          (circleMap 1 (1 / (n : ℝ)) (2 * Real.pi - φ'))) (coeffIntegrand f n)‖
      + ‖contourIntegral (Path.arc 1 (1 / (n : ℝ)) φ' (2 * Real.pi - φ'))
          (coeffIntegrand f n)‖
      + ‖contourIntegral (Path.segment (circleMap 1 (1 / (n : ℝ)) φ')
          (circleMap 0 R (deltaAngle R φ'))) (coeffIntegrand f n)‖
      ≤ deltaPiecesConstGamma C α φ' R * (n : ℝ) ^ (α - 1) := by
  have hC : 0 ≤ C := nonneg_of_norm_zero_le (f := f) (α := α)
    (hbd 0 (zero_mem_deltaDomain (by linarith) (by linarith [Real.pi_pos])))
  have hπ := Real.pi_pos
  have hφ'0 : 0 < φ' := lt_trans hφ0 hφφ'
  have hm : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1 : 1 ≤ n := by omega
  have hn0 : 0 < n := by omega
  have hε : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  have hε1 : (1 : ℝ) / (n : ℝ) < 1 := by rw [div_lt_one hm0]; linarith
  have hT : 0 < deltaRadius R φ' := deltaRadius_pos hR hφ'0 hφ'2
  have hεT : (1 : ℝ) / (n : ℝ) ≤ deltaRadius R φ' :=
    le_deltaRadius hR hε hεR hφ'0 hφ'2
  have hc : 0 < Real.cos φ' :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ'2⟩
  have hconj : Real.cos (2 * Real.pi - φ') = Real.cos φ' := by
    rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi]; ring
  obtain ⟨hδA0, hδAπ⟩ := deltaAngle_mem hR hφ'0 hφ'2
  have hk : 0 < Real.dampRate (Real.cos φ') (deltaRadius R φ') :=
    Real.dampRate_pos hc hT.le
  -- the outer arc
  have hA : ‖contourIntegral (Path.arc 0 R (deltaAngle R φ') (2 * Real.pi - deltaAngle R φ'))
      (coeffIntegrand f n)‖
      ≤ 2 * Real.pi * (C * (R - 1) ^ (-α - 1)) * (n : ℝ) ^ (α - 1) := by
    refine le_trans (norm_contourIntegral_arc_outer_le hR hC hα0 hδA0 hδAπ.le
      (fun θ hθ => circleMap_outer_mem_deltaDomain hR hRR₂ hφ0 hφφ' hφ'2 hθ.1 hθ.2)
      hbd) ?_
    exact Real.outerArc_bound_le hR hC hα0 hn1
  -- the upper notch edge
  have hDrw : circleMap 0 R (deltaAngle R φ') = circleMap 1 (deltaRadius R φ') φ' :=
    circleMap_deltaAngle hR
  have hD : ‖contourIntegral (Path.segment (circleMap 1 (1 / (n : ℝ)) φ')
      (circleMap 0 R (deltaAngle R φ'))) (coeffIntegrand f n)‖
      ≤ C * (Real.Gamma (1 - α) /
          Real.dampRate (Real.cos φ') (deltaRadius R φ') ^ (1 - α)) * (n : ℝ) ^ (α - 1) := by
    rw [hDrw]
    refine le_trans (norm_contourIntegral_segment_ray_le_of_lt_one hα1 hC hc rfl hε hεT hn0
      (fun t ht => circleMap_one_ray_mem_deltaDomain hR hRR₂ hφ0 hφφ' hφ'2 rfl
        (lt_of_lt_of_le hε ht.1) ht.2) hbd) ?_
    exact Real.ray_bound_le hk hn1
  -- the lower notch edge
  have hBrw : circleMap 0 R (2 * Real.pi - deltaAngle R φ')
      = circleMap 1 (deltaRadius R φ') (2 * Real.pi - φ') :=
    circleMap_deltaAngle_conj hR
  have hB : ‖contourIntegral (Path.segment (circleMap 0 R (2 * Real.pi - deltaAngle R φ'))
      (circleMap 1 (1 / (n : ℝ)) (2 * Real.pi - φ'))) (coeffIntegrand f n)‖
      ≤ C * (Real.Gamma (1 - α) /
          Real.dampRate (Real.cos φ') (deltaRadius R φ') ^ (1 - α)) * (n : ℝ) ^ (α - 1) := by
    rw [hBrw, ← Path.segment_symm, contourIntegral_symm, norm_neg]
    refine le_trans (norm_contourIntegral_segment_ray_le_of_lt_one (c := Real.cos φ')
      hα1 hC hc hconj
      hε hεT hn0
      (fun t ht => circleMap_one_ray_mem_deltaDomain hR hRR₂ hφ0 hφφ' hφ'2 hconj
        (lt_of_lt_of_le hε ht.1) ht.2) hbd) ?_
    exact Real.ray_bound_le hk hn1
  -- the small circle
  have hCc : ‖contourIntegral (Path.arc 1 (1 / (n : ℝ)) φ' (2 * Real.pi - φ'))
      (coeffIntegrand f n)‖ ≤ 32 * Real.pi * C * (n : ℝ) ^ (α - 1) := by
    refine le_trans (norm_contourIntegral_smallCircle_coeff_le hC hε hε1 hφ'0 hφ'2
      (fun θ hθ => circleMap_one_small_mem_deltaDomain hRR₂ hφ0 hφφ' hφ'2 hε hεR
        hθ.1 hθ.2) hbd) ?_
    exact Real.smallCircle_bound_le hC hn
  have hexp : deltaPiecesConstGamma C α φ' R * (n : ℝ) ^ (α - 1)
      = 2 * Real.pi * (C * (R - 1) ^ (-α - 1)) * (n : ℝ) ^ (α - 1)
        + C * (Real.Gamma (1 - α) /
            Real.dampRate (Real.cos φ') (deltaRadius R φ') ^ (1 - α)) * (n : ℝ) ^ (α - 1)
        + 32 * Real.pi * C * (n : ℝ) ^ (α - 1)
        + C * (Real.Gamma (1 - α) /
            Real.dampRate (Real.cos φ') (deltaRadius R φ') ^ (1 - α))
              * (n : ℝ) ^ (α - 1) := by
    rw [deltaPiecesConstGamma]; ring
  rw [hexp]
  linarith [hA, hB, hCc, hD]

/-! ## Unwinding the Δ-contour for an integrand with a pole at the origin -/

/-- On a ray leaving `1` at an angle of positive cosine the modulus is at least `1`. -/
theorem one_le_norm_circleMap_one {c t θ : ℝ} (hc : 0 < c) (hcθ : Real.cos θ = c)
    (ht : 0 ≤ t) : 1 ≤ ‖circleMap 1 t θ‖ := by
  have h := norm_circleMap_one_sq t θ
  rw [hcθ] at h
  nlinarith [norm_nonneg (circleMap 1 t θ), h, ht, hc, sq_nonneg t]

/-- **The shell of a Δ-domain**: the part of it at distance at least `1 - ε` from the origin. The
pieces of the Δ-contour lie in it (`Complex.deltaHankelPath_pieces_mem_shell`), and for `ε < 1`,
unlike the Δ-domain itself, it misses the origin, so the coefficient integrand of an `f` holomorphic
on the Δ-domain is holomorphic on it. -/
def deltaShell (R₂ φ ε : ℝ) : Set ℂ := deltaDomain R₂ φ ∩ {z : ℂ | 1 - ε ≤ ‖z‖}

/-- The shell misses the origin for `ε < 1`. -/
theorem zero_notMem_deltaShell {R₂ φ ε : ℝ} (hε : ε < 1) : (0 : ℂ) ∉ deltaShell R₂ φ ε := by
  rintro ⟨-, h⟩
  have h' : (1 : ℝ) - ε ≤ ‖(0 : ℂ)‖ := h
  rw [norm_zero] at h'
  linarith

/-- For `ε < 1` and `f` holomorphic on `deltaDomain R₂ φ`, the coefficient integrand is holomorphic
on the shell. -/
theorem differentiableOn_coeffIntegrand_deltaShell {f : ℂ → E} {R₂ φ ε : ℝ} {n : ℕ}
    (hε : ε < 1) (hf : DifferentiableOn ℂ f (deltaDomain R₂ φ)) :
    DifferentiableOn ℂ (coeffIntegrand f n) (deltaShell R₂ φ ε) :=
  differentiableOn_coeffIntegrand (hf.mono Set.inter_subset_left) (zero_notMem_deltaShell hε)

/-- **The four pieces of the Δ-contour lie in the shell.** This is the membership of the pieces in
the Δ-domain (`PricedGrammars.Classical.ContourIntegral.DeltaContour`) together with the modulus
bounds: `R` on the outer arc, at least `1` on the two notch edges, and at least `1 - ε` on the small
circle. Here `1 < R < R₂`, `0 < ε`, `1 + ε < R` and `0 < φ < φ' < π/2`. -/
theorem deltaHankelPath_pieces_mem_shell {R₂ R ε φ φ' : ℝ} (hR : 1 < R) (hRR₂ : R < R₂)
    (hε : 0 < ε) (hε1 : 1 + ε < R) (hφ0 : 0 < φ) (hφφ' : φ < φ')
    (hφ'2 : φ' < Real.pi / 2) :
    (∀ s, Path.arc 0 R (deltaAngle R φ') (2 * Real.pi - deltaAngle R φ') s
        ∈ deltaShell R₂ φ ε) ∧
      (∀ s, Path.segment (circleMap 0 R (2 * Real.pi - deltaAngle R φ'))
        (circleMap 1 ε (2 * Real.pi - φ')) s ∈ deltaShell R₂ φ ε) ∧
      (∀ s, Path.arc 1 ε φ' (2 * Real.pi - φ') s ∈ deltaShell R₂ φ ε) ∧
      (∀ s, Path.segment (circleMap 1 ε φ') (circleMap 0 R (deltaAngle R φ')) s
        ∈ deltaShell R₂ φ ε) := by
  have hφ'0 : 0 < φ' := hφ0.trans hφφ'
  have hπ := Real.pi_pos
  have hc : 0 < Real.cos φ' :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ'2⟩
  have hcos2 : Real.cos (2 * Real.pi - φ') = Real.cos φ' := by
    rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi]; ring
  have hεt := le_deltaRadius hR hε hε1 hφ'0 hφ'2
  have hφ'le : φ' ≤ 2 * Real.pi - φ' := by linarith
  obtain ⟨hθ0, hθπ⟩ := deltaAngle_mem hR hφ'0 hφ'2
  have hθle : deltaAngle R φ' ≤ 2 * Real.pi - deltaAngle R φ' := by linarith
  obtain ⟨hA, hB, hC, hD⟩ := deltaHankelPath_pieces_mem hR hRR₂ hε hε1 hφ0 hφφ' hφ'2
  -- the modulus on a ray piece
  have hrayn : ∀ {θ : ℝ}, Real.cos θ = Real.cos φ' →
      ∀ z ∈ segment ℝ (circleMap 1 (deltaRadius R φ') θ) (circleMap 1 ε θ), 1 - ε ≤ ‖z‖ := by
    intro θ hcosθ z hz
    obtain ⟨t, htmem, rfl⟩ := exists_circleMap_of_mem_segment hεt hz
    have := one_le_norm_circleMap_one (t := t) hc hcosθ (by linarith [htmem.1])
    linarith
  refine ⟨fun s => ⟨hA s, ?_⟩, fun s => ⟨hB s, ?_⟩, fun s => ⟨hC s, ?_⟩, fun s => ⟨hD s, ?_⟩⟩
  · obtain ⟨θ, -, hz⟩ := Path.range_arc_subset 0 R hθle (mem_range_self s)
    change (1 : ℝ) - ε ≤ ‖_‖
    rw [← hz, norm_circleMap_zero, abs_of_pos (by linarith : (0:ℝ) < R)]
    linarith
  · refine hrayn hcos2 _ ?_
    rw [← circleMap_deltaAngle_conj hR, ← Path.range_segment]
    exact mem_range_self s
  · obtain ⟨ψ, -, hz⟩ := Path.range_arc_subset 1 ε hφ'le (mem_range_self s)
    change (1 : ℝ) - ε ≤ ‖_‖
    rw [← hz]
    have hd : ‖(1 : ℂ) - circleMap 1 ε ψ‖ = ε := by
      rw [norm_sub_rev, norm_circleMap_one_sub, abs_of_pos hε]
    have h := norm_sub_norm_le (1 : ℂ) ((1 : ℂ) - circleMap 1 ε ψ)
    rw [hd] at h
    simpa using h
  · refine hrayn rfl _ ?_
    rw [← circleMap_deltaAngle hR, segment_symm, ← Path.range_segment]
    exact mem_range_self s

/-- **The Δ-contour, unwound for the coefficient integrand.** This is
`Complex.contourIntegral_deltaHankelPath` with the continuity hypothesis moved from the Δ-domain —
where `f z / z ^ (n+1)` is *not* continuous, the origin being an interior point of every Δ-domain —
to the shell, which the whole contour lies in. Here `f` is holomorphic on `deltaDomain R₂ φ`,
`1 < R < R₂`, `0 < ε < 1`, `1 + ε < R` and `0 < φ < φ' < π/2`. -/
theorem contourIntegral_deltaHankelPath_coeffIntegrand {f : ℂ → E} {R₂ R ε φ φ' : ℝ} {n : ℕ}
    (hR : 1 < R) (hRR₂ : R < R₂) (hε : 0 < ε) (hε1 : 1 + ε < R) (hε2 : ε < 1)
    (hφ0 : 0 < φ) (hφφ' : φ < φ') (hφ'2 : φ' < Real.pi / 2)
    (hf : DifferentiableOn ℂ f (deltaDomain R₂ φ)) :
    contourIntegral (deltaHankelPath R ε φ') (coeffIntegrand f n)
      = contourIntegral (Path.arc 0 R (deltaAngle R φ') (2 * Real.pi - deltaAngle R φ'))
          (coeffIntegrand f n)
        + contourIntegral (Path.segment (circleMap 0 R (2 * Real.pi - deltaAngle R φ'))
            (circleMap 1 ε (2 * Real.pi - φ'))) (coeffIntegrand f n)
        - contourIntegral (Path.arc 1 ε φ' (2 * Real.pi - φ')) (coeffIntegrand f n)
        + contourIntegral (Path.segment (circleMap 1 ε φ')
            (circleMap 0 R (deltaAngle R φ'))) (coeffIntegrand f n) := by
  have hcont : ContinuousOn (coeffIntegrand f n) (deltaShell R₂ φ ε) :=
    (differentiableOn_coeffIntegrand_deltaShell hε2 hf).continuousOn
  obtain ⟨hA, hB, hC, hD⟩ :=
    deltaHankelPath_pieces_mem_shell (R₂ := R₂) (φ := φ) hR hRR₂ hε hε1 hφ0 hφφ' hφ'2
  have hiA : ContourIntegrable (Path.arc 0 R (deltaAngle R φ')
      (2 * Real.pi - deltaAngle R φ')) (coeffIntegrand f n) :=
    ContourIntegrable.of_isPwC1 hcont (Path.isPwC1_arc _ _ _ _) hA
  have hiB : ContourIntegrable (Path.segment (circleMap 0 R (2 * Real.pi - deltaAngle R φ'))
      (circleMap 1 ε (2 * Real.pi - φ'))) (coeffIntegrand f n) :=
    ContourIntegrable.of_isPwC1 hcont (Path.isPwC1_segment _ _) hB
  have hiC : ContourIntegrable (Path.arc 1 ε φ' (2 * Real.pi - φ')) (coeffIntegrand f n) :=
    ContourIntegrable.of_isPwC1 hcont (Path.isPwC1_arc _ _ _ _) hC
  have hiD : ContourIntegrable (Path.segment (circleMap 1 ε φ')
      (circleMap 0 R (deltaAngle R φ'))) (coeffIntegrand f n) :=
    ContourIntegrable.of_isPwC1 hcont (Path.isPwC1_segment _ _) hD
  rw [deltaHankelPath, hankelPath, contourIntegral_trans (hiA.trans hiB) (hiC.symm.trans hiD),
    contourIntegral_trans hiA hiB, contourIntegral_trans hiC.symm hiD, contourIntegral_symm]
  abel

/-! ## The Δ-domain transfer, conditional on the deformation -/

/-- Dividing the four-piece constant by `2π` lands inside the transfer constant, for `C ≥ 0`,
`α < 1` and a positive damping rate. -/
theorem deltaPiecesConstGamma_le {C α φ' R : ℝ} (hC : 0 ≤ C) (hα1 : α < 1)
    (hk : 0 < Real.dampRate (Real.cos φ') (deltaRadius R φ')) :
    deltaPiecesConstGamma C α φ' R ≤ 2 * Real.pi * deltaTransferConstGamma C α φ' R := by
  have hπ := Real.pi_gt_three
  have hΓ : (0 : ℝ) ≤ Real.Gamma (1 - α) := Real.Gamma_nonneg_of_nonneg (by linarith)
  have hkα : (0 : ℝ) < Real.dampRate (Real.cos φ') (deltaRadius R φ') ^ (1 - α) :=
    Real.rpow_pos_of_pos hk _
  have hG : (0 : ℝ) ≤ Real.Gamma (1 - α)
      / Real.dampRate (Real.cos φ') (deltaRadius R φ') ^ (1 - α) := by positivity
  rw [deltaPiecesConstGamma, deltaTransferConstGamma]
  nlinarith [hC, hG, hπ, mul_nonneg hC hG]

variable [CompleteSpace E]

/-- **The Δ-domain `O`-transfer, conditional on the deformation of the coefficient circle onto the
Δ-contour.** Besides the analytic and geometric hypotheses listed, the one further assumption
`hdeform` is exactly the identity that the deformation of `|z| = r` onto `Complex.deltaHankelPath`
supplies; `Complex.contourIntegral_circle_eq_deltaHankel` proves it, and
`Complex.norm_seriesCoeff_le_of_deltaDomain_of_lt_one` is this theorem with it discharged, for
`n ≥ 3`.

Unlike `Complex.norm_seriesCoeff_le_of_keyholeDeform`, whose contour is the keyhole of gap angle
`1/n` and which therefore constrains `φ < 1/n`, here the notch's half-angle `φ` and the contour's
edge angle `φ'` are **fixed**: the statement holds for every `n ≥ 2` with `1 + 1/n < R`, which is
what a genuine Δ-domain transfer requires. Here `1 < R < R₂`, `0 ≤ α < 1`,
`0 < φ < φ' < π/2`, `0 < r < 1`, `f` is holomorphic on `deltaDomain R₂ φ` and
`‖f z‖ ≤ C ‖1 - z‖ ^ (-α)` there. -/
theorem norm_seriesCoeff_le_of_deltaDeform {f : ℂ → E} {R₂ R C α φ φ' r : ℝ} {n : ℕ}
    (hR : 1 < R) (hRR₂ : R < R₂) (hα0 : 0 ≤ α) (hα1 : α < 1) (hn : 2 ≤ n)
    (hφ0 : 0 < φ) (hφφ' : φ < φ') (hφ'2 : φ' < Real.pi / 2)
    (hr0 : 0 < r) (hr1 : r < 1) (hεR : 1 + 1 / (n : ℝ) < R)
    (hf : DifferentiableOn ℂ f (deltaDomain R₂ φ))
    (hbd : ∀ z ∈ deltaDomain R₂ φ, ‖f z‖ ≤ C * ‖1 - z‖ ^ (-α))
    (hdeform : contourIntegral (Path.circle 0 r) (coeffIntegrand f n)
      = contourIntegral (deltaHankelPath R (1 / (n : ℝ)) φ') (coeffIntegrand f n)) :
    ‖seriesCoeff f 0 n‖ ≤ deltaTransferConstGamma C α φ' R * (n : ℝ) ^ (α - 1) := by
  have hC : 0 ≤ C := nonneg_of_norm_zero_le (f := f) (α := α)
    (hbd 0 (zero_mem_deltaDomain (by linarith) (by linarith [Real.pi_pos])))
  have hπ := Real.pi_pos
  have hφ'0 : 0 < φ' := lt_trans hφ0 hφφ'
  have hm : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hε : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  have hε1 : (1 : ℝ) / (n : ℝ) < 1 := by rw [div_lt_one hm0]; linarith
  have hR₂1 : (1 : ℝ) ≤ R₂ := by linarith
  have hφπ2 : φ < Real.pi / 2 := by linarith
  have hc : 0 < Real.cos φ' :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ'2⟩
  have hT : 0 < deltaRadius R φ' := deltaRadius_pos hR hφ'0 hφ'2
  have hk : 0 < Real.dampRate (Real.cos φ') (deltaRadius R φ') :=
    Real.dampRate_pos hc hT.le
  have hball : closedBall (0 : ℂ) r ⊆ deltaDomain R₂ φ := by
    intro z hz
    refine ball_subset_deltaDomain hR₂1 hφπ2 ?_
    have : ‖z‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hz
    simp only [mem_ball, dist_eq_norm, sub_zero]
    linarith
  have hdcc : DiffContOnCl ℂ f (ball 0 r) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ (ne_of_gt hr0)]
    exact hf.mono hball
  rw [norm_seriesCoeff_eq_norm_contourIntegral hr0 hdcc n, hdeform,
    contourIntegral_deltaHankelPath_coeffIntegrand hR hRR₂ hε hεR hε1 hφ0 hφφ' hφ'2 hf,
    div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]
  have hpieces := norm_pieces_deltaHankelPath_le_of_lt_one (f := f) (R₂ := R₂) hR hRR₂ hα0 hα1 hn
    hφ0 hφφ' hφ'2 hεR hbd
  set A := contourIntegral (Path.arc 0 R (deltaAngle R φ') (2 * Real.pi - deltaAngle R φ'))
    (coeffIntegrand f n)
  set B := contourIntegral (Path.segment (circleMap 0 R (2 * Real.pi - deltaAngle R φ'))
    (circleMap 1 (1 / (n : ℝ)) (2 * Real.pi - φ'))) (coeffIntegrand f n)
  set Cs := contourIntegral (Path.arc 1 (1 / (n : ℝ)) φ' (2 * Real.pi - φ'))
    (coeffIntegrand f n)
  set D := contourIntegral (Path.segment (circleMap 1 (1 / (n : ℝ)) φ')
    (circleMap 0 R (deltaAngle R φ'))) (coeffIntegrand f n)
  have t1 := norm_add_le (A + B - Cs) D
  have t2 := norm_sub_le (A + B) Cs
  have t3 := norm_add_le A B
  have hmα : (0 : ℝ) ≤ (n : ℝ) ^ (α - 1) := Real.rpow_nonneg hm0.le _
  have hconst := deltaPiecesConstGamma_le (C := C) (α := α) (φ' := φ') (R := R) hC hα1 hk
  nlinarith [hpieces, t1, t2, t3, hmα, hconst]

/-! ## The Δ-domain transfer, with the deformation discharged -/

omit [CompleteSpace E] in
/-- For `f` holomorphic on the Δ-domain, the coefficient integrand is holomorphic on the punctured
Δ-domain, which is the domain `PricedGrammars.Classical.ContourIntegral.DeltaDeform`'s deformation
asks for. -/
theorem differentiableOn_coeffIntegrand_punctured_deltaDomain {f : ℂ → E} {R₂ φ : ℝ} {n : ℕ}
    (hf : DifferentiableOn ℂ f (deltaDomain R₂ φ)) :
    DifferentiableOn ℂ (coeffIntegrand f n) (deltaDomain R₂ φ \ {0}) :=
  differentiableOn_coeffIntegrand (hf.mono Set.sdiff_subset) (by simp)

/-- **The Flajolet–Odlyzko `O`-transfer on a Δ-domain.** If `f` is holomorphic on `deltaDomain R₂ φ`
— a disc of radius `R₂ > 1` with a notch of half-angle `φ` removed at the singularity `1` — and
satisfies `‖f z‖ ≤ C ‖1 − z‖^(−α)` there with `φ > 0` and `0 ≤ α < 1`, then its
power-series coefficients at the origin obey `‖[z^n] f‖ ≤ K n^(α−1)` for every `n ≥ 3`, with the
explicit constant `K = deltaTransferConstGamma C α φ' R` for any edge angle `φ' ∈ (φ, π/2)` and any
radius `R` with `1 + 1/n < R < R₂`.

The notch's half-angle `φ` is **fixed**: this is the classical statement, not the
`φ < 1/n` approximation of `Complex.norm_seriesCoeff_le_of_keyholeDeform`.  The contour is
`Complex.deltaHankelPath R (1/n) φ'`, the deformation is
`Complex.contourIntegral_circle_eq_deltaHankel`, and the estimates are this file's. -/
theorem norm_seriesCoeff_le_of_deltaDomain_of_lt_one {f : ℂ → E} {R₂ R C α φ φ' : ℝ} {n : ℕ}
    (hR : 1 < R) (hRR₂ : R < R₂) (hα0 : 0 ≤ α) (hα1 : α < 1) (hn : 3 ≤ n)
    (hφ0 : 0 < φ) (hφφ' : φ < φ') (hφ'2 : φ' < Real.pi / 2)
    (hεR : 1 + 1 / (n : ℝ) < R)
    (hf : DifferentiableOn ℂ f (deltaDomain R₂ φ))
    (hbd : ∀ z ∈ deltaDomain R₂ φ, ‖f z‖ ≤ C * ‖1 - z‖ ^ (-α)) :
    ‖seriesCoeff f 0 n‖ ≤ deltaTransferConstGamma C α φ' R * (n : ℝ) ^ (α - 1) := by
  have hm : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hε : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  have hεhalf : (1 : ℝ) / (n : ℝ) ≤ 1 / 3 := by
    rw [div_le_div_iff₀ hm0 (by norm_num)]; linarith
  have hdeform := contourIntegral_circle_eq_deltaHankel (f := coeffIntegrand f n)
    (R₂ := R₂) (R := R) (r := 1 / 2) (ε := 1 / (n : ℝ)) (φ := φ) (φ' := φ')
    (by norm_num) (by norm_num) hε hεR hRR₂ (by linarith) hφ0 hφφ' hφ'2
    (differentiableOn_coeffIntegrand_punctured_deltaDomain hf)
  exact norm_seriesCoeff_le_of_deltaDeform hR hRR₂ hα0 hα1 (by omega) hφ0 hφφ' hφ'2
    (by norm_num) (by norm_num) hεR hf hbd hdeform

end Complex
