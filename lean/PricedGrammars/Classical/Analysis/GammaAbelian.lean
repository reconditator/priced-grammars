/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import PricedGrammars.Classical.Topology.ClusterPoint

/-!
# The Abelian theorem at a complex exponent, and log-periodic oscillation

For a complex `s` with `0 < re s < 1`, the Dirichlet-type series `∑_{n ≥ 1} n^(s-1)·e^{-εn}`
is `Γ(s)·ε^{-s}` up to an error bounded uniformly in `ε > 0`. The proof compares the series with
Euler's integral `∫_0^∞ t^(s-1)·e^{-εt} dt = Γ(s)·ε^{-s}` interval by interval: the first
interval costs at most `1/re s`, and on `[n, n+1]` (`n ≥ 1`) the mean value inequality costs at
most `‖s - 1‖·n^(re s - 2) + ε·e^{-εn}`, whose sum over `n` is bounded independently of `ε`.

Taking real and imaginary parts at `s = σ + iτ`: on the scale `ε^{-σ}` the sums
`∑ n^(σ-1)·cos(τ log n)·e^{-εn}` and `∑ n^(σ-1)·sin(τ log n)·e^{-εn}` follow
`‖Γ(σ+iτ)‖·cos(arg Γ(σ+iτ) - τ log ε)` and `‖Γ(σ+iτ)‖·sin(arg Γ(σ+iτ) - τ log ε)`. For `τ ≠ 0`
these oscillate: as `ε ↓ 0` the cluster set of the normalised sine sums is the whole segment
`[-‖Γ(σ+iτ)‖, ‖Γ(σ+iτ)‖]`, of positive length. On the critical line the amplitude is explicit,
`‖Γ(1/2 + iτ)‖² = π / cosh (πτ)`.

## Main results

* `Complex.norm_tsum_cpow_mul_exp_neg_mul_sub_Gamma_le` — **the Abelian theorem at a complex
  exponent**: for `0 < re s < 1` and every `ε > 0`,
  `‖∑_{n ≥ 1} n^(s-1)·e^{-εn} - Γ(s)·ε^{-s}‖ ≤ 1/re s + 1 + ‖s - 1‖·∑_{n ≥ 1} n^(re s - 2)`.
* `Complex.integral_cpow_mul_exp_neg_mul_Ioi_eq` — `∫_0^∞ t^(s-1)·e^{-εt} dt = Γ(s)·ε^{-s}` for
  `re s > 0`, `ε > 0`.
* `Complex.tendsto_rpow_mul_tsum_cpow_mul_exp_neg_mul_sub` — for `0 < re s < 1`, as `ε ↓ 0`,
  `ε^(re s)·∑_{n ≥ 1} n^(s-1)·e^{-εn} - Γ(s)·e^{-i·im s·log ε} → 0`.
* `Complex.tendsto_rpow_mul_tsum_cos_log_sub`, `Complex.tendsto_rpow_mul_tsum_sin_log_sub` — the
  real and imaginary parts: for `0 < σ < 1` and real `τ`, the normalised cosine (sine) sums minus
  `‖Γ(σ+iτ)‖·cos (sin)(arg Γ(σ+iτ) - τ log ε)` tend to `0` as `ε ↓ 0`.
* `Complex.mapClusterPt_rpow_mul_tsum_sin_log_iff` — for `0 < σ < 1` and `τ ≠ 0`, the cluster
  points as `ε ↓ 0` of `ε^σ·∑_{n ≥ 1} n^(σ-1)·sin(τ log n)·e^{-εn}` are exactly
  `[-‖Γ(σ+iτ)‖, ‖Γ(σ+iτ)‖]`; `Complex.norm_Gamma_pos` — the amplitude is positive.
* `Complex.norm_Gamma_one_half_add_mul_I_sq` — `‖Γ(1/2 + iτ)‖² = π / cosh (πτ)` for real `τ`.
* `Real.mapClusterPt_add_mul_sin_sub_mul_log_iff` — for `τ ≠ 0` and `A ≥ 0`, the cluster points
  of `c + A·sin(θ - τ log ε)` as `ε ↓ 0` are exactly `[c - A, c + A]`.
* The cluster-point facts used (a vanishing perturbation, pairing with a limit, a Hausdorff limit)
  are in `PricedGrammars/Classical/Topology/ClusterPoint.lean`.

## Modeling decisions

* The series is indexed by `n : ℕ` with terms at `n + 1`, so it runs over the integers `≥ 1`;
  the powers are complex powers of positive reals, `(n + 1 : ℂ) ^ (s - 1)`.
* The error is stated as an explicit constant, uniform in `ε > 0`, not only as `O(1)` near `0`;
  the normalised limits are read along `𝓝[>] 0`.
* The oscillation is written in polar form, amplitude `‖Γ(σ+iτ)‖` and phase `arg Γ(σ+iτ)`, so
  that the real statements carry no complex numbers beyond the value `Γ(σ+iτ)`.

## Scope

* Only `0 < re s < 1`: the interval-by-interval bound uses the summability of `n^(re s - 2)`,
  which fails at `re s ≥ 1`. The expansion beyond the bounded error is not stated.
* Only the direction from the coefficients to the sums (Abelian); no Tauberian converse.
* The cluster-set statements concern the normalised sine sums; the cosine sums' cluster sets are not
  stated.

## References

E. C. Titchmarsh, *The Theory of Functions*, Oxford 1939, §1.8 (Euler's integral);
G. H. Hardy, *Divergent Series*, Oxford 1949, ch. VII (Abelian theorems).

## Tags

Abelian theorem, Gamma function, Euler's integral, complex power, sum–integral comparison,
log-periodic oscillation, cluster point
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory intervalIntegral

open scoped Real

namespace Complex

/-- The norm of `t^(s-1)·e^{-εt}` at `t > 0` is `t^(re s - 1)·e^{-εt}`. -/
theorem norm_cpow_mul_exp_neg_mul (s : ℂ) (ε : ℝ) {t : ℝ} (ht : 0 < t) :
    ‖(t : ℂ) ^ (s - 1) * exp (-(ε * t))‖ = t ^ (s.re - 1) * Real.exp (-(ε * t)) := by
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re,
    show -((ε : ℂ) * t) = ((-(ε * t) : ℝ) : ℂ) by push_cast; ring, norm_exp_ofReal]

/-- `t ↦ t^(s-1)·e^{-εt}` is integrable on `(0, ∞)` for `re s > 0` and `ε > 0`. -/
theorem integrableOn_cpow_mul_exp_neg_mul_Ioi {s : ℂ} (hs : 0 < s.re) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) * exp (-(ε * t))) (Ioi 0) := by
  have hg := _root_.integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := s.re - 1) (b := ε)
    (by linarith) one_pos hε
  refine hg.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
    exact ((continuousAt_ofReal_cpow_const t _ (Or.inr ht.ne')).mul
      (by fun_prop)).continuousWithinAt
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    rw [norm_cpow_mul_exp_neg_mul s ε ht, Real.rpow_one, neg_mul]

/-- **The scaled Gamma integral**: `∫_0^∞ t^(s-1)·e^{-εt} dt = Γ(s)·ε^{-s}` for `re s > 0` and
`ε > 0`. -/
theorem integral_cpow_mul_exp_neg_mul_Ioi_eq {s : ℂ} (hs : 0 < s.re) {ε : ℝ} (hε : 0 < ε) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * exp (-(ε * t)) = Gamma s * (ε : ℂ) ^ (-s) := by
  rw [integral_cpow_mul_exp_neg_mul_Ioi hs hε, mul_comm, one_div,
    inv_cpow _ _ (by rw [arg_ofReal_of_nonneg hε.le]; exact Real.pi_ne_zero.symm), cpow_neg]

/-- **Summability**: `∑_{n ≥ 1} n^(s-1)·e^{-εn}` converges absolutely for `re s ≤ 1`, `ε > 0`. -/
theorem summable_cpow_mul_exp_neg_mul {s : ℂ} (hs : s.re ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    Summable fun n : ℕ => ((n : ℂ) + 1) ^ (s - 1) * exp (-(ε * ((n : ℂ) + 1))) := by
  have hr : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left
    (Real.exp (-ε))) fun n => ?_
  have ht : (0 : ℝ) < n + 1 := by positivity
  have h := norm_cpow_mul_exp_neg_mul s ε ht
  push_cast at h
  rw [h]
  have h1 : ((n : ℝ) + 1) ^ (s.re - 1) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [n.cast_nonneg (α := ℝ)]) (by linarith)
  calc ((n : ℝ) + 1) ^ (s.re - 1) * Real.exp (-(ε * (n + 1)))
      ≤ 1 * Real.exp (-(ε * (n + 1))) := by gcongr
    _ = Real.exp (-ε) * Real.exp (-ε) ^ n := by
      rw [one_mul, ← Real.exp_nat_mul, ← Real.exp_add]; ring_nf

/-- The derivative of `t ↦ t^(s-1)·e^{-εt}` at `t > 0`, for `s ≠ 1`. -/
theorem hasDerivAt_cpow_mul_exp_neg_mul {s : ℂ} (hs : s ≠ 1) (ε : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => (t : ℂ) ^ (s - 1) * exp (-(ε * t)))
      ((s - 1) * (t : ℂ) ^ (s - 1 - 1) * exp (-(ε * t)) +
        (t : ℂ) ^ (s - 1) * (exp (-(ε * t)) * -ε)) t := by
  have h1 := hasDerivAt_ofReal_cpow_const ht.ne' (sub_ne_zero.2 hs)
  have h2 : HasDerivAt (fun t : ℝ => -((ε : ℂ) * t)) (-ε) t := by
    have := ((hasDerivAt_id t).ofReal_comp.const_mul (ε : ℂ)).neg
    simp only [id, ofReal_one, mul_one] at this
    exact this
  exact h1.mul h2.cexp

/-- On `[n+1, n+2]` the derivative of `t ↦ t^(s-1)·e^{-εt}` is bounded by
`‖s - 1‖·(n+1)^(re s - 2) + ε·e^{-ε(n+1)}`, for `re s ≤ 1` and `ε ≥ 0`. -/
theorem norm_deriv_cpow_mul_exp_neg_mul_le {s : ℂ} (hs : s.re ≤ 1) {ε : ℝ} (hε : 0 ≤ ε) (n : ℕ)
    {t : ℝ} (ht : t ∈ Icc ((n : ℝ) + 1) (n + 2)) :
    ‖(s - 1) * (t : ℂ) ^ (s - 1 - 1) * exp (-(ε * t)) +
        (t : ℂ) ^ (s - 1) * (exp (-(ε * t)) * -ε)‖ ≤
      ‖s - 1‖ * ((n : ℝ) + 1) ^ (s.re - 2) + ε * Real.exp (-(ε * (n + 1))) := by
  have hn : (1 : ℝ) ≤ n + 1 := by linarith [n.cast_nonneg (α := ℝ)]
  have ht1 : 1 ≤ t := hn.trans ht.1
  have ht0 : 0 < t := by linarith
  have hexp : ‖exp (-((ε : ℂ) * t))‖ = Real.exp (-(ε * t)) := by
    rw [show -((ε : ℂ) * t) = ((-(ε * t) : ℝ) : ℂ) by push_cast; ring, norm_exp_ofReal]
  have he1 : Real.exp (-(ε * t)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have he2 : Real.exp (-(ε * t)) ≤ Real.exp (-(ε * (n + 1))) :=
    Real.exp_le_exp.2 (by nlinarith [ht.1])
  have hp1 : ‖(t : ℂ) ^ (s - 1 - 1)‖ ≤ ((n : ℝ) + 1) ^ (s.re - 2) := by
    rw [norm_cpow_eq_rpow_re_of_pos ht0, sub_re, sub_re, one_re,
      show s.re - 1 - 1 = s.re - 2 by ring]
    exact Real.rpow_le_rpow_of_nonpos (by linarith) ht.1 (by linarith)
  have hp2 : ‖(t : ℂ) ^ (s - 1)‖ ≤ 1 := by
    rw [norm_cpow_eq_rpow_re_of_pos ht0, sub_re, one_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos ht1 (by linarith)
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, norm_mul, hexp]
    calc ‖s - 1‖ * ‖(t : ℂ) ^ (s - 1 - 1)‖ * Real.exp (-(ε * t))
        ≤ ‖s - 1‖ * ((n : ℝ) + 1) ^ (s.re - 2) * 1 := by gcongr
      _ = _ := mul_one _
  · rw [norm_mul, norm_mul, hexp, norm_neg, norm_real, Real.norm_of_nonneg hε]
    calc ‖(t : ℂ) ^ (s - 1)‖ * (Real.exp (-(ε * t)) * ε)
        ≤ 1 * (Real.exp (-(ε * (n + 1))) * ε) := by gcongr
      _ = _ := by ring

/-- **One step of the sum–integral comparison**: for `re s < 1` and `ε ≥ 0`, the value of
`t ↦ t^(s-1)·e^{-εt}` at `n+1` differs from its integral over `[n+1, n+2]` by at most
`‖s - 1‖·(n+1)^(re s - 2) + ε·e^{-ε(n+1)}`. -/
theorem norm_cpow_mul_exp_neg_mul_sub_intervalIntegral_le {s : ℂ} (hs : s.re < 1) {ε : ℝ}
    (hε : 0 ≤ ε) (n : ℕ) :
    ‖(((n : ℝ) + 1 : ℝ) : ℂ) ^ (s - 1) * exp (-(ε * (((n : ℝ) + 1 : ℝ) : ℂ))) -
        ∫ t in ((n : ℝ) + 1)..((n : ℝ) + 2), (t : ℂ) ^ (s - 1) * exp (-(ε * t))‖ ≤
      ‖s - 1‖ * ((n : ℝ) + 1) ^ (s.re - 2) + ε * Real.exp (-(ε * (n + 1))) := by
  set g : ℝ → ℂ := fun t => (t : ℂ) ^ (s - 1) * exp (-(ε * t)) with hg
  set C := ‖s - 1‖ * ((n : ℝ) + 1) ^ (s.re - 2) + ε * Real.exp (-(ε * (n + 1)))
  have hs1 : s ≠ 1 := fun h => by rw [h, one_re] at hs; exact lt_irrefl _ hs
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hab : (n : ℝ) + 1 ≤ n + 2 := by linarith
  have hderiv : ∀ x ∈ Icc ((n : ℝ) + 1) (n + 2), HasDerivAt g
      ((s - 1) * (x : ℂ) ^ (s - 1 - 1) * exp (-(ε * x)) +
        (x : ℂ) ^ (s - 1) * (exp (-(ε * x)) * -ε)) x :=
    fun x hx => hasDerivAt_cpow_mul_exp_neg_mul hs1 ε (hn.trans_le hx.1)
  have hC : 0 ≤ C := by positivity
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (f := g)
    (fun x hx => (hderiv x hx).hasDerivWithinAt)
    (fun x hx => norm_deriv_cpow_mul_exp_neg_mul_le hs.le hε n (Ico_subset_Icc_self hx))
  have hint : IntervalIntegrable g volume ((n : ℝ) + 1) (n + 2) :=
    ContinuousOn.intervalIntegrable fun x hx => (hderiv x (by
      rwa [uIcc_of_le hab] at hx)).continuousAt.continuousWithinAt
  have heq : g ((n : ℝ) + 1) - ∫ t in ((n : ℝ) + 1)..((n : ℝ) + 2), g t =
      ∫ t in ((n : ℝ) + 1)..((n : ℝ) + 2), (g ((n : ℝ) + 1) - g t) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hint,
      intervalIntegral.integral_const]
    norm_num
  change ‖g ((n : ℝ) + 1) - ∫ t in ((n : ℝ) + 1)..((n : ℝ) + 2), g t‖ ≤ C
  rw [heq]
  refine (norm_integral_le_of_norm_le_const (C := C) fun x hx => ?_).trans (le_of_eq ?_)
  · rw [uIoc_of_le hab] at hx
    rw [norm_sub_rev]
    refine (hmv x (Ioc_subset_Icc_self hx)).trans ?_
    calc C * (x - (n + 1)) ≤ C * 1 := by gcongr; linarith [hx.2]
      _ = C := mul_one C
  · rw [show (n : ℝ) + 2 - (n + 1) = 1 by ring, abs_one, mul_one]

/-- **The first interval**: `‖∫_0^1 t^(s-1)·e^{-εt} dt‖ ≤ 1/re s` for `re s > 0`, `ε ≥ 0`. -/
theorem norm_intervalIntegral_cpow_mul_exp_neg_mul_le {s : ℂ} (hs : 0 < s.re) {ε : ℝ}
    (hε : 0 ≤ ε) :
    ‖∫ t in (0 : ℝ)..1, (t : ℂ) ^ (s - 1) * exp (-(ε * t))‖ ≤ 1 / s.re := by
  have hr : -1 < s.re - 1 := by linarith
  refine (norm_integral_le_of_norm_le zero_le_one (Eventually.of_forall fun t ht => ?_)
    (intervalIntegral.intervalIntegrable_rpow' hr)).trans (le_of_eq ?_)
  · rw [norm_cpow_mul_exp_neg_mul s ε ht.1]
    exact mul_le_of_le_one_right (Real.rpow_nonneg ht.1.le _)
      (Real.exp_le_one_iff.2 (by nlinarith [ht.1]))
  · rw [integral_rpow (Or.inl hr), sub_add_cancel, Real.one_rpow,
      Real.zero_rpow hs.ne', sub_zero]

/-- `∑_{n ≥ 1} ε·e^{-εn}` converges and is at most `1` for `ε > 0`. -/
theorem _root_.Real.summable_mul_exp_neg_mul_and_tsum_le {ε : ℝ} (hε : 0 < ε) :
    Summable (fun n : ℕ => ε * Real.exp (-(ε * (n + 1)))) ∧
      ∑' n : ℕ, ε * Real.exp (-(ε * (n + 1))) ≤ 1 := by
  set r := Real.exp (-ε)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hf : ∀ n : ℕ, ε * Real.exp (-(ε * (n + 1))) = ε * r * r ^ n := fun n => by
    rw [mul_assoc, ← pow_succ', ← Real.exp_nat_mul]; push_cast; ring_nf
  simp_rw [hf]
  refine ⟨(summable_geometric_of_lt_one hr0 hr1).mul_left _, ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, ← div_eq_mul_inv,
    div_le_one (by linarith)]
  -- `ε·e^{-ε} ≤ 1 - e^{-ε}` is `ε ≤ e^ε - 1`
  have h1 := Real.add_one_le_exp ε
  have h2 : r * Real.exp ε = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  nlinarith

/-- **The Abelian theorem at a complex exponent**, with an explicit error: for `0 < re s < 1`
and every `ε > 0`,
`‖∑_{n ≥ 1} n^(s-1)·e^{-εn} - Γ(s)·ε^{-s}‖ ≤ 1/re s + 1 + ‖s - 1‖·∑_{n ≥ 1} n^(re s - 2)`.
The bound does not depend on `ε`. Proved by comparing the sum with Euler's integral
`∫_0^∞ t^(s-1)·e^{-εt} dt = Γ(s)·ε^{-s}` interval by interval (mean value inequality). -/
theorem norm_tsum_cpow_mul_exp_neg_mul_sub_Gamma_le {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ‖∑' n : ℕ, ((n : ℂ) + 1) ^ (s - 1) * exp (-(ε * ((n : ℂ) + 1))) -
        Gamma s * (ε : ℂ) ^ (-s)‖ ≤
      1 / s.re + 1 + ‖s - 1‖ * ∑' n : ℕ, ((n : ℝ) + 1) ^ (s.re - 2) := by
  set g : ℝ → ℂ := fun t => (t : ℂ) ^ (s - 1) * exp (-(ε * t)) with hg
  have hterm : ∀ n : ℕ, ((n : ℂ) + 1) ^ (s - 1) * exp (-(ε * ((n : ℂ) + 1))) =
      g ((n : ℝ) + 1) := fun n => by simp [g]
  have hsum := summable_cpow_mul_exp_neg_mul hs1.le hε
  have hint := integrableOn_cpow_mul_exp_neg_mul_Ioi hs0 hε
  have hii : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable g volume a b := fun a b ha hb =>
    intervalIntegrable_iff.2 (hint.mono_set fun x hx => lt_of_le_of_lt (le_min ha hb) hx.1)
  have hp : Summable fun n : ℕ => ((n : ℝ) + 1) ^ (s.re - 2) := by
    have h := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by linarith : s.re - 2 < -1))
    simpa using h
  obtain ⟨hgeo, hgeo1⟩ := Real.summable_mul_exp_neg_mul_and_tsum_le hε
  set c : ℕ → ℝ := fun n => ‖s - 1‖ * ((n : ℝ) + 1) ^ (s.re - 2) +
    ε * Real.exp (-(ε * (n + 1))) with hc
  have hcs : Summable c := (hp.mul_left _).add hgeo
  have hc0 : ∀ n, 0 ≤ c n := fun n => by positivity
  have hctsum : ∑' n, c n ≤ 1 + ‖s - 1‖ * ∑' n : ℕ, ((n : ℝ) + 1) ^ (s.re - 2) := by
    rw [hc, Summable.tsum_add (hp.mul_left _) hgeo, tsum_mul_left]
    linarith
  -- the partial sums against the integrals over `[0, N+1]`
  have hpartial : ∀ N : ℕ, ‖∑ k ∈ Finset.range N, g ((k : ℝ) + 1) -
      ∫ t in (0 : ℝ)..((N : ℝ) + 1), g t‖ ≤ 1 / s.re + ∑' n, c n := by
    intro N
    have hsplit : ∫ t in (0 : ℝ)..((N : ℝ) + 1), g t = (∫ t in (0 : ℝ)..1, g t) +
        ∑ k ∈ Finset.range N, ∫ t in ((k : ℝ) + 1)..((k : ℝ) + 2), g t := by
      rw [← integral_add_adjacent_intervals (hii 0 1 le_rfl zero_le_one)
        (hii 1 ((N : ℝ) + 1) zero_le_one (by positivity))]
      congr 1
      have h := sum_integral_adjacent_intervals (f := g) (μ := volume)
        (a := fun k : ℕ => (k : ℝ) + 1) (n := N) fun k _ => hii _ _ (by positivity) (by positivity)
      simp only [Nat.cast_zero, zero_add, Nat.cast_add, Nat.cast_one] at h
      rw [← h]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show (k : ℝ) + 1 + 1 = k + 2 by ring]
    rw [hsplit, show ∀ a b c : ℂ, a - (b + c) = (a - c) - b by intros; ring,
      ← Finset.sum_sub_distrib]
    refine (norm_sub_le _ _).trans ?_
    rw [add_comm (1 / s.re)]
    refine add_le_add ?_ (norm_intervalIntegral_cpow_mul_exp_neg_mul_le hs0 hε.le)
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => ?_).trans
      (hcs.sum_le_tsum _ fun k _ => hc0 k))
    exact norm_cpow_mul_exp_neg_mul_sub_intervalIntegral_le hs1 hε.le k
  have hlim : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, g ((k : ℝ) + 1) -
      ∫ t in (0 : ℝ)..((N : ℝ) + 1), g t) atTop
      (𝓝 (∑' n : ℕ, g ((n : ℝ) + 1) - ∫ t in Ioi (0 : ℝ), g t)) := by
    have h1 : Summable fun n : ℕ => g ((n : ℝ) + 1) := by simpa only [hterm] using hsum
    refine h1.hasSum.tendsto_sum_nat.sub
      (intervalIntegral_tendsto_integral_Ioi 0 hint ?_)
    exact tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hbound := le_of_tendsto hlim.norm (Eventually.of_forall hpartial)
  rw [tsum_congr hterm, ← integral_cpow_mul_exp_neg_mul_Ioi_eq hs0 hε]
  linarith

/-- The polar form of a term: at `t > 0`,
`t^(s-1)·e^{-εt} = t^(re s - 1)·e^{-εt}·e^{i·im s·log t}`. -/
theorem cpow_mul_exp_neg_mul_eq (s : ℂ) (ε : ℝ) {t : ℝ} (ht : 0 < t) :
    (t : ℂ) ^ (s - 1) * exp (-(ε * t)) =
      ((t ^ (s.re - 1) * Real.exp (-(ε * t)) : ℝ) : ℂ) *
        exp ((s.im * Real.log t : ℝ) * I) := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 ht.ne'), ← ofReal_log ht.le, ← exp_add,
    Real.rpow_def_of_pos ht, ← Real.exp_add, ofReal_exp, ← exp_add]
  congr 1
  apply Complex.ext
  · simp
  · simp; ring

/-- `ε^(re s)·ε^{-s} = e^{-i·im s·log ε}` at `ε > 0`. -/
theorem ofReal_rpow_mul_cpow_neg (s : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ((ε ^ s.re : ℝ) : ℂ) * (ε : ℂ) ^ (-s) = exp ((-(s.im * Real.log ε) : ℝ) * I) := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 hε.ne'), ← ofReal_log hε.le,
    Real.rpow_def_of_pos hε, ofReal_exp, ← exp_add]
  congr 1
  apply Complex.ext
  · simp
  · simp; ring

/-- **The Abelian theorem, normalised**: for `0 < re s < 1`, as `ε ↓ 0`,
`ε^(re s)·∑_{n ≥ 1} n^(s-1)·e^{-εn} - Γ(s)·e^{-i·im s·log ε} → 0`. -/
theorem tendsto_rpow_mul_tsum_cpow_mul_exp_neg_mul_sub {s : ℂ} (hs0 : 0 < s.re)
    (hs1 : s.re < 1) :
    Tendsto (fun ε : ℝ => ((ε ^ s.re : ℝ) : ℂ) *
        (∑' n : ℕ, ((n : ℂ) + 1) ^ (s - 1) * exp (-(ε * ((n : ℂ) + 1)))) -
          Gamma s * exp ((-(s.im * Real.log ε) : ℝ) * I)) (𝓝[>] 0) (𝓝 0) := by
  set K := 1 / s.re + 1 + ‖s - 1‖ * ∑' n : ℕ, ((n : ℝ) + 1) ^ (s.re - 2)
  have hlim : Tendsto (fun ε : ℝ => ε ^ s.re * K) (𝓝[>] 0) (𝓝 0) := by
    have h := ((Real.continuousAt_rpow_const 0 s.re (Or.inr hs0.le)).tendsto.mul_const K)
    rw [Real.zero_rpow hs0.ne', zero_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε : (0 : ℝ) < ε := hε
  rw [← ofReal_rpow_mul_cpow_neg s hε, mul_left_comm, ← mul_sub, norm_mul, norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hε.le _)]
  exact mul_le_mul_of_nonneg_left (norm_tsum_cpow_mul_exp_neg_mul_sub_Gamma_le hs0 hs1 hε)
    (Real.rpow_nonneg hε.le _)

/-- The real part of `z·e^{iφ}` is `‖z‖·cos(arg z + φ)`, its imaginary part `‖z‖·sin(arg z + φ)`. -/
theorem mul_exp_ofReal_mul_I_re_im (z : ℂ) (φ : ℝ) :
    (z * exp (φ * I)).re = ‖z‖ * Real.cos (arg z + φ) ∧
      (z * exp (φ * I)).im = ‖z‖ * Real.sin (arg z + φ) := by
  have key : z * exp (φ * I) = ((‖z‖ : ℝ) : ℂ) * exp (((arg z + φ : ℝ) : ℂ) * I) := by
    nth_rewrite 1 [← norm_mul_exp_arg_mul_I z]
    rw [mul_assoc, ← exp_add, ← add_mul, ← ofReal_add]
  rw [key]
  exact ⟨by rw [re_ofReal_mul, exp_ofReal_mul_I_re], by rw [im_ofReal_mul, exp_ofReal_mul_I_im]⟩

/-- **The cosine sums**: for `0 < σ < 1` and real `τ`, as `ε ↓ 0`,
`ε^σ·∑_{n ≥ 1} n^(σ-1)·cos(τ log n)·e^{-εn} - ‖Γ(σ+iτ)‖·cos(arg Γ(σ+iτ) - τ log ε) → 0`. -/
theorem tendsto_rpow_mul_tsum_cos_log_sub {σ τ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) :
    Tendsto (fun ε : ℝ => ε ^ σ * ∑' n : ℕ, ((n : ℝ) + 1) ^ (σ - 1) *
        Real.cos (τ * Real.log ((n : ℝ) + 1)) * Real.exp (-(ε * ((n : ℝ) + 1))) -
          ‖Gamma (σ + τ * I)‖ * Real.cos (arg (Gamma (σ + τ * I)) - τ * Real.log ε))
      (𝓝[>] 0) (𝓝 0) := by
  set s : ℂ := σ + τ * I
  have hre : s.re = σ := by simp [s]
  have him : s.im = τ := by simp [s]
  have h := (continuous_re.tendsto 0).comp
    (tendsto_rpow_mul_tsum_cpow_mul_exp_neg_mul_sub (s := s) (by rwa [hre]) (by rwa [hre]))
  rw [zero_re] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε : (0 : ℝ) < ε := hε
  simp only [Function.comp_apply, sub_re, re_ofReal_mul, hre, him]
  rw [(mul_exp_ofReal_mul_I_re_im _ _).1, re_tsum (summable_cpow_mul_exp_neg_mul (by
    rw [hre]; exact h1.le) hε), ← sub_eq_add_neg]
  congr 2
  refine tsum_congr fun n => ?_
  have ht : (0 : ℝ) < n + 1 := by positivity
  rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
    cpow_mul_exp_neg_mul_eq s ε ht, re_ofReal_mul, exp_ofReal_mul_I_re, hre, him]
  ring

/-- **The sine sums on the scale `ε^{-σ}`**: for `0 < σ < 1` and real `τ`, as `ε ↓ 0`,
`ε^σ·∑_{n ≥ 1} n^(σ-1)·sin(τ log n)·e^{-εn} - ‖Γ(σ+iτ)‖·sin(arg Γ(σ+iτ) - τ log ε) → 0`; the
amplitude `‖Γ(σ+iτ)‖` is positive (`Complex.Gamma_ne_zero`). -/
theorem tendsto_rpow_mul_tsum_sin_log_sub {σ τ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) :
    Tendsto (fun ε : ℝ => ε ^ σ * ∑' n : ℕ, ((n : ℝ) + 1) ^ (σ - 1) *
        Real.sin (τ * Real.log ((n : ℝ) + 1)) * Real.exp (-(ε * ((n : ℝ) + 1))) -
          ‖Gamma (σ + τ * I)‖ * Real.sin (arg (Gamma (σ + τ * I)) - τ * Real.log ε))
      (𝓝[>] 0) (𝓝 0) := by
  set s : ℂ := σ + τ * I
  have hre : s.re = σ := by simp [s]
  have him : s.im = τ := by simp [s]
  have h := (continuous_im.tendsto 0).comp
    (tendsto_rpow_mul_tsum_cpow_mul_exp_neg_mul_sub (s := s) (by rwa [hre]) (by rwa [hre]))
  rw [zero_im] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε : (0 : ℝ) < ε := hε
  simp only [Function.comp_apply, sub_im, im_ofReal_mul, hre, him]
  rw [(mul_exp_ofReal_mul_I_re_im _ _).2, im_tsum (summable_cpow_mul_exp_neg_mul (by
    rw [hre]; exact h1.le) hε), ← sub_eq_add_neg]
  congr 2
  refine tsum_congr fun n => ?_
  have ht : (0 : ℝ) < n + 1 := by positivity
  rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
    cpow_mul_exp_neg_mul_eq s ε ht, im_ofReal_mul, exp_ofReal_mul_I_im, hre, him]
  ring

end Complex

/-! ### Cluster points of a log-periodic oscillation -/

namespace Real

/-- **The cluster set of a log-periodic oscillation**: for `τ ≠ 0` and `A ≥ 0`, as `ε ↓ 0` the
cluster points of `c + A·sin(θ - τ log ε)` are exactly the points of `[c - A, c + A]`. -/
theorem mapClusterPt_add_mul_sin_sub_mul_log_iff {τ : ℝ} (hτ : τ ≠ 0) {A : ℝ} (hA : 0 ≤ A)
    (c θ x : ℝ) :
    MapClusterPt x (𝓝[>] 0) (fun ε => c + A * Real.sin (θ - τ * Real.log ε)) ↔
      x ∈ Icc (c - A) (c + A) := by
  constructor
  · intro h
    refine isClosed_Icc.mem_of_mapClusterPt h (Eventually.of_forall fun ε => ?_)
    have h1 := Real.neg_one_le_sin (θ - τ * Real.log ε)
    have h2 := Real.sin_le_one (θ - τ * Real.log ε)
    constructor <;> nlinarith
  · rintro ⟨hx1, hx2⟩
    rcases hA.eq_or_lt with hA0 | hA0
    · subst hA0
      have hx : x = c := by linarith
      subst hx
      simpa using (tendsto_const_nhds (x := x) (f := 𝓝[>] (0 : ℝ))).mapClusterPt
    set φ := Real.arcsin ((x - c) / A)
    have hφ : A * Real.sin φ = x - c := by
      rw [Real.sin_arcsin (by rw [le_div_iff₀ hA0]; linarith) (by rw [div_le_iff₀ hA0]; linarith)]
      field_simp
    have hτa : 0 < |τ| := abs_pos.2 hτ
    set L : ℕ → ℝ := fun k => (θ - φ) / τ + k * (-(2 * π / |τ|))
    have hL : Tendsto L atTop atBot := by
      refine tendsto_atBot_add_const_left _ _ ?_
      exact tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg (by
        have := Real.pi_pos; rw [neg_lt_zero]; positivity)
    have hseq : Tendsto (fun k => Real.exp (L k)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨Real.tendsto_exp_atBot.comp hL,
        Eventually.of_forall fun k => Real.exp_pos _⟩
    refine MapClusterPt.of_comp hseq ?_
    have hval : ∀ k : ℕ, c + A * Real.sin (θ - τ * Real.log (Real.exp (L k))) = x := by
      intro k
      rw [Real.log_exp]
      have harg : Real.sin (θ - τ * L k) = Real.sin φ := by
        rcases hτ.lt_or_gt with h | h
        · rw [show θ - τ * L k = φ - k * (2 * π) by
            simp only [L]; rw [abs_of_neg h]; field_simp; ring, Real.sin_sub_nat_mul_two_pi]
        · rw [show θ - τ * L k = φ + k * (2 * π) by
            simp only [L]; rw [abs_of_pos h]; field_simp; ring, Real.sin_add_nat_mul_two_pi]
      rw [harg, hφ]
      ring
    have : ((fun ε => c + A * Real.sin (θ - τ * Real.log ε)) ∘ fun k => Real.exp (L k)) =
        fun _ => x := funext hval
    rw [this]
    exact tendsto_const_nhds.mapClusterPt

end Real

namespace Complex

/-- **The limit set of the normalised sine sums**: for `0 < σ < 1` and `τ ≠ 0`, as `ε ↓ 0` the
cluster points of `ε^σ·∑_{n ≥ 1} n^(σ-1)·sin(τ log n)·e^{-εn}` are exactly the points of
`[-‖Γ(σ+iτ)‖, ‖Γ(σ+iτ)‖]`, a segment of positive length (`Complex.norm_Gamma_pos`); in particular
the sums do not converge. -/
theorem mapClusterPt_rpow_mul_tsum_sin_log_iff {σ τ : ℝ} (h0 : 0 < σ) (h1 : σ < 1)
    (hτ : τ ≠ 0) (x : ℝ) :
    MapClusterPt x (𝓝[>] 0) (fun ε : ℝ => ε ^ σ * ∑' n : ℕ, ((n : ℝ) + 1) ^ (σ - 1) *
        Real.sin (τ * Real.log ((n : ℝ) + 1)) * Real.exp (-(ε * ((n : ℝ) + 1)))) ↔
      x ∈ Icc (-‖Gamma (σ + τ * I)‖) ‖Gamma (σ + τ * I)‖ := by
  have h := Real.mapClusterPt_add_mul_sin_sub_mul_log_iff hτ (norm_nonneg (Gamma (σ + τ * I))) 0
    (arg (Gamma (σ + τ * I))) x
  simp only [zero_add, zero_sub] at h
  rw [mapClusterPt_iff_of_tendsto_sub (tendsto_rpow_mul_tsum_sin_log_sub (τ := τ) h0 h1)]
  exact h

/-- The amplitude `‖Γ(σ+iτ)‖` is positive for `σ > 0`. -/
theorem norm_Gamma_pos {s : ℂ} (hs : 0 < s.re) : 0 < ‖Gamma s‖ :=
  norm_pos_iff.2 (Gamma_ne_zero_of_re_pos hs)

/-- **The Gamma function on the critical line**: `‖Γ(1/2 + iτ)‖² = π / cosh (πτ)`, from the
reflection formula and `Γ(conj s) = conj Γ(s)`. -/
theorem norm_Gamma_one_half_add_mul_I_sq (τ : ℝ) :
    ‖Gamma (1 / 2 + τ * I)‖ ^ 2 = π / Real.cosh (π * τ) := by
  have h1 : (starRingEnd ℂ) (Gamma (1 / 2 + τ * I)) = Gamma (1 - (1 / 2 + τ * I)) := by
    rw [← Gamma_conj]
    congr 1
    apply Complex.ext
    · simp; norm_num
    · simp
  have h3 : sin (π * (1 / 2 + τ * I)) = ((Real.cosh (π * τ) : ℝ) : ℂ) := by
    rw [show (π : ℂ) * (1 / 2 + τ * I) = ((π * τ : ℝ) : ℂ) * I + π / 2 by push_cast; ring,
      sin_add_pi_div_two, cos_mul_I, ofReal_cosh]
  have h := Gamma_mul_Gamma_one_sub (1 / 2 + τ * I)
  rw [← h1, mul_conj, normSq_eq_norm_sq, h3] at h
  exact_mod_cast h

end Complex
