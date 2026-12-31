/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.RCLike.Sqrt
public import PricedGrammars.Classical.ContourIntegral.DeltaContour
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import PricedGrammars.Classical.SingularityAnalysis.DeltaGluing
import PricedGrammars.Classical.SingularityAnalysis.TreeFunctionSquareRoot

/-!
# The Δ-domain of a residue series, from local roots

Let `y(z) = z^{r₀} f(z^d)` on the open unit disc, with `f` analytic there. This module continues
`f` to a Δ-domain at `w = 1` from two kinds of local data on `y`: an analytic continuation of `y`
on a ball about every circle point `z₀` with `z₀^d ≠ 1`, and a square-root continuation
`y(z) = 1 + √(1 − z) h(√(1 − z))` near `z = 1`. Near a circle point `w₀ ≠ 1` the function `f` is
`f(w) = y(ζ(w)) ζ(w)^{−r₀}` with the local `d`-th root `ζ(w) = z₀ (w / w₀)^{1/d}`; near `w = 1` it
is `(1 + U h(U)) z^{−r₀}` with `z = w^{1/d}` and `U = √(1 − w) / √(q(z))`,
`q(z) = 1 + z + ⋯ + z^{d−1}`, so that `U² = 1 − z` and
`f(w) = 1 + h(0) d^{−1/2} √(1 − w) + O(1 − w)`.

## Main results

* `Complex.exists_local_extension_residue` — the continuation of `f` about a circle point `w₀ ≠ 1`.
* `Complex.exists_notch_extension_residue` — the continuation of `f` on a notched ball about `1`,
  with its square-root expansion.
* `Complex.exists_analyticOnNhd_deltaDomain_residue` — the Δ-domain continuation of `f` with
  `f(w) = 1 − c √(1 − w) + O(1 − w)` when `h(0) d^{−1/2} = −c`.

## Modeling decisions

* The `d`-th roots are principal powers `w ^ (1/d : ℂ)`, analytic on the slit plane; the branch at
  `w = 1` is identified with the principal square root by its positive real part
  (`Complex.sqrt_eq_of_sq_eq`).
* The input is one coordinate `y` of a tree function, given abstractly with the identity
  `y(z) = z^{r₀} f(z^d)` on the open disc; no grammar object enters this module.

## Scope

* Only the analytic step from local continuations of `y` to a Δ-domain for `f`; the local
  continuations themselves are supplied by the caller.
-/

@[expose] public section

open Asymptotics Filter Metric Set
open scoped Topology

noncomputable section

namespace Complex

/-- The principal square root has nonnegative real part. -/
theorem re_sqrt_nonneg (a : ℂ) : 0 ≤ (Complex.sqrt a).re := by
  rw [Complex.sqrt, cpow_inv_two_re]
  exact Real.sqrt_nonneg _

/-- A square root with positive real part is the principal one. -/
theorem sqrt_eq_of_sq_eq {a U : ℂ} (h : U ^ 2 = a) (hU : 0 < U.re) : Complex.sqrt a = U := by
  rw [← h, Complex.sqrt]
  exact sq_cpow_two_inv hU

/-- The principal square root squares back. -/
theorem sqrt_sq_eq (a : ℂ) : Complex.sqrt a ^ 2 = a := by
  rw [Complex.sqrt]
  exact cpow_ofNat_inv_pow a 2

/-- If `t² = a` with `Re a > 0`, `Re t ≥ 0`, and `|Im m| < Re m`, then `Re (t m) > 0`. -/
theorem re_mul_pos_of_sq {t a m : ℂ} (ht : t ^ 2 = a) (ha : 0 < a.re) (ht0 : 0 ≤ t.re)
    (hm : |m.im| < m.re) : 0 < (t * m).re := by
  have h1 : t.im ^ 2 < t.re ^ 2 := by
    have : (t ^ 2).re = t.re ^ 2 - t.im ^ 2 := by simp [sq]
    rw [ht] at this
    linarith
  have h2 : |t.im| < t.re := abs_lt_of_sq_lt_sq h1 ht0
  rw [mul_re]
  have h3 : t.im * m.im ≤ |t.im| * |m.im| := by
    rw [← abs_mul]; exact le_abs_self _
  have h4 : |t.im| * |m.im| < t.re * m.re :=
    mul_lt_mul'' h2 hm (abs_nonneg _) (abs_nonneg _)
  linarith

/-- **The continuation about a circle point `w₀ ≠ 1`.** If `y(z) = z^{r₀} f(z^d)` on the open disc
and `y` continues analytically about every circle point `z₀` with `z₀^d ≠ 1`, then `f` continues
analytically about every circle point `w₀ ≠ 1`, through the local root
`ζ(w) = z₀ (w / w₀)^{1/d}`. -/
theorem exists_local_extension_residue {d r₀ : ℕ} (hd : 0 < d) {f y : ℂ → ℂ}
    (hyf : ∀ z : ℂ, ‖z‖ < 1 → y z = z ^ r₀ * f (z ^ d))
    (hloc : ∀ z₀ : ℂ, ‖z₀‖ = 1 → z₀ ^ d ≠ 1 → ∃ ρ > 0, ∃ ψ : ℂ → ℂ,
      AnalyticOnNhd ℂ ψ (ball z₀ ρ) ∧ EqOn y ψ (ball z₀ ρ ∩ ball 0 1))
    {w₀ : ℂ} (hw₀ : ‖w₀‖ = 1) (hw₀1 : w₀ ≠ 1) :
    ∃ ε > 0, ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball w₀ ε) ∧ EqOn f g (ball w₀ ε ∩ ball 0 1) := by
  have hd0 : d ≠ 0 := hd.ne'
  have hw₀0 : w₀ ≠ 0 := fun h => by simp [h] at hw₀
  set z₀ : ℂ := w₀ ^ ((d : ℂ)⁻¹) with hz₀
  have hz₀d : z₀ ^ d = w₀ := cpow_nat_inv_pow w₀ hd0
  have hz₀n : ‖z₀‖ = 1 := by
    have h : ‖z₀‖ ^ d = 1 := by rw [← norm_pow, hz₀d, hw₀]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hd0).1 h
  obtain ⟨ρ, hρ, ψ, hψ, hyψ⟩ := hloc z₀ hz₀n (by rwa [hz₀d])
  set ζ : ℂ → ℂ := fun w => z₀ * (w / w₀) ^ ((d : ℂ)⁻¹) with hζ
  have hζd : ∀ w, ζ w ^ d = w := fun w => by
    simp only [hζ, mul_pow, cpow_nat_inv_pow _ hd0, hz₀d]
    field_simp
  have hslit : ∀ᶠ w in 𝓝 w₀, w / w₀ ∈ slitPlane := by
    have hc : ContinuousAt (fun w => w / w₀) w₀ := by fun_prop
    exact hc.preimage_mem_nhds (isOpen_slitPlane.mem_nhds (by simp [div_self hw₀0]))
  have hζa : ∀ᶠ w in 𝓝 w₀, AnalyticAt ℂ ζ w := hslit.mono fun w hw =>
    analyticAt_const.mul ((analyticAt_id.div_const).cpow analyticAt_const hw)
  have hζ0 : ζ w₀ = z₀ := by simp [hζ, div_self hw₀0]
  have hζb : ∀ᶠ w in 𝓝 w₀, ζ w ∈ ball z₀ ρ := by
    have hc : ContinuousAt ζ w₀ := hζa.self_of_nhds.continuousAt
    exact hc.preimage_mem_nhds (by rw [hζ0]; exact ball_mem_nhds _ hρ)
  have hne : ∀ᶠ w in 𝓝 w₀, w ≠ 0 := isOpen_ne.mem_nhds hw₀0
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 ((hζa.and hζb).and hne)
  have hζ0' : ∀ w, w ≠ 0 → ζ w ≠ 0 := fun w hw h => hw (by rw [← hζd w, h, zero_pow hd0])
  refine ⟨ε, hε, fun w => ψ (ζ w) * (ζ w ^ r₀)⁻¹, fun w hw => ?_, fun w hw => ?_⟩
  · obtain ⟨⟨ha, hb⟩, hw0⟩ := hball w hw
    exact ((hψ _ hb).comp ha).mul ((ha.pow r₀).inv (pow_ne_zero _ (hζ0' w hw0)))
  · obtain ⟨⟨-, hb⟩, hw0⟩ := hball w hw.1
    have hζ1 : ‖ζ w‖ < 1 := by
      have : ‖ζ w‖ ^ d < 1 := by rw [← norm_pow, hζd]; exact mem_ball_zero_iff.1 hw.2
      exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) hd0).1 this
    have h1 := hyf (ζ w) hζ1
    rw [hζd, hyψ ⟨hb, mem_ball_zero_iff.2 hζ1⟩] at h1
    have hp : ζ w ^ r₀ ≠ 0 := pow_ne_zero _ (hζ0' w hw0)
    simp only [h1]
    field_simp

/-- If `m` and `P` are differentiable at `1` with `P 1 = 1` and `h` is differentiable at `0`,
then, with `t = √(1 − w)`,
`(1 + t m(w) h(t m(w))) P(w) − (1 + h(0) m(1) t) = O(1 − w)` as `w → 1`. -/
private theorem isBigO_one_add_sqrt_mul_comp_sub {m P h : ℂ → ℂ} (hm : DifferentiableAt ℂ m 1)
    (hP : DifferentiableAt ℂ P 1) (hP1 : P 1 = 1) (hh : DifferentiableAt ℂ h 0) :
    (fun w => (1 + Complex.sqrt (1 - w) * m w * h (Complex.sqrt (1 - w) * m w)) * P w -
        (1 + h 0 * m 1 * Complex.sqrt (1 - w))) =O[𝓝 1] fun w => 1 - w := by
  set t : ℂ → ℂ := fun w => Complex.sqrt (1 - w) with htdef
  set U : ℂ → ℂ := fun w => t w * m w with hUdef
  have ht0 : Tendsto t (𝓝 1) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [htdef, norm_sqrt]
    have hc : Continuous fun w : ℂ => √‖1 - w‖ := by fun_prop
    simpa using hc.tendsto 1
  have hmT : Tendsto m (𝓝 1) (𝓝 (m 1)) := hm.continuousAt.tendsto
  have hPT : Tendsto P (𝓝 1) (𝓝 1) := by simpa [hP1] using hP.continuousAt.tendsto
  have hU0 : Tendsto U (𝓝 1) (𝓝 0) := by simpa using ht0.mul hmT
  have hwO : (fun w : ℂ => w - 1) =O[𝓝 1] fun w => 1 - w :=
    ((isBigO_refl (fun w : ℂ => 1 - w) _).neg_left).congr_left fun w => by ring
  have T1 : (fun w => U w * (h (U w) - h 0) * P w) =O[𝓝 1] fun w => 1 - w := by
    have a := hh.isBigO_sub.comp_tendsto hU0
    simp only [Function.comp_def, sub_zero] at a
    have b := (isBigO_refl U (𝓝 1)).mul a
    have d := (isBigO_refl (fun w : ℂ => 1 - w) (𝓝 1)).mul ((hmT.mul hmT).isBigO_one ℂ)
    have c : (fun w => U w * U w) =O[𝓝 1] fun w => 1 - w := by
      refine (d.congr_left fun w => ?_).congr_right fun w => mul_one _
      simp only [hUdef]
      have htt : t w ^ 2 = 1 - w := sqrt_sq_eq _
      rw [show t w * m w * (t w * m w) = t w ^ 2 * (m w * m w) by ring, htt]
    exact ((b.trans c).mul (hPT.isBigO_one ℂ)).congr_right fun w => mul_one _
  have T2 : (fun w => (U w - t w * m 1) * (h 0 * P w)) =O[𝓝 1] fun w => 1 - w := by
    have a := (ht0.isBigO_one ℂ).mul (hm.isBigO_sub.trans hwO)
    have b := a.mul ((hPT.const_mul (h 0)).isBigO_one ℂ)
    refine (b.congr_left fun w => ?_).congr_right fun w => by ring
    simp only [hUdef]
    ring
  have T3 : (fun w => (1 + t w * h 0 * m 1) * (P w - 1)) =O[𝓝 1] fun w => 1 - w := by
    have a := (((ht0.mul_const (h 0)).mul_const (m 1)).const_add 1).isBigO_one ℂ
    have b := hP.isBigO_sub.trans hwO
    rw [hP1] at b
    exact (a.mul b).congr_right fun w => one_mul _
  refine ((T1.add T2).add T3).congr_left fun w => ?_
  simp only [hUdef]
  ring

/-- **The continuation on a notched ball about `1`, with its square-root expansion.** If
`y(z) = z^{r₀} f(z^d)` on the open disc and `y(z) = 1 + √(1 − z) h(√(1 − z))` near `z = 1` in the
disc, with `h` analytic about `0`, then `f` continues analytically to a notched ball about `1`,
and the continuation is `1 + h(0) d^{−1/2} √(1 − w) + O(1 − w)` at `w = 1`. -/
theorem exists_notch_extension_residue {d r₀ : ℕ} (hd : 0 < d) {f y : ℂ → ℂ}
    (hyf : ∀ z : ℂ, ‖z‖ < 1 → y z = z ^ r₀ * f (z ^ d)) {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    {h : ℂ → ℂ} (hh : AnalyticOnNhd ℂ h (ball 0 r))
    (hyh : EqOn y (fun z => 1 + Complex.sqrt (1 - z) * h (Complex.sqrt (1 - z)))
      (ball 1 r' ∩ ball 0 1)) (θ : ℝ) :
    ∃ ε > 0, ∃ g : ℂ → ℂ,
      AnalyticOnNhd ℂ g (ball 1 ε ∩ {w | (w - 1).re < ‖w - 1‖ * Real.cos θ}) ∧
      EqOn f g (ball 1 ε ∩ {w | (w - 1).re < ‖w - 1‖ * Real.cos θ} ∩ ball 0 1) ∧
      (fun w => g w - (1 + h 0 * ((√(d : ℝ) : ℝ) : ℂ)⁻¹ * Complex.sqrt (1 - w)))
        =O[𝓝 1] fun w => 1 - w := by
  have hd0 : d ≠ 0 := hd.ne'
  set z : ℂ → ℂ := fun w => w ^ ((d : ℂ)⁻¹) with hzdef
  set q : ℂ → ℂ := fun x => ∑ j ∈ Finset.range d, x ^ j with hqdef
  set m : ℂ → ℂ := fun w => (Complex.sqrt (q (z w)))⁻¹ with hmdef
  set P : ℂ → ℂ := fun w => (z w ^ r₀)⁻¹ with hPdef
  set t : ℂ → ℂ := fun w => Complex.sqrt (1 - w) with htdef
  set U : ℂ → ℂ := fun w => t w * m w with hUdef
  set g : ℂ → ℂ := fun w => (1 + U w * h (U w)) * P w with hgdef
  have hzd : ∀ w, z w ^ d = w := fun w => cpow_nat_inv_pow w hd0
  have hz1 : z 1 = 1 := by simp [hzdef]
  have hq1 : q 1 = d := by simp [hqdef]
  have hsd : Complex.sqrt (d : ℂ) = ((√(d : ℝ) : ℝ) : ℂ) := by
    rw [Complex.sqrt_of_nonneg (by
      rw [← Complex.ofReal_natCast]; exact Complex.zero_le_real.2 (Nat.cast_nonneg d))]
    simp
  have hsd0 : ((√(d : ℝ) : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, Real.sqrt_ne_zero']
    exact_mod_cast hd
  have hm1 : m 1 = ((√(d : ℝ) : ℝ) : ℂ)⁻¹ := by simp only [hmdef, hz1, hq1, hsd]
  have hP1 : P 1 = 1 := by simp [hPdef, hz1]
  have hza : ∀ w ∈ slitPlane, AnalyticAt ℂ z w := fun w hw =>
    analyticAt_id.cpow analyticAt_const hw
  have hqa : ∀ x, AnalyticAt ℂ q x := fun x => by
    simp only [hqdef]
    fun_prop
  have hdslit : q (z 1) ∈ slitPlane := by
    rw [hz1, hq1]
    exact_mod_cast ofReal_mem_slitPlane.2 (by exact_mod_cast hd : (0 : ℝ) < d)
  have hma : AnalyticAt ℂ m 1 := by
    refine (AnalyticAt.comp (g := Complex.sqrt) (f := fun w => q (z w)) (analyticAt_sqrt hdslit)
      (AnalyticAt.comp (g := q) (f := z) (hqa (z 1)) (hza 1 one_mem_slitPlane))).inv ?_
    simp only [Function.comp_apply, hz1, hq1, hsd]
    exact hsd0
  have hPa : AnalyticAt ℂ P 1 :=
    ((hza 1 one_mem_slitPlane).pow r₀).inv (by simp [hz1])
  set M : ℝ := ‖m 1‖ + 1 with hM
  have hMpos : 0 < M := by positivity
  -- eventual facts near `1`
  have E1 : ∀ᶠ w in 𝓝 (1 : ℂ), AnalyticAt ℂ m w ∧ AnalyticAt ℂ P w :=
    hma.eventually_analyticAt.and hPa.eventually_analyticAt
  have hzc : ContinuousAt z 1 := (hza 1 one_mem_slitPlane).continuousAt
  have E2 : ∀ᶠ w in 𝓝 (1 : ℂ), z w ∈ ball 1 r' :=
    hzc.preimage_mem_nhds (by rw [hz1]; exact ball_mem_nhds _ hr')
  have hmc : ContinuousAt m 1 := hma.continuousAt
  have E3 : ∀ᶠ w in 𝓝 (1 : ℂ), ‖m w‖ < M :=
    hmc.norm.eventually (gt_mem_nhds (by linarith))
  have E4 : ∀ᶠ w in 𝓝 (1 : ℂ), |(m w).im| < (m w).re := by
    have ho : IsOpen {x : ℂ | |x.im| < x.re} :=
      isOpen_lt (continuous_abs.comp continuous_im) continuous_re
    refine hmc.preimage_mem_nhds (ho.mem_nhds ?_)
    rw [hm1, ← Complex.ofReal_inv]
    simp only [mem_ofPred_eq, ofReal_im, abs_zero, ofReal_re]
    exact inv_pos.2 (Real.sqrt_pos.2 (by exact_mod_cast hd))
  have hqzc : ContinuousAt (fun w => q (z w)) 1 := (hqa _).continuousAt.comp hzc
  have E5 : ∀ᶠ w in 𝓝 (1 : ℂ), q (z w) ≠ 0 :=
    hqzc.eventually_ne (by rw [hz1, hq1]; exact_mod_cast hd0)
  have E6 : ∀ᶠ w in 𝓝 (1 : ℂ), ‖w - 1‖ < (r / M) ^ 2 :=
    Metric.eventually_nhds_iff_ball.2 ⟨(r / M) ^ 2, by positivity, fun w hw => by
      rwa [mem_ball, dist_eq_norm] at hw⟩
  have E7 : ∀ᶠ w in 𝓝 (1 : ℂ), w ≠ 0 := isOpen_ne.mem_nhds one_ne_zero
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((((E1.and E2).and E3).and E4).and (E5.and (E6.and E7)))
  have hUr : ∀ w ∈ ball (1 : ℂ) ε, ‖U w‖ < r := fun w hw => by
    obtain ⟨⟨⟨⟨-, -⟩, h3⟩, -⟩, -, h6, -⟩ := hball w hw
    have h7 : √‖1 - w‖ < r / M := by
      rw [norm_sub_rev] at h6
      exact (Real.sqrt_lt' (by positivity)).2 h6
    calc ‖U w‖ = √‖1 - w‖ * ‖m w‖ := by simp [hUdef, htdef, norm_sqrt]
      _ ≤ √‖1 - w‖ * M := mul_le_mul_of_nonneg_left h3.le (Real.sqrt_nonneg _)
      _ < r / M * M := mul_lt_mul_of_pos_right h7 hMpos
      _ = r := div_mul_cancel₀ r hMpos.ne'
  refine ⟨ε, hε, g, fun w hw => ?_, fun w hw => ?_, ?_⟩
  · -- analyticity on the notched ball
    obtain ⟨⟨⟨⟨⟨hm, hP⟩, -⟩, -⟩, -⟩, -⟩ := hball w hw.1
    have hs : 1 - w ∈ slitPlane := by
      simpa using one_sub_div_mem_slitPlane (ρ := 1) (θ := θ) one_pos (z := w)
        (by simpa using hw.2)
    have ht : AnalyticAt ℂ t w := (analyticAt_sqrt hs).comp (analyticAt_const.sub analyticAt_id)
    have hU : AnalyticAt ℂ U w := ht.mul hm
    have hhU : AnalyticAt ℂ h (U w) := hh _ (mem_ball_zero_iff.2 (hUr w hw.1))
    exact (analyticAt_const.add (hU.mul (hhU.comp hU))).mul hP
  · -- agreement on the disc
    obtain ⟨⟨⟨⟨-, h2⟩, -⟩, h4⟩, h5, -, hw0⟩ := hball w hw.1.1
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw.2
    have hzw1 : ‖z w‖ < 1 := by
      have : ‖z w‖ ^ d < 1 := by rw [← norm_pow, hzd]; exact hw1
      exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) hd0).1 this
    have hz0 : z w ≠ 0 := fun h0 => hw0 (by rw [← hzd w, h0, zero_pow hd0])
    have hgeom : 1 - w = (1 - z w) * q (z w) := by
      have := geom_sum_mul (z w) d
      rw [hzd] at this
      simp only [hqdef]
      linear_combination this
    have hU2 : U w ^ 2 = 1 - z w := by
      simp only [hUdef, mul_pow, htdef, sqrt_sq_eq, hmdef, inv_pow]
      rw [hgeom]
      field_simp
    have hre : 0 < (1 - w).re := by
      rw [sub_re, one_re]
      linarith [re_le_norm w]
    have hUre : 0 < (U w).re :=
      re_mul_pos_of_sq (sqrt_sq_eq _) hre (re_sqrt_nonneg _) h4
    have hsq : Complex.sqrt (1 - z w) = U w := sqrt_eq_of_sq_eq hU2 hUre
    have h1 := hyf (z w) hzw1
    rw [hzd, hyh ⟨h2, mem_ball_zero_iff.2 hzw1⟩] at h1
    simp only [hsq] at h1
    have hp : z w ^ r₀ ≠ 0 := pow_ne_zero _ hz0
    simp only [hgdef, hPdef, h1]
    field_simp
  · -- the square-root expansion
    rw [← hm1]
    exact isBigO_one_add_sqrt_mul_comp_sub hma.differentiableAt hPa.differentiableAt hP1
      (hh 0 (mem_ball_self hr)).differentiableAt

/-- **The Δ-domain of a residue series.** If `f` is analytic on the open disc,
`y(z) = z^{r₀} f(z^d)` there, `y` continues analytically about every circle point `z₀` with
`z₀^d ≠ 1`, and `y(z) = 1 + √(1 − z) h(√(1 − z))` near `z = 1` in the disc with `h` analytic about
`0` and `h(0) d^{−1/2} = −c`, then for every `0 < θ < π/2` the function `f` extends to a function
`G` analytic on a Δ-domain at `1`, with `G(w) = 1 − c √(1 − w) + O(1 − w)` there. -/
theorem exists_analyticOnNhd_deltaDomain_residue {d r₀ : ℕ} (hd : 0 < d) {f y : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball 0 1)) (hyf : ∀ z : ℂ, ‖z‖ < 1 → y z = z ^ r₀ * f (z ^ d))
    (hloc : ∀ z₀ : ℂ, ‖z₀‖ = 1 → z₀ ^ d ≠ 1 → ∃ ρ > 0, ∃ ψ : ℂ → ℂ,
      AnalyticOnNhd ℂ ψ (ball z₀ ρ) ∧ EqOn y ψ (ball z₀ ρ ∩ ball 0 1))
    {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') {h : ℂ → ℂ} (hh : AnalyticOnNhd ℂ h (ball 0 r))
    (hyh : EqOn y (fun z => 1 + Complex.sqrt (1 - z) * h (Complex.sqrt (1 - z)))
      (ball 1 r' ∩ ball 0 1)) {c : ℝ} (hc : h 0 * ((√(d : ℝ) : ℝ) : ℂ)⁻¹ = -(c : ℂ))
    {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ < Real.pi / 2) :
    ∃ R₂ > 1, ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (deltaDomain R₂ θ) ∧ EqOn G f (ball 0 1) ∧
      (fun w => G w - (1 - (c : ℂ) * Complex.sqrt (1 - w))) =O[𝓝[deltaDomain R₂ θ] 1]
        fun w => 1 - w := by
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ⟩
  obtain ⟨ε, hε, g₁, hg₁, hfg₁, hO⟩ := exists_notch_extension_residue hd hyf hr hr' hh hyh θ
  obtain ⟨R₂, hR₂, G, hG, hGf⟩ := exists_analyticOnNhd_deltaDomain_of_local_extensions hf
    (fun w₀ hw₀ hne => exists_local_extension_residue hd hyf hloc hw₀ hne) hε hθ0 hθ hg₁ hfg₁
  set A : Set ℂ := {z | (z - 1).re < ‖z - 1‖ * Real.cos θ} with hA
  have hAo : IsOpen A := isOpen_lt (by fun_prop) (by fun_prop)
  have hθπ : θ < Real.pi := by linarith [Real.pi_pos]
  set r₀ := min ε (min (R₂ - 1) 1) with hr₀
  have hr₀ : 0 < r₀ := lt_min hε (lt_min (by linarith) one_pos)
  have hr₀R : r₀ ≤ R₂ - 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hr₀1 : r₀ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  set S := ball (1 : ℂ) r₀ ∩ A with hS
  have hSΔ : S ⊆ deltaDomain R₂ θ := by
    rintro z ⟨hz1, hz2⟩
    refine (mem_deltaDomain_iff hθ0 hθπ).2 ⟨?_, hz2⟩
    rw [mem_ball, dist_eq_norm] at hz1
    calc ‖z‖ = ‖(z - 1) + 1‖ := by ring_nf
      _ ≤ ‖z - 1‖ + 1 := by simpa using norm_add_le (z - 1) 1
      _ < R₂ := by linarith
  have hSN : S ⊆ ball 1 ε ∩ A := inter_subset_inter_left _ (ball_subset_ball (min_le_left _ _))
  have hz₀ : (1 - (r₀ / 2 : ℝ) : ℂ) ∈ S ∩ ball 0 1 := by
    have hn : ‖((r₀ / 2 : ℝ) : ℂ)‖ = r₀ / 2 := by
      rw [norm_real, Real.norm_of_nonneg (by positivity)]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, hn]
      linarith
    · simp only [hA, mem_ofPred_eq, sub_sub_cancel_left, norm_neg, hn, neg_re, ofReal_re]
      nlinarith
    · rw [mem_ball_zero_iff, ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith
  have hGg : EqOn G g₁ S := by
    refine (hG.mono hSΔ).eqOn_of_preconnected_of_eventuallyEq (hg₁.mono hSN)
      ((starConvex_ball_inter_notch hr₀ hcos.le).isPathConnected
        hz₀.1).isConnected.isPreconnected hz₀.1 ?_
    filter_upwards [(isOpen_ball.inter hAo).inter isOpen_ball |>.mem_nhds hz₀] with z hz
    rw [hGf hz.2]
    exact hfg₁ ⟨hSN hz.1, hz.2⟩
  refine ⟨R₂, hR₂, G, hG, hGf, ?_⟩
  have hO' : (fun w => g₁ w - (1 - (c : ℂ) * Complex.sqrt (1 - w))) =O[𝓝 1] fun w => 1 - w :=
    hO.congr_left fun w => by rw [hc]; ring
  refine (hO'.mono nhdsWithin_le_nhds).congr' ?_ EventuallyEq.rfl
  filter_upwards [inter_mem_nhdsWithin (deltaDomain R₂ θ) (ball_mem_nhds (1 : ℂ) hr₀)]
    with z hz
  rw [hGg ⟨hz.2, ((mem_deltaDomain_iff hθ0 hθπ).1 hz.1).2⟩]

end Complex
