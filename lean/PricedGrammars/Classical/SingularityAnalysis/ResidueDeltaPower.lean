/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.ContourIntegral.DeltaContour
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import PricedGrammars.Classical.SingularityAnalysis.DeltaGluing
import PricedGrammars.Classical.SingularityAnalysis.TreeFunctionSquareRoot
import PricedGrammars.Classical.SingularityAnalysis.TreeSystemResidueDelta

/-!
# From `z ^ D` to one singular point, at any power up to one half

Let `Y(z) = zʲ f(z ^ D)` on the open unit disc and let `Y(z) = 1 + t g(t)`, `t = (1 − z)ᵃ`, near
`z = 1` in the disc, with `0 < a ≤ 1/2` and `g` analytic at `0`, `g(0) = −c`. Then for every `θ`
the function `f` continues to the part of a ball about `w = 1` on which
`Re (w − 1) < |w − 1| cos θ`, and the continuation is `1 − c D^{−a} (1 − w)ᵃ + O(|1 − w|^{2a})`.
If `f` is analytic on the disc and `Y` continues about every point `z₀` of the circle with
`z₀ ^ D ≠ 1`, then `f` continues to a Δ-domain at `1`, of any half-angle in `(0, π/2)`, with the
same expansion: all points with `z₀ ^ D = 1` go to the one point `w = 1`.

## Main results

* `Complex.exists_notch_extension_rpow` — the continuation on a ball about `1` with a sector about
  the positive real direction removed, with its expansion at `1`.
* `Complex.exists_analyticOnNhd_deltaDomain_rpow` — the continuation to a Δ-domain, from the
  continuations of `Y` at the other points of the circle.

## Modeling decisions

* The powers are principal. The local `D`-th root of `w` near `1` is `w ^ (1/D)`.
* `Y` is given abstractly by the identity on the open disc; no polynomial system enters.
* The germ `g` is a total function on `ℂ`, and its equation is asked near `1` in the open disc.

## Scope

* The local continuations of `Y` at the points `z₀ ^ D ≠ 1` are hypotheses here.
* Powers `a > 1/2` are not covered.

## Tags

singularity analysis, Δ-domain, analytic continuation, residue class, Puiseux series
-/

@[expose] public section

open Asymptotics Filter Metric Set
open scoped Topology

noncomputable section

namespace Complex

/-- For two factors with positive real part the principal power of the product is the product of the
principal powers. -/
theorem mul_cpow_of_re_pos {x y : ℂ} (hx : 0 < x.re) (hy : 0 < y.re) (s : ℂ) :
    (x * y) ^ s = x ^ s * y ^ s := by
  have hx0 : x ≠ 0 := fun h => by simp [h] at hx
  have hy0 : y ≠ 0 := fun h => by simp [h] at hy
  have h1 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hx))
  have h2 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hy))
  have hlog : log (x * y) = log x + log y :=
    (log_mul_eq_add_log_iff hx0 hy0).2 ⟨by linarith, by linarith⟩
  rw [cpow_def_of_ne_zero (mul_ne_zero hx0 hy0), cpow_def_of_ne_zero hx0, cpow_def_of_ne_zero hy0,
    hlog, add_mul, exp_add]

/-- The principal `D`-th root `ζ` near `1`, `D > 0`: `ζ(w) ^ D = w` for every `w`, `ζ` is analytic
at `1` with `ζ(1) = 1`, and `1 − ζ(w) = (1 − w) υ(w)` near `1` with `υ` analytic at `1` and
`υ(1) = 1/D`. -/
theorem exists_nthRoot_germ {D : ℕ} (hD : 0 < D) :
    ∃ ζ υ : ℂ → ℂ, AnalyticAt ℂ ζ 1 ∧ ζ 1 = 1 ∧ (∀ w, ζ w ^ D = w) ∧ AnalyticAt ℂ υ 1 ∧
      υ 1 = (((D : ℝ)⁻¹ : ℝ) : ℂ) ∧ ∀ᶠ w in 𝓝 (1 : ℂ), 1 - ζ w = (1 - w) * υ w := by
  have hD0 : D ≠ 0 := hD.ne'
  set ζ : ℂ → ℂ := fun w => w ^ ((D : ℂ)⁻¹) with hζ
  set P : ℂ → ℂ := fun w => ∑ i ∈ Finset.range D, ζ w ^ i with hP
  have hζD : ∀ w, ζ w ^ D = w := fun w => cpow_nat_inv_pow w hD0
  have hζ1 : ζ 1 = 1 := by simp [hζ]
  have hP1 : P 1 = D := by simp [hP, hζ1]
  have hζa : AnalyticAt ℂ ζ 1 := analyticAt_id.cpow analyticAt_const one_mem_slitPlane
  have hPa : AnalyticAt ℂ P 1 := by
    have := Finset.analyticAt_fun_sum (Finset.range D) fun i _ => hζa.fun_pow i
    exact this
  have hP0 : P 1 ≠ 0 := by rw [hP1]; exact_mod_cast hD0
  refine ⟨ζ, fun w => (P w)⁻¹, hζa, hζ1, hζD, hPa.fun_inv hP0, by simp [hP1], ?_⟩
  filter_upwards [hPa.continuousAt.eventually_ne hP0] with w hw
  have := geom_sum_mul (ζ w) D
  rw [hζD] at this
  rw [eq_mul_inv_iff_mul_eq₀ hw]
  linear_combination -this

/-- Near `1` the function `1 − w` is `O(|1 − w|^{2a})` for `a ≤ 1/2`. -/
theorem isBigO_one_sub_rpow {a : ℝ} (ha : a ≤ 1 / 2) :
    (fun w : ℂ => 1 - w) =O[𝓝 1] fun w => ‖1 - w‖ ^ (2 * a) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [ball_mem_nhds (1 : ℂ) one_pos] with w hw
  rw [mem_ball, dist_eq_norm, norm_sub_rev] at hw
  rw [one_mul, Real.norm_of_nonneg (by positivity)]
  exact Real.self_le_rpow_of_le_one (norm_nonneg _) hw.le (by linarith)

/-- **The expansion at `1`.** Let `t = (1 − w)ᵃ`, `0 < a ≤ 1/2`, let `m` and `E` be analytic
at `1` with `E(1) = 1`, and `g` analytic at `0`. Then
`(1 + t m(w) g(t m(w))) E(w) = 1 + g(0) m(1) t + O(|1 − w|^{2a})` as `w → 1`. -/
theorem isBigO_notch_expansion {a : ℝ} (ha0 : 0 < a) (ha : a ≤ 1 / 2) {g m E : ℂ → ℂ}
    (hg : AnalyticAt ℂ g 0) (hm : AnalyticAt ℂ m 1) (hE : AnalyticAt ℂ E 1) (hE1 : E 1 = 1) :
    (fun w => (1 + (1 - w) ^ (a : ℂ) * m w * g ((1 - w) ^ (a : ℂ) * m w)) * E w -
        (1 + g 0 * m 1 * (1 - w) ^ (a : ℂ)))
      =O[𝓝 1] fun w => ‖1 - w‖ ^ (2 * a) := by
  set t : ℂ → ℂ := fun w => (1 - w) ^ (a : ℂ) with ht
  set U : ℂ → ℂ := fun w => t w * m w with hU
  have hO := isBigO_one_sub_rpow ha
  have htn : ∀ w, ‖t w‖ = ‖1 - w‖ ^ a := fun w => norm_cpow_real _ _
  have ht0 : Tendsto t (𝓝 1) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [htn]
    have hc : Continuous fun w : ℂ => ‖1 - w‖ ^ a :=
      (by fun_prop : Continuous fun w : ℂ => ‖1 - w‖).rpow_const fun _ => Or.inr ha0.le
    simpa [Real.zero_rpow ha0.ne'] using hc.tendsto 1
  have htt : (fun w => t w * t w) =O[𝓝 1] fun w => ‖1 - w‖ ^ (2 * a) :=
    IsBigO.of_norm_le fun w => by
      rw [norm_mul, htn, two_mul, Real.rpow_add_of_nonneg (norm_nonneg _) ha0.le ha0.le]
  have hmT : Tendsto m (𝓝 1) (𝓝 (m 1)) := hm.continuousAt.tendsto
  have hET : Tendsto E (𝓝 1) (𝓝 1) := by simpa [hE1] using hE.continuousAt.tendsto
  have hU0 : Tendsto U (𝓝 1) (𝓝 0) := by simpa using ht0.mul hmT
  have hwO : (fun w : ℂ => w - 1) =O[𝓝 1] fun w => ‖1 - w‖ ^ (2 * a) :=
    hO.neg_left.congr_left fun w => by ring
  have T1 : (fun w => U w * (g (U w) - g 0) * E w) =O[𝓝 1] fun w => ‖1 - w‖ ^ (2 * a) := by
    have h1 := hg.differentiableAt.isBigO_sub.comp_tendsto hU0
    simp only [Function.comp_def, sub_zero] at h1
    have h2 : (fun w => U w * U w) =O[𝓝 1] fun w => ‖1 - w‖ ^ (2 * a) :=
      ((htt.mul ((hmT.mul hmT).isBigO_one ℝ)).congr_left fun w => by
        simp only [hU]; ring).congr_right fun w => mul_one _
    exact ((((isBigO_refl U (𝓝 1)).mul h1).trans h2).mul
      (hET.isBigO_one ℝ)).congr_right fun w => mul_one _
  have T2 : (fun w => t w * (m w - m 1) * (g 0 * E w)) =O[𝓝 1] fun w => ‖1 - w‖ ^ (2 * a) :=
    (((ht0.isBigO_one ℝ).mul (hm.differentiableAt.isBigO_sub.trans hwO)).mul
      ((hET.const_mul (g 0)).isBigO_one ℝ)).congr_right fun w => by ring
  have T3 : (fun w => (1 + t w * g 0 * m 1) * (E w - 1)) =O[𝓝 1] fun w => ‖1 - w‖ ^ (2 * a) := by
    have h2 := hE.differentiableAt.isBigO_sub.trans hwO
    rw [hE1] at h2
    exact ((((ht0.mul_const (g 0)).mul_const (m 1)).const_add 1).isBigO_one ℝ |>.mul
      h2).congr_right fun w => one_mul _
  refine ((T1.add T2).add T3).congr_left fun w => ?_
  simp only [hU]
  ring

variable {D j : ℕ} (hD : 0 < D) {a : ℝ} (ha0 : 0 < a) (ha : a ≤ 1 / 2) {c : ℂ} {f Y : ℂ → ℂ}
  (hYf : ∀ z : ℂ, ‖z‖ < 1 → Y z = z ^ j * f (z ^ D)) {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0)
  (hg0 : g 0 = -c) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
  (hY : ∀ z : ℂ, ‖z‖ < 1 → ‖1 - z‖ < ε₀ →
    Y z = 1 + (1 - z) ^ (a : ℂ) * g ((1 - z) ^ (a : ℂ)))
include hD ha0 ha hYf hg hg0 hε₀ hY

/-- **The continuation near `1`.** Let `D > 0`, `Y(z) = zʲ f(z ^ D)` on the open disc and
`Y(z) = 1 + t g(t)`, `t = (1 − z)ᵃ`, `0 < a ≤ 1/2`, near `1` in the open disc, `g` analytic at `0`
with `g(0) = −c`. For every real `θ` there are `ε > 0` and `g₁`, analytic on the points `w` of the
ball of radius `ε` about `1` with `Re (w − 1) < |w − 1| cos θ`, such that `g₁` agrees with `f` at
those of them inside the disc and `g₁(w) = 1 − c D^{−a} (1 − w)ᵃ + O(|1 − w|^{2a})` as `w → 1`. -/
theorem exists_notch_extension_rpow (θ : ℝ) :
    ∃ ε > 0, ∃ g₁ : ℂ → ℂ,
      AnalyticOnNhd ℂ g₁ (ball 1 ε ∩ {w | (w - 1).re < ‖w - 1‖ * Real.cos θ}) ∧
      EqOn f g₁ (ball 1 ε ∩ {w | (w - 1).re < ‖w - 1‖ * Real.cos θ} ∩ ball 0 1) ∧
      (fun w => g₁ w - (1 - c * (((D : ℝ) ^ (-a) : ℝ) : ℂ) * (1 - w) ^ (a : ℂ)))
        =O[𝓝 1] fun w => ‖1 - w‖ ^ (2 * a) := by
  have hD0 : D ≠ 0 := hD.ne'
  obtain ⟨ζ, υ, hζa, hζ1, hζD, hυa, hυ1, hζυ⟩ := exists_nthRoot_germ hD
  have hDr : (0 : ℝ) < (D : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast hD)
  have hυre : 0 < (υ 1).re := by rw [hυ1, ofReal_re]; exact hDr
  set m : ℂ → ℂ := fun w => υ w ^ (a : ℂ) with hm
  set E : ℂ → ℂ := fun w => (ζ w ^ j)⁻¹ with hE
  set U : ℂ → ℂ := fun w => (1 - w) ^ (a : ℂ) * m w with hU
  have hma : AnalyticAt ℂ m 1 := hυa.cpow analyticAt_const (Or.inl hυre)
  have hEa : AnalyticAt ℂ E 1 := (hζa.fun_pow j).fun_inv (by simp [hζ1])
  have hm1 : m 1 = (((D : ℝ) ^ (-a) : ℝ) : ℂ) := by
    simp only [hm]
    rw [hυ1, ← ofReal_cpow hDr.le, Real.inv_rpow (Nat.cast_nonneg D),
      Real.rpow_neg (Nat.cast_nonneg D)]
  have hU0 : Tendsto U (𝓝 1) (𝓝 0) := by
    have hc : ContinuousAt (fun w : ℂ => (1 - w) ^ (a : ℂ)) 1 :=
      (continuousAt_cpow_const_of_re_pos (Or.inl (by simp)) (by simpa using ha0)).comp
        (f := fun w : ℂ => 1 - w) (by fun_prop)
    have := hc.tendsto.mul hma.continuousAt.tendsto
    simpa [zero_cpow (ofReal_ne_zero.2 ha0.ne')] using this
  have E1 : ∀ᶠ w in 𝓝 (1 : ℂ), AnalyticAt ℂ g (U w) :=
    hU0.eventually hg.eventually_analyticAt
  have E2 : ∀ᶠ w in 𝓝 (1 : ℂ), ‖1 - ζ w‖ < ε₀ := by
    have hc : ContinuousAt (fun w => ‖1 - ζ w‖) 1 := (hζa.continuousAt.const_sub 1).norm
    exact hc.eventually (gt_mem_nhds (by simpa [hζ1] using hε₀))
  have E3 : ∀ᶠ w in 𝓝 (1 : ℂ), 0 < (υ w).re :=
    (continuous_re.continuousAt.comp hυa.continuousAt).eventually (lt_mem_nhds hυre)
  have E4 : ∀ᶠ w in 𝓝 (1 : ℂ), w ≠ 0 := isOpen_ne.mem_nhds one_ne_zero
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hma.eventually_analyticAt.and hEa.eventually_analyticAt).and
      (E1.and (E2.and (E3.and (E4.and hζυ)))))
  refine ⟨ε, hε, fun w => (1 + U w * g (U w)) * E w, fun w hw => ?_, fun w hw => ?_, ?_⟩
  · obtain ⟨⟨hmw, hEw⟩, hgw, -⟩ := hball w hw.1
    have hs : 1 - w ∈ slitPlane := by
      simpa using one_sub_div_mem_slitPlane (ρ := 1) (θ := θ) one_pos (z := w)
        (by simpa using hw.2)
    have hUw : AnalyticAt ℂ U w :=
      ((analyticAt_const.sub analyticAt_id).cpow analyticAt_const hs).mul hmw
    exact (analyticAt_const.add (hUw.mul (hgw.comp hUw))).mul hEw
  · obtain ⟨-, -, h2, h3, h4, h5⟩ := hball w hw.1.1
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw.2
    have hζw : ‖ζ w‖ < 1 := by
      have : ‖ζ w‖ ^ D < 1 := by rw [← norm_pow, hζD]; exact hw1
      exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) hD0).1 this
    have hζ0 : ζ w ≠ 0 := fun h0 => h4 (by rw [← hζD w, h0, zero_pow hD0])
    have hre : 0 < (1 - w).re := by
      rw [sub_re, one_re]
      linarith [re_le_norm w]
    have hpow : (1 - ζ w) ^ (a : ℂ) = U w := by rw [h5, mul_cpow_of_re_pos hre h3]
    have h1 := hY (ζ w) hζw h2
    rw [hYf _ hζw, hζD, hpow] at h1
    have hp : ζ w ^ j ≠ 0 := pow_ne_zero _ hζ0
    simp only [hE, ← h1]
    field_simp
  · refine (isBigO_notch_expansion ha0 ha hg hma hEa (by simp [hE, hζ1])).congr_left fun w => ?_
    rw [hg0, hm1]
    ring

/-- **One function on a Δ-domain.** Let `D > 0`, `Y(z) = zʲ f(z ^ D)` on the open unit disc and
`Y(z) = 1 + t g(t)`, `t = (1 − z)ᵃ`, `0 < a ≤ 1/2`, near `1` in that disc, with `g` analytic at `0`
and `g(0) = −c`, as in `Complex.exists_notch_extension_rpow`. Let `f` be analytic on the open unit
disc and let `Y` continue analytically about every point `z₀` of the unit circle with `z₀ ^ D ≠ 1`.
For every `0 < θ < π/2` there are `R₂ > 1` and `G`, analytic on `deltaDomain R₂ θ`, with `G = f` on
the disc and `G(w) = 1 − c D^{−a} (1 − w)ᵃ + O(|1 − w|^{2a})` as `w → 1` in `deltaDomain R₂ θ`. -/
theorem exists_analyticOnNhd_deltaDomain_rpow (hf : AnalyticOnNhd ℂ f (ball 0 1))
    (hloc : ∀ z₀ : ℂ, ‖z₀‖ = 1 → z₀ ^ D ≠ 1 → ∃ ρ > 0, ∃ ψ : ℂ → ℂ,
      AnalyticOnNhd ℂ ψ (ball z₀ ρ) ∧ EqOn Y ψ (ball z₀ ρ ∩ ball 0 1))
    {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ < Real.pi / 2) :
    ∃ R₂ > 1, ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (deltaDomain R₂ θ) ∧ EqOn G f (ball 0 1) ∧
      (fun w => G w - (1 - c * (((D : ℝ) ^ (-a) : ℝ) : ℂ) * (1 - w) ^ (a : ℂ)))
        =O[𝓝[deltaDomain R₂ θ] 1] fun w => ‖1 - w‖ ^ (2 * a) := by
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ⟩
  obtain ⟨ε, hε, g₁, hg₁, hfg₁, hO⟩ := exists_notch_extension_rpow hD ha0 ha hYf hg hg0 hε₀ hY θ
  obtain ⟨R₂, hR₂, G, hG, hGf⟩ := exists_analyticOnNhd_deltaDomain_of_local_extensions hf
    (fun w₀ hw₀ hne => exists_local_extension_residue hD hYf hloc hw₀ hne) hε hθ0 hθ hg₁ hfg₁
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
  refine (hO.mono nhdsWithin_le_nhds).congr' ?_ EventuallyEq.rfl
  filter_upwards [inter_mem_nhdsWithin (deltaDomain R₂ θ) (ball_mem_nhds (1 : ℂ) hr₀)]
    with z hz
  rw [hGg ⟨hz.2, ((mem_deltaDomain_iff hθ0 hθπ).1 hz.1).2⟩]

end Complex
