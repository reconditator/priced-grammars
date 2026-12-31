/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.SizeLaw.SeriesAtOne
import Mathlib.RingTheory.SimpleRing.Principal
import PricedGrammars.Classical.PolynomialSystem.MarkedSeries
import PricedGrammars.DerivationLaw.Census.SizeLawReducible
import PricedGrammars.DerivationLaw.SizeLaw.PolynomialSystemAtOne

/-!
# The form at `z = 1` at height zero

In a polynomial system that finishes, a rule of height zero reaches no critical class. The
coefficients of the tree functions at such rules decay geometrically, with one rate, so these
functions are analytic on a disc larger than the unit disc, and the form at one holds with
`t = 1 − z`: the coefficient `c_R`, a solution of the recursion of the size constant, is the
derivative of the tree function at `1`.

## Main results

All for a system that finishes (`leastSolution = 1`).

* `MonotonePolySystem.exists_geometric_treeCoeff_of_ruleHeight_eq_zero` — `a_n(R) ≤ K rⁿ` at every
  rule of height zero, with one `r < 1` and one `K`.
* `MonotonePolySystem.hasSeriesAtOne_of_ruleHeight_eq_zero` — the form at one at height zero.

## Modeling decisions

* The rate `r` is positive, so `r⁻¹` is a radius; the tree function is analytic on the open disc of
  that radius (`MonotonePolySystem.analyticOnNhd_treeFunction_of_geometric`).
* The equation `y_R(1 − s) = 1 + s g_R(s)` is asked at every complex `s`; where the series of `y_R`
  is not summable `y_R` has the value `0`. Only `s` near `0` matters.
* The recursion of `c` enters with any vectors `u`, `v`: its clause at height zero reads no Perron
  pair.

## Scope

* The rate `r` is not computed.

## Tags

tree function, geometric decay, expected size, critical class, height
-/

@[expose] public section

open Filter Matrix Metric PricedGrammars PricedGrammars.DepthTail
open scoped Topology

noncomputable section

namespace MonotonePolySystem

variable {V : Type*} [Fintype V] {F : MonotonePolySystem V}

/-- If the coefficients of the tree function at `R` are at most `K rⁿ`, `r > 0`, the tree function
at `R` is analytic on the open disc of radius `r⁻¹`. -/
theorem analyticOnNhd_treeFunction_of_geometric {R : V} {r K : ℝ} (hr : 0 < r)
    (h : ∀ n, F.treeCoeff R n ≤ K * r ^ n) :
    AnalyticOnNhd ℂ (fun z => F.treeFunction z R) (ball 0 r⁻¹) := by
  intro z hz
  obtain ⟨ρ, hzρ, hρr⟩ := exists_between (mem_ball_zero_iff.1 hz)
  have hρ : 0 < ρ := (norm_nonneg z).trans_lt hzρ
  have hlt : r * ρ < 1 := by
    have := mul_lt_mul_of_pos_left hρr hr
    rwa [mul_inv_cancel₀ hr.ne'] at this
  have hs : Summable fun n => F.treeCoeff R n * ρ ^ n := by
    refine Summable.of_nonneg_of_le
      (fun n => mul_nonneg (F.treeCoeff_nonneg R n) (pow_nonneg hρ.le n)) (fun n => ?_)
      ((summable_geometric_of_lt_one (by positivity) hlt).mul_left K)
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h n) (pow_nonneg hρ.le n)
  have hf : HasFPowerSeriesOnBall (fun z => F.treeFunction z R)
      (FormalMultilinearSeries.ofScalars ℂ fun n => (F.treeCoeff R n : ℂ)) 0
      (ENNReal.ofReal ρ) :=
    { r_le := by
        refine FormalMultilinearSeries.le_radius_of_summable_norm _ ?_
        simpa only [FormalMultilinearSeries.ofScalars_norm, Complex.norm_real,
          Real.norm_of_nonneg (F.treeCoeff_nonneg R _), Real.coe_toNNReal _ hρ.le] using hs
      r_pos := ENNReal.ofReal_pos.2 hρ
      hasSum := fun {y} hy => by
        rw [Metric.eball_ofReal, mem_ball_zero_iff] at hy
        simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add]
        exact (Summable.of_norm_bounded hs (norm_treeCoeff_mul_pow_le hy.le R)).hasSum }
  exact hf.analyticAt_of_mem (by rwa [Metric.eball_ofReal, mem_ball_zero_iff])

variable [DecidableEq V] (hF : F.leastSolution = 1)
include hF

/-- **Height zero, the sizes.** In a system that finishes there are `r < 1` and `K` with
`a_n(R) ≤ K rⁿ` at every rule `R` of height zero and every `n`. Here `a_n(R)` is the `n`-th
coefficient of the tree function at `R`. -/
theorem exists_geometric_treeCoeff_of_ruleHeight_eq_zero :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ K : ℝ, ∀ R, ruleHeight F.meanMatrix R = 0 →
      ∀ n, F.treeCoeff R n ≤ K * r ^ n := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨1 / 2, by norm_num, by norm_num, 0, fun R => hV.elim R⟩
  refine exists_geometric_treeCoeff_of_closed (isProbabilistic_of_leastSolution_eq_one F hF)
    (N := {R | ruleHeight F.meanMatrix R = 0}) (fun R hR k hk S hS => ?_)
    (spectralRadius_blockOn_lt_one_of_finishing hF fun C hC c hc h0 =>
      notMem_of_ruleHeight_eq_zero F.meanMatrix_nonneg h0 hC hc)
  exact Nat.le_zero.1 (forwardClosed_ruleHeight_le F.meanMatrix_nonneg 0 R (le_of_eq hR) S
    ((F.meanMatrix_pos_iff R S).2 ⟨k, hk, hS⟩))

omit [DecidableEq V] in
/-- In a system that finishes the tree function is one at `1`. -/
theorem treeFunction_one_eq_one (R : V) : F.treeFunction 1 R = 1 := by
  simp only [treeFunction, one_pow, mul_one]
  rw [← Complex.ofReal_tsum, tsum_treeCoeff_eq_one hF, Complex.ofReal_one]

/-- **Height zero, the difference quotients.** In a system that finishes there are functions `g_R`
with `y_R(1 − s) = 1 + s g_R(s)` for every `s`, analytic at `0` at the rules of height zero. Here
`y` is the tree function. -/
theorem exists_analyticAt_treeFunction_one_sub :
    ∃ g : V → ℂ → ℂ, (∀ R, ruleHeight F.meanMatrix R = 0 → AnalyticAt ℂ (g R) 0) ∧
      ∀ R s, F.treeFunction (1 - s) R = 1 + s * g R s := by
  obtain ⟨r, hr0, hr1, K, hK⟩ := exists_geometric_treeCoeff_of_ruleHeight_eq_zero hF
  refine ⟨fun R => dslope (fun s => F.treeFunction (1 - s) R) 0, fun R hR => ?_, fun R s => ?_⟩
  · have h1 : AnalyticAt ℂ (fun z => F.treeFunction z R) (1 - 0) :=
      analyticOnNhd_treeFunction_of_geometric hr0 (hK R hR) _ (by
        rw [sub_zero, mem_ball_zero_iff, norm_one]
        exact (one_lt_inv₀ hr0).2 hr1)
    have h2 : AnalyticAt ℂ (fun s => F.treeFunction (1 - s) R) 0 :=
      h1.comp (f := fun s : ℂ => 1 - s) (analyticAt_const.sub analyticAt_id)
    obtain ⟨p, hp⟩ := h2
    exact hp.has_fpower_series_dslope_fslope.analyticAt
  · have h := sub_smul_dslope (fun s => F.treeFunction (1 - s) R) 0 s
    simp only [sub_zero, smul_eq_mul, treeFunction_one_eq_one hF R] at h
    rw [h]
    ring

/-- **Height zero, the values at one.** In a system that finishes let `y_R(1 − s) = 1 + s g_R(s)`
with `g_R` analytic at `0` at the rules of height zero. Then at every rule `R` of height zero
`g_R(0) = Σ_{h(S) = 0} M(R, S) g_S(0) − 1`. Here `M` is the mean matrix and `h` the height of a
rule. -/
theorem apply_zero_eq_of_treeFunction_one_sub {g : V → ℂ → ℂ}
    (hg : ∀ R, ruleHeight F.meanMatrix R = 0 → AnalyticAt ℂ (g R) 0)
    (hy : ∀ R s, F.treeFunction (1 - s) R = 1 + s * g R s) {R : V}
    (hR : ruleHeight F.meanMatrix R = 0) :
    g R 0 = ∑ S, (F.meanMatrix R S : ℂ) *
      (if ruleHeight F.meanMatrix S = 0 then g S 0 else 0) - 1 := by
  set κ : ℂ → V → ℂ := fun s S => if ruleHeight F.meanMatrix S = 0 then g S s else 0 with hκ
  have hκc : ContinuousAt κ 0 := continuousAt_pi.2 fun S => by
    by_cases hS : ruleHeight F.meanMatrix S = 0
    · simpa only [hκ, if_pos hS] using (hg S hS).continuousAt
    · simpa only [hκ, if_neg hS] using continuousAt_const
  have hT : ContinuousAt (fun s : ℂ => F.taylorRemainder 1 s (κ s) R) 0 :=
    ContinuousAt.comp (f := fun s : ℂ => (s, κ s)) (x := 0)
      (g := fun q : ℂ × (V → ℂ) => F.taylorRemainder 1 q.1 q.2 R)
      (analyticAt_taylorRemainder F 1 R (0, κ 0)).continuousAt (continuousAt_id.prodMk hκc)
  have hsum : ContinuousAt (fun s : ℂ => ∑ S, (F.meanMatrix R S : ℂ) * κ s S) 0 :=
    tendsto_finsetSum _ fun S _ => tendsto_const_nhds.mul ((continuousAt_pi.1 hκc) S)
  have hrhs : ContinuousAt (fun s : ℂ => (1 - s) * (∑ S, (F.meanMatrix R S : ℂ) * κ s S +
      s * F.taylorRemainder 1 s (κ s) R) - 1) 0 :=
    ((continuousAt_const.sub continuousAt_id).mul
      (hsum.add (continuousAt_id.mul hT))).sub continuousAt_const
  have hlim : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  have heq : ∀ᶠ x : ℝ in 𝓝[>] 0, (1 - (x : ℂ)) * (∑ S, (F.meanMatrix R S : ℂ) * κ x S +
      x * F.taylorRemainder 1 x (κ x) R) - 1 = g R x := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with x hx
    have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx.1.ne'
    have hz : ‖(1 : ℂ) - x‖ ≤ 1 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.2 hx.2.le)]
      linarith [hx.1]
    have h1 := congrFun (treeFunction_eq_and_norm_le_one hF hz).1 R
    have h2 : F.evalComplex (F.treeFunction (1 - x)) R =
        F.evalComplex (fun S => 1 + (x : ℂ) * κ x S) R :=
      evalComplex_congr_of_meanMatrix_pos fun S hS => by
        have hS0 : ruleHeight F.meanMatrix S = 0 := Nat.le_zero.1
          (forwardClosed_ruleHeight_le F.meanMatrix_nonneg 0 R hR.le S hS)
        simp only [hκ, if_pos hS0, hy]
    rw [Pi.smul_apply, smul_eq_mul, h2,
      evalComplex_one_add_mul (isProbabilistic_of_leastSolution_eq_one F hF), hy] at h1
    apply mul_left_cancel₀ hx0
    linear_combination -h1
  have h := tendsto_nhds_unique (((hrhs.tendsto.comp hlim).congr' heq))
    ((hg R hR).continuousAt.tendsto.comp hlim)
  rw [← h]
  simp [hκ]

/-- **Height zero, the constant.** In a system that finishes let `c` solve the recursion of the size
constant and `y_R(1 − s) = 1 + s g_R(s)` at every rule `R` and every `s`, `y` the tree function,
with `g_R` analytic at `0` at the rules of height zero. Then `g_R(0) = −c_R` there. -/
theorem apply_zero_eq_neg_of_isSizeConstant {u v : Set V → V → ℝ} {c : V → ℝ}
    (hc : IsSizeConstant F u v c) {g : V → ℂ → ℂ}
    (hg : ∀ R, ruleHeight F.meanMatrix R = 0 → AnalyticAt ℂ (g R) 0)
    (hy : ∀ R s, F.treeFunction (1 - s) R = 1 + s * g R s) {R : V}
    (hR : ruleHeight F.meanMatrix R = 0) : g R 0 = -(c R : ℂ) := by
  set d : V → ℂ := fun S => if ruleHeight F.meanMatrix S = 0 then g S 0 + c S else 0 with hd
  have hfix : ∀ S, ruleHeight F.meanMatrix S = 0 →
      d S = ∑ T, (F.meanMatrix S T : ℂ) * d T := fun S hS => by
    have h1 := apply_zero_eq_of_treeFunction_one_sub hF hg hy hS
    have h2 := congrArg (fun x : ℝ => (x : ℂ)) (hc.height_zero S hS)
    simp only [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_sum] at h2
    rw [hd]
    simp only [if_pos hS]
    rw [h1, h2, ← add_assoc, sub_add_cancel, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T _ => ?_
    split_ifs <;> push_cast <;> ring
  have h0 := eq_zero_of_le_mulVec_of_finishing hF
    (N := {S | ruleHeight F.meanMatrix S = 0}) (d := fun S => ‖d S‖)
    (fun C hC S hS h => notMem_of_ruleHeight_eq_zero F.meanMatrix_nonneg h hC hS)
    (fun S => norm_nonneg _) (fun S hS => by
      have hS' : ¬ ruleHeight F.meanMatrix S = 0 := hS
      simp only [hd, if_neg hS', norm_zero])
    (fun S hS => by
      calc ‖d S‖ = ‖∑ T, (F.meanMatrix S T : ℂ) * d T‖ := by rw [← hfix S hS]
        _ ≤ ∑ T, ‖(F.meanMatrix S T : ℂ) * d T‖ := norm_sum_le _ _
        _ = (F.meanMatrix *ᵥ fun T => ‖d T‖) S := Finset.sum_congr rfl fun T _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (F.meanMatrix_nonneg S T)])
  have h1 : d R = 0 := norm_eq_zero.1 (congrFun h0 R)
  simp only [hd, if_pos hR] at h1
  exact eq_neg_of_add_eq_zero_left h1

/-- **Height zero, the form at one.** In a system that finishes let `c` solve the recursion of the
size constant. Every rule of height zero has the form at one with the constant `c`. -/
theorem hasSeriesAtOne_of_ruleHeight_eq_zero {u v : Set V → V → ℝ} {c : V → ℝ}
    (hc : IsSizeConstant F u v c) {R : V} (hR : ruleHeight F.meanMatrix R = 0) :
    F.HasSeriesAtOne c R := by
  obtain ⟨g, hg, hy⟩ := exists_analyticAt_treeFunction_one_sub hF
  refine ⟨g R, hg R hR, apply_zero_eq_neg_of_isSizeConstant hF hc hg hy hR, 1, one_pos,
    fun z _ _ => ?_⟩
  rw [hR, Complex.dyadicRoot_zero_left, ← hy R (1 - z), sub_sub_cancel]

end MonotonePolySystem
