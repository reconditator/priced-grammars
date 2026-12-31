/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Limits on the real axis of holomorphic functions with nonnegative real part

If holomorphic functions on a disc about zero have nonnegative real parts and bounded values at
zero, and converge at every real point of the disc to a real function, that function is
real-analytic at zero.

## Main results

* `Complex.analyticAt_of_tendsto_of_re_nonneg` — the statement.

## Modeling decisions

* The functions are `ℂ → ℂ`, differentiable on the open ball; the limit is taken at real points
  only, and is a function `ℝ → ℝ`.
* The Taylor coefficients at zero are bounded uniformly by the Borel–Carathéodory theorem and
  Cauchy's estimate; the coefficients of the limit are their limits along an ultrafilter.

## Scope

Nothing is said of convergence at points off the real axis.

## Tags

holomorphic function, positive real part, Taylor coefficient, real-analytic, limit
-/

@[expose] public section

open Filter Topology Metric

namespace Complex

/-- **A limit on the real axis of holomorphic functions with nonnegative real part is real-analytic
at zero**: the functions are holomorphic on a disc about zero, their values at zero are bounded, and
they converge at every real point of the disc. -/
theorem analyticAt_of_tendsto_of_re_nonneg {f : ℕ → ℂ → ℂ} {r M : ℝ} (hr : 0 < r)
    (hf : ∀ n, DifferentiableOn ℂ (f n) (ball 0 r))
    (hre : ∀ n, ∀ z ∈ ball (0 : ℂ) r, 0 ≤ (f n z).re)
    (h0 : ∀ n, ‖f n 0‖ ≤ M) {g : ℝ → ℝ}
    (hg : ∀ x : ℝ, |x| < r → Tendsto (fun n => f n x) atTop (𝓝 (g x : ℂ))) :
    AnalyticAt ℝ g 0 := by
  have hr2 : 0 < r / 2 := by positivity
  obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ∀ z ∈ closedBall (0 : ℂ) (r / 2), ‖f n z‖ ≤ C := by
    have hM : 0 ≤ M := (norm_nonneg _).trans (h0 0)
    refine ⟨2 * 1 * (r / 2) / (r - r / 2) + M * (r + r / 2) / (r - r / 2), by
      have : 0 < r - r / 2 := by linarith
      positivity, fun n z hz => ?_⟩
    have hz' : ‖z‖ ≤ r / 2 := by simpa using hz
    have h := borelCaratheodory (M := 1) (f := fun w => -f n w) one_pos (hf n).neg
      (fun w hw => by
        have := hre n w hw
        simp only [Set.mem_ofPred_eq, neg_re]
        linarith) hr (z := z) (by simpa using hz'.trans_lt (by linarith))
    rw [norm_neg, norm_neg] at h
    refine h.trans (add_le_add ?_ ?_)
    · gcongr
      linarith
    · gcongr
      · linarith
      · exact h0 n
  set a : ℕ → ℕ → ℂ := fun n k => (k.factorial : ℂ)⁻¹ * iteratedDeriv k (f n) 0
  have ha : ∀ n k, ‖a n k‖ ≤ C / (r / 2) ^ k := fun n k => by
    have h := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (f := f n) (c := 0) k hr2
      (((hf n).mono (closedBall_subset_ball (by linarith))).diffContOnCl_ball le_rfl)
      (fun z hz => hC n z (sphere_subset_closedBall hz))
    rw [norm_mul, norm_inv, norm_natCast, inv_mul_le_iff₀ (by exact_mod_cast k.factorial_pos),
      ← mul_div_assoc]
    exact h
  have hsum : ∀ n, ∀ z ∈ ball (0 : ℂ) r, HasSum (fun k => a n k * z ^ k) (f n z) := fun n z hz => by
    have h := hasSum_taylorSeries_on_ball (hf n) hz
    simpa only [sub_zero, smul_eq_mul, a, mul_assoc, mul_left_comm, mul_comm] using h
  set U : Ultrafilter ℕ := hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact hyperfilter_le_cofinite
  have hb : ∀ k, ∃ b : ℂ, ‖b‖ ≤ C / (r / 2) ^ k ∧ Tendsto (fun n => a n k) U (𝓝 b) := fun k => by
    obtain ⟨b, hb, h⟩ := (isCompact_closedBall (0 : ℂ) (C / (r / 2) ^ k)).ultrafilter_le_nhds'
      (U.map fun n => a n k) (Ultrafilter.mem_map.2 (Filter.univ_mem' fun n => by
        simpa using ha n k))
    exact ⟨b, by simpa using hb, h⟩
  choose b hb hbt using hb
  have hq : ∀ {x : ℝ}, 0 ≤ x → x ≤ r / 4 → ∀ k, C / (r / 2) ^ k * x ^ k ≤ C * (1 / 2) ^ k := by
    intro x hx hx4 k
    rw [div_mul_eq_mul_div, mul_div_assoc, ← div_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ k) hC0
    rw [div_le_iff₀ hr2]
    linarith
  have hgeo : Summable fun k : ℕ => C * (1 / 2 : ℝ) ^ k :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C
  set F : ℂ → ℂ := fun z => ∑' k, b k * z ^ k
  have hF : DifferentiableOn ℂ F (ball 0 (r / 4)) := by
    refine differentiableOn_tsum_of_summable_norm hgeo (fun k => by fun_prop) isOpen_ball
      fun k z hz => ?_
    rw [norm_mul, norm_pow]
    exact (mul_le_mul_of_nonneg_right (hb k) (by positivity)).trans
      (hq (norm_nonneg z) (by simpa using (mem_ball_zero_iff.1 hz).le) k)
  have hFa : AnalyticAt ℂ F 0 := hF.analyticAt (ball_mem_nhds _ (by positivity))
  have hgF : ∀ x : ℝ, |x| < r / 4 → (g x : ℂ) = F x := fun x hx => by
    have hx' : ‖(x : ℂ)‖ < r / 4 := by rwa [norm_real]
    refine tendsto_nhds_unique ((hg x (by linarith)).mono_left hU) ?_
    have h := tendsto_tsum_of_dominated_convergence (𝓕 := (U : Filter ℕ)) hgeo
      (f := fun n k => a n k * (x : ℂ) ^ k) (g := fun k => b k * (x : ℂ) ^ k)
      (fun k => (hbt k).mul_const _) (Eventually.of_forall fun n k => by
        rw [norm_mul, norm_pow]
        exact (mul_le_mul_of_nonneg_right (ha n k) (by positivity)).trans
          (hq (norm_nonneg _) hx'.le k))
    refine h.congr fun n => ?_
    exact (hsum n x (mem_ball_zero_iff.2 (hx'.trans (by linarith)))).tsum_eq
  have hcomp : AnalyticAt ℝ (fun x : ℝ => (F x).re) 0 := by
    have h1 : AnalyticAt ℝ F ((ofRealCLM : ℝ →L[ℝ] ℂ) 0) := by
      rw [map_zero]
      exact hFa.restrictScalars
    exact (reCLM.analyticAt _).comp (h1.comp (ofRealCLM.analyticAt 0))
  refine hcomp.congr ?_
  filter_upwards [(continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually
    (gt_mem_nhds (show (0 : ℝ) < r / 4 by positivity))] with x hx
  rw [← hgF x hx, ofReal_re]

end Complex
