/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# A `1 / m` law along a proportional time change

If `m · x m → g` uniformly, with `g` bounded, and the times `k n` grow proportionally,
`k n / n → κ > 0`, then `n · x (k n) → g / κ` uniformly. A time `n − N + m n` with `m n / n → λ`
grows proportionally, at the rate `1 + λ`.

## Main results

* `tendstoUniformly_natCast_mul_comp` — `m · x m → g` uniformly (`g` bounded) and
  `k n / n → κ > 0`: `n · x (k n) → g / κ` uniformly.
* `tendsto_natCast_sub_add_div` — `m n / n → λ`: `(n − N + m n) / n → 1 + λ`.

## Modeling decisions

* Real sequences indexed by `ℕ`; uniform convergence is over an arbitrary index type `ι`, in
  the metric of `ℝ`.

## Scope

* Proportional time changes only; no rate of convergence is given.

## Tags

uniform convergence, time change, real sequences
-/

@[expose] public section

noncomputable section

open Filter Topology

/-- **A uniform `1 / m` law along a proportional time change.** If `m · x m → g` uniformly, with
`g` bounded, and `k n / n → κ > 0`, then `n · x (k n) → g / κ` uniformly. -/
theorem tendstoUniformly_natCast_mul_comp {ι : Type*} {x : ℕ → ι → ℝ} {g : ι → ℝ} {G : ℝ}
    (hg : ∀ i, |g i| ≤ G) (hx : TendstoUniformly (fun (m : ℕ) i => (m : ℝ) * x m i) g atTop)
    {k : ℕ → ℕ} {κ : ℝ} (hκ : 0 < κ) (hk : Tendsto (fun n : ℕ => (k n : ℝ) / n) atTop (𝓝 κ)) :
    TendstoUniformly (fun (n : ℕ) i => (n : ℝ) * x (k n) i) (fun i => g i / κ) atTop := by
  have hkR : Tendsto (fun n : ℕ => (k n : ℝ)) atTop atTop := by
    have h : Tendsto (fun n : ℕ => (k n : ℝ) / n * n) atTop atTop :=
      Tendsto.pos_mul_atTop hκ hk tendsto_natCast_atTop_atTop
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hn)
    field_simp
  have hkinf : Tendsto k atTop atTop := tendsto_natCast_atTop_iff.1 hkR
  have hr : Tendsto (fun n : ℕ => (n : ℝ) / k n) atTop (𝓝 κ⁻¹) :=
    (hk.inv₀ hκ.ne').congr fun n => by rw [inv_div]
  set G₁ := |G| + 1 with hG₁
  have hG₁0 : 0 < G₁ := by positivity
  have hgG : ∀ i, |g i| ≤ G₁ := fun i => (hg i).trans ((le_abs_self G).trans (by linarith))
  rw [Metric.tendstoUniformly_iff] at hx ⊢
  intro ε hε
  have hκ1 : 0 < κ⁻¹ + 1 := by positivity
  have h1 := hr.eventually (Metric.ball_mem_nhds κ⁻¹ (show 0 < ε / (4 * G₁) by positivity))
  have h2 := hr.eventually (gt_mem_nhds (show κ⁻¹ < κ⁻¹ + 1 by linarith))
  have h3 := hkinf.eventually (hx (ε / (4 * (κ⁻¹ + 1))) (by positivity))
  filter_upwards [h1, h2, h3, hkinf.eventually (eventually_ge_atTop 1)] with n hn1 hn2 hn3 hn4 i
  have hkn : (k n : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hn4)
  have hrn0 : 0 ≤ (n : ℝ) / k n := by positivity
  rw [Real.dist_eq] at hn1 ⊢
  have hx3 := hn3 i
  rw [Real.dist_eq] at hx3
  have e : (n : ℝ) * x (k n) i = (n : ℝ) / k n * ((k n : ℝ) * x (k n) i) := by
    field_simp
  rw [e]
  have e2 : g i / κ - (n : ℝ) / k n * ((k n : ℝ) * x (k n) i) =
      (κ⁻¹ - (n : ℝ) / k n) * g i + (n : ℝ) / k n * (g i - (k n : ℝ) * x (k n) i) := by
    rw [div_eq_mul_inv]; ring
  rw [e2]
  calc |(κ⁻¹ - (n : ℝ) / k n) * g i + (n : ℝ) / k n * (g i - (k n : ℝ) * x (k n) i)|
      ≤ |κ⁻¹ - (n : ℝ) / k n| * |g i| + (n : ℝ) / k n * |g i - (k n : ℝ) * x (k n) i| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hrn0]
    _ ≤ ε / (4 * G₁) * G₁ + (κ⁻¹ + 1) * (ε / (4 * (κ⁻¹ + 1))) := by
        gcongr
        · rw [abs_sub_comm]; exact hn1.le
        · exact hgG i
    _ = ε / 2 := by field_simp; ring
    _ < ε := by linarith

/-- A time `n − N + m n` with `m n / n → λ` is asymptotically `(1 + λ) n`. -/
theorem tendsto_natCast_sub_add_div {m : ℕ → ℕ} {lam : ℝ}
    (hm : Tendsto (fun n : ℕ => (m n : ℝ) / n) atTop (𝓝 lam)) (N : ℕ) :
    Tendsto (fun n : ℕ => ((n - N + m n : ℕ) : ℝ) / n) atTop (𝓝 (1 + lam)) := by
  have h : Tendsto (fun n : ℕ => 1 - (N : ℝ) / n + (m n : ℝ) / n) atTop (𝓝 (1 - 0 + lam)) :=
    (tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (N : ℝ))).add hm
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hnN : N ≤ n := le_of_max_le_left hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 (le_of_max_le_right hn))
  rw [Nat.cast_add, Nat.cast_sub hnN]
  field_simp

end
