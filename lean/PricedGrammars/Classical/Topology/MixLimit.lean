/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The divergence of the square root, and the limit of a mixture with a vanishing base weight

The square root tends to `+∞` along `atTop`: a level growing like `√(ln N)` or `√m`
eventually exceeds any bound. For real sequences `k_n ≥ 0` with `k_n/n → t > 0` and `m̂_n → L`, and
a mass `a > 0`, the mixture `(k_n·m̂_n + a·b)/(k_n + a)` tends to `L`, and its distance to `m̂_n` is
`o(1/√n)`.

## Main results

* `Real.tendsto_sqrt_atTop_atTop` — `Real.sqrt x → ∞` as `x → ∞`.
* `Real.tendsto_mix_of_tendsto_div` — the mixture tends to `L`, at distance `o(1/√n)` from
  `m̂_n`.

## Modeling decisions

* All quantities are real sequences indexed by `ℕ`; `b` is an arbitrary real.
* `Real.sqrt` is read on all of `ℝ` (where it is `0` on the negative reals); only its behaviour
  at `+∞` matters, so the convention below zero plays no role.

## Scope

* The mixture limit is a single statement along `atTop`; no rate beyond `o(1/√n)` is given.
* No rate of divergence of the square root is given.

## Tags

limit, mixture, real sequences, square root, divergence

-/

@[expose] public section

/-! ### The divergence of the square root -/

section

open Filter Set

open scoped Topology ENNReal NNReal

namespace Real

/-- `Real.sqrt` tends to `+∞` along `atTop`. -/
theorem tendsto_sqrt_atTop_atTop : Tendsto Real.sqrt atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun b => ⟨b ^ 2, fun x hx => ?_⟩
  calc b ≤ |b| := le_abs_self b
    _ = Real.sqrt (b ^ 2) := (Real.sqrt_sq_eq_abs b).symm
    _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hx

end Real

end
section

namespace Real

section

open Filter Topology

/-- **The mixture with a vanishing base weight.** For real sequences with `k_n ≥ 0`,
`k_n/n → t > 0` and `m̂_n → L`, and a mass `a > 0`, the mixture `(k_n·m̂_n + a·b)/(k_n + a)`
tends to `L`, and its distance to `m̂_n` is `o(1/√n)`. -/
theorem tendsto_mix_of_tendsto_div {k mh : ℕ → ℝ} {t L a b : ℝ} (ht : 0 < t) (ha : 0 < a)
    (hk0 : ∀ n, 0 ≤ k n) (hk : Tendsto (fun n : ℕ => k n / n) atTop (𝓝 t))
    (hm : Tendsto mh atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => Real.sqrt n * ((k n * mh n + a * b) / (k n + a) - mh n)) atTop
        (𝓝 0) ∧
      Tendsto (fun n : ℕ => (k n * mh n + a * b) / (k n + a)) atTop (𝓝 L) := by
  have hs : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop_atTop.comp tendsto_natCast_atTop_atTop)
  have hd : Tendsto (fun n : ℕ => (k n + a) / n) atTop (𝓝 t) := by
    have h := hk.add (tendsto_const_div_atTop_nhds_zero_nat a)
    rw [add_zero] at h
    exact h.congr fun n => (add_div _ _ _).symm
  have h1 : Tendsto (fun n : ℕ => a * (b - mh n) * ((k n + a) / n)⁻¹ * (Real.sqrt n)⁻¹) atTop
      (𝓝 (a * (b - L) * t⁻¹ * 0)) :=
    ((tendsto_const_nhds.mul (tendsto_const_nhds.sub hm)).mul (hd.inv₀ ht.ne')).mul hs
  rw [mul_zero] at h1
  have key : ∀ᶠ n : ℕ in atTop, a * (b - mh n) * ((k n + a) / n)⁻¹ * (Real.sqrt n)⁻¹ =
      Real.sqrt n * ((k n * mh n + a * b) / (k n + a) - mh n) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
    have hka : 0 < k n + a := by linarith [hk0 n]
    have hss : (n : ℝ) = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt hn'.le).symm
    generalize Real.sqrt (n : ℝ) = r at hss hsq ⊢
    generalize (n : ℝ) = x at hss ⊢
    subst hss
    field_simp
    ring
  have h2 := h1.congr' key
  refine ⟨h2, ?_⟩
  have h3 := hm.add (h2.mul hs)
  rw [zero_mul, add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hsq : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hn)).ne'
  field_simp
  ring

end

end Real

end
