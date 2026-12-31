/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.Bound
import Mathlib.Tactic.LinearCombination

/-!
# A harmonic mean with one loop

A positive number `y` is a weighted harmonic mean of a loop `h + c·y`, of weight `1 − ρ`, and a
rest `E`, of weight `ρ`:

`1/y = (1 − ρ)/(h + c·y) + ρ/E`.

This is a quadratic equation for `y`. Its positive root is written out, and its size when the weight
of the rest vanishes, `ρ → 0`, depends on the number `c` of copies of `y` in the loop. For `c = 1`
the root has the size of `√(hE/ρ)`; for `c > 1` it has the size of `E/ρ`.

## Main results

* `HarmonicLoop.eq_root_of_linear` — for `c = 1`,
  `y = ((E − h) + √((E − h)² + 4hE/ρ))/2`.
* `HarmonicLoop.tendsto_sqrt_mul_of_linear` — for `c = 1`, `√ρ·y → √(hE)` as `ρ → 0`, for `h` and
  `E` that tend to limits, zero allowed.
* `HarmonicLoop.sub_sqrt_bounds_of_linear`, `HarmonicLoop.tendsto_sub_sqrt_of_linear` — for `c = 1`,
  `y − √(hE/ρ) − (E − h)/2` is between `0` and `(E − h)²/(8√(hE/ρ))`; so `y − √(hE/ρ) → (E − h)/2`
  as `ρ → 0`, for `h` and `E` that tend to positive limits.
* `HarmonicLoop.tendsto_rest_div_sqrt_of_linear` — for `c = 1`, the part `ρ·y/E` of the rest is
  asymptotic to `√(ρh/E)` as `ρ → 0`, for `h` and `E` that tend to positive limits.
* `HarmonicLoop.max_div_four_le`, `HarmonicLoop.le_two_mul_max` — for `c = 1`, `y` is
  between a quarter of and twice `max(E, min(E/ρ, √(hE/ρ)))`, whatever the sizes of `h` and `E`.
* `HarmonicLoop.eq_root_of_branching` — for `c > 0`, the positive root of
  `cρ·y² − (E(c − 1 + ρ) − ρh)·y − hE = 0`.
* `HarmonicLoop.mul_div_le_of_branching`, `HarmonicLoop.le_div` — for `c ≥ 1`,
  `((c − 1)/c)·(E/ρ) ≤ y`; for `c ≥ 0` and `ρ ≤ 1`, `y ≤ E/ρ`.
* `HarmonicLoop.tendsto_mul_of_branching` — for `c > 1`, `ρ·y → ((c − 1)/c)·E` as `ρ → 0`, for `h`
  and `E` that tend to limits, that of `E` not negative.
* `HarmonicLoop.tendsto_rest_of_branching` — for `c > 1`, `ρ·y/E → (c − 1)/c` as `ρ → 0`, for `h`
  and `E` that tend to limits, that of `E` positive.

## Modeling decisions

* The equation is a hypothesis on a given positive `y`; the number `c` is real.
* The limits are taken along any filter, `ρ`, `h`, `E` and `y` depending on the parameter.

## Scope

* One equation; systems are not treated in this module.
* The constants `1/4` and `2` are not claimed to be the best ones.
* For `c = 1` two terms of the expansion of `y` in `√ρ` are given, for `c > 1` one.

## Tags

harmonic mean, quadratic equation, loop, asymptotics
-/

@[expose] public section

open Filter Topology

namespace HarmonicLoop

variable {ρ E h c y : ℝ}

/-- The equation of a loop and a rest without denominators: for `E, h, y > 0` and `c ≥ 0`,
`1/y = (1 − ρ)/(h + c·y) + ρ/E` gives `cρ·y² − (E(c − 1 + ρ) − ρh)·y − hE = 0`. -/
lemma quadratic (hE : 0 < E) (hh : 0 < h) (hc : 0 ≤ c) (hy : 0 < y)
    (heq : y⁻¹ = (1 - ρ) * (h + c * y)⁻¹ + ρ * E⁻¹) :
    c * ρ * y ^ 2 - (E * (c - 1 + ρ) - ρ * h) * y - h * E = 0 := by
  have h1 : h + c * y ≠ 0 := by positivity
  field_simp at heq
  linear_combination -heq

/-- The value is at most the rest over its weight: `y ≤ E/ρ`. Here `y` solves
`1/y = (1 − ρ)/(h + c·y) + ρ/E` with `y, h, E > 0`, `c ≥ 0` and `0 < ρ ≤ 1`. -/
lemma le_div (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hE : 0 < E) (hh : 0 < h) (hc : 0 ≤ c) (hy : 0 < y)
    (heq : y⁻¹ = (1 - ρ) * (h + c * y)⁻¹ + ρ * E⁻¹) : y ≤ E / ρ := by
  have h1 : 0 ≤ (1 - ρ) * (h + c * y)⁻¹ :=
    mul_nonneg (sub_nonneg.2 hρ1) (inv_nonneg.2 (by positivity))
  have h2 : (E / ρ)⁻¹ ≤ y⁻¹ := by
    rw [inv_div, div_eq_mul_inv]
    linarith
  exact (inv_le_inv₀ (by positivity) hy).1 h2

/-- **The value at a loop with `c` copies, from below**: for `c ≥ 1` it is at least
`((c − 1)/c)·(E/ρ)`. Here `y` solves `1/y = (1 − ρ)/(h + c·y) + ρ/E` with `y, h, E, ρ > 0`. -/
lemma mul_div_le_of_branching (hρ : 0 < ρ) (hE : 0 < E) (hh : 0 < h) (hc : 1 ≤ c)
    (hy : 0 < y) (heq : y⁻¹ = (1 - ρ) * (h + c * y)⁻¹ + ρ * E⁻¹) :
    (c - 1) / c * (E / ρ) ≤ y := by
  have hc0 : 0 < c := by linarith
  have h1 : (1 - ρ) * (h + c * y)⁻¹ ≤ (c * y)⁻¹ := by
    refine (mul_le_of_le_one_left (by positivity) (by linarith)).trans ?_
    exact inv_anti₀ (by positivity) (by linarith)
  have h2 : y⁻¹ ≤ (c * y)⁻¹ + ρ * E⁻¹ := by linarith
  rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
  field_simp at h2
  linarith

/-- **The value at a loop with one copy**: `y = ((E − h) + √((E − h)² + 4hE/ρ))/2`. Here `y` solves
`1/y = (1 − ρ)/(h + y) + ρ/E` with `y, h, E, ρ > 0`. -/
theorem eq_root_of_linear (hρ : 0 < ρ) (hE : 0 < E) (hh : 0 < h) (hy : 0 < y)
    (heq : y⁻¹ = (1 - ρ) * (h + y)⁻¹ + ρ * E⁻¹) :
    y = ((E - h) + √((E - h) ^ 2 + 4 * (h * E / ρ))) / 2 := by
  have key := quadratic (c := 1) hE hh zero_le_one hy (by rwa [one_mul])
  have h1 : y ^ 2 = (E - h) * y + h * E / ρ := by
    field_simp
    linarith
  have h2 : (E - h) ^ 2 + 4 * (h * E / ρ) = (2 * y - (E - h)) ^ 2 := by linear_combination -4 * h1
  have h3 : 0 ≤ 2 * y - (E - h) := by
    have : 0 < h * E / ρ := by positivity
    nlinarith
  rw [h2, Real.sqrt_sq h3]
  ring

/-- **The value at a loop with `c` copies**, `c > 0`: the positive root of
`cρ·y² − (E(c − 1 + ρ) − ρh)·y − hE = 0`, written out. Here `y` solves
`1/y = (1 − ρ)/(h + c·y) + ρ/E` with `y, h, E, ρ > 0`. -/
theorem eq_root_of_branching (hρ : 0 < ρ) (hE : 0 < E) (hh : 0 < h) (hc : 0 < c) (hy : 0 < y)
    (heq : y⁻¹ = (1 - ρ) * (h + c * y)⁻¹ + ρ * E⁻¹) :
    y = ((E * (c - 1 + ρ) - ρ * h) + √((E * (c - 1 + ρ) - ρ * h) ^ 2 + 4 * (c * ρ) * (h * E))) /
      (2 * (c * ρ)) := by
  have key := quadratic hE hh hc.le hy heq
  set b := E * (c - 1 + ρ) - ρ * h
  have h2 : b ^ 2 + 4 * (c * ρ) * (h * E) = (2 * (c * ρ) * y - b) ^ 2 := by
    linear_combination -4 * (c * ρ) * key
  have h3 : 0 ≤ 2 * (c * ρ) * y - b := by
    have h4 : 0 < h * E := by positivity
    have h5 : 0 < c * ρ := by positivity
    have h6 : (c * ρ * y - b) * y = h * E := by linear_combination key
    have h7 : 0 < c * ρ * y - b := pos_of_mul_pos_left (h6 ▸ h4) hy.le
    nlinarith [mul_pos h5 hy]
  rw [h2, Real.sqrt_sq h3]
  field_simp
  ring

/-- With one copy in the loop the value is greater than the rest: `E < y`. Here `y` solves
`1/y = (1 − ρ)/(h + y) + ρ/E` with `y, h, E > 0` and `0 < ρ < 1`. -/
lemma rest_lt_of_linear (hρ : 0 < ρ) (hρ1 : ρ < 1) (hE : 0 < E) (hh : 0 < h) (hy : 0 < y)
    (heq : y⁻¹ = (1 - ρ) * (h + y)⁻¹ + ρ * E⁻¹) : E < y := by
  have key : ρ * (y - E) * (y + h) = (1 - ρ) * h * E := by
    have := quadratic (c := 1) hE hh zero_le_one hy (by rwa [one_mul])
    linear_combination this
  by_contra hcon
  have h0 : 0 < 1 - ρ := by linarith
  have h1 : 0 < (1 - ρ) * h * E := by positivity
  have h2 : ρ * (y - E) * (y + h) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hρ.le (by linarith))
      (by positivity)
  linarith

/-- **The size of the value at a loop with one copy**, from below: it is at least a quarter of
`max(E, min(E/ρ, √(hE/ρ)))`. Here `y` solves `1/y = (1 − ρ)/(h + y) + ρ/E` with `y, h, E > 0` and
`0 < ρ < 1`. -/
theorem max_div_four_le (hρ : 0 < ρ) (hρ1 : ρ < 1) (hE : 0 < E) (hh : 0 < h) (hy : 0 < y)
    (heq : y⁻¹ = (1 - ρ) * (h + y)⁻¹ + ρ * E⁻¹) :
    max E (min (E / ρ) √(h * E / ρ)) / 4 ≤ y := by
  have key : ρ * (y - E) * (y + h) = (1 - ρ) * h * E := by
    have := quadratic (c := 1) hE hh zero_le_one hy (by rwa [one_mul])
    linear_combination this
  have hyE : E < y := rest_lt_of_linear hρ hρ1 hE hh hy heq
  rcases le_or_gt ρ (1 / 2) with hρ2 | hρ2
  swap
  · have h3 : E / ρ ≤ 2 * E := by
      rw [div_le_iff₀ hρ]
      nlinarith
    have h4 : max E (min (E / ρ) √(h * E / ρ)) ≤ 2 * E :=
      max_le (by linarith) ((min_le_left _ _).trans h3)
    linarith
  have hsq : √(h * E / ρ) ^ 2 * ρ = h * E := by
    rw [Real.sq_sqrt (by positivity)]; field_simp
  have hs0 := Real.sqrt_nonneg (h * E / ρ)
  set s := √(h * E / ρ)
  rw [div_le_iff₀ (by norm_num)]
  refine max_le (by linarith) ?_
  rcases le_total h y with hhy | hhy
  · refine (min_le_right _ _).trans ?_
    by_contra hcon
    push Not at hcon
    have : (y * 4) ^ 2 < s ^ 2 := by gcongr
    have e1 : ρ * (y * 4) ^ 2 < h * E := by rw [← hsq]; nlinarith
    have e2 : h * E ≤ 2 * ((1 - ρ) * h * E) := by nlinarith [mul_pos hh hE]
    have e3 : ρ * (y - E) * (y + h) ≤ ρ * (y * (2 * y)) := by
      rw [mul_assoc]; gcongr <;> linarith
    nlinarith [mul_pos hρ (mul_pos hy hy)]
  · refine (min_le_left _ _).trans ?_
    rw [div_le_iff₀ hρ]
    have e2 : h * E ≤ 2 * ((1 - ρ) * h * E) := by nlinarith [mul_pos hh hE]
    have e3 : ρ * (y - E) * (y + h) ≤ ρ * (y * (2 * h)) := by
      rw [mul_assoc]; gcongr <;> linarith
    have e4 : h * E ≤ h * (y * 4 * ρ) := by nlinarith
    exact le_of_mul_le_mul_left e4 hh

/-- **The size of the value at a loop with one copy**, from above: it is at most twice
`max(E, min(E/ρ, √(hE/ρ)))`. Here `y` solves `1/y = (1 − ρ)/(h + y) + ρ/E` with `y, h, E > 0` and
`0 < ρ < 1`. -/
theorem le_two_mul_max (hρ : 0 < ρ) (hρ1 : ρ < 1) (hE : 0 < E) (hh : 0 < h) (hy : 0 < y)
    (heq : y⁻¹ = (1 - ρ) * (h + y)⁻¹ + ρ * E⁻¹) :
    y ≤ 2 * max E (min (E / ρ) √(h * E / ρ)) := by
  have key : ρ * (y - E) * (y + h) = (1 - ρ) * h * E := by
    have := quadratic (c := 1) hE hh zero_le_one hy (by rwa [one_mul])
    linear_combination this
  have hyE : E < y := rest_lt_of_linear hρ hρ1 hE hh hy heq
  have hd : 0 < y - E := by linarith
  have hsq : √(h * E / ρ) ^ 2 * ρ = h * E := by
    rw [Real.sq_sqrt (by positivity)]; field_simp
  have hs0 := Real.sqrt_nonneg (h * E / ρ)
  set s := √(h * E / ρ)
  have u1 : y - E ≤ E / ρ := by
    rw [le_div_iff₀ hρ]
    have : h * ((y - E) * ρ) ≤ h * E := by
      nlinarith [mul_pos (mul_pos hρ hd) hy, mul_pos hρ (mul_pos hh hE)]
    exact le_of_mul_le_mul_left this hh
  have u2 : y - E ≤ s := by
    by_contra hcon
    push Not at hcon
    have : s ^ 2 < (y - E) ^ 2 := by gcongr
    have e1 : h * E < ρ * (y - E) ^ 2 := by rw [← hsq]; nlinarith
    have e3 : ρ * (y - E) ^ 2 ≤ ρ * (y - E) * (y + h) := by
      rw [pow_two, ← mul_assoc]; gcongr; linarith
    nlinarith [mul_pos hρ (mul_pos hh hE)]
  have u3 := le_min u1 u2
  have u4 := le_max_left E (min (E / ρ) s)
  have u5 := le_max_right E (min (E / ρ) s)
  linarith

section Limits

variable {ι : Type*} {l : Filter ι} {ρ E h y : ι → ℝ} {E₀ h₀ : ℝ}

/-- **The limit constant at a loop with one copy**: as the weight `ρ` of the rest tends to zero and
`h` and `E` tend to limits `h₀` and `E₀`, zero allowed, `√ρ·y` tends to `√(h₀E₀)`. Here `y` solves
`1/y = (1 − ρ)/(h + y) + ρ/E` at every parameter, with `y, h, E, ρ > 0`. -/
theorem tendsto_sqrt_mul_of_linear (hρ : ∀ i, 0 < ρ i) (hE : ∀ i, 0 < E i) (hh : ∀ i, 0 < h i)
    (hy : ∀ i, 0 < y i) (heq : ∀ i, (y i)⁻¹ = (1 - ρ i) * (h i + y i)⁻¹ + ρ i * (E i)⁻¹)
    (hρ0 : Tendsto ρ l (𝓝 0)) (hE0 : Tendsto E l (𝓝 E₀)) (hh0 : Tendsto h l (𝓝 h₀)) :
    Tendsto (fun i => √(ρ i) * y i) l (𝓝 √(h₀ * E₀)) := by
  have h1 : ∀ i, √(ρ i) * y i =
      (√(ρ i) * (E i - h i) + √(ρ i * (E i - h i) ^ 2 + 4 * (h i * E i))) / 2 := by
    intro i
    have e : ρ i * (E i - h i) ^ 2 + 4 * (h i * E i) =
        ρ i * ((E i - h i) ^ 2 + 4 * (h i * E i / ρ i)) := by
      have := (hρ i).ne'
      field_simp
    rw [e, Real.sqrt_mul (hρ i).le]
    conv_lhs => rw [eq_root_of_linear (hρ i) (hE i) (hh i) (hy i) (heq i)]
    ring
  have h2 := (((Real.continuous_sqrt.tendsto _).comp hρ0).mul (hE0.sub hh0)).add
    ((Real.continuous_sqrt.tendsto _).comp
      ((hρ0.mul ((hE0.sub hh0).pow 2)).add ((hh0.mul hE0).const_mul 4)))
  have h3 := h2.div_const 2
  refine (h3.congr fun i => (h1 i).symm).trans_eq ?_
  congr 1
  rw [Real.sqrt_zero, zero_mul, zero_mul, zero_add, zero_add,
    show (4 : ℝ) * (h₀ * E₀) = 2 ^ 2 * (h₀ * E₀) by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]
  ring

/-- The value at a loop with one copy exceeds `√(hE/ρ) + (E − h)/2` by at most
`(E − h)²/(8√(hE/ρ))`. Here `y` solves `1/y = (1 − ρ)/(h + y) + ρ/E` with `y, h, E, ρ > 0`. -/
lemma sub_sqrt_bounds_of_linear {ρ E h y : ℝ} (hρ : 0 < ρ) (hE : 0 < E) (hh : 0 < h) (hy : 0 < y)
    (heq : y⁻¹ = (1 - ρ) * (h + y)⁻¹ + ρ * E⁻¹) :
    0 ≤ y - √(h * E / ρ) - (E - h) / 2 ∧
      y - √(h * E / ρ) - (E - h) / 2 ≤ (E - h) ^ 2 / (8 * √(h * E / ρ)) := by
  have hs : 0 < √(h * E / ρ) := Real.sqrt_pos.2 (by positivity)
  have hsq : √(h * E / ρ) ^ 2 = h * E / ρ := Real.sq_sqrt (by positivity)
  have hroot := eq_root_of_linear hρ hE hh hy heq
  rw [← hsq] at hroot
  set s := √(h * E / ρ)
  have h1 : 2 * s ≤ √((E - h) ^ 2 + 4 * s ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (E - h)])
  have h2 : √((E - h) ^ 2 + 4 * s ^ 2) ≤ 2 * s + (E - h) ^ 2 / (4 * s) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h3 : (2 * s + (E - h) ^ 2 / (4 * s)) ^ 2 =
        (E - h) ^ 2 + 4 * s ^ 2 + ((E - h) ^ 2 / (4 * s)) ^ 2 := by
      field_simp
      ring
    rw [h3]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have h4 : (E - h) ^ 2 / (8 * s) = (E - h) ^ 2 / (4 * s) / 2 := by
    rw [div_div]
    congr 1
    ring
  rw [h4]
  constructor <;> linarith

/-- **The second term at a loop with one copy**: as the weight `ρ` of the rest tends to zero,
`y − √(hE/ρ)` tends to `(E₀ − h₀)/2`, for `h` and `E` that tend to positive limits `h₀` and `E₀`.
Here `y` solves `1/y = (1 − ρ)/(h + y) + ρ/E` at every parameter, with `y, h, E, ρ > 0`. -/
theorem tendsto_sub_sqrt_of_linear (hρ : ∀ i, 0 < ρ i) (hE : ∀ i, 0 < E i) (hh : ∀ i, 0 < h i)
    (hy : ∀ i, 0 < y i) (heq : ∀ i, (y i)⁻¹ = (1 - ρ i) * (h i + y i)⁻¹ + ρ i * (E i)⁻¹)
    (hρ0 : Tendsto ρ l (𝓝 0)) (hE0 : Tendsto E l (𝓝 E₀)) (hE₀ : 0 < E₀)
    (hh0 : Tendsto h l (𝓝 h₀)) (hh₀ : 0 < h₀) :
    Tendsto (fun i => y i - √(h i * E i / ρ i)) l (𝓝 ((E₀ - h₀) / 2)) := by
  have h1 : Tendsto (fun i => (E i - h i) ^ 2 * √(ρ i) / (8 * √(h i * E i))) l (𝓝 0) := by
    have h2 := (((hE0.sub hh0).pow 2).mul ((Real.continuous_sqrt.tendsto _).comp hρ0)).div
      (((Real.continuous_sqrt.tendsto _).comp (hh0.mul hE0)).const_mul 8)
      (mul_pos (by norm_num) (Real.sqrt_pos.2 (mul_pos hh₀ hE₀))).ne'
    rw [Real.sqrt_zero, mul_zero, zero_div] at h2
    exact h2
  have h3 : Tendsto (fun i => y i - √(h i * E i / ρ i) - (E i - h i) / 2) l (𝓝 0) := by
    refine squeeze_zero (fun i => (sub_sqrt_bounds_of_linear (hρ i) (hE i) (hh i) (hy i)
      (heq i)).1) (fun i => ?_) h1
    refine (sub_sqrt_bounds_of_linear (hρ i) (hE i) (hh i) (hy i) (heq i)).2.trans_eq ?_
    rw [Real.sqrt_div (mul_pos (hh i) (hE i)).le]
    have := (Real.sqrt_pos.2 (hρ i)).ne'
    have := (Real.sqrt_pos.2 (mul_pos (hh i) (hE i))).ne'
    field_simp
  have h4 := h3.add ((hE0.sub hh0).div_const 2)
  rw [zero_add] at h4
  exact h4.congr fun i => by ring

/-- **The part of the rest at a loop with one copy**: as the weight `ρ` of the rest tends to zero,
the part `ρ·y/E` of the rest in `1 = (1 − ρ)·y/(h + y) + ρ·y/E` is asymptotic to `√(ρh/E)`, for `h`
and `E` that tend to positive limits. Here `y` solves `1/y = (1 − ρ)/(h + y) + ρ/E` at every
parameter, with `y, h, E, ρ > 0`. -/
theorem tendsto_rest_div_sqrt_of_linear (hρ : ∀ i, 0 < ρ i) (hE : ∀ i, 0 < E i)
    (hh : ∀ i, 0 < h i) (hy : ∀ i, 0 < y i)
    (heq : ∀ i, (y i)⁻¹ = (1 - ρ i) * (h i + y i)⁻¹ + ρ i * (E i)⁻¹)
    (hρ0 : Tendsto ρ l (𝓝 0)) (hE0 : Tendsto E l (𝓝 E₀)) (hE₀ : 0 < E₀)
    (hh0 : Tendsto h l (𝓝 h₀)) (hh₀ : 0 < h₀) :
    Tendsto (fun i => ρ i * y i / E i / √(ρ i * h i / E i)) l (𝓝 1) := by
  have hne := (Real.sqrt_pos.2 (mul_pos hh₀ hE₀)).ne'
  have h1 := (tendsto_sqrt_mul_of_linear hρ hE hh hy heq hρ0 hE0 hh0).div
    ((Real.continuous_sqrt.tendsto _).comp (hh0.mul hE0)) hne
  rw [div_self hne] at h1
  refine h1.congr fun i => ?_
  have hEi := hE i
  have hρi := hρ i
  have hhi := hh i
  have h2 : √(ρ i * h i / E i) = √(ρ i) * √(h i * E i) / E i := by
    rw [← Real.sqrt_mul hρi.le, ← Real.sqrt_sq hEi.le, ← Real.sqrt_div (by positivity),
      Real.sqrt_sq hEi.le]
    congr 1
    field_simp
  have h3 : √(ρ i) * √(ρ i) = ρ i := Real.mul_self_sqrt hρi.le
  have h4 := (Real.sqrt_pos.2 hρi).ne'
  have h5 := (Real.sqrt_pos.2 (mul_pos hhi hEi)).ne'
  simp only [Pi.div_apply, Function.comp_apply]
  rw [h2]
  field_simp
  linear_combination (y i) * h3

/-- **The limit constant at a loop with several copies**: for `c > 1`, as the weight `ρ` of the rest
tends to zero, `ρ·y` tends to `((c − 1)/c)·E₀`, for `h` and `E` that tend to limits, `E₀` the limit
of `E`, zero allowed. Here `y` solves `1/y = (1 − ρ)/(h + c·y) + ρ/E` at every parameter, with
`y, h, E, ρ > 0`. -/
theorem tendsto_mul_of_branching {c : ℝ} (hc : 1 < c) (hρ : ∀ i, 0 < ρ i) (hE : ∀ i, 0 < E i)
    (hh : ∀ i, 0 < h i) (hy : ∀ i, 0 < y i)
    (heq : ∀ i, (y i)⁻¹ = (1 - ρ i) * (h i + c * y i)⁻¹ + ρ i * (E i)⁻¹)
    (hρ0 : Tendsto ρ l (𝓝 0)) (hE0 : Tendsto E l (𝓝 E₀))
    (hh0 : Tendsto h l (𝓝 h₀)) :
    Tendsto (fun i => ρ i * y i) l (𝓝 ((c - 1) / c * E₀)) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  have hE₀ : 0 ≤ E₀ := ge_of_tendsto' hE0 fun i => (hE i).le
  have hc0 : 0 < c := by linarith
  have h1 : ∀ i, ρ i * y i = ((E i * (c - 1 + ρ i) - ρ i * h i) +
      √((E i * (c - 1 + ρ i) - ρ i * h i) ^ 2 + 4 * (c * ρ i) * (h i * E i))) / (2 * c) := by
    intro i
    have := (hρ i).ne'
    conv_lhs => rw [eq_root_of_branching (hρ i) (hE i) (hh i) hc0 (hy i) (heq i)]
    field_simp
  have hb : Tendsto (fun i => E i * (c - 1 + ρ i) - ρ i * h i) l
      (𝓝 (E₀ * (c - 1 + 0) - 0 * h₀)) := (hE0.mul (hρ0.const_add _)).sub (hρ0.mul hh0)
  have h2 := (hb.add ((Real.continuous_sqrt.tendsto _).comp ((hb.pow 2).add
    (((hρ0.const_mul c).const_mul 4).mul (hh0.mul hE0))))).div_const (2 * c)
  refine (h2.congr fun i => (h1 i).symm).trans_eq ?_
  congr 1
  rw [mul_zero, mul_zero, zero_mul, zero_mul, add_zero, add_zero, sub_zero,
    Real.sqrt_sq (mul_nonneg hE₀ (by linarith))]
  field_simp
  ring

/-- **The part of the rest at a loop with several copies**: for `c > 1`, as the weight `ρ` of the
rest tends to zero, the part `ρ·y/E` of the rest tends to `(c − 1)/c`, for `h` and `E` that tend to
limits, that of `E` positive. Here `y` solves `1/y = (1 − ρ)/(h + c·y) + ρ/E` at every parameter,
with `y, h, E, ρ > 0`. -/
theorem tendsto_rest_of_branching {c : ℝ} (hc : 1 < c) (hρ : ∀ i, 0 < ρ i) (hE : ∀ i, 0 < E i)
    (hh : ∀ i, 0 < h i) (hy : ∀ i, 0 < y i)
    (heq : ∀ i, (y i)⁻¹ = (1 - ρ i) * (h i + c * y i)⁻¹ + ρ i * (E i)⁻¹)
    (hρ0 : Tendsto ρ l (𝓝 0)) (hE0 : Tendsto E l (𝓝 E₀)) (hE₀ : 0 < E₀)
    (hh0 : Tendsto h l (𝓝 h₀)) :
    Tendsto (fun i => ρ i * y i / E i) l (𝓝 ((c - 1) / c)) := by
  have h1 := (tendsto_mul_of_branching hc hρ hE hh hy heq hρ0 hE0 hh0).div hE0 hE₀.ne'
  rwa [mul_div_cancel_right₀ _ hE₀.ne'] at h1

end Limits

end HarmonicLoop
