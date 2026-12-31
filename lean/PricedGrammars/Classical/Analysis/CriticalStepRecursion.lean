/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Algebra.GroupWithZero.Action.Pi
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Elementary estimates at a scale

Three facts used in the recursion over a critical class at a scale `s` tending to zero: the test
vector `σ x + σ² y` lies below one for small `σ`; when the decrements of `s` are of smaller order
than `s ^ 2`, a shift of the index does not change the order of `s`; and a sequence whose distance
to one is of the order `s` tends to one.

## Main results

* `Filter.eventually_add_mul_sq_le_one` — `σ x + σ² y ≤ 1` for all small `σ > 0`.
* `Filter.tendsto_succ_div_of_tendsto_sub_div_sq` — `s (n + N) / s n → 1`.
* `Filter.tendsto_one_of_tendsto_one_sub_div` — `y → 1` when `(1 - y n) / s n` has a limit.

## Modeling decisions

* The index of the test vectors is any finite type.

## Scope

* First-order limits only; no error bounds.
-/

@[expose] public section

open scoped Filter Topology

namespace Filter

section

variable {V : Type*} [Fintype V] {s : ℕ → ℝ} (hs0 : ∀ n, 0 < s n) (hsl : Tendsto s atTop (𝓝 0))

omit [Fintype V] in
open scoped Classical in
/-- For all small `σ > 0` the test vector `σ x + σ² y` is at most one at every index. -/
theorem eventually_add_mul_sq_le_one [Finite V] (x y : V → ℝ) :
    ∀ᶠ σ : ℝ in 𝓝[>] 0, ∀ S, (σ • x + σ ^ 2 • y) S ≤ 1 := by
  refine eventually_all.2 fun S => ?_
  have : Continuous fun σ : ℝ => (σ • x + σ ^ 2 • y) S := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; fun_prop
  have h := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  simp only [zero_smul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    Pi.zero_apply] at h
  exact h.eventually (ge_mem_nhds one_pos)

open scoped Classical in
omit [Fintype V] in
/-- If `s` is positive, tends to zero and `(s n - s (n + 1)) / s n ^ 2 → 0`, then `s (n + N) / s n
→ 1` for every `N`. -/
theorem tendsto_succ_div_of_tendsto_sub_div_sq (hs0 : ∀ n, 0 < s n) (hsl : Tendsto s atTop (𝓝 0))
    (hsv : Tendsto (fun n => (s n - s (n + 1)) / s n ^ 2) atTop (𝓝 0)) (N : ℕ) :
    Tendsto (fun n => s (n + N) / s n) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n => s (n + 1) / s n) atTop (𝓝 1) := by
    have := (hsv.mul hsl).const_sub 1
    simp only [mul_zero, sub_zero] at this
    refine this.congr fun n => ?_
    have := (hs0 n).ne'
    field_simp
    ring
  induction N with
  | zero =>
    refine tendsto_const_nhds.congr fun n => ?_
    rw [add_zero, div_self (hs0 n).ne']
  | succ N ih =>
    have := (h1.comp (tendsto_add_atTop_nat N)).mul ih
    rw [one_mul] at this
    refine this.congr fun n => ?_
    have := (hs0 n).ne'
    have := (hs0 (n + N)).ne'
    simp only [Function.comp_apply]
    rw [show n + (N + 1) = n + N + 1 by omega]
    field_simp

end

/-- If `s` is positive and tends to zero and `(1 - y n) / s n` has a finite limit, then `y → 1`. -/
theorem tendsto_one_of_tendsto_one_sub_div {y s : ℕ → ℝ} {g : ℝ} (hs0 : ∀ n, 0 < s n)
    (hsl : Tendsto s atTop (𝓝 0)) (h : Tendsto (fun n => (1 - y n) / s n) atTop (𝓝 g)) :
    Tendsto y atTop (𝓝 1) := by
  have h' := (h.mul hsl).const_sub 1
  rw [mul_zero, sub_zero] at h'
  refine h'.congr fun n => ?_
  rw [div_mul_cancel₀ _ (hs0 n).ne', sub_sub_cancel]

end Filter
