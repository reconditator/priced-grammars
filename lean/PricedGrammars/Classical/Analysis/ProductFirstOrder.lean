/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Algebra.CharP.Defs
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Ring.Real

/-!
# The first order of a finite product of powers near one

A finite product `Π_i y_i ^ {c_i}` whose factors tend to one differs from one, to first order, by
the sum `Σ_i c_i (1 − y_i)`.

## Main results

* `Finset.tendsto_one_sub_prod_pow_div` — if `y_i → 1` and `(1 − y_i) / s → g_i` at the indices with
  `c_i ≠ 0`, then `(1 − Π_i y_i ^ {c_i}) / s → Σ_i c_i g_i`.

## Modeling decisions

* The two limits are asked only at the indices with a nonzero exponent.
* The scale `s` is a function along an arbitrary filter; no sign and no limit is asked of it.

## Scope

* A limit only: no rate is given. The second order is
  `Finset.tendsto_one_sub_prod_sub_div_sq`.

## Tags

finite product, asymptotic expansion
-/

@[expose] public section

open Filter Topology

namespace Finset

/-- **First-order expansion of a product of powers.** If `y_i → 1` and `(1 − y_i)/s → g_i` at
every `i` of `F` with `c_i ≠ 0`, then `(1 − Π_{i ∈ F} y_i^{c_i})/s → Σ_{i ∈ F} c_i·g_i`. -/
theorem tendsto_one_sub_prod_pow_div {α ι : Type*} {l : Filter α} (F : Finset ι)
    {y : ι → α → ℝ} {s : α → ℝ} {g : ι → ℝ} (c : ι → ℕ)
    (hy : ∀ i ∈ F, c i ≠ 0 → Tendsto (y i) l (𝓝 1))
    (hg : ∀ i ∈ F, c i ≠ 0 → Tendsto (fun x => (1 - y i x) / s x) l (𝓝 (g i))) :
    Tendsto (fun x => (1 - ∏ i ∈ F, y i x ^ c i) / s x) l (𝓝 (∑ i ∈ F, (c i : ℝ) * g i)) := by
  classical
  have hpow : ∀ i ∈ F, (Tendsto (fun x => y i x ^ c i) l (𝓝 1)) ∧
      Tendsto (fun x => (1 - y i x ^ c i) / s x) l (𝓝 ((c i : ℝ) * g i)) := by
    intro i hi
    by_cases hc : c i = 0
    · simp only [hc, pow_zero, sub_self, zero_div, Nat.cast_zero, zero_mul]
      exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩
    have hyi := hy i hi hc
    have hgi := hg i hi hc
    refine ⟨by simpa using hyi.pow (c i), ?_⟩
    clear hc
    induction c i with
    | zero => simpa using tendsto_const_nhds
    | succ n ih =>
      have h := hgi.add (hyi.mul ih)
      simp only [one_mul] at h
      refine (h.congr fun x => ?_).trans (by push_cast; ring_nf; exact le_rfl)
      rw [pow_succ]
      ring
  induction F using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a F ha ih =>
    have h1 := hpow a (Finset.mem_insert_self a F)
    have ih' := ih (fun i hi => hy i (Finset.mem_insert_of_mem hi))
      (fun i hi => hg i (Finset.mem_insert_of_mem hi))
      (fun i hi => hpow i (Finset.mem_insert_of_mem hi))
    have h := h1.2.add (h1.1.mul ih')
    simp only [one_mul] at h
    rw [Finset.sum_insert ha]
    refine h.congr fun x => ?_
    rw [Finset.prod_insert ha]
    ring

end Finset
