/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# A positive derivative raises the function on the right

A real function with a positive derivative at `0` is strictly larger than its value at `0` at every
small enough positive argument.

## Main results

* `HasDerivAt.exists_forall_lt_of_pos` — some `t₀ > 0` has `f 0 < f t` for every `0 < t < t₀`.

## Modeling decisions

* The base point is `0`, the point at which a step `η + t • e` starts.

## Scope

* Real functions of one real variable, on the right of `0`. No size of `t₀` is given.

## Tags

derivative, slope, ascent direction
-/

@[expose] public section

open Filter Topology

/-- A real function with positive derivative at `0` exceeds its value at `0` on a right
neighbourhood of `0`. -/
theorem HasDerivAt.exists_forall_lt_of_pos {f : ℝ → ℝ} {D : ℝ} (hf : HasDerivAt f D 0)
    (hD : 0 < D) : ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ → f 0 < f t := by
  have h := (hasDerivAt_iff_tendsto_slope.1 hf).eventually (lt_mem_nhds hD)
  have h' : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < slope f 0 t :=
    h.filter_mono (nhdsWithin_mono _ fun t ht => ne_of_gt ht)
  obtain ⟨t₀, ht₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h'
  refine ⟨t₀, ht₀, fun t h0 h1 => ?_⟩
  have := hsub ⟨h0, h1⟩
  rw [Set.mem_ofPred_eq, slope_def_field, sub_zero] at this
  exact sub_pos.1 ((div_pos_iff_of_pos_right h0).1 this)
