/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# The root of a strictly monotone family depends continuously on the parameter

If every `G x : ℝ → ℝ` is strictly monotone, `x ↦ G x t` is continuous for every `t`, and
`G x (r x) = 0`, then `r` is continuous.

## Main results

* `StrictMono.continuous_of_strictMono_of_eq_zero`.

## Modeling decisions

* The parameter ranges over an arbitrary topological space; continuity of `G` in `t` is not
  assumed.

## Scope

* Existence of the root is a hypothesis, not a conclusion.

## Tags

implicit function, root, continuity, strictly monotone
-/

@[expose] public section

namespace StrictMono

open Filter Topology in
open scoped ENNReal NNReal in
/-- **The root of a strictly monotone family depends continuously on the parameter**: if every
`G x` is strictly monotone, `x ↦ G x t` is continuous for every `t`, and `G x (r x) = 0`, then `r`
is continuous. -/
theorem continuous_of_strictMono_of_eq_zero {X : Type*} [TopologicalSpace X] (G : X → ℝ → ℝ)
    (hmono : ∀ (x : X), StrictMono (G x)) (hcont : ∀ (t : ℝ), Continuous fun x ↦ G x t) {r : X → ℝ}
    (hr : ∀ (x : X), G x (r x) = (0 : ℝ)) : Continuous r := by
  refine continuous_iff_continuousAt.2 fun x₀ => Metric.tendsto_nhds.2 fun ε hε => ?_
  have hup : 0 < G x₀ (r x₀ + ε / 2) := by rw [← hr x₀]; exact hmono x₀ (by linarith)
  have hdn : G x₀ (r x₀ - ε / 2) < 0 := by rw [← hr x₀]; exact hmono x₀ (by linarith)
  filter_upwards [(hcont (r x₀ + ε / 2)).continuousAt.eventually (lt_mem_nhds hup),
    (hcont (r x₀ - ε / 2)).continuousAt.eventually (gt_mem_nhds hdn)] with x h1 h2
  have ha : r x < r x₀ + ε / 2 := (hmono x).lt_iff_lt.1 (by rw [hr x]; exact h1)
  have hb : r x₀ - ε / 2 < r x := (hmono x).lt_iff_lt.1 (by rw [hr x]; exact h2)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end StrictMono
