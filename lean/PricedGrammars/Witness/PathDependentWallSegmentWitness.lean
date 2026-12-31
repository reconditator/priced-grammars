/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.PathDependentWallWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegMatrix.SingletonBlockRadius

/-!
# Witness: approached at stay ratio `κ`, the read-off shares at the start fill the segment

On the skeleton `S → ⟨A⟩ | ⟨B⟩ | s`, `A → ⟨A⟩⟨A⟩ | a`, `B → ⟨B⟩⟨B⟩ | b`
(`PathDependentWallWitness.skeleton`) with the critical rows `law r 0 0`, `0 < r < 1/2`, approach
along the stay rows `(1/2 − ε, 1/2 − κε)`, that is the rows `law r ε (κε)`. These laws are safe
(proper, strictly positive, subcritical) for small `ε > 0`, and at the unit charge the read-off
shares at `S` tend to `(3κ/(1+κ), 3/(1+κ), 0)` for every `κ > 0` (in the profile normalisation
`(κ/(1+κ), 1/(1+κ), 0)` times `n_S = 3`). Along `(ε², ε)` they tend to `(3, 0, 0)`; along `(ε, ε²)`
to `(0, 3, 0)` (`PathDependentWallWitness.path_dependent_limits`). The limits along these paths are
the points `(x, 3 − x, 0)`, `0 ≤ x ≤ 3`, of the closed segment between the two vertices
(`κ = x/(3 − x)` for `0 < x < 3`).

## Main results

* `PathDependentWallWitness.isSafe_law` — for `0 < r < 1/2` and `0 < ε_A, ε_B < 1/2` the rows
  `law r ε_A ε_B` are proper, strictly positive and subcritical.
* `PathDependentWallWitness.tendsto_chartInv_law_ratio` — for `0 < r < 1/2` and `κ > 0`, along
  `(ε, κε)`, `ε ↓ 0`, the shares at `S` tend to `(3κ/(1+κ), 3/(1+κ), 0)`.
* `PathDependentWallWitness.tendsto_chartInv_law_sq_left` — along `(ε², ε)` they tend to
  `(3, 0, 0)`.

## Modeling decisions

* The shares are read off by the chart at the unit charge (`Skeleton.chartInv` at
  `Skeleton.unitCharge`); the rows are given laws that are read, and nothing here forms a row from
  shares or installs a law.

## Scope

* One grammar at the unit charge. Only the approaches through the family `law r ε_A ε_B` (the start
  row held at `(r, r, 1 − 2r)`) are treated: that every limit point along every safe approach lies
  on the segment is not proved here.

## Tags

witness, wall, critical component, segment, safe law
-/

@[expose] public section

open Filter Topology

namespace PricedGrammars

namespace PathDependentWallWitness

open Skeleton

/-- **The approaching rows are safe** on the path witness skeleton: for `0 < r < 1/2` and
`0 < ε_A, ε_B < 1/2`, `law r ε_A ε_B` is proper, strictly positive and subcritical. -/
theorem isSafe_law {r εA εB : ℝ} (hr0 : 0 < r) (hr : r < 1 / 2) (hA0 : 0 < εA) (hA : εA < 1 / 2)
    (hB0 : 0 < εB) (hB : εB < 1 / 2) :
    skeleton.IsProperLaw (law r εA εB) ∧ skeleton.IsPositiveLaw (law r εA εB) ∧
      skeleton.IsSubcriticalLaw (law r εA εB) := by
  refine ⟨⟨law_nonneg hr0.le hr.le hA0.le hA.le hB0.le hB.le, fun R => ?_⟩, fun R p => ?_,
    isSubcriticalLaw_law hr0.le hr hA0 hA.le hB0 hB.le⟩
  · rcases Fin.fin3_cases R with rfl | rfl | rfl
    · rw [sum_production_zero]; simp [law, pA, pB, ps]; ring
    · rw [sum_production_one]; simp [law, stayA, exitA]; norm_num
    · rw [sum_production_two]; simp [law, stayB, exitB]; norm_num
  · unfold law
    by_cases h0 : R = 0
    · rw [if_pos h0]
      by_cases hp : p.val = 2 <;> simp only [hp, if_true, if_false] <;> linarith
    rw [if_neg h0]
    by_cases h1 : R = 1
    · rw [if_pos h1]
      by_cases hp : p.val = 0 <;> simp only [hp, if_true, if_false] <;> linarith
    rw [if_neg h1]
    by_cases hp : p.val = 0 <;> simp only [hp, if_true, if_false] <;> linarith

/-- A function equal to `f/g` for all small `ε > 0`, with `f` and `g` continuous and `g 0 ≠ 0`,
tends to `f 0 / g 0` as `ε ↓ 0`. -/
theorem tendsto_nhdsGT_of_eventuallyEq_div {h f g : ℝ → ℝ} {L : ℝ} (hf : Continuous f)
    (hg : Continuous g) (hg0 : g 0 ≠ 0) (hL : f 0 / g 0 = L)
    (heq : ∀ᶠ ε in 𝓝[>] (0 : ℝ), h ε = f ε / g ε) : Tendsto h (𝓝[>] 0) (𝓝 L) :=
  hL ▸ (((hf.tendsto 0).div (hg.tendsto 0) hg0).mono_left nhdsWithin_le_nhds).congr'
    (heq.mono fun _ h => h.symm)

/-- **Approached at stay ratio `κ`, the shares at `S` tend to `(3κ/(1+κ), 3/(1+κ), 0)`.** On the
path witness skeleton, for `0 < r < 1/2` and `κ > 0`, along the rows `law r ε (κε)` as `ε ↓ 0`, the
read-off shares at `S` at the unit charge (in the order `⟨A⟩`, `⟨B⟩`, `s`) tend to `3κ/(1+κ)`,
`3/(1+κ)` and `0`. -/
theorem tendsto_chartInv_law_ratio {r : ℝ} (hr0 : 0 < r) (hr : r < 1 / 2) {κ : ℝ} (hκ : 0 < κ)
    (p : skeleton.Production 0) :
    Tendsto (fun ε => skeleton.chartInv skeleton.unitCharge (law r ε (κ * ε)) 0 p) (𝓝[>] 0)
      (𝓝 (if p.val = 0 then 3 * κ / (1 + κ) else if p.val = 1 then 3 / (1 + κ) else 0)) := by
  have hk : Tendsto (fun ε : ℝ => κ * ε) (𝓝[>] 0) (𝓝 0) := by
    have h := (continuous_const_mul κ).tendsto (0 : ℝ)
    rw [mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hI : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioo 0 (1 / 4) := Ioo_mem_nhdsGT (by norm_num)
  have small : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioo 0 (1 / 4) ∧ κ * ε < 1 / 4 :=
    hI.and (hk.eventually (gt_mem_nhds (by norm_num)))
  have hg0 : r + r * κ ≠ 0 := by positivity
  rcases production_zero_cases p with rfl | rfl | rfl
  · change Tendsto _ _ (𝓝 (3 * κ / (1 + κ)))
    refine tendsto_nhdsGT_of_eventuallyEq_div (f := fun ε => 3 * r * κ * (2 * ε + 1))
      (g := fun ε => 2 * κ * ε + r + r * κ) (by fun_prop) (by fun_prop) (by simpa using hg0)
      (by field_simp; ring) (small.mono fun ε ⟨⟨h0, h1⟩, h2⟩ => ?_)
    rw [(chartInv_law hr0 hr h0 (by linarith) (by positivity) (by linarith)).1]
    field_simp
  · change Tendsto _ _ (𝓝 (3 / (1 + κ)))
    refine tendsto_nhdsGT_of_eventuallyEq_div (f := fun ε => 3 * r * (2 * κ * ε + 1))
      (g := fun ε => 2 * κ * ε + r + r * κ) (by fun_prop) (by fun_prop) (by simpa using hg0)
      (by field_simp; ring) (small.mono fun ε ⟨⟨h0, h1⟩, h2⟩ => ?_)
    rw [(chartInv_law hr0 hr h0 (by linarith) (by positivity) (by linarith)).2.1]
    field_simp
  · change Tendsto _ _ (𝓝 0)
    refine tendsto_nhdsGT_of_eventuallyEq_div (f := fun ε => 6 * (1 - 2 * r) * κ * ε)
      (g := fun ε => 2 * κ * ε + r + r * κ) (by fun_prop) (by fun_prop) (by simpa using hg0)
      (by simp) (small.mono fun ε ⟨⟨h0, h1⟩, h2⟩ => ?_)
    rw [(chartInv_law hr0 hr h0 (by linarith) (by positivity) (by linarith)).2.2.1]
    field_simp

/-- **Along `(ε², ε)` the shares at `S` tend to `(3, 0, 0)`.** On the path witness skeleton, for
`0 < r < 1/2`, along the rows `law r (ε²) ε` as `ε ↓ 0`, the read-off shares at `S` at the unit
charge tend to `3`, `0`, `0`. -/
theorem tendsto_chartInv_law_sq_left {r : ℝ} (hr0 : 0 < r) (hr : r < 1 / 2)
    (p : skeleton.Production 0) :
    Tendsto (fun ε => skeleton.chartInv skeleton.unitCharge (law r (ε ^ 2) ε) 0 p) (𝓝[>] 0)
      (𝓝 (if p.val = 0 then 3 else 0)) := by
  have small : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioo 0 (1 / 4) := Ioo_mem_nhdsGT (by norm_num)
  have hg0 : r ≠ 0 := hr0.ne'
  rcases production_zero_cases p with rfl | rfl | rfl
  · change Tendsto _ _ (𝓝 3)
    refine tendsto_nhdsGT_of_eventuallyEq_div (f := fun ε => 3 * r * (2 * ε ^ 2 + 1))
      (g := fun ε => 2 * ε ^ 2 + r * ε + r) (by fun_prop) (by fun_prop) (by simpa using hg0)
      (by field_simp; ring) (small.mono fun ε ⟨h0, h1⟩ => ?_)
    rw [(chartInv_law hr0 hr (by positivity) (by nlinarith) h0 (by linarith)).1]
    field_simp
  · change Tendsto _ _ (𝓝 0)
    refine tendsto_nhdsGT_of_eventuallyEq_div (f := fun ε => 3 * r * (2 * ε + 1) * ε)
      (g := fun ε => 2 * ε ^ 2 + r * ε + r) (by fun_prop) (by fun_prop) (by simpa using hg0)
      (by simp) (small.mono fun ε ⟨h0, h1⟩ => ?_)
    rw [(chartInv_law hr0 hr (by positivity) (by nlinarith) h0 (by linarith)).2.1]
    field_simp
  · change Tendsto _ _ (𝓝 0)
    refine tendsto_nhdsGT_of_eventuallyEq_div (f := fun ε => 6 * (1 - 2 * r) * ε ^ 2)
      (g := fun ε => 2 * ε ^ 2 + r * ε + r) (by fun_prop) (by fun_prop) (by simpa using hg0)
      (by simp) (small.mono fun ε ⟨h0, h1⟩ => ?_)
    rw [(chartInv_law hr0 hr (by positivity) (by nlinarith) h0 (by linarith)).2.2.1]
    field_simp

end PathDependentWallWitness

end PricedGrammars
