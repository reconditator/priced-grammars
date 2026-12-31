/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability -- shake: keep (variable)

/-!
# The `√n` scaling sequence for central limit statements

The scaling sequence `√n` of a central limit theorem vanishes at `n = 0`, while the delta method
(`ProbabilityTheory.tendstoInDistribution_deltaMethod`) needs a scaling that is nonzero
everywhere. This file defines the `√n` sequence with its value at `n = 0` set to `1`, and proves
that it never vanishes and that its reciprocal still tends to `0`.

## Main definitions

* `ProbabilityTheory.sqrtScale` — the `√n` scaling sequence, set to `1` at `n = 0`.

## Main results

* `ProbabilityTheory.sqrtScale_ne_zero` — the scaling sequence never vanishes.
* `ProbabilityTheory.tendsto_sqrtScale_inv` — `(sqrtScale n)⁻¹ → 0`.

## Modeling decisions

* `sqrtScale` replaces `√0 = 0` by `1` so that the scaling is nonzero everywhere; it agrees with
  `√n` from `n = 1` on, so every limit statement in `n` is unaffected.

## Scope

* The file states no central limit theorem and no estimator limit; it supplies only the scaling
  sequence and its two elementary properties.

## Tags

delta method, central limit theorem, scaling sequence
-/

@[expose] public section

open scoped ENNReal Matrix
open MeasureTheory

namespace ProbabilityTheory

/-! ### The `√n` scaling sequence -/

section RatioCLT

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The scaling sequence `√n`, set to `1` at `n = 0` so that it never vanishes — the delta method
needs an everywhere-nonzero scaling, and `√0 = 0`. -/
noncomputable def sqrtScale (n : ℕ) : ℝ := if n = 0 then 1 else Real.sqrt n

/-- The scaling sequence never vanishes. -/
theorem sqrtScale_ne_zero (n : ℕ) : sqrtScale n ≠ 0 := by
  rw [sqrtScale]
  split_ifs with h
  · exact one_ne_zero
  · exact ne_of_gt (Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero h))

/-- `(sqrtScale n)⁻¹ → 0`: the value at `n = 0` does not disturb the `1/√n` decay. -/
theorem tendsto_sqrtScale_inv :
    Filter.Tendsto (fun n : ℕ => (sqrtScale n)⁻¹) Filter.atTop (nhds (0 : ℝ)) := by
  have hbase : Filter.Tendsto (fun n : ℕ => Real.sqrt n) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Filter.Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) Filter.atTop (nhds (0 : ℝ)) :=
    Filter.Tendsto.congr (fun _ => rfl) hbase.inv_tendsto_atTop
  refine Filter.Tendsto.congr' ?_ hinv
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  rw [sqrtScale, if_neg (Nat.pos_iff_ne_zero.mp hn)]

end RatioCLT

end ProbabilityTheory
