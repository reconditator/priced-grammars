/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Asymptotics.ExpGrowth
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

/-!
# Size strata and the pressure of a law on a sized countable set

A law `μ` on a set `T` whose points carry a size `size : T → ℕ` splits its powered sums by size:
the stratum at `n` and order `β` is `S_n(β) = Σ_{size x = n} μ{x}^β`, and the pressure is the
exponential growth rate of the strata, `𝒫(β) = limsup_n n⁻¹ ln S_n(β)`. This module names the two
objects for an arbitrary measure and size, and proves that the strata add up to the powered sum.

## Main definitions

* `ProbabilityTheory.Occupancy.lawStrataSum` — `S_n(β) = Σ_x [size x = n] μ{x}^β`, in `ℝ≥0∞`.
* `ProbabilityTheory.Occupancy.lawPressure` — `𝒫(β) = limsup_n n⁻¹ ln S_n(β)`, in `EReal`.

## Main results

* `ProbabilityTheory.Occupancy.tsum_lawStrataSum` — for every measure, size and order,
  `Σ_n S_n(β) = Σ_x μ{x}^β`.

## Modeling decisions

* **Strata are powered sums restricted by size**: `lawStrataSum μ size n β` is the `tsum` over all
  points of `μ{x}^β` on the points of size `n` and `0` elsewhere, in `ℝ≥0∞` with `ENNReal.rpow`'s
  conventions (`0^0 = 1`, `0^β = ⊤` for `β < 0`, so at order `0` the stratum counts the points of
  size `n`, of positive mass or not). This is the convention of the stratum sum of a derivation law
  (`PricedGrammars.DerivationLaw.Census.CensusPressure`), with the point mass in place of the
  derivation probability.
* **The pressure is `ExpGrowth.expGrowthSup` of the strata**, in `EReal`: `⊥` when the strata vanish
  eventually, `⊤` when they are infinite infinitely often or grow superexponentially; no
  hypothesis is needed to state it.
* No countability, measurability or normalisation is assumed by the definitions; they read the
  point masses `μ{x}` only.

## Scope

Only the definitions and the summation identity are here. Nothing is proved about the pressure:
not its convexity, its finiteness, its comparison under a map (in either direction at any order),
nor any growth statement along the strata.

## Tags

strata, pressure, exponential growth, powered sum, size
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory.Occupancy

variable {T : Type*} [MeasurableSpace T]

/-- **The size stratum** of a law `μ` on a sized set at size `n` and order `β`:
`S_n(β) = Σ_{size x = n} μ{x}^β`, in `[0, ∞]`. -/
noncomputable def lawStrataSum (μ : Measure T) (size : T → ℕ) (n : ℕ) (β : ℝ) : ℝ≥0∞ :=
  ∑' x, if size x = n then μ {x} ^ β else 0

/-- **The pressure** of a law `μ` on a sized set at order `β`: the exponential growth rate
`limsup_n n⁻¹ ln S_n(β)` of its size strata, in `EReal`. -/
noncomputable def lawPressure (μ : Measure T) (size : T → ℕ) (β : ℝ) : EReal :=
  ExpGrowth.expGrowthSup fun n => lawStrataSum μ size n β

/-- **The strata add up to the powered sum**: `Σ_n S_n(β) = Σ_x μ{x}^β`. -/
theorem tsum_lawStrataSum (μ : Measure T) (size : T → ℕ) (β : ℝ) :
    ∑' n, lawStrataSum μ size n β = ∑' x, μ {x} ^ β := by
  simp only [lawStrataSum]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun x => by simp [eq_comm]

end ProbabilityTheory.Occupancy
