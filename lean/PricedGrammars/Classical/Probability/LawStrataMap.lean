/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.LawStrata
import PricedGrammars.Classical.Calculus.RpowSums
import PricedGrammars.Classical.InformationTheory.DataProcessing
import PricedGrammars.Classical.Probability.Occupancy

/-!
# Size strata and pressure of an image law under a size-keeping map

A law `μ` on a countable sized set `T` and a map `f : T → Y` to a sized set that keeps the size
(`size (f x) = size' x`) give the image law `f_* μ`, whose point mass at `y` is the mass of the
fibre over `y`. Every point of a fibre over an image of size `n` has size `n`, so the size
stratum of the image law at `n` is built from the size-`n` points of `T` alone, merged along the
fibres. Merging masses lowers a sum of `β`-th powers for `β ∈ (0, 1]` and raises it for `β ≥ 1`,
so the strata, and with them the pressure, compare in those two directions.

## Main results

* `PricedGrammars.Classical.InformationTheory.DataProcessing`'s
  `InformationTheory.tsum_ite_coverSum_of_comp_eq` — for a size-keeping map, the fibre sums over
  the images of size `n` add up to the sum over the points of size `n`.
* `ProbabilityTheory.Occupancy.lawStrataSum_map_le` — for `0 ≤ β ≤ 1`, the stratum of the image
  law is at most the stratum of the law, when `β > 0` or the map is onto.
* `ProbabilityTheory.Occupancy.lawStrataSum_le_map` — for `β ≥ 1`, the stratum of the image law
  is at least the stratum of the law.
* `ProbabilityTheory.Occupancy.lawPressure_map_le`,
  `ProbabilityTheory.Occupancy.lawPressure_le_map` — the same two comparisons for the pressure.

## Modeling decisions

* The strata and the pressure are `ProbabilityTheory.Occupancy.lawStrataSum` and
  `ProbabilityTheory.Occupancy.lawPressure`, in `ℝ≥0∞` and `EReal`, with `0^0 = 1`.
* "Size-keeping" is the pointwise identity `size (f x) = size' x` between the size on the images
  and a size on the source; no further structure of `f` is assumed.
* The source is countable with measurable points, so the image mass of a point is the fibre sum
  (`InformationTheory.map_singleton_eq_coverSum`); the target needs measurable points only and
  may be uncountable.

## Scope

* At order `0` the image stratum counts every image of size `n`, massless or not, and the
  stratum of the law counts the points of size `n`; the upper bound at order `0` is proved only
  for a map onto `Y`, since an image outside the range of `f` adds `1` to the image stratum and
  nothing to the stratum of the law.
* Orders `β < 0` are not treated.
* The comparisons are inequalities only; no condition for equality is given.

## Tags

strata, pressure, image law, size-keeping map, merging, powered sum
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace InformationTheory

end InformationTheory

namespace ProbabilityTheory.Occupancy

variable {T Y : Type*} [MeasurableSpace T] [Countable T] [MeasurableSingletonClass T]
  [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- **Merging along a size-keeping map lowers every stratum of order between zero and one**: for
`0 ≤ β ≤ 1`, with `β > 0` or `f` onto, `Σ_{size y = n} (f_* μ){y}^β ≤ Σ_{size' x = n} μ{x}^β`. -/
theorem lawStrataSum_map_le (μ : Measure T) {f : T → Y} {size : Y → ℕ} {size' : T → ℕ}
    (hf : ∀ x, size (f x) = size' x) (n : ℕ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hβ : 0 < β ∨ Function.Surjective f) :
    lawStrataSum (μ.map f) size n β ≤ lawStrataSum μ size' n β := by
  simp only [lawStrataSum, InformationTheory.map_singleton_eq_coverSum]
  rw [← InformationTheory.tsum_ite_coverSum_of_comp_eq hf]
  refine ENNReal.tsum_le_tsum fun y => ?_
  split_ifs
  · rcases hβ0.eq_or_lt with rfl | hpos
    · obtain ⟨x, hx⟩ := hβ.resolve_left (lt_irrefl 0) y
      rw [ENNReal.rpow_zero]
      calc (1 : ℝ≥0∞) = μ {x} ^ (0 : ℝ) := ENNReal.rpow_zero.symm
        _ ≤ InformationTheory.coverSum (fun a => μ {a} ^ (0 : ℝ)) f y :=
          ENNReal.le_tsum (f := fun a : {x // f x = y} => μ {(a : T)} ^ (0 : ℝ)) ⟨x, hx⟩
    · exact ENNReal.rpow_tsum_le_tsum_rpow _ hpos hβ1
  · exact le_rfl

/-- **Merging along a size-keeping map raises every stratum of order at least one**: for
`β ≥ 1`, `Σ_{size' x = n} μ{x}^β ≤ Σ_{size y = n} (f_* μ){y}^β`. -/
theorem lawStrataSum_le_map (μ : Measure T) {f : T → Y} {size : Y → ℕ} {size' : T → ℕ}
    (hf : ∀ x, size (f x) = size' x) (n : ℕ) {β : ℝ} (hβ : 1 ≤ β) :
    lawStrataSum μ size' n β ≤ lawStrataSum (μ.map f) size n β := by
  simp only [lawStrataSum, InformationTheory.map_singleton_eq_coverSum]
  rw [← InformationTheory.tsum_ite_coverSum_of_comp_eq hf]
  refine ENNReal.tsum_le_tsum fun y => ?_
  split_ifs
  · exact ENNReal.tsum_rpow_le_rpow_tsum _ hβ
  · exact le_rfl

/-- **The pressure of an image law under a size-keeping map is at most the pressure of the law
at every order in `[0, 1]`**, when the order is positive or the map is onto. -/
theorem lawPressure_map_le (μ : Measure T) {f : T → Y} {size : Y → ℕ} {size' : T → ℕ}
    (hf : ∀ x, size (f x) = size' x) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hβ : 0 < β ∨ Function.Surjective f) :
    lawPressure (μ.map f) size β ≤ lawPressure μ size' β :=
  ExpGrowth.expGrowthSup_monotone fun n => lawStrataSum_map_le μ hf n hβ0 hβ1 hβ

/-- **The pressure of an image law under a size-keeping map is at least the pressure of the law
at every order at least one.** -/
theorem lawPressure_le_map (μ : Measure T) {f : T → Y} {size : Y → ℕ} {size' : T → ℕ}
    (hf : ∀ x, size (f x) = size' x) {β : ℝ} (hβ : 1 ≤ β) :
    lawPressure μ size' β ≤ lawPressure (μ.map f) size β :=
  ExpGrowth.expGrowthSup_monotone fun n => lawStrataSum_le_map μ hf n hβ

end ProbabilityTheory.Occupancy
