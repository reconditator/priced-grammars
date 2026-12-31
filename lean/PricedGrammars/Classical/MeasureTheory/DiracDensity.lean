/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.MeasureTheory.Measure.Dirac
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.Bases

/-!
# Point masses and densities along a map

Three facts about measures: a measure almost everywhere equal to one point is its total mass times
the point mass there; on a T1 space with a countable topological basis, a measure of mass one that
gives each basis set mass one or zero according as it contains `ξ` is the point mass at `ξ`; and
the image of a measure with density `f ∘ φ` under a measurable map `φ` is the image measure with
density `f`.

## Main results

* `MeasureTheory.Measure.eq_smul_dirac_of_ae_eq` — `ν = ν univ • δ_ξ` when `η = ξ` for
  `ν`-almost every `η`; no finiteness.
* `MeasureTheory.Measure.eq_dirac_of_isTopologicalBasis` — a T1 space, a countable topological
  basis, a measure of mass one with the point-mass values on the basis.
* `MeasureTheory.Measure.map_withDensity_comp` — `φ` and `f` measurable.

## Modeling decisions

* Measures and densities take values in `[0, ∞]`. In
  `MeasureTheory.Measure.eq_dirac_of_isTopologicalBasis` the σ-algebra is any one: no Borel
  hypothesis ties it to the topology.

## Scope

* Only these three facts; disintegration and densities with respect to other reference measures
  are not treated.

## Tags

point mass, Dirac measure, topological basis, density, image measure
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace MeasureTheory.Measure

/-- A measure almost everywhere equal to one point is its total mass times the point mass. -/
theorem eq_smul_dirac_of_ae_eq {X : Type*} [MeasurableSpace X] {ν : Measure X} {ξ : X}
    (h : ∀ᵐ η ∂ν, η = ξ) : ν = ν Set.univ • Measure.dirac ξ := by
  ext S hS
  rw [Measure.smul_apply, Measure.dirac_apply' _ hS, smul_eq_mul]
  by_cases hξS : ξ ∈ S
  · rw [Set.indicator_of_mem hξS, Pi.one_apply, mul_one]
    refine measure_congr (ae_eq_univ.2 ?_)
    exact measure_eq_zero_iff_ae_notMem.2 (by filter_upwards [h] with η hη; simpa [hη] using hξS)
  · rw [Set.indicator_of_notMem hξS, mul_zero]
    exact measure_eq_zero_iff_ae_notMem.2 (by filter_upwards [h] with η hη; simpa [hη] using hξS)

/-- **A measure determined by a countable basis**: on a T1 space, a measure of mass one giving
every set of a countable topological basis mass one if it contains `ξ` and zero otherwise is the
point mass at `ξ`. -/
theorem eq_dirac_of_isTopologicalBasis {X : Type*}
    [TopologicalSpace X] [T1Space X] [MeasurableSpace X] {b : Set (Set X)}
    (hb : TopologicalSpace.IsTopologicalBasis b) (hc : b.Countable) {μ : Measure X} {ξ : X}
    (huniv : μ Set.univ = 1) (h : ∀ U ∈ b, μ U = U.indicator 1 ξ) : μ = Measure.dirac ξ := by
  have hnull : μ {ξ}ᶜ = 0 := by
    rw [hb.open_eq_sUnion' isOpen_compl_singleton]
    refine (measure_sUnion_null_iff (hc.mono fun U hU => hU.1)).2 fun U hU => ?_
    rw [h U hU.1, Set.indicator_of_notMem fun hξ => hU.2 hξ rfl]
  have hae : ∀ᵐ η ∂μ, η = ξ := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with η hη
    simpa using hη
  rw [eq_smul_dirac_of_ae_eq hae, huniv, one_smul]

/-- **A density along a measurable map**: the image of `ν` with density `f ∘ φ` is the image of `ν`
with density `f`. -/
theorem map_withDensity_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν : Measure α) {φ : α → β} (hφ : Measurable φ) {f : β → ℝ≥0∞} (hf : Measurable f) :
    (ν.withDensity (f ∘ φ)).map φ = (ν.map φ).withDensity f := by
  ext s hs
  rw [map_apply hφ hs, withDensity_apply _ (hφ hs), withDensity_apply _ hs,
    setLIntegral_map hs hf hφ]
  rfl

end MeasureTheory.Measure
