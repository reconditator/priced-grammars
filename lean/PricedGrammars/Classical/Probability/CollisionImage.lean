/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import PricedGrammars.Classical.InformationTheory.DataProcessing
import PricedGrammars.Classical.Probability.Collision

/-!
# Two independent draws collide in their images at least as often as they coincide

Let `μ`, `ν` be laws on a countable set `X` with measurable points and `y : X → W` any map. Two
independent draws, from `μ` and from `ν`, have the same image with probability
`∑' w, μ (y = w) * ν (y = w)`. This is at least the chance `∑' x, μ {x} * ν {x}` that they
coincide, since coinciding draws have the same image. For finite laws the two chances are equal
exactly when no two distinct points, one of positive `μ`-mass and one of positive `ν`-mass, have
the same image; for one law `μ = ν`, exactly when `y` is injective on the support of `μ`.

## Main results

* `MeasureTheory.Measure.prod_setOf_comp_eq` — under `μ.prod ν` the pairs with the same image
  have measure `∑' w, μ {x | y x = w} * ν {x | y x = w}`.
* `MeasureTheory.tsum_measure_singleton_mul_le_tsum_fiber_mul` — the collision sum of the images
  is at least the collision sum of the points (no finiteness).
* `MeasureTheory.Measure.prod_setOf_fst_eq_snd_eq_prod_setOf_comp_eq_iff` — for finite `μ`, `ν`,
  equality of the two chances exactly when distinct points of positive `μ`-mass and of positive
  `ν`-mass have distinct images.
* `MeasureTheory.tsum_measure_singleton_mul_eq_tsum_fiber_mul_iff` — for one finite law, the two
  collision sums are equal exactly when `y` is injective on `{x | 0 < μ {x}}`.

## Modeling decisions

* **Countable outcomes.** `X` is countable with measurable singletons, so every measure on `X` is
  s-finite, the diagonal and the same-image set are countable unions of points, and every set is
  measurable. The image type `W` carries no structure: the image law is read through the fibres
  `{x | y x = w}`, and no measure on `W` is formed.
* **Extended reals.** All quantities are measure values or `tsum`s in `ℝ≥0∞`.

## Scope

* The equality cases are stated for finite laws (the diagonal then has finite measure); the
  inequality and the identity are stated without that hypothesis.
* Laws with a diffuse part on an uncountable space are not treated.

## Tags

collision probability, image law, injective on the support
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal

namespace MeasureTheory

variable {X W : Type*} [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]

/-- **The same-image probability.** Under `μ.prod ν` on a countable set with measurable points,
the pairs with the same image under `y` have measure `∑' w, μ {x | y x = w} * ν {x | y x = w}`. -/
theorem Measure.prod_setOf_comp_eq (μ ν : Measure X) (y : X → W) :
    (μ.prod ν) {p | y p.1 = y p.2} = ∑' w, μ {x | y x = w} * ν {x | y x = w} := by
  have hE : MeasurableSet {p : X × X | y p.1 = y p.2} := (Set.to_countable _).measurableSet
  have hfib : ∀ (κ : Measure X) (w : W),
      κ {x | y x = w} = InformationTheory.coverSum (fun x => κ {x}) y w := by
    intro κ w
    have h := tsum_subtype {x | y x = w} (fun x => κ {x})
    rw [Measure.tsum_indicator_apply_singleton _ _ (Set.to_countable _).measurableSet] at h
    rw [InformationTheory.coverSum, ← h]
    rfl
  rw [Measure.prod_apply hE, lintegral_countable']
  simp_rw [hfib μ]
  rw [InformationTheory.tsum_coverSum_mul]
  refine tsum_congr fun x => ?_
  rw [mul_comm]
  congr 2
  ext z
  simp [eq_comm]

/-- **Images collide at least as often as points.** For laws `μ`, `ν` on a countable set with
measurable points and any map `y`, `∑' x, μ {x} * ν {x} ≤ ∑' w, μ {x | y x = w} * ν {x | y x = w}`:
two independent draws have the same image at least as often as they coincide. -/
theorem tsum_measure_singleton_mul_le_tsum_fiber_mul (μ ν : Measure X) (y : X → W) :
    ∑' x, μ {x} * ν {x} ≤ ∑' w, μ {x | y x = w} * ν {x | y x = w} := by
  rw [← Measure.prod_setOf_fst_eq_snd, ← Measure.prod_setOf_comp_eq]
  exact measure_mono fun p (hp : p.1 = p.2) => by simp [hp]

/-- **Equality of the two collision chances.** For finite laws `μ`, `ν` on a countable set with
measurable points, two independent draws have the same image exactly as often as they coincide
iff no two distinct points, the first of positive `μ`-mass and the second of positive `ν`-mass,
have the same image. -/
theorem Measure.prod_setOf_fst_eq_snd_eq_prod_setOf_comp_eq_iff (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (y : X → W) :
    (μ.prod ν) {p | p.1 = p.2} = (μ.prod ν) {p | y p.1 = y p.2} ↔
      ∀ a b, 0 < μ {a} → 0 < ν {b} → y a = y b → a = b := by
  have hsub : {p : X × X | p.1 = p.2} ⊆ {p | y p.1 = y p.2} := fun p (hp : p.1 = p.2) => by
    simp [hp]
  have hfin : (μ.prod ν) {p : X × X | p.1 = p.2} ≠ ⊤ := measure_ne_top _ _
  have hD : MeasurableSet {p : X × X | p.1 = p.2} := (Set.to_countable _).measurableSet
  have hpt : ∀ a b : X, (μ.prod ν) {(a, b)} = μ {a} * ν {b} := fun a b => by
    rw [← Set.singleton_prod_singleton, Measure.prod_prod]
  constructor
  · intro h a b ha hb hab
    by_contra hne
    have h0 : (μ.prod ν) ({p : X × X | y p.1 = y p.2} \ {p | p.1 = p.2}) = 0 := by
      rw [measure_sdiff hsub hD.nullMeasurableSet hfin, h, tsub_self]
    have hmem : (a, b) ∈ {p : X × X | y p.1 = y p.2} \ {p | p.1 = p.2} := ⟨hab, hne⟩
    have h1 : (μ.prod ν) {(a, b)} = 0 := measure_mono_null (Set.singleton_subset_iff.2 hmem) h0
    rw [hpt] at h1
    exact (mul_ne_zero ha.ne' hb.ne') h1
  · intro hinj
    refine measure_eq_measure_of_null_sdiff hsub ?_
    rw [← Set.biUnion_of_singleton ({p : X × X | y p.1 = y p.2} \ {p | p.1 = p.2}),
      measure_biUnion_null_iff (Set.to_countable _)]
    rintro ⟨a, b⟩ ⟨hab, hne⟩
    rw [hpt]
    by_contra h0
    rcases mul_ne_zero_iff.1 h0 with ⟨ha, hb⟩
    exact hne (hinj a b (pos_iff_ne_zero.2 ha) (pos_iff_ne_zero.2 hb) hab)

/-- **Equality of the two collision sums of one law.** For a finite law `μ` on a countable set
with measurable points, `∑' x, μ {x} * μ {x} = ∑' w, μ {x | y x = w} * μ {x | y x = w}` exactly
when `y` is injective on the support `{x | 0 < μ {x}}`. -/
theorem tsum_measure_singleton_mul_eq_tsum_fiber_mul_iff (μ : Measure X) [IsFiniteMeasure μ]
    (y : X → W) :
    ∑' x, μ {x} * μ {x} = ∑' w, μ {x | y x = w} * μ {x | y x = w} ↔
      Set.InjOn y {x | 0 < μ {x}} := by
  rw [← Measure.prod_setOf_fst_eq_snd, ← Measure.prod_setOf_comp_eq,
    Measure.prod_setOf_fst_eq_snd_eq_prod_setOf_comp_eq_iff]
  exact ⟨fun h a ha b hb hab => h a b ha hb hab, fun h a b ha hb hab => h ha hb hab⟩

end MeasureTheory
