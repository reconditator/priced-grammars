/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import PricedGrammars.Classical.InformationTheory.DataProcessing
import PricedGrammars.Classical.Probability.Occupancy

/-!
# The exponent of a law on a countable set, and maps with bounded fibers

A law `μ` on a countable set `T` has the powered sums `Σ_x μ{x}^β` of its point masses; its exponent
is the infimum of the orders `β ≥ 0` at which the powered sum is finite, the abscissa of convergence
that reads the growth of the number of distinct values among independent draws (Karlin's occupancy
exponent). A map `f : T → Y` carries `μ` to the image law `f_* μ`, whose point mass at `y` is the
mass of the fiber over `y`. This module names the exponent and the fiber bound "at most `K` points
of positive mass share an image", and proves the elementary comparisons between a law and its image:
merging points never raises a powered sum of order in `(0, 1]`, hence never raises the exponent, and
a point's mass is at most the mass of its image, which is at most `K` times the largest mass of the
fiber when the fibers are bounded by `K`. Under bounded fibers merging loses at most a factor `K` in
a powered sum of positive order, so the image law has the exponent of the law.

## Main definitions

* `ProbabilityTheory.Occupancy.lawExponent` — `inf {β ≥ 0 : Σ_x μ{x}^β < ∞}`, in `ℝ`.
* `ProbabilityTheory.Occupancy.BoundedFibers` — every fiber of `f` meets the points of positive
  mass of `μ` in at most `K` points.

## Main results

* `ProbabilityTheory.Occupancy.lawExponent_nonneg`, `ProbabilityTheory.Occupancy.lawExponent_le`
  — the exponent is at least `0` and at most every order `β ≥ 0` of finite powered sum.
* `ProbabilityTheory.Occupancy.tsum_map_singleton_rpow_le` — on a countable set with measurable
  singletons, for `0 < β ≤ 1` the powered sum of the image law is at most that of the law.
* `ProbabilityTheory.Occupancy.lawExponent_map_le` — for a probability measure on a countable
  set with measurable singletons and any map to a space with measurable singletons, the exponent
  of the image law is at most the exponent of the law.
* `ProbabilityTheory.Occupancy.measure_singleton_le_map_singleton` — `μ{x} ≤ (f_* μ){f x}`.
* `ProbabilityTheory.Occupancy.BoundedFibers.map_singleton_le` — under bounded fibers,
  `(f_* μ){y} ≤ K · sup_{f x = y} μ{x}`.
* `ProbabilityTheory.Occupancy.tsum_rpow_ne_top_of_lawExponent_lt`,
  `ProbabilityTheory.Occupancy.tsum_map_rpow_ne_top_of_lawExponent_lt` — the powered sums are
  finite at every order above the exponent (point masses at most `1` with a finite sum; an image
  of a probability law on a countable set), with `ProbabilityTheory.Occupancy.tsum_map_singleton`
  the total mass of an image law.
* `ProbabilityTheory.Occupancy.BoundedFibers.tsum_rpow_le` — under bounded fibers and for
  `β > 0`, `Σ μ{x}^β ≤ K · Σ (f_* μ){y}^β`.
* `ProbabilityTheory.Occupancy.BoundedFibers.lawExponent_le_lawExponent_map`,
  `ProbabilityTheory.Occupancy.BoundedFibers.lawExponent_map_eq` — under bounded fibers the image
  law of a probability law on a countable set has the exponent of the law.
* `ProbabilityTheory.Occupancy.BoundedFibers.pos`,
  `ProbabilityTheory.Occupancy.BoundedFibers.exists_map_singleton_le` — the bound of bounded
  fibers of a probability law is positive; an image of positive mass has a preimage carrying a
  `1/K` share of it.

## Modeling decisions

* **Laws are measures on a countable type.** `μ : Measure T` with `[Countable T]` and
  `[MeasurableSingletonClass T]`, the setting of the occupancy statements of
  `ProbabilityTheory.Occupancy`; point masses `μ{x}` and powered sums live in `ℝ≥0∞`, with
  `ENNReal.rpow`'s conventions (`0^0 = 1`).
* **The exponent is a real infimum over nonnegative orders.** `lawExponent μ` is the `sInf` in `ℝ`
  of `{β : ℝ | 0 ≤ β ∧ Σ' x, μ{x}^β ≠ ⊤}`, the same shape as the discovery exponent of a
  derivation law. JUNK VALUE `0` when no order has a finite powered sum (the empty `sInf`); for a
  probability measure on a countable type the order `1` always qualifies, so this does not occur
  there.
* **The image law is `Measure.map`.** Every map out of a countable type with measurable
  singletons is measurable, so `f_* μ` has the fiber masses of `InformationTheory.coverSum`
  (`InformationTheory.map_singleton_eq_coverSum`).
* **Fibers are counted by `Set.encard`**, in `ℕ∞`, so an infinite fiber never meets a finite
  bound by a junk value; only points of positive mass are counted.
* **Finiteness above the exponent** asks the point masses to be at most `1` and to have a finite
  sum; without the second every order can have an infinite powered sum, and the exponent is then the
  junk value `0` of an empty infimum, with no finiteness above it.

## Scope

Without bounded fibers the exponent comparison is one-sided (`≤`); both it and the equality under
bounded fibers ask a probability measure. Any statement on counting functions, distinct counts or
limits of the image law, and any strata or pressure statement are not proved here. The upper bound
on the mass of an image is in terms of the supremum of the fiber's point masses, not of a powered
sum.

## Tags

occupancy exponent, powered sum, pushforward, fiber, abscissa of convergence
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory.Occupancy

variable {T Y : Type*} [MeasurableSpace T]

/-- **The exponent of a law** `μ` on a countable set: the infimum of the orders `β ≥ 0` at which the
powered sum `Σ_x μ{x}^β` of the point masses is finite, `inf {β ≥ 0 : Σ_x μ{x}^β < ∞}`. JUNK VALUE
`0` when no order has a finite powered sum. -/
noncomputable def lawExponent (μ : Measure T) : ℝ :=
  sInf {β : ℝ | 0 ≤ β ∧ ∑' x, μ {x} ^ β ≠ ⊤}

/-- The exponent of a law is nonnegative. -/
theorem lawExponent_nonneg (μ : Measure T) : 0 ≤ lawExponent μ :=
  Real.sInf_nonneg fun _ hβ => hβ.1

/-- The exponent of a law is at most every nonnegative order of finite powered sum. -/
theorem lawExponent_le (μ : Measure T) {β : ℝ} (hβ : 0 ≤ β) (h : ∑' x, μ {x} ^ β ≠ ⊤) :
    lawExponent μ ≤ β :=
  csInf_le ⟨0, fun _ hγ => hγ.1⟩ ⟨hβ, h⟩

/-- **At most `K` points of positive mass share an image**: every fiber of `f` meets the points of
positive mass of `μ` in at most `K` points. -/
def BoundedFibers (f : T → Y) (μ : Measure T) (K : ℕ) : Prop :=
  ∀ y, (f ⁻¹' {y} ∩ {x | μ {x} ≠ 0}).encard ≤ K

variable [Countable T] [MeasurableSingletonClass T] [MeasurableSpace Y]
  [MeasurableSingletonClass Y]

/-- **A point's mass is at most the mass of its image**: `μ{x} ≤ (f_* μ){f x}`. -/
theorem measure_singleton_le_map_singleton (μ : Measure T) (f : T → Y) (x : T) :
    μ {x} ≤ μ.map f {f x} := by
  rw [InformationTheory.map_singleton_eq_coverSum]
  exact ENNReal.le_tsum (f := fun a : {z : T // f z = f x} => μ {a.1}) ⟨x, rfl⟩

/-- **Merging points never raises a powered sum of order in `(0, 1]`**: for `0 < β ≤ 1`,
`Σ_y (f_* μ){y}^β ≤ Σ_x μ{x}^β`. -/
theorem tsum_map_singleton_rpow_le (μ : Measure T) (f : T → Y) {β : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) : ∑' y, μ.map f {y} ^ β ≤ ∑' x, μ {x} ^ β := by
  simp_rw [InformationTheory.map_singleton_eq_coverSum]
  calc ∑' y, InformationTheory.coverSum (fun a => μ {a}) f y ^ β
      ≤ ∑' y, InformationTheory.coverSum (fun a => μ {a} ^ β) f y :=
        ENNReal.tsum_le_tsum fun y => ENNReal.rpow_tsum_le_tsum_rpow _ hβ0 hβ1
    _ = ∑' x, μ {x} ^ β := InformationTheory.tsum_coverSum _ f

/-- **The image law has exponent at most the law's**: for a probability measure `μ` on a
countable set and any map `f`, the exponent of `f_* μ` is at most the exponent of `μ`. -/
theorem lawExponent_map_le (μ : Measure T) [IsProbabilityMeasure μ] (f : T → Y) :
    lawExponent (μ.map f) ≤ lawExponent μ := by
  have hle1 : ∀ x, μ {x} ≤ 1 := fun x => prob_le_one
  have hone : ∑' x, μ {x} ^ (1 : ℝ) ≠ ⊤ := by
    simp_rw [ENNReal.rpow_one, InformationTheory.tsum_measure_singleton μ]
    exact measure_ne_top μ _
  have hmono : ∀ {β γ : ℝ}, β ≤ γ → ∑' x, μ {x} ^ β ≠ ⊤ → ∑' x, μ {x} ^ γ ≠ ⊤ :=
    fun hβγ h => ne_top_of_le_ne_top h
      (ENNReal.tsum_le_tsum fun x => ENNReal.rpow_le_rpow_of_exponent_ge (hle1 x) hβγ)
  refine le_of_forall_gt fun c hc => ?_
  have hne : {β : ℝ | 0 ≤ β ∧ ∑' x, μ {x} ^ β ≠ ⊤}.Nonempty := ⟨1, zero_le_one, hone⟩
  obtain ⟨β, ⟨-, hβ⟩, hβc⟩ := exists_lt_of_csInf_lt hne hc
  have hc0 : 0 < c := (lawExponent_nonneg μ).trans_lt hc
  set γ : ℝ := min 1 (max β (c / 2)) with hγ
  have hγ0 : 0 < γ := lt_min one_pos (lt_max_of_lt_right (half_pos hc0))
  have hγ1 : γ ≤ 1 := min_le_left _ _
  have hγc : γ < c :=
    (min_le_right _ _).trans_lt (max_lt hβc (half_lt_self hc0))
  have hγμ : ∑' x, μ {x} ^ γ ≠ ⊤ := by
    rcases le_total β 1 with hβ1 | hβ1
    · exact hmono (le_min hβ1 (le_max_left _ _)) hβ
    · rwa [hγ, min_eq_left (le_max_of_le_left hβ1)]
  exact (lawExponent_le _ hγ0.le (ne_top_of_le_ne_top hγμ
    (tsum_map_singleton_rpow_le μ f hγ0 hγ1))).trans_lt hγc

/-- **Under bounded fibers, an image's mass is at most `K` times the largest mass of its
fiber**: `(f_* μ){y} ≤ K · sup_{f x = y} μ{x}` when at most `K` points of positive mass share
an image. -/
theorem BoundedFibers.map_singleton_le {μ : Measure T} {f : T → Y} {K : ℕ}
    (h : BoundedFibers f μ K) (y : Y) :
    μ.map f {y} ≤ K * ⨆ x : {z : T // f z = y}, μ {x.1} := by
  set A : Set T := f ⁻¹' {y} ∩ {x | μ {x} ≠ 0} with hA
  have hAfin : A.Finite := Set.finite_of_encard_le_coe (h y)
  set M : ℝ≥0∞ := ⨆ x : {z : T // f z = y}, μ {x.1} with hM
  rw [InformationTheory.map_singleton_eq_coverSum, InformationTheory.coverSum]
  have hsub : ∑' a : {z : T // f z = y}, μ {a.1} = ∑' x, A.indicator (fun x => μ {x}) x := by
    refine (tsum_subtype (f ⁻¹' {y}) fun x => μ {x}).trans (tsum_congr fun x => ?_)
    by_cases hx : μ {x} = 0
    · simp [Set.indicator, A, hx]
    · classical
      rw [Set.indicator_apply, Set.indicator_apply]
      exact if_congr ⟨fun hy => ⟨hy, hx⟩, fun hy => hy.1⟩ rfl rfl
  rw [hsub]
  calc ∑' x, A.indicator (fun x => μ {x}) x = ∑ x ∈ hAfin.toFinset, μ {x} := by
        rw [tsum_eq_sum (s := hAfin.toFinset) fun x hx =>
          Set.indicator_of_notMem (by simpa using hx) _]
        exact Finset.sum_congr rfl fun x hx => Set.indicator_of_mem (by simpa using hx) _
    _ ≤ ∑ x ∈ hAfin.toFinset, M := Finset.sum_le_sum fun x hx =>
        le_iSup_of_le (⟨x, ((Set.Finite.mem_toFinset hAfin).1 hx).1⟩ : {z : T // f z = y})
          le_rfl
    _ = hAfin.toFinset.card * M := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ K * M := by
        gcongr
        have hc : A.encard ≤ K := h y
        rw [← hAfin.coe_toFinset, Set.encard_coe_eq_coe_finsetCard] at hc
        exact_mod_cast hc

open Filter Topology in
/-- **Finite powered sums strictly above the exponent**: for a law with point masses at most `1`
whose masses have a finite sum, the powered sum of every order above the exponent is finite. -/
theorem tsum_rpow_ne_top_of_lawExponent_lt {T : Type*} [MeasurableSpace T]
    (μ : MeasureTheory.Measure T) (hle : ∀ (x : T), (μ : Set T → ENNReal) {x} ≤ (1 : ENNReal))
    (h1 : ∑' (x : T), (μ : Set T → ENNReal) {x} ≠ ⊤) {β : ℝ}
    (hβ : ProbabilityTheory.Occupancy.lawExponent μ < β) : ∑' (x : T), (μ : Set T → ENNReal) {x} ^ β
    ≠ ⊤ := by
  have hne : {β : ℝ | 0 ≤ β ∧ ∑' x, μ {x} ^ β ≠ ⊤}.Nonempty :=
    ⟨1, zero_le_one, by simpa using h1⟩
  obtain ⟨b, ⟨-, hb⟩, hbβ⟩ := exists_lt_of_csInf_lt hne hβ
  exact ne_top_of_le_ne_top hb
    (ENNReal.tsum_le_tsum fun x => ENNReal.rpow_le_rpow_of_exponent_ge (hle x) hbβ.le)

open Filter Topology in
/-- The point masses of an image law have the total mass of the law. -/
theorem tsum_map_singleton {T : Type*} {Y : Type*} [MeasurableSpace T] [Countable T]
    [MeasurableSingletonClass T] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (μ : MeasureTheory.Measure T) (f : T → Y) :
    ∑' (y : Y), (MeasureTheory.Measure.map f μ : Set Y → ENNReal) {y} =
      (μ : Set T → ENNReal) Set.univ := by
  simp_rw [InformationTheory.map_singleton_eq_coverSum]
  rw [InformationTheory.tsum_coverSum, InformationTheory.tsum_measure_singleton]

open Filter Topology in
/-- **Finite powered sums of an image law strictly above its exponent.** Here the image is that of a
probability law on a countable set. -/
theorem tsum_map_rpow_ne_top_of_lawExponent_lt {T : Type*} {Y : Type*} [MeasurableSpace T]
    [Countable T] [MeasurableSingletonClass T] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (μ : MeasureTheory.Measure T) [MeasureTheory.IsProbabilityMeasure μ] (f : T → Y) {β : ℝ}
    (hβ : ProbabilityTheory.Occupancy.lawExponent (MeasureTheory.Measure.map f μ) < β) : ∑' (y : Y),
    (MeasureTheory.Measure.map f μ : Set Y → ENNReal) {y} ^ β ≠ ⊤ := by
  have := Measure.isProbabilityMeasure_map (μ := μ) (measurable_of_countable f).aemeasurable
  refine tsum_rpow_ne_top_of_lawExponent_lt _ (fun _ => prob_le_one) ?_ hβ
  rw [tsum_map_singleton]
  exact measure_ne_top μ _

open Filter Topology in
/-- **Under bounded fibres a powered sum is at most `K` times that of the image law**: for
`β > 0`, `Σ_x μ{x}^β ≤ K · Σ_y (f_* μ){y}^β` when at most `K` points of positive mass share an
image. -/
theorem BoundedFibers.tsum_rpow_le {T : Type*} {Y : Type*} [MeasurableSpace T] [Countable T]
    [MeasurableSingletonClass T] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {μ : MeasureTheory.Measure T} {f : T → Y} {K : ℕ}
    (h : ProbabilityTheory.Occupancy.BoundedFibers f μ K) {β : ℝ} (hβ : (0 : ℝ) < β) : ∑' (x : T),
    (μ : Set T → ENNReal) {x} ^ β ≤ (↑K : ENNReal) * ∑' (y : Y), (MeasureTheory.Measure.map f μ :
    Set Y → ENNReal) {y} ^ β := by
  rw [← InformationTheory.tsum_coverSum (fun x => μ {x} ^ β) f, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun y => ?_
  set A : Set T := f ⁻¹' {y} ∩ {x | μ {x} ≠ 0} with hA
  have hAfin : A.Finite := Set.finite_of_encard_le_coe (h y)
  rw [InformationTheory.coverSum]
  have hsub : ∑' a : {z : T // f z = y}, μ {a.1} ^ β =
      ∑' x, A.indicator (fun x => μ {x} ^ β) x := by
    refine (tsum_subtype (f ⁻¹' {y}) fun x => μ {x} ^ β).trans (tsum_congr fun x => ?_)
    by_cases hx : μ {x} = 0
    · simp [Set.indicator, A, hx, ENNReal.zero_rpow_of_pos hβ]
    · classical
      rw [Set.indicator_apply, Set.indicator_apply]
      exact if_congr ⟨fun hy => ⟨hy, hx⟩, fun hy => hy.1⟩ rfl rfl
  rw [hsub]
  calc ∑' x, A.indicator (fun x => μ {x} ^ β) x = ∑ x ∈ hAfin.toFinset, μ {x} ^ β := by
        rw [tsum_eq_sum (s := hAfin.toFinset) fun x hx =>
          Set.indicator_of_notMem (by simpa using hx) _]
        exact Finset.sum_congr rfl fun x hx => Set.indicator_of_mem (by simpa using hx) _
    _ ≤ ∑ x ∈ hAfin.toFinset, μ.map f {y} ^ β := Finset.sum_le_sum fun x hx => by
        have hfx : f x = y := ((Set.Finite.mem_toFinset hAfin).1 hx).1
        rw [← hfx]
        exact ENNReal.rpow_le_rpow (measure_singleton_le_map_singleton μ f x) hβ.le
    _ = hAfin.toFinset.card * μ.map f {y} ^ β := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ K * μ.map f {y} ^ β := by
        gcongr
        have hc : A.encard ≤ K := h y
        rw [← hAfin.coe_toFinset, Set.encard_coe_eq_coe_finsetCard] at hc
        exact_mod_cast hc

open Filter Topology in
/-- **Under bounded fibres the law has exponent at most the image law's.** Here the law is a
probability law on a countable set. -/
theorem BoundedFibers.lawExponent_le_lawExponent_map {T : Type*} {Y : Type*} [MeasurableSpace T]
    [Countable T] [MeasurableSingletonClass T] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (μ : MeasureTheory.Measure T) [MeasureTheory.IsProbabilityMeasure μ] {f : T → Y} {K : ℕ}
    (h : ProbabilityTheory.Occupancy.BoundedFibers f μ K) : ProbabilityTheory.Occupancy.lawExponent
    μ ≤ ProbabilityTheory.Occupancy.lawExponent (MeasureTheory.Measure.map f μ) := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  have hc0 : 0 < c := (lawExponent_nonneg _).trans_lt hc
  refine lawExponent_le μ hc0.le (ne_top_of_le_ne_top ?_ (h.tsum_rpow_le hc0))
  exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top K)
    (tsum_map_rpow_ne_top_of_lawExponent_lt μ f hc)

open Filter Topology in
/-- **Under bounded fibres the image law has the exponent of the law**: merging at most `K` points
of positive mass into one image leaves the exponent unchanged. Here the law is a probability law on
a countable set. -/
theorem BoundedFibers.lawExponent_map_eq {T : Type*} {Y : Type*} [MeasurableSpace T] [Countable T]
    [MeasurableSingletonClass T] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (μ : MeasureTheory.Measure T) [MeasureTheory.IsProbabilityMeasure μ] {f : T → Y} {K : ℕ}
    (h : ProbabilityTheory.Occupancy.BoundedFibers f μ K) : ProbabilityTheory.Occupancy.lawExponent
    (MeasureTheory.Measure.map f μ) = ProbabilityTheory.Occupancy.lawExponent μ :=
  le_antisymm (lawExponent_map_le μ f) (h.lawExponent_le_lawExponent_map μ)

open Filter Topology in
/-- **Bounded fibres need a positive bound**: a probability law has a point of positive mass, and
its fibre counts it. -/
theorem BoundedFibers.pos {T : Type*} {Y : Type*} [MeasurableSpace T] [Countable T]
    [MeasurableSingletonClass T] {μ : MeasureTheory.Measure T}
    [MeasureTheory.IsProbabilityMeasure μ] {f : T → Y} {K : ℕ}
    (h : ProbabilityTheory.Occupancy.BoundedFibers f μ K) : (0 : ℕ) < K := by
  obtain ⟨x, hx⟩ : ∃ x, μ {x} ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    have h0 : μ Set.univ = 0 := by
      rw [← InformationTheory.tsum_measure_singleton]
      simp [hcon]
    simp at h0
  have h1 : (1 : ℕ∞) ≤ K := by
    calc (1 : ℕ∞) = ({x} : Set T).encard := Set.encard_singleton x |>.symm
      _ ≤ (f ⁻¹' {f x} ∩ {z | μ {z} ≠ 0}).encard :=
          Set.encard_le_encard (Set.singleton_subset_iff.2 ⟨rfl, hx⟩)
      _ ≤ K := h (f x)
  exact_mod_cast h1

open Filter Topology in
/-- **An image of positive mass has a preimage carrying a `1/K` share of it**: under bounded
fibres, `(f_* μ){y} ≤ K · μ{x}` for some `x` with `f x = y`. -/
theorem BoundedFibers.exists_map_singleton_le {T : Type*} {Y : Type*} [MeasurableSpace T]
    [Countable T] [MeasurableSingletonClass T] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {μ : MeasureTheory.Measure T} {f : T → Y} {K : ℕ}
    (h : ProbabilityTheory.Occupancy.BoundedFibers f μ K) {y : Y}
    (hy : (MeasureTheory.Measure.map f μ : Set Y → ENNReal) {y} ≠ (0 : ENNReal)) : ∃ x, f x = y ∧
    (MeasureTheory.Measure.map f μ : Set Y → ENNReal) {y} ≤ (↑K : ENNReal) * (μ : Set T → ENNReal)
    {x} := by
  set A : Set T := f ⁻¹' {y} ∩ {x | μ {x} ≠ 0} with hA
  have hAfin : A.Finite := Set.finite_of_encard_le_coe (h y)
  have hle := h.map_singleton_le y
  rcases hAfin.toFinset.eq_empty_or_nonempty with hemp | hne
  · refine absurd ?_ hy
    refine le_antisymm (hle.trans ?_) bot_le
    have : (⨆ x : {z : T // f z = y}, μ {x.1}) = 0 := by
      refine ENNReal.iSup_eq_zero.2 fun x => ?_
      by_contra hx
      have hmem : x.1 ∈ hAfin.toFinset := (Set.Finite.mem_toFinset hAfin).2 ⟨x.2, hx⟩
      simp [hemp] at hmem
    simp [this]
  · obtain ⟨a, ha, hmax⟩ := hAfin.toFinset.exists_max_image (fun x => μ {x}) hne
    have haA : a ∈ A := (Set.Finite.mem_toFinset hAfin).1 ha
    refine ⟨a, haA.1, hle.trans ?_⟩
    gcongr
    refine iSup_le fun x => ?_
    by_cases hx : μ {x.1} = 0
    · simp [hx]
    · exact hmax x.1 ((Set.Finite.mem_toFinset hAfin).2 ⟨x.2, hx⟩)

end ProbabilityTheory.Occupancy
