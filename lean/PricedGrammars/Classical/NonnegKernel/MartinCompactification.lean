/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.MetricSpace.Polish
public import PricedGrammars.Classical.NonnegKernel.MartinKernel
import PricedGrammars.Classical.Topology.ENNRealSemicontinuity

/-!
# The Martin compactification

For a nonnegative kernel `K` on a type `ι` and a reference measure `π`, the *Martin
compactification* is the closure of the embedded index `y ↦ (K_π(·, y), 1_{y})` in the product
`(ι → [0, ∞]) × (ι → [0, ∞])`, where `K_π = NonnegKernel.martinKernel K π`. The second coordinate,
the indicator of `{y}`, keeps the embedded states apart and isolated; the *Martin boundary* is the
set of points where it vanishes. The extended Martin kernel `K_π(x, ξ)` is the first coordinate
read at `x`. This module gives the topology and the Borel structure, the decomposition into the
embedded index and the boundary, the properties of the extended kernel (continuity, the bound,
excessiveness, the reference mass, harmonicity at the boundary for finitely supported rows), and
the criterion for convergence to the boundary.

## Main definitions

* `NonnegKernel.martinEmbedding K π` — `y ↦ (K_π(·, y), indicator of {y})`.
* `NonnegKernel.MartinCompactification K π` — the closure of its range, as a subtype.
* `NonnegKernel.martinBoundary K π` — the points whose second coordinate is zero.
* `NonnegKernel.martinKernelAt x ξ` — the extended Martin kernel `K_π(x, ξ)`.
* `NonnegKernel.MartinCompactification.ofIndex K π` — the embedded state as a point;
  `NonnegKernel.MartinCompactification.toIndex K π` — the state of a point (`none` on the
  boundary).

## Main results

* Instances: compact and Hausdorff for every `ι`; second countable, metrisable and Polish, with a
  Borel σ-algebra (`BorelSpace`, hence standard Borel), for countable `ι`.
* `NonnegKernel.MartinCompactification.ofIndex_injective`,
  `NonnegKernel.MartinCompactification.isOpen_singleton_ofIndex`,
  `NonnegKernel.MartinCompactification.isOpen_range_ofIndex`,
  `NonnegKernel.MartinCompactification.denseRange_ofIndex` — the embedded index is injective,
  discrete, open and dense; `NonnegKernel.MartinCompactification.range_ofIndex` — its complement is
  the boundary; `NonnegKernel.MartinCompactification.isClosed_martinBoundary`,
  `NonnegKernel.MartinCompactification.isCompact_martinBoundary`.
* `NonnegKernel.martinKernelAt_ofIndex` — on the embedded index the extended kernel is the
  Martin kernel; `NonnegKernel.continuous_martinKernelAt`, `NonnegKernel.measurable_martinKernelAt`;
  `NonnegKernel.martinKernelAt_le`, `NonnegKernel.martinKernelAt_ne_top` — under a Martin
  reference, `K_π(x, ξ) ≤ G(x, x) / (π G)(x) < ∞` at every point.
* `NonnegKernel.injOn_martinKernelAt` — a boundary point is determined by `K_π(·, ξ)`.
* `NonnegKernel.isExcessive_martinKernelAt` — `K_π(·, ξ)` is excessive at every point, with no
  hypothesis.
* `NonnegKernel.tsum_mul_martinKernelAt_le_one` — under a Martin reference, the reference mass
  `∑' o, π o * K_π(o, ξ)` is at most one at every point; one on the embedded index
  (`NonnegKernel.tsum_mul_martinKernelAt_ofIndex`) and at every point when `π` has finite support
  (`NonnegKernel.tsum_mul_martinKernelAt_eq_one_of_finite`).
* `NonnegKernel.isHarmonic_martinKernelAt_of_finite` — under a Martin reference, when every row of
  `K` has finite support, `K_π(·, ξ)` is harmonic at every boundary point.
* `NonnegKernel.IsMartinReference.green_apply_ne_top`, `NonnegKernel.IsMartinReference.entry_ne_top`
  — under a Martin reference the Green kernel and the entries of `K` are finite.
* `NonnegKernel.MartinCompactification.tendsto_nhds_iff` — convergence is coordinatewise;
  `NonnegKernel.MartinCompactification.mem_martinBoundary_of_tendsto`,
  `NonnegKernel.MartinCompactification.tendsto_ofIndex_iff`,
  `NonnegKernel.MartinCompactification.exists_tendsto_ofIndex` — along states leaving every finite
  set, convergence holds exactly when the Martin columns converge at every `x`, and the limit is a
  boundary point.
* `NonnegKernel.MartinCompactification.measurable_ofIndex` (discrete σ-algebra on `ι`),
  `NonnegKernel.MartinCompactification.measurable_toIndex`,
  `NonnegKernel.MartinCompactification.measurableSet_martinBoundary` (countable `ι`).

## Modeling decisions

* **The carrier** is the closure in a product of copies of `[0, ∞]`, so compactness is Tychonoff's
  and, on a countable index, metrisability is Urysohn's: no metric is chosen. The second
  coordinate, the indicator of `{y}`, is the classical device that makes the embedded index open
  and discrete; it vanishes exactly on the boundary.
* **The extended kernel** `NonnegKernel.martinKernelAt` is a coordinate projection, hence
  continuous with no hypothesis; it is defined at every point, its values on the embedded index
  are the Martin kernel, and its bound and normalisation are stated under
  `NonnegKernel.IsMartinReference`.
* **The σ-algebra** is the one the subtype of the product inherits (the coordinate σ-algebra); on a
  countable index it is the Borel σ-algebra (the `BorelSpace` instance is inferred), and the
  coordinate maps are measurable on every index.
* **Infinite entries.** Excessiveness and the bound of the reference mass pass to the closure by
  lower semicontinuity of `p ↦ ∑' j, a j * p j` (`ENNReal.lowerSemicontinuous_const_mul`), which
  holds with infinite coefficients.
* **The state of a point** is `NonnegKernel.MartinCompactification.toIndex`, valued in `Option ι`,
  `none` on the boundary.

## Scope

* The second countable, metrisable, Polish and Borel structures and the measurability of the
  boundary and of `toIndex` are given for countable `ι` only; compactness, the decomposition, the
  extended kernel and the convergence criterion hold on every index.
* Harmonicity of `K_π(·, ξ)` at a boundary point is proved only when every row of `K` has finite
  support; with infinite rows only excessiveness is claimed here.
* The reference mass at a boundary point is claimed equal to one only for a reference of finite
  support; for a reference of infinite support only the bound by one is claimed.
* Convergence of the chain to the boundary, the exit law and the representation of harmonic
  functions are not treated here.

## References

J. L. Doob, *Discrete potential theory and boundaries*, J. Math. Mech. 8 (1959);
G. A. Hunt, *Markoff chains and Martin boundaries*, Illinois J. Math. 4 (1960);
W. Woess, *Denumerable Markov Chains*, EMS 2009, ch. 7.

## Tags

Martin compactification, Martin boundary, Martin kernel, compactification, excessive function,
harmonic function
-/

@[expose] public section

noncomputable section

open scoped ENNReal Topology

open Filter Set

namespace NonnegKernel

variable {ι : Type*}

/-! ## The embedding and the compactification -/

/-- The **Martin embedding** of the index: `y` goes to the pair of its Martin column
`x ↦ K_π(x, y)` and the indicator of `{y}`; the second coordinate separates the states. -/
def martinEmbedding (K : NonnegKernel ι) (π : ι → ℝ≥0∞) (y : ι) : (ι → ℝ≥0∞) × (ι → ℝ≥0∞) :=
  (fun x => martinKernel K π x y, ({y} : Set ι).indicator 1)

/-- The **Martin compactification** of `K` at the reference measure `π`: the closure of the
embedded index in the product `(ι → [0, ∞]) × (ι → [0, ∞])` of copies of `[0, ∞]`. -/
abbrev MartinCompactification (K : NonnegKernel ι) (π : ι → ℝ≥0∞) : Type _ :=
  ↥(closure (Set.range (martinEmbedding K π)))

/-- The **extended Martin kernel** `K_π(x, ξ)`: the first coordinate of a point `ξ` of the Martin
compactification, read at `x`. -/
def martinKernelAt {K : NonnegKernel ι} {π : ι → ℝ≥0∞} (x : ι)
    (ξ : MartinCompactification K π) : ℝ≥0∞ :=
  (ξ : (ι → ℝ≥0∞) × (ι → ℝ≥0∞)).1 x

/-- The **Martin boundary**: the points of the compactification whose second coordinate vanishes,
the points that are not embedded states. -/
def martinBoundary (K : NonnegKernel ι) (π : ι → ℝ≥0∞) : Set (MartinCompactification K π) :=
  {ξ | (ξ : (ι → ℝ≥0∞) × (ι → ℝ≥0∞)).2 = 0}

namespace MartinCompactification

variable {K : NonnegKernel ι} {π : ι → ℝ≥0∞}

/-- The Martin compactification is compact. -/
instance : CompactSpace (MartinCompactification K π) :=
  isCompact_iff_compactSpace.1 isClosed_closure.isCompact

/-- On a countable index the Martin compactification is a Polish space. -/
instance [Countable ι] : PolishSpace (MartinCompactification K π) :=
  isClosed_closure.polishSpace

variable (K π) in
/-- The **embedded state** `y` as a point of the Martin compactification. -/
def ofIndex (y : ι) : MartinCompactification K π :=
  ⟨martinEmbedding K π y, subset_closure ⟨y, rfl⟩⟩

theorem coe_ofIndex (y : ι) :
    (ofIndex K π y : (ι → ℝ≥0∞) × (ι → ℝ≥0∞)) = martinEmbedding K π y := rfl

/-- A closed set of the product containing every embedded state contains the compactification. -/
theorem coe_mem_of_isClosed {C : Set ((ι → ℝ≥0∞) × (ι → ℝ≥0∞))} (hC : IsClosed C)
    (h : ∀ y, martinEmbedding K π y ∈ C) (ξ : MartinCompactification K π) :
    (ξ : (ι → ℝ≥0∞) × (ι → ℝ≥0∞)) ∈ C :=
  closure_minimal (Set.range_subset_iff.2 h) hC ξ.2

theorem snd_ofIndex_apply_self (y : ι) :
    (ofIndex K π y : (ι → ℝ≥0∞) × (ι → ℝ≥0∞)).2 y = 1 :=
  Set.indicator_of_mem (Set.mem_singleton y) _

theorem snd_ofIndex_apply_of_ne {x y : ι} (h : x ≠ y) :
    (ofIndex K π y : (ι → ℝ≥0∞) × (ι → ℝ≥0∞)).2 x = 0 :=
  Set.indicator_of_notMem (show x ∉ ({y} : Set ι) from h) _

/-- The embedding of the index is injective. -/
theorem ofIndex_injective : Function.Injective (ofIndex K π) := by
  intro y z h
  by_contra hyz
  have h1 := snd_ofIndex_apply_self (K := K) (π := π) y
  rw [h, snd_ofIndex_apply_of_ne hyz] at h1
  exact zero_ne_one h1

/-- A point whose second coordinate is nonzero at `y` is the embedded state `y`. -/
theorem eq_ofIndex_of_snd_ne_zero {ξ : MartinCompactification K π} {y : ι}
    (h : (ξ : (ι → ℝ≥0∞) × (ι → ℝ≥0∞)).2 y ≠ 0) : ξ = ofIndex K π y := by
  set V : Set ((ι → ℝ≥0∞) × (ι → ℝ≥0∞)) := {p | 0 < p.2 y}
  have hV : IsOpen V := isOpen_lt continuous_const ((continuous_apply y).comp continuous_snd)
  have hsub : V ∩ Set.range (martinEmbedding K π) ⊆ {martinEmbedding K π y} := by
    rintro _ ⟨hp, z, rfl⟩
    by_cases hzy : y = z
    · rw [hzy]; rfl
    · exact absurd hp (by simpa [V, martinEmbedding] using hzy)
  have hmem : (ξ : (ι → ℝ≥0∞) × (ι → ℝ≥0∞)) ∈ closure {martinEmbedding K π y} :=
    closure_mono hsub (hV.inter_closure ⟨pos_iff_ne_zero.2 h, ξ.2⟩)
  rw [closure_singleton] at hmem
  exact Subtype.ext hmem

/-- Each embedded state is an isolated point of the compactification. -/
theorem isOpen_singleton_ofIndex (y : ι) : IsOpen {ofIndex K π y} := by
  have : {ofIndex K π y} =
      (fun ξ : MartinCompactification K π => (ξ : (ι → ℝ≥0∞) × (ι → ℝ≥0∞)).2 y) ⁻¹' Ioi 0 := by
    ext ξ
    simp only [mem_singleton_iff, mem_preimage, mem_Ioi]
    constructor
    · rintro rfl
      rw [snd_ofIndex_apply_self]
      exact one_pos
    · exact fun h => eq_ofIndex_of_snd_ne_zero h.ne'
  rw [this]
  exact isOpen_Ioi.preimage ((continuous_apply y).comp (continuous_snd.comp continuous_subtype_val))

/-- The embedded index is open in the compactification. -/
theorem isOpen_range_ofIndex : IsOpen (Set.range (ofIndex K π)) := by
  have h := isOpen_iUnion fun y => isOpen_singleton_ofIndex (K := K) (π := π) y
  rwa [Set.iUnion_singleton_eq_range] at h

/-- The embedded index is dense in the compactification. -/
theorem denseRange_ofIndex : DenseRange (ofIndex K π) := by
  rw [denseRange_iff_closure_range,
    Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, ← Set.range_comp]
  exact Set.preimage_eq_univ_iff.2 fun p hp => by
    obtain ⟨ξ, rfl⟩ := hp
    exact ξ.2

/-! ### The boundary and the embedded index -/

theorem mem_martinBoundary_iff {ξ : MartinCompactification K π} :
    ξ ∈ martinBoundary K π ↔ (ξ : (ι → ℝ≥0∞) × (ι → ℝ≥0∞)).2 = 0 := Iff.rfl

/-- An embedded state is not on the boundary. -/
theorem ofIndex_notMem_martinBoundary (y : ι) : ofIndex K π y ∉ martinBoundary K π := by
  intro h
  have h1 := snd_ofIndex_apply_self (K := K) (π := π) y
  rw [mem_martinBoundary_iff.1 h] at h1
  exact zero_ne_one h1

/-- **The compactification is the embedded index and the boundary**: a point is off the boundary
exactly when it is an embedded state. -/
theorem notMem_martinBoundary_iff {ξ : MartinCompactification K π} :
    ξ ∉ martinBoundary K π ↔ ∃ y, ofIndex K π y = ξ := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := Function.ne_iff.1 (mt mem_martinBoundary_iff.2 h)
    exact ⟨y, (eq_ofIndex_of_snd_ne_zero hy).symm⟩
  · rintro ⟨y, rfl⟩
    exact ofIndex_notMem_martinBoundary y

/-- **The embedded index is the complement of the boundary**: the range of
`NonnegKernel.MartinCompactification.ofIndex` is the complement of the Martin boundary in the
compactification. -/
theorem range_ofIndex : Set.range (ofIndex K π) = (martinBoundary K π)ᶜ := by
  ext ξ
  rw [Set.mem_compl_iff, notMem_martinBoundary_iff, Set.mem_range]

/-- The Martin boundary is closed. -/
theorem isClosed_martinBoundary : IsClosed (martinBoundary K π) :=
  isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const

/-- The Martin boundary is compact. -/
theorem isCompact_martinBoundary : IsCompact (martinBoundary K π) :=
  isClosed_martinBoundary.isCompact

variable (K π) in
/-- The **state of a point**: `some y` at the embedded state `y`, `none` on the boundary. -/
def toIndex (ξ : MartinCompactification K π) : Option ι := by
  classical
  exact if h : ∃ y, ofIndex K π y = ξ then some h.choose else none

theorem toIndex_ofIndex (y : ι) : toIndex K π (ofIndex K π y) = some y := by
  have h : ∃ z, ofIndex K π z = ofIndex K π y := ⟨y, rfl⟩
  simp only [toIndex, dif_pos h]
  exact congrArg some (ofIndex_injective h.choose_spec)

theorem toIndex_eq_some_iff {ξ : MartinCompactification K π} {y : ι} :
    toIndex K π ξ = some y ↔ ofIndex K π y = ξ := by
  constructor
  · intro h
    by_cases hξ : ∃ z, ofIndex K π z = ξ
    · obtain ⟨z, rfl⟩ := hξ
      rw [toIndex_ofIndex, Option.some_inj] at h
      rw [h]
    · simp [toIndex, dif_neg hξ] at h
  · rintro rfl
    exact toIndex_ofIndex y

theorem toIndex_eq_none_iff {ξ : MartinCompactification K π} :
    toIndex K π ξ = none ↔ ξ ∈ martinBoundary K π := by
  rw [← not_not (a := ξ ∈ martinBoundary K π), notMem_martinBoundary_iff]
  constructor
  · rintro h ⟨y, rfl⟩
    rw [toIndex_ofIndex] at h
    exact Option.some_ne_none y h
  · intro h
    by_contra hne
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hne
    exact h ⟨y, toIndex_eq_some_iff.1 hy⟩

/-! ### Measurability -/

/-- The embedding is measurable from an index carrying a discrete σ-algebra. -/
theorem measurable_ofIndex [MeasurableSpace ι] [DiscreteMeasurableSpace ι] :
    Measurable (ofIndex K π) :=
  Measurable.of_discrete

/-- The Martin boundary is a Borel set (countable index). -/
theorem measurableSet_martinBoundary [Countable ι] : MeasurableSet (martinBoundary K π) :=
  isClosed_martinBoundary.measurableSet

/-- The state of a point is measurable, for any σ-algebra on `Option ι` (countable index). -/
theorem measurable_toIndex [Countable ι] [MeasurableSpace (Option ι)] :
    Measurable (toIndex K π) := by
  refine measurable_to_countable' fun o => ?_
  cases o with
  | none =>
    have : toIndex K π ⁻¹' {none} = martinBoundary K π := by
      ext ξ; exact toIndex_eq_none_iff
    rw [this]
    exact measurableSet_martinBoundary
  | some y =>
    have : toIndex K π ⁻¹' {some y} = {ofIndex K π y} := by
      ext ξ
      rw [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_singleton_iff, toIndex_eq_some_iff,
        eq_comm]
    rw [this]
    exact (isOpen_singleton_ofIndex y).measurableSet

end MartinCompactification

open MartinCompactification

/-! ## The extended Martin kernel -/

section MartinKernelAt

variable {K : NonnegKernel ι} {π : ι → ℝ≥0∞}

/-- **On the embedded index the extended kernel is the Martin kernel.** -/
theorem martinKernelAt_ofIndex (x y : ι) :
    martinKernelAt x (ofIndex K π y) = martinKernel K π x y := rfl

/-- The extended Martin kernel is continuous in the point. -/
theorem continuous_martinKernelAt (x : ι) :
    Continuous (martinKernelAt x : MartinCompactification K π → ℝ≥0∞) :=
  (continuous_apply x).comp (continuous_fst.comp continuous_subtype_val)

/-- The extended Martin kernel is measurable in the point. -/
theorem measurable_martinKernelAt (x : ι) :
    Measurable (martinKernelAt x : MartinCompactification K π → ℝ≥0∞) :=
  (measurable_pi_apply x).comp (measurable_fst.comp measurable_subtype_coe)

/-- **The bound of the extended Martin kernel**: under a Martin reference,
`K_π(x, ξ) ≤ G(x, x) / (π G)(x)` at every point `ξ`. -/
theorem martinKernelAt_le (hπ : IsMartinReference K π) (x : ι)
    (ξ : MartinCompactification K π) : martinKernelAt x ξ ≤ green K x x / refGreen K π x :=
  coe_mem_of_isClosed (C := {p | p.1 x ≤ green K x x / refGreen K π x})
    (isClosed_le ((continuous_apply x).comp continuous_fst) continuous_const)
    (fun y => martinKernel_le hπ x y) ξ

/-- The extended Martin kernel is finite under a Martin reference. -/
theorem martinKernelAt_ne_top (hπ : IsMartinReference K π) (x : ι)
    (ξ : MartinCompactification K π) : martinKernelAt x ξ ≠ ⊤ :=
  ne_top_of_le_ne_top (green_apply_self_div_refGreen_ne_top hπ x) (martinKernelAt_le hπ x ξ)

/-- **A boundary point is determined by its kernel**: `ξ ↦ K_π(·, ξ)` is injective on the
boundary. -/
theorem injOn_martinKernelAt :
    Set.InjOn (fun (ξ : MartinCompactification K π) x => martinKernelAt x ξ)
      (martinBoundary K π) := by
  intro ξ hξ η hη h
  refine Subtype.ext (Prod.ext (funext fun x => congrFun h x) ?_)
  rw [mem_martinBoundary_iff.1 hξ, mem_martinBoundary_iff.1 hη]

/-- A sum `∑' j, a j * p.1 j` is lower semicontinuous on the product. -/
theorem lowerSemicontinuous_tsum_mul_fst (a : ι → ℝ≥0∞) :
    LowerSemicontinuous fun p : (ι → ℝ≥0∞) × (ι → ℝ≥0∞) => ∑' j, a j * p.1 j :=
  lowerSemicontinuous_tsum fun j =>
    ENNReal.lowerSemicontinuous_const_mul (a j) ((continuous_apply j).comp continuous_fst)

/-- `{p | ∑' j, a j * p.1 j ≤ g p}` is closed for continuous `g`. -/
theorem isClosed_setOf_tsum_mul_fst_le (a : ι → ℝ≥0∞)
    {g : (ι → ℝ≥0∞) × (ι → ℝ≥0∞) → ℝ≥0∞} (hg : Continuous g) :
    IsClosed {p : (ι → ℝ≥0∞) × (ι → ℝ≥0∞) | ∑' j, a j * p.1 j ≤ g p} :=
  (lowerSemicontinuous_tsum_mul_fst a).isClosed_epigraph.preimage (continuous_id.prodMk hg)

/-- **The extended kernel is excessive at every point** of the compactification:
`K • K_π(·, ξ) ≤ K_π(·, ξ)`; with no hypothesis. -/
theorem isExcessive_martinKernelAt (ξ : MartinCompactification K π) :
    IsExcessive K fun x => martinKernelAt x ξ := fun i =>
  coe_mem_of_isClosed (C := {p | ∑' j, K i j * p.1 j ≤ p.1 i})
    (isClosed_setOf_tsum_mul_fst_le (K i) ((continuous_apply i).comp continuous_fst))
    (fun y => isExcessive_martinKernel_col K π y i) ξ

/-- **The reference mass is at most one** at every point of the compactification, under a Martin
reference. -/
theorem tsum_mul_martinKernelAt_le_one (hπ : IsMartinReference K π)
    (ξ : MartinCompactification K π) : ∑' o, π o * martinKernelAt o ξ ≤ 1 :=
  coe_mem_of_isClosed (C := {p | ∑' o, π o * p.1 o ≤ 1})
    (isClosed_setOf_tsum_mul_fst_le π continuous_const)
    (fun y => (tsum_mul_martinKernel hπ y).le) ξ

/-- Under a Martin reference the reference mass is one at an embedded state. -/
theorem tsum_mul_martinKernelAt_ofIndex (hπ : IsMartinReference K π) (y : ι) :
    ∑' o, π o * martinKernelAt o (ofIndex K π y) = 1 :=
  tsum_mul_martinKernel hπ y

/-- **At a Martin reference of finite support the reference mass is one at every point** of the
compactification. -/
theorem tsum_mul_martinKernelAt_eq_one_of_finite (hπ : IsMartinReference K π)
    (hfin : (Function.support π).Finite) (ξ : MartinCompactification K π) :
    ∑' o, π o * martinKernelAt o ξ = 1 := by
  have hsum : ∀ u : ι → ℝ≥0∞, ∑' o, π o * u o = ∑ o ∈ hfin.toFinset, π o * u o := fun u =>
    tsum_eq_sum fun o ho => by
      rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at ho
      rw [ho, zero_mul]
  rw [hsum]
  refine coe_mem_of_isClosed (C := {p | ∑ o ∈ hfin.toFinset, π o * p.1 o = 1})
    (isClosed_eq (continuous_finsetSum _ fun o _ =>
      (ENNReal.continuous_const_mul (hπ.apply_ne_top o)).comp
        ((continuous_apply o).comp continuous_fst)) continuous_const)
    (fun y => ?_) ξ
  change ∑ o ∈ hfin.toFinset, π o * martinKernel K π o y = 1
  rw [← hsum]
  exact tsum_mul_martinKernel hπ y

end MartinKernelAt

/-! ## Finite entries and harmonicity at the boundary -/

namespace IsMartinReference

variable {K : NonnegKernel ι} {π : ι → ℝ≥0∞}

/-- Under a Martin reference the Green kernel is finite. -/
theorem green_apply_ne_top (hπ : IsMartinReference K π) (x y : ι) : green K x y ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (green_apply_self_div_refGreen_ne_top hπ x)
    (hπ.refGreen_ne_top y)) (green_apply_le_mul_refGreen hπ x y)

/-- Under a Martin reference every entry of the kernel is finite. -/
theorem entry_ne_top (hπ : IsMartinReference K π) (x y : ι) : K x y ≠ ⊤ := by
  refine ne_top_of_le_ne_top (hπ.green_apply_ne_top x y) ?_
  have h := congrFun (congrFun (green_eq_one_add_mul_green K) x) y
  rw [add_apply, mul_apply] at h
  rw [h]
  calc K x y = K x y * 1 := (mul_one _).symm
    _ ≤ K x y * green K y y := by
        gcongr
        rw [green_apply]
        calc (1 : ℝ≥0∞) = (K ^ 0) y y := by rw [pow_zero, one_apply_self]
          _ ≤ _ := ENNReal.le_tsum 0
    _ ≤ ∑' j, K x j * green K j y := ENNReal.le_tsum (f := fun j => K x j * green K j y) y
    _ ≤ _ := le_add_self

end IsMartinReference

/-- **Harmonicity at the boundary for finitely supported rows**: when every row of `K` has
finite support, the extended kernel `K_π(·, ξ)` is harmonic at every boundary point `ξ`, under a
Martin reference. -/
theorem isHarmonic_martinKernelAt_of_finite {K : NonnegKernel ι} {π : ι → ℝ≥0∞}
    (hπ : IsMartinReference K π) (hK : ∀ x, (Function.support (K x)).Finite)
    {ξ : MartinCompactification K π} (hξ : ξ ∈ martinBoundary K π) :
    IsHarmonic K fun x => martinKernelAt x ξ := by
  funext x
  have hsum : ∀ u : ι → ℝ≥0∞, (K • u) x = ∑ j ∈ (hK x).toFinset, K x j * u j := fun u =>
    tsum_eq_sum fun j hj => by
      rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hj
      rw [hj, zero_mul]
  have hC : IsClosed {p : (ι → ℝ≥0∞) × (ι → ℝ≥0∞) |
      ∑ j ∈ (hK x).toFinset, K x j * p.1 j = p.1 x ∨ p.2 x = 1} :=
    (isClosed_eq (continuous_finsetSum _ fun j _ =>
      (ENNReal.continuous_const_mul (hπ.entry_ne_top x j)).comp
        ((continuous_apply j).comp continuous_fst))
      ((continuous_apply x).comp continuous_fst)).union
      (isClosed_eq ((continuous_apply x).comp continuous_snd) continuous_const)
  have hmem := coe_mem_of_isClosed hC (fun y => by
    by_cases hxy : x = y
    · subst hxy
      exact Or.inr (snd_ofIndex_apply_self (K := K) (π := π) x)
    · refine Or.inl ?_
      have h := smul_martinKernel_col_apply_of_ne K π hxy
      rwa [hsum] at h) ξ
  rw [hsum]
  rcases hmem with h | h
  · exact h
  · have h0 := congrFun (mem_martinBoundary_iff.1 hξ) x
    rw [Pi.zero_apply] at h0
    rw [h0] at h
    exact absurd h zero_ne_one

/-! ## Convergence in the compactification -/

namespace MartinCompactification

variable {K : NonnegKernel ι} {π : ι → ℝ≥0∞} {α : Type*} {l : Filter α}

/-- **Convergence in the compactification is coordinatewise**: in the extended kernel and in
the second coordinate. -/
theorem tendsto_nhds_iff {f : α → MartinCompactification K π} {ξ : MartinCompactification K π} :
    Tendsto f l (𝓝 ξ) ↔ ∀ x, Tendsto (fun a => martinKernelAt x (f a)) l (𝓝 (martinKernelAt x ξ))
      ∧ Tendsto (fun a => (f a : (ι → ℝ≥0∞) × (ι → ℝ≥0∞)).2 x) l
          (𝓝 ((ξ : (ι → ℝ≥0∞) × (ι → ℝ≥0∞)).2 x)) := by
  rw [tendsto_subtype_rng, nhds_prod_eq, Filter.tendsto_prod_iff', tendsto_pi_nhds,
    tendsto_pi_nhds, ← forall_and]
  rfl

/-- Along states leaving every finite set, the second coordinate of the embedded states tends
to zero. -/
theorem tendsto_snd_ofIndex {y : α → ι} (hy : Tendsto y l cofinite) (x : ι) :
    Tendsto (fun a => (ofIndex K π (y a) : (ι → ℝ≥0∞) × (ι → ℝ≥0∞)).2 x) l (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hy.eventually (eventually_cofinite_ne x)] with a ha
  exact (snd_ofIndex_apply_of_ne (Ne.symm ha)).symm

/-- **A limit of states leaving every finite set is a boundary point.** -/
theorem mem_martinBoundary_of_tendsto [l.NeBot] {y : α → ι} (hy : Tendsto y l cofinite)
    {ξ : MartinCompactification K π} (h : Tendsto (fun a => ofIndex K π (y a)) l (𝓝 ξ)) :
    ξ ∈ martinBoundary K π :=
  funext fun x => tendsto_nhds_unique ((tendsto_nhds_iff.1 h x).2) (tendsto_snd_ofIndex hy x)

/-- **The convergence criterion**: states leaving every finite set converge to a boundary point
`ξ` exactly when their Martin columns converge to `K_π(·, ξ)` at every `x`. -/
theorem tendsto_ofIndex_iff {y : α → ι} (hy : Tendsto y l cofinite)
    {ξ : MartinCompactification K π} (hξ : ξ ∈ martinBoundary K π) :
    Tendsto (fun a => ofIndex K π (y a)) l (𝓝 ξ) ↔
      ∀ x, Tendsto (fun a => martinKernel K π x (y a)) l (𝓝 (martinKernelAt x ξ)) := by
  rw [tendsto_nhds_iff]
  refine ⟨fun h x => (h x).1, fun h x => ⟨h x, ?_⟩⟩
  rw [mem_martinBoundary_iff.1 hξ]
  exact tendsto_snd_ofIndex hy x

/-- **Existence of the limit**: states leaving every finite set whose Martin columns converge at
every `x` converge to a boundary point. -/
theorem exists_tendsto_ofIndex [l.NeBot] {y : α → ι} (hy : Tendsto y l cofinite)
    (h : ∀ x, ∃ c, Tendsto (fun a => martinKernel K π x (y a)) l (𝓝 c)) :
    ∃ ξ ∈ martinBoundary K π, Tendsto (fun a => ofIndex K π (y a)) l (𝓝 ξ) := by
  choose c hc using h
  have hlim : Tendsto (fun a => martinEmbedding K π (y a)) l (𝓝 (c, 0)) := by
    rw [nhds_prod_eq, Filter.tendsto_prod_iff']
    exact ⟨tendsto_pi_nhds.2 hc, tendsto_pi_nhds.2 fun x => tendsto_snd_ofIndex hy x⟩
  have hmem : ((c, 0) : (ι → ℝ≥0∞) × (ι → ℝ≥0∞)) ∈ closure (Set.range (martinEmbedding K π)) :=
    mem_closure_of_tendsto hlim (Eventually.of_forall fun a => ⟨y a, rfl⟩)
  exact ⟨⟨_, hmem⟩, rfl, tendsto_subtype_rng.2 hlim⟩

end MartinCompactification

end NonnegKernel
