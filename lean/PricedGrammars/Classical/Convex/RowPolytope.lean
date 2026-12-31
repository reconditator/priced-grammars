/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.Convex.KreinMilman

/-!
# Extreme rows of a box and of the rows above a floor

A row is a family of real numbers on a finite type. The rows of a given total whose entries lie
between two bounds form a compact set, and so do those whose entries lie above a floor. An extreme
row of the first set has at most one entry strictly between its bounds, an extreme row of the second
at most one entry above the floor. A linear form over any nonempty compact set of rows is greatest
at an extreme row.

## Main definitions

* `RowPolytope.boxRows` — the rows between two bounds with a given total.
* `RowPolytope.floorRows` — the rows above a floor with a given total.

## Main results

* `IsCompact.exists_mem_extremePoints_forall_sum_mul_le` — a linear form is greatest over a nonempty
  compact set of rows at an extreme point of the set.
* `RowPolytope.isCompact_boxRows`, `RowPolytope.isCompact_floorRows` — both sets are compact.
* `RowPolytope.eq_of_mem_extremePoints_boxRows` — two entries of an extreme row of a box that are
  strictly between their bounds are the same entry.
* `RowPolytope.eq_of_mem_extremePoints_floorRows` — two entries of an extreme row above a floor that
  are above the floor are the same entry.

## Modeling decisions

* The bounds, the floor and the total are arbitrary real numbers; a set may be empty.
* A linear form is given by its coefficients, `k ↦ Σ_i k_i w_i`.

## Scope

* The extreme rows are not enumerated, and no converse is proved: a row with at most one entry
  strictly between its bounds is not shown to be extreme here.

## Tags

polytope, extreme point, box, linear form, compact set
-/

@[expose] public section

open scoped BigOperators

/-- A linear form is maximal over a nonempty compact set of rows at an extreme point of the set. -/
theorem IsCompact.exists_mem_extremePoints_forall_sum_mul_le {ι : Type*} [Fintype ι]
    {K : Set (ι → ℝ)} (hK : IsCompact K) (hne : K.Nonempty) (w : ι → ℝ) :
    ∃ k ∈ Set.extremePoints ℝ K, ∀ k' ∈ K, ∑ i, k' i * w i ≤ ∑ i, k i * w i := by
  let l : (ι → ℝ) →L[ℝ] ℝ := ∑ i, w i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i
  have hl : ∀ k : ι → ℝ, l k = ∑ i, k i * w i := fun k => by
    simp only [l, sum_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, mul_comm]
  have hexp : IsExposed ℝ K (l.toExposed K) := ContinuousLinearMap.toExposed.isExposed
  obtain ⟨k₀, hk₀, hmax⟩ := hK.exists_isMaxOn hne l.continuous.continuousOn
  obtain ⟨k, hk⟩ := (hexp.isCompact hK).extremePoints_nonempty ⟨k₀, hk₀, hmax⟩
  refine ⟨k, hexp.isExtreme.extremePoints_subset_extremePoints hk, fun k' hk' => ?_⟩
  rw [← hl, ← hl]
  exact hk.1.2 k' hk'

namespace RowPolytope

/-- **The rows of a box**: the rows with total `c` whose entries lie between the bounds `lo` and
`hi`. -/
def boxRows {ι : Type*} [Fintype ι] (lo hi : ι → ℝ) (c : ℝ) : Set (ι → ℝ) :=
  {k | (∀ i, lo i ≤ k i ∧ k i ≤ hi i) ∧ ∑ i, k i = c}

/-- **The rows above a floor**: the rows with total `c` whose entries are at least `lo`. -/
def floorRows {ι : Type*} [Fintype ι] (lo : ι → ℝ) (c : ℝ) : Set (ι → ℝ) :=
  {k | (∀ i, lo i ≤ k i) ∧ ∑ i, k i = c}

/-- The rows of a box form a compact set. -/
theorem isCompact_boxRows {ι : Type*} [Fintype ι] (lo hi : ι → ℝ) (c : ℝ) :
    IsCompact (boxRows lo hi c) := by
  refine (isCompact_univ_pi fun i => isCompact_Icc (a := lo i) (b := hi i)).of_isClosed_subset ?_
    fun k hk i _ => hk.1 i
  have h1 : boxRows lo hi c = (⋂ i, {k | lo i ≤ k i} ∩ {k | k i ≤ hi i}) ∩ {k | ∑ i, k i = c} := by
    ext k; simp [boxRows, Set.mem_iInter]
  rw [h1]
  refine (isClosed_iInter fun i => (isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_le (continuous_apply i) continuous_const)).inter ?_
  exact isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const

/-- **An extreme row of a box has at most one entry strictly between its bounds.** -/
theorem eq_of_mem_extremePoints_boxRows {ι : Type*} [Fintype ι] {lo hi : ι → ℝ} {c : ℝ}
    {k : ι → ℝ} (hk : k ∈ Set.extremePoints ℝ (boxRows lo hi c)) {i j : ι}
    (hi1 : lo i < k i) (hi2 : k i < hi i) (hj1 : lo j < k j) (hj2 : k j < hi j) : i = j := by
  classical
  by_contra hne
  obtain ⟨δ, hδ0, h1, h2, h3, h4⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ k i - lo i ∧ δ ≤ hi i - k i ∧
      δ ≤ k j - lo j ∧ δ ≤ hi j - k j :=
    ⟨min (min (k i - lo i) (hi i - k i)) (min (k j - lo j) (hi j - k j)),
      lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith)),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  let d : ι → ℝ := Pi.single i δ - Pi.single j δ
  have hdi : d i = δ := by simp [d, hne]
  have hdj : d j = -δ := by simp [d, Ne.symm hne]
  have hdo : ∀ l, l ≠ i → l ≠ j → d l = 0 := fun l hl hl' => by simp [d, hl, hl']
  have hsum : ∑ l, d l = 0 := by simp [d, Finset.sum_sub_distrib]
  have hmem : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → k + σ • d ∈ boxRows lo hi c := by
    intro σ hσ
    refine ⟨fun l => ?_, ?_⟩
    · have hl := hk.1.1 l
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hli : l = i
      · subst hli; rw [hdi]; rcases hσ with rfl | rfl <;> constructor <;> linarith
      by_cases hlj : l = j
      · subst hlj; rw [hdj]; rcases hσ with rfl | rfl <;> constructor <;> linarith
      · rw [hdo l hli hlj]; simpa using hl
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hsum, mul_zero, add_zero]
      exact hk.1.2
  have h5 := hk.2 (hmem 1 (Or.inl rfl)) (hmem (-1) (Or.inr rfl))
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
      ext l; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring⟩
  have h6 := congrFun h5 i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hdi] at h6
  linarith

/-- **An extreme row above a floor keeps every entry but at most one at the floor.** -/
theorem eq_of_mem_extremePoints_floorRows {ι : Type*} [Fintype ι] {lo : ι → ℝ} {c : ℝ}
    {k : ι → ℝ} (hk : k ∈ Set.extremePoints ℝ (floorRows lo c)) {i j : ι}
    (hi : lo i < k i) (hj : lo j < k j) : i = j := by
  let top : ι → ℝ := fun l => k l + 1
  have hsub : boxRows lo top c ⊆ floorRows lo c := fun k' hk' => ⟨fun l => (hk'.1 l).1, hk'.2⟩
  have hk' : k ∈ Set.extremePoints ℝ (boxRows lo top c) :=
    ⟨⟨fun l => ⟨hk.1.1 l, by simp [top]⟩, hk.1.2⟩,
      fun a ha b hb hab => hk.2 (hsub ha) (hsub hb) hab⟩
  exact eq_of_mem_extremePoints_boxRows hk' hi (by simp [top]) hj (by simp [top])

/-- The rows above a floor form a compact set. -/
theorem isCompact_floorRows {ι : Type*} [Fintype ι] (lo : ι → ℝ) (c : ℝ) :
    IsCompact (floorRows lo c) := by
  classical
  have h1 : floorRows lo c = boxRows lo (fun i => c - ∑ j ∈ Finset.univ.erase i, lo j) c := by
    ext k
    refine ⟨fun hk => ⟨fun i => ⟨hk.1 i, ?_⟩, hk.2⟩, fun hk => ⟨fun i => (hk.1 i).1, hk.2⟩⟩
    have h2 := Finset.add_sum_erase Finset.univ k (Finset.mem_univ i)
    have h3 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ.erase i) => hk.1 j
    linarith [hk.2]
  rw [h1]
  exact isCompact_boxRows _ _ _

end RowPolytope
