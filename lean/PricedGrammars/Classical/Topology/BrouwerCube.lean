/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import PricedGrammars.Classical.Topology.KuhnCubicalLemma
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences

/-!
# Brouwer's fixed-point theorem for boxes

A map that is continuous on a box `[a, b]` of `ι → ℝ` (with `ι` finite and `a ≤ b`) and maps the
box into itself has a fixed point in the box. The unit cube `[0, 1]ⁿ` is treated first: the grid
`{0, …, k}ⁿ` is labelled by the coordinate the map does not increase, Kuhn's cubical lemma gives
a completely labelled Kuhn simplex at every mesh `1 / k`, and a limit point of these simplices
is fixed. The box follows by an affine change of variables.

## Main definitions

* `KuhnSimplex.gridPoint` — the point `x / k` of the unit cube named by a grid point `x`.
* `KuhnSimplex.fixedPointLabel` — the labelling of the grid read off a map of the unit cube.

## Main results

* `ContinuousOn.exists_fixedPoint_unitCube` — a map continuous on `[0, 1]ⁿ` (as `Set.Icc 0 1` in
  `Fin n → ℝ`) and mapping it into itself has a fixed point there.
* `ContinuousOn.exists_fixedPoint_Icc` — over any finite index type, a map continuous
  on the box `Set.Icc a b` with `a ≤ b` and mapping it into itself has a fixed point there.
* `KuhnSimplex.isLabeling_fixedPointLabel` — for `k > 0`, the labelling of the grid `{0, …, k}ⁿ`
  read off a self-map of the unit cube meets Kuhn's boundary conditions.

## Modeling decisions

* The label of a grid point `x` is `i + 1` for the largest coordinate `i` with `x i > 0` at which
  the map does not increase the point `x / k`, and `0` when there is none. A vertex labelled
  `i + 1` gives `f p i ≤ p i`; a vertex labelled `0` gives `p ≤ f p` in every coordinate. Both
  are closed conditions, so they pass to the limit and force a fixed point.
* Continuity and the mapping property are asked only on the box (`ContinuousOn`, `Set.MapsTo`);
  outside the box the map is arbitrary.
* The box form reduces to the unit cube by `y ↦ a + y · (b - a)` coordinatewise and its inverse
  `x ↦ (x - a) / (b - a)`; a degenerate coordinate `a i = b i` is allowed, the inverse being `0`
  there (division by zero is zero), and the box is then flat in that coordinate.
* The index type is only assumed `Finite`; a `Fintype` instance suffices to apply the result.

## Scope

The theorems here are for boxes of `ι → ℝ`; the closed ball, nonempty compact convex sets, the
standard simplex and the no-retraction theorem are
`PricedGrammars.Classical.Topology.BrouwerConvex`. The fixed point is shown to exist; it is
not unique in general, and no algorithm or rate for finding it is given.

## References

* H. W. Kuhn, *Some combinatorial lemmas in topology*, IBM J. Res. Dev. 4 (1960), 518–524.
* J. Harrison, *A HOL theory of Euclidean space*, in Theorem Proving in Higher Order Logics
  (TPHOLs 2005), LNCS 3603, Springer, 2005.

## Tags

Brouwer fixed-point theorem, Kuhn triangulation, cubical Sperner lemma, compactness
-/

@[expose] public section

open Filter Topology

namespace KuhnSimplex

variable {n k : ℕ}

/-- The point `x / k` of the unit cube named by the grid point `x` of `{0, …, k}ⁿ`. JUNK VALUE: `0`
at `k = 0`. -/
noncomputable def gridPoint (k : ℕ) (x : Fin n → ℕ) : Fin n → ℝ := fun i => (x i : ℝ) / k

/-- The labelling of the grid `{0, …, k}ⁿ` read off a map `f` of the unit cube: the label of `x`
is `i + 1` for the last coordinate `i` with `x i > 0` that `f` does not increase at `x / k`, and
`0` when there is none. -/
noncomputable def fixedPointLabel (f : (Fin n → ℝ) → Fin n → ℝ) (k : ℕ) (x : Fin n → ℕ) :
    Fin (n + 1) :=
  if h : ∃ i, 0 < x i ∧ f (gridPoint k x) i ≤ gridPoint k x i then
    (((Finset.univ.filter fun i => 0 < x i ∧ f (gridPoint k x) i ≤ gridPoint k x i).max'
      (let ⟨i, hi⟩ := h; ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩))).succ
  else 0

theorem gridPoint_mem_Icc (hk : 0 < k) {x : Fin n → ℕ} (hx : ∀ i, x i ≤ k) :
    gridPoint k x ∈ Set.Icc 0 1 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨fun i => by simp only [gridPoint, Pi.zero_apply]; positivity, fun i => ?_⟩
  simp only [gridPoint, Pi.one_apply]
  rw [div_le_one hk']
  exact_mod_cast hx i

theorem fixedPointLabel_eq_succ {f : (Fin n → ℝ) → Fin n → ℝ} {x : Fin n → ℕ} {i : Fin n}
    (h : fixedPointLabel f k x = i.succ) : 0 < x i ∧ f (gridPoint k x) i ≤ gridPoint k x i := by
  unfold fixedPointLabel at h
  split_ifs at h with hex
  · rw [Fin.succ_inj] at h
    have hm := Finset.max'_mem
      (Finset.univ.filter fun i => 0 < x i ∧ f (gridPoint k x) i ≤ gridPoint k x i)
      (let ⟨i, hi⟩ := hex; ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩)
    rw [h] at hm
    exact (Finset.mem_filter.1 hm).2
  · exact absurd h.symm (Fin.succ_ne_zero i)

theorem le_of_fixedPointLabel_eq_zero (hk : 0 < k)
    {f : (Fin n → ℝ) → Fin n → ℝ} (hmaps : Set.MapsTo f (Set.Icc 0 1) (Set.Icc 0 1))
    {x : Fin n → ℕ} (hx : ∀ i, x i ≤ k) (h : fixedPointLabel f k x = 0) :
    gridPoint k x ≤ f (gridPoint k x) := by
  unfold fixedPointLabel at h
  split_ifs at h with hex
  · exact absurd h (Fin.succ_ne_zero _)
  · intro i
    simp only [not_exists, not_and, not_le] at hex
    rcases Nat.eq_zero_or_pos (x i) with h0 | hpos
    · have := (hmaps (gridPoint_mem_Icc hk hx)).1 i
      simpa [gridPoint, h0] using this
    · exact (hex i hpos).le

/-- **The labelling read off a self-map of the unit cube meets Kuhn's boundary conditions.** For
`k > 0` and a map `f` that sends `[0, 1]ⁿ` into itself, `fixedPointLabel f k` satisfies them on the
grid `{0, …, k}ⁿ`. -/
theorem isLabeling_fixedPointLabel (hk : 0 < k) {f : (Fin n → ℝ) → Fin n → ℝ}
    (hmaps : Set.MapsTo f (Set.Icc 0 1) (Set.Icc 0 1)) :
    IsLabeling k (fixedPointLabel f k) := by
  intro x hx i
  refine ⟨fun hxi h => ?_, fun hxi => ?_⟩
  · have := (fixedPointLabel_eq_succ h).1
    omega
  · have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    have hi : 0 < x i ∧ f (gridPoint k x) i ≤ gridPoint k x i := by
      refine ⟨by omega, ?_⟩
      have := (hmaps (gridPoint_mem_Icc hk hx)).2 i
      simpa [gridPoint, hxi, hk'] using this
    have hex : ∃ i, 0 < x i ∧ f (gridPoint k x) i ≤ gridPoint k x i := ⟨i, hi⟩
    unfold fixedPointLabel
    rw [dif_pos hex, Fin.succ_le_succ_iff]
    exact Finset.le_max' _ _ (by simpa using hi)

theorem dist_gridPoint_vertex_le (hk : 0 < k) (s : KuhnSimplex n k) (j : Fin (n + 1)) :
    dist (gridPoint k (s.vertex j)) (gridPoint k (s.vertex 0)) ≤ 1 / k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
  rw [Real.dist_eq, gridPoint, gridPoint, vertex_zero, ← sub_div, abs_div, abs_of_pos hk']
  refine div_le_div_of_nonneg_right ?_ hk'.le
  simp only [vertex]
  split_ifs <;> norm_num

end KuhnSimplex

open KuhnSimplex

/-- **Brouwer's fixed-point theorem for the unit cube**: a map continuous on `[0, 1]ⁿ` and mapping
it into itself has a fixed point there. -/
theorem ContinuousOn.exists_fixedPoint_unitCube {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : ContinuousOn f (Set.Icc 0 1)) (hmaps : Set.MapsTo f (Set.Icc 0 1) (Set.Icc 0 1)) :
    ∃ x ∈ Set.Icc (0 : Fin n → ℝ) 1, f x = x := by
  have hcomp : ∀ N : ℕ, ∃ s : KuhnSimplex n (N + 1), IsComplete (fixedPointLabel f (N + 1)) s :=
    fun N => exists_isComplete (isLabeling_fixedPointLabel N.succ_pos hmaps)
  choose s hs using hcomp
  choose t ht using hs
  set q : ℕ → Fin (n + 1) → Fin n → ℝ := fun N c => gridPoint (N + 1) ((s N).vertex (t N c))
    with hqdef
  set b : ℕ → Fin n → ℝ := fun N => gridPoint (N + 1) ((s N).vertex 0) with hbdef
  have hq_mem : ∀ N c, q N c ∈ Set.Icc 0 1 := fun N c =>
    gridPoint_mem_Icc N.succ_pos ((s N).vertex_le _)
  have hb_mem : ∀ N, b N ∈ Set.Icc 0 1 := fun N =>
    gridPoint_mem_Icc N.succ_pos ((s N).vertex_le _)
  obtain ⟨x, hx, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hb_mem
  have hqlim : ∀ c, Tendsto (fun N => q (φ N) c) atTop (𝓝 x) := by
    intro c
    rw [tendsto_iff_dist_tendsto_zero]
    have hε : Tendsto (fun N => 1 / ((φ N : ℝ) + 1) + dist (b (φ N)) x) atTop (𝓝 0) := by
      have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
      have h2 := tendsto_iff_dist_tendsto_zero.1 hlim
      simpa using h1.add h2
    refine squeeze_zero (fun _ => dist_nonneg) (fun N => ?_) hε
    refine (dist_triangle _ (b (φ N)) _).trans (add_le_add_left ?_ _)
    have := dist_gridPoint_vertex_le (φ N).succ_pos (s (φ N)) (t (φ N) c)
    simpa [hqdef, hbdef] using this
  have hfq : ∀ c, Tendsto (fun N => f (q (φ N) c)) atTop (𝓝 (f x)) := fun c =>
    (hf x hx).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hqlim c, Eventually.of_forall fun N => hq_mem _ c⟩)
  refine ⟨x, hx, funext fun i => le_antisymm ?_ ?_⟩
  · refine le_of_tendsto_of_tendsto' ((continuous_apply i).continuousAt.tendsto.comp (hfq i.succ))
      ((continuous_apply i).continuousAt.tendsto.comp (hqlim i.succ)) fun N => ?_
    exact (fixedPointLabel_eq_succ (ht (φ N) i.succ)).2
  · refine le_of_tendsto_of_tendsto' ((continuous_apply i).continuousAt.tendsto.comp (hqlim 0))
      ((continuous_apply i).continuousAt.tendsto.comp (hfq 0)) fun N => ?_
    exact le_of_fixedPointLabel_eq_zero (φ N).succ_pos hmaps ((s (φ N)).vertex_le _)
      (ht (φ N) 0) i

/-- **Brouwer's fixed-point theorem for boxes**: over any finite index type, a map continuous on the
box `[a, b]` of `ι → ℝ` with `a ≤ b` and mapping it into itself has a fixed point there. -/
theorem ContinuousOn.exists_fixedPoint_Icc {ι : Type*} [Finite ι] {a b : ι → ℝ}
    (hab : a ≤ b) {f : (ι → ℝ) → (ι → ℝ)} (hf : ContinuousOn f (Set.Icc a b))
    (hmaps : Set.MapsTo f (Set.Icc a b) (Set.Icc a b)) : ∃ x ∈ Set.Icc a b, f x = x := by
  have := Fintype.ofFinite ι
  set e := Fintype.equivFin ι
  set φ : (Fin (Fintype.card ι) → ℝ) → ι → ℝ := fun y i => a i + y (e i) * (b i - a i) with hφdef
  set ψ : (ι → ℝ) → Fin (Fintype.card ι) → ℝ := fun x j =>
    (x (e.symm j) - a (e.symm j)) / (b (e.symm j) - a (e.symm j)) with hψdef
  have hφc : Continuous φ := by fun_prop
  have hψc : Continuous ψ := by fun_prop
  have hφ : Set.MapsTo φ (Set.Icc 0 1) (Set.Icc a b) := by
    intro y hy
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have := mul_nonneg (hy.1 (e i)) (sub_nonneg.2 (hab i))
      simp only [hφdef]
      linarith
    · have := mul_le_of_le_one_left (sub_nonneg.2 (hab i)) (hy.2 (e i))
      simp only [hφdef]
      linarith
  have hψ : Set.MapsTo ψ (Set.Icc a b) (Set.Icc 0 1) := by
    intro x hx
    refine ⟨fun j => ?_, fun j => ?_⟩
    · exact div_nonneg (sub_nonneg.2 (hx.1 _)) (sub_nonneg.2 (hab _))
    · exact div_le_one_of_le₀ (sub_le_sub_right (hx.2 _) _) (sub_nonneg.2 (hab _))
  have hφψ : ∀ x ∈ Set.Icc a b, φ (ψ x) = x := by
    intro x hx
    funext i
    simp only [hφdef, hψdef, Equiv.symm_apply_apply]
    rcases eq_or_lt_of_le (hab i) with h | h
    · rw [← h, sub_self, div_zero, zero_mul, add_zero]
      exact le_antisymm (hx.1 i) (h ▸ hx.2 i)
    · rw [div_mul_cancel₀ _ (sub_ne_zero.2 h.ne')]
      ring
  obtain ⟨y, hy, hfix⟩ := exists_fixedPoint_unitCube (f := ψ ∘ f ∘ φ)
    (hψc.comp_continuousOn (hf.comp hφc.continuousOn hφ)) (hψ.comp (hmaps.comp hφ))
  refine ⟨φ y, hφ hy, ?_⟩
  calc f (φ y) = φ (ψ (f (φ y))) := (hφψ _ (hmaps (hφ hy))).symm
    _ = φ y := by rw [show ψ (f (φ y)) = y from hfix]
