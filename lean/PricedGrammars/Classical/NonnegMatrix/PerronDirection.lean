/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Topology.Instances.Matrix
public import PricedGrammars.Classical.NonnegMatrix.RealRadius
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Topology.GDelta.MetrizableSpace
import PricedGrammars.Classical.NonnegMatrix.Irreducible
import PricedGrammars.Classical.NonnegMatrix.Perron
import PricedGrammars.Classical.NonnegMatrix.Subinvariance

/-!
# Directions of near-eigenvectors of a converging family of matrices

Let real square matrices `A t` converge to `M` and scalars `c t` converge to `r` along a filter, and
let `y t` be nonnegative nonzero vectors that are near-eigenvectors: either their residual
`c t • y t − A t *ᵥ y t` is small against their coordinate sum, or they are supersolutions,
`A t *ᵥ y t ≤ c t • y t`. Every limit point of the directions `y t / Σ y t` is then, for a small
residual, a nonnegative eigenvector of `M` at `r`, and, for supersolutions, a nonnegative
supersolution of `M` at `r`, which is an eigenvector when `M` is irreducible with a strictly
positive eigenvector at `r`. When `M` is irreducible this eigenvector is unique up to scale, so the
directions converge, to the Perron vector of `M`; periodic `M` is included, since only the
uniqueness of the eigenvector line is used. The same compactness argument, applied to a positive
perturbation, gives every nonnegative matrix a nonnegative eigenvector, right and left, at its
spectral radius.

## Main results

* `Matrix.mulVec_eq_mul_of_mapClusterPt`, `Matrix.mulVec_le_mul_of_mapClusterPt` — every limit
  point of near-eigenvectors (residual tending to zero) is an eigenvector, and every limit point
  of supersolutions is a supersolution, of the limit matrix at the limit scalar.
* `Matrix.tendsto_inv_sum_smul_of_mapClusterPt` — directions of nonnegative nonzero vectors
  converge as soon as their limit point in the standard simplex is unique.
* `Matrix.tendsto_inv_sum_smul_of_residual` — **the direction lemma, residual form**: if every
  nonnegative eigenvector of `M` at `r` is a multiple of `v`, nonnegative nonzero `y t` with
  residual `o(Σ y t)` have `y t / Σ y t → v / Σ v`.
* `Matrix.IsIrreducible.tendsto_inv_sum_smul_of_mulVec_le` — **the direction lemma,
  supersolution form**: at an irreducible `M` with a strictly positive eigenvector `v` at `r`,
  nonnegative nonzero supersolutions `A t *ᵥ y t ≤ c t • y t` have `y t / Σ y t → v / Σ v`,
  with no growth hypothesis on `y t`;
  `Matrix.IsIrreducible.tendsto_inv_sum_smul_of_residual` is the residual form at an
  irreducible `M`, and `Matrix.IsIrreducible.tendsto_normalize_of_mulVec_le` the supersolution
  form in norm, `y t / ‖y t‖ → v / ‖v‖`.
* `Matrix.IsIrreducible.tendsto_inv_sum_smul_of_vecMul_le`,
  `Matrix.IsIrreducible.tendsto_inv_sum_smul_of_residual_vecMul` — the left analogues, with
  `y t ᵥ* A t` and a strictly positive left eigenvector `u`: `y t / Σ y t → u / Σ u`.
* `Matrix.tendsto_inv_dotProduct_smul_of_tendsto_inv_sum_smul` — a direction measured by the
  coordinate sum, measured instead by a linear functional `u` with `u ⬝ᵥ v = 1`, when `Σ v ≠ 0`.
* `Matrix.IsIrreducible.exists_tendsto_stationary` — eventually nonnegative matrices with unit row
  sums that tend to an irreducible matrix with a positive stationary law have stationary laws that
  tend to it.
* `Matrix.eq_one_of_vecMul_eq_smul_of_tendsto_sum_atTop` — if the nonnegative solutions of affine
  systems `y = b + A y`, with converging matrices `A` and nonnegative `b` bounded along a nontrivial
  filter, diverge in sum, the eigenvalue of a positive left eigenvector of the limit matrix is one.
* `Matrix.exists_mem_stdSimplex_mulVec_eq_realRadius_mul`,
  `Matrix.exists_mem_stdSimplex_vecMul_eq_realRadius_mul` — every entrywise nonnegative square
  matrix on a nonempty index type has a right and a left eigenvector at its real spectral radius
  `Matrix.realRadius` in the standard simplex; no irreducibility is assumed.
* `Filter.Tendsto.normalize_of_pos_smul` — if positive multiples `s t • y t` converge to
  `p ≠ 0`, the unit vectors `NormedSpace.normalize (y t)` converge to `NormedSpace.normalize p`.

## Modeling decisions

* **The direction of a nonnegative vector** is `(Σ i, y i)⁻¹ • y`, a point of mathlib's
  `stdSimplex`; the coordinate sum is the `ℓ¹` norm of a nonnegative vector, and the simplex is
  the compact set the limit points live in. The norm form uses `NormedSpace.normalize`, i.e.
  `‖y‖⁻¹ • y` for the sup norm of `n → ℝ`.
* **Families along a filter.** The vectors, matrices and scalars are indexed by an arbitrary type
  along an arbitrary filter `l`; a sequence is the case `l = atTop`. No hypothesis on `l` is
  needed, except in `Matrix.eq_one_of_vecMul_eq_smul_of_tendsto_sum_atTop`, which takes a
  nontrivial filter: along the trivial filter every other statement holds trivially.
* **No sign on the approximating matrices.** Only the limit `M` is constrained and the `A t` are
  arbitrary real matrices, except in `Matrix.IsIrreducible.exists_tendsto_stationary`, which takes
  them eventually nonnegative with unit row sums.
* **The eigenvalue is certified by an eigenvector.** As in `Matrix.exists_perron`, the scalar
  `r` is a parameter carried by a strictly positive eigenvector `v`, and eigen-relations are
  stated coordinatewise, `(M *ᵥ v) i = r * v i`. For an irreducible `M` such an `r` is the
  spectral radius (`Matrix.spectralRadius_eq_of_mulVec_eq`).
* **Irreducibility** is mathlib's `Matrix.IsIrreducible`: nonnegative entries and a strongly
  connected graph of positive entries. The supersolution form uses it twice: for a strictly
  positive left eigenvector, which turns a limit supersolution into an eigenvector, and for the
  uniqueness of the eigenvector line (`Matrix.IsIrreducible.eq_smul`).
* **The existence theorems** perturb `M` to `M + (k + 1)⁻¹ · 𝟙𝟙ᵀ`, whose Perron vectors lie in
  the compact simplex; the spectral radius is continuous in the matrix, so a limit point is an
  eigenvector at the spectral radius of `M`.

## Scope

* Convergence of the directions needs the nonnegative eigenvectors of `M` at `r` to form one line.
  For a reducible `M` only the limit-point statements are made; convergence of the directions is not
  claimed there.
* The supersolution form needs an irreducible `M`; the residual form needs only the uniqueness
  of the nonnegative eigenvector line.
* No rate of convergence is given.
* The existence theorems give a nonnegative normalised eigenvector at the spectral radius; they
  claim neither strict positivity nor uniqueness.
* Statements about a diagonal block of a reducible limit matrix, or about the entries leading out
  of such a block, are not made here.

## References

* E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer, 1981, §1.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  §8.3 (the nonnegative eigenvector of a nonnegative matrix, by perturbation).

## Tags

Perron vector, direction, limit point, supersolution, nonnegative matrix, irreducible
-/

@[expose] public section

open Filter Topology

namespace Matrix

variable {n : Type*} [Fintype n] {ι : Type*} {l : Filter ι}

/-- **Limit points of near-eigenvectors are eigenvectors.** If `A t → M`, `c t → r` and the
residual `c t • w t − A t *ᵥ w t` tends to zero, every limit point `a` of `w t` satisfies
`M *ᵥ a = r • a`. -/
theorem mulVec_eq_mul_of_mapClusterPt {M : Matrix n n ℝ} {r : ℝ} {A : ι → Matrix n n ℝ}
    {c : ι → ℝ} {w : ι → n → ℝ} {a : n → ℝ} (hA : Tendsto A l (𝓝 M)) (hc : Tendsto c l (𝓝 r))
    (hres : Tendsto (fun t ↦ c t • w t - A t *ᵥ w t) l (𝓝 0)) (ha : MapClusterPt a l w) :
    ∀ i, (M *ᵥ a) i = r * a i := by
  obtain ⟨U, hUl, hU⟩ := mapClusterPt_iff_ultrafilter.1 ha
  have hAU : Tendsto (fun t ↦ A t *ᵥ w t) (U : Filter ι) (𝓝 (M *ᵥ a)) :=
    ((continuous_fst.matrix_mulVec continuous_snd).tendsto (M, a)).comp
      ((hA.mono_left hUl).prodMk_nhds hU)
  have h1 : Tendsto (fun t ↦ c t • w t - A t *ᵥ w t) (U : Filter ι) (𝓝 (r • a - M *ᵥ a)) :=
    ((hc.mono_left hUl).smul hU).sub hAU
  have h := tendsto_nhds_unique h1 (hres.mono_left hUl)
  intro i
  have := congrFun h i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
  linarith

/-- **Limit points of supersolutions are supersolutions.** If `A t → M`, `c t → r` and eventually
`A t *ᵥ w t ≤ c t • w t`, every limit point `a` of `w t` satisfies `M *ᵥ a ≤ r • a`. -/
theorem mulVec_le_mul_of_mapClusterPt {M : Matrix n n ℝ} {r : ℝ} {A : ι → Matrix n n ℝ}
    {c : ι → ℝ} {w : ι → n → ℝ} {a : n → ℝ} (hA : Tendsto A l (𝓝 M)) (hc : Tendsto c l (𝓝 r))
    (hres : ∀ᶠ t in l, ∀ i, (A t *ᵥ w t) i ≤ c t * w t i) (ha : MapClusterPt a l w) :
    ∀ i, (M *ᵥ a) i ≤ r * a i := by
  obtain ⟨U, hUl, hU⟩ := mapClusterPt_iff_ultrafilter.1 ha
  have hAU : Tendsto (fun t ↦ A t *ᵥ w t) (U : Filter ι) (𝓝 (M *ᵥ a)) :=
    ((continuous_fst.matrix_mulVec continuous_snd).tendsto (M, a)).comp
      ((hA.mono_left hUl).prodMk_nhds hU)
  intro i
  exact le_of_tendsto_of_tendsto ((continuous_apply i).tendsto _ |>.comp hAU)
    ((hc.mono_left hUl).mul (((continuous_apply i).tendsto _).comp hU))
    ((hres.filter_mono hUl).mono fun t ht ↦ ht i)

/-- A nonnegative nonzero vector, divided by its coordinate sum, lies in the standard simplex. -/
theorem inv_sum_smul_mem_stdSimplex {y : n → ℝ} (hy : ∀ i, 0 ≤ y i) (hy0 : y ≠ 0) :
    (∑ i, y i)⁻¹ • y ∈ stdSimplex ℝ n := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hy0
  have hs : 0 < ∑ i, y i :=
    Finset.sum_pos' (fun i _ ↦ hy i) ⟨j, Finset.mem_univ _, lt_of_le_of_ne (hy j) (Ne.symm hj)⟩
  refine ⟨fun i ↦ ?_, ?_⟩
  · simpa [smul_eq_mul] using mul_nonneg (inv_nonneg.2 hs.le) (hy i)
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hs.ne'

/-- **Directions by uniqueness of the limit point.** Nonnegative nonzero vectors, divided by their
coordinate sums, converge to `p` as soon as `p` is the only limit point in the standard simplex. -/
theorem tendsto_inv_sum_smul_of_mapClusterPt {y : ι → n → ℝ} {p : n → ℝ}
    (hy : ∀ᶠ t in l, ∀ i, 0 ≤ y t i) (hy0 : ∀ᶠ t in l, y t ≠ 0)
    (h : ∀ a ∈ stdSimplex ℝ n, MapClusterPt a l (fun t ↦ (∑ i, y t i)⁻¹ • y t) → a = p) :
    Tendsto (fun t ↦ (∑ i, y t i)⁻¹ • y t) l (𝓝 p) :=
  (isCompact_stdSimplex ℝ n).tendsto_nhds_of_unique_mapClusterPt
    ((hy.and hy0).mono fun _ ht ↦ inv_sum_smul_mem_stdSimplex ht.1 ht.2) h

/-- A point of the standard simplex proportional to `v` is `v` divided by its coordinate sum. -/
theorem eq_inv_sum_smul_of_mem_stdSimplex {a v : n → ℝ} (ha : a ∈ stdSimplex ℝ n) {s : ℝ}
    (has : ∀ i, a i = s * v i) : a = (∑ i, v i)⁻¹ • v := by
  have h1 : s * ∑ i, v i = 1 := by
    rw [Finset.mul_sum, ← ha.2]; exact Finset.sum_congr rfl fun i _ ↦ (has i).symm
  have hv : ∑ i, v i ≠ 0 := right_ne_zero_of_mul_eq_one h1
  have hs : s = (∑ i, v i)⁻¹ := eq_inv_of_mul_eq_one_left h1
  funext i
  simp [has i, hs, smul_eq_mul]

/-- **The direction lemma, residual form.** Let `M` have, at `r`, a nonnegative eigenvector line
spanned by `v` (every nonnegative eigenvector at `r` is a multiple of `v`). If `A t → M`,
`c t → r`, and nonnegative nonzero vectors `y t` leave a residual `c t • y t − A t *ᵥ y t` small
against their coordinate sum, then `y t / Σ y t → v / Σ v`. No sign condition on `A t`. -/
theorem tendsto_inv_sum_smul_of_residual {M : Matrix n n ℝ} {r : ℝ} {v : n → ℝ}
    (huniq : ∀ w : n → ℝ, (∀ i, 0 ≤ w i) → (∀ i, (M *ᵥ w) i = r * w i) →
      ∃ s : ℝ, ∀ i, w i = s * v i)
    {A : ι → Matrix n n ℝ} {c : ι → ℝ} {y : ι → n → ℝ}
    (hA : Tendsto A l (𝓝 M)) (hc : Tendsto c l (𝓝 r))
    (hy : ∀ᶠ t in l, ∀ i, 0 ≤ y t i) (hy0 : ∀ᶠ t in l, y t ≠ 0)
    (hres : Tendsto (fun t ↦ (∑ i, y t i)⁻¹ • (c t • y t - A t *ᵥ y t)) l (𝓝 0)) :
    Tendsto (fun t ↦ (∑ i, y t i)⁻¹ • y t) l (𝓝 ((∑ i, v i)⁻¹ • v)) := by
  refine tendsto_inv_sum_smul_of_mapClusterPt hy hy0 fun a ha hcl ↦ ?_
  have hres' : Tendsto (fun t ↦ c t • ((∑ i, y t i)⁻¹ • y t) - A t *ᵥ ((∑ i, y t i)⁻¹ • y t))
      l (𝓝 0) := by
    refine hres.congr fun t ↦ ?_
    rw [mulVec_smul, smul_sub, smul_comm]
  obtain ⟨s, hs⟩ := huniq a ha.1 (mulVec_eq_mul_of_mapClusterPt hA hc hres' hcl)
  exact eq_inv_sum_smul_of_mem_stdSimplex ha hs

/-- **The direction lemma for an irreducible limit, residual form.** At an irreducible `M` with a
strictly positive eigenvector `v` at `r`: nonnegative nonzero `y t` whose residual
`c t • y t − A t *ᵥ y t` is small against `Σ y t`, with `A t → M` and `c t → r`, have
`y t / Σ y t → v / Σ v`. Periodic `M` is included. -/
theorem IsIrreducible.tendsto_inv_sum_smul_of_residual [Nonempty n] {M : Matrix n n ℝ}
    (hM : M.IsIrreducible) {r : ℝ} {v : n → ℝ} (hv : ∀ i, 0 < v i)
    (hvr : ∀ i, (M *ᵥ v) i = r * v i) {A : ι → Matrix n n ℝ} {c : ι → ℝ} {y : ι → n → ℝ}
    (hA : Tendsto A l (𝓝 M)) (hc : Tendsto c l (𝓝 r))
    (hy : ∀ᶠ t in l, ∀ i, 0 ≤ y t i) (hy0 : ∀ᶠ t in l, y t ≠ 0)
    (hres : Tendsto (fun t ↦ (∑ i, y t i)⁻¹ • (c t • y t - A t *ᵥ y t)) l (𝓝 0)) :
    Tendsto (fun t ↦ (∑ i, y t i)⁻¹ • y t) l (𝓝 ((∑ i, v i)⁻¹ • v)) :=
  Matrix.tendsto_inv_sum_smul_of_residual (fun _ _ hw ↦ hM.eq_smul hv hvr hw) hA hc hy hy0 hres

/-- **The direction lemma for an irreducible limit, supersolution form.** At an irreducible `M`
with a strictly positive eigenvector `v` at `r`: nonnegative nonzero `y t` with
`A t *ᵥ y t ≤ c t • y t`, `A t → M` and `c t → r`, have `y t / Σ y t → v / Σ v`. No growth of
`y t` and no sign condition on `A t` is assumed; periodic `M` is included. -/
theorem IsIrreducible.tendsto_inv_sum_smul_of_mulVec_le [Nonempty n] {M : Matrix n n ℝ}
    (hM : M.IsIrreducible) {r : ℝ} {v : n → ℝ} (hv : ∀ i, 0 < v i)
    (hvr : ∀ i, (M *ᵥ v) i = r * v i) {A : ι → Matrix n n ℝ} {c : ι → ℝ} {y : ι → n → ℝ}
    (hA : Tendsto A l (𝓝 M)) (hc : Tendsto c l (𝓝 r))
    (hy : ∀ᶠ t in l, ∀ i, 0 ≤ y t i) (hy0 : ∀ᶠ t in l, y t ≠ 0)
    (hsup : ∀ᶠ t in l, ∀ i, (A t *ᵥ y t) i ≤ c t * y t i) :
    Tendsto (fun t ↦ (∑ i, y t i)⁻¹ • y t) l (𝓝 ((∑ i, v i)⁻¹ • v)) := by
  obtain ⟨u, hu, hur⟩ := exists_left_pos_eigenvector hM hv hvr
  refine tendsto_inv_sum_smul_of_mapClusterPt hy hy0 fun a ha hcl ↦ ?_
  have hsup' : ∀ᶠ t in l, ∀ i, (A t *ᵥ ((∑ i, y t i)⁻¹ • y t)) i ≤
      c t * ((∑ i, y t i)⁻¹ • y t) i := by
    filter_upwards [hsup, hy] with t ht hyt i
    have hs : 0 ≤ (∑ i, y t i)⁻¹ := inv_nonneg.2 (Finset.sum_nonneg fun i _ ↦ hyt i)
    simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left (ht i) hs]
  have hle := mulVec_le_mul_of_mapClusterPt hA hc hsup' hcl
  have hzero : ∑ i, u i * (r * a i - (M *ᵥ a) i) = 0 := by
    have h1 : u ⬝ᵥ (M *ᵥ a) = r * (u ⬝ᵥ a) := by
      rw [dotProduct_mulVec, dotProduct, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hur j]; ring
    simp only [mul_sub, Finset.sum_sub_distrib]
    simp only [dotProduct] at h1
    rw [h1, Finset.mul_sum]
    simp [mul_left_comm]
  have heq : ∀ i, (M *ᵥ a) i = r * a i := by
    intro i
    have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (hu j).le (sub_nonneg.2 (hle j))).1 hzero i (Finset.mem_univ _)
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (hu i).ne'
    · linarith
  obtain ⟨s, hs⟩ := hM.eq_smul hv hvr heq
  exact eq_inv_sum_smul_of_mem_stdSimplex ha hs

/-- **The left direction lemma, supersolution form.** At an irreducible `M` with a strictly
positive left eigenvector `u` at `r`: nonnegative nonzero `y t` with `y t ᵥ* A t ≤ c t • y t`,
`A t → M` and `c t → r`, have `y t / Σ y t → u / Σ u`. -/
theorem IsIrreducible.tendsto_inv_sum_smul_of_vecMul_le [Nonempty n] {M : Matrix n n ℝ}
    (hM : M.IsIrreducible) {r : ℝ} {u : n → ℝ} (hu : ∀ i, 0 < u i)
    (hur : ∀ j, (u ᵥ* M) j = r * u j) {A : ι → Matrix n n ℝ} {c : ι → ℝ} {y : ι → n → ℝ}
    (hA : Tendsto A l (𝓝 M)) (hc : Tendsto c l (𝓝 r))
    (hy : ∀ᶠ t in l, ∀ i, 0 ≤ y t i) (hy0 : ∀ᶠ t in l, y t ≠ 0)
    (hsup : ∀ᶠ t in l, ∀ j, (y t ᵥ* A t) j ≤ c t * y t j) :
    Tendsto (fun t ↦ (∑ i, y t i)⁻¹ • y t) l (𝓝 ((∑ i, u i)⁻¹ • u)) := by
  refine hM.transpose.tendsto_inv_sum_smul_of_mulVec_le hu (by simpa [mulVec_transpose] using hur)
    (((continuous_id.matrix_transpose).tendsto M).comp hA) hc hy hy0 ?_
  simpa [Function.comp_def, mulVec_transpose] using hsup

/-- **The left direction lemma, residual form.** At an irreducible `M` with a strictly positive
left eigenvector `u` at `r`: nonnegative nonzero `y t` whose residual `c t • y t − y t ᵥ* A t` is
small against `Σ y t`, with `A t → M` and `c t → r`, have `y t / Σ y t → u / Σ u`. -/
theorem IsIrreducible.tendsto_inv_sum_smul_of_residual_vecMul [Nonempty n] {M : Matrix n n ℝ}
    (hM : M.IsIrreducible) {r : ℝ} {u : n → ℝ} (hu : ∀ i, 0 < u i)
    (hur : ∀ j, (u ᵥ* M) j = r * u j) {A : ι → Matrix n n ℝ} {c : ι → ℝ} {y : ι → n → ℝ}
    (hA : Tendsto A l (𝓝 M)) (hc : Tendsto c l (𝓝 r))
    (hy : ∀ᶠ t in l, ∀ i, 0 ≤ y t i) (hy0 : ∀ᶠ t in l, y t ≠ 0)
    (hres : Tendsto (fun t ↦ (∑ i, y t i)⁻¹ • (c t • y t - y t ᵥ* A t)) l (𝓝 0)) :
    Tendsto (fun t ↦ (∑ i, y t i)⁻¹ • y t) l (𝓝 ((∑ i, u i)⁻¹ • u)) := by
  refine hM.transpose.tendsto_inv_sum_smul_of_residual hu (by simpa [mulVec_transpose] using hur)
    (((continuous_id.matrix_transpose).tendsto M).comp hA) hc hy hy0 ?_
  simpa [Function.comp_def, mulVec_transpose] using hres

/-- **From the direction by coordinate sums to the direction by a linear functional.** If
`(Σ y_t)⁻¹ y_t → (Σ v)⁻¹ v` with `Σ v ≠ 0` and `u ⬝ᵥ v = 1`, then `(u ⬝ᵥ y_t)⁻¹ y_t → v`. -/
theorem tendsto_inv_dotProduct_smul_of_tendsto_inv_sum_smul {V α : Type*} [Fintype V]
    {l : Filter α} {u v : V → ℝ} {y : α → V → ℝ}
    (hdir : Tendsto (fun t => (∑ S, y t S)⁻¹ • y t) l (𝓝 ((∑ S, v S)⁻¹ • v)))
    (hvs : ∑ S, v S ≠ 0) (huv : u ⬝ᵥ v = 1) :
    Tendsto (fun t => (u ⬝ᵥ y t)⁻¹ • y t) l (𝓝 v) := by
  set W := (∑ S, v S)⁻¹ • v with hWdef
  have huW : u ⬝ᵥ W = (∑ S, v S)⁻¹ := by rw [hWdef, dotProduct_smul, huv, smul_eq_mul, mul_one]
  have huW0 : u ⬝ᵥ W ≠ 0 := by rw [huW]; exact inv_ne_zero hvs
  have hu' : Tendsto (fun t => u ⬝ᵥ ((∑ S, y t S)⁻¹ • y t)) l (𝓝 (u ⬝ᵥ W)) :=
    ((continuous_const.dotProduct continuous_id).tendsto W).comp hdir
  have h2 := (hu'.inv₀ huW0).smul hdir
  have hlimv : (u ⬝ᵥ W)⁻¹ • W = v := by
    rw [huW, inv_inv, hWdef, smul_smul, mul_inv_cancel₀ hvs, one_smul]
  rw [hlimv] at h2
  refine h2.congr' ((hu'.eventually_ne huW0).mono fun t ht => ?_)
  rw [dotProduct_smul, smul_eq_mul] at ht ⊢
  have hσ : (∑ S, y t S) ≠ 0 := fun h => left_ne_zero_of_mul ht (by simp [h])
  have han := right_ne_zero_of_mul ht
  rw [smul_smul]
  congr 1
  field_simp

/-- **Stationary laws follow an irreducible limit.** Let `A₀` be irreducible with a positive
stationary law `π` of total one, and let `A_i → A₀` be matrices that are eventually nonnegative
with all row sums one. Then there are `p_i` which eventually are positive laws with
`p_i A_i = p_i`, and `p_i → π`. -/
theorem IsIrreducible.exists_tendsto_stationary {n : Type*} [Fintype n] {ι : Type*}
    {l : Filter ι} {A₀ : Matrix n n ℝ} (hirr : A₀.IsIrreducible) {π : n → ℝ}
    (hπ : ∀ R, 0 < π R) (hπ1 : ∑ R, π R = 1) (hstat : π ᵥ* A₀ = π) {A : ι → Matrix n n ℝ}
    (hA : Tendsto A l (𝓝 A₀)) (hA0 : ∀ᶠ i in l, ∀ R T, 0 ≤ A i R T)
    (hA1 : ∀ᶠ i in l, ∀ R, ∑ T, A i R T = 1) :
    ∃ p : ι → n → ℝ, (∀ᶠ i in l, (∀ R, 0 < p i R) ∧ ∑ R, p i R = 1 ∧ p i ᵥ* A i = p i) ∧
      Tendsto p l (𝓝 π) := by
  classical
  rcases l.eq_or_neBot with rfl | hl
  · exact ⟨fun _ => π, eventually_bot, tendsto_bot⟩
  have : Nonempty n := by
    refine not_isEmpty_iff.1 fun he => ?_
    simp at hπ1
  have hhalf : ((1 / 2 : ℝ) • A₀).IsIrreducible := by
    have hn : ∀ R T, 0 ≤ ((1 / 2 : ℝ) • A₀) R T := fun R T =>
      mul_nonneg (by norm_num) (hirr.nonneg R T)
    rw [isIrreducible_iff_exists_pow_pos hn]
    intro R T
    obtain ⟨k, hk, hpos⟩ := (isIrreducible_iff_exists_pow_pos hirr.nonneg).1 hirr R T
    refine ⟨k, hk, ?_⟩
    rw [smul_pow]
    exact mul_pos (by positivity) hpos
  have hAle : ∀ᶠ i in l, ∀ R T, ((1 / 2 : ℝ) • A₀) R T ≤ A i R T := by
    refine eventually_all.2 fun R => eventually_all.2 fun T => ?_
    rcases (hirr.nonneg R T).eq_or_lt with h0 | h0
    · filter_upwards [hA0] with i hi
      rw [Matrix.smul_apply, ← h0, smul_zero]
      exact hi R T
    · have h1 := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hA R) T
      refine (h1.eventually (lt_mem_nhds (half_lt_self h0))).mono fun i hi => ?_
      rw [Matrix.smul_apply, smul_eq_mul]
      linarith
  have hexp : ∀ᶠ i in l, ∃ p : n → ℝ, (∀ R, 0 < p R) ∧ ∑ R, p R = 1 ∧ p ᵥ* A i = p := by
    filter_upwards [hAle, hA1] with i hi1 hi2
    have hAirr := isIrreducible_of_le hhalf hi1
    have hA1' : ∀ R, (A i *ᵥ fun _ => (1 : ℝ)) R = 1 * 1 := by
      intro R
      simpa [mulVec, dotProduct] using hi2 R
    obtain ⟨p, hp, hpA⟩ := exists_left_pos_eigenvector hAirr (fun _ => one_pos) hA1'
    have hps : 0 < ∑ R, p R := Finset.sum_pos (fun R _ => hp R) Finset.univ_nonempty
    refine ⟨(∑ R, p R)⁻¹ • p, fun R => mul_pos (inv_pos.2 hps) (hp R), ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      rw [← Finset.mul_sum, inv_mul_cancel₀ hps.ne']
    · rw [smul_vecMul]
      congr 1
      funext T
      rw [hpA T, one_mul]
  obtain ⟨p, hp⟩ := hexp.choice
  refine ⟨p, hp, ?_⟩
  have h1 := hirr.tendsto_inv_sum_smul_of_residual_vecMul (r := 1) hπ
    (fun j => by rw [hstat, one_mul]) hA tendsto_const_nhds (y := p)
    (hp.mono fun i hi R => (hi.1 R).le) (hp.mono fun i hi h0 => by
      have := hi.2.1
      rw [h0] at this
      simp at this) (tendsto_const_nhds.congr' (hp.mono fun i hi => by
        simp only [hi.2.2, one_smul, sub_self, smul_zero]))
  rw [hπ1, inv_one, one_smul] at h1
  refine h1.congr' (hp.mono fun i hi => ?_)
  rw [hi.2.1, inv_one, one_smul]

/-- **An affine system whose solutions diverge is critical in the limit.** Let square matrices
`A_x` converge to `A` along a nontrivial filter, let `lv` be a positive vector with
`lv·A = r·lv`, and let `b_x` and `y_x` satisfy, eventually, `y_x = b_x + A_x·y_x` with `b_x ≥ 0`
and `y_x ≥ 0`, every coordinate of `b_x` being bounded above along the filter. If the sum of the
coordinates of `y_x` tends to infinity, then `r = 1`. -/
theorem eq_one_of_vecMul_eq_smul_of_tendsto_sum_atTop {n : Type*} [Fintype n] {ι : Type*}
    {l : Filter ι} [l.NeBot] {A : ι → Matrix n n ℝ} {A' : Matrix n n ℝ} {b y : ι → n → ℝ}
    (hA : Tendsto A l (𝓝 A')) (hbb : ∀ i, l.IsBoundedUnder (· ≤ ·) fun x => b x i)
    (hb : ∀ᶠ x in l, ∀ i, 0 ≤ b x i) (hy : ∀ᶠ x in l, ∀ i, 0 ≤ y x i)
    (hfix : ∀ᶠ x in l, ∀ i, y x i = b x i + (A x *ᵥ y x) i)
    (htop : Tendsto (fun x => ∑ i, y x i) l atTop) {lv : n → ℝ} (hlv : ∀ i, 0 < lv i) {r : ℝ}
    (hlA : lv ᵥ* A' = r • lv) : r = 1 := by
  have : Nonempty n := by
    by_contra h
    rw [not_nonempty_iff] at h
    obtain ⟨x, hx⟩ := (htop.eventually_gt_atTop 0).exists
    simp at hx
  set Y : ι → ℝ := fun x => ∑ i, y x i with hYdef
  set ε : ι → ℝ := fun x => ∑ i, ∑ j, |A x i j - A' i j| with hεdef
  have hε : Tendsto ε l (𝓝 0) := by
    have h : Tendsto ε l (𝓝 (∑ i, ∑ j, |A' i j - A' i j|)) :=
      tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
        ((tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hA i) j).sub tendsto_const_nhds).abs
    simpa using h
  set Λ := ∑ i, lv i with hΛdef
  have hΛ : 0 < Λ := Finset.sum_pos (fun i _ => hlv i) Finset.univ_nonempty
  obtain ⟨lmin, hlmin, hlminle⟩ : ∃ m > 0, ∀ i, m ≤ lv i :=
    ⟨Finset.univ.inf' Finset.univ_nonempty lv, (Finset.lt_inf'_iff _).2 fun i _ => hlv i,
      fun i => Finset.inf'_le _ (Finset.mem_univ i)⟩
  have hlΛ : ∀ i, lv i ≤ Λ := fun i =>
    Finset.single_le_sum (f := lv) (fun j _ => (hlv j).le) (Finset.mem_univ i)
  have hident : ∀ᶠ x in l, lv ⬝ᵥ y x = lv ⬝ᵥ b x + r * (lv ⬝ᵥ y x) +
      lv ⬝ᵥ ((A x - A') *ᵥ y x) := by
    filter_upwards [hfix] with x hx
    have h1 : y x = b x + A x *ᵥ y x := funext fun i => hx i
    have h2 : lv ⬝ᵥ (A' *ᵥ y x) = r * (lv ⬝ᵥ y x) := by
      rw [Matrix.dotProduct_mulVec, hlA, smul_dotProduct, smul_eq_mul]
    conv_lhs => rw [h1]
    rw [dotProduct_add, Matrix.sub_mulVec, dotProduct_sub, h2]
    ring
  have hΔ : ∀ᶠ x in l, |lv ⬝ᵥ ((A x - A') *ᵥ y x)| ≤ Λ * ε x * Y x := by
    filter_upwards [hy] with x hy0
    have hyY : ∀ j, y x j ≤ Y x := fun j =>
      Finset.single_le_sum (f := fun i => y x i) (fun i _ => hy0 i) (Finset.mem_univ j)
    calc |lv ⬝ᵥ ((A x - A') *ᵥ y x)|
        ≤ ∑ i, lv i * ∑ j, |A x i j - A' i j| * y x j := by
          simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [abs_mul, abs_of_pos (hlv i)]
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun j _ => ?_)) (hlv i).le
          rw [abs_mul, abs_of_nonneg (hy0 j)]
      _ ≤ ∑ i, Λ * ∑ j, |A x i j - A' i j| * Y x := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul (hlΛ i) (Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hyY j) (abs_nonneg _)) (Finset.sum_nonneg fun j _ =>
              mul_nonneg (abs_nonneg _) (hy0 j)) hΛ.le
      _ = Λ * ε x * Y x := by
          rw [hεdef]
          simp only [← Finset.sum_mul, ← Finset.mul_sum]
          ring
  have hly : ∀ᶠ x in l, lmin * Y x ≤ lv ⬝ᵥ y x := by
    filter_upwards [hy] with x hy0
    rw [hYdef, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hlminle i) (hy0 i)
  have hYpos : ∀ᶠ x in l, 0 < Y x := htop.eventually_gt_atTop 0
  rcases lt_trichotomy r 1 with hlt | heq | hgt
  · exfalso
    choose B₀ hB₀ using fun i => hbb i
    set B := lv ⬝ᵥ B₀ with hBdef
    have hlb : ∀ᶠ x in l, lv ⬝ᵥ b x ≤ B :=
      (eventually_all.2 fun i => eventually_map.1 (hB₀ i)).mono fun x hx =>
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx i) (hlv i).le
    have hc : 0 < (1 - r) * lmin / 2 := by
      have := mul_pos (sub_pos.2 hlt) hlmin
      linarith
    have hev := ((hε.const_mul Λ).eventually (eventually_lt_nhds (by
      rw [mul_zero]; exact hc))).and (hlb.and (hident.and (hΔ.and (hly.and (hYpos.and
        (htop.eventually_gt_atTop (2 * B / ((1 - r) * lmin))))))))
    obtain ⟨x, h1, h2, hid, hd, hl, hYp, h4⟩ := hev.exists
    have hd' := (le_abs_self _).trans hd
    have hkey : (1 - r) * lmin * Y x ≤ B + (1 - r) * lmin / 2 * Y x := by
      have : (1 - r) * (lv ⬝ᵥ y x) = lv ⬝ᵥ b x + lv ⬝ᵥ ((A x - A') *ᵥ y x) := by linarith
      have e1 : (1 - r) * lmin * Y x ≤ (1 - r) * (lv ⬝ᵥ y x) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hl (sub_pos.2 hlt).le
      have e2 : Λ * ε x * Y x ≤ (1 - r) * lmin / 2 * Y x :=
        mul_le_mul_of_nonneg_right h1.le hYp.le
      linarith
    have hB0 : 0 < (1 - r) * lmin := mul_pos (sub_pos.2 hlt) hlmin
    change 2 * B / ((1 - r) * lmin) < Y x at h4
    rw [div_lt_iff₀ hB0] at h4
    nlinarith
  · exact heq
  · exfalso
    have hc : 0 < (r - 1) * lmin := mul_pos (sub_pos.2 hgt) hlmin
    have hev := ((hε.const_mul Λ).eventually (eventually_lt_nhds (by
      rw [mul_zero]; exact hc))).and (hb.and (hident.and (hΔ.and (hly.and hYpos))))
    obtain ⟨x, h1, hbx, hid, hd, hl, hYp⟩ := hev.exists
    have hd' := (neg_abs_le _).trans (le_refl (lv ⬝ᵥ ((A x - A') *ᵥ y x)))
    have hlb : 0 ≤ lv ⬝ᵥ b x := Finset.sum_nonneg fun i _ => mul_nonneg (hlv i).le (hbx i)
    have : (r - 1) * (lv ⬝ᵥ y x) ≤ Λ * ε x * Y x := by linarith
    have e1 : (r - 1) * lmin * Y x ≤ (r - 1) * (lv ⬝ᵥ y x) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hl (sub_pos.2 hgt).le
    have e2 : Λ * ε x * Y x < (r - 1) * lmin * Y x := mul_lt_mul_of_pos_right h1 hYp
    linarith

/-- **Every nonnegative matrix has a nonnegative eigenvector at its spectral radius**, normalised
to the standard simplex. No irreducibility is assumed. -/
theorem exists_mem_stdSimplex_mulVec_eq_realRadius_mul [Nonempty n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : ∀ i j, 0 ≤ M i j) :
    ∃ v ∈ stdSimplex ℝ n, ∀ i, (M *ᵥ v) i = M.realRadius * v i := by
  set B : ℕ → Matrix n n ℝ := fun k ↦ M + ((k : ℝ) + 1)⁻¹ • Matrix.of fun _ _ ↦ (1 : ℝ) with hB
  have hBpos : ∀ k i j, 0 < B k i j := fun k i j ↦ by
    simp only [hB, add_apply, smul_apply, of_apply, smul_eq_mul, mul_one]
    exact add_pos_of_nonneg_of_pos (hM i j) (by positivity)
  have hBirr : ∀ k, (B k).IsIrreducible := fun k ↦
    (isIrreducible_iff_exists_pow_pos fun i j ↦ (hBpos k i j).le).2
      fun i j ↦ ⟨1, one_pos, by simpa using hBpos k i j⟩
  choose z r hz hr hzr hρ using fun k ↦ exists_perron (hBirr k)
  have hrr : ∀ k, (B k).realRadius = r k := fun k ↦ by
    rw [realRadius, hρ k, ENNReal.toReal_ofReal (hr k).le]
  have hBt : Tendsto B atTop (𝓝 M) := by
    have h0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have := (tendsto_const_nhds (x := M)).add (h0.smul_const (Matrix.of fun _ _ ↦ (1 : ℝ)))
    rwa [zero_smul, add_zero] at this
  have hrt : Tendsto r atTop (𝓝 M.realRadius) := by
    exact (tendsto_toReal_spectralRadius_of_tendsto_entries (X := B) (Y := M)
      fun i j ↦ ((continuous_apply_apply i j).tendsto M).comp hBt).congr hrr
  have hw : ∀ k, (∑ i, z k i)⁻¹ • z k ∈ stdSimplex ℝ n := fun k ↦
    inv_sum_smul_mem_stdSimplex (fun i ↦ (hz k i).le) fun h ↦ by
      simpa [h] using hz k (Classical.arbitrary n)
  obtain ⟨a, ha, hcl⟩ := (isCompact_stdSimplex ℝ n).exists_mapClusterPt (f := atTop)
    (u := fun k ↦ (∑ i, z k i)⁻¹ • z k) (tendsto_principal.2 (Eventually.of_forall hw))
  refine ⟨a, ha, mulVec_eq_mul_of_mapClusterPt hBt hrt (tendsto_const_nhds.congr fun k ↦ ?_) hcl⟩
  have : B k *ᵥ z k = r k • z k := funext fun i ↦ by simpa using hzr k i
  rw [mulVec_smul, this, smul_comm, sub_self]

/-- **Every nonnegative matrix has a nonnegative left eigenvector at its spectral radius**,
normalised to the standard simplex. No irreducibility is assumed. -/
theorem exists_mem_stdSimplex_vecMul_eq_realRadius_mul [Nonempty n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : ∀ i j, 0 ≤ M i j) :
    ∃ u ∈ stdSimplex ℝ n, ∀ j, (u ᵥ* M) j = M.realRadius * u j := by
  obtain ⟨u, hu, hur⟩ := exists_mem_stdSimplex_mulVec_eq_realRadius_mul (M := Mᵀ) fun i j ↦ hM j i
  have hρ : Mᵀ.realRadius = M.realRadius := by
    rw [realRadius, realRadius, transpose_map, spectralRadius_transpose]
  exact ⟨u, hu, fun j ↦ by simpa [mulVec_transpose, hρ] using hur j⟩

end Matrix

/-- If `s t • y t → p ≠ 0` with `s t > 0`, the unit vectors `y t / ‖y t‖` converge to
`p / ‖p‖`. -/
theorem Filter.Tendsto.normalize_of_pos_smul {ι E : Type*} {l : Filter ι}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {y : ι → E} {s : ι → ℝ} {p : E}
    (hs : ∀ᶠ t in l, 0 < s t) (h : Tendsto (fun t ↦ s t • y t) l (𝓝 p)) (hp : p ≠ 0) :
    Tendsto (fun t ↦ NormedSpace.normalize (y t)) l (𝓝 (NormedSpace.normalize p)) :=
  ((h.norm.inv₀ (norm_ne_zero_iff.2 hp)).smul h).congr'
    (hs.mono fun _ ht ↦ NormedSpace.normalize_smul_of_pos ht _)

namespace Matrix

variable {n : Type*} [Fintype n] {ι : Type*} {l : Filter ι}

/-- **The direction lemma in norm.** At an irreducible `M` with a strictly positive eigenvector `v`
at `r`: nonnegative nonzero `y t` with `A t *ᵥ y t ≤ c t • y t`, `A t → M` and `c t → r`, have
`y t / ‖y t‖ → v / ‖v‖`. -/
theorem IsIrreducible.tendsto_normalize_of_mulVec_le [Nonempty n] {M : Matrix n n ℝ}
    (hM : M.IsIrreducible) {r : ℝ} {v : n → ℝ} (hv : ∀ i, 0 < v i)
    (hvr : ∀ i, (M *ᵥ v) i = r * v i) {A : ι → Matrix n n ℝ} {c : ι → ℝ} {y : ι → n → ℝ}
    (hA : Tendsto A l (𝓝 M)) (hc : Tendsto c l (𝓝 r))
    (hy : ∀ᶠ t in l, ∀ i, 0 ≤ y t i) (hy0 : ∀ᶠ t in l, y t ≠ 0)
    (hsup : ∀ᶠ t in l, ∀ i, (A t *ᵥ y t) i ≤ c t * y t i) :
    Tendsto (fun t ↦ NormedSpace.normalize (y t)) l (𝓝 (NormedSpace.normalize v)) := by
  have hvs : 0 < ∑ i, v i := Finset.sum_pos (fun i _ ↦ hv i) Finset.univ_nonempty
  have hv0 : v ≠ 0 := fun h ↦ by simpa [h] using hv (Classical.arbitrary n)
  have hpos : ∀ᶠ t in l, 0 < (∑ i, y t i)⁻¹ := (hy.and hy0).mono fun t ht ↦ by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 ht.2
    exact inv_pos.2 (Finset.sum_pos' (fun i _ ↦ ht.1 i)
      ⟨j, Finset.mem_univ _, lt_of_le_of_ne (ht.1 j) (Ne.symm hj)⟩)
  have key := (hM.tendsto_inv_sum_smul_of_mulVec_le hv hvr hA hc hy hy0 hsup).normalize_of_pos_smul
    hpos (smul_ne_zero (inv_ne_zero hvs.ne') hv0)
  rwa [NormedSpace.normalize_smul_of_pos (inv_pos.2 hvs)] at key

end Matrix
