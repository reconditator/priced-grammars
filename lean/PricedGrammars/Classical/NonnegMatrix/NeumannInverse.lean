/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import PricedGrammars.Classical.NonnegMatrix.Basic
import PricedGrammars.Classical.NonnegMatrix.BlockTriangular
import PricedGrammars.Classical.NonnegMatrix.SpectralRadius

/-!
# The literal resolvent `(I − M)⁻¹`

The affine systems `y = d + M·y` are solved by the Neumann series
(`Matrix.neumannSolve`), with uniqueness through the vanishing of the entrywise
matrix powers (`Matrix.affine_solution_unique`), without inverting `I − M`. This
file gives the algebraic reading: under entrywise summability of the powers, the
matrix `1 − M` really is a **unit**, and its inverse applied to a source vector really is
the Neumann solve. The Neumann series sums to `(1 − A)⁻¹` whenever the powers are entrywise
summable.

## Main results

* `isUnit_one_sub_of_summable_pow_entry` — `1 − M` is a unit of the matrix
  ring whenever the entries of the powers of `M` are summable.
* `inv_one_sub_mulVec_eq_neumannSolve` — `(1 − M)⁻¹·d = Σ_k M^k·d`.
* `Matrix.inv_one_sub_mulVec_eq_add` — where `1 − M` is invertible, `v = (1 − M)⁻¹·b` solves
  `v = b + M·v`.
* `Matrix.inv_one_sub_apply` — entrywise, `(1 − M)⁻¹ i j = Σ_k (M^k) i j`; and
  `Matrix.inv_one_sub_nonneg` — for `M ≥ 0` entrywise with summable powers the resolvent is
  entrywise nonnegative.
* `Matrix.neumannSolve_eq_sum_visitation` — the Neumann solve at `s` is the total
  `Σ_R (Σ_k (M^k) s R)·b(R)` of the source against the row `s` of the power sums.
* `Matrix.summable_pow_of_mulVec_le` — a nonnegative matrix moving a strictly positive
  vector by at most a factor `ϑ ∈ [0, 1)` has entrywise summable powers (through the spectral
  radius).
* `Matrix.hasSum_pow_inv_one_sub` — the Neumann series of `A` sums to `(1 − A)⁻¹` when the powers
  are entrywise summable.
* `Matrix.tendsto_inv_one_sub` — the resolvent is continuous at a matrix where `1 − A` is a unit,
  along any filter; `Matrix.tendsto_neumannSolve` — the Neumann solve converges along a filter
  when the powers are entrywise summable at the limit and eventually along the filter.
* `Matrix.exists_eventually_mulVec_le` — near a nonnegative matrix of spectral radius below one,
  one strictly positive vector is moved by a fixed factor `ϑ < 1` by every matrix eventually.
* `Matrix.sum_mul_eq_of_affine_of_affine_transpose` — a solution `y` of `y = d + M·y` and a
  solution `v` of the transposed system seeded at `s` satisfy `Σ_R v R · d R = y s`.

## Modeling decisions

* **Subcriticality in its summable form.** The resolvent statements that identify the inverse with
  the series assume that the entries of the powers of the matrix are summable, not a spectral bound;
  `Matrix.inv_one_sub_mulVec_eq_add` and `Matrix.tendsto_inv_one_sub` assume only that `1 − M` is
  invertible. The summability itself is supplied from a positive vector moved by a factor below one
  (`Matrix.summable_pow_of_mulVec_le`).
* **Real matrices on a finite index type**, with the matrix ring's inverse `⁻¹`, which is the
  true inverse once `1 − M` is shown to be a unit.

## Scope

The results show that `1 − M` is invertible and that its inverse is the Neumann series;
they give no upper bound on the inverse or on its entries (only their nonnegativity for a
nonnegative `M`).

## Implementation notes

* The unit is obtained from `det ≠ 0` by way of injectivity: a kernel vector
  of `1 − M` satisfies `v = M·v`, hence `v = M^k·v` for every `k`, and the
  powers vanish. This is the argument of `Matrix.affine_solution_unique`, read
  as a statement about the determinant.
* The resolvent statements use no spectral input: they assume summability of the entries of the
  powers, or invertibility of `1 − M`; a spectral radius below one implies the summability
  (`Matrix.summable_pow_apply_of_spectralRadius_lt_one`). Two statements do use the spectral radius:
  `Matrix.exists_eventually_mulVec_le` assumes it below one, and `Matrix.summable_pow_of_mulVec_le`
  passes through it.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013, ch. 5
  (the Neumann series).
* A. Berman and R. J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*, SIAM, 1994,
  ch. 6 (M-matrices).

## Tags

Neumann series, resolvent, matrix inverse, subcriticality
-/

@[expose] public section

open scoped BigOperators Topology

open Matrix Filter

namespace Matrix

section AbstractMatrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **`1 − M` is a unit.** If the entries of the powers of `M` are summable
then `1 − M` is invertible in the matrix ring: a kernel vector would be a
fixed vector of `M`, hence fixed by every power, hence zero. -/
theorem isUnit_one_sub_of_summable_pow_entry {M : Matrix V V ℝ}
    (hM : ∀ i j, Summable fun k => (M ^ k) i j) : IsUnit (1 - M) := by
  have htend : ∀ i j, Tendsto (fun k => (M ^ k) i j) atTop (𝓝 0) :=
    fun i j => (hM i j).tendsto_atTop_zero
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  refine hv0 ?_
  have hfix : v = 0 + M *ᵥ v := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv
    simpa using hv
  have hzero : (0 : V → ℝ) = 0 + M *ᵥ (0 : V → ℝ) := by simp
  exact Matrix.affine_solution_unique htend hfix hzero

/-- **The resolvent is the Neumann series.** `(1 − M)⁻¹·d = Σ_k M^k·d`. Here the entries of the
powers of `M` are summable. -/
theorem inv_one_sub_mulVec_eq_neumannSolve {M : Matrix V V ℝ}
    (hM : ∀ i j, Summable fun k => (M ^ k) i j) (d : V → ℝ) :
    (1 - M)⁻¹ *ᵥ d = neumannSolve M d := by
  have hdet : IsUnit (1 - M).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_of_summable_pow_entry hM)
  set y : V → ℝ := neumannSolve M d with hydef
  have heq : y = d + M *ᵥ y := neumannSolve_eq hM d
  have hy : (1 - M) *ᵥ y = d := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add]
    exact heq
  calc (1 - M)⁻¹ *ᵥ d = (1 - M)⁻¹ *ᵥ ((1 - M) *ᵥ y) := by rw [hy]
    _ = ((1 - M)⁻¹ * (1 - M)) *ᵥ y := by rw [Matrix.mulVec_mulVec]
    _ = y := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

end AbstractMatrix

open scoped ENNReal NNReal in
/-- The resolvent's entries are the sums of the entries of the powers. Here the entries of the
powers of `M` are summable. -/
theorem inv_one_sub_apply {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : ∀ (i j : V), Summable fun k ↦ (M ^ k) i j) (i j : V) : ((1 : Matrix V V
    ℝ) - M)⁻¹ i j = ∑' (k : ℕ), (M ^ k) i j := by
  have h := Matrix.inv_one_sub_mulVec_eq_neumannSolve hM
    (fun l => if l = j then (1 : ℝ) else 0)
  have hl : (1 - M)⁻¹ *ᵥ (fun l => if l = j then (1 : ℝ) else 0) = fun i => (1 - M)⁻¹ i j := by
    funext i
    rw [Matrix.mulVec_apply_eq_sum]
    rw [Finset.sum_congr rfl fun l (_ : l ∈ Finset.univ) => by
      rw [mul_ite, mul_one, mul_zero], Finset.sum_ite_eq' Finset.univ j
      (fun l => (1 - M)⁻¹ i l), if_pos (Finset.mem_univ j)]
  have hr : neumannSolve M (fun l => if l = j then (1 : ℝ) else 0)
      = fun i => ∑' k : ℕ, (M ^ k) i j := by
    funext i
    rw [neumannSolve]
    refine tsum_congr fun k => ?_
    rw [Matrix.mulVec_apply_eq_sum]
    rw [Finset.sum_congr rfl fun l (_ : l ∈ Finset.univ) => by
      rw [mul_ite, mul_one, mul_zero], Finset.sum_ite_eq' Finset.univ j
      (fun l => (M ^ k) i l), if_pos (Finset.mem_univ j)]
  rw [hl] at h
  rw [hr] at h
  exact congrFun h i

open scoped ENNReal NNReal in
/-- **The resolvent of a subcritical nonnegative matrix is nonnegative.** -/
theorem inv_one_sub_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hnn : ∀ (i j : V), (0 : ℝ) ≤ M i j)
    (hM : ∀ (i j : V), Summable fun k ↦ (M ^ k) i j) (i j : V) : (0 : ℝ) ≤ ((1 : Matrix V V ℝ) -
    M)⁻¹ i j := by
  rw [inv_one_sub_apply hM]
  exact tsum_nonneg fun k => Matrix.pow_apply_nonneg hnn k i j

/-- **The visitation reading.** Under entrywise summability of the powers of `M`, the Neumann
solve at `s` is the visitation-weighted total `Σ_R v_s(R)·b(R)` of the source, with
`v_s(R) = Σ_k (M^k)(s,R)`. -/
theorem neumannSolve_eq_sum_visitation {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (b : V → ℝ) (hsum : ∀ (i j : V), Summable fun k ↦ (M ^ k) i j) (s : V) :
    M.neumannSolve b s = ∑ R, (∑' (k : ℕ), (M ^ k) s R) * b R := by
  have hterm : ∀ k : ℕ, ((M ^ k) *ᵥ b) s = ∑ R, (M ^ k) s R * b R := fun k => by
    rw [Matrix.mulVec_apply_eq_sum]
  rw [neumannSolve, tsum_congr hterm,
    Summable.tsum_finsetSum fun R _ => (hsum s R).mul_right (b R)]
  exact Finset.sum_congr rfl fun R _ => by rw [tsum_mul_right]

/-- **The resolvent is continuous at an invertible point, along any filter.** -/
theorem tendsto_inv_one_sub {V : Type*} [Fintype V] [DecidableEq V] {ι : Type*}
    {l : Filter ι} {A : ι → Matrix V V ℝ} {Astar : Matrix V V ℝ}
    (hunit : IsUnit ((1 : Matrix V V ℝ) - Astar)) (hA : Filter.Tendsto A l (nhds Astar)) :
    Filter.Tendsto (fun i ↦ ((1 : Matrix V V ℝ) - A i)⁻¹) l (nhds ((1 : Matrix V V ℝ) - Astar)⁻¹) :=
    by
  have hdet : (1 - Astar).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  have hinv : ContinuousAt Ring.inverse (1 - Astar).det := by
    have : (Ring.inverse : ℝ → ℝ) = fun x => x⁻¹ := by
      funext x
      exact Ring.inverse_eq_inv x
    rw [this]
    exact continuousAt_inv₀ hdet
  have hcont : ContinuousAt (fun B : Matrix V V ℝ => B⁻¹) (1 - Astar) :=
    continuousAt_matrix_inv (1 - Astar) hinv
  exact hcont.tendsto.comp (tendsto_const_nhds.sub hA)

/-- **The Neumann solve is continuous in the matrix, along any filter.** With entrywise summable
powers at the limit and eventually along the filter, the solution of `y = d + A·y` converges. -/
theorem tendsto_neumannSolve {V : Type*} [Fintype V] [DecidableEq V] {ι : Type*}
    {l : Filter ι} {A : ι → Matrix V V ℝ} {Astar : Matrix V V ℝ} (d : V → ℝ)
    (hsum : ∀ (i j : V), Summable fun k ↦ (Astar ^ k) i j)
    (hsumi : ∀ᶠ (n : ι) in l, ∀ (i j : V), Summable fun k ↦ (A n ^ k) i j)
    (hA : Filter.Tendsto A l (nhds Astar)) : Filter.Tendsto (fun n ↦ (A n).neumannSolve d) l (nhds
    (Astar.neumannSolve d)) := by
  have hres := tendsto_inv_one_sub (Matrix.isUnit_one_sub_of_summable_pow_entry hsum) hA
  have hc : Continuous fun B : Matrix V V ℝ => B *ᵥ d :=
    continuous_id.matrix_mulVec continuous_const
  rw [← Matrix.inv_one_sub_mulVec_eq_neumannSolve hsum d]
  refine ((hc.tendsto _).comp hres).congr' ?_
  filter_upwards [hsumi] with n hn
  exact Matrix.inv_one_sub_mulVec_eq_neumannSolve hn d

/-- **A checked vector exists eventually.** If `A i` tends to a nonnegative matrix of spectral
radius below one, a single strictly positive `z` and `0 ≤ ϑ < 1` satisfy `A i z ≤ ϑ z` for all
indices eventually. -/
theorem exists_eventually_mulVec_le {V : Type*} [Fintype V] [DecidableEq V] {ι : Type*}
    {l : Filter ι} {A : ι → Matrix V V ℝ} {Astar : Matrix V V ℝ}
    (hnn : ∀ (i j : V), (0 : ℝ) ≤ Astar i j)
    (hρ : spectralRadius ℂ (Astar.map Complex.ofReal) < (1 : ENNReal))
    (hA : Filter.Tendsto A l (nhds Astar)) : ∃ z ϑ, (∀ (R : V), (0 : ℝ) < z R) ∧ (0 : ℝ) ≤ ϑ ∧ ϑ <
    (1 : ℝ) ∧ ∀ᶠ (i : ι) in l, ∀ (R : V), (A i).mulVec z R ≤ ϑ * z R := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨0, 0, fun R => isEmptyElim R, le_rfl, zero_lt_one,
      Eventually.of_forall fun _ R => isEmptyElim R⟩
  have hρ' : spectralRadius ℂ (Astar.map Complex.ofReal) < ENNReal.ofReal 1 := by
    rwa [ENNReal.ofReal_one]
  obtain ⟨u, hu1, hu⟩ := Matrix.exists_one_le_mulVec_eq hnn one_pos hρ'
  set c : ℝ := ∑ R, u R with hc
  have hu0 : ∀ R, 0 < u R := fun R => lt_of_lt_of_le one_pos (hu1 R)
  have huc : ∀ R, u R ≤ c := fun R =>
    Finset.single_le_sum (fun S _ => (hu0 S).le) (Finset.mem_univ R)
  have hc1 : 1 ≤ c := le_trans (hu1 (Classical.arbitrary V)) (huc _)
  have hc0 : 0 < c := lt_of_lt_of_le one_pos hc1
  refine ⟨u, 1 - 1 / (2 * c), hu0, ?_, ?_, ?_⟩
  · rw [sub_nonneg, div_le_one (by positivity)]
    linarith
  · have : 0 < 1 / (2 * c) := by positivity
    linarith
  · rw [eventually_all]
    intro R
    have hlim : Tendsto (fun i => (A i *ᵥ u) R) l (𝓝 ((Astar *ᵥ u) R)) := by
      have hc' : Continuous fun B : Matrix V V ℝ => (B *ᵥ u) R :=
        (continuous_apply R).comp (continuous_id.matrix_mulVec continuous_const)
      exact (hc'.tendsto _).comp hA
    have hlt : (Astar *ᵥ u) R < (1 - 1 / (2 * c)) * u R := by
      rw [hu R, one_mul]
      have h1 : u R / (2 * c) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith [huc R]
      have : (1 - 1 / (2 * c)) * u R = u R - u R / (2 * c) := by ring
      rw [this]
      linarith
    filter_upwards [hlim.eventually (gt_mem_nhds hlt)] with i hi
    exact hi.le

/-- **A solve and its transpose solve pair to the same number.** If `y` solves
the affine system `y = d + M · y` and `v` solves the transposed system seeded at
`s`, then the `v`-weighted total of the sources `d` is the value of `y` at `s`.

This is the duality of the two solves: one matrix, two solves, one number. -/
theorem sum_mul_eq_of_affine_of_affine_transpose {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} {d y v : V → ℝ} {s : V} (hy : ∀ (R : V), y R = d R + ∑ S, M R S * y S)
    (hv : ∀ (R : V), v R = (if R = s then (1 : ℝ) else (0 : ℝ)) + ∑ T, M T R * v T) : ∑ R, v R * d R
    = y s := by
  have hcross : ∑ R, ∑ T, M T R * v T * y R = ∑ R, ∑ S, v R * (M R S * y S) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun R _ => Finset.sum_congr rfl fun T _ => by ring
  have hvy : ∑ R, v R * y R = y s + ∑ R, ∑ T, M T R * v T * y R := by
    calc ∑ R, v R * y R
        = ∑ R, ((if R = s then (1 : ℝ) else 0) + ∑ T, M T R * v T) * y R :=
          Finset.sum_congr rfl fun R _ => by rw [← hv R]
      _ = ∑ R, (if R = s then (1 : ℝ) else 0) * y R
            + ∑ R, ∑ T, M T R * v T * y R := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun R _ => by rw [add_mul, Finset.sum_mul]
      _ = y s + ∑ R, ∑ T, M T R * v T * y R := by
          congr 1
          simp
  calc ∑ R, v R * d R
      = ∑ R, (v R * y R - ∑ S, v R * (M R S * y S)) := by
        refine Finset.sum_congr rfl fun R _ => ?_
        rw [hy R, mul_add, Finset.mul_sum]
        ring
    _ = ∑ R, v R * y R - ∑ R, ∑ S, v R * (M R S * y S) := by
        rw [Finset.sum_sub_distrib]
    _ = y s := by rw [hvy, hcross]; ring

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **A checked vector gives summable powers**: a nonnegative matrix moving a strictly positive
vector by at most a factor `ϑ ∈ [0, 1)` has entrywise summable powers. -/
theorem summable_pow_of_mulVec_le {A : Matrix V V ℝ} {z : V → ℝ} {ϑ : ℝ}
    (hnn : ∀ i j, 0 ≤ A i j) (hz : ∀ R, 0 < z R) (hϑ0 : 0 ≤ ϑ) (hϑ : ϑ < 1)
    (h : ∀ R, (A *ᵥ z) R ≤ ϑ * z R) : ∀ i j, Summable fun k => (A ^ k) i j := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact fun i => isEmptyElim i
  refine Matrix.summable_pow_apply_of_spectralRadius_lt_one ?_
  refine lt_of_le_of_lt (Matrix.spectralRadius_le_of_mulVec_le hnn hz hϑ0 h) ?_
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 hϑ

/-- Where `1 − M` is invertible, `v = (1 − M)⁻¹·b` solves `v = b + M·v`. -/
theorem inv_one_sub_mulVec_eq_add {M : Matrix V V ℝ}
    (hdet : IsUnit (1 - M).det) (b : V → ℝ) :
    (1 - M)⁻¹ *ᵥ b = b + M *ᵥ ((1 - M)⁻¹ *ᵥ b) := by
  have h : (1 - M) *ᵥ ((1 - M)⁻¹ *ᵥ b) = b := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h
  exact eq_add_of_sub_eq h

open scoped ENNReal NNReal in
/-- **The Neumann series of a matrix sums to the inverse of `1 − A`**, as a `HasSum` in the
entrywise topology of matrices, whenever the powers are entrywise summable. -/
theorem hasSum_pow_inv_one_sub {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (h : ∀ (i j : V), Summable fun k ↦ (A ^ k) i j) : HasSum (fun k ↦ A ^ k) ((1 : Matrix V V ℝ) -
    A)⁻¹ := by
  refine Pi.hasSum.mpr fun i => Pi.hasSum.mpr fun j => ?_
  rw [Matrix.inv_one_sub_apply h i j]
  exact (h i j).hasSum

end Matrix
