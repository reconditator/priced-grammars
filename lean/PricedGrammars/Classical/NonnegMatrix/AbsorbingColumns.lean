/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
import PricedGrammars.Classical.NonnegMatrix.Basic
import PricedGrammars.Classical.NonnegMatrix.SpectralRadius

/-!
# Absorbing columns do not move the spectral radius

A nonnegative matrix whose rows indexed by a set `T` of absorbing (sink) indices vanish is
block-triangular over the split of the indices into `T` and its complement. This file shows
that zeroing the `T`-*columns* as well does not move the spectral radius: for a nonnegative
real square matrix `A` and an arbitrary set `T` of indices whose **rows** vanish,

    ρ(A) = ρ(A with the `T`-columns zeroed).

The `≥` half is entrywise monotonicity; the `≤` half is a Collatz–Wielandt test vector built
from a Neumann solve of the column-zeroed matrix.

## Main definitions

* `Matrix.zeroCols`: the column-zeroing operation.

## Main results

* `zeroCols_apply`, `zeroCols_nonneg`, `zeroCols_le` — the elementary lemmas of the
  column-zeroing operation.
* `spectralRadius_zeroCols_le` — zeroing columns of a nonnegative matrix does not increase the
  radius.
* `spectralRadius_le_of_zeroCols_lt` — if the `T`-rows of a nonnegative `A` vanish and `r > 0`
  lies strictly above `ρ(zeroCols A T)`, then `ρ(A) ≤ r`.
* `spectralRadius_zeroCols` — **the identity `ρ(zeroCols A T) = ρ(A)`**, for `A` entrywise
  nonnegative, every row indexed by `T` zero, and `V` nonempty.

## Modeling decisions

* Matrices are real, `Matrix V V ℝ` over a finite nonempty index type; the spectral radius is
  that of the complexified matrix `A.map Complex.ofReal` in the normed algebra over `ℂ`, valued
  in `ℝ≥0∞`.
* `T` is an arbitrary `Finset` of indices.

## Scope

* Only the spectral radius is compared; the spectra themselves and eigenvectors are not.
* Nonnegativity of `A` and vanishing of the `T`-rows are hypotheses of the identity; without the
  row condition the identity is not claimed.

## Implementation notes

No Perron–Frobenius theorem, eigenvector, determinant or block reindexing is used; the proof
rests on entrywise monotonicity of the radius, the Collatz–Wielandt upper bound and the Neumann
series.

## References

* E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer, 1981, ch. 1.

## Tags

spectral radius, nonnegative matrix, Collatz–Wielandt, sink, block triangular
-/

@[expose] public section

open scoped BigOperators Topology Matrix.Norms.Operator ENNReal NNReal

open Matrix Filter

namespace Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `zeroCols A T` is `A` with every column indexed by `T` set to zero. -/
noncomputable def zeroCols (A : Matrix V V ℝ) (T : Finset V) : Matrix V V ℝ :=
  Matrix.of fun i j => if j ∈ T then 0 else A i j

omit [Fintype V] in
/-- `zeroCols A T` unfolded entrywise. -/
@[simp] lemma zeroCols_apply (A : Matrix V V ℝ) (T : Finset V) (i j : V) :
    zeroCols A T i j = if j ∈ T then 0 else A i j := rfl

omit [Fintype V] in
/-- Zeroing columns preserves entrywise nonnegativity. -/
lemma zeroCols_nonneg {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) (T : Finset V)
    (i j : V) : 0 ≤ zeroCols A T i j := by
  rw [zeroCols_apply]
  split_ifs
  · exact le_rfl
  · exact hA i j

omit [Fintype V] in
/-- Zeroing columns can only decrease entries, for a nonnegative matrix. -/
lemma zeroCols_le {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) (T : Finset V)
    (i j : V) : zeroCols A T i j ≤ A i j := by
  rw [zeroCols_apply]
  split_ifs
  · exact hA i j
  · exact le_rfl

/-- **The easy half.** Zeroing columns of an entrywise nonnegative matrix can only decrease the
radius. -/
theorem spectralRadius_zeroCols_le [Nonempty V] {A : Matrix V V ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (T : Finset V) :
    spectralRadius ℂ ((zeroCols A T).map Complex.ofReal)
      ≤ spectralRadius ℂ (A.map Complex.ofReal) :=
  spectralRadius_le_of_entrywise_le (zeroCols_nonneg hA T) (zeroCols_le hA T)

/-- **The Collatz–Wielandt witness.** For a nonnegative `A` whose rows indexed by `T` vanish,
if `r` is a positive real strictly above `ρ(zeroCols A T)`, then `ρ(A) ≤ r`. -/
theorem spectralRadius_le_of_zeroCols_lt [Nonempty V] {A : Matrix V V ℝ}
    {T : Finset V} {r : ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hTrow : ∀ i ∈ T, ∀ j, A i j = 0) (hr : 0 < r)
    (hlt : spectralRadius ℂ ((zeroCols A T).map Complex.ofReal)
      < ENNReal.ofReal r) :
    spectralRadius ℂ (A.map Complex.ofReal) ≤ ENNReal.ofReal r := by
  classical
  set A' : Matrix V V ℝ := zeroCols A T with hA'def
  have hA'0 : ∀ i j, 0 ≤ A' i j := zeroCols_nonneg hA T
  -- the rescaled matrix `A'/r` is subcritical
  have hrinv : (0 : ℝ) ≤ r⁻¹ := (inv_pos.mpr hr).le
  have hscale0 : ∀ i j, 0 ≤ (r⁻¹ • A') i j := fun i j => by
    rw [Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg hrinv (hA'0 i j)
  have hbound := spectralRadius_le_mul_of_entrywise_le (c := r⁻¹)
    hscale0 hA'0 (fun i j => by rw [Matrix.smul_apply, smul_eq_mul])
  have hprod : ENNReal.ofReal r⁻¹ * ENNReal.ofReal r = 1 := by
    rw [← ENNReal.ofReal_mul hrinv, inv_mul_cancel₀ hr.ne', ENNReal.ofReal_one]
  have hne0 : ENNReal.ofReal r⁻¹ ≠ 0 := by
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact inv_pos.mpr hr
  have hlt1 : spectralRadius ℂ ((r⁻¹ • A').map Complex.ofReal) < 1 := by
    refine lt_of_le_of_lt hbound ?_
    have hstep : spectralRadius ℂ (A'.map Complex.ofReal) * ENNReal.ofReal r⁻¹
        < ENNReal.ofReal r * ENNReal.ofReal r⁻¹ :=
      ENNReal.mul_lt_mul_left hne0 ENNReal.ofReal_ne_top hlt
    rw [← ENNReal.ofReal_mul hr.le, mul_inv_cancel₀ hr.ne',
      ENNReal.ofReal_one] at hstep
    rw [mul_comm]
    exact hstep
  have hsum := Matrix.summable_pow_apply_of_spectralRadius_lt_one hlt1
  -- the Neumann solve of `A'/r` against `𝟙`
  set u : V → ℝ := neumannSolve (r⁻¹ • A') (fun _ => 1) with hudef
  have hu0 : ∀ i, 0 ≤ u i := by
    intro i
    rw [hudef, neumannSolve]
    exact tsum_nonneg fun k =>
      Matrix.mulVec_nonneg (Matrix.pow_apply_nonneg hscale0 k) (fun _ => zero_le_one) i
  have hueq : u = (fun _ => (1 : ℝ)) + (r⁻¹ • A') *ᵥ u :=
    neumannSolve_eq hsum (fun _ => 1)
  have hu1 : ∀ i, 1 ≤ u i := by
    intro i
    have h := congrFun hueq i
    simp only [Pi.add_apply] at h
    have := Matrix.mulVec_nonneg hscale0 hu0 i
    linarith
  have hAu : ∀ i, (A' *ᵥ u) i = r * (u i - 1) := by
    intro i
    have h := congrFun hueq i
    simp only [Pi.add_apply] at h
    have hs : ((r⁻¹ • A') *ᵥ u) i = r⁻¹ * (A' *ᵥ u) i := by
      simp only [Matrix.mulVec_apply_eq_sum, Matrix.smul_apply, smul_eq_mul,
        Finset.mul_sum, mul_assoc]
    rw [hs] at h
    field_simp at h ⊢
    linarith
  -- a crude cap on the mass sitting in the `T`-columns
  set κ : ℝ := ∑ a, ∑ b, A a b with hκdef
  have hκ0 : 0 ≤ κ :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hA a b
  have hκcap : ∀ i, ∑ j ∈ T, A i j ≤ κ := by
    intro i
    calc ∑ j ∈ T, A i j ≤ ∑ j, A i j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
            (fun j _ _ => hA i j)
      _ ≤ κ :=
          Finset.single_le_sum (f := fun a => ∑ b, A a b)
            (fun a _ => Finset.sum_nonneg fun b _ => hA a b) (Finset.mem_univ i)
  set σ : ℝ := r / (κ + 1) with hσdef
  have hσ0 : 0 < σ := by
    rw [hσdef]
    exact div_pos hr (by linarith)
  have hσκ : σ * κ ≤ r := by
    rw [hσdef, div_mul_eq_mul_div, div_le_iff₀ (by linarith : (0:ℝ) < κ + 1)]
    nlinarith
  -- the test vector
  set v : V → ℝ := fun i => if i ∈ T then σ else u i with hvdef
  have hv0 : ∀ i, 0 < v i := by
    intro i
    rw [hvdef]
    by_cases h : i ∈ T
    · simp only [if_pos h]; exact hσ0
    · simp only [if_neg h]; linarith [hu1 i]
  have hcert : ∀ i, (A *ᵥ v) i ≤ r * v i := by
    intro i
    by_cases hi : i ∈ T
    · have hzero : (A *ᵥ v) i = 0 := by
        rw [Matrix.mulVec_apply_eq_sum]
        exact Finset.sum_eq_zero fun j _ => by rw [hTrow i hi j, zero_mul]
      rw [hzero, hvdef]
      simp only [if_pos hi]
      positivity
    · have hsplit : (A *ᵥ v) i
          = (∑ j ∈ Tᶜ, A i j * v j) + (∑ j ∈ T, A i j * v j) := by
        rw [Matrix.mulVec_apply_eq_sum, ← Finset.sum_add_sum_compl T
          (fun j => A i j * v j)]
        ring
      have hout : ∑ j ∈ Tᶜ, A i j * v j = (A' *ᵥ u) i := by
        rw [Matrix.mulVec_apply_eq_sum]
        rw [← Finset.sum_add_sum_compl T (fun j => A' i j * u j)]
        have hTzero : ∑ j ∈ T, A' i j * u j = 0 :=
          Finset.sum_eq_zero fun j hj => by
            rw [hA'def, zeroCols_apply, if_pos hj, zero_mul]
        rw [hTzero, zero_add]
        exact Finset.sum_congr rfl fun j hj => by
          rw [hA'def, zeroCols_apply, if_neg (Finset.mem_compl.mp hj)]
          congr 1
          rw [hvdef]
          simp only [if_neg (Finset.mem_compl.mp hj)]
      have hin : ∑ j ∈ T, A i j * v j ≤ r := by
        have hval : ∑ j ∈ T, A i j * v j = σ * ∑ j ∈ T, A i j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j hj => by
            rw [hvdef]
            simp only [if_pos hj]
            ring
        rw [hval]
        calc σ * ∑ j ∈ T, A i j ≤ σ * κ :=
              mul_le_mul_of_nonneg_left (hκcap i) hσ0.le
          _ ≤ r := hσκ
      have hvi : v i = u i := by
        rw [hvdef]; simp only [if_neg hi]
      rw [hsplit, hout, hAu i, hvi]
      linarith
  exact spectralRadius_le_of_mulVec_le hA hv0 hr.le hcert

/-- **Absorbing columns do not move the spectral radius.** If every row
indexed by `T` vanishes, then zeroing the `T`-columns as well leaves the
spectral radius unchanged (for `A` entrywise nonnegative and `V` nonempty): the radius does
not see the columns of the absorbing indices. -/
theorem spectralRadius_zeroCols [Nonempty V] {A : Matrix V V ℝ} {T : Finset V}
    (hA : ∀ i j, 0 ≤ A i j) (hTrow : ∀ i ∈ T, ∀ j, A i j = 0) :
    spectralRadius ℂ ((zeroCols A T).map Complex.ofReal)
      = spectralRadius ℂ (A.map Complex.ofReal) := by
  refine le_antisymm (spectralRadius_zeroCols_le hA T) ?_
  by_contra hcon
  obtain ⟨r, hr1, hr2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (not_le.mp hcon)
  have hrpos : (0 : ℝ) < (r : ℝ) := by
    rcases eq_or_lt_of_le r.coe_nonneg with h | h
    · exfalso
      have hr0 : r = 0 := by exact_mod_cast h.symm
      rw [hr0] at hr1
      simp at hr1
    · exact h
  have hofReal : ENNReal.ofReal ((r : ℝ)) = (r : ℝ≥0∞) := by
    simp [ENNReal.ofReal_coe_nnreal]
  have := spectralRadius_le_of_zeroCols_lt hA hTrow hrpos (by rw [hofReal]; exact hr1)
  rw [hofReal] at this
  exact absurd (lt_of_le_of_lt this hr2) (lt_irrefl _)

end Matrix
