/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import PricedGrammars.Classical.NonnegMatrix.Reachability
import PricedGrammars.Classical.NonnegMatrix.Basic
import PricedGrammars.Classical.NonnegMatrix.SpectralRadius

/-!
# The block-triangular split of the spectral radius

A forward-closed set of coordinates cuts a nonnegative matrix into two principal
blocks with no edge from the closed set to its complement. This file proves that
the spectral radius of the whole is the larger of the two blocks' radii,

    `ρ(A) = max (ρ(A on S)) (ρ(A on Sᶜ))`,   `S` forward closed.

Forward closure is exactly block-triangularity in the language of the digraph:
no edge leaves `S`, so in the split ordering `A` is `[[A_S, 0], [A_{ᶜS}, A_ᶜ]]`,
and the off-diagonal block cannot lift either radius. Two facts on nilpotent matrices close
the file: a matrix strictly triangular for a rank on the indices is nilpotent, and then
`det(1 − A) = 1`.

## Main results

The spectral-radius results are for an entrywise-nonnegative real matrix `A` on a nonempty finite
index type.

* `Matrix.exists_one_le_mulVec_eq` — the slack certificate: for `r > 0` with `ρ(A) < r`, there is a
  vector `u ≥ 𝟙`, built as the Neumann solve of `A/r`, with the identity `A·u = r·(u − 𝟙)`.
* `Matrix.spectralRadius_blockOn_le` — the `≥` half: `ρ(A on S) ≤ ρ(A)` for every set `S`.
* `Matrix.spectralRadius_le_of_forwardClosed` — the `≤` half: for `S` forward closed and
  `r > 0` strictly above both blocks' radii, `ρ(A) ≤ r`.
* `Matrix.spectralRadius_eq_max_of_forwardClosed` — **the identity**, for `S` forward closed.
* `Matrix.isNilpotent_of_ne_zero_rank_lt` — over a commutative ring, a matrix whose nonzero
  entries `A i j` all have `d j < d i` for a rank `d : V → ℕ` is nilpotent.
* `Matrix.det_one_sub_of_isNilpotent` — `det(1 − A) = 1` for a nilpotent real matrix `A`.

## Modeling decisions

* A block is the zero-padded principal block `blockOn A S`, a matrix on the full index type
  that agrees with `A` on `S × S` and vanishes elsewhere; no subtype-indexed submatrix is used
  in this file.
* `ForwardClosed A S` is the digraph condition "no positive entry leads out of `S`"; in the
  ordering `S` then `Sᶜ` it makes `A` block-triangular.
* `ρ` is the complex spectral radius of the entrywise complexification, valued in `ℝ≥0∞`; the
  real bounds `r` enter through `ENNReal.ofReal`.
* The `≤` half is proved without Perron–Frobenius theory, block reindexing or determinants: its
  test vector is assembled from two slack certificates, the closed block's scaled down.

## Scope

* Only a single two-block split along one forward-closed set is treated; the radius as the supremum
  over irreducible blocks is `Matrix.spectralRadius_eq_iSup_blockOn`, in
  `PricedGrammars.Classical.NonnegMatrix.BlockClass`.
* The slack certificate needs `ρ(A) < r` strictly; at `r = ρ(A)` no such vector is claimed.
* Nonnegativity of `A` and `[Nonempty n]` are hypotheses of every spectral-radius result; the two
  nilpotency facts assume neither.

## References

E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer (1981),
§1.2 (normal form of a reducible matrix).

## Tags

nonnegative matrix, spectral radius, block triangular, forward closed

-/

@[expose] public section

open scoped BigOperators Topology Matrix.Norms.Operator ENNReal NNReal

open Matrix Filter

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ## The Neumann slack certificate -/

/-- **The slack certificate.** For a nonnegative matrix `A` and any `r` strictly above `ρ(A)`, there
is a vector `u ≥ 𝟙`, built as the Neumann solve of `A/r` against the all-ones vector, with
`A·u = r·(u − 𝟙)` — the exact identity, not an inequality, so the certificate carries a full unit of
slack at every coordinate once multiplied through by `r`. -/
theorem exists_one_le_mulVec_eq [Nonempty n] {A : Matrix n n ℝ} {r : ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hr : 0 < r)
    (hlt : spectralRadius ℂ (A.map Complex.ofReal) < ENNReal.ofReal r) :
    ∃ u : n → ℝ, (∀ i, 1 ≤ u i) ∧ ∀ i, (A *ᵥ u) i = r * (u i - 1) := by
  have hrinv : (0 : ℝ) ≤ r⁻¹ := (inv_pos.mpr hr).le
  have hscale0 : ∀ i j, 0 ≤ (r⁻¹ • A) i j := fun i j => by
    rw [Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg hrinv (hA i j)
  have hlt1 : spectralRadius ℂ ((r⁻¹ • A).map Complex.ofReal) < 1 := by
    rw [spectralRadius_smul hA (inv_pos.mpr hr), mul_comm]
    calc spectralRadius ℂ (A.map Complex.ofReal) * ENNReal.ofReal r⁻¹
        < ENNReal.ofReal r * ENNReal.ofReal r⁻¹ :=
          ENNReal.mul_lt_mul_left (by simpa using inv_pos.mpr hr) ENNReal.ofReal_ne_top hlt
      _ = 1 := by
          rw [← ENNReal.ofReal_mul hr.le, mul_inv_cancel₀ hr.ne', ENNReal.ofReal_one]
  have hsum := summable_pow_apply_of_spectralRadius_lt_one hlt1
  refine ⟨neumannSolve (r⁻¹ • A) (fun _ => 1), ?_, ?_⟩
  · intro i
    have hu0 : ∀ j, 0 ≤ neumannSolve (r⁻¹ • A) (fun _ => 1) j := fun j =>
      neumannSolve_nonneg hscale0 (fun _ => zero_le_one) j
    have h := congrFun (neumannSolve_eq hsum (fun _ => 1)) i
    simp only [Pi.add_apply] at h
    have := mulVec_nonneg hscale0 hu0 i
    linarith
  · intro i
    have h := congrFun (neumannSolve_eq hsum (fun _ => 1)) i
    simp only [Pi.add_apply] at h
    have hs : ((r⁻¹ • A) *ᵥ neumannSolve (r⁻¹ • A) (fun _ => 1)) i
        = r⁻¹ * (A *ᵥ neumannSolve (r⁻¹ • A) (fun _ => 1)) i := by
      simp only [Matrix.mulVec_apply_eq_sum, Matrix.smul_apply, smul_eq_mul,
        Finset.mul_sum, mul_assoc]
    rw [hs] at h
    field_simp at h ⊢
    linarith

/-! ## The split -/

/-- For a matrix with nonnegative entries, the principal block on any set of coordinates has
spectral radius at most that of the whole matrix, by entrywise monotonicity — the `≥` half of the
split. -/
theorem spectralRadius_blockOn_le [Nonempty n] {A : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (S : Set n) :
    spectralRadius ℂ ((blockOn A S).map Complex.ofReal)
      ≤ spectralRadius ℂ (A.map Complex.ofReal) :=
  spectralRadius_le_of_entrywise_le (blockOn_nonneg hA S) (blockOn_le hA S)

/-- **The `≤` half.** For a matrix `A` with nonnegative entries and `S` forward closed, any real `r`
strictly above both blocks' radii dominates `ρ(A)`, by a Collatz–Wielandt test vector glued from the
two blocks' slack certificates. -/
theorem spectralRadius_le_of_forwardClosed [Nonempty n] {A : Matrix n n ℝ} {S : Set n}
    {r : ℝ} (hA : ∀ i j, 0 ≤ A i j) (hS : ForwardClosed A S) (hr : 0 < r)
    (hlS : spectralRadius ℂ ((blockOn A S).map Complex.ofReal) < ENNReal.ofReal r)
    (hlT : spectralRadius ℂ ((blockOn A Sᶜ).map Complex.ofReal) < ENNReal.ofReal r) :
    spectralRadius ℂ (A.map Complex.ofReal) ≤ ENNReal.ofReal r := by
  classical
  obtain ⟨u, hu1, hueq⟩ := exists_one_le_mulVec_eq (blockOn_nonneg hA S) hr hlS
  obtain ⟨w, hw1, hweq⟩ := exists_one_le_mulVec_eq (blockOn_nonneg hA Sᶜ) hr hlT
  have hu0 : ∀ i, 0 ≤ u i := fun i => le_trans zero_le_one (hu1 i)
  -- a crude cap on the mass any row of `A` can send into the scaled certificate
  set κ : ℝ := ∑ a, ∑ b, A a b * u b with hκdef
  have hκcap : ∀ i, ∑ b, A i b * u b ≤ κ :=
    fun i => Finset.single_le_sum (f := fun a => ∑ b, A a b * u b)
      (fun a _ => Finset.sum_nonneg fun b _ => mul_nonneg (hA a b) (hu0 b)) (Finset.mem_univ i)
  have hκ0 : 0 ≤ κ :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => mul_nonneg (hA a b) (hu0 b)
  set ε : ℝ := r / (κ + 1) with hεdef
  have hε0 : 0 < ε := div_pos hr (by linarith)
  have hεκ : ε * κ ≤ r := by
    rw [hεdef, div_mul_eq_mul_div, div_le_iff₀ (by linarith : (0:ℝ) < κ + 1)]
    nlinarith
  set v : n → ℝ := fun i => if i ∈ S then ε * u i else w i with hvdef
  have hv0 : ∀ i, 0 < v i := by
    intro i
    rw [hvdef]
    by_cases hi : i ∈ S
    · simp only [if_pos hi]
      exact mul_pos hε0 (lt_of_lt_of_le zero_lt_one (hu1 i))
    · simp only [if_neg hi]
      linarith [hw1 i]
  refine spectralRadius_le_of_mulVec_le hA hv0 hr.le fun i => ?_
  by_cases hi : i ∈ S
  · -- the row stays inside `S`, so it is the closed block's row
    have hrow : ∀ j, A i j * v j = ε * (blockOn A S i j * u j) := fun j => by
      by_cases hj : j ∈ S
      · simp only [hvdef, if_pos hj]
        rw [blockOn_of_mem hi hj]
        ring
      · have hzero : A i j = 0 :=
          le_antisymm (not_lt.mp fun h => hj (hS i hi j h)) (hA i j)
        simp only [hvdef, if_neg hj]
        rw [hzero, blockOn_of_notMem_right hj, zero_mul, zero_mul, mul_zero]
    have hfull : (A *ᵥ v) i = ε * (blockOn A S *ᵥ u) i := by
      rw [Matrix.mulVec_apply_eq_sum, Matrix.mulVec_apply_eq_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => hrow j
    have hvi : v i = ε * u i := by simp only [hvdef, if_pos hi]
    rw [hfull, hueq i, hvi]
    nlinarith [mul_pos hε0 hr]
  · -- the row splits into the complementary block plus a leak out of `S`
    have hsplit : (A *ᵥ v) i
        = ε * ∑ j, A i j * (if j ∈ S then u j else 0)
          + ∑ j, blockOn A Sᶜ i j * w j := by
      rw [Matrix.mulVec_apply_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ S
      · rw [blockOn_of_notMem_right (show j ∉ Sᶜ by simpa using hj)]
        simp only [hvdef, if_pos hj]
        ring
      · rw [blockOn_of_mem (show i ∈ Sᶜ from hi) (show j ∈ Sᶜ from hj)]
        simp only [hvdef, if_neg hj]
        ring
    have hleak : ∑ j, A i j * (if j ∈ S then u j else 0) ≤ κ := by
      refine le_trans (Finset.sum_le_sum fun j _ => ?_) (hκcap i)
      by_cases hj : j ∈ S
      · exact le_of_eq (by rw [if_pos hj])
      · rw [if_neg hj, mul_zero]
        exact mul_nonneg (hA i j) (hu0 j)
    have hleak' : ε * ∑ j, A i j * (if j ∈ S then u j else 0) ≤ r :=
      le_trans (mul_le_mul_of_nonneg_left hleak hε0.le) hεκ
    have hcompl : ∑ j, blockOn A Sᶜ i j * w j = r * (w i - 1) := by
      rw [← Matrix.mulVec_apply_eq_sum]; exact hweq i
    rw [hsplit, hcompl, hvdef]
    simp only [if_neg hi]
    linarith

/-- **The block-triangular split.** For a matrix with nonnegative entries and a
forward-closed set of coordinates, the spectral radius of the whole is the
larger of the two principal blocks' radii. -/
theorem spectralRadius_eq_max_of_forwardClosed [Nonempty n] {A : Matrix n n ℝ} {S : Set n}
    (hA : ∀ i j, 0 ≤ A i j) (hS : ForwardClosed A S) :
    spectralRadius ℂ (A.map Complex.ofReal)
      = max (spectralRadius ℂ ((blockOn A S).map Complex.ofReal))
          (spectralRadius ℂ ((blockOn A Sᶜ).map Complex.ofReal)) := by
  refine le_antisymm ?_ (max_le (spectralRadius_blockOn_le hA S)
    (spectralRadius_blockOn_le hA Sᶜ))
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
  have hle := spectralRadius_le_of_forwardClosed hA hS hrpos
    (by rw [hofReal]; exact lt_of_le_of_lt (le_max_left _ _) hr1)
    (by rw [hofReal]; exact lt_of_le_of_lt (le_max_right _ _) hr1)
  rw [hofReal] at hle
  exact absurd (lt_of_le_of_lt hle hr2) (lt_irrefl _)

/-- A matrix whose nonzero entries strictly lower a rank `d : V → ℕ` is nilpotent. -/
theorem isNilpotent_of_ne_zero_rank_lt {V : Type*} [Fintype V] [DecidableEq V] {α : Type*}
    [CommRing α] {A : Matrix V V α} (d : V → ℕ) (h : ∀ (i j : V), A i j ≠ (0 : α) → d j < d i) :
    IsNilpotent A := by
  have key : ∀ k i j, (A ^ k) i j ≠ 0 → d j + k ≤ d i := by
    intro k
    induction k with
    | zero =>
      intro i j hij
      by_cases hij' : i = j
      · subst hij'; simp
      · simp [hij'] at hij
    | succ k ih =>
      intro i j hij
      rw [pow_succ', mul_apply] at hij
      obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
      have h1 := h i l (left_ne_zero_of_mul hl)
      have h2 := ih l j (right_ne_zero_of_mul hl)
      omega
  refine ⟨Finset.univ.sup d + 1, ?_⟩
  ext i j
  by_contra hne
  have := key _ i j hne
  have := Finset.le_sup (f := d) (Finset.mem_univ i)
  rw [zero_apply] at *
  omega

/-- `det(I − A) = 1` for a nilpotent real matrix `A`. -/
theorem det_one_sub_of_isNilpotent {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (h : IsNilpotent A) : ((1 : Matrix V V ℝ) - A).det = (1 : ℝ) := by
  have hc : A.charpoly = Polynomial.X ^ Fintype.card V :=
    (sub_eq_zero.1 (isNilpotent_charpoly_sub_pow_of_isNilpotent h).eq_zero)
  have := A.eval_charpoly 1
  rw [hc, Polynomial.eval_pow, Polynomial.eval_X, one_pow, scalar_apply, diagonal_one] at this
  exact this.symm

end Matrix
