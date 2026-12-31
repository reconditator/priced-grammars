/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import PricedGrammars.Classical.NonnegMatrix.Reachability
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.RingTheory.SimpleRing.Principal
import PricedGrammars.Classical.NonnegMatrix.Basic

/-!
# The spectral radius of an entrywise-nonnegative matrix

Comparison theorems for the spectral radius of a square real matrix, mostly with
nonnegative entries: entrywise monotonicity, diagonal-similarity invariance, the
two Collatz–Wielandt bounds, the diagonal lower bound, and the characterization
of `ρ(A) < 1` by the convergence of the Neumann series and by the existence of a
nonnegative affine certificate; and the bound `ρ(A) ≤ ρ(B)^a·ρ(C)^b` for an
entrywise weighted geometric mean `A ≤ B^a·C^b`, `a + b = 1`.

No Perron–Frobenius theory is used: where Perron theory would produce an eigenvector, the
statements here take the test vector as a hypothesis. (Perron–Frobenius itself is
`PricedGrammars.Classical.NonnegMatrix.Perron`, which imports this file.) Two complex
matrices whose characteristic polynomials share their nonzero roots have one spectral radius, and a
block of a real matrix has the nonzero characteristic roots of its principal submatrix.

## Main definitions

* `Matrix.diagConj A d` — the diagonal rescaling `A[i,j]·d(j)/d(i)`, i.e.
  `diag(d)⁻¹·A·diag(d)`.

## Main results

* `Matrix.spectralRadius_le_of_entrywise_le` — **entrywise monotonicity**: `0 ≤ A ≤ B`
  entrywise gives `ρ(A) ≤ ρ(B)`; `Matrix.spectralRadius_le_mul_of_entrywise_le` is the form
  `A ≤ c·B`.
* `Matrix.spectralRadius_smul` — homogeneity under a positive scalar, for a nonnegative matrix.
* `Matrix.spectralRadius_diagConj` — **diagonal-similarity invariance** under a strictly
  positive rescaling vector (no sign condition on `A`).
* `Matrix.spectralRadius_le_of_mulVec_le` — **Collatz–Wielandt, upper bound**: for `A ≥ 0`, a
  strictly positive `v` with `A·v ≤ c·v`, `c ≥ 0`, certifies `ρ(A) ≤ c`.
* `Matrix.le_spectralRadius_of_le_mulVec` — **Collatz–Wielandt, lower bound**, for `A ≥ 0`, with a
  strictly positive test vector and `c ≥ 0`; `Matrix.le_spectralRadius_of_le_rowSum` is its
  constant-vector reading.
* `Matrix.le_spectralRadius_of_le_vecMul` — the lower bound **tolerant of zero coordinates**:
  for `A ≥ 0`, a nonnegative left test vector positive at one coordinate suffices.
* `Matrix.le_spectralRadius_apply_diag` — `A i i ≤ ρ(A)` for `A ≥ 0`.
* `Matrix.isNilpotent_of_spectralRadius_eq_zero` — a complex square matrix with
  spectral radius `0` is nilpotent.
* `Matrix.spectralRadius_map_ofReal_ne_top` — the radius of a real matrix over
  a finite index type is finite, so it may be read as a real number.
* `Matrix.summable_pow_apply_of_spectralRadius_lt_one` — `ρ(A) < 1` makes every entry of the
  Neumann series summable, with no sign condition.
* `Matrix.spectralRadius_lt_one_iff_summable_pow_apply`,
  `Matrix.spectralRadius_lt_one_iff_exists_affine` — for `A ≥ 0` on a nonempty index type,
  **`ρ(A) < 1` iff the Neumann series converges entrywise, iff `v = 1 + A·v` has a nonnegative
  solution**; `Matrix.exists_affine_of_spectralRadius_lt_one` gives the unique solution of
  `y = d + A·y` for any nonnegative `d`.
* `Real.sum_rpow_mul_rpow_le` — Hölder's inequality for finite sums of nonnegative terms,
  `Σ x_i^a·y_i^b ≤ (Σ x_i)^a·(Σ y_i)^b` (`a, b > 0`, `a + b = 1`).
* `Matrix.pow_apply_le_rpow_mul_rpow` — an entrywise weighted geometric-mean bound between
  nonnegative matrices passes to the powers; `Matrix.nnnorm_pow_le_rpow_mul_rpow` passes it on
  to the `L∞` operator norms of the powers, through the row-sum bound
  `Matrix.sum_apply_le_norm`.
* `Matrix.spectralRadius_le_rpow_mul_rpow` — **the geometric-mean bound**
  `ρ(A) ≤ ρ(B)^a·ρ(C)^b` for nonnegative `A, B, C` with `A ≤ B^a·C^b` entrywise, `a, b > 0`,
  `a + b = 1`.
* `Matrix.spectralRadius_eq_of_rowSum` — a nonnegative matrix with every row sum equal to
  `c ≥ 0` has spectral radius exactly `c`.
* `Matrix.spectralRadius_le_of_isRoot_charpoly`, `Matrix.spectralRadius_eq_of_isRoot_charpoly_iff`
  — complex matrices whose characteristic polynomials have the nonzero roots of one inside those
  of the other (resp. the same nonzero roots) have spectral radii in that order (resp. equal).
* `Matrix.isRoot_charpoly_blockOn_iff` — a nonzero `z` is a root of the characteristic polynomial
  of the block `Matrix.blockOn M C` iff it is a root of that of the principal submatrix on `C`.

## Modeling decisions

* The spectrum of a real matrix is taken **over `ℂ`**, after the entrywise transfer
  `A.map Complex.ofReal`. A real matrix generally has non-real eigenvalues, so
  `spectralRadius ℝ` would be the radius of a subset of the eigenvalues and not the growth rate
  of `‖A^k‖`; Gelfand's formula
  `spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius` is a statement about a complex
  Banach algebra. The radius is valued in `ℝ≥0∞`, and a real bound `c` enters as
  `ENNReal.ofReal c`.
* The norm in play is the `L∞` operator norm, whose value on a nonnegative matrix is the
  largest row sum.
* `[Nonempty n]` appears wherever `‖(1 : Matrix n n ℂ)‖₊ = 1` is used: the `L∞` operator norm on
  `0 × 0` matrices is not `NormOneClass` (there `‖1‖ = 0`).
* Nonnegativity is an explicit entrywise hypothesis on each statement that needs it; the
  invariance, Neumann-summability and nilpotency statements carry none.

## Scope

* The Collatz–Wielandt bounds are certificates: they bound `ρ(A)` given a test vector and do
  not produce one. The upper bound needs a strictly positive vector; only the lower bound has a
  zero-tolerant form.
* The characterizations of `ρ(A) < 1` assume nonnegative entries; only the direction
  `ρ(A) < 1 ⇒` summability is stated without a sign condition.
* The geometric-mean bound is for two matrices and weights `a, b > 0` (the endpoints `a = 0`,
  `b = 0` are not stated); it is an inequality, with no equality case.
* No eigenvector, period or irreducibility statement is made here.

## References

The two-sided eigenvalue bounds from a positive test vector are the
Collatz–Wielandt bounds: L. Collatz, *Einschließungssatz für die
charakteristischen Zahlen von Matrizen*, Math. Z. **48** (1942), 221–226;
H. Wielandt, *Unzerlegbare, nicht negative Matrizen*, Math. Z. **52** (1950),
642–648. Both directions are obtained here from Gelfand's formula and
diagonal-similarity invariance, with no eigenvector. See also E. Seneta,
*Non-negative Matrices and Markov Chains*, 2nd ed., Springer (1981), Ch. 1.

## Tags

nonnegative matrix, spectral radius, Collatz-Wielandt, Gelfand formula

-/

@[expose] public section

open scoped BigOperators Topology Matrix.Norms.Operator ENNReal NNReal

open Matrix Filter

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ## The Gelfand comparison engine -/

/-- **Gelfand comparison.** If the norms of the powers of `a` are dominated by `c^k` times those of
`b`, then `ρ(a) ≤ c·ρ(b)`: each `k` gives the bound `ρ(a) ≤ ‖a^k‖^{1/k} ≤ c·‖b^k‖^{1/k}`, whose
right-hand side converges to `c·ρ(b)`. A negative `c` counts as `0` here. -/
theorem spectralRadius_le_of_pow_nnnorm_le_mul [Nonempty n] {a b : Matrix n n ℂ}
    {c : ℝ} (h : ∀ k : ℕ, (‖a ^ k‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal c ^ k * ‖b ^ k‖₊) :
    spectralRadius ℂ a ≤ ENNReal.ofReal c * spectralRadius ℂ b := by
  have hmul : Tendsto
      (fun k : ℕ => ENNReal.ofReal c * ((‖b ^ k‖₊ : ℝ≥0∞) ^ (1 / k : ℝ)))
      atTop (𝓝 (ENNReal.ofReal c * spectralRadius ℂ b)) :=
    ENNReal.Tendsto.const_mul
      (spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius b)
      (Or.inr ENNReal.ofReal_ne_top)
  refine ge_of_tendsto hmul ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.succ_pred_eq_of_pos hk).symm⟩
  have h1 : (‖(1 : Matrix n n ℂ)‖₊ : ℝ≥0∞) = 1 := by rw [nnnorm_one, ENNReal.coe_one]
  have hle := spectrum.spectralRadius_le_pow_nnnorm_pow_one_div ℂ a m
  rw [h1, ENNReal.one_rpow, mul_one] at hle
  refine hle.trans ?_
  have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  have hr : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
  calc (‖a ^ (m + 1)‖₊ : ℝ≥0∞) ^ (1 / ((m : ℝ) + 1))
      ≤ (ENNReal.ofReal c ^ (m + 1) * (‖b ^ (m + 1)‖₊ : ℝ≥0∞)) ^ (1 / ((m : ℝ) + 1)) :=
        ENNReal.rpow_le_rpow (h (m + 1)) hr
    _ = (ENNReal.ofReal c ^ (m + 1)) ^ (1 / ((m : ℝ) + 1))
          * (‖b ^ (m + 1)‖₊ : ℝ≥0∞) ^ (1 / ((m : ℝ) + 1)) :=
        ENNReal.mul_rpow_of_nonneg _ _ hr
    _ = ENNReal.ofReal c * (‖b ^ (m + 1)‖₊ : ℝ≥0∞) ^ (1 / ((m : ℝ) + 1)) := by
        rw [ENNReal.rpow_pow_succ_inv]

/-! ## Entrywise monotonicity -/

/-- **Entrywise domination up to a scalar.** For matrices with nonnegative
entries and `A ≤ c·B` entrywise, `ρ(A) ≤ c·ρ(B)`. -/
theorem spectralRadius_le_mul_of_entrywise_le [Nonempty n] {A B : Matrix n n ℝ}
    {c : ℝ} (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j)
    (hAB : ∀ i j, A i j ≤ c * B i j) :
    spectralRadius ℂ (A.map Complex.ofReal)
      ≤ ENNReal.ofReal c * spectralRadius ℂ (B.map Complex.ofReal) := by
  rcases lt_or_ge c 0 with hc | hc
  · have hB0 : B = 0 := by
      ext i j
      by_contra h
      exact absurd ((hA i j).trans (hAB i j))
        (not_le.2 (mul_neg_of_neg_of_pos hc ((hB i j).lt_of_ne (Ne.symm h))))
    have hA0 : A = 0 := by
      ext i j
      exact le_antisymm (by simpa [hB0] using hAB i j) (hA i j)
    have h0 : (0 : Matrix n n ℝ).map Complex.ofReal = 0 := by ext; simp
    rw [hA0, h0, spectrum.spectralRadius_zero]
    exact bot_le
  refine spectralRadius_le_of_pow_nnnorm_le_mul fun k => ?_
  rw [map_ofReal_pow, map_ofReal_pow, linfty_opNNNorm_map_ofReal,
    linfty_opNNNorm_map_ofReal]
  have hcB : ∀ i j, 0 ≤ (c • B) i j := fun i j => by
    rw [Matrix.smul_apply, smul_eq_mul]; exact mul_nonneg hc (hB i j)
  have hACB : ∀ i j, A i j ≤ (c • B) i j := fun i j => by
    rw [Matrix.smul_apply, smul_eq_mul]; exact hAB i j
  have hpow : ∀ i j, (A ^ k) i j ≤ c ^ k * (B ^ k) i j := by
    intro i j
    have h := pow_apply_le_of_entrywise_le hA hACB k i j
    rwa [smul_pow, Matrix.smul_apply, smul_eq_mul] at h
  have hnorm := linfty_opNNNorm_le_of_entrywise_le (pow_nonneg hc k)
    (Matrix.pow_apply_nonneg hA k) (Matrix.pow_apply_nonneg hB k) hpow
  calc (‖A ^ k‖₊ : ℝ≥0∞) ≤ (((c ^ k).toNNReal * ‖B ^ k‖₊ : ℝ≥0) : ℝ≥0∞) :=
        ENNReal.coe_le_coe.mpr hnorm
    _ = ENNReal.ofReal c ^ k * (‖B ^ k‖₊ : ℝ≥0∞) := by
        rw [ENNReal.coe_mul]
        congr 1
        rw [← ENNReal.ofReal_pow hc]
        rfl

/-- **Entrywise monotonicity of the spectral radius.** For real matrices with
nonnegative entries, `A ≤ B` entrywise implies `ρ(A) ≤ ρ(B)`. -/
theorem spectralRadius_le_of_entrywise_le [Nonempty n] {A B : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hAB : ∀ i j, A i j ≤ B i j) :
    spectralRadius ℂ (A.map Complex.ofReal)
      ≤ spectralRadius ℂ (B.map Complex.ofReal) := by
  have hB : ∀ i j, 0 ≤ B i j := fun i j => (hA i j).trans (hAB i j)
  have h := spectralRadius_le_mul_of_entrywise_le (c := 1) hA hB (by simpa using hAB)
  simpa using h

/-- **Homogeneity.** Scaling a nonnegative matrix by a positive constant scales
its spectral radius. -/
theorem spectralRadius_smul [Nonempty n] {A : Matrix n n ℝ} {c : ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hc : 0 < c) :
    spectralRadius ℂ ((c • A).map Complex.ofReal)
      = ENNReal.ofReal c * spectralRadius ℂ (A.map Complex.ofReal) := by
  have hcA : ∀ i j, 0 ≤ (c • A) i j := fun i j => by
    rw [Matrix.smul_apply, smul_eq_mul]; exact mul_nonneg hc.le (hA i j)
  have h1 := spectralRadius_le_mul_of_entrywise_le (c := c) hcA hA
    (fun i j => by rw [Matrix.smul_apply, smul_eq_mul])
  have h2 := spectralRadius_le_mul_of_entrywise_le (c := c⁻¹) hA hcA
    (fun i j => by
      rw [Matrix.smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul])
  refine le_antisymm h1 ?_
  have h3 : ENNReal.ofReal c * spectralRadius ℂ (A.map Complex.ofReal)
      ≤ ENNReal.ofReal c
        * (ENNReal.ofReal c⁻¹ * spectralRadius ℂ ((c • A).map Complex.ofReal)) :=
    mul_le_mul_right h2 _
  have h4 : ENNReal.ofReal c * ENNReal.ofReal c⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one]
  rwa [← mul_assoc, h4, one_mul] at h3

/-! ## Diagonal similarity -/

/-- **Diagonal rescaling** of a matrix by a vector `d`: `(diagConj A d)[i,j] = A[i,j]·d(j)/d(i)`,
i.e. the conjugate `diag(d)⁻¹·A·diag(d)` when `d` has no zero coordinate. The row `i` is zero when
`d i = 0`. -/
noncomputable def diagConj (A : Matrix n n ℝ) (d : n → ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j => A i j * d j / d i

omit [Fintype n] [DecidableEq n] in
/-- The entries of a diagonal conjugate, unfolded. -/
@[simp] theorem diagConj_apply (A : Matrix n n ℝ) (d : n → ℝ) (i j : n) :
    diagConj A d i j = A i j * d j / d i := rfl

omit [Fintype n] [DecidableEq n] in
/-- A diagonal rescaling by a strictly positive vector preserves entrywise
nonnegativity. -/
theorem diagConj_nonneg {A : Matrix n n ℝ} {d : n → ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hd : ∀ i, 0 < d i) (i j : n) : 0 ≤ diagConj A d i j :=
  div_nonneg (mul_nonneg (hA i j) (hd j).le) (hd i).le

omit [DecidableEq n] in
/-- The row sums of a diagonal rescaling read off the action on the rescaling
vector: `∑_j (diagConj A d)[i,j] = (A·d)(i)/d(i)`. -/
theorem diagConj_rowSum (A : Matrix n n ℝ) (d : n → ℝ) (i : n) :
    ∑ j, diagConj A d i j = (A *ᵥ d) i / d i := by
  simp only [diagConj_apply, Matrix.mulVec_apply_eq_sum, Finset.sum_div]

/-- **Diagonal-similarity invariance of the spectral radius.** Rescaling by a
strictly positive vector is conjugation by a diagonal unit, which the spectrum
does not see. -/
theorem spectralRadius_diagConj (A : Matrix n n ℝ) {d : n → ℝ} (hd : ∀ i, 0 < d i) :
    spectralRadius ℂ ((diagConj A d).map Complex.ofReal)
      = spectralRadius ℂ (A.map Complex.ofReal) := by
  have hne : ∀ i, ((d i : ℂ)) ≠ 0 := fun i => by simpa using (hd i).ne'
  have hmul : (diagonal fun i => ((d i : ℂ)))
      * (diagonal fun i => ((d i : ℂ))⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal,
      show (fun i => (d i : ℂ) * ((d i : ℂ))⁻¹) = fun _ : n => (1 : ℂ) from
        funext fun i => mul_inv_cancel₀ (hne i)]
    exact Matrix.diagonal_one
  have hmul' : (diagonal fun i => ((d i : ℂ))⁻¹)
      * (diagonal fun i => ((d i : ℂ))) = 1 := by
    rw [Matrix.diagonal_mul_diagonal,
      show (fun i => ((d i : ℂ))⁻¹ * (d i : ℂ)) = fun _ : n => (1 : ℂ) from
        funext fun i => inv_mul_cancel₀ (hne i)]
    exact Matrix.diagonal_one
  let u : (Matrix n n ℂ)ˣ :=
    ⟨diagonal fun i => ((d i : ℂ)), diagonal fun i => ((d i : ℂ))⁻¹, hmul, hmul'⟩
  have hconj : (diagConj A d).map Complex.ofReal
      = (↑u⁻¹ : Matrix n n ℂ) * (A.map Complex.ofReal) * (↑u : Matrix n n ℂ) := by
    ext i j
    simp only [u, Units.val_mk, Units.inv_mk, Matrix.mul_apply, Matrix.map_apply,
      Matrix.diagonal_apply, diagConj_apply, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    push_cast
    field_simp
  have hspec : spectrum ℂ ((diagConj A d).map Complex.ofReal)
      = spectrum ℂ (A.map Complex.ofReal) := by
    rw [hconj]
    exact spectrum.units_conjugate' (u := u)
  simp only [spectralRadius, hspec]

/-! ## The Collatz–Wielandt bounds -/

/-- **Collatz–Wielandt, upper bound.** For a nonnegative matrix `A` and `c ≥ 0`, a strictly positive
vector `v` with `A·v ≤ c·v` certifies `ρ(A) ≤ c`. After rescaling by `v` the hypothesis says that
every row sum is at most `c`, i.e. that the `L∞` operator norm is at most `c`, and the spectral
radius never exceeds the norm. -/
theorem spectralRadius_le_of_mulVec_le [Nonempty n] {A : Matrix n n ℝ}
    {v : n → ℝ} {c : ℝ} (hA : ∀ i j, 0 ≤ A i j) (hv : ∀ i, 0 < v i) (hc : 0 ≤ c)
    (h : ∀ i, (A *ᵥ v) i ≤ c * v i) :
    spectralRadius ℂ (A.map Complex.ofReal) ≤ ENNReal.ofReal c := by
  rw [← spectralRadius_diagConj A hv]
  refine le_trans (spectrum.spectralRadius_le_nnnorm _) ?_
  rw [linfty_opNNNorm_map_ofReal]
  refine linfty_opNNNorm_le_of_rowSum_le hc (diagConj_nonneg hA hv) fun i => ?_
  rw [diagConj_rowSum, div_le_iff₀ (hv i)]
  exact h i

/-- The zero matrix has spectral radius zero. Its complexification is the zero
matrix, so this is mathlib's `spectrum.spectralRadius_zero` after one rewrite;
it is recorded here because the `map Complex.ofReal` convention hides it. -/
theorem spectralRadius_zero_map_ofReal :
    spectralRadius ℂ ((0 : Matrix n n ℝ).map Complex.ofReal) = 0 := by
  rw [show ((0 : Matrix n n ℝ).map Complex.ofReal) = 0 from by ext i j; simp]
  exact spectrum.spectralRadius_zero

open scoped Matrix.Norms.Operator in
/-- **The spectral radius of a real matrix over a finite index type is finite.** On a nonempty
index type it is bounded by the operator norm; on an empty one the matrix algebra is trivial and
the radius is `0`. -/
theorem spectralRadius_map_ofReal_ne_top {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) : spectralRadius ℂ (M.map Complex.ofReal) ≠ ⊤ := by
  rcases isEmpty_or_nonempty V with _ | _
  · rw [spectrum.SpectralRadius.of_subsingleton]
    exact ENNReal.zero_ne_top
  · exact ne_of_lt (lt_of_le_of_lt (spectrum.spectralRadius_le_nnnorm _) ENNReal.coe_lt_top)

/-- **Collatz–Wielandt, lower bound.** For a nonnegative matrix `A` and `c ≥ 0`, a strictly positive
vector `v` with `c·v ≤ A·v` certifies `c ≤ ρ(A)`. After rescaling by `v` every row sum is at least
`c`, which iterates to `‖A^k‖ ≥ c^k` with no constant to wash out, so Gelfand's formula closes it.
-/
theorem le_spectralRadius_of_le_mulVec [Nonempty n] {A : Matrix n n ℝ}
    {v : n → ℝ} {c : ℝ} (hA : ∀ i j, 0 ≤ A i j) (hv : ∀ i, 0 < v i) (hc : 0 ≤ c)
    (h : ∀ i, c * v i ≤ (A *ᵥ v) i) :
    ENNReal.ofReal c ≤ spectralRadius ℂ (A.map Complex.ofReal) := by
  rw [← spectralRadius_diagConj A hv]
  set B : Matrix n n ℝ := diagConj A v with hBdef
  have hBnn : ∀ i j, 0 ≤ B i j := diagConj_nonneg hA hv
  have hBrow : ∀ i, c ≤ ∑ j, B i j := by
    intro i
    rw [hBdef, diagConj_rowSum, le_div_iff₀ (hv i)]
    exact h i
  have hpowrow : ∀ (k : ℕ) (i : n), c ^ k ≤ ∑ j, (B ^ k) i j := by
    intro k
    induction k with
    | zero => intro i; simp [Matrix.one_apply]
    | succ k ih =>
        intro i
        have hstep : ∑ j, (B ^ (k + 1)) i j = ∑ l, (B ^ k) i l * ∑ j, B l j := by
          simp only [pow_succ, Matrix.mul_apply, Finset.mul_sum]
          exact Finset.sum_comm
        rw [hstep]
        calc c ^ (k + 1) = c * c ^ k := by ring
          _ ≤ c * ∑ l, (B ^ k) i l := mul_le_mul_of_nonneg_left (ih i) hc
          _ = ∑ l, (B ^ k) i l * c := by rw [← Finset.sum_mul, mul_comm]
          _ ≤ ∑ l, (B ^ k) i l * ∑ j, B l j :=
              Finset.sum_le_sum fun l _ =>
                mul_le_mul_of_nonneg_left (hBrow l) (Matrix.pow_apply_nonneg hBnn k i l)
  obtain ⟨i₀⟩ := ‹Nonempty n›
  refine ge_of_tendsto
    (spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius (B.map Complex.ofReal)) ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.succ_pred_eq_of_pos hk).symm⟩
  rw [map_ofReal_pow, linfty_opNNNorm_map_ofReal]
  have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  have hlow : ENNReal.ofReal c ^ (m + 1) ≤ (‖B ^ (m + 1)‖₊ : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_pow hc]
    exact le_linfty_opNNNorm_of_le_rowSum (pow_nonneg hc (m + 1))
      (Matrix.pow_apply_nonneg hBnn (m + 1)) i₀ (hpowrow (m + 1) i₀)
  calc ENNReal.ofReal c
      = (ENNReal.ofReal c ^ (m + 1)) ^ (1 / ((m : ℝ) + 1)) :=
        (ENNReal.rpow_pow_succ_inv _ m).symm
    _ ≤ (‖B ^ (m + 1)‖₊ : ℝ≥0∞) ^ (1 / ((m : ℝ) + 1)) :=
        ENNReal.rpow_le_rpow hlow (by positivity)

/-- **The elementary row-sum test.** The constant vector is a legitimate
Collatz–Wielandt witness: if every row sum of a nonnegative matrix is at least
`c ≥ 0`, then `c ≤ ρ(A)`. No search for a witness is required. -/
theorem le_spectralRadius_of_le_rowSum [Nonempty n] {A : Matrix n n ℝ} {c : ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hc : 0 ≤ c) (h : ∀ i, c ≤ ∑ j, A i j) :
    ENNReal.ofReal c ≤ spectralRadius ℂ (A.map Complex.ofReal) := by
  refine le_spectralRadius_of_le_mulVec (v := fun _ => 1) hA (fun _ => one_pos) hc ?_
  intro i
  rw [mul_one]
  simpa [Matrix.mulVec_apply_eq_sum] using h i

/-! ## The lower bound with a test vector allowed to vanish -/

/-- A left certificate iterates to the powers: for `A ≥ 0` entrywise and `c ≥ 0`,
`c·v ≤ vᵀA` gives `c^k·v ≤ vᵀA^k` for every `k`. The test vector `v` needs no sign. -/
theorem le_vecMul_pow {A : Matrix n n ℝ} {v : n → ℝ} {c : ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hc : 0 ≤ c) (h : ∀ j, c * v j ≤ (v ᵥ* A) j) :
    ∀ (k : ℕ) (j : n), c ^ k * v j ≤ (v ᵥ* A ^ k) j := by
  intro k
  induction k with
  | zero => intro j; rw [pow_zero, pow_zero, Matrix.vecMul_one, one_mul]
  | succ k ih =>
      intro j
      have hstep : c ^ k * (v ᵥ* A) j ≤ ((v ᵥ* A ^ k) ᵥ* A) j := by
        rw [Matrix.vecMul, Matrix.vecMul, dotProduct, dotProduct, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (ih i) (hA i j)
      calc c ^ (k + 1) * v j = c ^ k * (c * v j) := by ring
        _ ≤ c ^ k * (v ᵥ* A) j := mul_le_mul_of_nonneg_left (h j) (pow_nonneg hc k)
        _ ≤ ((v ᵥ* A ^ k) ᵥ* A) j := hstep
        _ = (v ᵥ* A ^ (k + 1)) j := by rw [Matrix.vecMul_vecMul, ← pow_succ]

omit [DecidableEq n] in
/-- Some row of a matrix has sum at least `c` as soon as a nonnegative, somewhere-positive weighting
`v` of the rows says so, in that `c·v ≤ vᵀA`. Only the *weights* need a sign: the matrix may have
entries of either sign, the certificate being contracted against them before anything is compared.
-/
theorem exists_le_rowSum {A : Matrix n n ℝ} {v : n → ℝ} {c : ℝ}
    (hv : ∀ i, 0 ≤ v i) {i₀ : n} (hi₀ : 0 < v i₀)
    (h : ∀ j, c * v j ≤ (v ᵥ* A) j) : ∃ i, c ≤ ∑ j, A i j := by
  by_contra hex
  have hcon : ∀ i, ∑ j, A i j < c := fun i => not_le.mp fun hle => hex ⟨i, hle⟩
  have hleft : c * ∑ j, v j ≤ ∑ j, (v ᵥ* A) j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => h j
  have hswap : ∑ j, (v ᵥ* A) j = ∑ i, v i * ∑ j, A i j := by
    simp only [Matrix.vecMul, dotProduct]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  have hstrict : ∑ i, v i * ∑ j, A i j < ∑ i, v i * c :=
    Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hcon i).le (hv i))
      ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left (hcon i₀) hi₀⟩
  rw [← Finset.sum_mul, mul_comm] at hstrict
  rw [hswap] at hleft
  exact absurd hleft (not_le.mpr hstrict)

/-- **Collatz–Wielandt, lower bound, tolerant of zeros.** For a nonnegative matrix `A` and `c ≥ 0`,
a nonnegative vector `v` that is positive *somewhere* and satisfies `c·v ≤ vᵀA` certifies
`c ≤ ρ(A)`.

This is the statement `le_spectralRadius_of_le_mulVec` cannot make: a left
Perron vector of a *reducible* nonnegative matrix vanishes off its dominant
class, so no strictly positive test vector is available. Pairing the iterated
certificate with the all-ones vector shows some row sum of `A^k` is at least
`c^k`, and the `L∞` operator norm dominates every row sum. -/
theorem le_spectralRadius_of_le_vecMul {A : Matrix n n ℝ} {v : n → ℝ}
    {c : ℝ} (hA : ∀ i j, 0 ≤ A i j) (hv : ∀ i, 0 ≤ v i) {i₀ : n} (hi₀ : 0 < v i₀)
    (hc : 0 ≤ c) (h : ∀ j, c * v j ≤ (v ᵥ* A) j) :
    ENNReal.ofReal c ≤ spectralRadius ℂ (A.map Complex.ofReal) := by
  have hrow : ∀ k : ℕ, ∃ i, c ^ k ≤ ∑ j, (A ^ k) i j := fun k =>
    exists_le_rowSum hv hi₀ (le_vecMul_pow hA hc h k)
  refine ge_of_tendsto
    (spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius (A.map Complex.ofReal)) ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.succ_pred_eq_of_pos hk).symm⟩
  rw [map_ofReal_pow, linfty_opNNNorm_map_ofReal]
  have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  obtain ⟨i, hi⟩ := hrow (m + 1)
  have hlow : ENNReal.ofReal c ^ (m + 1) ≤ (‖A ^ (m + 1)‖₊ : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_pow hc]
    exact le_linfty_opNNNorm_of_le_rowSum (pow_nonneg hc (m + 1))
      (Matrix.pow_apply_nonneg hA (m + 1)) i hi
  calc ENNReal.ofReal c
      = (ENNReal.ofReal c ^ (m + 1)) ^ (1 / ((m : ℝ) + 1)) :=
        (ENNReal.rpow_pow_succ_inv _ m).symm
    _ ≤ (‖A ^ (m + 1)‖₊ : ℝ≥0∞) ^ (1 / ((m : ℝ) + 1)) :=
        ENNReal.rpow_le_rpow hlow (by positivity)

/-- **The diagonal lower bound.** The spectral radius of a nonnegative matrix is
at least any of its diagonal entries: a self-loop of weight `w` forces
`ρ(A) ≥ w`. The witness is the indicator of that coordinate, which is exactly
the test vector `le_spectralRadius_of_le_vecMul` tolerates and
`le_spectralRadius_of_le_mulVec` does not. -/
theorem le_spectralRadius_apply_diag {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) (i : n) :
    ENNReal.ofReal (A i i) ≤ spectralRadius ℂ (A.map Complex.ofReal) := by
  have : Nonempty n := ⟨i⟩
  refine le_spectralRadius_of_le_vecMul (v := Pi.single i 1) (i₀ := i) hA
    (fun k => ?_) ?_ (hA i i) (fun j => ?_)
  · simp only [Pi.single_apply]
    split <;> norm_num
  · simp
  · have hv : (Pi.single i (1 : ℝ) ᵥ* A) j = A i j := by simp [Matrix.single_vecMul]
    rw [hv]
    simp only [Pi.single_apply]
    split
    · rename_i h
      subst h
      simp
    · simpa using hA i j

/-! ## Spectral radius below one: the Neumann series and the affine certificate -/

/-- **Converse Neumann.** If `ρ(A) < 1` then the entries of the matrix powers
are summable, so the Neumann series `Σ_k A^k` converges entrywise and
absolutely. No sign condition is needed: the route is Gelfand's `limsup` bound
against a geometric series plus the domination of an entry by the `L∞` operator
norm. -/
theorem summable_pow_apply_of_spectralRadius_lt_one {A : Matrix n n ℝ}
    (hA : spectralRadius ℂ (A.map Complex.ofReal) < 1) (i j : n) :
    Summable fun k => (A ^ k) i j := by
  obtain ⟨r, hr1, hr2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hA
  have hr1' : r < 1 := ENNReal.coe_lt_one_iff.mp hr2
  have hlim := spectrum.limsup_pow_nnnorm_pow_one_div_le_spectralRadius
    (A.map Complex.ofReal)
  have hev : ∀ᶠ k : ℕ in atTop,
      (‖(A.map Complex.ofReal) ^ k‖₊ : ℝ≥0∞) ^ (1 / k : ℝ) < (r : ℝ≥0∞) :=
    eventually_lt_of_limsup_lt (lt_of_le_of_lt hlim hr1)
  have hbound : ∀ᶠ k : ℕ in atTop, ‖(A ^ k) i j‖ ≤ (r : ℝ) ^ k := by
    filter_upwards [hev, eventually_gt_atTop 0] with k hk hk0
    have hpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
    have hraise := ENNReal.rpow_lt_rpow hk hpos
    rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ (ne_of_gt hpos), ENNReal.rpow_one,
      ENNReal.rpow_natCast] at hraise
    rw [map_ofReal_pow, linfty_opNNNorm_map_ofReal, ← ENNReal.coe_pow,
      ENNReal.coe_lt_coe] at hraise
    have hentry : ‖(A ^ k) i j‖₊ ≤ ‖A ^ k‖₊ := nnnorm_apply_le_linfty_opNNNorm _ i j
    have hle : ‖(A ^ k) i j‖₊ ≤ r ^ k := le_of_lt (lt_of_le_of_lt hentry hraise)
    exact_mod_cast hle
  exact Summable.of_norm_bounded_eventually_nat
    (summable_geometric_of_lt_one r.coe_nonneg hr1') hbound

/-- **Converse Neumann, vanishing form.** If `ρ(A) < 1` then every entry of
`A^k` tends to `0`. -/
theorem tendsto_pow_apply_of_spectralRadius_lt_one {A : Matrix n n ℝ}
    (hA : spectralRadius ℂ (A.map Complex.ofReal) < 1) (i j : n) :
    Tendsto (fun k => (A ^ k) i j) atTop (𝓝 0) :=
  (summable_pow_apply_of_spectralRadius_lt_one hA i j).tendsto_atTop_zero

/-- **The affine certificate is sufficient.** A nonnegative solution of `v = 1 + A·v` forces
`ρ(A) < 1` for a nonnegative matrix `A`, with the explicit ratio `1 − 1/max v`: the system says
`A·v = v − 1`, and a ceiling `m` for `v` turns that into the pointwise contraction
`A·v ≤ (1 − 1/m)·v`, which is a Collatz–Wielandt certificate. -/
theorem spectralRadius_lt_one_of_affine [Nonempty n] {A : Matrix n n ℝ} {v : n → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hv : ∀ i, 0 ≤ v i)
    (heq : ∀ i, v i = 1 + (A *ᵥ v) i) :
    spectralRadius ℂ (A.map Complex.ofReal) < 1 := by
  have hv1 : ∀ i, 1 ≤ v i := fun i => by
    have := mulVec_nonneg hA hv i
    rw [heq i]; linarith
  set m : ℝ := Finset.univ.sup' Finset.univ_nonempty v with hmdef
  have hmle : ∀ i, v i ≤ m := fun i => Finset.le_sup' v (Finset.mem_univ i)
  have hm1 : 1 ≤ m := le_trans (hv1 Classical.ofNonempty) (hmle Classical.ofNonempty)
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le zero_lt_one hm1
  have hc0 : (0 : ℝ) ≤ 1 - 1 / m := by
    rw [sub_nonneg, div_le_one hm0]; exact hm1
  have hcw : ∀ i, (A *ᵥ v) i ≤ (1 - 1 / m) * v i := by
    intro i
    have h1 : (A *ᵥ v) i = v i - 1 := by have := heq i; linarith
    have h2 : (1 - 1 / m) * v i = v i - v i / m := by field_simp
    have hstep : v i / m ≤ 1 := by rw [div_le_one hm0]; exact hmle i
    rw [h1, h2]
    linarith
  refine lt_of_le_of_lt
    (spectralRadius_le_of_mulVec_le hA (fun i => lt_of_lt_of_le zero_lt_one (hv1 i)) hc0 hcw)
    ?_
  rw [← ENNReal.ofReal_one]
  refine (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr ?_
  have : 0 < 1 / m := by positivity
  linarith

/-- **`ρ(A) < 1` is exactly the convergence of the Neumann series.** For a
matrix with nonnegative entries, `ρ(A) < 1` if and only if the entries of the
powers are summable. -/
theorem spectralRadius_lt_one_iff_summable_pow_apply [Nonempty n] {A : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) :
    spectralRadius ℂ (A.map Complex.ofReal) < 1
      ↔ ∀ i j, Summable fun k => (A ^ k) i j := by
  refine ⟨fun h => summable_pow_apply_of_spectralRadius_lt_one h, fun hsum => ?_⟩
  refine spectralRadius_lt_one_of_affine hA
    (neumannSolve_nonneg hA fun _ => zero_le_one) fun i => ?_
  have h := congrFun (neumannSolve_eq hsum (fun _ => (1 : ℝ))) i
  simpa using h

/-- **`ρ(A) < 1` is exactly the existence of a nonnegative affine
certificate.** For a matrix with nonnegative entries, `ρ(A) < 1` if and only if
the affine system `v = 1 + A·v` has a nonnegative solution — and then the
solution is the Neumann series `Σ_k A^k·1`, which is therefore the *unique*
solution (`Matrix.eq_neumannSolve`). -/
theorem spectralRadius_lt_one_iff_exists_affine [Nonempty n] {A : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) :
    spectralRadius ℂ (A.map Complex.ofReal) < 1
      ↔ ∃ v : n → ℝ, (∀ i, 0 ≤ v i) ∧ ∀ i, v i = 1 + (A *ᵥ v) i := by
  refine ⟨fun h => ⟨neumannSolve A (fun _ => 1),
    neumannSolve_nonneg hA fun _ => zero_le_one, fun i => ?_⟩, ?_⟩
  · have hsum := summable_pow_apply_of_spectralRadius_lt_one h
    have := congrFun (neumannSolve_eq hsum (fun _ => (1 : ℝ))) i
    simpa using this
  · rintro ⟨v, hv, heq⟩
    exact spectralRadius_lt_one_of_affine hA hv heq

/-- **The affine certificate at an arbitrary nonnegative right-hand side.** For
`A ≥ 0` with `ρ(A) < 1` the system `y = d + A·y` has a nonnegative solution for
every nonnegative `d`, and it is the only solution. -/
theorem exists_affine_of_spectralRadius_lt_one {A : Matrix n n ℝ} {d : n → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (h : spectralRadius ℂ (A.map Complex.ofReal) < 1)
    (hd : ∀ j, 0 ≤ d j) :
    ∃ y : n → ℝ, (∀ i, 0 ≤ y i) ∧ y = d + A *ᵥ y ∧
      ∀ z : n → ℝ, z = d + A *ᵥ z → z = y :=
  ⟨neumannSolve A d, neumannSolve_nonneg hA hd,
    neumannSolve_eq (summable_pow_apply_of_spectralRadius_lt_one h) d,
    fun _ hz => eq_neumannSolve (summable_pow_apply_of_spectralRadius_lt_one h) hz⟩

/-- A complex square matrix with spectral radius `0` is nilpotent: every root of its
characteristic polynomial is `0`, so the polynomial is a power of `X`. -/
theorem isNilpotent_of_spectralRadius_eq_zero {A : Matrix n n ℂ}
    (h : spectralRadius ℂ A = 0) : IsNilpotent A := by
  have hroot : ∀ z ∈ A.charpoly.roots, z = 0 := by
    intro z hz
    have hz' : z ∈ spectrum ℂ A :=
      Matrix.mem_spectrum_iff_isRoot_charpoly.2 (Polynomial.isRoot_of_mem_roots hz)
    have hle : (‖z‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ A :=
      le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ A) => (‖k‖₊ : ℝ≥0∞)) z hz'
    rw [h, nonpos_iff_eq_zero, ENNReal.coe_eq_zero, nnnorm_eq_zero] at hle
    exact hle
  have hsplit := IsAlgClosed.splits A.charpoly
  have heq := hsplit.eq_prod_roots_of_monic A.charpoly_monic
  rw [Multiset.eq_replicate_card.2 hroot] at heq
  simp only [Multiset.map_replicate, map_zero, sub_zero, Multiset.prod_replicate] at heq
  refine ⟨A.charpoly.roots.card, ?_⟩
  have hCH := A.aeval_self_charpoly
  rwa [heq, map_pow, Polynomial.aeval_X] at hCH

end Matrix

namespace Real

/-- **Hölder's inequality for finite sums, in geometric-mean form.** For nonnegative families and
weights `a, b > 0` with `a + b = 1`: `Σ x_i^a·y_i^b ≤ (Σ x_i)^a·(Σ y_i)^b`. -/
theorem sum_rpow_mul_rpow_le {ι : Type*} (s : Finset ι) {x y : ι → ℝ} (hx : ∀ i ∈ s, (0 : ℝ) ≤ x i)
    (hy : ∀ i ∈ s, (0 : ℝ) ≤ y i) {a b : ℝ} (ha : (0 : ℝ) < a) (hb : (0 : ℝ) < b)
    (hab : a + b = (1 : ℝ)) : ∑ i ∈ s, x i ^ a * y i ^ b ≤ (∑ i ∈ s, x i) ^ a * (∑ i ∈ s, y i) ^ b
    :=
    by
  have hconj : Real.HolderConjugate (1 / a) (1 / b) := by
    rw [Real.holderConjugate_iff]
    refine ⟨by rw [lt_div_iff₀ ha, one_mul]; linarith, ?_⟩
    rw [one_div, inv_inv, one_div, inv_inv]
    exact hab
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg s hconj (f := fun i => x i ^ a)
    (g := fun i => y i ^ b) (fun i hi => Real.rpow_nonneg (hx i hi) _)
    (fun i hi => Real.rpow_nonneg (hy i hi) _)
  have hfx : ∀ i ∈ s, (x i ^ a) ^ (1 / a) = x i := fun i hi => by
    rw [← Real.rpow_mul (hx i hi), mul_one_div_cancel ha.ne', Real.rpow_one]
  have hgy : ∀ i ∈ s, (y i ^ b) ^ (1 / b) = y i := fun i hi => by
    rw [← Real.rpow_mul (hy i hi), mul_one_div_cancel hb.ne', Real.rpow_one]
  rw [Finset.sum_congr rfl hfx, Finset.sum_congr rfl hgy, one_div_one_div,
    one_div_one_div] at h
  exact h

end Real

namespace Matrix

/-- **The entrywise geometric-mean bound passes to the powers.** If `A ≤ B^a·C^b` entrywise, with
all three matrices nonnegative and `a, b > 0`, `a + b = 1`, then `(A^k)_{ij} ≤
((B^k)_{ij})^a·((C^k)_{ij})^b` for every `k`. -/
theorem pow_apply_le_rpow_mul_rpow {n : Type*} [Fintype n] [DecidableEq n] {A B C : Matrix n n ℝ}
    (hA : ∀ (i j : n), (0 : ℝ) ≤ A i j) (hB : ∀ (i j : n), (0 : ℝ) ≤ B i j)
    (hC : ∀ (i j : n), (0 : ℝ) ≤ C i j) {a b : ℝ} (ha : (0 : ℝ) < a) (hb : (0 : ℝ) < b)
    (hab : a + b = (1 : ℝ)) (hABC : ∀ (i j : n), A i j ≤ B i j ^ a * C i j ^ b) (k : ℕ) (i j : n) :
    (A ^ k) i j ≤ (B ^ k) i j ^ a * (C ^ k) i j ^ b := by
  induction k generalizing i j with
  | zero =>
      rw [pow_zero, pow_zero, pow_zero]
      by_cases hij : i = j
      · subst hij
        rw [Matrix.one_apply_eq, Real.one_rpow, Real.one_rpow, mul_one]
      · rw [Matrix.one_apply_ne hij, Real.zero_rpow ha.ne', zero_mul]
  | succ k ih =>
      rw [pow_succ, pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply]
      have hBk := Matrix.pow_apply_nonneg hB k
      have hCk := Matrix.pow_apply_nonneg hC k
      calc ∑ l, (A ^ k) i l * A l j
          ≤ ∑ l, ((B ^ k) i l ^ a * (C ^ k) i l ^ b) * (B l j ^ a * C l j ^ b) :=
            Finset.sum_le_sum fun l _ =>
              mul_le_mul (ih i l) (hABC l j) (hA l j)
                (mul_nonneg (Real.rpow_nonneg (hBk i l) _) (Real.rpow_nonneg (hCk i l) _))
        _ = ∑ l, ((B ^ k) i l * B l j) ^ a * ((C ^ k) i l * C l j) ^ b := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Real.mul_rpow (hBk i l) (hB l j), Real.mul_rpow (hCk i l) (hC l j)]
            ring
        _ ≤ (∑ l, (B ^ k) i l * B l j) ^ a * (∑ l, (C ^ k) i l * C l j) ^ b :=
            Real.sum_rpow_mul_rpow_le _ (fun l _ => mul_nonneg (hBk i l) (hB l j))
              (fun l _ => mul_nonneg (hCk i l) (hC l j)) ha hb hab

/-- A row sum of a nonnegative matrix is at most its row-sum operator norm. -/
theorem sum_apply_le_norm {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℝ}
    (hM : ∀ (i j : n), (0 : ℝ) ≤ M i j) (i : n) : ∑ j, M i j ≤ ‖M‖ := by
  have h := Finset.le_sup (f := fun i => ∑ j, ‖M i j‖₊) (Finset.mem_univ i)
  rw [← Matrix.linfty_opNNNorm_def] at h
  have h' : ((∑ j, ‖M i j‖₊ : ℝ≥0) : ℝ) ≤ (‖M‖₊ : ℝ) := NNReal.coe_le_coe.2 h
  rw [NNReal.coe_sum, coe_nnnorm] at h'
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) h'
  rw [coe_nnnorm, Real.norm_of_nonneg (hM i j)]

/-- **The norms of the powers obey the geometric-mean bound.** Under the entrywise bound
`A ≤ B^a·C^b`, the row-sum operator norm of `A^k` is at most `‖B^k‖^a·‖C^k‖^b`. Here `A`, `B`, `C`
are nonnegative, `a, b > 0` and `a + b = 1`. -/
theorem nnnorm_pow_le_rpow_mul_rpow {n : Type*} [Fintype n] [DecidableEq n] {A B C : Matrix n n ℝ}
    (hA : ∀ (i j : n), (0 : ℝ) ≤ A i j) (hB : ∀ (i j : n), (0 : ℝ) ≤ B i j)
    (hC : ∀ (i j : n), (0 : ℝ) ≤ C i j) {a b : ℝ} (ha : (0 : ℝ) < a) (hb : (0 : ℝ) < b)
    (hab : a + b = (1 : ℝ)) (hABC : ∀ (i j : n), A i j ≤ B i j ^ a * C i j ^ b) (k : ℕ) : (↑‖A ^ k‖₊
    : ENNReal) ≤ (↑‖B ^ k‖₊ : ENNReal) ^ a * (↑‖C ^ k‖₊ : ENNReal) ^ b := by
  have hBk := Matrix.pow_apply_nonneg hB k
  have hCk := Matrix.pow_apply_nonneg hC k
  have hrow : ∀ i, ∑ j, (A ^ k) i j ≤ ‖B ^ k‖ ^ a * ‖C ^ k‖ ^ b := by
    intro i
    calc ∑ j, (A ^ k) i j
        ≤ ∑ j, (B ^ k) i j ^ a * (C ^ k) i j ^ b :=
          Finset.sum_le_sum fun j _ => pow_apply_le_rpow_mul_rpow hA hB hC ha hb hab hABC k i j
      _ ≤ (∑ j, (B ^ k) i j) ^ a * (∑ j, (C ^ k) i j) ^ b :=
          Real.sum_rpow_mul_rpow_le _ (fun j _ => hBk i j) (fun j _ => hCk i j) ha hb hab
      _ ≤ ‖B ^ k‖ ^ a * ‖C ^ k‖ ^ b :=
          mul_le_mul
            (Real.rpow_le_rpow (Finset.sum_nonneg fun j _ => hBk i j)
              (sum_apply_le_norm hBk i) ha.le)
            (Real.rpow_le_rpow (Finset.sum_nonneg fun j _ => hCk i j)
              (sum_apply_le_norm hCk i) hb.le)
            (Real.rpow_nonneg (Finset.sum_nonneg fun j _ => hCk i j) _)
            (Real.rpow_nonneg (norm_nonneg _) _)
  have h := Matrix.linfty_opNNNorm_le_of_rowSum_le
    (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))
    (Matrix.pow_apply_nonneg hA k) hrow
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _),
    ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) ha.le,
    ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hb.le, ofReal_norm, ofReal_norm] at h
  exact h

/-- **The spectral radius under an entrywise weighted geometric mean.** For nonnegative real
matrices with `A ≤ B^a·C^b` entrywise (`a, b > 0`, `a + b = 1`):
`ρ(A) ≤ ρ(B)^a·ρ(C)^b`. -/
theorem spectralRadius_le_rpow_mul_rpow {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A B C : Matrix n n ℝ} (hA : ∀ (i j : n), (0 : ℝ) ≤ A i j) (hB : ∀ (i j : n), (0 : ℝ) ≤ B i j)
    (hC : ∀ (i j : n), (0 : ℝ) ≤ C i j) {a b : ℝ} (ha : (0 : ℝ) < a) (hb : (0 : ℝ) < b)
    (hab : a + b = (1 : ℝ)) (hABC : ∀ (i j : n), A i j ≤ B i j ^ a * C i j ^ b) : spectralRadius ℂ
    (A.map Complex.ofReal) ≤ spectralRadius ℂ (B.map Complex.ofReal) ^ a * spectralRadius ℂ (C.map
    Complex.ofReal) ^ b := by
  have hBt : spectralRadius ℂ (B.map Complex.ofReal) ^ a ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg ha.le (Matrix.spectralRadius_map_ofReal_ne_top B)
  have hCt : spectralRadius ℂ (C.map Complex.ofReal) ^ b ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hb.le (Matrix.spectralRadius_map_ofReal_ne_top C)
  have hlim : Tendsto (fun k : ℕ =>
      ((‖(B.map Complex.ofReal) ^ k‖₊ : ℝ≥0∞) ^ (1 / k : ℝ)) ^ a
        * ((‖(C.map Complex.ofReal) ^ k‖₊ : ℝ≥0∞) ^ (1 / k : ℝ)) ^ b)
      atTop (𝓝 (spectralRadius ℂ (B.map Complex.ofReal) ^ a
        * spectralRadius ℂ (C.map Complex.ofReal) ^ b)) :=
    ENNReal.Tendsto.mul
      ((ENNReal.continuous_rpow_const.tendsto _).comp
        (spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius _)) (Or.inr hCt)
      ((ENNReal.continuous_rpow_const.tendsto _).comp
        (spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius _)) (Or.inr hBt)
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.succ_pred_eq_of_pos hk).symm⟩
  have h1 : (‖(1 : Matrix n n ℂ)‖₊ : ℝ≥0∞) = 1 := by rw [nnnorm_one, ENNReal.coe_one]
  have hle := spectrum.spectralRadius_le_pow_nnnorm_pow_one_div ℂ (A.map Complex.ofReal) m
  rw [h1, ENNReal.one_rpow, mul_one] at hle
  refine hle.trans ?_
  have hr : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
  have hnorm := nnnorm_pow_le_rpow_mul_rpow hA hB hC ha hb hab hABC (m + 1)
  rw [map_ofReal_pow, map_ofReal_pow, map_ofReal_pow, linfty_opNNNorm_map_ofReal,
    linfty_opNNNorm_map_ofReal, linfty_opNNNorm_map_ofReal, Nat.cast_succ]
  calc (‖A ^ (m + 1)‖₊ : ℝ≥0∞) ^ (1 / ((m : ℝ) + 1))
      ≤ ((‖B ^ (m + 1)‖₊ : ℝ≥0∞) ^ a * (‖C ^ (m + 1)‖₊ : ℝ≥0∞) ^ b)
          ^ (1 / ((m : ℝ) + 1)) := ENNReal.rpow_le_rpow hnorm hr
    _ = ((‖B ^ (m + 1)‖₊ : ℝ≥0∞) ^ (1 / ((m : ℝ) + 1))) ^ a
          * ((‖C ^ (m + 1)‖₊ : ℝ≥0∞) ^ (1 / ((m : ℝ) + 1))) ^ b := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hr, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_comm a, mul_comm b]

end Matrix

namespace Matrix

/-- A nonnegative matrix all of whose row sums equal `c` has `ρ = c` exactly:
both Collatz–Wielandt directions at the constant witness `u = 𝟙`. -/
theorem spectralRadius_eq_of_rowSum {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {A : Matrix V V ℝ} {c : ℝ} (hA : ∀ (i j : V), (0 : ℝ) ≤ A i j) (hc : (0 : ℝ) ≤ c)
    (h : ∀ (i : V), ∑ j, A i j = c) : spectralRadius ℂ (A.map Complex.ofReal) = ENNReal.ofReal c :=
    by
  refine le_antisymm ?_ (Matrix.le_spectralRadius_of_le_rowSum hA hc fun i => (h i).ge)
  refine Matrix.spectralRadius_le_of_mulVec_le (v := fun _ => 1) hA
    (fun _ => one_pos) hc fun i => ?_
  rw [mul_one, Matrix.mulVec_apply_eq_sum]
  simp [h i]

section

open Polynomial

/-- The nonzero roots of the characteristic polynomial of a zero-padded principal block are
those of the block on its index set. -/
theorem isRoot_charpoly_blockOn_iff {V : Type*} [Fintype V] [DecidableEq V] (M :
    Matrix V V ℝ)
    (C : Finset V) {z : ℂ} (hz : z ≠ 0) :
    ((M.blockOn (C : Set V)).map Complex.ofReal).charpoly.IsRoot z ↔
      ((M.submatrix (Subtype.val : C → V) (Subtype.val : C → V)).map
        Complex.ofReal).charpoly.IsRoot z := by
  classical
  set e : C ⊕ {x // x ∉ C} ≃ V := Equiv.sumCompl (fun x => x ∈ C) with he
  have hblk : Matrix.reindex e.symm e.symm ((M.blockOn (C : Set V)).map Complex.ofReal) =
      Matrix.fromBlocks ((M.submatrix (Subtype.val : C → V) (Subtype.val : C → V)).map
        Complex.ofReal) 0 0 0 := by
    ext (i | i) (j | j) <;>
      simp [e, Matrix.blockOn, Matrix.fromBlocks, i.2, j.2]
  rw [← Matrix.charpoly_reindex e.symm, hblk, Matrix.charpoly_fromBlocks_zero₁₂,
    Matrix.charpoly_zero]
  simp [Polynomial.IsRoot, hz]

/-- A complex matrix has spectral radius at most that of another when every nonzero root of its
characteristic polynomial is a root of the other's. -/
theorem spectralRadius_le_of_isRoot_charpoly {n : Type*} {k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] (A : Matrix n n ℂ) (B : Matrix k k ℂ)
    (h : ∀ (z : ℂ), z ≠ (0 : ℂ) → A.charpoly.IsRoot z → B.charpoly.IsRoot z) : spectralRadius ℂ A ≤
    spectralRadius ℂ B := by
  refine iSup₂_le fun z hz => ?_
  by_cases hz0 : z = 0
  · rw [hz0, nnnorm_zero, ENNReal.coe_zero]
    exact bot_le
  · exact le_iSup₂ (f := fun (x : ℂ) (_ : x ∈ spectrum ℂ B) => (‖x‖₊ : ENNReal)) z
      (Matrix.mem_spectrum_iff_isRoot_charpoly.2
        (h z hz0 (Matrix.mem_spectrum_iff_isRoot_charpoly.1 hz)))

/-- Two complex matrices whose characteristic polynomials have the same nonzero roots have the
same spectral radius. -/
theorem spectralRadius_eq_of_isRoot_charpoly_iff {n : Type*} {k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] (A : Matrix n n ℂ) (B : Matrix k k ℂ)
    (h : ∀ (z : ℂ), z ≠ (0 : ℂ) → (A.charpoly.IsRoot z ↔ B.charpoly.IsRoot z)) : spectralRadius ℂ A
    = spectralRadius ℂ B :=
  le_antisymm (Matrix.spectralRadius_le_of_isRoot_charpoly A B fun z hz => (h z hz).1)
    (Matrix.spectralRadius_le_of_isRoot_charpoly B A fun z hz => (h z hz).2)

end

end Matrix
