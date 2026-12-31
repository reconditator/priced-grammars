/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Real.Basic
public import PricedGrammars.Classical.NonnegMatrix.Reachability
public import PricedGrammars.Classical.NonnegMatrix.SpectralRadius
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.NonnegMatrix.Basic
import PricedGrammars.Classical.NonnegMatrix.NeumannInverse
import PricedGrammars.Classical.NonnegMatrix.Perron
import PricedGrammars.Classical.NonnegMatrix.SpectralContinuity
import PricedGrammars.Classical.NonnegMatrix.Subinvariance

/-!
# The real spectral radius as a real number: a calculus

The real spectral radius `realRadius A` of a real square matrix is the real number
`(spectralRadius ℂ (A.map Complex.ofReal)).toReal`, while the nonnegative-matrix engines
(Collatz–Wielandt, entrywise monotonicity, the diagonal similarity, the Neumann series) are all
stated for `spectralRadius ℂ` with values in `ℝ≥0∞`. This file is the bridge: since the
complexification of a real square matrix over a finite index has finite spectral radius, each
engine transfers verbatim to an inequality between real numbers, with no `ENNReal` bookkeeping
left at the call site. The component radius is invariant under an entry-preserving bijection of
blocks and has a Collatz–Wielandt lower bound.

## Main definitions

* `Matrix.realRadius` — the real spectral radius `(spectralRadius ℂ (A.map Complex.ofReal)).toReal`.
* `Matrix.componentRadius` — the real spectral radius of the principal block `M.blockOn C` of a
  matrix
  on a set `C` of indices.

## Main results

* `Matrix.realRadius_nonneg` — `0 ≤ ρ(A)`.
* `Matrix.realRadius_le_iff_spectralRadius_le` — for `0 ≤ c`, `ρ(A) ≤ c` is exactly the
  extended-real
  inequality `spectralRadius ℂ (A.map Complex.ofReal) ≤ ENNReal.ofReal c`.
* `Matrix.realRadius_lt_one_iff` — `ρ(A) < 1` is exactly `spectralRadius ℂ (A.map Complex.ofReal) <
  1`.
* `Matrix.realRadius_le_one_iff` — `ρ(A) ≤ 1` is exactly
  `spectralRadius ℂ (A.map Complex.ofReal) ≤ 1` (no sign hypothesis).
* `Matrix.realRadius_mono` — entrywise monotonicity: `0 ≤ A ≤ B` gives `ρ(A) ≤ ρ(B)`.
* `Matrix.realRadius_le_mul_of_entrywise_le` — `0 ≤ A`, `0 ≤ B` and `A ≤ c·B` entrywise give
  `ρ(A) ≤ c·ρ(B)`.
* `Matrix.realRadius_le_of_mulVec_le` — the Collatz–Wielandt upper test: `0 ≤ A`, a strictly
  positive
  vector `v` and `A·v ≤ c·v` give `ρ(A) ≤ c`.
* `Matrix.le_realRadius_of_le_mulVec` — the matching lower test: for `0 ≤ A` and `c ≥ 0`,
  `c·v ≤ A·v` at a strictly positive `v` gives `c ≤ ρ(A)`.
* `Matrix.realRadius_eq_of_mulVec_eq` — the two tests together: `0 ≤ A`, a strictly positive
  vector `v` and `A·v = c·v` with `c ≥ 0` give `ρ(A) = c` (nonempty index type).
* `Matrix.exists_mulVec_div_le_realRadius`, `Matrix.exists_realRadius_le_mulVec_div` — the
  coordinate-ratio form of the two tests: for `0 ≤ A` on a nonempty index type and a strictly
  positive `v`, some ratio `(A·v)_i / v_i` is at most `ρ(A)` and some is at least `ρ(A)`.
* `Matrix.mulVec_pow_certificate` — a lower certificate travels along the powers: if
  `r·v ≤ A·v` pointwise for `0 ≤ A`, then `A^k·v` satisfies the same inequality at the same `r`.
* `Matrix.realRadius_diagConj` — invariance under the diagonal similarity by a strictly positive
  vector.
* `Matrix.summable_pow_apply_of_realRadius_lt_one` and `Matrix.isUnit_one_sub_of_realRadius_lt_one`
  — the
  Neumann consequences of `ρ(A) < 1`: the entrywise power series converges and `1 − A` is a unit.
* `Matrix.nonempty_of_realRadius_pos` — a real square matrix with `ρ(A) > 0` has a nonempty index
  type (on an empty index every real spectral radius is `0`).
* `Matrix.isNilpotent_of_realRadius_eq_zero` — a real square matrix with `ρ(A) = 0` is nilpotent (no
  sign hypothesis), read from the complex statement `Matrix.isNilpotent_of_spectralRadius_eq_zero`.
* `Matrix.componentRadius_eq`, `Matrix.ofReal_componentRadius` — the component radius
  unfolded, and read back as the extended-real spectral radius of the block.
* `Matrix.tendsto_toReal_spectralRadius_of_tendsto_entries` — entrywise convergence of real
  matrices (nonempty index type) carries to their real spectral radii.
* `Matrix.componentRadius_eq_of_equiv` — the component radius is invariant under a bijection of
  the two blocks that preserves their entries; `Matrix.ofReal_componentRadius_submatrix` — read on
  the submatrix of a finite set of indices, it is the spectral radius of that submatrix.
* `Matrix.le_componentRadius_of_le_sum_comp` — a Collatz–Wielandt lower bound on the component
  radius from a vector positive on the component.
* `Matrix.realRadius_smul_of_nonneg` — the real spectral radius of an entrywise nonnegative
  matrix scales with a positive factor.
* `Matrix.componentRadius_le_realRadius` — for a nonnegative matrix every principal block has
  radius at most the whole matrix's.

## Modeling decisions

* **The junk value of `Matrix.realRadius`.** `ENNReal.toReal` sends `∞` to `0`; the value `∞` cannot
  occur for a finite matrix (below), so the junk value is never met. `Matrix.componentRadius`
  inherits
  it, and reads the block zero-padded to the whole index type.
* **Finiteness is structural, not a hypothesis.** The complexification of a real matrix over a
  finite index type has spectral radius `≠ ⊤`, so every `toReal` here is faithful and no
  finiteness side condition appears in any statement.
* **Nonnegativity is entrywise and unbundled**, `∀ i j, 0 ≤ A i j`, matching the engines; the
  test vectors are entrywise strictly positive, `∀ i, 0 < v i`. The power transport
  `Matrix.mulVec_pow_certificate` needs no sign condition on `v` or `r`: the matrix commutes with
  its powers and a nonnegative matrix preserves the pointwise order.
* **Translations both ways.** The two-sided translations are stated as iffs
  (`Matrix.realRadius_le_iff_spectralRadius_le`, `Matrix.realRadius_le_one_iff`,
  `Matrix.realRadius_lt_one_iff`) so a caller can move in either direction.

## Scope

Nothing here is new spectral mathematics: every statement is an extended-real engine read through
`ENNReal.toReal`. The comparison, product and lower-test statements inherit their engines'
`Nonempty` index hypothesis. There is no strict monotonicity, no irreducibility, no Perron
eigenvector, and no lower bound on `ρ` other than the positive-vector test, its coordinate-ratio
form, and comparison with a smaller matrix or a principal block. Continuity of `ρ` is stated only as
the limit along a sequence under entrywise convergence, with no rate. The power transport
`Matrix.mulVec_pow_certificate` is a statement about vectors and draws no conclusion about `ρ`.

## References

* E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer, 1981, ch. 1.
* A. Berman and R. J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*, SIAM, 1994,
  ch. 2.

## Tags

spectral radius, nonnegative matrix, Collatz–Wielandt, Neumann series, diagonal similarity,
subinvariant vector

-/

@[expose] public section
section

open scoped ENNReal

namespace Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

open scoped BigOperators in
/-- **The real spectral radius** of a real square matrix, read through its complexification:
`(spectralRadius ℂ (A.map Complex.ofReal)).toReal`. JUNK VALUE: `ENNReal.toReal` sends `∞` to
`0`. -/
noncomputable def realRadius {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) : ℝ :=
  (spectralRadius ℂ (A.map Complex.ofReal)).toReal

/-- The real spectral radius is nonnegative. -/
theorem realRadius_nonneg (A : Matrix V V ℝ) : 0 ≤ realRadius A :=
  ENNReal.toReal_nonneg

/-- A nonnegative real bound on the real spectral radius is exactly the corresponding bound on
the extended spectral radius of the complexification. -/
theorem realRadius_le_iff_spectralRadius_le (A : Matrix V V ℝ) {c : ℝ} (hc : 0 ≤ c) :
    realRadius A ≤ c ↔ spectralRadius ℂ (A.map Complex.ofReal) ≤ ENNReal.ofReal c :=
  (ENNReal.le_ofReal_iff_toReal_le (Matrix.spectralRadius_map_ofReal_ne_top A) hc).symm

/-- Subcriticality of the real spectral radius is exactly subcriticality of the extended
spectral radius of the complexification. -/
theorem realRadius_lt_one_iff (A : Matrix V V ℝ) :
    realRadius A < 1 ↔ spectralRadius ℂ (A.map Complex.ofReal) < 1 := by
  have h :=
    ENNReal.toReal_lt_toReal (Matrix.spectralRadius_map_ofReal_ne_top A) ENNReal.one_ne_top
  simpa [realRadius] using h

/-- **Entrywise monotonicity of the real spectral radius**: `0 ≤ A ≤ B` entrywise gives
`ρ(A) ≤ ρ(B)`. -/
theorem realRadius_mono [Nonempty V] {A B : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hAB : ∀ i j, A i j ≤ B i j) : realRadius A ≤ realRadius B :=
  ENNReal.toReal_mono (Matrix.spectralRadius_map_ofReal_ne_top B)
    (Matrix.spectralRadius_le_of_entrywise_le hA hAB)

/-- **Entrywise domination up to a factor**: for `A`, `B` nonnegative, `A ≤ c·B`
entrywise gives `ρ(A) ≤ c·ρ(B)`. -/
theorem realRadius_le_mul_of_entrywise_le [Nonempty V] {A B : Matrix V V ℝ} {c : ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j) (hAB : ∀ i j, A i j ≤ c * B i j) :
    realRadius A ≤ c * realRadius B := by
  rcases lt_or_ge c 0 with hc | hc
  · have hB0 : B = 0 := by
      ext i j
      by_contra h
      exact absurd ((hA i j).trans (hAB i j))
        (not_le.2 (mul_neg_of_neg_of_pos hc ((hB i j).lt_of_ne (Ne.symm h))))
    have hA0 : A = 0 := by
      ext i j
      exact le_antisymm (by simpa [hB0] using hAB i j) (hA i j)
    have h0 : (0 : Matrix V V ℝ).map Complex.ofReal = 0 := by ext; simp
    rw [hA0, hB0, realRadius, h0, spectrum.spectralRadius_zero]
    simp
  have hne : ENNReal.ofReal c * spectralRadius ℂ (B.map Complex.ofReal) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Matrix.spectralRadius_map_ofReal_ne_top B)
  have h := ENNReal.toReal_mono hne (Matrix.spectralRadius_le_mul_of_entrywise_le hA hB hAB)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at h

/-- **The Collatz–Wielandt upper test** in real form: a nonnegative matrix that moves a strictly
positive vector by at most a factor `c ≥ 0` has real spectral radius at most `c`. -/
theorem realRadius_le_of_mulVec_le [Nonempty V] {A : Matrix V V ℝ} {v : V → ℝ} {c : ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hv : ∀ i, 0 < v i) (hc : 0 ≤ c)
    (h : ∀ i, A.mulVec v i ≤ c * v i) : realRadius A ≤ c :=
  ENNReal.toReal_le_of_le_ofReal hc (Matrix.spectralRadius_le_of_mulVec_le hA hv hc h)

/-- **The Collatz–Wielandt lower test** in real form: a nonnegative matrix that moves a strictly
positive vector by at least a factor `c ≥ 0` has real spectral radius at least `c`. -/
theorem le_realRadius_of_le_mulVec [Nonempty V] {A : Matrix V V ℝ} {v : V → ℝ} {c : ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hv : ∀ i, 0 < v i) (hc : 0 ≤ c)
    (h : ∀ i, c * v i ≤ A.mulVec v i) : c ≤ realRadius A :=
  (ENNReal.ofReal_le_iff_le_toReal (Matrix.spectralRadius_map_ofReal_ne_top A)).1
    (Matrix.le_spectralRadius_of_le_mulVec hA hv hc h)

/-- **The diagonal similarity by a strictly positive vector leaves the real spectral radius
unchanged.** -/
theorem realRadius_diagConj (A : Matrix V V ℝ) {d : V → ℝ} (hd : ∀ i, 0 < d i) :
    realRadius (A.diagConj d) = realRadius A :=
  congrArg ENNReal.toReal (Matrix.spectralRadius_diagConj A hd)

/-- A matrix with real spectral radius below `1` has summable entrywise powers. -/
theorem summable_pow_apply_of_realRadius_lt_one {A : Matrix V V ℝ} (h : realRadius A < 1)
    (i j : V) : Summable fun k => (A ^ k) i j :=
  Matrix.summable_pow_apply_of_spectralRadius_lt_one ((realRadius_lt_one_iff A).1 h) i j

/-- A matrix with real spectral radius below `1` has `1 − A` invertible. -/
theorem isUnit_one_sub_of_realRadius_lt_one {A : Matrix V V ℝ} (h : realRadius A < 1) :
    IsUnit (1 - A) :=
  Matrix.isUnit_one_sub_of_summable_pow_entry
    fun i j => summable_pow_apply_of_realRadius_lt_one h i j

/-- A real square matrix of real spectral radius `0` is nilpotent. -/
theorem isNilpotent_of_realRadius_eq_zero {A : Matrix V V ℝ} (h : realRadius A = 0) :
    IsNilpotent A := by
  have hle := (realRadius_le_iff_spectralRadius_le A le_rfl).1 h.le
  rw [ENNReal.ofReal_zero, nonpos_iff_eq_zero] at hle
  have hC := Matrix.isNilpotent_of_spectralRadius_eq_zero hle
  have hinj : Function.Injective (Complex.ofRealHom.mapMatrix : Matrix V V ℝ →+* Matrix V V ℂ) :=
    Matrix.map_injective Complex.ofReal_injective
  exact (IsNilpotent.map_iff hinj).1 hC

open scoped BigOperators in
/-- The real spectral radius of a nonnegative `1 × 1` matrix is its single entry. -/
theorem realRadius_unit {A : Matrix Unit Unit ℝ} (hA : (0 : ℝ) ≤ A () ()) :
    Matrix.realRadius A = A () () := by
  have hmul : ∀ i : Unit, A.mulVec (fun _ => (1 : ℝ)) i = A () () * 1 := by
    intro i
    simp [Matrix.mulVec, dotProduct]
  rw [realRadius,
    Matrix.spectralRadius_eq_of_mulVec_eq (fun _ _ => hA) (fun _ => one_pos) hmul,
    ENNReal.toReal_ofReal hA]

open scoped BigOperators Matrix in
/-- **A subcritical matrix has `1 − A` with unit determinant**, so Mathlib's matrix inverse is a
genuine inverse there. -/
theorem isUnit_det_one_sub_of_realRadius_lt_one {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (h : Matrix.realRadius A < (1 : ℝ)) : IsUnit ((1 : Matrix V
    V ℝ) - A).det :=
  (Matrix.isUnit_iff_isUnit_det _).1 (isUnit_one_sub_of_realRadius_lt_one h)

open scoped BigOperators Matrix in
/-- **On an empty index every real spectral radius is `0`**: the complexified matrices form a
trivial ring, whose spectrum is empty. -/
theorem realRadius_eq_zero_of_isEmpty {V : Type*} [Fintype V] [DecidableEq V] [IsEmpty V]
    (A : Matrix V V ℝ) : Matrix.realRadius A = (0 : ℝ) := by
  unfold realRadius
  rw [spectralRadius, spectrum.of_subsingleton]
  simp

/-- A square matrix with positive spectral radius has a nonempty index type. -/
theorem nonempty_of_realRadius_pos {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (h : 0 < A.realRadius) : Nonempty V := by
  by_contra hV
  rw [not_nonempty_iff] at hV
  rw [Matrix.realRadius_eq_zero_of_isEmpty] at h
  exact lt_irrefl _ h

open scoped BigOperators ENNReal in
open Matrix in
/-- A matrix all of whose entries vanish has real spectral radius at most every nonnegative number.
-/
theorem realRadius_le_of_forall_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : ∀ (i j : V), A i j = (0 : ℝ)) {c : ℝ} (hc : (0 : ℝ) ≤ c) :
    Matrix.realRadius A ≤ c := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [realRadius, spectrum.SpectralRadius.of_subsingleton, ENNReal.toReal_zero]
    exact hc
  · refine le_trans (realRadius_le_of_mulVec_le (v := fun _ => 1) (c := 0)
      (fun i j => (hA i j).ge) (fun _ => one_pos) le_rfl fun i => ?_) hc
    rw [Matrix.mulVec_apply_eq_sum]
    simp [hA]

open scoped BigOperators in
/-- **The spectral radius of a positive antidiagonal `2 × 2` matrix** is the geometric mean of its
two entries. -/
theorem realRadius_antidiag (A : Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ)) ℝ)
    (h00 : A (0 : Fin (2 : ℕ)) (0 : Fin (2 : ℕ)) = (0 : ℝ))
    (h11 : A (1 : Fin (2 : ℕ)) (1 : Fin (2 : ℕ)) = (0 : ℝ))
    (h01 : (0 : ℝ) < A (0 : Fin (2 : ℕ)) (1 : Fin (2 : ℕ)))
    (h10 : (0 : ℝ) < A (1 : Fin (2 : ℕ)) (0 : Fin (2 : ℕ))) : Matrix.realRadius A =
    √(A (0 : Fin (2 : ℕ)) (1 : Fin (2 : ℕ)) * A (1 : Fin (2 : ℕ)) (0 : Fin (2 : ℕ))) := by
  set d : Fin 2 → ℝ := ![Real.sqrt (A 0 1), Real.sqrt (A 1 0)] with hd
  have hdpos : ∀ i, 0 < d i := by
    intro i; fin_cases i
    · exact Real.sqrt_pos.2 h01
    · exact Real.sqrt_pos.2 h10
  rw [← realRadius_diagConj A hdpos]
  have hc : 0 ≤ Real.sqrt (A 0 1 * A 1 0) := Real.sqrt_nonneg _
  have hs1 := Real.sq_sqrt h01.le
  have hs2 := Real.sq_sqrt h10.le
  have hsa := Real.sqrt_pos.2 h01
  have hsb := Real.sqrt_pos.2 h10
  have hmul : Real.sqrt (A 0 1 * A 1 0) = Real.sqrt (A 0 1) * Real.sqrt (A 1 0) :=
    Real.sqrt_mul h01.le _
  have hrow : ∀ i, ∑ j, A.diagConj d i j = Real.sqrt (A 0 1 * A 1 0) := by
    intro i
    rw [Fin.sum_univ_two]
    fin_cases i
    · simp only [Matrix.diagConj_apply, hd, h00, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_mul, zero_div, zero_add, Fin.zero_eta]
      rw [hmul]
      field_simp
      nlinarith
    · simp only [Matrix.diagConj_apply, hd, h11, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_mul, zero_div, add_zero, Fin.mk_one]
      rw [hmul]
      field_simp
      nlinarith
  have hnn : ∀ i j, 0 ≤ A.diagConj d i j := by
    intro i j
    rw [Matrix.diagConj_apply]
    fin_cases i <;> fin_cases j <;>
      simp [h00, h11, h01.le, h10.le, hd, div_nonneg, mul_nonneg, Real.sqrt_nonneg]
  unfold realRadius
  rw [Matrix.spectralRadius_eq_of_rowSum hnn hc hrow, ENNReal.toReal_ofReal hc]

/-- The spectral radius of a nonnegative `1 × 1` real matrix is its entry. -/
theorem spectralRadius_unit {A : Matrix Unit Unit ℝ} (hA : (0 : ℝ) ≤ A () ()) :
    spectralRadius ℂ (A.map Complex.ofReal) = ENNReal.ofReal (A () ()) := by
  rw [← Matrix.realRadius_unit hA, realRadius,
    ENNReal.ofReal_toReal (Matrix.spectralRadius_map_ofReal_ne_top A)]

open Matrix in
open scoped BigOperators in
/-- **A nilpotent nonnegative matrix has spectral radius below one.** -/
theorem realRadius_lt_one_of_isNilpotent {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : ∀ (i j : V), (0 : ℝ) ≤ M i j) (hnil : IsNilpotent M) :
    Matrix.realRadius M < (1 : ℝ) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [realRadius_eq_zero_of_isEmpty]
    exact zero_lt_one
  · obtain ⟨N, hN⟩ := hnil
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · rw [h0, pow_zero] at hN
      have : (1 : Matrix V V ℝ) (Classical.arbitrary V) (Classical.arbitrary V) = 0 := by
        rw [hN, Matrix.zero_apply]
      rw [Matrix.one_apply_eq] at this
      exact absurd this one_ne_zero
    · rw [realRadius_lt_one_iff]
      refine Matrix.spectralRadius_lt_one_of_pow_mulVec_lt hM (fun _ => one_pos) hpos
        fun i => ?_
      rw [hN, Matrix.zero_mulVec]
      exact one_pos

open Matrix in
open scoped BigOperators in
/-- **The component radius** of a matrix `M` on a set `C`: the real spectral radius of the
principal block of `M` on `C` (`Matrix.blockOn`, zero-padded). It inherits the junk
value of `Matrix.realRadius`. -/
noncomputable def componentRadius {V : Type*} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ)
    (C : Finset V) : ℝ :=
  realRadius (M.blockOn (C : Set V))

open Matrix in
open scoped BigOperators in
/-- Unfolding the component radius. -/
lemma componentRadius_eq {V : Type*} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) (C : Finset V) :
    Matrix.componentRadius M C = Matrix.realRadius (M.blockOn (↑C
    : Set V)) := rfl

open Matrix in
open scoped BigOperators in
/-- The component radius on `C`, read in `[0, ∞]`, is the spectral radius of the zero-padded block
on `C`. -/
lemma ofReal_componentRadius {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (C : Finset V) : ENNReal.ofReal (Matrix.componentRadius A C)
    = spectralRadius ℂ ((A.blockOn (↑C : Set V)).map Complex.ofReal) := by
  rw [componentRadius_eq, realRadius,
    ENNReal.ofReal_toReal (Matrix.spectralRadius_map_ofReal_ne_top _)]

/-! ### Convergence of spectral radii -/

section

open Filter Matrix

open scoped NNReal Topology Matrix.Norms.Operator

/-- **Convergence of spectral radii.** Entrywise convergence of real matrices carries
to the real-valued spectral radii, through the continuity of the spectral
radius: the complexification is an `L∞`-isometry, so entrywise
convergence on a finite index type is convergence in the operator norm. -/
theorem tendsto_toReal_spectralRadius_of_tendsto_entries [Nonempty V]
    {X : ℕ → Matrix V V ℝ} {Y : Matrix V V ℝ}
    (hent : ∀ i j, Tendsto (fun n => X n i j) atTop (𝓝 (Y i j))) :
    Tendsto (fun n => (spectralRadius ℂ ((X n).map Complex.ofReal)).toReal) atTop
      (𝓝 (spectralRadius ℂ (Y.map Complex.ofReal)).toReal) := by
  have hmat : Tendsto (fun n => (X n).map Complex.ofReal) atTop
      (𝓝 (Y.map Complex.ofReal)) := by
    refine Metric.tendsto_atTop.2 fun ε hε => ?_
    have hcard : (0 : ℝ) < (Fintype.card V : ℝ) := by
      exact_mod_cast Fintype.card_pos
    set c : ℝ := ε / (2 * (Fintype.card V : ℝ)) with hc
    have hcpos : 0 < c := by rw [hc]; positivity
    have hall : ∀ᶠ n in atTop, ∀ i j, |X n i j - Y i j| ≤ c := by
      rw [Filter.eventually_all]
      intro i
      rw [Filter.eventually_all]
      intro j
      have hz : Tendsto (fun n => X n i j - Y i j) atTop (𝓝 0) := by
        have hd : Tendsto (fun n : ℕ => X n i j - Y i j) atTop (𝓝 (Y i j - Y i j)) :=
          (hent i j).sub tendsto_const_nhds
        simpa using hd
      have hIcc : ∀ᶠ y : ℝ in 𝓝 0, y ∈ Set.Icc (-c) c := Icc_mem_nhds (by linarith) hcpos
      exact (hz.eventually hIcc).mono fun n hn => abs_le.2 ⟨hn.1, hn.2⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 hall
    refine ⟨N, fun n hn => ?_⟩
    have hsub : (X n).map Complex.ofReal - Y.map Complex.ofReal
        = (X n - Y).map Complex.ofReal := by
      ext i j; simp
    have hnorm : dist ((X n).map Complex.ofReal) (Y.map Complex.ofReal) = ‖X n - Y‖ := by
      rw [dist_eq_norm, hsub, ← coe_nnnorm, ← coe_nnnorm,
        Matrix.linfty_opNNNorm_map_ofReal]
    rw [hnorm]
    have hbd : ‖X n - Y‖₊ ≤ (Fintype.card V : ℝ≥0) * c.toNNReal := by
      rw [Matrix.linfty_opNNNorm_def]
      refine Finset.sup_le fun i _ => ?_
      calc ∑ j, ‖(X n - Y) i j‖₊ ≤ ∑ _j : V, c.toNNReal := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal c hcpos.le,
              Matrix.sub_apply, Real.norm_eq_abs]
            exact hN n hn i j
        _ = (Fintype.card V : ℝ≥0) * c.toNNReal := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hle : ‖X n - Y‖ ≤ (Fintype.card V : ℝ) * c := by
      have hco := (NNReal.coe_le_coe).2 hbd
      rwa [NNReal.coe_mul, Real.coe_toNNReal c hcpos.le, NNReal.coe_natCast] at hco
    have hfin : (Fintype.card V : ℝ) * c = ε / 2 := by
      rw [hc]
      field_simp
    rw [hfin] at hle
    linarith
  exact (Matrix.continuous_toReal_spectralRadius
    (V := V)).continuousAt.tendsto.comp hmat

open Polynomial in
open scoped BigOperators in
/-- **The component radius is invariant under a bijection of the blocks** preserving their
entries: if a bijection of `C` onto `C'` carries the entries of `M` on `C` to those of `M'` on
`C'`, the component radii agree. -/
theorem componentRadius_eq_of_equiv {V : Type*} {V' : Type*} [Fintype V] [DecidableEq V]
    [Fintype V'] [DecidableEq V'] (M : Matrix V V ℝ) (M' : Matrix V' V' ℝ) (C : Finset V)
    (C' : Finset V') (e : ↥C ≃ ↥C')
    (h : ∀ (i j : ↥C), M' (↑((e : ↥C → ↥C') i) : V') (↑((e : ↥C → ↥C') j) : V') = M (↑i : V) (↑j :
        V)) :
    M'.componentRadius C' = M.componentRadius C := by
  rw [Matrix.componentRadius_eq, Matrix.componentRadius_eq, Matrix.realRadius, Matrix.realRadius]
  congr 1
  refine Matrix.spectralRadius_eq_of_isRoot_charpoly_iff _ _ fun z hz => ?_
  rw [Matrix.isRoot_charpoly_blockOn_iff M' C' hz, Matrix.isRoot_charpoly_blockOn_iff M C hz]
  have hsub : Matrix.reindex e e ((M.submatrix (Subtype.val : C → V)
      (Subtype.val : C → V)).map Complex.ofReal) =
      (M'.submatrix (Subtype.val : C' → V') (Subtype.val : C' → V')).map Complex.ofReal := by
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.map_apply]
    rw [← h (e.symm i) (e.symm j), Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rw [← hsub, Matrix.charpoly_reindex]

/-- The component radius on `C`, read in `[0, ∞]`, is the spectral radius of the submatrix on
`C`. -/
theorem ofReal_componentRadius_submatrix {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (C : Finset V) :
    ENNReal.ofReal (Matrix.componentRadius A C) =
      spectralRadius ℂ
        ((A.submatrix ((↑) : C → V) ((↑) : C → V)).map Complex.ofReal) := by
  classical
  let M' : Matrix C C ℝ := A.submatrix ((↑) : C → V) ((↑) : C → V)
  have e : Matrix.componentRadius M' (Finset.univ : Finset C) = Matrix.componentRadius A C :=
    Matrix.componentRadius_eq_of_equiv A M' C Finset.univ
      (Equiv.subtypeUnivEquiv (fun _ => Finset.mem_univ _)).symm fun i j => rfl
  rw [← e, Matrix.ofReal_componentRadius, Finset.coe_univ, Matrix.blockOn_univ]

open scoped BigOperators in
/-- **A lower bound on a component radius from a positive test vector**: if `M ≥ 0`, `u > 0` on a
nonempty `C` and `c·u(R) ≤ Σ_{S∈C} M(R,S)·u(S)` at every `R ∈ C` with `c ≥ 0`, then
`c ≤ ρ_C(M)`. -/
theorem le_componentRadius_of_le_sum_comp {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}
    (hM : ∀ (i j : V), (0 : ℝ) ≤ M i j) {C : Finset V} (hC : C.Nonempty) {u : V → ℝ} {c : ℝ}
    (hu : ∀ T ∈ C, (0 : ℝ) < u T) (hc : (0 : ℝ) ≤ c)
    (hrow : ∀ R ∈ C, c * u R ≤ ∑ S ∈ C, M R S * u S) : c ≤ M.componentRadius C := by
  let M' : Matrix C C ℝ := fun i j => M i j
  have hne : Nonempty C := ⟨⟨hC.choose, hC.choose_spec⟩⟩
  have e : Matrix.componentRadius M' (Finset.univ : Finset C) = Matrix.componentRadius M C :=
    Matrix.componentRadius_eq_of_equiv M M' C Finset.univ (Equiv.subtypeUnivEquiv
      (fun _ => Finset.mem_univ _)).symm fun i j => rfl
  rw [← e, Matrix.componentRadius_eq, Finset.coe_univ, Matrix.blockOn_univ]
  refine Matrix.le_realRadius_of_le_mulVec (A := M') (fun i j => hM i j) (v := fun i => u i)
    (fun i => hu i i.2) hc fun i => ?_
  have h2 : M'.mulVec (fun j : C => u j) i = ∑ S ∈ C, M i S * u S :=
    Finset.sum_coe_sort C (fun S => M i S * u S)
  rw [h2]
  exact hrow i i.2

end

end Matrix

end

/-! ### Lower certificates along the powers -/

section

namespace Matrix

open Matrix in
open scoped BigOperators ENNReal in
/-- **A certificate transports along the powers.** If `r · v ≤ A ·ᵥ v` pointwise
for an entrywise-nonnegative `A`, then `A^k ·ᵥ v` satisfies the same inequality
at the same `r`. The matrix commutes with its own powers, so applying `A^k` to
the certificate inequality is all there is to it. -/
theorem mulVec_pow_certificate {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    {v : V → ℝ} {r : ℝ} (hA : ∀ (i j : V), (0 : ℝ) ≤ A i j) (h : ∀ (i : V), r * v i ≤ A.mulVec v i)
    (k : ℕ) (i : V) : r * (A ^ k).mulVec v i ≤ A.mulVec ((A ^ k).mulVec v) i := by
  have hcomm : A *ᵥ (A ^ k *ᵥ v) = A ^ k *ᵥ (A *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ((Commute.refl A).pow_right k).eq]
  rw [hcomm, ← Matrix.mulVec_const_mul (A ^ k) r v i]
  exact Matrix.mulVec_mono
    (fun a b => Matrix.pow_apply_nonneg hA k a b) h i

open Filter Topology in
open scoped ENNReal BigOperators in
/-- A nonnegative matrix with a positive eigenvector of eigenvalue `c ≥ 0` has radius `c`. -/
theorem realRadius_eq_of_mulVec_eq {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {A : Matrix V V ℝ} {v : V → ℝ} {c : ℝ} (hA : ∀ (i j : V), (0 : ℝ) ≤ A i j)
    (hv : ∀ (i : V), (0 : ℝ) < v i) (hc : (0 : ℝ) ≤ c) (h : ∀ (i : V), A.mulVec v i = c * v i) :
    A.realRadius = c :=
  le_antisymm (Matrix.realRadius_le_of_mulVec_le hA hv hc fun i => (h i).le)
    (Matrix.le_realRadius_of_le_mulVec hA hv hc fun i => (h i).ge)

open scoped BigOperators in
/-- A real square matrix has real spectral radius at most one exactly when its complex spectral
radius is at most one. -/
theorem realRadius_le_one_iff {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) :
    A.realRadius ≤ (1 : ℝ) ↔ spectralRadius ℂ (A.map Complex.ofReal) ≤ (1 : ENNReal) := by
  simpa using A.realRadius_le_iff_spectralRadius_le zero_le_one

open scoped BigOperators in
/-- **Some coordinate ratio is at most the radius** (Collatz–Wielandt): for an entrywise
nonnegative matrix on a nonempty index type and `v > 0`, some `i` has `(A v)_i / v_i ≤ ρ(A)`. -/
theorem exists_mulVec_div_le_realRadius {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {A : Matrix V V ℝ} (hA : ∀ (i j : V), (0 : ℝ) ≤ A i j) {v : V → ℝ}
    (hv : ∀ (i : V), (0 : ℝ) < v i) : ∃ i, A.mulVec v i / v i ≤ A.realRadius := by
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min fun i => A.mulVec v i / v i
  have h0 : 0 ≤ A.mulVec v i₀ / v i₀ :=
    div_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (hA i₀ j) (hv j).le) (hv i₀).le
  exact ⟨i₀, le_realRadius_of_le_mulVec hA hv h0 fun i => (le_div_iff₀ (hv i)).1 (hi₀ i)⟩

open scoped BigOperators in
/-- **Some coordinate ratio is at least the radius** (Collatz–Wielandt): for an entrywise
nonnegative matrix on a nonempty index type and `v > 0`, some `i` has `ρ(A) ≤ (A v)_i / v_i`. -/
theorem exists_realRadius_le_mulVec_div {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {A : Matrix V V ℝ} (hA : ∀ (i j : V), (0 : ℝ) ≤ A i j) {v : V → ℝ}
    (hv : ∀ (i : V), (0 : ℝ) < v i) : ∃ i, A.realRadius ≤ A.mulVec v i / v i := by
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i => A.mulVec v i / v i
  have h0 : 0 ≤ A.mulVec v i₀ / v i₀ :=
    div_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (hA i₀ j) (hv j).le) (hv i₀).le
  exact ⟨i₀, realRadius_le_of_mulVec_le hA hv h0 fun i => (div_le_iff₀ (hv i)).1 (hi₀ i)⟩

open scoped BigOperators in
/-- The real spectral radius of an entrywise nonnegative matrix scales with a positive factor. -/
theorem realRadius_smul_of_nonneg {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {c : ℝ} (hc : 0 < c) : realRadius (c • A) = c * realRadius A := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [realRadius_eq_zero_of_isEmpty, realRadius_eq_zero_of_isEmpty, mul_zero]
  · rw [realRadius, realRadius, spectralRadius_smul hA hc, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hc.le]

end Matrix

end

section

namespace Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **A principal block's radius is at most the whole matrix's**, for a nonnegative matrix. -/
theorem componentRadius_le_realRadius {M : Matrix V V ℝ} (hM : ∀ i j, 0 ≤ M i j)
    (C : Finset V) : M.componentRadius C ≤ M.realRadius := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [componentRadius_eq, realRadius_eq_zero_of_isEmpty, realRadius_eq_zero_of_isEmpty]
  · rw [componentRadius_eq]
    exact realRadius_mono (blockOn_nonneg hM _) (blockOn_le hM _)

end Matrix

end
