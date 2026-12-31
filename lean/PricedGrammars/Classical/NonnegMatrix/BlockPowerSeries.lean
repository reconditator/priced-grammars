/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import PricedGrammars.Classical.NonnegMatrix.Reachability
public import PricedGrammars.Classical.NonnegMatrix.RealRadius
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.NonnegMatrix.AffineCertificate
import PricedGrammars.Classical.NonnegMatrix.BlockTriangular
import PricedGrammars.Classical.NonnegMatrix.SingletonBlockRadius

/-!
# Powers of a nonnegative block on a forward-closed set, and their power series against a
  nonnegative vector

For a nonnegative square matrix `A` and a set `C` of indices closed under the matrix's own edges (no
positive entry leaves it), the powers of the zero-padded principal block on `C` agree, on rows
inside `C`, with the powers of `A` itself: the padding is invisible to walks that start inside the
set. On that basis, for a nonnegative vector `b`, the module studies the series `Σ_n z^n·(A^n·b)_i`
at an index of `C` and a nonnegative argument `z`. The series converges strictly below the
reciprocal of the radius of the principal block on `C`, and its convergence at an index that reaches
the whole block, when every index of the block reaches the vector, caps that radius from above — the
two halves of a Cauchy–Hadamard reading of the block's radius.

The convergent half is the Neumann series of the scaled block; the divergent half is a
Collatz–Wielandt bound: the sums of the series form a positive vector on the block that the scaled
block does not expand, so the radius is at most the reciprocal of the argument. A cycle inside the
set forces the radius to be positive, because a summable series of scaled powers cannot keep a
diagonal entry above one.

For a complex matrix the module also defines the principal submatrix of its `d`-th power on a
finite set of coordinates, indexed by that set, used where the Perron theory of a class block is
read through the block's own index type.

## Main definitions

* `Matrix.gradeBlockC` — the restriction of the `d`-th power of a complex matrix
  `U` to a finite set `C` of coordinates, indexed by `C` itself rather than zero-padded.

## Main results

### Powers of the block on a forward-closed set

* `Matrix.pow_blockOn_apply_of_forwardClosed` — for entrywise-nonnegative `M` and
  a forward-closed set `S`, every power of the padded block `Matrix.blockOn M S` agrees with the
  same power of `M` on every row indexed in `S`.
* `Matrix.gradeBlockC_apply` — the entries of the restricted power.
* `Matrix.pow_mulVec_blockOn` — the same agreement for the action of the powers on a
  vector, at a row inside a forward-closed `Finset`.

* `Matrix.pow_mulVec_eq_of_forall_mem` — two real matrices, of any sign, that agree on the rows of a
  set the first does not leave have powers acting alike on that set, on vectors that agree there.

### The power series against a nonnegative vector

* `Matrix.summable_mul_pow_mulVec_of_componentRadius` — convergence strictly below the reciprocal of
  the
  block's radius.
* `Matrix.summable_pow_mulVec_of_pow_pos` — convergence propagates along the matrix's
  reachability.
* `Matrix.mul_componentRadius_le_one` — convergence at a start that reaches the whole
  block, with the vector reachable from every index, caps the block's radius.
* `Matrix.componentRadius_pos_of_pow_pos` — a cycle inside a forward-closed set forces a
  positive block radius.
* `Matrix.summable_sum_pow_apply_iff_realRadius_lt_one` — for a nonnegative matrix whose powers
  reach every index from a row `s`, the row sums `Σ_j (A^k)(s, j)` are summable in `k` exactly when
  the real spectral radius of the whole matrix is below one.

### Radii of principal blocks

* `Matrix.componentRadius_singleton` — for a nonnegative matrix the radius of the singleton block
  `{R}` is the self-entry `M R R`.
* `Matrix.componentRadius_lt_one_of_spectralRadius_lt_one` — for a nonnegative matrix of spectral
  radius below one, every principal block has radius below one.

## Modeling decisions

* **The block is the zero-padded principal block** `Matrix.blockOn`, and its radius is
  `Matrix.componentRadius`, the real spectral radius of that block. Forward-closedness is
  `Matrix.ForwardClosed`: a positive entry from a member of the set lands in the set. The
  agreement of powers above means no restriction to a subtype is needed for the power series; the
  reading of the radius in `[0, ∞]` is `Matrix.ofReal_componentRadius` (module
  `PricedGrammars.Classical.NonnegMatrix.RealRadius`).
* **The restricted complex power is subtype-indexed, not zero-padded**, because the Perron theory
  of nonnegative matrices (irreducibility, the positive eigenvector, the spectral radius) is
  stated for a matrix on its own index type, while a padded block of a proper set has zero rows off
  the set. `Matrix.pow_blockOn_apply_of_forwardClosed` together with
  `Matrix.pow_submatrix_eq_pow_blockOn` is the bridge between the two readings.
* **The vector plays the role of an exit vector.** The divergent half asks that every index of the
  block reach the vector in finitely many steps (`0 < (A^k·b)_i` for some `k`), which is what makes
  the sums strictly positive there; without it the sums can vanish and the Collatz–Wielandt bound
  is empty.
* **The argument is a real number**, not a complex one: only the real power series is used, and
  the radius is read through `ENNReal.ofReal`.

## Scope

* The results on the powers and the series of the padded block need the matrix entrywise nonnegative
  and the set forward-closed; they speak only about rows indexed inside the set.
* No statement here identifies the growth rate of `(A^n·b)_i` with the block's radius: the two
  halves are stated as convergence and as a bound on the radius, and the identification is left to
  the caller who combines them.
* Nothing here produces a Perron eigenvector, an eigenvalue or a normal form, and nothing is said
  about periodicity or about the behaviour of the series at the reciprocal of the radius itself,
  except the unscaled row sums of the whole matrix at a row reaching every index
  (`Matrix.summable_sum_pow_apply_iff_realRadius_lt_one`), which diverge at radius one.
* `Matrix.gradeBlockC` is a definition with its unfolding only; no spectral,
  irreducibility or primitivity statement about it is made, and nothing here assumes or derives a
  period or a cyclic class, and `C` is an arbitrary finite set of coordinates.

## References

* E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer, 1981, ch. 1.

## Tags

nonnegative matrix, principal block, forward-closed set, spectral radius, Neumann series,
Collatz–Wielandt

-/

@[expose] public section
section ForwardClosedPowers

open scoped BigOperators ENNReal Matrix

namespace Matrix


variable {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}

/-! ### 1 — powers do not see the padding of a forward-closed block -/

/-- **Zero padding is invisible to the powers, on a forward-closed set.** Starting inside a set no
edge leaves, every walk of the padded block is a walk of the matrix and conversely. Here `M` has
nonnegative entries. -/
theorem pow_blockOn_apply_of_forwardClosed {M : Matrix V V ℝ} {S : Set V}
    (hM : ∀ i j, 0 ≤ M i j) (hS : Matrix.ForwardClosed M S) :
    ∀ (k : ℕ) {i : V}, i ∈ S → ∀ j : V, (Matrix.blockOn M S ^ k) i j = (M ^ k) i j := by
  intro k
  induction k with
  | zero => intro i _ j; rw [pow_zero, pow_zero]
  | succ k ih =>
      intro i hi j
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [ih hi v]
      by_cases hv : v ∈ S
      · by_cases hj : j ∈ S
        · rw [Matrix.blockOn_of_mem hv hj]
        · have hzero : M v j = 0 :=
            le_antisymm (not_lt.mp fun h => hj (hS v hv j h)) (hM v j)
          rw [Matrix.blockOn_of_notMem_right hj, hzero]
      · have hzero : (M ^ k) i v = 0 := by
          refine le_antisymm (not_lt.mp fun h => hv ?_) (Matrix.pow_apply_nonneg hM k i v)
          exact Matrix.ForwardClosed.mem_of_pow_pos hM hS k hi h
        rw [hzero, zero_mul, zero_mul]

/-! ### 2 — the restricted power of a complex matrix -/

/-- **The restricted `d`-th power**: `U ^ d` read on a finite set of coordinates and indexed by
that set. -/
def gradeBlockC (U : Matrix V V ℂ) (C : Finset V) (d : ℕ) :
    Matrix {x // x ∈ C} {x // x ∈ C} ℂ :=
  (U ^ d).submatrix ((↑) : {x // x ∈ C} → V) ((↑) : {x // x ∈ C} → V)

/-- The entries of the restricted power are those of `U ^ d` at the same coordinates. -/
@[simp] theorem gradeBlockC_apply (U : Matrix V V ℂ) (C : Finset V) (d : ℕ)
    (T S : {x // x ∈ C}) : gradeBlockC U C d T S = (U ^ d) ↑T ↑S := rfl

end Matrix

namespace Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For a matrix with nonnegative entries, inside a forward-closed set the powers of the block act
on a vector as the powers of the matrix do. -/
lemma pow_mulVec_blockOn {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) {C : Finset V}
    (hfc : A.ForwardClosed (C : Set V)) (b : V → ℝ) (n : ℕ) {i : V} (hi : i ∈ C) :
    ((A.blockOn (C : Set V)) ^ n *ᵥ b) i = (A ^ n *ᵥ b) i := by
  have hrow : ∀ j, (A.blockOn (C : Set V) ^ n) i j = (A ^ n) i j := fun j =>
    Matrix.pow_blockOn_apply_of_forwardClosed hA hfc n (Finset.mem_coe.2 hi) j
  simp [Matrix.mulVec, dotProduct, hrow]

end Matrix

end ForwardClosedPowers

section PowerSeriesAgainstVector

open scoped BigOperators ENNReal

open Matrix

namespace Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Below the reciprocal of the block's radius the power series converges**, at every index of a
forward-closed set. Here the series is `Σ_n z^n·(A^n·b)_i`, `A` has nonnegative entries and `z ≥ 0`.
-/
theorem summable_mul_pow_mulVec_of_componentRadius {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) {C :
    Finset V}
    (hfc : A.ForwardClosed (C : Set V)) (b : V → ℝ) {z : ℝ} (hz : 0 ≤ z)
    (hlt : z * componentRadius A C < 1) {i : V} (hi : i ∈ C) :
    Summable fun n : ℕ => z ^ n * (A ^ n *ᵥ b) i := by
  have : Nonempty V := ⟨i⟩
  have hN : ∀ x y : V, 0 ≤ A.blockOn (C : Set V) x y := fun x y => by
    by_cases hx : x ∈ (C : Set V)
    · by_cases hy : y ∈ (C : Set V)
      · rw [Matrix.blockOn_of_mem hx hy]; exact hA x y
      · rw [Matrix.blockOn_of_notMem_right hy]
    · rw [Matrix.blockOn_of_notMem_left hx]
  have hsr : spectralRadius ℂ ((z • A.blockOn (C : Set V)).map Complex.ofReal) < 1 := by
    refine lt_of_le_of_lt (Matrix.spectralRadius_le_mul_of_entrywise_le (c := z)
      (fun x y => by simpa using mul_nonneg hz (hN x y)) hN (fun x y => by simp)) ?_
    rw [← ofReal_componentRadius, ← ENNReal.ofReal_mul hz]
    exact ENNReal.ofReal_lt_one.2 hlt
  have hstep : ∀ n : ℕ,
      ((z • A.blockOn (C : Set V)) ^ n *ᵥ b) i = z ^ n * (A ^ n *ᵥ b) i := by
    intro n
    rw [smul_pow, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
      pow_mulVec_blockOn hA hfc b n hi]
  exact (Matrix.summable_pow_mulVec_of_spectralRadius_lt_one hsr b i).congr hstep

/-- Convergence of the power series propagates along the matrix's reachability. Here the series is
`Σ_n z^n·(A^n·b)_i`, `A` has nonnegative entries, `b ≥ 0` and `z > 0`. -/
theorem summable_pow_mulVec_of_pow_pos {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) {b : V → ℝ}
    (hb : ∀ j, 0 ≤ b j) {z : ℝ} (hz : 0 < z) {s i : V} {k : ℕ} (hk : 0 < (A ^ k) s i)
    (hsum : Summable fun n : ℕ => z ^ n * (A ^ n *ᵥ b) s) :
    Summable fun n : ℕ => z ^ n * (A ^ n *ᵥ b) i := by
  have hpow : ∀ (m : ℕ) (x : V), 0 ≤ (A ^ m *ᵥ b) x := fun m x =>
    Matrix.mulVec_nonneg (fun a c => Matrix.pow_apply_nonneg hA m a c) hb x
  have hcpos : 0 < z ^ k * (A ^ k) s i := mul_pos (pow_pos hz k) hk
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (pow_nonneg hz.le n) (hpow n i))
    (fun n => ?_) (((summable_nat_add_iff k).2 hsum).mul_left (z ^ k * (A ^ k) s i)⁻¹)
  have hge : (A ^ k) s i * (A ^ n *ᵥ b) i ≤ (A ^ (k + n) *ᵥ b) s := by
    rw [Matrix.mulVec_pow_add A b k n s]
    exact Finset.single_le_sum
      (fun j _ => mul_nonneg (Matrix.pow_apply_nonneg hA k s j) (hpow n j)) (Finset.mem_univ i)
  have hkey : (z ^ k * (A ^ k) s i)⁻¹ * (z ^ (k + n) * ((A ^ k) s i * (A ^ n *ᵥ b) i))
      = z ^ n * (A ^ n *ᵥ b) i := by
    field_simp [pow_add]
    ring
  calc z ^ n * (A ^ n *ᵥ b) i
      = (z ^ k * (A ^ k) s i)⁻¹ * (z ^ (k + n) * ((A ^ k) s i * (A ^ n *ᵥ b) i)) := hkey.symm
    _ ≤ (z ^ k * (A ^ k) s i)⁻¹ * (z ^ (k + n) * (A ^ (k + n) *ᵥ b) s) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hge (pow_nonneg hz.le _)) (inv_nonneg.2 hcpos.le)
    _ = (z ^ k * (A ^ k) s i)⁻¹ * (z ^ (n + k) * (A ^ (n + k) *ᵥ b) s) := by
        rw [Nat.add_comm k n]

/-- **Convergence of the power series at a start that reaches the whole block caps the block's
radius.** Here `A` has nonnegative entries, the block's set is forward-closed, every index of it
reaches the nonnegative vector `b`, and the argument is positive. -/
theorem mul_componentRadius_le_one {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) {C : Finset V}
    (hfc : A.ForwardClosed (C : Set V)) {b : V → ℝ} (hb : ∀ j, 0 ≤ b j) {z : ℝ} (hz : 0 < z)
    {s : V} (hreach : ∀ i ∈ C, ∃ k : ℕ, 0 < (A ^ k) s i)
    (hexit : ∀ i ∈ C, ∃ k : ℕ, 0 < (A ^ k *ᵥ b) i)
    (hsum : Summable fun n : ℕ => z ^ n * (A ^ n *ᵥ b) s) :
    z * componentRadius A C ≤ 1 := by
  classical
  have : Nonempty V := ⟨s⟩
  have hpow : ∀ (m : ℕ) (x : V), 0 ≤ (A ^ m *ᵥ b) x := fun m x =>
    Matrix.mulVec_nonneg (fun a c => Matrix.pow_apply_nonneg hA m a c) hb x
  have hN : ∀ x y : V, 0 ≤ A.blockOn (C : Set V) x y := fun x y => by
    by_cases hx : x ∈ (C : Set V)
    · by_cases hy : y ∈ (C : Set V)
      · rw [Matrix.blockOn_of_mem hx hy]; exact hA x y
      · rw [Matrix.blockOn_of_notMem_right hy]
    · rw [Matrix.blockOn_of_notMem_left hx]
  have hsumC : ∀ i ∈ C, Summable fun n : ℕ => z ^ n * (A ^ n *ᵥ b) i := by
    intro i hi
    obtain ⟨k, hk⟩ := hreach i hi
    exact summable_pow_mulVec_of_pow_pos hA hb hz hk hsum
  have hout : ∀ {i : V}, i ∈ C → ∀ j : V, j ∉ C → A i j = 0 := by
    intro i hi j hj
    rcases lt_or_eq_of_le (hA i j) with h | h
    · exact absurd (hfc i (Finset.mem_coe.2 hi) j h) (by simpa using hj)
    · exact h.symm
  set y : V → ℝ := fun i => if i ∈ C then ∑' n : ℕ, z ^ n * (A ^ n *ᵥ b) i else 1 with hydef
  have hymem : ∀ i ∈ C, y i = ∑' n : ℕ, z ^ n * (A ^ n *ᵥ b) i := fun i hi => if_pos hi
  have hypos : ∀ i, 0 < y i := by
    intro i
    by_cases hi : i ∈ C
    · rw [hymem i hi]
      obtain ⟨k, hk⟩ := hexit i hi
      exact lt_of_lt_of_le (mul_pos (pow_pos hz k) hk)
        ((hsumC i hi).le_tsum k fun n _ => mul_nonneg (pow_nonneg hz.le n) (hpow n i))
    · rw [hydef]; simp [hi]
  have hsub : ∀ i, (A.blockOn (C : Set V) *ᵥ y) i ≤ z⁻¹ * y i := by
    intro i
    by_cases hi : i ∈ C
    · have hrow : (A.blockOn (C : Set V) *ᵥ y) i
          = ∑ j, A i j * ∑' n : ℕ, z ^ n * (A ^ n *ᵥ b) j := by
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j ∈ C
        · rw [Matrix.blockOn_of_mem (Finset.mem_coe.2 hi) (Finset.mem_coe.2 hj), hymem j hj]
          rfl
        · rw [Matrix.blockOn_of_notMem_right (by simpa using hj), hout hi j hj, zero_mul, zero_mul]
      have hsj : ∀ j : V, Summable fun n : ℕ => A i j * (z ^ n * (A ^ n *ᵥ b) j) := by
        intro j
        by_cases hj : j ∈ C
        · exact (hsumC j hj).mul_left _
        · simp [hout hi j hj]
      have hswap : ∑ j, A i j * ∑' n : ℕ, z ^ n * (A ^ n *ᵥ b) j
          = ∑' n : ℕ, z ^ n * (A ^ (1 + n) *ᵥ b) i := by
        rw [Finset.sum_congr rfl fun j _ => (tsum_mul_left (a := A i j)).symm,
          ← Summable.tsum_finsetSum fun j _ => hsj j]
        refine tsum_congr fun n => ?_
        rw [Matrix.mulVec_pow_add A b 1 n i, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [pow_one]; ring
      have hsplit : y i = b i + z * ∑' n : ℕ, z ^ n * (A ^ (1 + n) *ᵥ b) i := by
        rw [hymem i hi, (hsumC i hi).tsum_eq_zero_add]
        congr 1
        · simp
        · rw [← tsum_mul_left]
          refine tsum_congr fun n => ?_
          rw [Nat.add_comm n 1]
          ring
      rw [hrow, hswap]
      have hz' : (0 : ℝ) < z := hz
      rw [hsplit]
      have : z * ∑' n : ℕ, z ^ n * (A ^ (1 + n) *ᵥ b) i
          ≤ b i + z * ∑' n : ℕ, z ^ n * (A ^ (1 + n) *ᵥ b) i := by linarith [hb i]
      calc ∑' n : ℕ, z ^ n * (A ^ (1 + n) *ᵥ b) i
          = z⁻¹ * (z * ∑' n : ℕ, z ^ n * (A ^ (1 + n) *ᵥ b) i) := by
            field_simp
        _ ≤ z⁻¹ * (b i + z * ∑' n : ℕ, z ^ n * (A ^ (1 + n) *ᵥ b) i) :=
            mul_le_mul_of_nonneg_left this (inv_nonneg.2 hz'.le)
    · have hzero : (A.blockOn (C : Set V) *ᵥ y) i = 0 := by
        simp [Matrix.mulVec, dotProduct,
          Matrix.blockOn_of_notMem_left (show i ∉ (C : Set V) by simpa using hi)]
      rw [hzero]
      exact (mul_pos (inv_pos.2 hz) (hypos i)).le
  have hrad := Matrix.spectralRadius_le_of_mulVec_le hN hypos (inv_nonneg.2 hz.le) hsub
  rw [← ofReal_componentRadius] at hrad
  have hle : componentRadius A C ≤ z⁻¹ :=
    (ENNReal.ofReal_le_ofReal_iff (inv_nonneg.2 hz.le)).1 hrad
  calc z * componentRadius A C ≤ z * z⁻¹ := mul_le_mul_of_nonneg_left hle hz.le
    _ = 1 := mul_inv_cancel₀ hz.ne'

/-- **A cycle inside a forward-closed set forces a positive block radius.** Here `A` has nonnegative
entries. -/
theorem componentRadius_pos_of_pow_pos {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) {C : Finset V}
    (hfc : A.ForwardClosed (C : Set V)) {i : V} (hi : i ∈ C) {k : ℕ} (hk : k ≠ 0)
    (hpos : 0 < (A ^ k) i i) : 0 < componentRadius A C := by
  have : Nonempty V := ⟨i⟩
  set N := A.blockOn (C : Set V) with hNdef
  have hN : ∀ x y : V, 0 ≤ N x y := fun x y => by
    by_cases hx : x ∈ (C : Set V)
    · by_cases hy : y ∈ (C : Set V)
      · rw [hNdef, Matrix.blockOn_of_mem hx hy]; exact hA x y
      · rw [hNdef, Matrix.blockOn_of_notMem_right hy]
    · rw [hNdef, Matrix.blockOn_of_notMem_left hx]
  have hzN : ∀ z : ℝ, 0 ≤ z → ∀ x y : V, 0 ≤ (z • N) x y := fun z hz x y => by
    simpa using mul_nonneg hz (hN x y)
  have hc : 0 < (N ^ k) i i := by
    rw [hNdef, Matrix.pow_blockOn_apply_of_forwardClosed hA hfc k
      (Finset.mem_coe.2 hi) i]
    exact hpos
  by_contra hcon
  have hzero : componentRadius A C = 0 :=
    le_antisymm (not_lt.1 hcon) ENNReal.toReal_nonneg
  set z : ℝ := max 1 (2 / (N ^ k) i i) with hzdef
  have hz1 : (1 : ℝ) ≤ z := le_max_left _ _
  have hz0 : (0 : ℝ) < z := lt_of_lt_of_le one_pos hz1
  have hzk : 1 < z ^ k * (N ^ k) i i := by
    have h1 : 2 / (N ^ k) i i ≤ z := le_max_right _ _
    have h2 : z ≤ z ^ k := by
      calc z = z ^ 1 := (pow_one z).symm
        _ ≤ z ^ k := pow_le_pow_right₀ hz1 (Nat.one_le_iff_ne_zero.2 hk)
    have h4 := mul_le_mul_of_nonneg_right (h1.trans h2) hc.le
    rw [div_mul_cancel₀ 2 hc.ne'] at h4
    linarith
  have hsr : spectralRadius ℂ ((z • N).map Complex.ofReal) < 1 := by
    refine lt_of_le_of_lt (Matrix.spectralRadius_le_mul_of_entrywise_le (c := z)
      (hzN z hz0.le) hN (fun x y => by simp)) ?_
    rw [← ofReal_componentRadius, hzero, ENNReal.ofReal_zero, mul_zero]
    exact zero_lt_one
  have hsum : Summable fun m : ℕ => ((z • N) ^ m) i i :=
    (Matrix.spectralRadius_lt_one_iff_summable_pow_apply (hzN z hz0.le)).1 hsr i i
  have hentry : ∀ m : ℕ, ((z • N) ^ m) i i = z ^ m * (N ^ m) i i := by
    intro m; rw [smul_pow]; simp
  have hchain : ∀ m : ℕ, (N ^ k) i i ^ m ≤ (N ^ (k * m)) i i := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        have hkm : N ^ (k * (m + 1)) = N ^ (k * m) * N ^ k := by
          rw [← pow_add, Nat.mul_succ]
        rw [hkm, Matrix.mul_apply, pow_succ]
        exact le_trans (mul_le_mul_of_nonneg_right ih hc.le) (Finset.single_le_sum
          (fun j _ => mul_nonneg (Matrix.pow_apply_nonneg hN (k * m) i j)
            (Matrix.pow_apply_nonneg hN k j i)) (Finset.mem_univ i))
  have hone : ∀ m : ℕ, (1 : ℝ) ≤ ((z • N) ^ (k * m)) i i := by
    intro m
    rw [hentry]
    calc (1 : ℝ) ≤ (z ^ k * (N ^ k) i i) ^ m := one_le_pow₀ hzk.le
      _ = (z ^ k) ^ m * ((N ^ k) i i) ^ m := mul_pow _ _ _
      _ ≤ z ^ (k * m) * (N ^ (k * m)) i i := by
          rw [← pow_mul]
          exact mul_le_mul_of_nonneg_left (hchain m) (pow_nonneg hz0.le _)
  have htend : Filter.Tendsto (fun m : ℕ => ((z • N) ^ (k * m)) i i) Filter.atTop (nhds 0) := by
    refine hsum.tendsto_atTop_zero.comp (Filter.tendsto_atTop_atTop.2 fun b => ⟨b, fun m hm => ?_⟩)
    exact le_trans hm (Nat.le_mul_of_pos_left m (Nat.pos_of_ne_zero hk))
  exact absurd (ge_of_tendsto' htend hone) (by norm_num)

/-- The radius of the singleton block `{R}` of a nonnegative matrix is the self-entry `M(R,R)`. -/
theorem componentRadius_singleton {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}
    (hM : ∀ (i j : V), (0 : ℝ) ≤ M i j) (R : V) : Matrix.componentRadius M {R} = M
    R R := by
  have : Nonempty V := ⟨R⟩
  rw [componentRadius_eq, realRadius, Finset.coe_singleton,
    Matrix.spectralRadius_blockOn_singleton hM R, ENNReal.toReal_ofReal (hM R R)]

/-- **A subcritical nonnegative matrix has every principal block strictly below one.** A
principal block never has the larger radius, so no block statement needs a certificate of its
own: the radius of the whole matrix already bounds it. -/
theorem componentRadius_lt_one_of_spectralRadius_lt_one {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : ∀ (i j : V), (0 : ℝ) ≤ M i j)
    (hrho : spectralRadius ℂ (M.map Complex.ofReal) < (1 : ENNReal)) (C : Finset V) :
    Matrix.componentRadius M C < (1 : ℝ) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [componentRadius_eq, realRadius, spectrum.SpectralRadius.of_subsingleton,
      ENNReal.toReal_zero]
    exact zero_lt_one
  · have hblock : spectralRadius ℂ ((M.blockOn (C : Set V)).map Complex.ofReal) < 1 :=
      lt_of_le_of_lt (Matrix.spectralRadius_blockOn_le hM _) hrho
    rw [componentRadius_eq, realRadius, ← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal (ne_top_of_lt hblock) ENNReal.one_ne_top).mpr hblock

/-- **The expected-size criterion at a reaching row.** For a nonnegative matrix `A` and an index
`s` from which every index is reached by some power of `A`, the row sums of the powers of `A` at
`s` are summable exactly when the real spectral radius of `A` is below one. -/
theorem summable_sum_pow_apply_iff_realRadius_lt_one {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : ∀ (i j : V), (0 : ℝ) ≤ A i j) {s : V}
    (hs : ∀ (i : V), ∃ k, (0 : ℝ) < (A ^ k) s i) : (Summable fun k ↦ ∑ j, (A ^ k) s j) ↔
    A.realRadius < (1 : ℝ) := by
  have : Nonempty V := ⟨s⟩
  constructor
  · intro hsum
    rw [realRadius_lt_one_iff, spectralRadius_lt_one_iff_summable_pow_apply hA]
    intro i j
    obtain ⟨k, hk⟩ := hs i
    have hrow : Summable fun n : ℕ => (1 : ℝ) ^ n * ((A ^ n) *ᵥ (1 : V → ℝ)) s := by
      simpa [mulVec, dotProduct] using hsum
    have hi := summable_pow_mulVec_of_pow_pos hA (b := 1) (fun _ => zero_le_one) one_pos hk hrow
    refine Summable.of_nonneg_of_le (fun n => pow_apply_nonneg hA n i j) (fun n => ?_) hi
    simp only [one_pow, one_mul, mulVec, dotProduct, Pi.one_apply, mul_one]
    exact Finset.single_le_sum (fun l _ => pow_apply_nonneg hA n i l) (Finset.mem_univ j)
  · intro h
    exact summable_sum fun j _ => summable_pow_apply_of_realRadius_lt_one h s j

end Matrix

end PowerSeriesAgainstVector

namespace Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The powers of a matrix act on a set of indices it does not leave as those of any matrix agreeing
with it there, on vectors that agree there. -/
theorem pow_mulVec_eq_of_forall_mem {A A' : Matrix V V ℝ} {d d' : V → ℝ} {U : Set V}
    (hA : ∀ T ∈ U, ∀ S, A T S = A' T S) (hcl : ∀ T ∈ U, ∀ S, S ∉ U → A T S = 0)
    (hd : ∀ T ∈ U, d T = d' T) (k : ℕ) : ∀ T ∈ U, ((A ^ k) *ᵥ d) T = ((A' ^ k) *ᵥ d') T := by
  induction k with
  | zero => intro T hT; simpa using hd T hT
  | succ k ih =>
    intro T hT
    rw [pow_succ', pow_succ', ← mulVec_mulVec, ← mulVec_mulVec]
    refine Finset.sum_congr rfl fun S _ => ?_
    change A T S * _ = A' T S * _
    by_cases hS : S ∈ U
    · rw [hA T hT S, ih S hS]
    · rw [← hA T hT S, hcl T hT S hS, zero_mul, zero_mul]

end Matrix
