/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
import Mathlib.Data.Matrix.Basic

/-!
# The reachability digraph of a nonnegative matrix, and its principal blocks

A square real matrix carries a digraph on its index type: an edge `i → j` for each strictly
positive entry `A i j`. This file sets up that digraph — reachability, descendants,
forward-closed sets, ancestors — together with the principal blocks of `A`, and records the
dictionary between the digraph and mathlib's `Matrix.IsIrreducible`. Nothing here is analytic; most
results assume nonnegative entries (`∀ i j, 0 ≤ A i j`), which keeps a sum of products from
cancelling.

## Main definitions

* `Matrix.Reachable A i j` — a **nonempty** path of the digraph runs from `i` to
  `j`, i.e. `0 < (A^k) i j` for some `k > 0`.
* `Matrix.desc A C`, `Matrix.amplified A C` — the states reachable from `C`, and
  `C` together with them.
* `Matrix.anc A C`, `Matrix.divergent A C` — the states that reach `C` (its ancestors), and
  the divergent set `C ∪ anc A C`: the mirror images of `Matrix.desc` and `Matrix.amplified`.
* `Matrix.StronglyConnectedOn A S` — every ordered pair drawn from `S`, the
  diagonal included, is joined by a nonempty path.
* `Matrix.ForwardClosed A S` — no edge leaves `S`.
* `Matrix.blockOn A S` — the principal submatrix on `S`, zero-padded to the full
  index type rather than reindexed by a subtype.

## Main results

* `Matrix.Reachable.trans` — for a nonnegative matrix, paths concatenate.
* `Matrix.isIrreducible_iff_stronglyConnectedOn_univ` — for a nonnegative matrix,
  irreducibility is strong connectivity of everything.
* `Matrix.IsIrreducible.exists_pow_pos` — irreducibility gives, for every `i, j`, a power with a
  positive `(i, j)` entry.
* `Matrix.forwardClosed_amplified`, `Matrix.ForwardClosed.amplified_subset` — for a
  nonnegative matrix, `amplified A C` is the smallest forward-closed set containing `C`.
* `Matrix.blockOn_blockOn` — blocks compose: `(A on S) on T = A on (S ∩ T)`;
  `Matrix.blockOn_blockOn_of_subset` — for `T ⊆ S`, `(A on S) on T = A on T`.
* `Matrix.mem_of_reachable_blockOn` — for a nonnegative matrix, reachability inside a principal
  block never leaves its index set.
* `Matrix.blockOn_le_blockOn`, `Matrix.blockOn_nonneg_of_nonneg_on` — an entrywise inequality
  (or nonnegativity) holding on `C × C` passes to the principal blocks on `C`.
* `Matrix.pow_apply_eq_zero_of_row_eq_zero` — a vanishing row of `A` vanishes in every positive
  power of `A`.
* `Matrix.blockOn_mulVec_apply_of_mem` — at an index of `C`, the zero-padded block on `C` applied
  to a vector reads the vector on `C` only.
* `Matrix.blockOn_mulVec_indicator_of_mem` — at an index of `N`, the block on `N` and the matrix act
  alike on a vector that vanishes off `N`.
* `Matrix.not_reachable_of_subsingleton`, `Matrix.not_isIrreducible_of_subsingleton` — on an index
  type with at most one element, `A i i = 0` leaves no nonempty path from `i` to `i`, and `A` is not
  irreducible; `Matrix.not_reachable_blockOn_singleton` — for any `A` with `A i i = 0` the principal
  block on `{i}` has no nonempty path from `i` to `i`.
* `Matrix.pow_mulVec_apply_eq_of_forwardClosed` — for `A ≥ 0`, a vector fixed by `A` on a
  forward-closed set is fixed there by every power.
* `Matrix.mulVec_apply_eq_blockOn_mulVec_add`, `Matrix.blockOn_mulVec_add_eq_of_mulVec_eq` — a row
  of `M x` split along a set, and the equation of a fixed vector of `M` read on a set.
* `Matrix.vecMul_blockOn_ite_eq_self`, `Matrix.mulVec_blockOn_ite_eq_self` — a vector fixed on
  `C` from the left or the right, extended by zero, is fixed by the block on `C`.

## Modeling decisions

* Paths are read off positive entries of powers: `Reachable A i j` is
  `∃ k, 0 < k ∧ 0 < (A ^ k) i j`. The path must be nonempty, so `Reachable A i i` says that `i`
  lies on a cycle and is not automatic; for a matrix with negative entries the definition is
  still well formed but no longer means "a path exists". In the same way a state of `C` lies in
  `anc A C` only when it reaches `C` by a nonempty path, while `divergent` contains `C` outright;
  both sets are defined for any real matrix.
* `Matrix.StronglyConnectedOn` includes the diagonal, so a strongly connected set has every
  state on a cycle; a single state with no loop is not strongly connected.
* A principal block is a matrix on the *same* index type, zero outside `S × S`, rather than
  `A.submatrix (↑) (↑)` on a subtype. This keeps every block of every set in one type, so
  blocks of blocks and inequalities between them need no transport along a reindexing. Zero
  padding does not change the powers on the block — see `Matrix.pow_submatrix_eq_pow_blockOn` in
  `PricedGrammars.Classical.NonnegMatrix.BlockClass`.

## Scope

* No spectral statement is made here.
* Concatenation, forward closure and the irreducibility dictionary assume nonnegative entries;
  they are not claimed for signed matrices.
* No theorem about `Matrix.anc` or `Matrix.divergent` is stated: neither the duality with
  `Matrix.amplified` under reversal of the arrows nor any spectral statement.
* No bound on path lengths is given (`Reachable` is existential in `k`).
* The block lemmas `Matrix.blockOn_le_blockOn` and `Matrix.blockOn_nonneg_of_nonneg_on` assume
  the order relation only on `C × C`, for a `Finset` `C`; outside the block both sides are `0`.

## References

R. A. Brualdi and H. J. Ryser, *Combinatorial Matrix Theory*, CUP 1991, §3.2.

## Tags

nonnegative matrix, digraph, reachability, strongly connected, irreducible matrix, ancestors

-/

@[expose] public section
section

open scoped BigOperators

open Matrix

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ## Reachability -/

/-- `Reachable A i j`: some power `A ^ k` with `k > 0` has a positive `(i,j)` entry. For a matrix
with nonnegative entries this says that a **nonempty** path of the digraph of `A` runs from `i` to
`j`. -/
def Reachable (A : Matrix n n ℝ) (i j : n) : Prop := ∃ k : ℕ, 0 < k ∧ 0 < (A ^ k) i j

/-- A positive entry is a one-step path. -/
theorem reachable_of_apply_pos {A : Matrix n n ℝ} {i j : n} (h : 0 < A i j) :
    Reachable A i j := ⟨1, one_pos, by rwa [pow_one]⟩

/-- **Concatenation of paths.** Nonnegativity is what makes the intermediate sum
unable to cancel the witnessing term. -/
protected theorem Reachable.trans {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) {i j l : n}
    (h1 : Reachable A i j) (h2 : Reachable A j l) : Reachable A i l := by
  obtain ⟨k, hk, hkp⟩ := h1
  obtain ⟨m, hm, hmp⟩ := h2
  refine ⟨k + m, by omega, ?_⟩
  rw [pow_add, Matrix.mul_apply]
  exact Finset.sum_pos'
    (fun c _ => mul_nonneg (Matrix.pow_apply_nonneg hA k i c)
      (Matrix.pow_apply_nonneg hA m c l))
    ⟨j, Finset.mem_univ j, mul_pos hkp hmp⟩

/-- **Reversing the digraph reverses reachability.** -/
theorem reachable_transpose_iff {A : Matrix n n ℝ} {i j : n} :
    Reachable Aᵀ i j ↔ Reachable A j i := by
  have key : ∀ k : ℕ, (Aᵀ ^ k) i j = (A ^ k) j i := fun k => by
    rw [← Matrix.transpose_pow, Matrix.transpose_apply]
  exact ⟨fun ⟨k, hk, hp⟩ => ⟨k, hk, by rwa [key] at hp⟩,
    fun ⟨k, hk, hp⟩ => ⟨k, hk, by rwa [key]⟩⟩

/-- The **descendants** of `C`: the states some element of `C` reaches. -/
def desc (A : Matrix n n ℝ) (C : Set n) : Set n := {v | ∃ c ∈ C, Reachable A c v}

/-- The **forward closure** of `C`: `C` together with its descendants. -/
def amplified (A : Matrix n n ℝ) (C : Set n) : Set n := C ∪ desc A C

/-- A set is contained in its forward closure. -/
theorem subset_amplified (A : Matrix n n ℝ) (C : Set n) : C ⊆ amplified A C :=
  Set.subset_union_left

/-! ## Strong connectivity, and mathlib's `IsIrreducible` -/

/-- `S` is **strongly connected** in the digraph of `A`: every ordered pair
drawn from `S` — the diagonal included, so every state of `S` lies on a cycle —
is joined by a nonempty path. -/
def StronglyConnectedOn (A : Matrix n n ℝ) (S : Set n) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, Reachable A i j

/-- **Irreducibility is strong connectivity of everything**, for a matrix with nonnegative entries.
This is the dictionary between mathlib's `Matrix.IsIrreducible`, defined through the quiver of the
matrix, and the power-positivity datum used by the Perron–Frobenius arguments of this directory. -/
theorem isIrreducible_iff_stronglyConnectedOn_univ {A : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) :
    Matrix.IsIrreducible A ↔ StronglyConnectedOn A Set.univ := by
  rw [Matrix.isIrreducible_iff_exists_pow_pos hA]
  exact ⟨fun h i _ j _ => h i j, fun h i j => h i (Set.mem_univ i) j (Set.mem_univ j)⟩

/-- The all-pairs power-positivity datum extracted from irreducibility: for every
`i, j` some power of `A` has a positive `(i, j)` entry. -/
theorem IsIrreducible.exists_pow_pos {A : Matrix n n ℝ} (hirr : Matrix.IsIrreducible A)
    (i j : n) : ∃ k, 0 < (A ^ k) i j :=
  ((Matrix.isIrreducible_iff_exists_pow_pos hirr.nonneg).mp hirr i j).imp fun _ hk => hk.2

/-! ## Forward-closed sets -/

/-- `S` is **forward closed** for `A`: no edge of the digraph leaves `S`. -/
def ForwardClosed (A : Matrix n n ℝ) (S : Set n) : Prop :=
  ∀ i ∈ S, ∀ j, 0 < A i j → j ∈ S

/-- **The forward closure is forward closed**, for a nonnegative matrix. An edge out of `C` lands in
`desc C`; an edge out of `desc C` extends the path that put its source there. -/
theorem forwardClosed_amplified {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (C : Set n) : ForwardClosed A (amplified A C) := by
  rintro i (hi | ⟨c, hc, hci⟩) j hij
  · exact Or.inr ⟨i, hi, reachable_of_apply_pos hij⟩
  · exact Or.inr ⟨c, hc, Reachable.trans hA hci (reachable_of_apply_pos hij)⟩

/-- A positive entry of a power of a nonnegative matrix cannot leave a forward-closed set. -/
theorem ForwardClosed.mem_of_pow_pos {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {S : Set n} (hS : ForwardClosed A S) :
    ∀ (k : ℕ) {i j : n}, i ∈ S → 0 < (A ^ k) i j → j ∈ S := by
  intro k
  induction k with
  | zero =>
      intro i j hi hij
      rw [pow_zero, Matrix.one_apply] at hij
      by_cases h : i = j
      · exact h ▸ hi
      · rw [if_neg h] at hij; exact absurd hij (lt_irrefl 0)
  | succ k ih =>
      intro i j hi hij
      rw [pow_succ, Matrix.mul_apply] at hij
      obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij.ne'
      have hpos : 0 < (A ^ k) i a * A a j :=
        lt_of_le_of_ne (mul_nonneg (Matrix.pow_apply_nonneg hA k i a) (hA a j)) (Ne.symm ha)
      have h1 : 0 < (A ^ k) i a := by
        rcases lt_or_eq_of_le (Matrix.pow_apply_nonneg hA k i a) with h | h
        · exact h
        · rw [← h, zero_mul] at hpos; exact absurd hpos (lt_irrefl 0)
      have h2 : 0 < A a j := by
        rcases lt_or_eq_of_le (hA a j) with h | h
        · exact h
        · rw [← h, mul_zero] at hpos; exact absurd hpos (lt_irrefl 0)
      exact hS a (ih hi h1) j h2

/-- **The forward closure of `C` is the smallest forward-closed set containing `C`**, for a
nonnegative matrix. -/
theorem ForwardClosed.amplified_subset {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {C S : Set n} (hS : ForwardClosed A S) (hCS : C ⊆ S) : amplified A C ⊆ S := by
  rintro v (hv | ⟨c, hc, k, -, hk⟩)
  · exact hCS hv
  · exact ForwardClosed.mem_of_pow_pos hA hS k (hCS hc) hk

/-- **A vector fixed on a forward closed set is fixed there by every power.** `A ≥ 0`, `N` is
forward closed and `A f = f` on `N`; then `A ^ n f = f` on `N`. -/
theorem pow_mulVec_apply_eq_of_forwardClosed {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {N : Set V} (hN : A.ForwardClosed N) {f : V → ℝ}
    (hf : ∀ i ∈ N, (A *ᵥ f) i = f i) (n : ℕ) : ∀ i ∈ N, (A ^ n *ᵥ f) i = f i := by
  induction n with
  | zero => intro i _; rw [pow_zero, Matrix.one_mulVec]
  | succ n ih =>
    intro i hi
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    refine (Finset.sum_congr rfl fun j _ => ?_).trans (hf i hi)
    by_cases h0 : A i j = 0
    · simp only [h0, zero_mul]
    · exact congrArg _ (ih j (hN i hi j (lt_of_le_of_ne (hA i j) (Ne.symm h0))))

/-! ## Principal blocks -/

open scoped Classical in
/-- `blockOn A S` is the principal submatrix of `A` indexed by `S`, zero-padded
to the full index type: it agrees with `A` on `S × S` and vanishes elsewhere. -/
noncomputable def blockOn (A : Matrix n n ℝ) (S : Set n) : Matrix n n ℝ :=
  Matrix.of fun i j => if i ∈ S ∧ j ∈ S then A i j else 0

omit [Fintype n] [DecidableEq n] in
/-- Inside `S` the block agrees with the matrix. -/
theorem blockOn_of_mem {A : Matrix n n ℝ} {S : Set n} {i j : n} (hi : i ∈ S)
    (hj : j ∈ S) : blockOn A S i j = A i j := by
  simp only [blockOn, Matrix.of_apply]
  exact if_pos ⟨hi, hj⟩

omit [Fintype n] [DecidableEq n] in
/-- A row of the block indexed outside `S` vanishes. -/
theorem blockOn_of_notMem_left {A : Matrix n n ℝ} {S : Set n} {i j : n} (hi : i ∉ S) :
    blockOn A S i j = 0 := by
  simp only [blockOn, Matrix.of_apply]
  exact if_neg fun h => hi h.1

omit [Fintype n] [DecidableEq n] in
/-- A column of the block indexed outside `S` vanishes. -/
theorem blockOn_of_notMem_right {A : Matrix n n ℝ} {S : Set n} {i j : n} (hj : j ∉ S) :
    blockOn A S i j = 0 := by
  simp only [blockOn, Matrix.of_apply]
  exact if_neg fun h => hj h.2

omit [Fintype n] [DecidableEq n] in
/-- The block of a nonnegative matrix is nonnegative. -/
theorem blockOn_nonneg {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) (S : Set n)
    (i j : n) : 0 ≤ blockOn A S i j := by
  by_cases hi : i ∈ S
  · by_cases hj : j ∈ S
    · rw [blockOn_of_mem hi hj]; exact hA i j
    · rw [blockOn_of_notMem_right hj]
  · rw [blockOn_of_notMem_left hi]

omit [Fintype n] [DecidableEq n] in
/-- The block is entrywise below the matrix it is cut from, for a nonnegative matrix. -/
theorem blockOn_le {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) (S : Set n) (i j : n) :
    blockOn A S i j ≤ A i j := by
  by_cases hi : i ∈ S
  · by_cases hj : j ∈ S
    · rw [blockOn_of_mem hi hj]
    · rw [blockOn_of_notMem_right hj]; exact hA i j
  · rw [blockOn_of_notMem_left hi]; exact hA i j

omit [Fintype n] [DecidableEq n] in
/-- The block is entrywise monotone in the set it is cut on, for a nonnegative matrix. -/
theorem blockOn_mono {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) {S T : Set n}
    (hST : S ⊆ T) (i j : n) : blockOn A S i j ≤ blockOn A T i j := by
  by_cases hi : i ∈ S
  · by_cases hj : j ∈ S
    · rw [blockOn_of_mem hi hj, blockOn_of_mem (hST hi) (hST hj)]
    · rw [blockOn_of_notMem_right hj]; exact blockOn_nonneg hA T i j
  · rw [blockOn_of_notMem_left hi]; exact blockOn_nonneg hA T i j

omit [Fintype n] [DecidableEq n] in
/-- **Blocks compose.** Taking the `T`-block of the `S`-block is taking the
`S ∩ T`-block. -/
theorem blockOn_blockOn (A : Matrix n n ℝ) (S T : Set n) :
    blockOn (blockOn A S) T = blockOn A (S ∩ T) := by
  ext i j
  by_cases hiT : i ∈ T
  · by_cases hjT : j ∈ T
    · by_cases hiS : i ∈ S
      · by_cases hjS : j ∈ S
        · rw [blockOn_of_mem hiT hjT, blockOn_of_mem hiS hjS,
            blockOn_of_mem (Set.mem_inter hiS hiT) (Set.mem_inter hjS hjT)]
        · rw [blockOn_of_mem hiT hjT, blockOn_of_notMem_right hjS,
            blockOn_of_notMem_right fun h => hjS h.1]
      · rw [blockOn_of_mem hiT hjT, blockOn_of_notMem_left hiS,
          blockOn_of_notMem_left fun h => hiS h.1]
    · rw [blockOn_of_notMem_right hjT, blockOn_of_notMem_right fun h => hjT h.2]
  · rw [blockOn_of_notMem_left hiT, blockOn_of_notMem_left fun h => hiT h.2]

omit [Fintype n] [DecidableEq n] in
/-- The block on everything is the matrix. -/
theorem blockOn_univ (A : Matrix n n ℝ) : blockOn A Set.univ = A := by
  ext i j
  exact blockOn_of_mem (Set.mem_univ i) (Set.mem_univ j)

omit [Fintype n] [DecidableEq n] in
/-- The block on nothing is zero. -/
theorem blockOn_empty (A : Matrix n n ℝ) : blockOn A (∅ : Set n) = 0 := by
  ext i j
  rw [blockOn_of_notMem_left (Set.notMem_empty i), Matrix.zero_apply]

omit [Fintype n] [DecidableEq n] in
/-- **A principal block has no edge leaving its index set.** -/
theorem forwardClosed_blockOn (A : Matrix n n ℝ) (S : Set n) :
    ForwardClosed (blockOn A S) S := by
  intro i _ j hij
  by_contra hj
  rw [blockOn_of_notMem_right hj] at hij
  exact lt_irrefl 0 hij

/-- Reachability inside a principal block never leaves the block's index set: for a nonnegative
matrix, from an index of that set it reaches only indices of it. -/
theorem mem_of_reachable_blockOn {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) {S : Set n}
    {i j : n} (hi : i ∈ S) (h : Reachable (blockOn A S) i j) : j ∈ S := by
  obtain ⟨k, -, hk⟩ := h
  exact ForwardClosed.mem_of_pow_pos (blockOn_nonneg hA S) (forwardClosed_blockOn A S)
    k hi hk

/-- **A matrix with a vanishing row has vanishing rows in every positive power.** -/
theorem pow_apply_eq_zero_of_row_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} {x : V} (h : ∀ y, A x y = 0) :
    ∀ (k : ℕ), k ≠ 0 → ∀ y, (A ^ k) x y = 0 := by
  rintro (_ | k) hk y
  · exact absurd rfl hk
  · rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_eq_zero fun l _ => by rw [h l, zero_mul]

/-- An entrywise inequality on `C × C` passes to the principal blocks on `C`. -/
theorem blockOn_le_blockOn {V : Type*} {A B : Matrix V V ℝ} {C : Finset V}
    (hAB : ∀ i ∈ C, ∀ j ∈ C, A i j ≤ B i j) (i j : V) : A.blockOn (↑C : Set V) i j ≤ B.blockOn (↑C :
    Set V) i j := by
  simp only [Matrix.blockOn, Matrix.of_apply]
  split_ifs with h
  · exact hAB i h.1 j h.2
  · exact le_rfl

/-- A principal block of a matrix nonnegative on `C × C` is nonnegative. -/
theorem blockOn_nonneg_of_nonneg_on {V : Type*} {A : Matrix V V ℝ} {C : Finset V}
    (hA : ∀ i ∈ C, ∀ j ∈ C, (0 : ℝ) ≤ A i j) (i j : V) : (0 : ℝ) ≤ A.blockOn (↑C : Set V) i j := by
  simp only [Matrix.blockOn, Matrix.of_apply]
  split_ifs with h
  · exact hA i h.1 j h.2
  · exact le_rfl

end Matrix

end

/-! ### The ancestors and the divergent set -/

section

open Matrix

namespace Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The **ancestors** of `C`: the states that reach some element of `C`. -/
def anc (A : Matrix V V ℝ) (C : Set V) : Set V := {v | ∃ c ∈ C, Reachable A v c}

/-- The **divergent set** `D = C ∪ anc(C)`. -/
def divergent (A : Matrix V V ℝ) (C : Set V) : Set V := C ∪ anc A C

/-- The block on `T` of the block on `S ⊇ T` is the block on `T`. -/
theorem blockOn_blockOn_of_subset {V : Type*} (A : Matrix V V ℝ) {S T : Set V} (h : T ⊆ S) :
    (A.blockOn S).blockOn T = A.blockOn T := by
  ext i j
  by_cases hi : i ∈ T
  · by_cases hj : j ∈ T
    · rw [blockOn_of_mem hi hj, blockOn_of_mem hi hj, blockOn_of_mem (h hi) (h hj)]
    · rw [blockOn_of_notMem_right hj, blockOn_of_notMem_right hj]
  · rw [blockOn_of_notMem_left hi, blockOn_of_notMem_left hi]

end Matrix

end

/-! ### Blocks applied to vectors -/

section

namespace Matrix

variable {V : Type*} [Fintype V]

/-- At an index of `C`, the zero-padded block on `C` applied to a vector reads the vector on `C`
only. -/
theorem blockOn_mulVec_apply_of_mem (M : Matrix V V ℝ) (C : Finset V) (v : V → ℝ) {R : V}
    (hR : R ∈ C) : (M.blockOn (C : Set V) *ᵥ v) R = ∑ S ∈ C, M R S * v S := by
  rw [mulVec, dotProduct, ← Finset.sum_subset (Finset.subset_univ C)]
  · exact Finset.sum_congr rfl fun S hS => by
      rw [blockOn_of_mem (Finset.mem_coe.mpr hR) (Finset.mem_coe.mpr hS)]
  · intro S _ hS
    rw [blockOn_of_notMem_right (fun h => hS (Finset.mem_coe.mp h)), zero_mul]

/-- At an index of `N` the block on `N` and the matrix act alike on a vector that vanishes off
`N`. -/
theorem blockOn_mulVec_indicator_of_mem {M : Matrix V V ℝ} {N : Set V} (c : V → ℝ) {R : V}
    (hR : R ∈ N) : (blockOn M N *ᵥ N.indicator c) R = (M *ᵥ N.indicator c) R := by
  simp only [mulVec, dotProduct]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hS : S ∈ N
  · rw [blockOn_of_mem hR hS]
  · rw [Set.indicator_of_notMem hS, mul_zero, mul_zero]

/-- **A row of a matrix applied to a vector, split along a set.** For `R ∈ T`, `(M x)(R)` is the
value at `R` of the block of `M` on `T` applied to the part of `x` on `T`, plus the value at `R` of
`M` applied to the part of `x` off `T`. -/
theorem mulVec_apply_eq_blockOn_mulVec_add {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) {T : Set ι} (x : ι → ℝ) {R : ι} (hR : R ∈ T) :
    (M *ᵥ x) R = (M.blockOn T *ᵥ T.indicator x) R + (M *ᵥ Tᶜ.indicator x) R := by
  rw [Matrix.blockOn_mulVec_indicator_of_mem x hR, ← Pi.add_apply, ← Matrix.mulVec_add,
    Set.indicator_self_add_compl]

/-- **The equation of a fixed vector on a set of indices.** If `M κ = κ`, then the part of `κ` on
`T` is the block of `M` on `T` applied to it, plus `M` applied to the part of `κ` off `T`, read on
`T`. -/
theorem blockOn_mulVec_add_eq_of_mulVec_eq {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} {κ : ι → ℝ} (hκ : M *ᵥ κ = κ) (T : Set ι) :
    M.blockOn T *ᵥ T.indicator κ + T.indicator (M *ᵥ Tᶜ.indicator κ) = T.indicator κ := by
  funext R
  by_cases hR : R ∈ T
  · rw [Pi.add_apply, Set.indicator_of_mem hR, Set.indicator_of_mem hR,
      ← Matrix.mulVec_apply_eq_blockOn_mulVec_add M κ hR, hκ]
  · rw [Pi.add_apply, Set.indicator_of_notMem hR, Set.indicator_of_notMem hR, add_zero]
    simp [Matrix.mulVec, dotProduct, Matrix.blockOn_of_notMem_left hR]

/-- **A left fixed vector of a block, extended by zero.** If `∑_{R ∈ C} ℓ(R)·M(R,S) = ℓ(S)` at
every index `S` of the finite set `C`, then `ℓ` cut to zero off `C` is a left fixed vector of the
block of `M` on `C`. -/
theorem vecMul_blockOn_ite_eq_self {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (C : Finset V) {ℓ : V → ℝ}
    (h : ∀ S ∈ C, ∑ R ∈ C, ℓ R * M R S = ℓ S) :
    (fun R => if R ∈ C then ℓ R else 0) ᵥ* M.blockOn (↑C : Set V) =
      fun R => if R ∈ C then ℓ R else 0 := by
  funext S
  rw [Matrix.vecMul, dotProduct]
  by_cases hS : S ∈ C
  · have hterm : ∀ R, (if R ∈ C then ℓ R else 0) * M.blockOn (↑C : Set V) R S =
        if R ∈ C then ℓ R * M R S else 0 := fun R => by
      split_ifs with hR
      · rw [Matrix.blockOn_of_mem (Finset.mem_coe.2 hR) (Finset.mem_coe.2 hS)]
      · rw [zero_mul]
    simp only [hterm]
    rw [Finset.sum_ite_mem, Finset.univ_inter, h S hS, if_pos hS]
  · rw [if_neg hS]
    exact Finset.sum_eq_zero fun R _ => by
      rw [Matrix.blockOn_of_notMem_right (fun h' => hS (Finset.mem_coe.1 h')), mul_zero]

/-- **A right fixed vector of a block, extended by zero.** If `∑_{S ∈ C} M(R,S)·v(S) = v(R)` at
every index `R` of the finite set `C`, then `v` cut to zero off `C` is a right fixed vector of the
block of `M` on `C`. -/
theorem mulVec_blockOn_ite_eq_self {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (C : Finset V) {v : V → ℝ}
    (h : ∀ R ∈ C, ∑ S ∈ C, M R S * v S = v R) :
    M.blockOn (↑C : Set V) *ᵥ (fun S => if S ∈ C then v S else 0) =
      fun S => if S ∈ C then v S else 0 := by
  funext R
  by_cases hR : R ∈ C
  · rw [Matrix.blockOn_mulVec_apply_of_mem _ C _ hR, if_pos hR, ← h R hR]
    exact Finset.sum_congr rfl fun S hS => by rw [if_pos hS]
  · rw [if_neg hR, Matrix.mulVec, dotProduct]
    exact Finset.sum_eq_zero fun S _ => by
      rw [Matrix.blockOn_of_notMem_left (fun h' => hR (Finset.mem_coe.1 h')), zero_mul]

/-! ### An index with no path to itself -/

/-- **An index with entry `0` has no path to itself when it is the only index**: on an index type
with at most one element, `A i i = 0` leaves no path of one or more steps from `i` to `i`. -/
theorem not_reachable_of_subsingleton {n : Type*} [Fintype n] [DecidableEq n] [Subsingleton n]
    {A : Matrix n n ℝ} {i : n} (h : A i i = 0) : ¬ Reachable A i i := by
  rintro ⟨k, hk, hpos⟩
  have h0 : ∀ y, A i y = 0 := fun y => by rw [Subsingleton.elim y i, h]
  rw [pow_apply_eq_zero_of_row_eq_zero h0 k hk.ne' i] at hpos
  exact lt_irrefl _ hpos

/-- **A single index with entry `0` is not irreducible**: a real matrix on an index type with at
most one element whose entry at `i` is `0` is not irreducible. -/
theorem not_isIrreducible_of_subsingleton {n : Type*} [Subsingleton n] {A : Matrix n n ℝ} {i : n}
    (h : A i i = 0) : ¬ A.IsIrreducible := by
  classical
  have : Fintype n := Fintype.ofFinite n
  exact fun hA => not_reachable_of_subsingleton h
    ((isIrreducible_iff_stronglyConnectedOn_univ hA.nonneg).1 hA i (Set.mem_univ i) i
      (Set.mem_univ i))

/-- **An index without a loop has no path to itself in the block on it**: for a square real matrix
with `A i i = 0`, no path of one or more steps of the principal block on `{i}` leads from `i` to
`i`. -/
theorem not_reachable_blockOn_singleton {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {i : n} (h : A i i = 0) : ¬ Reachable (blockOn A {i}) i i := by
  rintro ⟨k, hk, hpos⟩
  have h0 : ∀ y, blockOn A {i} i y = 0 := fun y => by
    by_cases hy : y ∈ ({i} : Set n)
    · rw [blockOn_of_mem (Set.mem_singleton i) hy, Set.mem_singleton_iff.1 hy, h]
    · exact blockOn_of_notMem_right hy
  rw [pow_apply_eq_zero_of_row_eq_zero h0 k hk.ne' i] at hpos
  exact lt_irrefl _ hpos

end Matrix

end
