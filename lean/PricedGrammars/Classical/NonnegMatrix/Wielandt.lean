/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Order.Filter.AtTopBot.Defs
public import PricedGrammars.Classical.NonnegMatrix.Irreducible
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith.Frontend

/-!
# Effective positivity: how large a power must be

`Matrix.IsPrimitive` asserts that *some* positive power is entrywise positive
and says nothing about which. This file supplies effective statements for
nonnegative real matrices: positivity of a power persists, and for an irreducible
matrix explicit exponents in terms of `card n` give positivity of `(I + A)` powers,
of Neumann prefixes, and of walks.

## Main definitions

* `Matrix.rowSupp` — the set of coordinates a power reaches from a given one.

## Main results

* `Matrix.pow_apply_pos_of_le` — **once positive, always positive**: for `A ≥ 0`, if `A^k` is
  entrywise positive and no row of `A` vanishes, then `A^m` is entrywise
  positive for every `m ≥ k`.
* `Matrix.IsPrimitive.exists_pow_pos_of_le` — the threshold form of primitivity,
  and `Matrix.IsPrimitive.eventually_pow_apply_pos`, which keeps the `∀ᶠ m in atTop` form of
  `PricedGrammars.Classical.NonnegMatrix.Primitive` but adds a named index `k` with
  `k ≤ m` and full positivity of `A ^ m` along the filter.
* `Matrix.pow_card_sub_one_pos_of_diag_pos` — **the positive-diagonal bound**:
  an irreducible matrix with a strictly positive diagonal, on a nonempty index type, satisfies
  `A^(card n − 1) > 0`.
* `Matrix.one_add_pow_card_sub_one_pos` — the classical
  **`(I + A)^(card n − 1) > 0`** for irreducible `A`.
* `Matrix.exists_pow_apply_pos_le_card_sub_one` — the diameter bound: in an irreducible matrix
  any coordinate reaches any other in at most `card n − 1` steps.
* `Matrix.neumannPrefix_card_pos`, `Matrix.neumannPrefix_pos_of_card_le` — for an irreducible
  matrix the Neumann prefix `Σ_{k<m} A^k` is entrywise positive for every `m ≥ card n`.
* `Matrix.exists_pow_apply_pos_diag_le_card` — the girth bound: every coordinate of an
  irreducible matrix lies on a closed walk of length at most `card n`.

## Modeling decisions

* Matrices are real with entrywise nonnegativity as a hypothesis, or carried by
  `Matrix.IsIrreducible` / `Matrix.IsPrimitive`; positivity of a power is entrywise,
  `∀ i j, 0 < (A ^ m) i j`.
* A row support is a `Finset` of the index type, `{j | 0 < (A^k) i j}`; for a matrix with
  positive diagonal it is monotone in `k` and generated one step at a time.
* The exponents are natural numbers in terms of `Fintype.card n`; the statements that use
  `card n − 1` take `[Nonempty n]`, so the truncated subtraction is harmless.

## Scope

* Wielandt's bound `A^((card n − 1)² + 1) > 0` for a primitive matrix is not proved in this
  module; it is `Matrix.pow_wielandt_pos` in
  `PricedGrammars.Classical.NonnegMatrix.WielandtSharp`.
* Sharpness of the positive-diagonal bound and of the girth bound is not proved: the one example
  (the bare `3`-cycle) only computes zero diagonal entries of its square and does not prove the
  matrix irreducible.
* The threshold statements for `Matrix.IsPrimitive` name the primitivity exponent as the
  threshold but give no bound on it in terms of `card n`.

## Implementation notes

For a matrix with a positive diagonal the row support `Matrix.rowSupp A k i` is monotone in `k`
and `rowSupp (k+1) i` is the set of out-neighbours of `rowSupp k i`; once one step fails to
enlarge it, no later step does. A chain of subsets of an `card n`-element type that starts at a
singleton and grows strictly until it stabilises does so within `card n − 1` steps, and
irreducibility forces the stable value to be everything.

## References

H. Wielandt, *Unzerlegbare, nicht negative Matrizen*, Math. Z. **52** (1950),
642–648. J. C. Holladay and R. S. Varga, *On powers of non-negative matrices*,
Proc. Amer. Math. Soc. **9** (1958), 631–634. E. Seneta, *Non-negative Matrices
and Markov Chains*, 2nd ed., Springer (1981), §1.1.

## Tags

irreducible matrix, primitive matrix, effective bound, diameter, girth

-/

@[expose] public section

open scoped BigOperators

open Matrix Filter

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ## Once positive, always positive -/

/-- A coordinate from which some positive-length walk starts has an outgoing edge. Here `A` is
entrywise nonnegative. -/
theorem exists_apply_pos_of_pow_apply_pos {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {k : ℕ} (hk : 0 < k) {i j : n} (h : 0 < (A ^ k) i j) : ∃ l, 0 < A i l := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  by_contra hcon
  have hzero : ∀ l, A i l = 0 := fun l =>
    le_antisymm (not_lt.mp fun h' => hcon ⟨l, h'⟩) (hA i l)
  have hrow : (A ^ (m + 1)) i j = 0 := by
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_eq_zero fun l _ => by rw [hzero l, zero_mul]
  exact absurd (hrow ▸ h) (lt_irrefl 0)

/-- A nonnegative matrix `A` with an entrywise-positive power `A^k`, `k > 0`, has a positive entry
in every row. -/
theorem exists_apply_pos_of_pow_pos {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) {k : ℕ}
    (hk : 0 < k) (hpos : ∀ i j, 0 < (A ^ k) i j) (i : n) : ∃ l, 0 < A i l :=
  exists_apply_pos_of_pow_apply_pos hA hk (hpos i i)

/-- **One more step keeps positivity.** If `A^k` is entrywise positive and every row of `A` carries
a positive entry, then `A^(k+1)` is entrywise positive. Here `A` is entrywise nonnegative. -/
theorem pow_succ_apply_pos {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hrow : ∀ i, ∃ l, 0 < A i l) {k : ℕ} (hpos : ∀ i j, 0 < (A ^ k) i j) (i j : n) :
    0 < (A ^ (k + 1)) i j := by
  obtain ⟨l, hl⟩ := hrow i
  rw [pow_succ', Matrix.mul_apply]
  exact Finset.sum_pos'
    (fun a _ => mul_nonneg (hA i a) (Matrix.pow_apply_nonneg hA k a j))
    ⟨l, Finset.mem_univ l, mul_pos hl (hpos l j)⟩

/-- **Once positive, always positive.** Entrywise positivity of `A^k` propagates to every larger
exponent, so the exponent produced by `Matrix.IsPrimitive` is a threshold. Here `A` is entrywise
nonnegative and every row of `A` has a positive entry. -/
theorem pow_apply_pos_of_le {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hrow : ∀ i, ∃ l, 0 < A i l) {k : ℕ} (hpos : ∀ i j, 0 < (A ^ k) i j)
    {m : ℕ} (hm : k ≤ m) (i j : n) : 0 < (A ^ m) i j := by
  have key : ∀ d : ℕ, ∀ i j : n, 0 < (A ^ (k + d)) i j := by
    intro d
    induction d with
    | zero => intro i j; simpa using hpos i j
    | succ d ih =>
        intro i j
        rw [show k + (d + 1) = (k + d) + 1 from by omega]
        exact pow_succ_apply_pos hA hrow ih i j
  obtain ⟨d, rfl⟩ : ∃ d, m = k + d := ⟨m - k, by omega⟩
  exact key d i j

/-- **Primitivity is a threshold condition.** Here `A` is primitive. -/
theorem IsPrimitive.exists_pow_pos_of_le {A : Matrix n n ℝ} (hprim : Matrix.IsPrimitive A) :
    ∃ k, 0 < k ∧ ∀ m, k ≤ m → ∀ i j, 0 < (A ^ m) i j := by
  obtain ⟨k, hk, hpos⟩ := hprim.exists_pos_pow
  exact ⟨k, hk, fun m hm i j =>
    pow_apply_pos_of_le hprim.nonneg
      (exists_apply_pos_of_pow_pos hprim.nonneg hk hpos) hpos hm i j⟩

/-- **The explicit form of eventual positivity.** This sharpens `Matrix.eventually_pow_apply_pos` of
`PricedGrammars.Classical.NonnegMatrix.Primitive`, whose `∀ᶠ k in atTop` was read off a limit and
named no index: here the index is the primitivity exponent itself, and every larger one works
(`Matrix.IsPrimitive.exists_pow_pos_of_le`). -/
theorem IsPrimitive.eventually_pow_apply_pos {A : Matrix n n ℝ}
    (hprim : Matrix.IsPrimitive A) :
    ∃ k, 0 < k ∧ ∀ᶠ m : ℕ in atTop, k ≤ m ∧ ∀ i j, 0 < (A ^ m) i j := by
  obtain ⟨k, hk, hall⟩ := hprim.exists_pow_pos_of_le
  refine ⟨k, hk, ?_⟩
  filter_upwards [eventually_ge_atTop k] with m hm
  exact ⟨hm, hall m hm⟩

/-! ## Row supports -/

open scoped Classical in
/-- The **row support** of a power: the set of coordinates that `A^k` reaches
from `i`. -/
noncomputable def rowSupp (A : Matrix n n ℝ) (k : ℕ) (i : n) : Finset n :=
  Finset.univ.filter fun j => 0 < (A ^ k) i j

/-- Membership in a row support is positivity of that entry of the power. -/
theorem mem_rowSupp {A : Matrix n n ℝ} {k : ℕ} {i j : n} :
    j ∈ rowSupp A k i ↔ 0 < (A ^ k) i j := by
  classical
  simp [rowSupp]

/-- The row support at exponent `0` is the singleton of the source coordinate. -/
theorem rowSupp_zero (A : Matrix n n ℝ) (i : n) : rowSupp A 0 i = {i} := by
  classical
  ext j
  rw [mem_rowSupp, Finset.mem_singleton, pow_zero, Matrix.one_apply]
  constructor
  · intro h
    by_contra hne
    rw [if_neg fun hh => hne hh.symm] at h
    exact lt_irrefl 0 h
  · rintro rfl
    rw [if_pos rfl]
    exact one_pos

/-- **The row support grows one neighbourhood at a time.** Here `A` is entrywise nonnegative. -/
theorem mem_rowSupp_succ {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) (k : ℕ) (i j : n) :
    j ∈ rowSupp A (k + 1) i ↔ ∃ l ∈ rowSupp A k i, 0 < A l j := by
  classical
  rw [mem_rowSupp, pow_succ, Matrix.mul_apply]
  constructor
  · intro h
    obtain ⟨l, -, hl⟩ :=
      (Finset.sum_pos_iff_of_nonneg fun l _ =>
        mul_nonneg (Matrix.pow_apply_nonneg hA k i l) (hA l j)).mp h
    have h1 : 0 < (A ^ k) i l := by
      rcases lt_or_eq_of_le (Matrix.pow_apply_nonneg hA k i l) with h' | h'
      · exact h'
      · rw [← h', zero_mul] at hl; exact absurd hl (lt_irrefl 0)
    have h2 : 0 < A l j := by
      rcases lt_or_eq_of_le (hA l j) with h' | h'
      · exact h'
      · rw [← h', mul_zero] at hl; exact absurd hl (lt_irrefl 0)
    exact ⟨l, mem_rowSupp.mpr h1, h2⟩
  · rintro ⟨l, hl, hlj⟩
    exact (Finset.sum_pos_iff_of_nonneg fun a _ =>
      mul_nonneg (Matrix.pow_apply_nonneg hA k i a) (hA a j)).mpr
      ⟨l, Finset.mem_univ l, mul_pos (mem_rowSupp.mp hl) hlj⟩

/-- A positive diagonal makes the row supports of a nonnegative matrix monotone. -/
theorem rowSupp_subset_succ {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hdiag : ∀ j, 0 < A j j) (k : ℕ) (i : n) : rowSupp A k i ⊆ rowSupp A (k + 1) i := by
  intro j hj
  exact (mem_rowSupp_succ hA k i j).mpr ⟨j, hj, hdiag j⟩

/-- Row supports of a nonnegative matrix with a positive diagonal are monotone in the exponent. -/
theorem rowSupp_mono {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hdiag : ∀ j, 0 < A j j) {i : n} {a b : ℕ} (hab : a ≤ b) :
    rowSupp A a i ⊆ rowSupp A b i := by
  have key : ∀ d : ℕ, rowSupp A a i ⊆ rowSupp A (a + d) i := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
        refine subset_trans ih ?_
        rw [show a + (d + 1) = (a + d) + 1 from by omega]
        exact rowSupp_subset_succ hA hdiag (a + d) i
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  exact key d

/-- **Once the row support stops growing it never grows again**, because each one is determined by
the previous one. Here `A` is entrywise nonnegative. -/
theorem rowSupp_eq_of_eq {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) {k : ℕ} {i : n}
    (h : rowSupp A (k + 1) i = rowSupp A k i) (m : ℕ) :
    rowSupp A (k + m) i = rowSupp A k i := by
  induction m with
  | zero => rfl
  | succ m ih =>
      ext j
      rw [show k + (m + 1) = (k + m) + 1 from by omega, mem_rowSupp_succ hA, ih]
      conv_rhs => rw [← h]
      rw [mem_rowSupp_succ hA]

/-- If the row support has not stabilised by step `k`, it has at least `k + 1` elements. Here `A` is
entrywise nonnegative with a strictly positive diagonal. -/
theorem le_card_rowSupp {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hdiag : ∀ j, 0 < A j j) {i : n} {N : ℕ}
    (hne : ∀ k, k < N → rowSupp A (k + 1) i ≠ rowSupp A k i) :
    ∀ k, k ≤ N → k + 1 ≤ (rowSupp A k i).card := by
  intro k
  induction k with
  | zero => intro _; simp [rowSupp_zero]
  | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hsub := rowSupp_subset_succ hA hdiag k i
      have hlt : (rowSupp A k i).card < (rowSupp A (k + 1) i).card :=
        Finset.card_lt_card (lt_of_le_of_ne hsub fun hh => hne k (by omega) hh.symm)
      omega

/-- **The positive-diagonal bound.** An irreducible nonnegative matrix whose
diagonal is strictly positive has `A^(card n − 1)` entrywise positive. -/
theorem pow_card_sub_one_pos_of_diag_pos [Nonempty n] {A : Matrix n n ℝ}
    (hirr : Matrix.IsIrreducible A) (hdiag : ∀ j, 0 < A j j) (i j : n) :
    0 < (A ^ (Fintype.card n - 1)) i j := by
  classical
  have hA : ∀ i j, 0 ≤ A i j := hirr.nonneg
  have hcard : 1 ≤ Fintype.card n := Fintype.card_pos
  -- the support stabilises at some step below `card n`
  have hstop : ∃ k, k < Fintype.card n ∧ rowSupp A (k + 1) i = rowSupp A k i := by
    by_contra hcon
    have hne : ∀ k, k < Fintype.card n → rowSupp A (k + 1) i ≠ rowSupp A k i := by
      intro k hk hh
      exact hcon ⟨k, hk, hh⟩
    have hbig := le_card_rowSupp hA hdiag hne (Fintype.card n) le_rfl
    have hle : (rowSupp A (Fintype.card n) i).card ≤ Fintype.card n :=
      Finset.card_le_univ _
    omega
  obtain ⟨k, hk, hstab⟩ := hstop
  -- past the stabilisation point the support is constant
  have hconst : ∀ m, k ≤ m → rowSupp A m i = rowSupp A k i := by
    intro m hm
    obtain ⟨d, rfl⟩ : ∃ d, m = k + d := ⟨m - k, by omega⟩
    exact rowSupp_eq_of_eq hA hstab d
  -- irreducibility fills it
  have hfull : rowSupp A k i = Finset.univ := by
    refine Finset.eq_univ_iff_forall.mpr fun j' => ?_
    obtain ⟨m, -, hm⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hA).mp hirr i j'
    rcases le_or_gt m k with hmk | hmk
    · -- a short witness is padded up to length `k` by the diagonal
      exact rowSupp_mono hA hdiag hmk (mem_rowSupp.mpr hm)
    · rw [← hconst m (by omega)]
      exact mem_rowSupp.mpr hm
  have hfinal : rowSupp A (Fintype.card n - 1) i = Finset.univ := by
    rw [hconst (Fintype.card n - 1) (by omega), hfull]
  exact mem_rowSupp.mp (hfinal ▸ Finset.mem_univ j)

/-! ## The classical `(I + A)^(card n − 1) > 0` -/

/-- **`(I + A)^(card n − 1) > 0` for irreducible `A`.** The textbook device for turning
irreducibility into an entrywise-positive matrix, with the classical exponent. Adding the identity
supplies the positive diagonal that `Matrix.pow_card_sub_one_pos_of_diag_pos` needs, and cannot
destroy irreducibility because it only enlarges the entries. -/
theorem one_add_pow_card_sub_one_pos [Nonempty n] {A : Matrix n n ℝ}
    (hirr : Matrix.IsIrreducible A) (i j : n) :
    0 < (((1 : Matrix n n ℝ) + A) ^ (Fintype.card n - 1)) i j := by
  classical
  have hA : ∀ i j, 0 ≤ A i j := hirr.nonneg
  have hle : ∀ i j, A i j ≤ ((1 : Matrix n n ℝ) + A) i j := by
    intro i j
    rw [Matrix.add_apply, Matrix.one_apply]
    split <;> linarith [hA i j]
  have hirr' : Matrix.IsIrreducible ((1 : Matrix n n ℝ) + A) := isIrreducible_of_le hirr hle
  refine pow_card_sub_one_pos_of_diag_pos hirr' (fun l => ?_) i j
  rw [Matrix.add_apply, Matrix.one_apply, if_pos rfl]
  linarith [hA l l]

/-- **Irreducibility, in the entrywise-positive form the classical arguments
use.** -/
theorem IsIrreducible.exists_pos_matrix [Nonempty n] {A : Matrix n n ℝ}
    (hirr : Matrix.IsIrreducible A) :
    ∃ B : Matrix n n ℝ, (∀ i j, 0 < B i j) ∧ B = ((1 : Matrix n n ℝ) + A) ^ (Fintype.card n - 1) :=
  ⟨_, one_add_pow_card_sub_one_pos hirr, rfl⟩

/-! ## The effective diameter, and an effective Neumann prefix -/

/-- Positivity of an entry of `(I + A)^N` is witnessed by a walk of length at most `N`: expanding
the identity out of the product either stays where it is or takes a genuine step of `A`. Here `A` is
entrywise nonnegative. -/
theorem exists_pow_apply_pos_of_one_add_pow_pos {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    ∀ (N : ℕ) (i j : n), 0 < (((1 : Matrix n n ℝ) + A) ^ N) i j → ∃ k ≤ N, 0 < (A ^ k) i j := by
  intro N
  induction N with
  | zero =>
      intro i j h
      exact ⟨0, le_rfl, by simpa using h⟩
  | succ N ih =>
      intro i j h
      have hB : ∀ a b, 0 ≤ ((1 : Matrix n n ℝ) + A) a b := by
        intro a b
        rw [Matrix.add_apply, Matrix.one_apply]
        split <;> linarith [hA a b]
      rw [pow_succ, Matrix.mul_apply] at h
      obtain ⟨l, -, hl⟩ :=
        (Finset.sum_pos_iff_of_nonneg fun l _ =>
          mul_nonneg (Matrix.pow_apply_nonneg hB N i l) (hB l j)).mp h
      have h1 : 0 < (((1 : Matrix n n ℝ) + A) ^ N) i l := by
        rcases lt_or_eq_of_le (Matrix.pow_apply_nonneg hB N i l) with h' | h'
        · exact h'
        · rw [← h', zero_mul] at hl; exact absurd hl (lt_irrefl 0)
      have h2 : 0 < ((1 : Matrix n n ℝ) + A) l j := by
        rcases lt_or_eq_of_le (hB l j) with h' | h'
        · exact h'
        · rw [← h', mul_zero] at hl; exact absurd hl (lt_irrefl 0)
      obtain ⟨k, hkN, hk⟩ := ih i l h1
      rw [Matrix.add_apply, Matrix.one_apply] at h2
      by_cases hlj : l = j
      · subst hlj
        exact ⟨k, by omega, hk⟩
      · rw [if_neg hlj, zero_add] at h2
        refine ⟨k + 1, by omega, ?_⟩
        rw [pow_succ, Matrix.mul_apply]
        exact Finset.sum_pos'
          (fun a _ => mul_nonneg (Matrix.pow_apply_nonneg hA k i a) (hA a j))
          ⟨l, Finset.mem_univ l, mul_pos hk h2⟩

/-- **The effective diameter bound.** In the digraph of an irreducible matrix
any coordinate reaches any other by a walk of length at most `card n − 1`. This
is the classical statement that a strongly connected digraph on `card n`
vertices has diameter at most `card n − 1`. -/
theorem exists_pow_apply_pos_le_card_sub_one [Nonempty n] {A : Matrix n n ℝ}
    (hirr : Matrix.IsIrreducible A) (i j : n) :
    ∃ k ≤ Fintype.card n - 1, 0 < (A ^ k) i j :=
  exists_pow_apply_pos_of_one_add_pow_pos hirr.nonneg _ i j
    (one_add_pow_card_sub_one_pos hirr i j)

/-- **An effective Neumann prefix.** `PricedGrammars.Classical.NonnegMatrix.Irreducible`
shows that *some* Neumann prefix of an irreducible matrix is entrywise positive
(`Matrix.exists_neumannPrefix_pos`) without naming the exponent. It is `card n`: the prefix `Σ_{k <
card n} A^k` is already entrywise positive.

This is the effective form of the positivity used by the Perron construction of
`PricedGrammars.Classical.NonnegMatrix.Perron`. -/
theorem neumannPrefix_card_pos [Nonempty n] {A : Matrix n n ℝ}
    (hirr : Matrix.IsIrreducible A) (i j : n) :
    0 < neumannPrefix A (Fintype.card n) i j := by
  obtain ⟨k, hk, hpos⟩ := exists_pow_apply_pos_le_card_sub_one hirr i j
  have hcard : 1 ≤ Fintype.card n := Fintype.card_pos
  rw [neumannPrefix_apply]
  exact Finset.sum_pos'
    (fun m _ => Matrix.pow_apply_nonneg hirr.nonneg m i j)
    ⟨k, Finset.mem_range.mpr (by omega), hpos⟩

/-- **The girth bound.** Every coordinate of an irreducible matrix lies on a
closed walk of length at most `card n`: step once out of `i`, then return by a
walk of length at most `card n − 1`. This is a first step in the classical
proofs of Wielandt's bound. -/
theorem exists_pow_apply_pos_diag_le_card [Nonempty n] {A : Matrix n n ℝ}
    (hirr : Matrix.IsIrreducible A) (i : n) :
    ∃ k, 0 < k ∧ k ≤ Fintype.card n ∧ 0 < (A ^ k) i i := by
  have hA := hirr.nonneg
  obtain ⟨m, hm0, hm⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hA).mp hirr i i
  obtain ⟨l, hl⟩ := exists_apply_pos_of_pow_apply_pos hA hm0 hm
  obtain ⟨k, hk, hkpos⟩ := exists_pow_apply_pos_le_card_sub_one hirr l i
  have hcard : 1 ≤ Fintype.card n := Fintype.card_pos
  refine ⟨1 + k, by omega, by omega, ?_⟩
  rw [pow_add, pow_one, Matrix.mul_apply]
  exact Finset.sum_pos' (fun a _ => mul_nonneg (hA i a) (Matrix.pow_apply_nonneg hA k a i))
    ⟨l, Finset.mem_univ l, mul_pos hl hkpos⟩

/-- An illustration for `Matrix.exists_pow_apply_pos_diag_le_card`: the bare
`3`-cycle has no closed walk of size `2`. (Its irreducibility is not proved
here.) -/
example (i : Fin 3) : ((!![0, 1, 0; 0, 0, 1; 1, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ) ^ 2) i i = 0 := by
  fin_cases i <;>
    · rw [pow_two, Matrix.mul_apply]
      norm_num [Fin.sum_univ_succ]

/-- The Neumann prefix stays positive past `card n`. Here `A` is irreducible. -/
theorem neumannPrefix_pos_of_card_le [Nonempty n] {A : Matrix n n ℝ}
    (hirr : Matrix.IsIrreducible A) {m : ℕ} (hm : Fintype.card n ≤ m) (i j : n) :
    0 < neumannPrefix A m i j := by
  obtain ⟨k, hk, hpos⟩ := exists_pow_apply_pos_le_card_sub_one hirr i j
  have hcard : 1 ≤ Fintype.card n := Fintype.card_pos
  rw [neumannPrefix_apply]
  exact Finset.sum_pos'
    (fun t _ => Matrix.pow_apply_nonneg hirr.nonneg t i j)
    ⟨k, Finset.mem_range.mpr (by omega), hpos⟩

end Matrix
