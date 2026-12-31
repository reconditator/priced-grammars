/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.Cyclic


/-!
# The Frobenius normal form of an irreducible matrix

`PricedGrammars.Classical.NonnegMatrix.Cyclic` states the cyclic structure of an
irreducible matrix entrywise: an edge raises the class by one, and `A^h` has no entry between
distinct classes. This file records the same facts after **reindexing** the coordinates by their
class, which is the shape in which the normal form is usually written:

```
        ⎡ 0    A₀   0   ⋯  ⎤
        ⎢ 0    0    A₁  ⋯  ⎥
   A ≅  ⎢ ⋮              ⋱ ⎥        A^h ≅  blockDiagonal (B₀, …, B_{h−1})
        ⎣ A_{h−1} 0  ⋯   0 ⎦
```

The reindexing is `Equiv.sigmaFiberEquiv c`, which identifies the coordinate
type with the disjoint union of the fibres of the class map. Every statement here is the
corresponding entrywise statement of `PricedGrammars.Classical.NonnegMatrix.Cyclic` read
through that equivalence; the block form is the one in which the normal form is usually written.

## Main definitions

* `Matrix.classReindex` — reindexing a matrix by cyclic class.

## Main results

* `Matrix.classReindex_apply` — the reindexed matrix, entrywise.
* `Matrix.classReindex_eq_zero_of_ne_succ` — **`A` is cyclically
  block-superdiagonal**: an entry from class `r` to class `r'` vanishes unless
  `r' = r + 1`.
* `Matrix.classReindex_pow_eq_zero_of_ne` — **`A^h` is block diagonal**, and so
  is every power of it.
* `Matrix.classReindex_normalForm` — the two together.
* `Matrix.classReindex_pow_pos_of_le` — **each block of `A^h` is primitive**: when `h` is the
  period, past one exponent every power of `A^h` is positive inside each block.

`Matrix.classReindex_apply` holds for any matrix and any `c`; the other results assume
`Matrix.IsIrreducible A` and a cyclic class map `c` for `h` based at some `i₀`, and only
`Matrix.classReindex_pow_pos_of_le` also assumes that `h` is the period
(`Matrix.IsPeriod A i₀ h`).

## Modeling decisions

* The reindexed matrix is `Matrix.reindex` along `(Equiv.sigmaFiberEquiv c).symm`, indexed by
  the sigma type `Σ r : ZMod h, {j // c j = r}`; a block is a fiber `r`, and block positions are
  compared through the first component.
* The block shapes are stated as vanishing and positivity of entries of the reindexed matrix,
  not as equalities with `Matrix.blockDiagonal'` or with an explicit cyclic block matrix.

## Scope

* No new mathematical content beyond `PricedGrammars.Classical.NonnegMatrix.Cyclic`.
* The vanishing statements hold for any `h` admitting a cyclic class map, not only the period; the
  block shapes are informative when `h` is the period, and the blocks are then nonempty
  (`Matrix.cyclicClass_nonempty`).
* No equality `classReindex c (A ^ h) = Matrix.blockDiagonal' …` is stated.

## References

G. Frobenius, *Über Matrizen aus nicht negativen Elementen*, Sitzungsber.
Preuss. Akad. Wiss. (1912). E. Seneta, *Non-negative Matrices and Markov
Chains*, 2nd ed., Springer (1981), §1.2.

## Tags

irreducible matrix, period, cyclic normal form, block matrix

-/

@[expose] public section

open scoped BigOperators

open Matrix

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The coordinates reindexed by their cyclic class: the disjoint union of the
fibres of the class map, identified with the original index type by
`Equiv.sigmaFiberEquiv`. -/
abbrev classReindex {h : ℕ} (c : n → ZMod h) (M : Matrix n n ℝ) :
    Matrix (Σ r : ZMod h, {j : n // c j = r}) (Σ r : ZMod h, {j : n // c j = r}) ℝ :=
  Matrix.reindex (Equiv.sigmaFiberEquiv c).symm (Equiv.sigmaFiberEquiv c).symm M

omit [Fintype n] [DecidableEq n] in
/-- The reindexed matrix has the entries of the original one, read off at the
underlying coordinates. -/
theorem classReindex_apply {h : ℕ} (c : n → ZMod h) (M : Matrix n n ℝ)
    (p q : Σ r : ZMod h, {j : n // c j = r}) :
    classReindex c M p q = M p.2.val q.2.val := rfl

/-- **`A` is cyclically block-superdiagonal.** After reindexing by class, an entry from block `r` to
block `r'` vanishes unless `r' = r + 1`: the matrix has nonzero blocks only just above the diagonal,
cyclically. Here `A` is irreducible and `c` is a cyclic class map for `A` from `i₀` with classes
modulo `h`. -/
theorem classReindex_eq_zero_of_ne_succ {A : Matrix n n ℝ}
    (hirr : Matrix.IsIrreducible A) {i₀ : n} {h : ℕ} {c : n → ZMod h}
    (hc : IsCyclicClassMap A i₀ h c) {p q : Σ r : ZMod h, {j : n // c j = r}}
    (hne : q.1 ≠ p.1 + 1) : classReindex c A p q = 0 := by
  rw [classReindex_apply]
  refine hc.apply_eq_zero_of_ne hirr ?_
  rw [q.2.2, p.2.2]
  exact hne

/-- **`A^h` is block diagonal**, and so is every power of `A^h`: after reindexing, an entry between
distinct blocks vanishes whenever the exponent is a multiple of the period. Here `A` is irreducible.
-/
theorem classReindex_pow_eq_zero_of_ne {A : Matrix n n ℝ}
    (hirr : Matrix.IsIrreducible A) {i₀ : n} {h : ℕ} {c : n → ZMod h}
    (hc : IsCyclicClassMap A i₀ h c) {m : ℕ} (hdvd : h ∣ m)
    {p q : Σ r : ZMod h, {j : n // c j = r}} (hne : p.1 ≠ q.1) :
    classReindex c (A ^ m) p q = 0 := by
  rw [classReindex_apply]
  refine hc.pow_apply_eq_zero_of_ne hirr hdvd ?_
  rw [p.2.2, q.2.2]
  exact hne

/-- **The Frobenius normal form.** For an irreducible matrix and a cyclic class map `c` for `h`
(for instance with `h` the period), reindexing the coordinates by their class puts `A` in
cyclically block-superdiagonal form and every power `A^m` with `h ∣ m` in block-diagonal
form. -/
theorem classReindex_normalForm {A : Matrix n n ℝ} (hirr : Matrix.IsIrreducible A)
    {i₀ : n} {h : ℕ} {c : n → ZMod h} (hc : IsCyclicClassMap A i₀ h c) :
    (∀ p q : Σ r : ZMod h, {j : n // c j = r}, q.1 ≠ p.1 + 1 →
        classReindex c A p q = 0) ∧
      (∀ (m : ℕ), h ∣ m → ∀ p q : Σ r : ZMod h, {j : n // c j = r}, p.1 ≠ q.1 →
        classReindex c (A ^ m) p q = 0) :=
  ⟨fun _ _ hne => classReindex_eq_zero_of_ne_succ hirr hc hne,
    fun _ hdvd _ _ hne => classReindex_pow_eq_zero_of_ne hirr hc hdvd hne⟩

/-- **Each block of `A^h` is primitive**, in the reindexed form: past one exponent every power of
`A^h` is strictly positive inside each block. This is
`Matrix.IsCyclicClassMap.exists_pow_pow_apply_pos_of_le` read through the reindexing. Here `A` is
irreducible, `h` is its period at `i₀` and `c` is a cyclic class map from `i₀`. -/
theorem classReindex_pow_pos_of_le {A : Matrix n n ℝ}
    (hirr : Matrix.IsIrreducible A) {i₀ : n} {h : ℕ} {c : n → ZMod h}
    (hper : IsPeriod A i₀ h) (hc : IsCyclicClassMap A i₀ h c) :
    ∃ K, ∀ m, K ≤ m → ∀ p q : Σ r : ZMod h, {j : n // c j = r}, p.1 = q.1 →
      0 < classReindex c ((A ^ h) ^ m) p q := by
  obtain ⟨K, hK⟩ := hc.exists_pow_pow_apply_pos_of_le hirr hper
  refine ⟨K, fun m hm p q hpq => ?_⟩
  rw [classReindex_apply]
  refine hK m hm p.2.val q.2.val ?_
  rw [p.2.2, q.2.2]
  exact hpq

end Matrix
