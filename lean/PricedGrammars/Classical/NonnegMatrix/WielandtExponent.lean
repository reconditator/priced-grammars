/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.WalkDecomposition
import PricedGrammars.Classical.NonnegMatrix.Wielandt
import PricedGrammars.Classical.NonnegMatrix.WielandtBound


/-!
# An effective exponent for a primitive matrix, from the matrix alone

`PricedGrammars.Classical.NonnegMatrix.WielandtBound` turns a bounded gcd-one set of
closed-walk lengths into an explicit positivity exponent, but takes that set as a hypothesis.
`PricedGrammars.Classical.NonnegMatrix.WalkDecomposition` shows that the closed walks of
length at most `3 · card n` already determine the period, so for a primitive matrix they form a
gcd-one set, and `Matrix.pow_apply_pos_of_returnSet_gcd` turns it into a number. The only
hypotheses are `Matrix.IsPrimitive A` and a nonempty index type.

## Main results

* `Matrix.IsPrimitive.gcd_boundedReturns_eq_one` — for a primitive matrix the bounded return set
  at any coordinate has gcd one.
* `Matrix.IsPrimitive.pow_apply_pos_effective` — **the effective exponent**:
  a primitive matrix on a nonempty index type is entrywise positive at every exponent

    `m ≥ (card n − 1) · (3 · card n) + 2 · (card n − 1)`,

  which is `(card n − 1) · (3 · card n + 2)`, of order `3 · (card n)²`.
* `Matrix.isPrimitive_iff_pow_apply_pos_effective` — for a nonnegative matrix on a nonempty index
  type, primitivity is entrywise positivity at the one exponent
  `(card n − 1) · (3 · card n) + 2 · (card n − 1) + 1`.

## Modeling decisions

* Primitivity is Mathlib's `Matrix.IsPrimitive` (nonnegative with an entrywise-positive power);
  the certificate is `Matrix.boundedReturns A i₀ (3 * card n)` at an arbitrary coordinate `i₀`.
* The exponent is a natural-number threshold in `Fintype.card n`; every larger exponent is
  covered.

## Scope

* The exponent is not sharp: for `card n ≥ 2` Wielandt's `(card n − 1)² + 1` is smaller, and
  is proved in
  `PricedGrammars.Classical.NonnegMatrix.WielandtSharp`. The extra factor comes from
  transporting a cycle to a fixed base coordinate, at a cost of up to `2 · (card n − 1)` steps,
  so the certificate's lengths are bounded by `3 · card n` rather than `card n`.
* Nothing is claimed for irreducible matrices that are not primitive.

## References

H. Wielandt, *Unzerlegbare, nicht negative Matrizen*, Math. Z. **52** (1950),
642–648.

## Tags

primitive matrix, Wielandt exponent, effective bound

-/

@[expose] public section

open scoped BigOperators

open Matrix

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The bounded return set of a primitive matrix is a gcd-one certificate. -/
theorem IsPrimitive.gcd_boundedReturns_eq_one [Nonempty n] {A : Matrix n n ℝ}
    (hprim : Matrix.IsPrimitive A) (i₀ : n) :
    (boundedReturns A i₀ (3 * Fintype.card n)).gcd id = 1 :=
  IsPeriod.gcd_boundedReturns hprim.isIrreducible
    (hprim.isIrreducible_and_isPeriod_one i₀).2

/-- **The effective primitivity exponent.** A primitive matrix has every entry of
`A^m` strictly positive as soon as
`m ≥ (card n − 1) · (3 · card n) + 2 · (card n − 1)`.

The hypotheses are `Matrix.IsPrimitive` and a nonempty index type: the gcd-one
certificate is built from the matrix itself by
`Matrix.isPeriod_gcd_boundedReturns`. -/
theorem IsPrimitive.pow_apply_pos_effective [Nonempty n] {A : Matrix n n ℝ}
    (hprim : Matrix.IsPrimitive A) {m : ℕ}
    (hm : (Fintype.card n - 1) * (3 * Fintype.card n) + 2 * (Fintype.card n - 1) ≤ m)
    (i j : n) : 0 < (A ^ m) i j := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have hirr := hprim.isIrreducible
  have hcard : 1 ≤ Fintype.card n := Fintype.card_pos
  set S := boundedReturns A i₀ (3 * Fintype.card n) with hS
  -- the girth witness lies in `S` and is at most `card n`
  obtain ⟨k₀, hk₀0, hk₀n, hk₀⟩ := exists_pow_apply_pos_diag_le_card hirr i₀
  have hk₀S : k₀ ∈ S := mem_boundedReturns.mpr ⟨by omega, hk₀0, hk₀⟩
  have hne : S.Nonempty := ⟨k₀, hk₀S⟩
  -- so the minimum of `S` is at most `card n`
  have hmin : S.min' hne ≤ Fintype.card n := le_trans (Finset.min'_le S k₀ hk₀S) hk₀n
  refine pow_apply_pos_of_returnSet_gcd hirr (i₀ := i₀) (s := S)
    (N := 3 * Fintype.card n) hne (fun k hk => (mem_boundedReturns.mp hk).2.1)
    (IsPrimitive.gcd_boundedReturns_eq_one hprim i₀)
    (fun k hk => (mem_boundedReturns.mp hk).1)
    (fun k hk => (mem_boundedReturns.mp hk).2.2) ?_ i j
  have hstep : (S.min' hne - 1) * (3 * Fintype.card n)
      ≤ (Fintype.card n - 1) * (3 * Fintype.card n) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-- **Primitivity is positivity at one explicit exponent.** Here `A` is entrywise nonnegative. -/
theorem isPrimitive_iff_pow_apply_pos_effective [Nonempty n] {A : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) :
    Matrix.IsPrimitive A ↔
      ∀ i j, 0 < (A ^ ((Fintype.card n - 1) * (3 * Fintype.card n)
        + 2 * (Fintype.card n - 1) + 1)) i j := by
  refine ⟨fun hprim i j => IsPrimitive.pow_apply_pos_effective hprim (by omega) i j,
    fun h => ⟨hA, _, by omega, h⟩⟩

end Matrix
