/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.Group.Submonoid.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Data.Int.Star
import PricedGrammars.Classical.NonnegMatrix.Cyclic
import PricedGrammars.Classical.NonnegMatrix.Wielandt

/-!
# An effective positivity exponent from coprime cycle lengths

`PricedGrammars.Classical.NonnegMatrix.Cyclic` proves that an irreducible matrix of period
one is primitive, but the exponent it produces is inherited from `Nat.exists_mem_closure_of_ge` and
is therefore only an existence statement. This file makes the exponent **explicit** whenever the
aperiodicity is witnessed by two *coprime* closed-walk lengths, using mathlib's Chicken McNugget
theorem `frobeniusNumber_pair`.

## Main results

* `Nat.mem_closure_pair_of_coprime`, `Nat.mem_closure_of_coprime_mem` — for coprime
  `p, q > 1`, every integer `≥ p·q` lies in the additive closure of `{p, q}` (or of any set
  containing both).
* `Matrix.pow_apply_pos_diag_of_coprime` — for `A ≥ 0`, closed walks at a coordinate of
  coprime lengths `p, q` with `1 < p`, `1 < q` make *every* length `≥ p·q` a closed-walk length
  there.
* `Matrix.pow_apply_pos_of_coprime_returns` — **the effective exponent**: an
  irreducible matrix on a nonempty index type with closed-walk lengths `p, q > 1`, coprime, at
  one coordinate is entrywise positive at every exponent `≥ p·q + 2·(card n − 1)`;
  `Matrix.isPrimitive_of_coprime_returns` is the resulting primitivity certificate.
* `Matrix.pow_apply_pos_of_diag_pos_of_le` — the loop case, with no number
  theory at all: a single positive diagonal entry on an irreducible matrix gives
  `A^m > 0` for every `m ≥ 2·(card n − 1)`.

## Modeling decisions

* A "closed walk of size `k` at `i₀`" is a positive diagonal entry `0 < (A ^ k) i₀ i₀`; the
  matrix is real, and irreducibility (`Matrix.IsIrreducible`, which includes nonnegativity) is
  what lets positive entries of powers concatenate.
* The two cycle lengths are supplied as data (`p`, `q` with their positivity witnesses); the
  file does not search for them.
* The number-theoretic input is mathlib's two-generator Frobenius number
  (`frobeniusNumber_pair`): for coprime `p, q > 1` every integer `≥ p·q` is a nonnegative
  combination of `p` and `q`.

## Scope

* The bounds are sufficient thresholds, not optimal ones; their sharpness is not claimed.
* The coprime-pair bound needs `p, q > 1` and coprime; the effective bound for a general gcd-one
  set of cycle lengths is in `PricedGrammars.Classical.NonnegMatrix.WielandtBound`, and
  Wielandt's exponent `(card n − 1)² + 1` is in
  `PricedGrammars.Classical.NonnegMatrix.WielandtSharp`; neither is proved here.

## References

H. Wielandt, *Unzerlegbare, nicht negative Matrizen*, Math. Z. **52** (1950),
642–648. J. J. Sylvester, *Mathematical questions with their solutions*,
Educational Times **41** (1884) — the two-generator Frobenius number.
Textbook sources: A. Berman and R. J. Plemmons, *Nonnegative Matrices in the Mathematical
Sciences*, SIAM 1994, §2.2 (primitive matrices); J. L. Ramírez Alfonsín, *The Diophantine
Frobenius Problem*, OUP 2005, §2.1.

## Tags

primitive matrix, Frobenius number, numerical semigroup, effective bound

-/

@[expose] public section

open scoped BigOperators

open Matrix

/-! ## The effective Frobenius bound -/

namespace Nat

/-- **Chicken McNugget, in threshold form.** For coprime `p, q > 1` every
integer at least `p·q` is a nonnegative integer combination of `p` and `q`. -/
theorem mem_closure_pair_of_coprime {p q : ℕ} (hcop : Nat.Coprime p q) (hp : 1 < p)
    (hq : 1 < q) {m : ℕ} (hm : p * q ≤ m) :
    m ∈ AddSubmonoid.closure ({p, q} : Set ℕ) := by
  have hfrob := _root_.frobeniusNumber_pair hcop hp hq
  have hsum : p + q ≤ p * q := Nat.add_le_mul hp hq
  exact (_root_.frobeniusNumber_iff.mp hfrob).2 m (by omega)

/-- If a set of naturals contains coprime `p, q > 1`, every integer at least `p·q` is in the
additive monoid it generates. -/
theorem mem_closure_of_coprime_mem {s : Set ℕ} {p q : ℕ} (hps : p ∈ s) (hqs : q ∈ s)
    (hcop : Nat.Coprime p q) (hp : 1 < p) (hq : 1 < q) {m : ℕ} (hm : p * q ≤ m) :
    m ∈ AddSubmonoid.closure s := by
  refine AddSubmonoid.closure_mono ?_ (mem_closure_pair_of_coprime hcop hp hq hm)
  rintro x (rfl | rfl)
  · exact hps
  · exact hqs

end Nat

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ## Closed walks of every large length -/

/-- **Two coprime closed walks fill in every large length.** If `A` has closed walks of coprime
lengths `p, q > 1` at `i₀`, then it has a closed walk at `i₀` of every size `≥ p·q`. Here `A` is
entrywise nonnegative. -/
theorem pow_apply_pos_diag_of_coprime {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {i₀ : n} {p q : ℕ} (hcop : Nat.Coprime p q) (hp : 1 < p) (hq : 1 < q)
    (hpw : 0 < (A ^ p) i₀ i₀) (hqw : 0 < (A ^ q) i₀ i₀) {m : ℕ} (hm : p * q ≤ m) :
    0 < (A ^ m) i₀ i₀ := by
  have hmem : m ∈ AddSubmonoid.closure (returnSet A i₀) :=
    Nat.mem_closure_of_coprime_mem (mem_returnSet.mpr hpw) (mem_returnSet.mpr hqw)
      hcop hp hq hm
  exact mem_returnSet.mp (mem_returnSet_of_mem_closure hA hmem)

/-- **A loop fills in every size.** A positive diagonal entry gives a closed walk at that coordinate
of every size. Here `A` is entrywise nonnegative. -/
theorem pow_apply_pos_diag_of_apply_pos {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {i₀ : n} (h : 0 < A i₀ i₀) (m : ℕ) : 0 < (A ^ m) i₀ i₀ := by
  induction m with
  | zero => rw [pow_zero, Matrix.one_apply, if_pos rfl]; exact one_pos
  | succ m ih =>
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_pos'
        (fun a _ => mul_nonneg (Matrix.pow_apply_nonneg hA m i₀ a) (hA a i₀))
        ⟨i₀, Finset.mem_univ i₀, mul_pos ih h⟩

/-! ## The effective exponent -/

/-- The bookkeeping shared by the two effective bounds: a long closed walk at `i₀` is spread to
every pair by a short walk in and a short walk out. Here `A` is irreducible: if `i₀` has a closed
walk of every size `t ≥ B`, then `A^m` is entrywise positive at every `m ≥ B + 2·(card n − 1)`. -/
theorem pow_apply_pos_of_diag_spread [Nonempty n] {A : Matrix n n ℝ}
    (hirr : Matrix.IsIrreducible A) {i₀ : n} {B : ℕ}
    (hdiag : ∀ t, B ≤ t → 0 < (A ^ t) i₀ i₀) {m : ℕ}
    (hm : B + 2 * (Fintype.card n - 1) ≤ m) (i j : n) : 0 < (A ^ m) i j := by
  have hA := hirr.nonneg
  obtain ⟨a, ha, hapos⟩ := Matrix.exists_pow_apply_pos_le_card_sub_one hirr i i₀
  obtain ⟨b, hb, hbpos⟩ := Matrix.exists_pow_apply_pos_le_card_sub_one hirr i₀ j
  have hmid : 0 < (A ^ (m - a - b)) i₀ i₀ := hdiag _ (by omega)
  have hsplit : a + ((m - a - b) + b) = m := by omega
  exact hsplit ▸ pow_add_apply_pos hA hapos (pow_add_apply_pos hA hmid hbpos)

/-- **The effective exponent from coprime cycle lengths.** An irreducible matrix
carrying closed walks of coprime lengths `p, q > 1` at a single coordinate is
entrywise positive at every exponent `≥ p·q + 2·(card n − 1)`.

The exponent is explicit in the data supplied, which is what
`PricedGrammars.Classical.NonnegMatrix.Cyclic`'s `Matrix.isPrimitive_of_isPeriod_one`
cannot offer: there the threshold comes from `Nat.exists_mem_closure_of_ge` and is only known to
exist. -/
theorem pow_apply_pos_of_coprime_returns [Nonempty n] {A : Matrix n n ℝ}
    (hirr : Matrix.IsIrreducible A) {i₀ : n} {p q : ℕ} (hcop : Nat.Coprime p q)
    (hp : 1 < p) (hq : 1 < q) (hpw : 0 < (A ^ p) i₀ i₀) (hqw : 0 < (A ^ q) i₀ i₀)
    {m : ℕ} (hm : p * q + 2 * (Fintype.card n - 1) ≤ m) (i j : n) :
    0 < (A ^ m) i j :=
  pow_apply_pos_of_diag_spread hirr
    (fun _ ht => pow_apply_pos_diag_of_coprime hirr.nonneg hcop hp hq hpw hqw ht) hm i j

/-- The numerical input to `Matrix.pow_apply_pos_of_coprime_returns` needs some threshold: for
the pair `(3, 5)`, the integer `7 = 3 * 5 - 3 - 5` is not a nonnegative combination of `3` and
`5`. The threshold `p·q` used there is not shown to be least. -/
example : ¬ ∃ a b : ℕ, 3 * a + 5 * b = 7 := by
  rintro ⟨a, b, h⟩
  omega

/-- **The loop case, with no number theory.** An irreducible matrix with a
single positive diagonal entry is entrywise positive at every exponent
`≥ 2·(card n − 1)`: reaching the loop and leaving it each cost at most `card n − 1` steps. -/
theorem pow_apply_pos_of_diag_pos_of_le [Nonempty n] {A : Matrix n n ℝ}
    (hirr : Matrix.IsIrreducible A) {i₀ : n} (hloop : 0 < A i₀ i₀) {m : ℕ}
    (hm : 2 * (Fintype.card n - 1) ≤ m) (i j : n) : 0 < (A ^ m) i j :=
  pow_apply_pos_of_diag_spread hirr (B := 0)
    (fun t _ => pow_apply_pos_diag_of_apply_pos hirr.nonneg hloop t) (by omega) i j

/-- **Primitivity, effectively certified.** Two coprime closed-walk lengths `p, q > 1` at one
coordinate of an irreducible matrix make it primitive, with the exponent
`p·q + 2·(card n − 1)`. -/
theorem isPrimitive_of_coprime_returns [Nonempty n] {A : Matrix n n ℝ}
    (hirr : Matrix.IsIrreducible A) {i₀ : n} {p q : ℕ} (hcop : Nat.Coprime p q)
    (hp : 1 < p) (hq : 1 < q) (hpw : 0 < (A ^ p) i₀ i₀) (hqw : 0 < (A ^ q) i₀ i₀) :
    Matrix.IsPrimitive A := by
  refine ⟨hirr.nonneg, p * q + 2 * (Fintype.card n - 1), by nlinarith, fun i j => ?_⟩
  exact pow_apply_pos_of_coprime_returns hirr hcop hp hq hpw hqw le_rfl i j

end Matrix
