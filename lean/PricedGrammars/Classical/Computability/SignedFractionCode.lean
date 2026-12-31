/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Computability.Primrec.List
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Codes of rational numbers with a sign, and their primitive recursive arithmetic

A triple `(a, b, d)` of natural numbers names the rational number `(a - b)/(d + 1)`. Every rational
number has such a code, sums, products and negatives of codes are primitive recursive, and so are
the tests that a code names a number equal to, or below, the number of another code.

## Main definitions

* `SignedFracCode` — the codes, triples of natural numbers.
* `SignedFracCode.toRat` — the rational number a code names.
* `SignedFracCode.ofNat`, `SignedFracCode.neg`, `SignedFracCode.add`, `SignedFracCode.mul`,
  `SignedFracCode.sum`, `SignedFracCode.prod` — the arithmetic on codes.

## Main results

* `SignedFracCode.exists_toRat_eq` — every rational number has a code.
* `SignedFracCode.toRat_add`, `SignedFracCode.toRat_mul`, `SignedFracCode.toRat_neg`,
  `SignedFracCode.toRat_ofNat`, `SignedFracCode.toRat_sum`, `SignedFracCode.toRat_prod` — the
  arithmetic on codes names the arithmetic of the numbers.
* `SignedFracCode.primrec₂_add`, `SignedFracCode.primrec₂_mul`, `SignedFracCode.primrec_neg`,
  `SignedFracCode.primrec_ofNat`, `SignedFracCode.primrec_sum`, `SignedFracCode.primrec_prod` —
  the arithmetic on codes is primitive recursive.
* `SignedFracCode.primrecRel_toRat_eq`, `SignedFracCode.primrecRel_toRat_lt` — equality and strict
  order of the numbers two codes name are primitive recursive relations of the codes.

## Modeling decisions

* The denominator is `d + 1`, so no code names a division by zero, and every triple is a code.
* A number has many codes: the tests compare the numbers named, never the codes.
* The codes carry Mathlib's `Primcodable` instance of a product of copies of `ℕ`.

## Scope

* No normal form of a code is chosen here, and no bound on the size of the codes of sums and
  products is stated.

## Tags

rational number, code, primitive recursive, arithmetic
-/

@[expose] public section

/-- A **code of a rational number with a sign**: the triple `(a, b, d)` names
`(a - b)/(d + 1)`. -/
abbrev SignedFracCode : Type := ℕ × ℕ × ℕ

namespace SignedFracCode

/-- The rational number `(a - b)/(d + 1)` the code `(a, b, d)` names. -/
def toRat (s : SignedFracCode) : ℚ := ((s.1 : ℚ) - s.2.1) / (s.2.2 + 1)

/-- The code of a natural number. -/
def ofNat (n : ℕ) : SignedFracCode := (n, 0, 0)

/-- The code of the negative of the number a code names. -/
def neg (s : SignedFracCode) : SignedFracCode := (s.2.1, s.1, s.2.2)

/-- The code of the sum of the numbers two codes name. -/
def add (s t : SignedFracCode) : SignedFracCode :=
  (s.1 * (t.2.2 + 1) + t.1 * (s.2.2 + 1), s.2.1 * (t.2.2 + 1) + t.2.1 * (s.2.2 + 1),
    (s.2.2 + 1) * (t.2.2 + 1) - 1)

/-- The code of the product of the numbers two codes name. -/
def mul (s t : SignedFracCode) : SignedFracCode :=
  (s.1 * t.1 + s.2.1 * t.2.1, s.1 * t.2.1 + s.2.1 * t.1, (s.2.2 + 1) * (t.2.2 + 1) - 1)

/-- The code of the sum of the numbers the codes on a list name. -/
def sum (l : List SignedFracCode) : SignedFracCode := l.foldr add (ofNat 0)

/-- The code of the product of the numbers the codes on a list name. -/
def prod (l : List SignedFracCode) : SignedFracCode := l.foldr mul (ofNat 1)

/-! ### What the arithmetic names -/

/-- The denominator of a sum or a product of codes, read as a rational number. -/
theorem cast_denominator_mul (a b : ℕ) :
    (((a + 1) * (b + 1) - 1 : ℕ) : ℚ) + 1 = (a + 1) * (b + 1) := by
  have : (a + 1) * (b + 1) - 1 + 1 = (a + 1) * (b + 1) :=
    Nat.sub_add_cancel (Nat.mul_pos a.succ_pos b.succ_pos)
  exact_mod_cast this

/-- The code of a natural number names it. -/
@[simp]
theorem toRat_ofNat (n : ℕ) : (ofNat n).toRat = n := by simp [toRat, ofNat]

/-- The code `neg s` names the negative of the number `s` names. -/
@[simp]
theorem toRat_neg (s : SignedFracCode) : (neg s).toRat = -s.toRat := by
  simp only [toRat, neg]
  ring

/-- The code `add s t` names the sum of the numbers `s` and `t` name. -/
@[simp]
theorem toRat_add (s t : SignedFracCode) : (add s t).toRat = s.toRat + t.toRat := by
  simp only [toRat, add, cast_denominator_mul]
  push_cast
  have h1 : (s.2.2 : ℚ) + 1 ≠ 0 := by positivity
  have h2 : (t.2.2 : ℚ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- The code `mul s t` names the product of the numbers `s` and `t` name. -/
@[simp]
theorem toRat_mul (s t : SignedFracCode) : (mul s t).toRat = s.toRat * t.toRat := by
  simp only [toRat, mul, cast_denominator_mul]
  push_cast
  have h1 : (s.2.2 : ℚ) + 1 ≠ 0 := by positivity
  have h2 : (t.2.2 : ℚ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- The code `sum l` names the sum of the numbers the codes on `l` name. -/
@[simp]
theorem toRat_sum (l : List SignedFracCode) : (sum l).toRat = (l.map toRat).sum := by
  induction l with
  | nil => simp [sum]
  | cons a l ih => simpa [sum] using ih

/-- The code `prod l` names the product of the numbers the codes on `l` name. -/
@[simp]
theorem toRat_prod (l : List SignedFracCode) : (prod l).toRat = (l.map toRat).prod := by
  induction l with
  | nil => simp [prod]
  | cons a l ih =>
    simp only [prod, List.foldr_cons, toRat_mul, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih]

/-- **Every rational number has a code.** -/
theorem exists_toRat_eq (q : ℚ) : ∃ s : SignedFracCode, s.toRat = q := by
  refine ⟨(q.num.toNat, (-q.num).toNat, q.den - 1), ?_⟩
  have h2 : ((q.den - 1 : ℕ) : ℚ) + 1 = q.den := by
    exact_mod_cast Nat.sub_add_cancel q.den_pos
  have h3 : ((q.num.toNat : ℕ) : ℚ) - ((-q.num).toNat : ℕ) = (q.num : ℚ) := by
    exact_mod_cast Int.toNat_sub_toNat_neg q.num
  simp only [toRat, h2, h3]
  exact Rat.num_div_den q

/-- The order of the numbers two codes name, read on the entries of the codes. -/
theorem toRat_lt_toRat_iff (s t : SignedFracCode) : s.toRat < t.toRat ↔
    s.1 * (t.2.2 + 1) + t.2.1 * (s.2.2 + 1) < t.1 * (s.2.2 + 1) + s.2.1 * (t.2.2 + 1) := by
  rw [toRat, toRat, div_lt_div_iff₀ (by positivity) (by positivity),
    ← Nat.cast_lt (α := ℚ)]
  push_cast
  constructor <;> intro h <;> linarith

/-! ### The arithmetic is primitive recursive -/

section Primrec

open _root_.Primrec

/-- The code of a natural number is primitive recursive in the number. -/
theorem primrec_ofNat : Primrec ofNat := Primrec.id.pair (const (0, 0))

/-- The negative of a code is primitive recursive. -/
theorem primrec_neg : Primrec neg :=
  (fst.comp snd).pair (fst.pair (snd.comp snd))

/-- The sum of two codes is primitive recursive. -/
theorem primrec₂_add : Primrec₂ add := by
  have a : Primrec fun y : SignedFracCode × SignedFracCode ↦ y.1.2.2 + 1 :=
    succ.comp (snd.comp (snd.comp fst))
  have b : Primrec fun y : SignedFracCode × SignedFracCode ↦ y.2.2.2 + 1 :=
    succ.comp (snd.comp (snd.comp snd))
  exact (nat_add.comp (nat_mul.comp (fst.comp fst) b) (nat_mul.comp (fst.comp snd) a)).pair
    ((nat_add.comp (nat_mul.comp (fst.comp (snd.comp fst)) b)
      (nat_mul.comp (fst.comp (snd.comp snd)) a)).pair
        (nat_sub.comp (nat_mul.comp a b) (const 1)))

/-- The product of two codes is primitive recursive. -/
theorem primrec₂_mul : Primrec₂ mul := by
  have a : Primrec fun y : SignedFracCode × SignedFracCode ↦ y.1.2.2 + 1 :=
    succ.comp (snd.comp (snd.comp fst))
  have b : Primrec fun y : SignedFracCode × SignedFracCode ↦ y.2.2.2 + 1 :=
    succ.comp (snd.comp (snd.comp snd))
  have a1 : Primrec fun y : SignedFracCode × SignedFracCode ↦ y.1.1 := fst.comp fst
  have a2 : Primrec fun y : SignedFracCode × SignedFracCode ↦ y.1.2.1 := fst.comp (snd.comp fst)
  have b1 : Primrec fun y : SignedFracCode × SignedFracCode ↦ y.2.1 := fst.comp snd
  have b2 : Primrec fun y : SignedFracCode × SignedFracCode ↦ y.2.2.1 := fst.comp (snd.comp snd)
  exact (nat_add.comp (nat_mul.comp a1 b1) (nat_mul.comp a2 b2)).pair
    ((nat_add.comp (nat_mul.comp a1 b2) (nat_mul.comp a2 b1)).pair
      (nat_sub.comp (nat_mul.comp a b) (const 1)))

/-- The sum of a list of codes is primitive recursive. -/
theorem primrec_sum : Primrec sum :=
  list_foldr Primrec.id (const (ofNat 0))
    (primrec₂_add.comp (fst.comp snd) (snd.comp snd)).to₂

/-- The product of a list of codes is primitive recursive. -/
theorem primrec_prod : Primrec prod :=
  list_foldr Primrec.id (const (ofNat 1))
    (primrec₂_mul.comp (fst.comp snd) (snd.comp snd)).to₂

/-- "The number of the first code is below the number of the second" is a primitive recursive
relation of the codes. -/
theorem primrecRel_toRat_lt :
    PrimrecRel fun s t : SignedFracCode ↦ s.toRat < t.toRat := by
  have a : Primrec fun y : SignedFracCode × SignedFracCode ↦ y.1.2.2 + 1 :=
    succ.comp (snd.comp (snd.comp fst))
  have b : Primrec fun y : SignedFracCode × SignedFracCode ↦ y.2.2.2 + 1 :=
    succ.comp (snd.comp (snd.comp snd))
  have h : PrimrecPred fun y : SignedFracCode × SignedFracCode ↦
      y.1.1 * (y.2.2.2 + 1) + y.2.2.1 * (y.1.2.2 + 1) <
        y.2.1 * (y.1.2.2 + 1) + y.1.2.1 * (y.2.2.2 + 1) :=
    nat_lt.comp
      (nat_add.comp (nat_mul.comp (fst.comp fst) b) (nat_mul.comp (fst.comp (snd.comp snd)) a))
      (nat_add.comp (nat_mul.comp (fst.comp snd) a) (nat_mul.comp (fst.comp (snd.comp fst)) b))
  exact PrimrecPred.of_eq h fun y ↦ (toRat_lt_toRat_iff y.1 y.2).symm

/-- "The two codes name the same number" is a primitive recursive relation of the codes. -/
theorem primrecRel_toRat_eq :
    PrimrecRel fun s t : SignedFracCode ↦ s.toRat = t.toRat := by
  have h1 : PrimrecPred fun y : SignedFracCode × SignedFracCode ↦ y.1.toRat < y.2.toRat :=
    primrecRel_toRat_lt
  have h2 : PrimrecPred fun y : SignedFracCode × SignedFracCode ↦ y.2.toRat < y.1.toRat :=
    primrecRel_toRat_lt.comp snd fst
  refine PrimrecPred.of_eq (h1.not.and h2.not) fun y ↦ ?_
  rw [not_lt, not_lt, and_comm]
  exact le_antisymm_iff.symm

end Primrec

end SignedFracCode
