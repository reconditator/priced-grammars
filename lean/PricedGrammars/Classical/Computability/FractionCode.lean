/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.ENNReal.Inv
import PricedGrammars.Classical.Computability.PrimrecElementary

/-!
# Fraction codes: the rational points of `[0, ∞]` and `∞`, with primitive recursive arithmetic

A fraction code is either `none` or a pair of naturals `(a, b)`. It names a point of `[0, ∞]`:
`none` names `∞` and `some (a, b)` names `a / (b + 1)`. The arithmetic of `[0, ∞]` on these
points is carried by functions on the codes, each primitive recursive, each with the equation
that says which operation of `[0, ∞]` it computes.

## Main definitions

* `FracCode` — the type of fraction codes, `Option (ℕ × ℕ)`.
* `ENNReal.ofFracCode` — the point of `[0, ∞]` a fraction code names.
* `FracCode.ofNat`, `FracCode.add`, `FracCode.natMul`, `FracCode.mul`, `FracCode.inv`,
  `FracCode.div`, `FracCode.sub`, `FracCode.pow`, `FracCode.min`, `FracCode.max`,
  `FracCode.sum`, `FracCode.prod` — the code of a natural number, and the sum, the multiple by
  a natural, the product, the inverse, the quotient, the truncated difference, the natural
  power, the minimum, the maximum, the sum of a list and the product of a list, on codes.
* `FracCode.ble`, `FracCode.blt` — the Boolean tests of `≤` and `<` between the points two
  codes name.

## Main results

The statements about the operations and comparisons on codes carry no hypothesis: each holds for all
codes, `none` included, with the conventions of `[0, ∞]` (`0 * ∞ = 0`, `∞ - ∞ = 0`, `0⁻¹ = ∞`,
`∞⁻¹ = 0`, `0 / 0 = 0`, `∞ / ∞ = 0`, `0 ^ 0 = 1`).

* `ENNReal.ofFracCode_add`, `ENNReal.ofFracCode_natMul`, `ENNReal.ofFracCode_mul`,
  `ENNReal.ofFracCode_inv`, `ENNReal.ofFracCode_div`, `ENNReal.ofFracCode_sub`,
  `ENNReal.ofFracCode_pow`, `ENNReal.ofFracCode_min`, `ENNReal.ofFracCode_max`,
  `ENNReal.ofFracCode_sum`, `ENNReal.ofFracCode_prod`, `ENNReal.ofFracCode_ofNat` — each
  function on codes computes the operation of `[0, ∞]` of its name.
* `FracCode.ble_iff`, `FracCode.blt_iff` — the Boolean tests decide `≤` and `<` between the
  named points.
* `FracCode.primrec₂_add`, `FracCode.primrec₂_natMul`, `FracCode.primrec₂_mul`,
  `FracCode.primrec_inv`, `FracCode.primrec₂_div`, `FracCode.primrec₂_sub`,
  `FracCode.primrec₂_pow`, `FracCode.primrec₂_ble`, `FracCode.primrec₂_blt`,
  `FracCode.primrec₂_min`, `FracCode.primrec₂_max`, `FracCode.primrec_sum`,
  `FracCode.primrec_prod`, `FracCode.primrec_ofNat` — each function on codes is primitive
  recursive.
* `FracCode.primrecRel_ofFracCode_le`, `FracCode.primrecRel_ofFracCode_lt` — the order and
  the strict order between the named points are primitive recursive relations on codes.
* `ENNReal.ofFracCode_eq_top_iff`, `ENNReal.ofFracCode_some_eq_zero_iff` — a code names `∞`
  exactly when it is `none`, and `some p` names `0` exactly when its numerator `p.1` is `0`.
* `ENNReal.exists_ofFracCode_some_eq_coe_nnratCast` — every nonnegative rational is named by
  a code. `ENNReal.ofReal_natCast_div_natCast` — the quotient `A / D` of two naturals, `D`
  positive, is named by the code `some (A, D - 1)`.
* `ENNReal.exists_ofFracCode_some_btwn` — a point named by a code lies strictly between any two
  points `a < b` of `[0, ∞]`.
* `ENNReal.ofFracCode_pow_half` — the `k`-th power on codes of the code `(1, 1)` names
  `2⁻¹ ^ k`.

## Modeling decisions

* The denominator is stored as its predecessor, so that every pair is a code and the
  denominator `b + 1` is never zero. The functions return the pairs their formulas give,
  without reducing to lowest terms; two codes are compared as points, through `FracCode.ble`
  and `FracCode.blt`, not by equality of codes.
* The codes are pairs of naturals under the pairing code of `ℕ × ℕ`, not the rationals of
  Mathlib under its code of `ℚ`: the arithmetic on codes is then natural-number arithmetic,
  and nothing here relates the two codings.
* Values are in `ℝ≥0∞`, where `∞` is a point with a code; subtraction is the truncated
  subtraction of `ℝ≥0∞`, and division is multiplication by the inverse, as there.
* The comparisons are `Bool`-valued functions; `FracCode.primrecRel_ofFracCode_le` and
  `FracCode.primrecRel_ofFracCode_lt` restate them as relations, with decidability supplied by
  the tests.

## Scope

* Of irrational points of `[0, ∞]` the module says only that a named point lies between any two
  points (`ENNReal.exists_ofFracCode_some_btwn`); it defines no notion of a computable point or
  family.
* No function here reduces a fraction to lowest terms, and no bound on the size of the
  numerators and denominators produced is stated.
* Primitive recursiveness is stated for the functions and the two order relations on codes
  only; `ENNReal.ofFracCode` itself takes values in `ℝ≥0∞`, for which no coding is used here.

## Tags

fraction code, rational arithmetic, primitive recursive, extended nonnegative reals
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

/-- A **fraction code**: `none`, or a pair of naturals `(a, b)` read as the numerator `a` and
the denominator `b + 1`. -/
abbrev FracCode : Type := Option (ℕ × ℕ)

namespace ENNReal

/-- The point of `[0, ∞]` a fraction code names: `∞` for `none`, and `a / (b + 1)` for
`some (a, b)`. -/
def ofFracCode : FracCode → ℝ≥0∞
  | none => ⊤
  | some p => p.1 / (p.2 + 1)

@[simp]
theorem ofFracCode_none : ofFracCode none = ⊤ := rfl

@[simp]
theorem ofFracCode_some (p : ℕ × ℕ) : ofFracCode (some p) = p.1 / (p.2 + 1) := rfl

/-- The point named by `some p` is the nonnegative real `p.1 / (p.2 + 1)`. -/
theorem ofFracCode_some_eq_coe (p : ℕ × ℕ) :
    ofFracCode (some p) = ((p.1 / (p.2 + 1) : ℝ≥0) : ℝ≥0∞) := by
  rw [ofFracCode_some, ENNReal.coe_div (Nat.cast_add_one_ne_zero p.2)]
  simp

theorem ofFracCode_some_ne_top (p : ℕ × ℕ) : ofFracCode (some p) ≠ ⊤ := by
  rw [ofFracCode_some_eq_coe]
  exact coe_ne_top

/-- A code names `∞` exactly when it is `none`. -/
theorem ofFracCode_eq_top_iff {c : FracCode} : ofFracCode c = ⊤ ↔ c = none := by
  cases c with
  | none => simp
  | some p => simpa using ofFracCode_some_ne_top p

/-- The code `some p` names `0` exactly when its numerator is `0`. -/
theorem ofFracCode_some_eq_zero_iff (p : ℕ × ℕ) : ofFracCode (some p) = 0 ↔ p.1 = 0 := by
  simp [ENNReal.div_eq_zero_iff]

end ENNReal

namespace FracCode

open ENNReal

/-- The code `(n, 0)` of a natural number. -/
def ofNat (n : ℕ) : FracCode := some (n, 0)

/-- The sum on codes: `∞` when either is `none`, and the two fractions over the product of
their denominators otherwise. -/
def add (c d : FracCode) : FracCode :=
  match c, d with
  | some p, some q => some (p.1 * (q.2 + 1) + q.1 * (p.2 + 1), p.2 * q.2 + p.2 + q.2)
  | _, _ => none

/-- The product on codes, with `0 * ∞ = 0`: a code with numerator `0` times `none` is the code
of `0`. -/
def mul (c d : FracCode) : FracCode :=
  match c, d with
  | some p, some q => some (p.1 * q.1, p.2 * q.2 + p.2 + q.2)
  | some p, none => if p.1 = 0 then some (0, 0) else none
  | none, some q => if q.1 = 0 then some (0, 0) else none
  | none, none => none

/-- The multiple of a code by a natural number. -/
def natMul (n : ℕ) (c : FracCode) : FracCode := mul (ofNat n) c

/-- The inverse on codes: `none` goes to the code of `0`, a code with numerator `0` to `none`,
and `(a + 1) / (b + 1)` to `(b + 1) / (a + 1)`. -/
def inv : FracCode → FracCode
  | none => some (0, 0)
  | some p => if p.1 = 0 then none else some (p.2 + 1, p.1 - 1)

/-- The quotient on codes: the product with the inverse. -/
def div (c d : FracCode) : FracCode := mul c (inv d)

/-- The truncated difference on codes: the code of `0` when the second is `none`, `none` when
only the first is, and the truncated difference of the cross products over the product of the
denominators otherwise. -/
def sub (c d : FracCode) : FracCode :=
  match c, d with
  | _, none => some (0, 0)
  | none, some _ => none
  | some p, some q => some (p.1 * (q.2 + 1) - q.1 * (p.2 + 1), p.2 * q.2 + p.2 + q.2)

/-- The natural power on codes: the iterated product, from the code of `1`. -/
def pow (c : FracCode) (k : ℕ) : FracCode := (mul c)^[k] (ofNat 1)

/-- The Boolean test of `≤` between the points two codes name: the comparison of the cross
products, with `none` above every code. -/
def ble (c d : FracCode) : Bool :=
  match c, d with
  | _, none => true
  | none, some _ => false
  | some p, some q => decide (p.1 * (q.2 + 1) ≤ q.1 * (p.2 + 1))

/-- The Boolean test of `<` between the points two codes name. -/
def blt (c d : FracCode) : Bool := !ble d c

/-- A code of the smaller of the two points: the first code when the points are equal. -/
def min (c d : FracCode) : FracCode := bif ble c d then c else d

/-- A code of the larger of the two points: the second code when the points are equal. -/
def max (c d : FracCode) : FracCode := bif ble c d then d else c

/-- The sum of a list of codes, the code of `0` for the empty list. -/
def sum (l : List FracCode) : FracCode := l.foldr add (ofNat 0)

/-- The **product of a list of fraction codes**; the empty list gives the code of `1`. -/
def prod (l : List FracCode) : FracCode := l.foldr mul (ofNat 1)

end FracCode

namespace ENNReal

open FracCode

/-- The code of a natural number names it. -/
@[simp]
theorem ofFracCode_ofNat (n : ℕ) : ofFracCode (ofNat n) = n := by
  simp [ofNat]

/-- **The sum on codes computes the sum** of `[0, ∞]`. -/
@[simp]
theorem ofFracCode_add (c d : FracCode) :
    ofFracCode (add c d) = ofFracCode c + ofFracCode d := by
  match c, d with
  | none, _ => simp [add]
  | some p, none => simp [add]
  | some p, some q =>
    simp only [add, ofFracCode_some_eq_coe, ← coe_add]
    congr 1
    push_cast
    field_simp
    ring

/-- **The product on codes computes the product** of `[0, ∞]`, `0 * ∞ = 0` included. -/
@[simp]
theorem ofFracCode_mul (c d : FracCode) :
    ofFracCode (mul c d) = ofFracCode c * ofFracCode d := by
  match c, d with
  | none, none => simp [mul]
  | none, some q =>
    by_cases h : q.1 = 0
    · simp [mul, h]
    · rw [mul, if_neg h, ofFracCode_none,
        ENNReal.top_mul (mt (ofFracCode_some_eq_zero_iff q).1 h)]
  | some p, none =>
    by_cases h : p.1 = 0
    · simp [mul, h]
    · rw [mul, if_neg h, ofFracCode_none,
        ENNReal.mul_top (mt (ofFracCode_some_eq_zero_iff p).1 h)]
  | some p, some q =>
    simp only [mul, ofFracCode_some_eq_coe, ← coe_mul]
    congr 1
    push_cast
    field_simp
    ring

/-- The multiple on codes computes the multiple by a natural number. -/
@[simp]
theorem ofFracCode_natMul (n : ℕ) (c : FracCode) :
    ofFracCode (natMul n c) = n * ofFracCode c := by
  rw [natMul, ofFracCode_mul, ofFracCode_ofNat]

/-- **The inverse on codes computes the inverse** of `[0, ∞]`, with `0⁻¹ = ∞` and `∞⁻¹ = 0`. -/
@[simp]
theorem ofFracCode_inv (c : FracCode) : ofFracCode (inv c) = (ofFracCode c)⁻¹ := by
  match c with
  | none => simp [inv]
  | some p =>
    by_cases h : p.1 = 0
    · simp [inv, h]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h
      rw [inv, if_neg h, ofFracCode_some, ofFracCode_some,
        ENNReal.inv_div (Or.inl (by simp)) (Or.inl (by simp)), hk]
      push_cast
      simp

/-- **The quotient on codes computes the quotient** of `[0, ∞]`. -/
@[simp]
theorem ofFracCode_div (c d : FracCode) :
    ofFracCode (div c d) = ofFracCode c / ofFracCode d := by
  rw [div, ofFracCode_mul, ofFracCode_inv, div_eq_mul_inv]

/-- **The difference on codes computes the truncated difference** of `[0, ∞]`. -/
@[simp]
theorem ofFracCode_sub (c d : FracCode) :
    ofFracCode (sub c d) = ofFracCode c - ofFracCode d := by
  match c, d with
  | none, none => simp [sub]
  | some p, none => simp [sub]
  | none, some q =>
    rw [sub, ofFracCode_none, ENNReal.top_sub (ofFracCode_some_ne_top q)]
  | some p, some q =>
    simp only [sub, ofFracCode_some_eq_coe, ← coe_sub]
    congr 1
    rw [Nat.cast_tsub, tsub_div]
    congr 1 <;>
    · push_cast
      field_simp
      ring

/-- The power on codes computes the natural power. -/
@[simp]
theorem ofFracCode_pow (c : FracCode) (k : ℕ) : ofFracCode (pow c k) = ofFracCode c ^ k := by
  induction k with
  | zero => simp [pow]
  | succ k ih =>
    rw [pow, Function.iterate_succ_apply', ofFracCode_mul, ← pow, ih, pow_succ']

/-- **The sum of a list of codes computes the sum** of the points they name. -/
@[simp]
theorem ofFracCode_sum (l : List FracCode) :
    ofFracCode (sum l) = (l.map ofFracCode).sum := by
  induction l with
  | nil => simp [sum]
  | cons c l ih => rw [sum, List.foldr_cons, ofFracCode_add, ← sum, ih, List.map_cons,
      List.sum_cons]

/-- **The product of a list of codes computes the product** of the points they name. -/
@[simp]
theorem ofFracCode_prod (l : List FracCode) :
    ofFracCode (prod l) = (l.map ofFracCode).prod := by
  induction l with
  | nil => simp [prod]
  | cons c l ih => rw [prod, List.foldr_cons, ofFracCode_mul, ← prod, ih, List.map_cons,
      List.prod_cons]

/-- The code `(1, 1)` names one half, so its `k`-th power on codes names `2⁻¹ ^ k`. -/
theorem ofFracCode_pow_half (k : ℕ) : ofFracCode (pow (some (1, 1)) k) = 2⁻¹ ^ k := by
  rw [ofFracCode_pow, ofFracCode_some]
  simp [one_add_one_eq_two]

end ENNReal

namespace FracCode

open ENNReal

/-- **The Boolean test decides the order** between the points two codes name. -/
theorem ble_iff {c d : FracCode} : ble c d = true ↔ ofFracCode c ≤ ofFracCode d := by
  match c, d with
  | none, none => simp [ble]
  | some p, none => simp [ble]
  | none, some q => simpa [ble] using ofFracCode_some_ne_top q
  | some p, some q =>
    rw [ofFracCode_some_eq_coe, ofFracCode_some_eq_coe, coe_le_coe,
      div_le_div_iff₀ (by positivity) (by positivity)]
    simp only [ble, decide_eq_true_eq]
    exact_mod_cast Iff.rfl

/-- **The Boolean test decides the strict order** between the points two codes name. -/
theorem blt_iff {c d : FracCode} : blt c d = true ↔ ofFracCode c < ofFracCode d := by
  rw [blt, Bool.not_eq_true', ← Bool.not_eq_true, ble_iff, not_le]

end FracCode

namespace ENNReal

open FracCode

/-- The minimum on codes computes the minimum. -/
@[simp]
theorem ofFracCode_min (c d : FracCode) :
    ofFracCode (FracCode.min c d) = min (ofFracCode c) (ofFracCode d) := by
  cases h : ble c d
  · have h' : ofFracCode d < ofFracCode c := blt_iff.1 (by rw [blt, h, Bool.not_false])
    rw [FracCode.min, h, cond_false, min_eq_right h'.le]
  · rw [FracCode.min, h, cond_true, min_eq_left (ble_iff.1 h)]

/-- The maximum on codes computes the maximum. -/
@[simp]
theorem ofFracCode_max (c d : FracCode) :
    ofFracCode (FracCode.max c d) = max (ofFracCode c) (ofFracCode d) := by
  cases h : ble c d
  · have h' : ofFracCode d < ofFracCode c := blt_iff.1 (by rw [blt, h, Bool.not_false])
    rw [FracCode.max, h, cond_false, max_eq_left h'.le]
  · rw [FracCode.max, h, cond_true, max_eq_right (ble_iff.1 h)]

/-- **Every nonnegative rational is named by a code.** -/
theorem exists_ofFracCode_some_eq_coe_nnratCast (q : ℚ≥0) :
    ∃ p : ℕ × ℕ, ofFracCode (some p) = ((q : ℝ≥0) : ℝ≥0∞) := by
  refine ⟨(q.num, q.den - 1), ?_⟩
  rw [ofFracCode_some_eq_coe, NNRat.cast_def]
  congr 2
  exact_mod_cast Nat.succ_pred_eq_of_pos q.den_pos

/-- **A fraction lies strictly between** any two points `a < b` of `[0, ∞]`. -/
theorem exists_ofFracCode_some_btwn {a b : ℝ≥0∞} (h : a < b) :
    ∃ p : ℕ × ℕ, a < ofFracCode (some p) ∧ ofFracCode (some p) < b := by
  obtain ⟨q, hq0, haq, hqb⟩ := ENNReal.lt_iff_exists_rat_btwn.1 h
  obtain ⟨p, hp⟩ := exists_ofFracCode_some_eq_coe_nnratCast q.toNNRat
  have hq : (q.toNNRat : ℝ≥0) = Real.toNNReal q := by
    ext
    rw [Real.coe_toNNReal _ (by exact_mod_cast hq0)]
    exact (Rat.cast_nnratCast (K := ℝ) q.toNNRat).symm.trans (by rw [Rat.coe_toNNRat q hq0])
  rw [hq] at hp
  exact ⟨p, by rwa [hp], by rwa [hp]⟩

/-- A quotient of two naturals, the second positive, is the point its fraction code names. -/
theorem ofReal_natCast_div_natCast (A : ℕ) {D : ℕ} (hD : 0 < D) :
    ENNReal.ofReal ((A : ℝ) / D) = ofFracCode (some (A, D - 1)) := by
  rw [ofFracCode_some, ENNReal.ofReal_div_of_pos (by exact_mod_cast hD),
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  congr 1
  exact_mod_cast (Nat.sub_add_cancel hD).symm

end ENNReal

namespace FracCode

open ENNReal

/-- **The code of a natural number is a primitive recursive function of the number.** -/
theorem primrec_ofNat : Primrec ofNat :=
  Primrec.option_some.comp (Primrec.pair Primrec.id (Primrec.const 0))

/-- **The sum on codes is primitive recursive.** -/
theorem primrec₂_add : Primrec₂ add := by
  have a : Primrec fun x : (ℕ × ℕ) × (ℕ × ℕ) ↦ x.1.1 := Primrec.fst.comp Primrec.fst
  have b : Primrec fun x : (ℕ × ℕ) × (ℕ × ℕ) ↦ x.1.2 := Primrec.snd.comp Primrec.fst
  have c : Primrec fun x : (ℕ × ℕ) × (ℕ × ℕ) ↦ x.2.1 := Primrec.fst.comp Primrec.snd
  have d : Primrec fun x : (ℕ × ℕ) × (ℕ × ℕ) ↦ x.2.2 := Primrec.snd.comp Primrec.snd
  have h : Primrec₂ fun p q : ℕ × ℕ ↦
      (some (p.1 * (q.2 + 1) + q.1 * (p.2 + 1), p.2 * q.2 + p.2 + q.2) : FracCode) :=
    Primrec.option_some.comp (Primrec.pair
      (Primrec.nat_add.comp (Primrec.nat_mul.comp a (Primrec.succ.comp d))
        (Primrec.nat_mul.comp c (Primrec.succ.comp b)))
      (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp b d) b) d))
  exact (Primrec.option_elim₂ none h (Primrec.const none) (Primrec.const none)).of_eq
    fun c d ↦ by cases c <;> cases d <;> rfl

/-- **The product on codes is primitive recursive.** -/
theorem primrec₂_mul : Primrec₂ mul := by
  have a : Primrec fun x : (ℕ × ℕ) × (ℕ × ℕ) ↦ x.1.1 := Primrec.fst.comp Primrec.fst
  have b : Primrec fun x : (ℕ × ℕ) × (ℕ × ℕ) ↦ x.1.2 := Primrec.snd.comp Primrec.fst
  have c : Primrec fun x : (ℕ × ℕ) × (ℕ × ℕ) ↦ x.2.1 := Primrec.fst.comp Primrec.snd
  have d : Primrec fun x : (ℕ × ℕ) × (ℕ × ℕ) ↦ x.2.2 := Primrec.snd.comp Primrec.snd
  have h : Primrec₂ fun p q : ℕ × ℕ ↦
      (some (p.1 * q.1, p.2 * q.2 + p.2 + q.2) : FracCode) :=
    Primrec.option_some.comp (Primrec.pair (Primrec.nat_mul.comp a c)
      (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp b d) b) d))
  have g : Primrec fun p : ℕ × ℕ ↦ (if p.1 = 0 then some (0, 0) else none : FracCode) :=
    Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0)) (Primrec.const _)
      (Primrec.const _)
  exact (Primrec.option_elim₂ none h g g).of_eq fun c d ↦ by cases c <;> cases d <;> rfl

/-- **The multiple of a code by a natural number is primitive recursive.** -/
theorem primrec₂_natMul : Primrec₂ natMul :=
  primrec₂_mul.comp (primrec_ofNat.comp Primrec.fst) Primrec.snd

/-- **The inverse on codes is primitive recursive.** -/
theorem primrec_inv : Primrec inv := by
  have h : Primrec fun p : ℕ × ℕ ↦
      (if p.1 = 0 then none else some (p.2 + 1, p.1 - 1) : FracCode) :=
    Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0)) (Primrec.const _)
      (Primrec.option_some.comp (Primrec.pair (Primrec.succ.comp Primrec.snd)
        (Primrec.pred.comp Primrec.fst)))
  exact (Primrec.option_casesOn Primrec.id (Primrec.const (some (0, 0)))
    (h.comp Primrec.snd).to₂).of_eq fun c ↦ by cases c <;> rfl

/-- **The quotient on codes is primitive recursive.** -/
theorem primrec₂_div : Primrec₂ div :=
  primrec₂_mul.comp Primrec.fst (primrec_inv.comp Primrec.snd)

/-- **The truncated difference on codes is primitive recursive.** -/
theorem primrec₂_sub : Primrec₂ sub := by
  have a : Primrec fun x : (ℕ × ℕ) × (ℕ × ℕ) ↦ x.1.1 := Primrec.fst.comp Primrec.fst
  have b : Primrec fun x : (ℕ × ℕ) × (ℕ × ℕ) ↦ x.1.2 := Primrec.snd.comp Primrec.fst
  have c : Primrec fun x : (ℕ × ℕ) × (ℕ × ℕ) ↦ x.2.1 := Primrec.fst.comp Primrec.snd
  have d : Primrec fun x : (ℕ × ℕ) × (ℕ × ℕ) ↦ x.2.2 := Primrec.snd.comp Primrec.snd
  have h : Primrec₂ fun p q : ℕ × ℕ ↦
      (some (p.1 * (q.2 + 1) - q.1 * (p.2 + 1), p.2 * q.2 + p.2 + q.2) : FracCode) :=
    Primrec.option_some.comp (Primrec.pair
      (Primrec.nat_sub.comp (Primrec.nat_mul.comp a (Primrec.succ.comp d))
        (Primrec.nat_mul.comp c (Primrec.succ.comp b)))
      (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp b d) b) d))
  exact (Primrec.option_elim₂ (some (0, 0)) h (Primrec.const (some (0, 0)))
    (Primrec.const none)).of_eq fun c d ↦ by cases c <;> cases d <;> rfl

/-- **The natural power on codes is primitive recursive.** -/
theorem primrec₂_pow : Primrec₂ pow :=
  Primrec.nat_iterate Primrec.snd (Primrec.const (ofNat 1))
    (primrec₂_mul.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂

/-- **The Boolean test of `≤` on codes is primitive recursive.** -/
theorem primrec₂_ble : Primrec₂ ble := by
  have a : Primrec fun x : (ℕ × ℕ) × (ℕ × ℕ) ↦ x.1.1 := Primrec.fst.comp Primrec.fst
  have b : Primrec fun x : (ℕ × ℕ) × (ℕ × ℕ) ↦ x.1.2 := Primrec.snd.comp Primrec.fst
  have c : Primrec fun x : (ℕ × ℕ) × (ℕ × ℕ) ↦ x.2.1 := Primrec.fst.comp Primrec.snd
  have d : Primrec fun x : (ℕ × ℕ) × (ℕ × ℕ) ↦ x.2.2 := Primrec.snd.comp Primrec.snd
  have h : Primrec₂ fun p q : ℕ × ℕ ↦ decide (p.1 * (q.2 + 1) ≤ q.1 * (p.2 + 1)) :=
    (Primrec.nat_le.comp (Primrec.nat_mul.comp a (Primrec.succ.comp d))
      (Primrec.nat_mul.comp c (Primrec.succ.comp b))).decide
  exact (Primrec.option_elim₂ true h (Primrec.const true) (Primrec.const false)).of_eq
    fun c d ↦ by cases c <;> cases d <;> rfl

/-- **The Boolean test of `<` on codes is primitive recursive.** -/
theorem primrec₂_blt : Primrec₂ blt :=
  Primrec.not.comp (primrec₂_ble.comp Primrec.snd Primrec.fst)

/-- **The minimum on codes is primitive recursive.** -/
theorem primrec₂_min : Primrec₂ FracCode.min :=
  Primrec.cond primrec₂_ble Primrec.fst Primrec.snd

/-- **The maximum on codes is primitive recursive.** -/
theorem primrec₂_max : Primrec₂ FracCode.max :=
  Primrec.cond primrec₂_ble Primrec.snd Primrec.fst

/-- **The sum of a list of codes is a primitive recursive function of the list.** -/
theorem primrec_sum : Primrec sum :=
  Primrec.list_foldr Primrec.id (Primrec.const (ofNat 0))
    (primrec₂_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

/-- The product of a list of fraction codes is a primitive recursive function of the list. -/
theorem primrec_prod : Primrec prod :=
  Primrec.list_foldr Primrec.id (Primrec.const (ofNat 1))
    (primrec₂_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

/-- **The order between the points two codes name is a primitive recursive relation.** -/
theorem primrecRel_ofFracCode_le :
    PrimrecRel fun c d : FracCode ↦ ofFracCode c ≤ ofFracCode d :=
  (Primrec.eq.comp₂ primrec₂_ble (Primrec₂.const true)).of_eq fun _ _ ↦ ble_iff

/-- **The strict order between the points two codes name is a primitive recursive
relation.** -/
theorem primrecRel_ofFracCode_lt :
    PrimrecRel fun c d : FracCode ↦ ofFracCode c < ofFracCode d :=
  (Primrec.eq.comp₂ primrec₂_blt (Primrec₂.const true)).of_eq fun _ _ ↦ blt_iff

end FracCode
