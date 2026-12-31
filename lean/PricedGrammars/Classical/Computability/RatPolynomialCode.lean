/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import PricedGrammars.Classical.Computability.SignedFractionCode
import Mathlib.Data.List.GetD

/-!
# Codes of rational polynomials, and substitution as a primitive recursive operation

A list of codes of rational numbers names the polynomial in one variable with these coefficients.
A list of terms, each a code of a rational number with a list of variable numbers, names a
polynomial in the variables `X 0, X 1, …`. Sums and products of coefficient lists are primitive
recursive, and so is the coefficient list obtained by putting polynomials in one variable for the
variables of a polynomial in many: whether the result is the zero polynomial is read on its
coefficients.

## Main definitions

* `RatCoeffList`, `RatCoeffList.toPolynomial` — the coefficient lists and the polynomials in one
  variable they name.
* `RatCoeffList.add`, `RatCoeffList.scale`, `RatCoeffList.mul`, `RatCoeffList.sum`,
  `RatCoeffList.prod` — the arithmetic on coefficient lists.
* `RatPolyCode`, `RatPolyCode.toMvPolynomial` — the lists of terms and the polynomials in many
  variables they name.
* `RatPolyCode.subst` — the coefficient list of a polynomial in many variables with coefficient
  lists put for its variables.

## Main results

* `RatCoeffList.exists_toPolynomial_eq`, `RatPolyCode.exists_toMvPolynomial_eq` — every rational
  polynomial, in one variable and in many, has a code.
* `RatCoeffList.toPolynomial_eq_zero_iff` — a coefficient list names the zero polynomial exactly
  when each of its codes names zero.
* `RatPolyCode.toPolynomial_subst` — the substitution on codes names the substitution on
  polynomials.
* `RatPolyCode.primrec₂_subst`, `RatCoeffList.primrec₂_add`, `RatCoeffList.primrec₂_mul` — these
  operations are primitive recursive.

## Modeling decisions

* A coefficient list starts with the constant coefficient; trailing codes of zero are allowed, so a
  polynomial has many codes.
* A term lists its variables with repetition, in any order; the empty list is the constant term. A
  polynomial may have several terms with the same variables.
* A variable whose number is past the end of the list of substituted polynomials is replaced by the
  zero polynomial.

## Scope

* Rational coefficients only. No normal form of a code is chosen here, and no bound on the size of
  the codes is stated.

## Tags

polynomial, code, primitive recursive, substitution
-/

@[expose] public section

/-- A **coefficient list**: codes of the coefficients of a rational polynomial in one variable,
the constant coefficient first. -/
abbrev RatCoeffList : Type := List SignedFracCode

/-- A **code of a rational polynomial in many variables**: a list of terms, each a code of its
coefficient with the list of the numbers of its variables, repeated by multiplicity. -/
abbrev RatPolyCode : Type := List (SignedFracCode × List ℕ)

namespace RatCoeffList

open Polynomial

/-- The polynomial a coefficient list names. -/
noncomputable def toPolynomial : RatCoeffList → ℚ[X]
  | [] => 0
  | c :: l => C c.toRat + X * toPolynomial l

/-- The coefficient list of a sum. -/
def add (a b : RatCoeffList) : RatCoeffList :=
  (List.range (max a.length b.length)).map fun i ↦
    (a.getD i (SignedFracCode.ofNat 0)).add (b.getD i (SignedFracCode.ofNat 0))

/-- The coefficient list of the product with a rational number. -/
def scale (c : SignedFracCode) (a : RatCoeffList) : RatCoeffList := a.map c.mul

/-- The coefficient list of a product. -/
def mul (a b : RatCoeffList) : RatCoeffList :=
  a.foldr (fun c r ↦ add (scale c b) (SignedFracCode.ofNat 0 :: r)) []

/-- The coefficient list of the sum of a list. -/
def sum (l : List RatCoeffList) : RatCoeffList := l.foldr add []

/-- The coefficient list of the product of a list. -/
def prod (l : List RatCoeffList) : RatCoeffList := l.foldr mul [SignedFracCode.ofNat 1]

/-- The empty list names the zero polynomial. -/
@[simp]
theorem toPolynomial_nil : toPolynomial [] = 0 := rfl

/-- The polynomial of a list with a first coefficient. -/
@[simp]
theorem toPolynomial_cons (c : SignedFracCode) (l : RatCoeffList) :
    toPolynomial (c :: l) = C c.toRat + X * toPolynomial l := rfl

/-- The coefficients of the polynomial are the numbers on the list, and zero past its end. -/
theorem coeff_toPolynomial (l : RatCoeffList) (i : ℕ) :
    (toPolynomial l).coeff i = (l.getD i (SignedFracCode.ofNat 0)).toRat := by
  induction l generalizing i with
  | nil => simp
  | cons c l ih =>
    cases i with
    | zero => simp
    | succ i => simp [ih]

/-- The list `add a b` names the sum. -/
@[simp]
theorem toPolynomial_add (a b : RatCoeffList) :
    toPolynomial (add a b) = toPolynomial a + toPolynomial b := by
  ext i
  rw [coeff_add, coeff_toPolynomial, coeff_toPolynomial, coeff_toPolynomial, add]
  rcases lt_or_ge i (max a.length b.length) with h | h
  · rw [List.getD_eq_getElem _ _ (by simpa using h)]
    simp
  · rw [List.getD_eq_default _ _ (by simpa using h),
      List.getD_eq_default _ _ (le_trans (le_max_left _ _) h),
      List.getD_eq_default _ _ (le_trans (le_max_right _ _) h)]
    simp

/-- The list `scale c a` names the product with the number `c` names. -/
@[simp]
theorem toPolynomial_scale (c : SignedFracCode) (a : RatCoeffList) :
    toPolynomial (scale c a) = C c.toRat * toPolynomial a := by
  induction a with
  | nil => simp [scale]
  | cons d a ih =>
    simp only [scale, List.map_cons, toPolynomial_cons, SignedFracCode.toRat_mul, C_mul] at ih ⊢
    rw [ih]
    ring

/-- The list `mul a b` names the product. -/
@[simp]
theorem toPolynomial_mul (a b : RatCoeffList) :
    toPolynomial (mul a b) = toPolynomial a * toPolynomial b := by
  induction a with
  | nil => simp [mul]
  | cons c a ih =>
    simp only [mul, List.foldr_cons, toPolynomial_add, toPolynomial_scale, toPolynomial_cons,
      SignedFracCode.toRat_ofNat, Nat.cast_zero, C_0, zero_add] at ih ⊢
    rw [ih]
    ring

/-- The list `sum l` names the sum of the polynomials of `l`. -/
theorem toPolynomial_sum (l : List RatCoeffList) :
    toPolynomial (sum l) = (l.map toPolynomial).sum := by
  induction l with
  | nil => simp [sum]
  | cons a l ih =>
    simp only [sum, List.foldr_cons, toPolynomial_add, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]

/-- The list `prod l` names the product of the polynomials of `l`. -/
theorem toPolynomial_prod (l : List RatCoeffList) :
    toPolynomial (prod l) = (l.map toPolynomial).prod := by
  induction l with
  | nil => simp [prod]
  | cons a l ih =>
    simp only [prod, List.foldr_cons, toPolynomial_mul, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih]

/-- **The zero polynomial is recognized on the coefficients**: a coefficient list names the zero
polynomial exactly when every code on it names zero. -/
theorem toPolynomial_eq_zero_iff (l : RatCoeffList) :
    toPolynomial l = 0 ↔ ∀ c ∈ l, c.toRat = 0 := by
  constructor
  · intro h c hc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    rw [← List.getD_eq_getElem l (SignedFracCode.ofNat 0) hi, ← coeff_toPolynomial, h, coeff_zero]
  · intro h
    induction l with
    | nil => rfl
    | cons c l ih =>
      rw [toPolynomial_cons, h c List.mem_cons_self, ih fun d hd ↦ h d (List.mem_cons_of_mem _ hd)]
      simp

/-- The value at `0` is the number of the first code. -/
theorem eval_zero_toPolynomial (l : RatCoeffList) :
    (toPolynomial l).eval 0 = (l.getD 0 (SignedFracCode.ofNat 0)).toRat := by
  rw [← coeff_zero_eq_eval_zero, coeff_toPolynomial]

/-- The value at `1` is the sum of the numbers on the list. -/
theorem eval_one_toPolynomial (l : RatCoeffList) :
    (toPolynomial l).eval 1 = (SignedFracCode.sum l).toRat := by
  induction l with
  | nil => simp
  | cons c l ih => simp_all

/-- **Every rational polynomial in one variable has a coefficient list.** -/
theorem exists_toPolynomial_eq (f : ℚ[X]) : ∃ l : RatCoeffList, toPolynomial l = f := by
  choose s hs using SignedFracCode.exists_toRat_eq
  refine ⟨(List.range (f.natDegree + 1)).map fun i ↦ s (f.coeff i), ?_⟩
  ext i
  rw [coeff_toPolynomial]
  rcases lt_or_ge i (f.natDegree + 1) with h | h
  · rw [List.getD_eq_getElem _ _ (by simpa using h)]
    simp [hs]
  · rw [List.getD_eq_default _ _ (by simpa using h), coeff_eq_zero_of_natDegree_lt h]
    simp

section Primrec

open _root_.Primrec

/-- The sum of coefficient lists is primitive recursive. -/
theorem primrec₂_add : Primrec₂ add := by
  have hlen : Primrec fun y : RatCoeffList × RatCoeffList ↦ max y.1.length y.2.length :=
    nat_max.comp (list_length.comp fst) (list_length.comp snd)
  have h1 : Primrec fun z : (RatCoeffList × RatCoeffList) × ℕ ↦
      z.1.1.getD z.2 (SignedFracCode.ofNat 0) :=
    (list_getD _).comp (fst.comp fst) snd
  have h2 : Primrec fun z : (RatCoeffList × RatCoeffList) × ℕ ↦
      z.1.2.getD z.2 (SignedFracCode.ofNat 0) :=
    (list_getD _).comp (snd.comp fst) snd
  exact list_map (list_range.comp hlen) (SignedFracCode.primrec₂_add.comp h1 h2).to₂

/-- The product of a number with a coefficient list is primitive recursive. -/
theorem primrec₂_scale : Primrec₂ scale :=
  list_map snd (SignedFracCode.primrec₂_mul.comp (fst.comp fst) snd).to₂

/-- The product of coefficient lists is primitive recursive. -/
theorem primrec₂_mul : Primrec₂ mul := by
  have h : Primrec₂ fun (y : RatCoeffList × RatCoeffList) (z : SignedFracCode × RatCoeffList) ↦
      add (scale z.1 y.2) (SignedFracCode.ofNat 0 :: z.2) :=
    primrec₂_add.comp (primrec₂_scale.comp (fst.comp snd) (snd.comp fst))
      (list_cons.comp (const (SignedFracCode.ofNat 0)) (snd.comp snd))
  exact list_foldr fst (const []) h

/-- The sum of a list of coefficient lists is primitive recursive. -/
theorem primrec_sum : Primrec sum :=
  list_foldr Primrec.id (const []) (primrec₂_add.comp (fst.comp snd) (snd.comp snd)).to₂

/-- The product of a list of coefficient lists is primitive recursive. -/
theorem primrec_prod : Primrec prod :=
  list_foldr Primrec.id (const [SignedFracCode.ofNat 1])
    (primrec₂_mul.comp (fst.comp snd) (snd.comp snd)).to₂

/-- "The coefficient list names the zero polynomial" is a primitive recursive predicate. -/
theorem primrecPred_toPolynomial_eq_zero :
    PrimrecPred fun l : RatCoeffList ↦ toPolynomial l = 0 := by
  have h : PrimrecPred fun c : SignedFracCode ↦ c.toRat = (SignedFracCode.ofNat 0).toRat :=
    SignedFracCode.primrecRel_toRat_eq.comp Primrec.id (const _)
  refine h.forall_mem_list.of_eq fun l ↦ ?_
  rw [toPolynomial_eq_zero_iff]
  simp

end Primrec

end RatCoeffList

namespace RatPolyCode

open MvPolynomial

/-- The polynomial in the variables `X 0, X 1, …` a list of terms names. -/
noncomputable def toMvPolynomial (f : RatPolyCode) : MvPolynomial ℕ ℚ :=
  (f.map fun t ↦ C t.1.toRat * (t.2.map X).prod).sum

/-- The value of the polynomial of a code, read on the terms of the code. -/
theorem aeval_toMvPolynomial {A : Type*} [CommRing A] [Algebra ℚ A] (x : ℕ → A)
    (f : RatPolyCode) : aeval x f.toMvPolynomial =
      (f.map fun t ↦ algebraMap ℚ A t.1.toRat * (t.2.map x).prod).sum := by
  rw [toMvPolynomial, map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun t _ ↦ ?_
  simp [map_list_prod, Function.comp_def]

/-- The code with no term names zero. -/
@[simp]
theorem toMvPolynomial_nil : toMvPolynomial [] = 0 := rfl

/-- The polynomial of a code with a first term. -/
@[simp]
theorem toMvPolynomial_cons (t : SignedFracCode × List ℕ) (f : RatPolyCode) :
    toMvPolynomial (t :: f) = C t.1.toRat * (t.2.map X).prod + toMvPolynomial f := rfl

/-- The terms of two codes together name the sum. -/
@[simp]
theorem toMvPolynomial_append (f g : RatPolyCode) :
    toMvPolynomial (f ++ g) = toMvPolynomial f + toMvPolynomial g := by
  simp [toMvPolynomial]

/-- **Every rational polynomial in the variables `X 0, X 1, …` has a code.** -/
theorem exists_toMvPolynomial_eq (P : MvPolynomial ℕ ℚ) :
    ∃ f : RatPolyCode, f.toMvPolynomial = P := by
  induction P using MvPolynomial.monomial_add_induction_on with
  | C a =>
    obtain ⟨s, hs⟩ := SignedFracCode.exists_toRat_eq a
    exact ⟨[(s, [])], by simp [hs]⟩
  | monomial_add a b f ha hb ih =>
    obtain ⟨g, hg⟩ := ih
    obtain ⟨s, hs⟩ := SignedFracCode.exists_toRat_eq b
    refine ⟨(s, a.toMultiset.toList) :: g, ?_⟩
    rw [toMvPolynomial_cons, hg, hs, monomial_eq, ← Multiset.prod_coe, ← Multiset.map_coe,
      Multiset.coe_toList, Finsupp.toMultiset_map, Finsupp.prod_toMultiset,
      Finsupp.prod_mapDomain_index (by simp) (by simp [pow_add])]

/-- The coefficient list obtained by putting the polynomials of the list `xs` for the variables:
the `i`-th of them for `X i`, and zero past the end of the list. -/
def subst (f : RatPolyCode) (xs : List RatCoeffList) : RatCoeffList :=
  RatCoeffList.sum (f.map fun t ↦
    RatCoeffList.scale t.1 (RatCoeffList.prod (t.2.map fun i ↦ xs.getD i [])))

/-- **Substitution on codes names substitution of polynomials.** -/
theorem toPolynomial_subst (f : RatPolyCode) (xs : List RatCoeffList) :
    (f.subst xs).toPolynomial =
      aeval (fun i ↦ (xs.getD i []).toPolynomial) f.toMvPolynomial := by
  rw [aeval_toMvPolynomial, subst, RatCoeffList.toPolynomial_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun t _ ↦ ?_
  simp [RatCoeffList.toPolynomial_prod, Function.comp_def, Polynomial.algebraMap_eq]

/-- Substitution is primitive recursive in the code and in the list substituted. -/
theorem primrec₂_subst : Primrec₂ subst := by
  open _root_.Primrec in
  have h1 : Primrec₂ fun (z : (RatPolyCode × List RatCoeffList) × (SignedFracCode × List ℕ))
      (i : ℕ) ↦ z.1.2.getD i [] :=
    (list_getD []).comp (snd.comp (fst.comp fst)) snd
  have h2 : Primrec₂ fun (y : RatPolyCode × List RatCoeffList) (t : SignedFracCode × List ℕ) ↦
      RatCoeffList.scale t.1 (RatCoeffList.prod (t.2.map fun i ↦ y.2.getD i [])) :=
    RatCoeffList.primrec₂_scale.comp (fst.comp snd)
      (RatCoeffList.primrec_prod.comp (list_map (snd.comp snd) h1))
  exact RatCoeffList.primrec_sum.comp (list_map fst h2)

end RatPolyCode
