/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Computability.RE
public import Mathlib.RingTheory.Algebraic.Defs
public import PricedGrammars.Classical.Computability.RatPolynomialCode
import Mathlib.Data.List.GetD
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import PricedGrammars.Classical.Computability.RefutableProjection
import PricedGrammars.Classical.FieldTheory.BracketedRoot

/-!
# A machine finds a common real algebraic zero of rational polynomials when there is one

Whether finitely many polynomials with rational coefficients have a common zero whose coordinates
are real algebraic numbers is a recursively enumerable question: a machine that searches through
finite certificates stops exactly when there is such a zero. A certificate is a rational polynomial
`p` in one variable, negative at `0` and positive at `1`, with one polynomial for each coordinate
and one cofactor for each equation; it is accepted when each equation, with the polynomials put for
its variables, is `p` times one of the cofactors. The polynomial `p` then has a root, and the
values of the coordinate polynomials at this root are the zero.

## Main definitions

* `RatPolyCode.IsZeroCertificate` — the test on a certificate.

## Main results

* `RatPolyCode.primrecRel_isZeroCertificate` — the test on a certificate is primitive recursive.
* `RatPolyCode.exists_isZeroCertificate_iff` — a list of coded polynomials has a certificate
  exactly when the polynomials have a common real zero with algebraic coordinates.
* `RatPolyCode.rePred_exists_isAlgebraic_zero` — having a common real zero with algebraic
  coordinates is recursively enumerable in the list of coded polynomials.

## Modeling decisions

* The polynomials are read through their codes, in the variables `X 0, X 1, …`; a zero is an
  assignment `x : ℕ → ℝ` to all the variables, algebraic over `ℚ` at each, and the value is
  `MvPolynomial.aeval x`. A variable in none of the polynomials is unconstrained.
* The empty list of polynomials has a zero.

## Scope

* The search may run forever when there is no zero: the statement is recursive enumerability, not
  decidability.
* Zeros with a coordinate that is not algebraic are not looked for, and it is not stated here that
  polynomials with a common real zero have one with algebraic coordinates.
* No bound on the length of the search is stated.

## Tags

recursively enumerable, polynomial system, real algebraic number, certificate
-/

@[expose] public section

namespace RatPolyCode

/-- **The test on a certificate** `(p, xs, qs)` for a list `E` of coded polynomials: the
polynomial `p` is negative at `0` and positive at `1`, and each polynomial of `E`, with the
polynomials of `xs` put for its variables, is `p` times a polynomial of `qs`. -/
def IsZeroCertificate (E : List RatPolyCode)
    (c : RatCoeffList × List RatCoeffList × List RatCoeffList) : Prop :=
  ((c.1.getD 0 (SignedFracCode.ofNat 0)).toRat < 0 ∧ 0 < (SignedFracCode.sum c.1).toRat) ∧
    ∀ f ∈ E, ∃ q ∈ c.2.2, ((f.subst c.2.1).add
      ((c.1.mul q).scale (SignedFracCode.ofNat 1).neg)).toPolynomial = 0

/-- The test on a certificate, in terms of the polynomials the certificate names. -/
theorem isZeroCertificate_iff (E : List RatPolyCode)
    (c : RatCoeffList × List RatCoeffList × List RatCoeffList) :
    IsZeroCertificate E c ↔
      (c.1.toPolynomial.eval 0 < 0 ∧ 0 < c.1.toPolynomial.eval 1) ∧
        ∀ f ∈ E, ∃ q ∈ c.2.2,
          MvPolynomial.aeval (fun i ↦ (c.2.1.getD i []).toPolynomial) f.toMvPolynomial =
            c.1.toPolynomial * q.toPolynomial := by
  simp [IsZeroCertificate, toPolynomial_subst, RatCoeffList.eval_zero_toPolynomial,
    RatCoeffList.eval_one_toPolynomial, ← sub_eq_add_neg, sub_eq_zero]

/-- **The test on a certificate is primitive recursive.** -/
theorem primrecRel_isZeroCertificate : PrimrecRel IsZeroCertificate := by
  open _root_.Primrec in
  have h0 : PrimrecPred fun p : RatCoeffList ↦
      (p.getD 0 (SignedFracCode.ofNat 0)).toRat < 0 :=
    PrimrecPred.of_eq (SignedFracCode.primrecRel_toRat_lt.comp
      ((list_getD (SignedFracCode.ofNat 0)).comp Primrec.id (const 0))
      (const (SignedFracCode.ofNat 0))) fun p ↦ by simp
  have h1 : PrimrecPred fun p : RatCoeffList ↦ 0 < (SignedFracCode.sum p).toRat :=
    PrimrecPred.of_eq (SignedFracCode.primrecRel_toRat_lt.comp
      (const (SignedFracCode.ofNat 0)) SignedFracCode.primrec_sum) fun p ↦ by simp
  let γ := RatCoeffList × List RatCoeffList × List RatCoeffList
  have h2 : PrimrecRel fun (q : RatCoeffList) (z : RatPolyCode × γ) ↦
      ((z.1.subst z.2.2.1).add
        ((z.2.1.mul q).scale (SignedFracCode.ofNat 1).neg)).toPolynomial = 0 := by
    have hz : Primrec fun y : RatCoeffList × (RatPolyCode × γ) ↦ y.2.2 := snd.comp snd
    exact RatCoeffList.primrecPred_toPolynomial_eq_zero.comp
      (RatCoeffList.primrec₂_add.comp
        (primrec₂_subst.comp (fst.comp snd) (fst.comp (snd.comp hz)))
        (RatCoeffList.primrec₂_scale.comp (const (SignedFracCode.ofNat 1).neg)
          (RatCoeffList.primrec₂_mul.comp (fst.comp hz) fst)))
  have h3 : PrimrecRel fun (f : RatPolyCode) (c : γ) ↦ ∃ q ∈ c.2.2, ((f.subst c.2.1).add
      ((c.1.mul q).scale (SignedFracCode.ofNat 1).neg)).toPolynomial = 0 :=
    h2.exists_mem_list.comp (snd.comp (snd.comp snd)) Primrec.id
  exact ((h0.and h1).comp (fst.comp snd)).and h3.forall_mem_list

/-- The value of a coded polynomial depends only on the variables of its terms. -/
theorem aeval_toMvPolynomial_congr {A : Type*} [CommRing A] [Algebra ℚ A] {x y : ℕ → A}
    {f : RatPolyCode} (h : ∀ t ∈ f, ∀ i ∈ t.2, x i = y i) :
    MvPolynomial.aeval x f.toMvPolynomial = MvPolynomial.aeval y f.toMvPolynomial := by
  rw [aeval_toMvPolynomial, aeval_toMvPolynomial]
  congr 1
  refine List.map_congr_left fun t ht ↦ ?_
  rw [List.map_congr_left (h t ht)]

/-- **Certificates and zeros.** A list of coded polynomials has a certificate exactly when the
polynomials have a common real zero all of whose coordinates are algebraic over `ℚ`. -/
theorem exists_isZeroCertificate_iff (E : List RatPolyCode) :
    (∃ c, IsZeroCertificate E c) ↔ ∃ x : ℕ → ℝ, (∀ i, IsAlgebraic ℚ (x i)) ∧
      ∀ f ∈ E, MvPolynomial.aeval x f.toMvPolynomial = 0 := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨⟨h0, h1⟩, hE⟩ := (isZeroCertificate_iff E c).1 hc
    set p := c.1.toPolynomial
    have hev : ∀ q : ℚ, Polynomial.aeval (q : ℝ) p = ((p.eval q : ℚ) : ℝ) := fun q ↦
      (Polynomial.aeval_algebraMap_apply ℝ q p).trans (by simp)
    have h0' : Polynomial.aeval (0 : ℝ) p < 0 := by
      have := hev 0
      rw [Rat.cast_zero] at this
      rw [this]
      exact_mod_cast h0
    have h1' : 0 < Polynomial.aeval (1 : ℝ) p := by
      have := hev 1
      rw [Rat.cast_one] at this
      rw [this]
      exact_mod_cast h1
    obtain ⟨θ, -, hθ⟩ := intermediate_value_Icc zero_le_one
      (Polynomial.continuous_aeval (A := ℝ) p).continuousOn ⟨h0'.le, h1'.le⟩
    have hp : p ≠ 0 := fun h ↦ by simp [h] at h0
    have hθ' : Polynomial.aeval θ p = 0 := hθ
    have hθa : IsAlgebraic ℚ θ := ⟨p, hp, hθ'⟩
    refine ⟨fun i ↦ Polynomial.aeval θ (c.2.1.getD i []).toPolynomial, fun i ↦ ?_, fun f hf ↦ ?_⟩
    · beta_reduce
      rw [Polynomial.aeval_eq_sum_range]
      exact (IsIntegral.sum _ fun k _ ↦ (hθa.isIntegral.pow k).smul _).isAlgebraic
    · obtain ⟨q, -, hq⟩ := hE f hf
      have := congrArg (Polynomial.aeval θ) hq
      rw [map_mul, hθ', zero_mul, MvPolynomial.comp_aeval_apply] at this
      exact this
  · rintro ⟨x, hx, hE⟩
    obtain ⟨M, hM⟩ : ∃ M, ∀ f ∈ E, ∀ t ∈ f, ∀ i ∈ t.2, i < M := by
      refine ⟨(E.flatMap fun f ↦ f.flatMap fun t ↦ t.2).sum + 1, fun f hf t ht i hi ↦ ?_⟩
      exact Nat.lt_succ_of_le (List.le_sum_of_mem
        (List.mem_flatMap.2 ⟨f, hf, List.mem_flatMap.2 ⟨t, ht, hi⟩⟩))
    classical
    obtain ⟨θ, p, -, h0, h1, hθ, hdvd, hT⟩ := Polynomial.exists_bracketed_root_of_isAlgebraic
      ((Finset.range M).image x) (by simpa using fun i _ ↦ hx i)
    have hT' : ∀ i, ∃ l : RatCoeffList, i < M → Polynomial.aeval θ l.toPolynomial = x i := by
      intro i
      by_cases hi : i < M
      · obtain ⟨g, hg⟩ := hT (x i) (Finset.mem_image_of_mem x (Finset.mem_range.2 hi))
        obtain ⟨l, rfl⟩ := RatCoeffList.exists_toPolynomial_eq g
        exact ⟨l, fun _ ↦ hg⟩
      · exact ⟨[], fun h ↦ absurd h hi⟩
    choose l hl using hT'
    set xs := (List.range M).map l
    have hxs : ∀ i < M, Polynomial.aeval θ (xs.getD i []).toPolynomial = x i := fun i hi ↦ by
      rw [List.getD_eq_getElem _ _ (by simpa [xs] using hi)]
      simpa [xs] using hl i hi
    have hq : ∀ f : RatPolyCode, ∃ q : RatCoeffList, f ∈ E →
        MvPolynomial.aeval (fun i ↦ (xs.getD i []).toPolynomial) f.toMvPolynomial =
          p * q.toPolynomial := by
      intro f
      by_cases hf : f ∈ E
      · have : Polynomial.aeval θ (MvPolynomial.aeval
            (fun i ↦ (xs.getD i []).toPolynomial) f.toMvPolynomial) = 0 := by
          rw [MvPolynomial.comp_aeval_apply, ← hE f hf]
          exact aeval_toMvPolynomial_congr fun t ht i hi ↦ hxs i (hM f hf t ht i hi)
        obtain ⟨g, hg⟩ := hdvd _ this
        obtain ⟨q, rfl⟩ := RatCoeffList.exists_toPolynomial_eq g
        exact ⟨q, fun _ ↦ hg⟩
      · exact ⟨[], fun h ↦ absurd h hf⟩
    choose q hq using hq
    obtain ⟨P, rfl⟩ := RatCoeffList.exists_toPolynomial_eq p
    exact ⟨(P, xs, E.map q), (isZeroCertificate_iff E _).2
      ⟨⟨h0, h1⟩, fun f hf ↦ ⟨q f, List.mem_map_of_mem hf, hq f hf⟩⟩⟩

/-- **A common real algebraic zero is found by search.** The predicate "the coded polynomials on
the list have a common real zero all of whose coordinates are algebraic over `ℚ`" is recursively
enumerable. -/
theorem rePred_exists_isAlgebraic_zero : REPred fun E : List RatPolyCode ↦
    ∃ x : ℕ → ℝ, (∀ i, IsAlgebraic ℚ (x i)) ∧
      ∀ f ∈ E, MvPolynomial.aeval x f.toMvPolynomial = 0 := by
  have h : ComputablePred fun y : List RatPolyCode ×
      (RatCoeffList × List RatCoeffList × List RatCoeffList) ↦ IsZeroCertificate y.1 y.2 :=
    PrimrecPred.computablePred primrecRel_isZeroCertificate
  exact (REPred.exists_of_prod h.to_re).of_eq exists_isZeroCertificate_iff

end RatPolyCode
