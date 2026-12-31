/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.FieldTheory.AbelRuffini
import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# A rational irreducible quintic with two non-real roots has no root solvable by radicals

Two pieces of general mathematics about real roots of polynomials and radicals.

* Rolle's theorem iterated: a polynomial has at most `k` more distinct real roots than its `k`-th
  derivative, so a polynomial whose `k`-th derivative has no real root has at most `k` distinct
  real roots.
* The Abel–Ruffini criterion in the form used for an explicit quintic: an irreducible polynomial of
  degree five over `ℚ` with at least two and at most four distinct real roots has the full
  symmetric group as Galois group (it has exactly two non-real roots), so none of its roots, in
  any field extension of `ℚ`, lies in the field of elements solvable by radicals.

## Main results

* `Polynomial.card_rootSet_le_card_rootSet_iterate_derivative_add` — for a polynomial `q` over a
  commutative ring with an algebra map to `ℝ` and every `k`, the number of distinct real roots of
  `q` is at most that of `derivative^[k] q` plus `k`.
* `Polynomial.card_rootSet_le_of_forall_aeval_iterate_derivative_ne_zero` — if
  `derivative^[k] q` vanishes at no real number, `q` has at most `k` distinct real roots.
* `Polynomial.notMem_solvableByRad_of_natDegree_eq_five` — for `q : ℚ[X]` irreducible of degree
  five with between two and four distinct real roots, no root of `q` in a field `E` that is a
  `ℚ`-algebra lies in `solvableByRad ℚ E`.

## Modeling decisions

* Real roots are counted as Mathlib's `Fintype.card (q.rootSet ℝ)`: distinct real roots of the
  image of `q` in `ℝ[X]`, without multiplicity.
* Solvability by radicals is Mathlib's `solvableByRad ℚ E`, the smallest intermediate field of
  `E / ℚ` closed under taking `n`-th roots. The root may live in any field `E` with a `ℚ`-algebra
  structure (`ℝ`, `ℂ`, an algebraic closure): the conclusion is stated for every such `E`.
* The bounds two and four on the real roots are the hypotheses of Mathlib's
  `Polynomial.Gal.galActionHom_bijective_of_prime_degree'`; since non-real roots come in
  conjugate pairs, they say that exactly two of the five complex roots are non-real.

## Scope

* Only degree five is treated in the radicals criterion; other prime degrees are not stated
  here.
* The real-root bounds are inputs: this module gives the iterated Rolle bound for the upper
  bound and nothing for the lower bound, which a caller supplies by sign changes.
* The converse direction of Abel–Ruffini (a solvable Galois group gives radicals) is not used
  and not stated here.

## Tags

Abel–Ruffini, solvable by radicals, quintic, Rolle, real roots
-/

@[expose] public section

namespace Polynomial

/-- **Iterated Rolle bound.** A polynomial has at most `k` more distinct real roots than its
`k`-th derivative. -/
theorem card_rootSet_le_card_rootSet_iterate_derivative_add {F : Type*} [CommRing F]
    [Algebra F ℝ] (q : F[X]) (k : ℕ) :
    Fintype.card (q.rootSet ℝ) ≤ Fintype.card ((derivative^[k] q).rootSet ℝ) + k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have := card_rootSet_le_derivative (derivative^[k] q)
    omega

/-- A polynomial whose `k`-th derivative vanishes at no real number has at most `k` distinct real
roots. -/
theorem card_rootSet_le_of_forall_aeval_iterate_derivative_ne_zero {F : Type*} [CommRing F]
    [Algebra F ℝ] (q : F[X]) (k : ℕ) (h : ∀ x : ℝ, aeval x (derivative^[k] q) ≠ 0) :
    Fintype.card (q.rootSet ℝ) ≤ k := by
  have h0 : Fintype.card ((derivative^[k] q).rootSet ℝ) = 0 := by
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun ⟨x, hx⟩ => h x (aeval_eq_zero_of_mem_rootSet hx)⟩
  have := card_rootSet_le_card_rootSet_iterate_derivative_add q k
  omega

/-- **An irreducible rational quintic with two non-real roots is not solvable by radicals.** Let
`q : ℚ[X]` be irreducible of degree five with at least two and at most four distinct real roots.
Then no root of `q` in any field `E` over `ℚ` is solvable by radicals over `ℚ`. -/
theorem notMem_solvableByRad_of_natDegree_eq_five {q : ℚ[X]} (hirr : Irreducible q)
    (hdeg : q.natDegree = 5) (hlo : 2 ≤ Fintype.card (q.rootSet ℝ))
    (hhi : Fintype.card (q.rootSet ℝ) ≤ 4) {E : Type*} [Field E] [Algebra ℚ E] {x : E}
    (hx : aeval x q = 0) : x ∉ solvableByRad ℚ E := by
  intro hmem
  have hs := isSolvable_gal_of_irreducible hmem hirr hx
  have h1 : Fintype.card (q.rootSet ℂ) = 5 := by
    rw [card_rootSet_eq_natDegree hirr.separable (IsAlgClosed.splits _), hdeg]
  have hb := Gal.galActionHom_bijective_of_prime_degree' hirr
    (by rw [hdeg]; exact Nat.prime_five) (by omega) (by omega)
  have : Group.IsSolvable (Equiv.Perm (q.rootSet ℂ)) := Group.isSolvable_of_surjective hb.2
  refine Equiv.Perm.not_isSolvable _ ?_ this
  rw [Cardinal.mk_fintype, h1]
  norm_num

end Polynomial
