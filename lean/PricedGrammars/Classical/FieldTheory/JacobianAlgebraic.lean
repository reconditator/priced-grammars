/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Unramified.Field

/-!
# The Jacobian criterion for algebraicity

A nonsingular solution of a square polynomial system is algebraic: if a point `η` of a field `L`
solves `n` polynomial equations in `n` unknowns with coefficients in `K` and the Jacobian
determinant of the system does not vanish at `η`, then every coordinate of `η` is algebraic over
`K`, and the field `K(η)` is even separable over `K`. No hypothesis on the characteristic is
needed, and the coefficients may lie in any commutative ring `A` with an algebra map to `L`. The
proof is by Kähler differentials: the chain rule turns the equations into a nonsingular linear
system for the differentials `dηⱼ`, so the module of differentials of `K(η)/K` vanishes; a
finitely generated field extension with no differentials is formally unramified, hence
separable, hence algebraic.

## Main results

* `MvPolynomial.pderiv_prod_X_pow_of_notMem` — a product of powers of variables other than `S` has
  zero partial derivative in `S`, over any commutative semiring.
* `Derivation.map_mvPolynomial_aeval` — the chain rule at a point: for any `R`-derivation `D` of
  a commutative `R`-algebra `A` into an `A`-module and any `η : ι → A` (`ι` finite),
  `D (p(η)) = ∑ⱼ (∂p/∂yⱼ)(η) • D (ηⱼ)`.
* `Derivation.map_eq_zero_of_isUnit_det_jacobian` — if `η` solves the square system
  `P i (η) = 0` and the Jacobian determinant at `η` is a unit of `A`, every `R`-derivation of `A`
  vanishes on every `ηⱼ`.
* `MvPolynomial.isSeparable_adjoin_of_det_jacobian_ne_zero` — for fields `K ⊆ L`, a solution
  `η : ι → L` of a square system over `K` with nonzero Jacobian determinant generates a separable
  (hence algebraic) extension `K(η)` of `K`.
* `MvPolynomial.isAlgebraic_of_det_jacobian_ne_zero` — for any commutative ring `A`, a field `L`
  that is an `A`-algebra, and a solution `η : ι → L` of a square system over `A` with nonzero
  Jacobian determinant in `L`, every `ηⱼ` is algebraic over `A`.

## Modeling decisions

* The system is a family `P : ι → MvPolynomial ι A` indexed by the same finite type as the
  unknowns (a square system); the Jacobian matrix at `η` is
  `Matrix.of fun i j ↦ aeval η (pderiv j (P i))`, with rows indexed by the equations and columns by
  the unknowns. No new object is defined.
* The point `η` lives in an arbitrary field extension `L`: nothing asks `η` to be a point of the
  coefficient field, which is the situation of formal power series or Laurent series solving a
  system over a field of rational functions.
* Algebraicity over a ring is Mathlib's `IsAlgebraic` (a nonzero polynomial over `A` vanishes at
  the point). When the algebra map `A → L` is not injective every element of `L` is algebraic over
  `A` in this sense, so the theorem has content exactly when `A` embeds in `L`; it then holds over
  the fraction field of `A` and is transferred back.
* The characteristic is unrestricted: a finitely generated field extension with vanishing Kähler
  differentials is separable in every characteristic.

## Scope

* Only square systems are treated. A system with more equations than unknowns whose Jacobian
  has full column rank is not stated here (it reduces to a square subsystem only after a choice
  of rows with nonzero minor, which the caller makes).
* The chain rule is stated for finitely many variables (`Fintype ι`).
* The converse (an algebraic point is a nonsingular solution of some system) is not stated.
* Nothing is said about which solution of the system `η` is, nor about the degree of `ηⱼ`.

## References

* D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Springer, 1995,
  Chapter 16 (modules of differentials).
* H. Matsumura, *Commutative Ring Theory*, Cambridge University Press, 1986, Chapter 9
  (derivations and separability).

## Tags

Jacobian criterion, Kähler differentials, derivation, chain rule, algebraic element, separable
extension, formally unramified
-/

@[expose] public section

open MvPolynomial

/-- **A product of powers of variables none of which is `S` has zero partial derivative in `S`**,
over any commutative semiring of coefficients. -/
theorem MvPolynomial.pderiv_prod_X_pow_of_notMem {R σ : Type*} [CommSemiring R] (e : σ → ℕ)
    (S : σ) (s : Finset σ) (hS : S ∉ s) :
    pderiv S (∏ T ∈ s, (X T : MvPolynomial σ R) ^ e T) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, Derivation.leibniz_pow,
      pderiv_X_of_ne (by rintro rfl; exact hS (Finset.mem_insert_self _ _)),
      ih (fun h => hS (Finset.mem_insert_of_mem h))]
    simp

namespace Derivation

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M] [Module A M]
  [Module R M] {ι : Type*} [Fintype ι]

/-- **The chain rule for a derivation at a point.** For an `R`-derivation `D` of `A` and a
point `η : ι → A`, `D (p(η)) = ∑ⱼ (∂p/∂yⱼ)(η) • D (ηⱼ)` for every polynomial `p` over `R` in
finitely many variables. -/
theorem map_mvPolynomial_aeval (D : Derivation R A M) (η : ι → A) (p : MvPolynomial ι R) :
    D (aeval η p) = ∑ j, aeval η (pderiv j p) • D (η j) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp [D.map_algebraMap]
  | add p q hp hq => simp [hp, hq, add_smul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp [D.leibniz, hp, pderiv_X, Pi.single_apply, add_smul, Finset.sum_add_distrib,
      mul_smul, Finset.smul_sum, apply_ite (aeval η), ite_smul]

/-- **A derivation vanishes at a nonsingular solution.** If `η : ι → A` solves the square
system `P i (η) = 0` and the Jacobian determinant `det (∂P i/∂yⱼ (η))` is a unit of `A`, then
every `R`-derivation of `A` vanishes on every coordinate of `η`. -/
theorem map_eq_zero_of_isUnit_det_jacobian [DecidableEq ι] (D : Derivation R A M) (η : ι → A)
    (P : ι → MvPolynomial ι R) (hP : ∀ i, aeval η (P i) = 0)
    (hdet : IsUnit (Matrix.of fun i j ↦ aeval η (pderiv j (P i))).det) (k : ι) :
    D (η k) = 0 := by
  set J : Matrix ι ι A := Matrix.of fun i j ↦ aeval η (pderiv j (P i))
  have h : ∀ i, ∑ j, J i j • D (η j) = 0 := fun i ↦ by
    simp [J, ← D.map_mvPolynomial_aeval, hP i]
  calc D (η k) = ∑ j, (1 : Matrix ι ι A) k j • D (η j) := by simp [Matrix.one_apply]
    _ = ∑ j, (J⁻¹ * J) k j • D (η j) := by rw [Matrix.nonsing_inv_mul J hdet]
    _ = ∑ i, J⁻¹ k i • ∑ j, J i j • D (η j) := by
      simp_rw [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
      exact Finset.sum_comm
    _ = 0 := by simp [h]

end Derivation

namespace MvPolynomial

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The Jacobian criterion, separable form.** For fields `K ⊆ L`, if `η : ι → L` solves the
square system `P i (η) = 0` over `K` and the Jacobian determinant `det (∂P i/∂yⱼ (η))` is nonzero
in `L`, then the field `K(η)` generated by the coordinates of `η` is separable over `K`; by Kähler
differentials. -/
theorem isSeparable_adjoin_of_det_jacobian_ne_zero (η : ι → L) (P : ι → MvPolynomial ι K)
    (hP : ∀ i, aeval η (P i) = 0)
    (hdet : (Matrix.of fun i j ↦ aeval η (pderiv j (P i))).det ≠ 0) :
    Algebra.IsSeparable K (IntermediateField.adjoin K (Set.range η)) := by
  classical
  set F := IntermediateField.adjoin K (Set.range η)
  let η' : ι → F := fun j ↦ ⟨η j, IntermediateField.subset_adjoin K _ (Set.mem_range_self j)⟩
  have hval : ∀ p : MvPolynomial ι K, ((aeval η' p : F) : L) = aeval η p := fun p ↦ by
    induction p using MvPolynomial.induction_on <;> simp_all [η']
  have hP' : ∀ i, aeval η' (P i) = 0 := fun i ↦ Subtype.ext (by simp [hval, hP])
  have hdet' : IsUnit (Matrix.of fun i j ↦ aeval η' (pderiv j (P i))).det := by
    rw [isUnit_iff_ne_zero]
    intro h
    apply hdet
    have := congrArg F.val h
    rw [AlgHom.map_det, map_zero] at this
    convert this using 2
    ext i j
    simp [hval]
  have hD : ∀ x : F, KaehlerDifferential.D K F x = 0 := by
    rintro ⟨x, hx⟩
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact (KaehlerDifferential.D K F).map_eq_zero_of_isUnit_det_jacobian η' P hP' hdet' j
    | algebraMap x => exact (KaehlerDifferential.D K F).map_algebraMap x
    | add x y hx hy ihx ihy =>
      have := (KaehlerDifferential.D K F).map_add ⟨x, hx⟩ ⟨y, hy⟩
      simp_all
    | inv x hx ih =>
      have := (KaehlerDifferential.D K F).leibniz_inv ⟨x, hx⟩
      rw [ih, smul_zero] at this
      exact this
    | mul x y hx hy ihx ihy =>
      have := (KaehlerDifferential.D K F).leibniz ⟨x, hx⟩ ⟨y, hy⟩
      simp_all
  have : Subsingleton Ω[F⁄K] := by
    refine subsingleton_of_forall_eq 0 fun ω ↦ ?_
    have hω : ω ∈ Submodule.span F (Set.range (KaehlerDifferential.D K F)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    have hle : Submodule.span F (Set.range (KaehlerDifferential.D K F)) ≤ ⊥ := by
      rw [Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      simp [hD x]
    simpa using hle hω
  have : Algebra.FormallyUnramified K F := ⟨this⟩
  have : Algebra.EssFiniteType K F :=
    IntermediateField.essFiniteType_iff.mpr ⟨Finset.univ.image η, by simp [F]⟩
  exact Algebra.FormallyUnramified.isSeparable K F

/-- **The Jacobian criterion for algebraicity.** For a commutative ring `A` and a field `L` that
is an `A`-algebra, if `η : ι → L` solves the square system `P i (η) = 0` with coefficients in `A`
and the Jacobian determinant `det (∂P i/∂yⱼ (η))` is nonzero in `L`, then every coordinate of `η`
is algebraic over `A`. -/
theorem isAlgebraic_of_det_jacobian_ne_zero {A : Type*} [CommRing A] [Algebra A L] (η : ι → L)
    (P : ι → MvPolynomial ι A) (hP : ∀ i, aeval η (P i) = 0)
    (hdet : (Matrix.of fun i j ↦ aeval η (pderiv j (P i))).det ≠ 0) (k : ι) :
    IsAlgebraic A (η k) := by
  by_cases hinj : Function.Injective (algebraMap A L)
  swap
  · exact (Algebra.isAlgebraic_of_not_injective hinj).isAlgebraic _
  have : FaithfulSMul A L := (faithfulSMul_iff_algebraMap_injective A L).mpr hinj
  have : IsDomain A := IsDomain.of_faithfulSMul A L
  let := FractionRing.liftAlgebra A L
  set Q : ι → MvPolynomial ι (FractionRing A) := fun i ↦ map (algebraMap A _) (P i)
  have hQ : ∀ i, aeval η (Q i) = 0 := by simp [Q, aeval_map_algebraMap, hP]
  have hJ : (Matrix.of fun i j ↦ aeval η (pderiv j (Q i))) =
      Matrix.of fun i j ↦ aeval η (pderiv j (P i)) := by
    ext i j
    simp [Q, pderiv_map, aeval_map_algebraMap]
  have := isSeparable_adjoin_of_det_jacobian_ne_zero η Q hQ (hJ ▸ hdet)
  have hF := Algebra.IsSeparable.isAlgebraic (FractionRing A)
    (IntermediateField.adjoin (FractionRing A) (Set.range η))
  rw [IsFractionRing.isAlgebraic_iff A (FractionRing A) L]
  exact IntermediateField.isAlgebraic_iff.mp (hF.isAlgebraic
    ⟨η k, IntermediateField.subset_adjoin _ _ (Set.mem_range_self k)⟩)

end MvPolynomial
