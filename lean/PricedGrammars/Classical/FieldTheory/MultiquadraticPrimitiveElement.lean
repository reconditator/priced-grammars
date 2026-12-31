/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.Module.Rat
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Analysis.Complex.Polynomial.Basic
import PricedGrammars.Classical.FieldTheory.Multiquadratic

/-!
# The sum of the square roots is a primitive element

For a finite set `S` of natural numbers, the single real number `Σ_{p ∈ S} √p` generates the
same field over `ℚ` as all the square roots `√p` (`p ∈ S`) together. With the degree of a
multiquadratic field (`IntermediateField.finrank_adjoin_sqrt_primes`), the sum of the square
roots of `k` distinct primes is an algebraic number of degree exactly `2^k`.

## Main results

* `IntermediateField.adjoin_simple_sum_sqrt` — `ℚ(Σ_{p ∈ S} √p) = ℚ(√p : p ∈ S)` for every
  finite set `S` of natural numbers (no primality, no squarefreeness).
* `IntermediateField.finrank_adjoin_simple_sum_sqrt_primes` — for a finite set `S` of primes,
  `[ℚ(Σ_{p ∈ S} √p) : ℚ] = 2^|S|`.
* `Real.isIntegral_sqrt_natCast` — the square root of a natural number is integral over `ℚ`.
* `minpoly.natDegree_sum_sqrt_primes` — for a finite set `S` of primes, the minimal polynomial
  of `Σ_{p ∈ S} √p` over `ℚ` has degree `2^|S|`.

## Modeling decisions

* The fields are intermediate fields of `ℝ / ℚ` built by `IntermediateField.adjoin`, with `√`
  the real square root, as in `PricedGrammars.Classical.FieldTheory.Multiquadratic`; the degree
  of an element is the degree of its minimal polynomial `minpoly ℚ`.
* The primitive-element criterion is Mathlib's `Field.primitive_element_iff_algHom_eq_of_eval`
  with values in `ℂ`: an embedding of `ℚ(√p : p ∈ S)` into `ℂ` sends each `√p` to `±√p`, and it
  fixes the sum of the square roots only when every sign is `+`, because the square roots are
  nonnegative reals.

## Scope

Only sums with all coefficients `1` of square roots of natural numbers are treated here; other
signed or weighted sums and other radicals are not stated. The degree `2^|S|` is stated here for
sets of primes only.

## Tags

primitive element, square root, multiquadratic field, minimal polynomial, degree
-/

@[expose] public section

open IntermediateField

namespace Real

/-- The square root of a natural number is integral over `ℚ`. -/
theorem isIntegral_sqrt_natCast (p : ℕ) : IsIntegral ℚ (√(p : ℝ)) := by
  refine IsIntegral.of_pow two_pos ?_
  rw [Real.sq_sqrt (Nat.cast_nonneg p)]
  exact_mod_cast isIntegral_algebraMap (x := (p : ℚ))

end Real

namespace IntermediateField

/-- **The sum of the square roots is a primitive element.** For every finite set `S` of natural
numbers, `ℚ(Σ_{p ∈ S} √p) = ℚ(√p : p ∈ S)` inside `ℝ`. -/
theorem adjoin_simple_sum_sqrt (S : Finset ℕ) :
    ℚ⟮∑ p ∈ S, √(p : ℝ)⟯ = adjoin ℚ ((fun p : ℕ => √(p : ℝ)) '' S) := by
  set L := adjoin ℚ ((fun p : ℕ => √(p : ℝ)) '' (S : Set ℕ)) with hL
  have hint : ∀ x ∈ (fun p : ℕ => √(p : ℝ)) '' (S : Set ℕ), IsIntegral ℚ x := by
    rintro _ ⟨p, -, rfl⟩
    exact Real.isIntegral_sqrt_natCast p
  have : FiniteDimensional ℚ L := finiteDimensional_adjoin hint
  have hmem : ∀ p ∈ S, √(p : ℝ) ∈ L := fun p hp => subset_adjoin _ _ ⟨p, hp, rfl⟩
  have hαL : (∑ p ∈ S, √(p : ℝ)) ∈ L := sum_mem hmem
  let φ : L →ₐ[ℚ] ℂ := (Complex.ofRealAm.restrictScalars ℚ).comp L.val
  have key : ℚ⟮(⟨_, hαL⟩ : L)⟯ = ⊤ := by
    refine (Field.primitive_element_iff_algHom_eq_of_eval ℚ ℂ
      (fun _ => IsAlgClosed.splits _) _ φ).2 fun ψ h => ?_
    let r : S → L := fun p => ⟨√(p.1 : ℝ), hmem p.1 p.2⟩
    have hsq : ∀ p, ψ (r p) = (√(p.1 : ℝ) : ℂ) ∨ ψ (r p) = -(√(p.1 : ℝ) : ℂ) := by
      intro p
      refine sq_eq_sq_iff_eq_or_eq_neg.1 ?_
      have e : r p ^ 2 = algebraMap ℚ L (p.1 : ℚ) := by
        ext; simp [r, Real.sq_sqrt (Nat.cast_nonneg _)]
      rw [← map_pow, e, AlgHom.commutes, ← Complex.ofReal_pow,
        Real.sq_sqrt (Nat.cast_nonneg _)]
      simp
    have hsum : ∑ p ∈ S.attach, ((√(p.1 : ℝ) : ℂ) - ψ (r p)).re = 0 := by
      have hα : (⟨_, hαL⟩ : L) = ∑ p ∈ S.attach, r p := by
        ext; simp only [r, AddSubmonoidClass.coe_finsetSum]
        exact (Finset.sum_attach S fun p => √(p : ℝ)).symm
      have hφ : φ ⟨_, hαL⟩ = ∑ p ∈ S.attach, ((√(p.1 : ℝ) : ℝ) : ℂ) := by
        rw [Finset.sum_attach S fun p => ((√(p : ℝ) : ℝ) : ℂ)]
        exact Complex.ofReal_sum S fun p => √(p : ℝ)
      rw [← Complex.re_sum, Finset.sum_sub_distrib, ← map_sum, ← hα, ← h, hφ, sub_self,
        Complex.zero_re]
    have hre : ∀ p ∈ S.attach, 0 ≤ ((√(p.1 : ℝ) : ℂ) - ψ (r p)).re := by
      intro p _
      rcases hsq p with e | e <;> rw [e] <;> simp [Real.sqrt_nonneg]
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hre).1 hsum
    refine algHom_ext_of_eq_adjoin ℚ hL fun x hx => ?_
    obtain ⟨p, hp, rfl⟩ := hx
    have hp0 := hzero ⟨p, hp⟩ (Finset.mem_attach _ _)
    change (√(p : ℝ) : ℂ) = ψ (r ⟨p, hp⟩)
    rcases hsq ⟨p, hp⟩ with e | e
    · exact e.symm
    · rw [e] at hp0 ⊢
      have : √(p : ℝ) = 0 := by simp at hp0; simp [hp0]
      simp [this]
  have h2 := adjoin_map ℚ {(⟨_, hαL⟩ : L)} L.val
  rw [Set.image_singleton] at h2
  calc ℚ⟮∑ p ∈ S, √(p : ℝ)⟯ = map L.val ℚ⟮(⟨_, hαL⟩ : L)⟯ := h2.symm
    _ = map L.val ⊤ := by congr 1
    _ = L := by rw [← AlgHom.fieldRange_eq_map, fieldRange_val]

/-- **The sum of the square roots of `k` distinct primes generates a field of degree `2^k`.** -/
theorem finrank_adjoin_simple_sum_sqrt_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Module.finrank ℚ ℚ⟮∑ p ∈ S, √(p : ℝ)⟯ = 2 ^ S.card := by
  rw [adjoin_simple_sum_sqrt, finrank_adjoin_sqrt_primes S hS]

end IntermediateField

/-- **The sum of the square roots of `k` distinct primes has degree `2^k` over `ℚ`**: its
minimal polynomial over `ℚ` has degree `2^k`. -/
theorem minpoly.natDegree_sum_sqrt_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (minpoly ℚ (∑ p ∈ S, √(p : ℝ))).natDegree = 2 ^ S.card := by
  rw [← IntermediateField.adjoin.finrank
    (IsIntegral.sum _ fun p _ => Real.isIntegral_sqrt_natCast p),
    IntermediateField.finrank_adjoin_simple_sum_sqrt_primes S hS]
