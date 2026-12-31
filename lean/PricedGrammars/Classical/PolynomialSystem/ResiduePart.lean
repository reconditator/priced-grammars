/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.ZMod.Defs

/-!
# The part of a polynomial on one residue class of the degree

For a real polynomial `f` and a residue `i` modulo `D`, the part of `f` on `i` keeps the terms
`X ^ n` with `n ≡ i (mod D)`. The parts of `f` sum to `f`, multiplication by `X` shifts the residue
by one, and the part of a product is the sum, over the ways to split the residue among the factors,
of the products of the parts.

## Main definitions

* `Polynomial.residuePart` — the part of a polynomial on a residue, as a linear map.

## Main results

* `Polynomial.sum_residuePart` — the parts sum to the polynomial (for `D ≥ 1`).
* `Polynomial.residuePart_X_mul` — multiplication by `X` shifts the residue.
* `Polynomial.residuePart_prod` — the part of a finite product (for `D ≥ 1`).

## Modeling decisions

* Residues live in `ZMod D`; the degree `n` is read there by the cast. `D ≥ 1` is the instance
  `NeZero D`, asked only where a sum over all residues occurs. At `D = 0` the part on `i` has at
  most one term, since `ZMod 0 = ℤ`.
* The linear map is over `ℝ`, the coefficients used by the tree function of a polynomial system.

## Scope

Finite products of real polynomials only; power series are not treated here.

## Tags

polynomial, residue class, multisection
-/

@[expose] public section

open Polynomial

noncomputable section

namespace Polynomial

/-- The **part of `f` on the residue `i`**: the terms `X ^ n` with `n ≡ i (mod D)`, a linear map
of `f`. -/
def residuePart (D : ℕ) (i : ZMod D) : ℝ[X] →ₗ[ℝ] ℝ[X] :=
  lsum fun n => if (n : ZMod D) = i then monomial n else 0

/-- The coefficients of the part of `f` on `i`. -/
theorem coeff_residuePart (D : ℕ) (i : ZMod D) (f : ℝ[X]) (n : ℕ) :
    (residuePart D i f).coeff n = if (n : ZMod D) = i then f.coeff n else 0 := by
  rw [residuePart, lsum_apply, sum_def, finsetSum_coeff]
  rw [Finset.sum_eq_single n]
  · split_ifs <;> simp
  · intro m _ hm
    split_ifs <;> simp [coeff_monomial, hm]
  · intro hn
    simp [notMem_support_iff.mp hn]

/-- The parts of a polynomial on the residues modulo `D ≥ 1` sum to the polynomial. -/
theorem sum_residuePart (D : ℕ) [NeZero D] (f : ℝ[X]) : ∑ i, residuePart D i f = f := by
  ext n
  simp [coeff_residuePart]

/-- Multiplication by `X` shifts the residue by one. -/
theorem residuePart_X_mul (D : ℕ) (j : ZMod D) (f : ℝ[X]) :
    residuePart D j (X * f) = X * residuePart D (j - 1) f := by
  ext n
  cases n with
  | zero => simp [coeff_residuePart]
  | succ n => simp [coeff_residuePart, coeff_X_mul, eq_sub_iff_add_eq]

/-- A constant factor passes through the part on a residue. -/
theorem residuePart_C_mul (D : ℕ) (j : ZMod D) (c : ℝ) (f : ℝ[X]) :
    residuePart D j (C c * f) = C c * residuePart D j f := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul]

/-- A degree with a nonzero coefficient in a product of parts on the residues `α_z` lies on the
residue `∑_z α_z`. -/
theorem natCast_eq_sum_of_coeff_prod_residuePart_ne_zero (D : ℕ) {ι : Type*} (f : ι → ℝ[X])
    (α : ι → ZMod D) (s : Finset ι) (n : ℕ)
    (h : (∏ z ∈ s, residuePart D (α z) (f z)).coeff n ≠ 0) : (n : ZMod D) = ∑ z ∈ s, α z := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty =>
    have hn : n = 0 := by
      by_contra hn
      exact h (by simp [coeff_one, hn])
    simp [hn]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, coeff_mul] at h
    obtain ⟨⟨i, j⟩, hij, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hi : (i : ZMod D) = α a := by
      by_contra hi
      exact left_ne_zero_of_mul hne (by rw [coeff_residuePart, if_neg hi])
    rw [Finset.sum_insert ha, ← ih j (right_ne_zero_of_mul hne), ← hi,
      ← Finset.mem_antidiagonal.mp hij, Nat.cast_add]

/-- **Cutting a product by residues**: the part of `∏_z f_z` on `c` is the sum, over the families
`α` of residues with sum `c`, of `∏_z` the part of `f_z` on `α_z`. Here `D ≥ 1`. -/
theorem residuePart_prod (D : ℕ) [NeZero D] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℝ[X]) (c : ZMod D) :
    residuePart D c (∏ z, f z) =
      ∑ α : ι → ZMod D with ∑ z, α z = c, ∏ z, residuePart D (α z) (f z) := by
  conv_lhs => rw [← Finset.prod_congr rfl fun z _ ↦ sum_residuePart D (f z)]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  ext n
  rw [coeff_residuePart]
  have h := natCast_eq_sum_of_coeff_prod_residuePart_ne_zero D f α Finset.univ n
  split_ifs with hn hc hc
  · rfl
  · exact by_contra fun h0 ↦ hc ((h h0).symm.trans hn)
  · exact (by_contra fun h0 ↦ hn ((h (Ne.symm h0)).trans hc))
  · simp

end Polynomial
