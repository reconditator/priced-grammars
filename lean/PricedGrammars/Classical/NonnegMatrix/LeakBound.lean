/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import PricedGrammars.Classical.NonnegMatrix.RealRadius
import PricedGrammars.Classical.NonnegMatrix.SubstochasticLeak

/-!
# The leak certificate, quantitatively: an explicit ceiling for `ρ(B)`

`Matrix.spectralRadius_le_of_deficient` bounds the spectral radius of a substochastic matrix
with a deficient row in every class by `(1 − δ^{|V|})^{1/|V|}` (that statement is in
`PricedGrammars.Classical.NonnegMatrix.SubstochasticLeak`). This file names that ceiling,
`leakBound δ N`,
records its elementary properties, and restates the weighted form of the bound
(`Matrix.spectralRadius_le_of_deficient_mulVec`) through it, together with the real-valued form
through the real spectral radius.

## Main definitions

* `leakBound δ N = (1 − δ^N)^{1/N}` — the ceiling, as a closed form in the
  per-class deficiency `δ` and the index-set size `N` alone.

## Main results

* `leakBound_nonneg`, `leakBound_lt_one` — it is a genuine bound below one: nonnegative for
  `0 ≤ δ ≤ 1`, and strictly below `1` for `0 < δ ≤ 1` and `N ≥ 1`.
* `Matrix.leakBound_anti` — for `0 ≤ δ₁ ≤ δ₂ ≤ 1` the ceiling at `δ₂` is at most
  the ceiling at `δ₁`.
* `Matrix.spectralRadius_le_leakBound_of_deficient_mulVec` — **the weighted leak certificate**: for
  `A ≥ 0` and `0 < δ ≤ 1`, a strictly positive `v` with `A·v ≤ v` and a `v`-weighted `δ`-deficient
  row in every class gives `ρ(A) ≤ leakBound δ |V|` (`Matrix.spectralRadius_le_of_deficient_mulVec`
  read through `leakBound`).
* `Matrix.realRadius_le_leakBound_of_deficient_mulVec` — the same ceiling for the real
  spectral radius of `RealRadius`, on a nonempty index type.

## Modeling decisions

* **Matrices only.** The results concern a real square matrix on a finite nonempty index type. A
  caller supplies the matrix and, in the weighted form, the strictly positive vector.
* **"Every class" means every nonempty set of indices.** The deficiency hypothesis is asked of
  every nonempty `Finset` of indices: each such set contains a row keeping at
  most `1 − δ` of its (weighted) mass inside the set.
* **The spectral radius** is `spectralRadius ℂ` of the complexified matrix, a value in `ℝ≥0∞`;
  `Matrix.realRadius_le_leakBound_of_deficient_mulVec` restates the weighted form
  through `Matrix.realRadius` as a real inequality.

## Scope

The ceiling `leakBound δ |V|` is an upper bound only and is not claimed sharp. The exponent is the
full index-set size, whatever the class structure of the matrix. The hypotheses are exactly those of
each statement: entrywise nonnegativity, subinvariance `A·v ≤ v` of a strictly positive vector `v`,
the deficiency on every nonempty set, and `0 < δ ≤ 1`.

## Implementation notes

* The route is that of `Matrix.spectralRadius_le_of_deficient` — `‖B^N‖_∞ ≤ 1 − δ^N` by the
  leak induction `Matrix.sum_pow_card_apply_le_one_sub_pow`, then Gelfand at the `N`-th root. No
  Perron–Frobenius input, no eigenvector.
* The ceiling is *not* claimed to be sharp. It is claimed to be explicit, and
  to depend on nothing but `δ` and `N`.

The file is graph-free.

## References

* J. G. Kemeny and J. L. Snell, *Finite Markov Chains*, Van Nostrand, 1960, ch. III.
* E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer, 1981, ch. 1–2.

## Tags

spectral radius, substochastic matrix, leak certificate, Gelfand formula
-/

@[expose] public section

open scoped BigOperators Topology Matrix.Norms.Operator ENNReal NNReal

open Matrix Filter

namespace Matrix

/-! ### The closed-form ceiling -/

variable {δ : ℝ}

/-- **The leak ceiling** `(1 − δ^N)^{1/N}`: the spectral bound a per-class
deficiency `δ` on an index set of size `N` certifies. JUNK VALUE: `1` at `N = 0`. -/
noncomputable def leakBound (δ : ℝ) (N : ℕ) : ℝ := (1 - δ ^ N) ^ ((N : ℝ)⁻¹)

/-- `1 − δ^N` is nonnegative for `δ` in the unit interval. -/
lemma one_sub_pow_nonneg (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (N : ℕ) :
    (0 : ℝ) ≤ 1 - δ ^ N := by
  have h : δ ^ N ≤ 1 := pow_le_one₀ hδ0 hδ1
  linarith

/-- The leak ceiling is nonnegative for `δ` in the unit interval. -/
lemma leakBound_nonneg (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (N : ℕ) :
    0 ≤ leakBound δ N :=
  Real.rpow_nonneg (one_sub_pow_nonneg hδ0 hδ1 N) _

/-- **The ceiling is below one.** Here `0 < δ ≤ 1` and `N > 0`. -/
lemma leakBound_lt_one (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {N : ℕ} (hN : 0 < N) :
    leakBound δ N < 1 := by
  have hpos : (0 : ℝ) < δ ^ N := pow_pos hδ0 N
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  refine Real.rpow_lt_one (one_sub_pow_nonneg hδ0.le hδ1 N) (by linarith) ?_
  positivity

/-! ### The quantitative certificate -/

section Matrices

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The weighted quantitative certificate.** A strictly positive `v` with `A·v ≤ v`, together with
a `v`-weighted `δ`-deficient row in every nonempty set of indices, gives
`ρ(A) ≤ (1 − δ^{|V|})^{1/|V|}`. This is `Matrix.spectralRadius_le_of_deficient_mulVec` with the
ceiling named. Here `A` is entrywise nonnegative and `0 < δ ≤ 1`. -/
theorem spectralRadius_le_leakBound_of_deficient_mulVec [Nonempty V] {A : Matrix V V ℝ}
    {v : V → ℝ} (hA : ∀ i j, 0 ≤ A i j) (hv : ∀ i, 0 < v i)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hsub : ∀ i, (A *ᵥ v) i ≤ v i)
    (hdef : ∀ C : Finset V, C.Nonempty →
      ∃ R ∈ C, ∑ S ∈ C, A R S * v S ≤ (1 - δ) * v R) :
    spectralRadius ℂ (A.map Complex.ofReal)
      ≤ ENNReal.ofReal (leakBound δ (Fintype.card V)) :=
  Matrix.spectralRadius_le_of_deficient_mulVec hA hv hδ0 hδ1 hsub hdef

end Matrices

open scoped BigOperators ENNReal in
open Matrix in
/-- **The weighted leak certificate, as a real inequality.** A nonnegative matrix with a strictly
positive subinvariant vector `v` and a `v`-weighted `δ`-deficient row in every nonempty set of
indices has real spectral radius at most `(1 − δ^{|V|})^{1/|V|}`. Here `0 < δ ≤ 1`. -/
theorem realRadius_le_leakBound_of_deficient_mulVec {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {A : Matrix V V ℝ} {v : V → ℝ} {δ : ℝ}
    (hA : ∀ (i j : V), (0 : ℝ) ≤ A i j) (hv : ∀ (i : V), (0 : ℝ) < v i) (hδ0 : (0 : ℝ) < δ)
    (hδ1 : δ ≤ (1 : ℝ)) (hsub : ∀ (i : V), A.mulVec v i ≤ v i)
    (hdef : ∀ (C : Finset V), C.Nonempty → ∃ R ∈ C, ∑ S ∈ C, A R S * v S ≤ ((1 : ℝ) - δ) * v R) :
    Matrix.realRadius A ≤ Matrix.leakBound δ
    (Fintype.card V) :=
  (realRadius_le_iff_spectralRadius_le A (leakBound_nonneg hδ0.le hδ1 _)).2
    (Matrix.spectralRadius_le_leakBound_of_deficient_mulVec hA hv hδ0 hδ1 hsub hdef)

open scoped BigOperators ENNReal in
open Matrix in
/-- **The leak ceiling is antitone in the deficiency.** For `0 ≤ δ₁ ≤ δ₂ ≤ 1` the ceiling at `δ₂` is
at most the ceiling at `δ₁`. -/
theorem leakBound_anti {δ₁ δ₂ : ℝ} (h0 : (0 : ℝ) ≤ δ₁) (h : δ₁ ≤ δ₂)
    (h1 : δ₂ ≤ (1 : ℝ)) (N : ℕ) : Matrix.leakBound δ₂ N ≤
    Matrix.leakBound δ₁ N := by
  refine Real.rpow_le_rpow (one_sub_pow_nonneg (h0.trans h) h1 N) ?_ (by positivity)
  have := pow_le_pow_left₀ h0 h N
  linarith

end Matrix
