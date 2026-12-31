/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import PricedGrammars.Classical.NonnegMatrix.FrobeniusNormalForm
public import PricedGrammars.Classical.NonnegMatrix.Reachability
import PricedGrammars.Classical.NonnegMatrix.BlockTriangular
import PricedGrammars.Classical.NonnegMatrix.SpectralRadius

/-!
# The spectral radius over the classes of the condensation

For an entrywise-nonnegative real square matrix `M`, the spectral radius (over `ℂ`) is the
supremum of the spectral radii of the diagonal blocks of its condensation — the strongly
connected classes of the digraph of `M`, i.e. the diagonal blocks of the Frobenius normal form —
and the supremum is attained when the radius is positive. Hence `M` has spectral radius below
one exactly when every class block does.

## Main definitions

* `Matrix.condensationClass` — the strongly connected class of a vertex in the
  digraph of `M`.

## Main results

* `Matrix.spectralRadius_eq_iSup_condensationClass` — the radius is the supremum of
  the class blocks' radii.
* `Matrix.exists_condensationClass_spectralRadius_eq` — the supremum is attained
  when the radius is positive.
* `Matrix.spectralRadius_lt_one_iff_forall_condensationClass` — radius below one iff
  every class block's radius is below one.
* `Matrix.spectralRadius_blockOn_le_of_subset` — a block's radius is monotone in the
  set.

## Modeling decisions

* The matrix is real and entrywise nonnegative on a finite nonempty index type with decidable
  equality; blocks are `Matrix.blockOn` (entries outside the set zeroed) and radii are taken in
  `ℂ` after `Complex.ofReal`. The class of `x` is `sccClass M x`.

## Scope

* Nonnegativity of the entries is assumed throughout; no statement is made for signed matrices.

## References

* A. Berman and R. J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*, ch. 2.

## Tags

spectral radius, nonnegative matrix, Frobenius normal form, condensation, strongly connected
-/

@[expose] public section

namespace Matrix

open Matrix in
open scoped BigOperators ENNReal Matrix in
/-- **A block's radius is monotone in the set.** In particular a condensation class contained in a
larger set has a radius bounded by the larger set's block. Here `M` is entrywise nonnegative. -/
theorem spectralRadius_blockOn_le_of_subset {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {M : Matrix V V ℝ} (hM : ∀ (i j : V), (0 : ℝ) ≤ M i j) {S T : Set V} (hsub : S ⊆ T) :
    spectralRadius ℂ ((M.blockOn S).map Complex.ofReal) ≤ spectralRadius ℂ ((M.blockOn T).map
    Complex.ofReal) :=
  Matrix.spectralRadius_le_of_entrywise_le (blockOn_nonneg hM S)
    (blockOn_mono hM hsub)

open Matrix in
open scoped BigOperators ENNReal Matrix in
/-- The **condensation class** of `x`: the strongly connected class of `x` in the digraph
of `M` (`Matrix.sccClass`), the diagonal block of the Frobenius normal form carrying `x`. -/
abbrev condensationClass {V : Type*} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) (x : V) : Set V
    :=
    sccClass M x

open Matrix in
open scoped BigOperators ENNReal Matrix in
/-- **The spectral radius of the normal form.** Here `M` is entrywise nonnegative. -/
theorem spectralRadius_eq_iSup_condensationClass {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {M : Matrix V V ℝ} (hM : ∀ (i j : V), (0 : ℝ) ≤ M i j) : spectralRadius ℂ (M.map
    Complex.ofReal) = ⨆ x, spectralRadius ℂ ((M.blockOn
    (Matrix.condensationClass M x)).map Complex.ofReal) :=
  spectralRadius_eq_iSup_sccClass hM

open Matrix in
open scoped BigOperators ENNReal Matrix in
/-- **The supremum is attained**, whenever the spectral radius is positive. Here `M` is entrywise
nonnegative. -/
theorem exists_condensationClass_spectralRadius_eq {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {M : Matrix V V ℝ} (hM : ∀ (i j : V), (0 : ℝ) ≤ M i j)
    (hpos : (0 : ENNReal) < spectralRadius ℂ (M.map Complex.ofReal)) : ∃ x, spectralRadius ℂ
    ((M.blockOn (Matrix.condensationClass M x)).map
    Complex.ofReal) = spectralRadius ℂ (M.map Complex.ofReal) :=
  exists_sccClass_spectralRadius_eq hM hpos

open Matrix in
open scoped BigOperators ENNReal Matrix in
/-- **The condensation route.** A nonnegative matrix is subcritical exactly when every diagonal
block of its condensation is: the "hence" from a per-component bound to the whole matrix
is an equality of the radius with the attained supremum of the blocks' radii, not an
implication with a gap in it. -/
theorem spectralRadius_lt_one_iff_forall_condensationClass {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {M : Matrix V V ℝ} (hM : ∀ (i j : V), (0 : ℝ) ≤ M i j) : spectralRadius ℂ (M.map
    Complex.ofReal) < (1 : ENNReal) ↔ ∀ (x : V), spectralRadius ℂ ((M.blockOn
    (Matrix.condensationClass M x)).map Complex.ofReal) < (1 :
    ENNReal) := by
  constructor
  · exact fun h x => lt_of_le_of_lt (spectralRadius_blockOn_le hM _) h
  · intro h
    rcases eq_or_ne (spectralRadius ℂ (M.map Complex.ofReal)) 0 with hz | hne
    · rw [hz]; exact zero_lt_one
    · obtain ⟨x, hx⟩ :=
        exists_condensationClass_spectralRadius_eq hM (pos_iff_ne_zero.mpr hne)
      exact hx ▸ h x

end Matrix
