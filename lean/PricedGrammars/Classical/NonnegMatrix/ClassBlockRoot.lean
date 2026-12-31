/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import PricedGrammars.Classical.NonnegMatrix.Reachability
import PricedGrammars.Classical.NonnegMatrix.SpectralRadius
import PricedGrammars.Classical.NonnegMatrix.Subinvariance

/-!
# The class block's spectral radius is its Perron root

For an entrywise nonnegative matrix `M` and a nonempty set `C` of indices, the principal `C`-block
`Matrix.blockOn M C` has spectral radius exactly `ρ` as soon as `ρ > 0` is the root of a left
eigenvector of that block which is positive on `C` and zero off it. This is the class-level
ingredient for reading the spectral radius of a reducible matrix off its critical class.

## Main results

All results take `M` entrywise nonnegative, a root `ρ > 0` and a left eigenvector `u` of the
`C`-block at `ρ` that is positive on `C` and zero off it; `C` is any set of indices (no class
structure is assumed).

* `spectralRadius_blockOn_class_le` — the block's spectral radius is at most `ρ`.
* `le_spectralRadius_blockOn_class` — the block's spectral radius is at least `ρ` (needs `C`
  nonempty).
* `spectralRadius_blockOn_class` — **the class block's spectral radius is `ρ`** (needs `C`
  nonempty).

## Modeling decisions

* Spectral radii are Mathlib's `spectralRadius ℂ` of the complexified matrix, valued in
  `ℝ≥0∞`, and compared with `ENNReal.ofReal ρ`.
* Blocks are principal blocks padded with zeros (`Matrix.blockOn`), so all matrices share
  the index type `V`.
* Both bounds are Collatz–Wielandt bounds built from the eigenvector: the upper bound pads
  `u` with ones off `C` to get a strictly positive certificate for the transposed block, the
  lower bound uses `u` as it stands with the zero-tolerant bound.

## Scope

* The eigenvector `u` and its root are inputs; for a class `C` of `M`
  (`Matrix.IsClass`) their existence is `Matrix.exists_class_left_eigenvector`.
* Only the radius of the `C`-block is identified. Nothing here relates it to the spectral
  radius of the whole matrix `M` or of the blocks off `C`.
* No statement about other eigenvalues, their multiplicity, or the Jordan structure at `ρ` is
  made.

## References

* E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer, 1981, ch. 1.
* A. Berman and R. J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*, SIAM, 1994,
  ch. 2.

## Tags

spectral radius, Perron root, nonnegative matrix, principal block, Collatz-Wielandt
-/

@[expose] public section

open scoped BigOperators Topology ENNReal

open Matrix

namespace Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### The class block's own radius -/

/-- **The class block is dominated by its root.** Padding the class eigenvector with ones off the
class gives a strictly positive Collatz–Wielandt certificate for the *reversed* block: on the class
the padding contributes nothing, because the block's rows off the class vanish, and off the class
the whole column vanishes, so the certificate has all the slack it needs. Here `M` is entrywise
nonnegative, `C` is any set of indices, `rho > 0`, and `u`, positive on `C` and zero off it, is a
left eigenvector of the `C`-block of `M` at `rho`. -/
theorem spectralRadius_blockOn_class_le [Nonempty V] {M : Matrix V V ℝ} {C : Set V}
    {rho : ℝ} {u : V → ℝ} (hM : ∀ i j, 0 ≤ M i j) (hrho : 0 < rho)
    (hupos : ∀ i ∈ C, 0 < u i) (huzero : ∀ i, i ∉ C → u i = 0)
    (hueig : u ᵥ* blockOn M C = rho • u) :
    spectralRadius ℂ ((blockOn M C).map Complex.ofReal) ≤ ENNReal.ofReal rho := by
  classical
  set v : V → ℝ := fun i => if i ∈ C then u i else 1 with hvdef
  have hv0 : ∀ i, 0 < v i := fun i => by
    rw [hvdef]
    by_cases hi : i ∈ C
    · simp only [if_pos hi]; exact hupos i hi
    · simp only [if_neg hi]; exact one_pos
  have hTnn : ∀ i j, 0 ≤ (blockOn M C)ᵀ i j := fun i j => by
    rw [Matrix.transpose_apply]; exact blockOn_nonneg hM C j i
  have hcert : ∀ i, ((blockOn M C)ᵀ *ᵥ v) i ≤ rho * v i := by
    intro i
    by_cases hi : i ∈ C
    · have hcol : ∀ j, (blockOn M C)ᵀ i j * v j = u j * blockOn M C j i := fun j => by
        rw [Matrix.transpose_apply]
        by_cases hj : j ∈ C
        · simp only [hvdef, if_pos hj]; ring
        · rw [blockOn_of_notMem_left hj, huzero j hj, zero_mul, mul_zero]
      refine le_of_eq ?_
      rw [Matrix.mulVec_apply_eq_sum, Finset.sum_congr rfl fun j _ => hcol j,
        ← dotProduct, ← Matrix.vecMul, hueig, Pi.smul_apply, smul_eq_mul, hvdef]
      simp only [if_pos hi]
    · have hcol : ∀ j, (blockOn M C)ᵀ i j * v j = 0 := fun j => by
        rw [Matrix.transpose_apply, blockOn_of_notMem_right hi, zero_mul]
      rw [Matrix.mulVec_apply_eq_sum, Finset.sum_congr rfl fun j _ => hcol j,
        Finset.sum_const_zero]
      exact mul_nonneg hrho.le (hv0 i).le
  have hT := spectralRadius_le_of_mulVec_le hTnn hv0 hrho.le hcert
  rwa [Matrix.transpose_map, Matrix.spectralRadius_transpose] at hT

/-- **The class block dominates its root.** A left eigenvector of the class block with eigenvalue
`rho > 0`, strictly positive on the class and zero off it, gives `rho ≤ ρ(blockOn M C)`; the vector
is used as it stands, zeros off the class included. Here `M` is entrywise nonnegative and `C` is
nonempty. -/
theorem le_spectralRadius_blockOn_class {M : Matrix V V ℝ} {C : Set V}
    {rho : ℝ} {u : V → ℝ} (hM : ∀ i j, 0 ≤ M i j) (hCne : C.Nonempty) (hrho : 0 < rho)
    (hupos : ∀ i ∈ C, 0 < u i) (huzero : ∀ i, i ∉ C → u i = 0)
    (hueig : u ᵥ* blockOn M C = rho • u) :
    ENNReal.ofReal rho ≤ spectralRadius ℂ ((blockOn M C).map Complex.ofReal) := by
  obtain ⟨c₀, hc₀⟩ := hCne
  have hunn : ∀ i, 0 ≤ u i := fun i => by
    by_cases hi : i ∈ C
    · exact (hupos i hi).le
    · rw [huzero i hi]
  refine Matrix.le_spectralRadius_of_le_vecMul (blockOn_nonneg hM C) hunn (hupos c₀ hc₀)
    hrho.le fun j => ?_
  rw [hueig, Pi.smul_apply, smul_eq_mul]

/-- **The class block's radius is its Perron root.** Here `M` is entrywise nonnegative, `C` is a
nonempty set of indices, and `u`, positive on `C` and zero off it, is a left eigenvector of the
`C`-block of `M` at `rho > 0`. -/
theorem spectralRadius_blockOn_class [Nonempty V] {M : Matrix V V ℝ} {C : Set V}
    {rho : ℝ} {u : V → ℝ} (hM : ∀ i j, 0 ≤ M i j) (hCne : C.Nonempty) (hrho : 0 < rho)
    (hupos : ∀ i ∈ C, 0 < u i) (huzero : ∀ i, i ∉ C → u i = 0)
    (hueig : u ᵥ* blockOn M C = rho • u) :
    spectralRadius ℂ ((blockOn M C).map Complex.ofReal) = ENNReal.ofReal rho :=
  le_antisymm (spectralRadius_blockOn_class_le hM hrho hupos huzero hueig)
    (le_spectralRadius_blockOn_class hM hCne hrho hupos huzero hueig)

end Matrix
