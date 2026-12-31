/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.FrobeniusNormalForm
import PricedGrammars.Classical.NonnegMatrix.BlockTriangular

/-!
# The spectral radius is the maximum over the diagonal blocks, attained at every `A ≥ 0`

For a real matrix `A ≥ 0` on a nonempty finite index type, the spectral radius `ρ(A)` is the
supremum of the radii of the diagonal blocks `blockOn A (sccClass A x)` of its Frobenius normal
form (`Matrix.spectralRadius_eq_iSup_sccClass`), and some block attains it. The attainment
`Matrix.exists_sccClass_spectralRadius_eq` is stated under `0 < ρ(A)`; this file removes that
hypothesis: at `ρ(A) = 0` every block has radius `0` (each is at most `ρ(A)`), so every index
attains it.

## Main results

* `Matrix.spectralRadius_eq_iSup_sccClass_and_exists_eq` — for `A ≥ 0` on a nonempty finite index
  type, `ρ(A) = ⨆ x, ρ(blockOn A (sccClass A x))` and some `x` has
  `ρ(blockOn A (sccClass A x)) = ρ(A)`: the supremum is a maximum. No positivity of `ρ(A)` is
  assumed.

## Modeling decisions

* The spectral radius is mathlib's `spectralRadius ℂ` of the complexified matrix, valued in
  `ℝ≥0∞`; the component of `x` is `Matrix.sccClass A x` and the block on it is `Matrix.blockOn`
  (the matrix with the entries outside the component set to zero), as in the file it completes.
* `[Nonempty n]` is the one hypothesis beyond `A ≥ 0`, and it is needed: on an empty index type
  there is no index to attain anything.

## Scope

* Only the value and its attainment are stated; which components attain it (the basic classes)
  is not described here.

## Tags

spectral radius, Frobenius normal form, strongly connected components, nonnegative matrix
-/

@[expose] public section

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The spectral radius over the components, attained.** For `A ≥ 0` on a nonempty finite index
type, `ρ(A)` is the supremum of the radii of the diagonal blocks of its Frobenius normal form, and
some block attains it, at every `A ≥ 0` (also at `ρ(A) = 0`). -/
theorem spectralRadius_eq_iSup_sccClass_and_exists_eq [Nonempty n] {A : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) :
    spectralRadius ℂ (A.map Complex.ofReal)
        = ⨆ x : n, spectralRadius ℂ ((blockOn A (sccClass A x)).map Complex.ofReal) ∧
      ∃ x : n, spectralRadius ℂ ((blockOn A (sccClass A x)).map Complex.ofReal)
        = spectralRadius ℂ (A.map Complex.ofReal) := by
  refine ⟨spectralRadius_eq_iSup_sccClass hA, ?_⟩
  rcases eq_or_ne (spectralRadius ℂ (A.map Complex.ofReal)) 0 with hz | hz
  · refine ⟨Classical.arbitrary n, ?_⟩
    rw [hz]
    exact le_antisymm (hz ▸ spectralRadius_blockOn_le hA _) bot_le
  · exact exists_sccClass_spectralRadius_eq hA (pos_iff_ne_zero.mpr hz)

end Matrix
