/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import PricedGrammars.DerivationLaw.BranchingProcess.Extinction
public import PricedGrammars.DerivationLaw.BranchingProcess.RealTransfer
import PricedGrammars.Classical.NonnegMatrix.SpectralRadius

/-!
# A spectral certificate for subcriticality

This library carries two different statements of "the branching dies out".
The operational one, `IsSubcritical`, says the expected generation-`n`
population vanishes; it lives in `ℝ≥0∞` and is the hypothesis of the derivation law
`derivPMF` and of the derivation-expectation theorems. The spectral one says the mean
matrix has spectral radius below one; it lives in `ℝ` (spectra taken over `ℂ`
after the entrywise transfer). This file proves that the spectral condition implies
the operational one, for an arbitrary offspring law on a finite skeleton.

## Main results

* `isSubcritical_of_spectralRadius_lt_one` — **the bridge.** For any offspring law
  `L`, a real mean matrix `meanMatrix (prodProb L)` of spectral radius below one
  gives `IsSubcritical L` (by the converse Neumann statement: `ρ < 1` makes the
  entries of the powers tend to `0`). No irreducibility or primitivity is assumed.
* `lawMeanMatrix_pow_apply`, `meanMatrix_pow_apply` — the powers of the mean matrix in `ℝ≥0∞`
  and in `ℝ` are entrywise the coercions of the powers of `lawMeanMatrixNN L`.

## Modeling decisions

* `ProperLaw G` is an arbitrary production law on a finite skeleton; the
  results need no hypothesis on how it was obtained. The mean matrix is read in two
  coordinate systems, `lawMeanMatrix L` in `ℝ≥0∞` and `meanMatrix (prodProb L)` in
  `ℝ`, both coercions of `lawMeanMatrixNN L`; `lawMeanMatrix_pow_apply` and
  `meanMatrix_pow_apply` identify their powers entrywise.
* The spectral certificate is `spectralRadius ℂ (M.map Complex.ofReal) < 1`, the
  spectral radius of the complexified real matrix.

## Scope

* Only the direction spectral `⇒` operational is proved here; the converse
  (`IsSubcritical` implying `ρ < 1`) is not stated in this file.
* No derivation expectation, no generating function and no tilted law is evaluated in this module.

## Tags

subcriticality, spectral radius, mean matrix, Neumann series
-/

@[expose] public section

open Filter Matrix

open scoped ENNReal NNReal Topology BigOperators

open PricedGrammars

namespace PricedGrammars

namespace SubcriticalCertificate

open PricedGrammars.DerivationLaw

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### The two readings of a matrix power -/

/-- The `ℝ≥0∞` mean matrix powers are the coercions of the `ℝ≥0` ones. -/
theorem lawMeanMatrix_pow_apply (L : ProperLaw G) (n : ℕ) (R S : V) :
    (lawMeanMatrix L ^ n) R S = ((lawMeanMatrixNN L ^ n) R S : ℝ≥0) := by
  rw [lawMeanMatrix_eq_map, ← map_pow, RingHom.mapMatrix_apply, Matrix.map_apply]
  rfl

/-- The real mean matrix powers are the coercions of the same `ℝ≥0` ones. -/
theorem meanMatrix_pow_apply (L : ProperLaw G) (n : ℕ) (R S : V) :
    ((G.meanMatrix (prodProb L)) ^ n) R S = ((lawMeanMatrixNN L ^ n) R S : ℝ) := by
  rw [meanMatrix_eq_map, ← map_pow]
  simp [RingHom.mapMatrix_apply]

/-- The row sum of a mean-matrix power dominates the all-ones-weighted row. -/
theorem mulVec_one_le (L : ProperLaw G) (n : ℕ) (R : V) :
    ((lawMeanMatrix L ^ n) *ᵥ (fun _ => (1 : ℝ≥0∞))) R
      ≤ ((∑ S : V, (lawMeanMatrixNN L ^ n) R S : ℝ≥0) : ℝ≥0∞) := by
  rw [Matrix.mulVec_apply_eq_sum, ENNReal.ofNNReal_finsetSum]
  refine Finset.sum_le_sum fun S _ => ?_
  rw [lawMeanMatrix_pow_apply]
  exact mul_le_of_le_one_right' le_rfl

/-! ### The bridge -/

/-- **Subcriticality from a spectral certificate**: a proper law whose mean matrix has spectral
radius below one is subcritical (its expected generation sizes tend to zero). -/
theorem isSubcritical_of_spectralRadius_lt_one (L : ProperLaw G)
    (h : spectralRadius ℂ ((G.meanMatrix (prodProb L)).map Complex.ofReal) < 1) :
    IsSubcritical L := by
  intro R
  have hreal : ∀ S : V,
      Tendsto (fun n => ((lawMeanMatrixNN L ^ n) R S : ℝ)) atTop (𝓝 0) := fun S => by
    have hpow := Matrix.tendsto_pow_apply_of_spectralRadius_lt_one h R S
    simpa [meanMatrix_pow_apply] using hpow
  have hnn : ∀ S : V, Tendsto (fun n => (lawMeanMatrixNN L ^ n) R S) atTop (𝓝 0) := fun S => by
    rw [← NNReal.tendsto_coe]
    simpa using hreal S
  have hsum : Tendsto (fun n => ∑ S : V, (lawMeanMatrixNN L ^ n) R S) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun S (_ : S ∈ Finset.univ) => hnn S
  have hupper : Tendsto
      (fun n => ((∑ S : V, (lawMeanMatrixNN L ^ n) R S : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 0) := by
    have := ENNReal.tendsto_coe.2 hsum
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun _ => zero_le) (fun n => mulVec_one_le L n R)

end SubcriticalCertificate

end PricedGrammars
