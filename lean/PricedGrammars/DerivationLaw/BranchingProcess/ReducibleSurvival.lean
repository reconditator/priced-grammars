/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.BlockClass
public import PricedGrammars.Classical.NonnegMatrix.Reachability
public import PricedGrammars.DerivationLaw.BranchingProcess.DerivationMass
public import PricedGrammars.DerivationLaw.BranchingProcess.RealTransfer
import PricedGrammars.Classical.NonnegMatrix.RealRadius
import PricedGrammars.DerivationLaw.BranchingProcess.SurvivalCertificate

/-!
# Survival above criticality without irreducibility

`SurvivalCertificate` proves that a population survives with positive
probability wherever the mean matrix expands a nonnegative direction, and reads
that off the spectral radius of an *irreducible* principal submatrix. This file
drops the irreducibility hypothesis from the spectral reading: for an
arbitrary offspring law,

    `ρ(mean matrix) > 1`  ⟹  `mass L R < 1`

at every rule `R` that lies in, or reaches along a positive path, some irreducible
principal block whose own spectral radius exceeds one.

## Main results

* `PricedGrammars.DerivationLaw.mass_lt_one_of_pow_pos` — survival propagates
  backwards along positive paths: a nonnegative certificate with factor `r > 1`, positive at
  `S₀`, and a positive path from `R₀` to `S₀` give `mass L R₀ < 1`.
* `PricedGrammars.DerivationLaw.mass_lt_one_of_isBlockClass` — **survival on
  an irreducible block of radius above one and at everything reaching it.**
* `PricedGrammars.DerivationLaw.exists_isBlockClass_mass_lt_one_of_spectralRadius`
  — **the reducible survival theorem**: if the mean matrix has spectral radius above one
  (and the rule set is nonempty), some block class has radius above one and every rule in
  its divergent set has extinction mass below one.
* `PricedGrammars.DerivationLaw.exists_mass_lt_one_of_spectralRadius` — the
  corollary: above criticality some rule has extinction probability
  below one (in `ℝ≥0∞`).

## Modeling decisions

* The population is a multitype branching process on a `Skeleton` with an arbitrary
  `ProperLaw L`; `mass L R ∈ ℝ≥0∞` is the probability that the population started at `R`
  dies out.
* The mean matrix is `G.meanMatrix (prodProb L)`: entry `(R, S)` is the expected number of
  `S`-children of an `R`-expansion under `L`. The offspring law is an input here, not the
  output of a pricing; nothing in the module modifies it.
* Spectral radii are taken over `ℂ` of the complexified matrix, valued in `ℝ≥0∞`.
* "Reaching the block" is the divergent set `Matrix.divergent` (the block together
  with its ancestors in the mean digraph).

## Scope

* Only the supercritical direction is proved: radius above one gives positive survival
  probability at the rules described. No converse, and no statement about rules that
  neither lie in nor reach the expanding block, is made.
* The survival probability is shown to be positive, not estimated.
* The block class is shown to exist; it is not identified with the block that realises the
  spectral radius of the whole matrix.

## Implementation notes

### The two steps

* **The block.** `ρ(M) > 1` produces an irreducible principal block whose own
  radius exceeds one (`Matrix.exists_isBlockClass_lt_spectralRadius`),
  and that block carries a Perron eigenvector, extended by zero to the whole
  rule set. Since the padded block is entrywise below `M`, the extension is a
  certificate for `M` itself, positive exactly on the block.
* **The reach.** A certificate transports along the powers of the matrix:
  `M^k ·ᵥ v` is again a certificate at the same expansion factor
  (`Matrix.mulVec_pow_certificate`, in
  `PricedGrammars.Classical.NonnegMatrix.RealRadius`), and it is positive at every rule
  from which a positive path of size `k` runs into the block.

The certificate theorem `DerivationLaw.mass_lt_one_of_mulVec_ge` of
`SurvivalCertificate` is the only input about derivations; both steps only manufacture a
certificate.

## Tags

branching process, survival, spectral radius, irreducible block,
Perron-Frobenius
-/

@[expose] public section

open scoped BigOperators Topology ENNReal NNReal

open Matrix

open PricedGrammars PricedGrammars.Skeleton

namespace PricedGrammars

namespace ReducibleSurvival

variable {V : Type*} [Fintype V] [DecidableEq V]

end ReducibleSurvival

end PricedGrammars

namespace PricedGrammars.DerivationLaw

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

section Reducible

variable (L : ProperLaw G)

/-- **Survival propagates backwards along the mean digraph.** A certificate positive at `S₀`,
together with a positive path of the mean matrix from `R₀` to `S₀`, puts the extinction mass at `R₀`
strictly below one — the transported certificate `M^k ·ᵥ v` is positive at `R₀` because that one
path already contributes. Here a certificate is a nonnegative vector `v` with `r·v ≤ M·v` for some
`r > 1`, `M` the mean matrix of `L`. -/
theorem mass_lt_one_of_pow_pos {v : V → ℝ} {r : ℝ} (hv : ∀ S, 0 ≤ v S) (hr : 1 < r)
    (hsup : ∀ R, r * v R ≤ (G.meanMatrix (prodProb L) *ᵥ v) R) {R₀ S₀ : V} {k : ℕ}
    (hpath : 0 < ((G.meanMatrix (prodProb L)) ^ k) R₀ S₀) (hS₀ : 0 < v S₀) :
    mass L R₀ < 1 := by
  have hMnn : ∀ i j, 0 ≤ G.meanMatrix (prodProb L) i j :=
    G.meanMatrix_nonneg fun U q => DerivationLaw.prodProb_nonneg L U q
  refine mass_lt_one_of_mulVec_ge L (v := (G.meanMatrix (prodProb L)) ^ k *ᵥ v)
    (fun S => Matrix.mulVec_nonneg
      (fun a b => Matrix.pow_apply_nonneg hMnn k a b) hv S)
    hr (fun R => mulVec_pow_certificate hMnn hsup k R) ?_
  rw [Matrix.mulVec_apply_eq_sum]
  refine lt_of_lt_of_le (mul_pos hpath hS₀) (Finset.single_le_sum
    (f := fun j => ((G.meanMatrix (prodProb L)) ^ k) R₀ j * v j) (fun j _ => ?_)
    (Finset.mem_univ S₀))
  exact mul_nonneg (Matrix.pow_apply_nonneg hMnn k R₀ j) (hv j)

/-- **Survival on an expanding irreducible block.** If the principal block of the
mean matrix on a block class `C` has spectral radius above one, then every rule
that lies in `C` — or reaches `C` along a positive path — has extinction mass below one.

The block's Perron eigenvector, extended by zero, is a certificate for the whole
mean matrix, because the padded block is entrywise below it and the extension is
nonnegative. -/
theorem mass_lt_one_of_isBlockClass {C : Set V}
    (hC : Matrix.IsBlockClass (G.meanMatrix (prodProb L)) C)
    (hρ : 1 < spectralRadius ℂ
      ((blockOn (G.meanMatrix (prodProb L)) C).map Complex.ofReal))
    {R₀ : V} (hR₀ : R₀ ∈ divergent (G.meanMatrix (prodProb L)) C) :
    mass L R₀ < 1 := by
  have hMnn : ∀ i j, 0 ≤ G.meanMatrix (prodProb L) i j :=
    G.meanMatrix_nonneg fun U q => DerivationLaw.prodProb_nonneg L U q
  obtain ⟨v, r, hr0, hvpos, hvzero, heig, hle⟩ :=
    Matrix.exists_blockOn_eigenvector hMnn hC
  have hr1 : 1 < r := by
    have hlt := lt_of_lt_of_le hρ hle
    rwa [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp,
      ENNReal.ofReal_lt_ofReal_iff hr0] at hlt
  have hvnn : ∀ S, 0 ≤ v S := fun S => by
    by_cases hS : S ∈ C
    · exact (hvpos S hS).le
    · rw [hvzero S hS]
  have hsup : ∀ R, r * v R ≤ (G.meanMatrix (prodProb L) *ᵥ v) R := fun R => by
    rw [← heig R, Matrix.mulVec_apply_eq_sum, Matrix.mulVec_apply_eq_sum]
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (blockOn_le hMnn C R j) (hvnn j)
  rcases hR₀ with hmem | ⟨c, hc, hreach⟩
  · exact mass_lt_one_of_mulVec_ge L hvnn hr1 hsup (hvpos R₀ hmem)
  · obtain ⟨k, -, hk⟩ := hreach
    exact mass_lt_one_of_pow_pos L hvnn hr1 hsup hk (hvpos c hc)

/-- **The reducible survival theorem.** A supercritical mean matrix — no
irreducibility, no connectivity — carries an
irreducible principal block whose own radius is above one, and every rule that
lies in that block or reaches it survives with positive probability. -/
theorem exists_isBlockClass_mass_lt_one_of_spectralRadius [Nonempty V]
    (hρ : 1 < spectralRadius ℂ ((G.meanMatrix (prodProb L)).map Complex.ofReal)) :
    ∃ C : Set V, Matrix.IsBlockClass (G.meanMatrix (prodProb L)) C ∧
      1 < spectralRadius ℂ
        ((blockOn (G.meanMatrix (prodProb L)) C).map Complex.ofReal) ∧
      ∀ R₀ ∈ divergent (G.meanMatrix (prodProb L)) C, mass L R₀ < 1 := by
  have hMnn : ∀ i j, 0 ≤ G.meanMatrix (prodProb L) i j :=
    G.meanMatrix_nonneg fun U q => DerivationLaw.prodProb_nonneg L U q
  obtain ⟨C, hC, hCρ⟩ := Matrix.exists_isBlockClass_lt_spectralRadius hMnn hρ
  exact ⟨C, hC, hCρ, fun R₀ hR₀ => mass_lt_one_of_isBlockClass L hC hCρ hR₀⟩

/-- **Above criticality something survives.** The clean
reading of the reducible survival theorem: a supercritical mean matrix has a rule
whose extinction mass is strictly below one. -/
theorem exists_mass_lt_one_of_spectralRadius [Nonempty V]
    (hρ : 1 < spectralRadius ℂ ((G.meanMatrix (prodProb L)).map Complex.ofReal)) :
    ∃ R₀ : V, mass L R₀ < 1 := by
  obtain ⟨C, hC, -, hall⟩ := exists_isBlockClass_mass_lt_one_of_spectralRadius L hρ
  obtain ⟨c, hc⟩ := hC.nonempty
  exact ⟨c, hall c (Or.inl hc)⟩

end Reducible

end PricedGrammars.DerivationLaw
