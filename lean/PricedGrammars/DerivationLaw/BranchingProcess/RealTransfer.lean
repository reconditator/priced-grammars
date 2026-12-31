/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import PricedGrammars.ChargedOperator.Moments
public import PricedGrammars.DerivationLaw.BranchingProcess.Census

/-!
# The mean matrix over the reals

`PricedGrammars.DerivationLaw.BranchingProcess.Census` works in `ℝ≥0∞`, where expectations
need no
summability hypothesis. The linear algebra of `Skeleton` — Neumann series, spectral
radius — is stated over `ℝ`; this file relates the two scales for an arbitrary offspring law:
both mean matrices are images of one `ℝ≥0` matrix, and a nonnegative normalized real row is an
offspring law whose real mean matrix is the assignment matrix of that row.

## Main definitions

* `prodProb` — the offspring probabilities as reals.
* `lawMeanMatrixNN` — the mean matrix over `ℝ≥0`, the common refinement.
* `ofAssignment` — the offspring law built from a nonnegative, per-rule
  normalized real assignment.

## Main results

* `lawMeanMatrix_eq_map`, `meanMatrix_eq_map` — the `ℝ≥0∞` and `ℝ` mean matrices are images
  of `lawMeanMatrixNN`.
* `prodProb_ofAssignment`, `meanMatrix_ofAssignment` — the real-valued offspring
  probabilities of `ofAssignment P` are `P` itself, and so is its mean matrix.

## Modeling decisions

* `ofAssignment` turns any nonnegative real row normalized at every rule into an
  offspring law. It is a constructor: it takes its row as input and does not itself
  compute it from a charge and a share vector. The law of a priced grammar is the instance at
  its pricing output `P(p∣R) = m_p·Γ̄(R)/(n_R·γ_{Γ̄}(p))`, `m` the share vector.
* The `ℝ≥0` matrix `lawMeanMatrixNN` is the common refinement of the two scales; both
  coercions are ring homomorphisms, so matrix powers commute with them.

## Scope

* Only the mean matrix is related across the scales here; no expectation of a census is
  transferred. Second moments over the reals are in
  `PricedGrammars.DerivationLaw.Moments.VarianceReal`, and the moments of the random
  complete
  derivation in `PricedGrammars.DerivationLaw.BranchingProcess.DerivationMoment`.

## Implementation notes

The transfer has no side conditions because it factors through `ℝ≥0`: both
`ENNReal.ofNNRealHom : ℝ≥0 →+* ℝ≥0∞` and `NNReal.toRealHom : ℝ≥0 →+* ℝ` are ring
homomorphisms, so `RingHom.mapMatrix` and `map_pow` carry matrix powers across.

## Tags

branching process, first moment, mean matrix, extended nonnegative reals
-/

@[expose] public section

open scoped ENNReal NNReal
open PricedGrammars

namespace PricedGrammars.DerivationLaw

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- The offspring probabilities as real numbers. -/
noncomputable def prodProb (L : ProperLaw G) (R : V) (p : G.Production R) : ℝ :=
  (L.productionLaw R p).toReal

omit [DecidableEq V] in
/-- The offspring probabilities are nonnegative. -/
lemma prodProb_nonneg (L : ProperLaw G) (R : V) (p : G.Production R) :
    0 ≤ prodProb L R p := by
  rw [prodProb]
  exact ENNReal.toReal_nonneg

/-- The mean matrix over `ℝ≥0`: the common refinement of the `ℝ≥0∞` matrix the
expectation produces and the `ℝ` matrix of the real linear algebra. -/
noncomputable def lawMeanMatrixNN (L : ProperLaw G) : Matrix V V ℝ≥0 :=
  Matrix.of fun R S =>
    ∑ p : G.Production R, (L.productionLaw R p).toNNReal * (G.mult R p S : ℝ≥0)

omit [DecidableEq V] in
/-- The `ℝ≥0`-valued mean matrix coerces to the `ℝ≥0∞`-valued one. -/
lemma coe_lawMeanMatrixNN_apply (L : ProperLaw G) (R S : V) :
    ((lawMeanMatrixNN L R S : ℝ≥0) : ℝ≥0∞) = lawMeanMatrix L R S := by
  simp only [lawMeanMatrixNN, lawMeanMatrix, Matrix.of_apply]
  push_cast
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]

omit [DecidableEq V] in
/-- The `ℝ≥0`-valued mean matrix coerces to the skeleton's real mean matrix
`meanMatrix (prodProb L)`. -/
lemma toReal_lawMeanMatrixNN_apply (L : ProperLaw G) (R S : V) :
    ((lawMeanMatrixNN L R S : ℝ≥0) : ℝ) = G.meanMatrix (prodProb L) R S := by
  simp only [lawMeanMatrixNN, Matrix.of_apply, Skeleton.meanMatrix_apply, prodProb]
  push_cast
  rfl

/-- The `ℝ≥0∞` mean matrix is the image of the `ℝ≥0` one. -/
lemma lawMeanMatrix_eq_map (L : ProperLaw G) :
    lawMeanMatrix L = ENNReal.ofNNRealHom.mapMatrix (lawMeanMatrixNN L) := by
  ext R S
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
  exact (coe_lawMeanMatrixNN_apply L R S).symm

/-- The real mean matrix is the image of the `ℝ≥0` one. -/
lemma meanMatrix_eq_map (L : ProperLaw G) :
    G.meanMatrix (prodProb L) = NNReal.toRealHom.mapMatrix (lawMeanMatrixNN L) := by
  ext R S
  simpa using (toReal_lawMeanMatrixNN_apply L R S).symm

/-! ### Building an offspring law from a real assignment

Any nonnegative, normalized real assignment of probabilities to productions is an
`ProperLaw`. The law of a priced grammar is the instance at its pricing output
`P(p∣R) = m_p·Γ̄(R)/(n_R·γ_{Γ̄}(p))`, `m` the share vector. -/

omit [DecidableEq V] in
/-- The offspring law of a nonnegative, normalized real assignment. -/
noncomputable def ofAssignment (P : ∀ R : V, G.Production R → ℝ)
    (hP : ∀ R p, 0 ≤ P R p)
    (hnorm : ∀ (R : V), ∑ p : G.Production R, P R p = 1) :
    ProperLaw G where
  productionLaw R :=
    PMF.ofFintype (fun p : G.Production R => ENNReal.ofReal (P R p)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ => hP R p), hnorm R,
        ENNReal.ofReal_one])

omit [DecidableEq V] in
/-- The offspring law built from a real assignment assigns each production the probability
`ENNReal.ofReal (P R p)`. -/
lemma productionLaw_ofAssignment {P : ∀ R : V, G.Production R → ℝ} {hP hnorm} {R : V}
    (p : G.Production R) :
    (ofAssignment P hP hnorm).productionLaw R p = ENNReal.ofReal (P R p) := rfl

omit [DecidableEq V] in
/-- The real-valued offspring probabilities of `ofAssignment P` are `P` itself. -/
lemma prodProb_ofAssignment {P : ∀ R : V, G.Production R → ℝ} {hP hnorm} (R : V)
    (p : G.Production R) : prodProb (ofAssignment P hP hnorm) R p = P R p := by
  rw [prodProb, productionLaw_ofAssignment p,
    ENNReal.toReal_ofReal (hP R p)]

omit [DecidableEq V] in
/-- The mean matrix of `ofAssignment P` is the assignment's own mean matrix. -/
lemma meanMatrix_ofAssignment {P : ∀ R : V, G.Production R → ℝ} {hP hnorm} :
    G.meanMatrix (prodProb (ofAssignment P hP hnorm)) = G.meanMatrix P := by
  ext R S
  rw [Skeleton.meanMatrix_apply, Skeleton.meanMatrix_apply]
  exact Finset.sum_congr rfl fun p _ => by rw [prodProb_ofAssignment R p]

end PricedGrammars.DerivationLaw
