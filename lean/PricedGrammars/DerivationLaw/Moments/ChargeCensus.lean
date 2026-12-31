/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.ProductionCharge
public import PricedGrammars.DerivationLaw.BranchingProcess.DerivationMoment
public import PricedGrammars.DerivationLaw.BranchingProcess.RealTransfer
public import PricedGrammars.DerivationLaw.Moments.ChargedDerivationReward
public import PricedGrammars.Pricing.PricingOutput
import PricedGrammars.ChargedOperator.ChargedSubcritical
import PricedGrammars.ChargedOperator.SubcriticalCertificate
import PricedGrammars.Classical.NonnegMatrix.AffineCertificate
import PricedGrammars.Classical.NonnegMatrix.NeumannInverse
import PricedGrammars.Classical.NonnegMatrix.SpectralRadius
import PricedGrammars.DerivationLaw.BranchingProcess.NeumannVisits

/-!
# The census of a nonnegative function in place of the charge, at any subcritical assignment

A nonnegative function `γ` in place of the charge assigns a real value to every
production; an *assignment* `Q` assigns a probability to every production,
so that each rule's row sums to one. Running the grammar from a rule `R` and
drawing each expansion from `Q` produces a random derivation, and `γ` accumulates
over its nodes. This file computes the expectation of that accumulated charge.

The one standing hypothesis on the assignment is spectral: the mean matrix
`M_Q(R,S) = Σ_p Q(p∣R)·c_p(S)` has spectral radius below one. Nothing else is
assumed — `γ` may vanish on productions, the assignment may vanish on
productions, no solved charge is given and no fixed
point of any operator is in play. The charge-general readings elsewhere in the
library all sit at a fixed point or at a strictly positive coherent pair;
this file drops both and keeps only subcriticality.

Write `d_Q(R) = Σ_p Q(p∣R)·γ_p` for the expected charge of one expansion at `R`
(`Skeleton.chargePerNode`). The results below say, together, that the
expected charge of the random derivation from `R` is finite and is
the `R`-coordinate of

    `Σ_{k ≥ 0} M_Q^k·d_Q`,

the unique solution of `y = d_Q + M_Q·y`, that `I − M_Q` is a unit, and that the expected
*size* of the derivation is the instance at the unit charge.

The expected charge as a real vector is `Skeleton.expectedCharge`, the
Neumann solve of `M_Q` against `d_Q`; this file reads it at an arbitrary subcritical assignment.

## Main results

* `DerivationLaw.isSubcritical_ofAssignment` — a spectrally subcritical
  assignment generates a derivation process that terminates almost surely, so
  the law of complete derivations is a probability measure.
* `DerivationLaw.expect_derivTotalCharge_ofAssignment` — **the census**:
  the expected charge of the random complete derivation from `R` is
  `expectedCharge γ Q R`.
* `Skeleton.hasSum_expectedCharge` — it is the sum of the per-depth
  contributions `(M_Q^k·d_Q)(R)`.
* `Skeleton.expectedCharge_affine`, `Skeleton.eq_expectedCharge_of_affine` —
  it solves `y = d_Q + M_Q·y`, and it is the only solution; no sign condition is
  needed to determine the solution.
* `Skeleton.isUnit_one_sub_meanMatrix` — `I − M_Q` is invertible.
* `Skeleton.summable_meanMatrix_transpose_pow_entry` — the powers of the
  transposed mean matrix are entrywise summable.
* `DerivationLaw.expect_derivLength_eq_ofReal_expectedCharge` — the expected
  size of the derivation is the census at the unit charge, whose source vector
  is the all-ones vector (`Skeleton.chargePerNode_one`).

## Modeling decisions

* **The accumulated charge is summed over nodes, not over productions.** A node of a
  derivation is an expansion of a rule by a production, and it pays the value
  of `γ` at that production. That is
  `DerivationLaw.derivTotalStat` at the reward `DerivationLaw.chargeStat γ`.
* **Finiteness is read off the identity.** Expectations here are taken in
  `ℝ≥0∞`, where they always exist; a subcritical law on its own leaves open
  whether the value is `⊤`. The spectral hypothesis is what excludes it: the
  census states the expectation as `ENNReal.ofReal` of a real number, hence
  finite; no separate `≠ ⊤` lemma is stated.
* **The spectral hypothesis is spent three times**, through three independent
  gates: almost-sure termination of the derivation process, convergence of the
  real Neumann series (which is also what makes `I − M_Q` a unit), and
  uniqueness of the solution of the affine system. Stating everything at
  `ρ(M_Q) < 1` keeps all three available from the single hypothesis that the
  library's certificates actually produce.
* **The Neumann solve is the definition.** The expected charge is
  *defined* as the coordinatewise sum of the per-depth contributions, and is then
  characterised as the unique solution of the affine system. Defining it by the
  inverse of `I − M_Q` would require invertibility before there is a vector to speak
  of; invertibility is proved separately (`isUnit_one_sub_meanMatrix`).

## Scope

* The function `γ` in place of the charge is nonnegative and real-valued.
  Nonnegativity is load-bearing for the probabilistic statements only — it is what
  makes the `ℝ≥0∞` reward the image of `γ` rather than a truncation of it. The
  purely algebraic statements (`expectedCharge_affine`,
  `eq_expectedCharge_of_affine`, `isUnit_one_sub_meanMatrix`,
  `hasSum_expectedCharge`) are proved with no sign condition on either `γ` or
  the assignment, and are stated that way.
* Subcriticality is assumed, not derived. Nothing here says which assignments
  satisfy `ρ(M_Q) < 1`; that is the business of the certificates elsewhere in
  the library, and for a critical or supercritical assignment nothing is
  stated here.
* The identity `expectedCharge = (I − M_Q)^{-1}·d_Q` is not stated here; the unit
  property of `I − M_Q` and the affine characterisation are.
* Only the first moment is computed. Higher moments of the accumulated charge,
  and concentration, are not addressed here.
* The assignment is a proper one: every rule's row sums to one. A
  substochastic assignment — killing with the defect — is a different object and
  is not treated here.

## Tags

skeleton, charge, census, Neumann series, subcritical assignment,
expected charge, resolvent
-/

@[expose] public section

open scoped BigOperators Topology ENNReal NNReal

open Matrix Filter

namespace PricedGrammars

/-! ### The expected charge as a vector, and its algebra

Everything in this section is sign-free: the charge and the assignment are
arbitrary real families, and the only hypothesis is the spectral one. -/

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
variable {γ Q : ∀ R, G.Production R → ℝ}

/-- A nonnegative function in place of the charge, under a nonnegative assignment,
accumulates a nonnegative expectation. -/
lemma expectedCharge_nonneg (hγ : ∀ R (p : G.Production R), 0 ≤ γ R p)
    (hQ0 : ∀ R (p : G.Production R), 0 ≤ Q R p) (R : V) : 0 ≤ G.expectedCharge γ Q R :=
  Matrix.neumannSolve_nonneg (G.meanMatrix_nonneg hQ0)
    (fun S => chargePerNode_nonneg hγ hQ0 S) R

/-- **The depth decomposition.** The expected charge is the sum over depths `k` of the expected
charge collected at depth `k`, `(M_Q^k·d_Q)(R)`. Here `Q` is subcritical. -/
theorem hasSum_expectedCharge
    (hρ : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) < 1) (R : V) :
    HasSum (fun k => ((G.meanMatrix Q ^ k) *ᵥ G.chargePerNode γ Q) R)
      (G.expectedCharge γ Q R) :=
  Matrix.hasSum_neumannSolve hρ (G.chargePerNode γ Q) R

/-- **The census system.** The expected charge pays the charge of the first expansion and then the
expected charge of each reference. Here `Q` is subcritical. -/
theorem expectedCharge_affine
    (hρ : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) < 1) :
    G.expectedCharge γ Q
      = G.chargePerNode γ Q + G.meanMatrix Q *ᵥ G.expectedCharge γ Q :=
  Matrix.neumannSolve_affine hρ (G.chargePerNode γ Q)

/-- **The census system has at most one solution.** Any vector satisfying it is the expected charge
— no sign condition needed. Here `Q` is subcritical. -/
theorem eq_expectedCharge_of_affine
    (hρ : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) < 1) {y : V → ℝ}
    (hy : y = G.chargePerNode γ Q + G.meanMatrix Q *ᵥ y) :
    y = G.expectedCharge γ Q :=
  Matrix.eq_neumannSolve_of_spectralRadius_lt_one hρ hy

/-- **`I − M_Q` is invertible** for a spectrally subcritical assignment. -/
theorem isUnit_one_sub_meanMatrix
    (hρ : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) < 1) :
    IsUnit (1 - G.meanMatrix Q) :=
  Matrix.isUnit_one_sub_of_summable_pow_entry
    (Matrix.summable_pow_apply_of_spectralRadius_lt_one hρ)

end Skeleton

/-! ### The transposed census system -/

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}
  {Q : ∀ R : V, G.Production R → ℝ}

/-- Under spectral subcriticality the powers of the transposed mean matrix are entrywise summable,
the form the transposed system consumes. -/
theorem summable_meanMatrix_transpose_pow_entry
    (hrho : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) < 1) (i j : V) :
    Summable fun k => (((G.meanMatrix Q)ᵀ) ^ k) i j :=
  Matrix.summable_transpose_pow_entry
    (Matrix.summable_pow_apply_of_spectralRadius_lt_one hrho) i j

end Skeleton

/-! ### The derivation process of an assignment, and what it expects -/

namespace DerivationLaw

open PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}
variable {γ Q : ∀ R, G.Production R → ℝ}

/-- **A spectrally subcritical assignment terminates almost surely.** Its law of derivations is a
probability measure on complete derivations. Here the assignment is nonnegative with rows summing to
one. -/
theorem isSubcritical_ofAssignment (hQ0 : ∀ R (p : G.Production R), 0 ≤ Q R p)
    (hQnorm : ∀ R : V, ∑ p : G.Production R, Q R p = 1)
    (hρ : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) < 1) :
    IsSubcritical (ofAssignment Q hQ0 hQnorm) := by
  refine SubcriticalCertificate.isSubcritical_of_spectralRadius_lt_one _ ?_
  rw [meanMatrix_ofAssignment]
  exact hρ

/-- **The census.** Under a spectrally subcritical assignment, the expected
charge of the random complete derivation from `R` — the charge
summed over its nodes — is the real number `expectedCharge γ Q R`:

`𝔼[ Σ_{nodes ν} γ_{p(ν)} ] = Γ̄^γ_Q(R)`.

No solved charge and no fixed point enter; the assignment is arbitrary among those whose mean matrix
is spectrally subcritical. Here `γ` is nonnegative, and the assignment is nonnegative with rows
summing to one. -/
theorem expect_derivTotalCharge_ofAssignment (hγ : ∀ R (p : G.Production R), 0 ≤ γ R p)
    (hQ0 : ∀ R (p : G.Production R), 0 ≤ Q R p)
    (hQnorm : ∀ R : V, ∑ p : G.Production R, Q R p = 1)
    (hρ : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) < 1) (R : V) :
    PMF.expect (derivPMF (ofAssignment Q hQ0 hQnorm)
        (isSubcritical_ofAssignment hQ0 hQnorm hρ) R)
      (fun w => derivTotalStat (chargeStat γ) w)
      = ENNReal.ofReal (G.expectedCharge γ Q R) := by
  rw [expect_derivTotalStat, tsum_congr fun k => by
    rw [funext fun S => statRowMean_ofAssignment hγ hQ0 hQnorm S]]
  refine tsum_mulVec_ofReal _ (fun S => chargePerNode_nonneg hγ hQ0 S) ?_
  rw [meanMatrix_ofAssignment]
  exact G.hasSum_expectedCharge hρ R

/-- **The expected size is the census at the unit charge.** The expected number of expansions in the
random complete derivation from `R` is the census of the charge that pays one unit per production.
Here the rows `Q` are nonnegative and sum to one, and `Q` is subcritical. -/
theorem expect_derivLength_eq_ofReal_expectedCharge (hQ0 : ∀ R (p : G.Production R), 0 ≤ Q R p)
    (hQnorm : ∀ R : V, ∑ p : G.Production R, Q R p = 1)
    (hρ : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) < 1) (R : V) :
    PMF.expect (derivPMF (ofAssignment Q hQ0 hQnorm)
        (isSubcritical_ofAssignment hQ0 hQnorm hρ) R) (fun w => derivSize G w)
      = ENNReal.ofReal (G.expectedCharge (fun _ _ => (1 : ℝ)) Q R) := by
  rw [expect_derivSize]
  have h1 : (fun _ => (1 : ℝ≥0∞)) = fun S : V => ENNReal.ofReal ((fun _ => (1 : ℝ)) S) := by
    simp
  rw [h1]
  refine tsum_mulVec_ofReal _ (fun _ => zero_le_one) ?_
  rw [meanMatrix_ofAssignment]
  have h := G.hasSum_expectedCharge (γ := fun _ _ => (1 : ℝ)) hρ R
  rwa [G.chargePerNode_one hQnorm] at h

end DerivationLaw

end PricedGrammars
