/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import PricedGrammars.DerivationLaw.BranchingProcess.RealTransfer
import PricedGrammars.Classical.NonnegMatrix.AffineNeumann
import PricedGrammars.DerivationLaw.Moments.ChargeCensus
import PricedGrammars.DerivationLaw.Moments.VarianceReal

/-!
# Subcriticality and the expected size of a derivation

An *assignment* `Q` is *proper* when it is nonnegative and its probabilities sum
to one at every live rule. Running the grammar from a rule `R` and drawing each
expansion from `Q` grows a random derivation; its *size* is the number of
expansions it performs, and the *expected size* is the number

`∑_k (M_Q^k · 1_live)(R)` in `ℝ≥0∞`,

where `M_Q(R,S)` is the expected number of `S`-children of one `R`-expansion and
`1_live` is the indicator of the rules that have productions. The `k`-th term is
the expected number of expansions the derivation performs at depth `k`, so
the sum is the expected total over all generations, with the value `⊤` recording
an infinite expectation.

This file proves the equivalence

`ρ(M_Q) < 1` ⟺ the expected size is finite at every rule.

The forward direction is the census of the charge that pays one unit per
expansion; the converse runs the equivalence's right-hand side back through the
affine system `Γ̄ = 1_live + M_Q·Γ̄` that the expected size solves.

Standing assumptions: the rules form a finite type, nonempty where a spectral radius is named, and
`Q` is proper. No productivity, no strict positivity, no fixed point, and no hypothesis on the
traversal surcharges.

## Main results

* `DerivationLaw.spectralRadius_lt_one_iff_tsum_ne_top` — **the
  equivalence**: a proper assignment is spectrally subcritical exactly when the
  expected size of the derivation is finite at every rule.
* `DerivationLaw.toReal_tsum_affine` — a finite expected size solves the
  affine system `Γ̄ = 1_live + M_Q·Γ̄` over `ℝ`.
* `DerivationLaw.tsum_pow_mulVec_eq_add` — the one-step shift
  `a = y + M·a` of a Neumann series in `ℝ≥0∞`, with no hypothesis.

## Modeling decisions

* **The expected size is counted by generations, not against the law of
  derivations.** The derivations from a rule carry a probability measure only
  once termination is certain, so an expectation against that measure cannot be
  one side of an equivalence whose other side is what produces it. Counting by
  generations is defined for every proper assignment, and wherever the measure
  does exist the two agree (`DerivationLaw.expect_derivSize`). Summing the
  size over the *finite* derivations alone would be a different and weaker
  reading: it discards the infinite derivations instead of charging them, and is
  finite for assignments that are not subcritical.
* **Size counts expansions.** A node of a derivation is an expansion of a rule
  by a production, so the size is the number of nodes.
* **Almost-sure finiteness is total mass one.** Termination with probability
  one is recorded as `mass = 1`: the complete — hence finite — derivations from
  each rule carry all of the probability.
* **No surcharge.** The equivalence and the affine system mention no traversal surcharge and carry
  no hypothesis on it.

## Scope

* The equivalence is stated on the generation series. No equivalence against the law of derivations
  is stated; the expectation reading of the forward direction is already available at subcriticality
  (`DerivationLaw.expect_derivSize`, `DerivationLaw.expect_derivLength_eq_ofReal_expectedCharge`).
* Nonemptiness of the rule type is load-bearing for the converse only, where a
  spectral radius is produced from a supersolution.
* Nothing here identifies the operational subcriticality condition — the
  generation counts tend to zero — with `ρ(M_Q) < 1`. The converse consumes
  finiteness of the expected size, which the operational condition on its own
  does not give, so that asymmetry is untouched.
* Only the first moment is treated. Higher moments, concentration, and the
  behaviour of the size conditioned on termination are not addressed.

## Tags

skeleton, proper assignment, expected size, subcritical, spectral radius,
Neumann series, coherence, almost-sure termination
-/

@[expose] public section

open scoped ENNReal Matrix

namespace PricedGrammars

namespace DerivationLaw

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}
variable {Q : ∀ R, G.Production R → ℝ}

/-- The Neumann series of a nonnegative matrix acting on a vector satisfies the
one-step shift `a = y + M·a`. In `ℝ≥0∞` there is nothing to assume: both sides
are defined and the rearrangement is unconditional. -/
theorem tsum_pow_mulVec_eq_add (M : Matrix V V ℝ≥0∞) (y : V → ℝ≥0∞) (R : V) :
    ∑' k, ((M ^ k) *ᵥ y) R = y R + ∑ S : V, M R S * ∑' k, ((M ^ k) *ᵥ y) S := by
  rw [tsum_eq_zero_add' ENNReal.summable, pow_zero, Matrix.one_mulVec]
  congr 1
  have hstep : ∀ k, ((M ^ (k + 1)) *ᵥ y) R = ∑ S : V, M R S * ((M ^ k) *ᵥ y) S := by
    intro k
    rw [pow_succ' M k, ← Matrix.mulVec_mulVec, Matrix.mulVec_apply_eq_sum]
  simp only [hstep]
  rw [tsum_finsetSum]
  exact Finset.sum_congr rfl fun S _ => ENNReal.tsum_mul_left

/-- **A finite expected size solves the affine system.** Over `ℝ`, the expected size of the
derivation grown by a proper assignment, finite at every rule, satisfies `Γ̄ = 1_live + M_Q·Γ̄`: one
unit for the expansion at the root, plus the expected sizes of the derivations grown from its
children. -/
theorem toReal_tsum_affine (hQ0 : ∀ R (p : G.Production R), 0 ≤ Q R p)
    (hQnorm : ∀ R : V, ∑ p : G.Production R, Q R p = 1)
    (hfin : ∀ R : V, (∑' k,
      ((lawMeanMatrix (ofAssignment Q hQ0 hQnorm) ^ k) *ᵥ fun _ => (1 : ℝ≥0∞)) R) ≠ ⊤)
    (R : V) :
    (∑' k, ((lawMeanMatrix (ofAssignment Q hQ0 hQnorm) ^ k) *ᵥ fun _ => (1 : ℝ≥0∞)) R).toReal
      = 1 + (G.meanMatrix Q *ᵥ fun S => (∑' k,
            ((lawMeanMatrix (ofAssignment Q hQ0 hQnorm) ^ k) *ᵥ fun _ => (1 : ℝ≥0∞)) S).toReal) R
                := by
  have hmne : ∀ S T : V, lawMeanMatrix (ofAssignment Q hQ0 hQnorm) S T ≠ ⊤ := fun S T => by
    rw [← coe_lawMeanMatrixNN_apply]
    exact ENNReal.coe_ne_top
  have hterm : ∀ S : V, lawMeanMatrix (ofAssignment Q hQ0 hQnorm) R S
      * (∑' k, ((lawMeanMatrix (ofAssignment Q hQ0 hQnorm) ^ k) *ᵥ fun _ => (1 : ℝ≥0∞)) S) ≠ ⊤ :=
    fun S => ENNReal.mul_ne_top (hmne R S) (hfin S)
  have hsum : (∑ S : V, lawMeanMatrix (ofAssignment Q hQ0 hQnorm) R S
      * ∑' k, ((lawMeanMatrix (ofAssignment Q hQ0 hQnorm) ^ k) *ᵥ fun _ => (1 : ℝ≥0∞)) S) ≠ ⊤ :=
    (ENNReal.sum_lt_top.mpr fun S _ => lt_top_iff_ne_top.mpr (hterm S)).ne
  rw [tsum_pow_mulVec_eq_add, ENNReal.toReal_add ENNReal.one_ne_top hsum, ENNReal.toReal_one,
    ENNReal.toReal_sum fun S _ => hterm S, Matrix.mulVec_apply_eq_sum]
  exact congrArg _ (Finset.sum_congr rfl fun S _ => by
    rw [ENNReal.toReal_mul, toReal_lawMeanMatrix, meanMatrix_ofAssignment])

/-- **Subcritical exactly when the expected size is finite.** A proper
assignment has mean matrix of spectral radius below one precisely when the
expected size of the derivation it grows is finite at every rule. -/
theorem spectralRadius_lt_one_iff_tsum_ne_top [Nonempty V]
    (hQ0 : ∀ R (p : G.Production R), 0 ≤ Q R p)
    (hQnorm : ∀ R : V, ∑ p : G.Production R, Q R p = 1) :
    spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) < 1
      ↔ ∀ R : V, (∑' k,
          ((lawMeanMatrix (ofAssignment Q hQ0 hQnorm) ^ k) *ᵥ fun _ => (1 : ℝ≥0∞)) R) ≠ ⊤ := by
  constructor
  · intro hρ R
    rw [← expect_derivSize (ofAssignment Q hQ0 hQnorm)
        (isSubcritical_ofAssignment hQ0 hQnorm hρ) R,
      expect_derivLength_eq_ofReal_expectedCharge hQ0 hQnorm hρ]
    exact ENNReal.ofReal_ne_top
  · intro hfin
    refine Matrix.spectralRadius_lt_one_of_affine_le (d := fun _ => (1 : ℝ))
      (W := fun S => (∑' k,
        ((lawMeanMatrix (ofAssignment Q hQ0 hQnorm) ^ k) *ᵥ fun _ => (1 : ℝ≥0∞)) S).toReal)
      (G.meanMatrix_nonneg hQ0) (fun _ => zero_le_one) ?_ ?_
      (fun _ => ENNReal.toReal_nonneg) ?_
    · intro S
      exact Or.inr le_rfl
    · intro S hS
      exact absurd hS one_ne_zero
    · intro S
      rw [Pi.add_apply]
      exact le_of_eq (toReal_tsum_affine hQ0 hQnorm hfin S).symm

end DerivationLaw

end PricedGrammars
