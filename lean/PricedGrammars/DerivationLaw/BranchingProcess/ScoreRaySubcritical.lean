/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import PricedGrammars.DerivationLaw.BranchingProcess.RealTransfer
public import PricedGrammars.DerivationLaw.BranchingProcess.ResidualRefit
public import PricedGrammars.DerivationLaw.Moments.ScoreTransform
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.ChargedOperator.SubcriticalCertificate
import PricedGrammars.Classical.NonnegMatrix.Subinvariance
import PricedGrammars.DerivationLaw.BranchingProcess.NeumannVisits
import PricedGrammars.DerivationLaw.BranchingProcess.TiltSupersolution

/-!
# The score-tilt ray: its joint transform, and the law of an assignment

The score-tilt ray is the family of exponential tilts of a base derivation law by
`e^{θ·score(τ)}`: a change of measure computed from the base offspring rows, studied here as
mathematics, not as a pricing of the grammar. This file sets up the objects the ray is read
through — the joint transform `Ξ(θ, v) = 𝔼_R[e^{θ·score(τ) + v·|τ|}]` and the total absolute
score — and proves that a nonnegative, row-normalized assignment of spectral radius `< 1` induces a
subcritical tree law.

## Main definitions

* `ScoreRay.rayExp`, `ScoreRay.jointTransform`: the ray exponent and the joint transform `Ξ`.
* `ScoreRay.scoreTotal`: the total absolute score of a grammar.

## Main results

* `ScoreRay.prodProb_lawOf`, `ScoreRay.meanMatrix_prodProb_lawOf`,
  `ScoreRay.isSubcritical_lawOf` — the law of a nonnegative row-normalized assignment has that
  assignment as its offspring probabilities and mean matrix, and is subcritical when the
  assignment's spectral radius is `< 1`.
* `ScoreRay.abs_score_le_scoreTotal` — every production's absolute score is at most the total.

## Modeling decisions

* The base law is `ResidualLedger.lawOf G Pr`, the offspring law of a real assignment `Pr`;
  `prodProb_lawOf` shows its offspring probabilities are `Pr` itself when `Pr` is nonnegative and
  sums to one at every rule.
* `rayExp score (θ, v)` is the per-production exponent `θ·score_p + v`; the ray proper is the
  `v = 0` slice, and the size parameter `v` is an auxiliary direction.
* `jointTransform` is the score gauge `ScoreTransform.scoreMgf` at the factor `e^{θ·score_p + v}`,
  valued in `ℝ≥0∞`: it is `⊤` where the transform is infinite. Subcriticality is
  the spectral radius of the complexified mean matrix being `< 1`.
* Scores are arbitrary real functions on productions; `scoreTotal` (a sum of absolute values over
  all productions) bounds every production's score with no nonemptiness hypothesis.

## Scope

* The file proves no subcriticality of a tilted assignment: it defines the ray's objects and
  proves subcriticality only for the law of an assignment already of spectral radius `< 1`.
* Nothing here describes the set of `(θ, v)` at which the joint transform is finite.
* The tilt is a change of measure on the base rows, not a pricing; nothing here relates it to
  charges or share vectors.

## Tags

skeleton, score tilt, subcriticality, joint transform, spectral radius
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology

open Filter Matrix

namespace PricedGrammars

namespace ScoreRay

open PricedGrammars PricedGrammars.Skeleton
open PricedGrammars.DerivationLaw
open PricedGrammars.ScoreTransform

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### The joint transform -/

/-- **The exponent vector of the joint transform**: the per-production exponent
`θ·score_p + v`, whose accumulated factor over a derivation is
`e^{θ·score(τ) + v·|τ|}`. -/
def rayExp (score : ∀ T : V, G.Production T → ℝ) (q : ℝ × ℝ) :
    (Σ T : V, G.Production T) → ℝ :=
  fun e => q.1 * score e.1 e.2 + q.2

/-- **The joint transform** `Ξ(θ, v) = 𝔼_R[e^{θ·score(τ) + v·|τ|}]`, as the
score gauge at the per-production factor `e^{θ·score_p + v}`. -/
noncomputable def jointTransform (L : ProperLaw G)
    (score : ∀ T : V, G.Production T → ℝ) (q : ℝ × ℝ) (R : V) : ℝ≥0∞ :=
  scoreMgf L (fun T p => ENNReal.ofReal (Real.exp (rayExp score q ⟨T, p⟩))) R

/-! ### The total absolute score -/

/-- **The total absolute score of the grammar.** A *sum* over all productions, so
it exists with no nonemptiness hypothesis and dominates every single
production's absolute score. -/
noncomputable def scoreTotal (G : Skeleton V)
    (score : ∀ T : V, G.Production T → ℝ) : ℝ :=
  ∑ e : Σ T : V, G.Production T, |score e.1 e.2|

omit [DecidableEq V] in
/-- The total absolute score of a grammar is nonnegative. -/
theorem scoreTotal_nonneg (G : Skeleton V) (score : ∀ T : V, G.Production T → ℝ) :
    0 ≤ scoreTotal G score :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

omit [DecidableEq V] in
/-- Each single production's absolute score is at most the grammar's total absolute score. -/
theorem abs_score_le_scoreTotal (G : Skeleton V)
    (score : ∀ T : V, G.Production T → ℝ) (e : Σ T : V, G.Production T) :
    |score e.1 e.2| ≤ scoreTotal G score :=
  Finset.single_le_sum (f := fun e' : Σ T : V, G.Production T => |score e'.1 e'.2|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ e)

/-! ### The law of an assignment, and its subcriticality -/

omit [DecidableEq V] in
/-- The real offspring probabilities of `lawOf` of a nonnegative assignment whose rows sum to one
are the assignment itself. -/
theorem prodProb_lawOf {Pr : ∀ R : V, G.Production R → ℝ}
    (hP0 : ∀ (R : V) (p : G.Production R), 0 ≤ Pr R p)
    (hnorm : ∀ R : V, ∑ p : G.Production R, Pr R p = 1)
    {R : V} (p : G.Production R) : prodProb (ResidualLedger.lawOf G Pr) R p = Pr R p := by
  have hw : (ResidualLedger.lawOf G Pr).productionLaw R p = ENNReal.ofReal (Pr R p) :=
    TiltSupersolution.productionLaw_lawOf hP0 hnorm p
  rw [prodProb,
    show ((ResidualLedger.lawOf G Pr).productionLaw R) p = ENNReal.ofReal (Pr R p) from hw,
    ENNReal.toReal_ofReal (hP0 R p)]

omit [DecidableEq V] in
/-- The mean matrix of `lawOf` of a nonnegative assignment whose rows sum to one is the assignment's
own mean matrix. -/
theorem meanMatrix_prodProb_lawOf {Pr : ∀ R : V, G.Production R → ℝ}
    (hP0 : ∀ (R : V) (p : G.Production R), 0 ≤ Pr R p)
    (hnorm : ∀ R : V, ∑ p : G.Production R, Pr R p = 1) :
    G.meanMatrix (prodProb (ResidualLedger.lawOf G Pr)) = G.meanMatrix Pr := by
  ext R S
  exact Finset.sum_congr rfl fun p _ => by rw [prodProb_lawOf hP0 hnorm p]

/-- **A nonnegative assignment with rows summing to one and spectral radius below one induces a
subcritical tree law** (`lawOf`). -/
theorem isSubcritical_lawOf {Pr : ∀ R : V, G.Production R → ℝ}
    (hP0 : ∀ (R : V) (p : G.Production R), 0 ≤ Pr R p)
    (hnorm : ∀ R : V, ∑ p : G.Production R, Pr R p = 1)
    (hsubc : spectralRadius ℂ ((G.meanMatrix Pr).map Complex.ofReal) < 1) :
    IsSubcritical (ResidualLedger.lawOf G Pr) := by
  refine SubcriticalCertificate.isSubcritical_of_spectralRadius_lt_one _ ?_
  rw [meanMatrix_prodProb_lawOf hP0 hnorm]
  exact hsubc

/-- **A nonnegative assignment with rows summing to one whose tree law `lawOf` is subcritical has
spectral radius below one**: some power of the mean matrix takes the all-ones vector strictly below
itself. -/
theorem spectralRadius_lt_one_of_isSubcritical_lawOf {Pr : ∀ R : V, G.Production R → ℝ}
    (hP0 : ∀ (R : V) (p : G.Production R), 0 ≤ Pr R p)
    (hnorm : ∀ R : V, ∑ p : G.Production R, Pr R p = 1)
    (h : IsSubcritical (ResidualLedger.lawOf G Pr)) :
    spectralRadius ℂ ((G.meanMatrix Pr).map Complex.ofReal) < 1 := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [Subsingleton.elim ((G.meanMatrix Pr).map Complex.ofReal) 0, spectrum.spectralRadius_zero]
    exact zero_lt_one
  have hev : ∀ᶠ n in Filter.atTop, ∀ R,
      ((lawMeanMatrix (ResidualLedger.lawOf G Pr) ^ n) *ᵥ (fun _ => (1 : ℝ≥0∞))) R < 1 :=
    Filter.eventually_all.2 fun R => (h R).eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨n, hn, hn0⟩ := (hev.and (Filter.eventually_gt_atTop 0)).exists
  refine Matrix.spectralRadius_lt_one_of_pow_mulVec_lt (d := fun _ => 1) (K := n)
    (G.meanMatrix_nonneg hP0) (fun _ => one_pos) hn0 fun R => ?_
  have hR := hn R
  rw [lawMeanMatrix_eq_map] at hR
  have hcast := ofNNReal_pow_mulVec (lawMeanMatrixNN (ResidualLedger.lawOf G Pr))
    (fun _ => (1 : ℝ≥0)) R n
  rw [ENNReal.coe_one] at hcast
  rw [hcast] at hR
  rw [← meanMatrix_prodProb_lawOf hP0 hnorm, meanMatrix_eq_map]
  have hreal := toReal_pow_mulVec (lawMeanMatrixNN (ResidualLedger.lawOf G Pr))
    (fun _ => (1 : ℝ≥0)) R n
  rw [NNReal.coe_one] at hreal
  rw [hreal]
  exact_mod_cast hR

end ScoreRay

end PricedGrammars
