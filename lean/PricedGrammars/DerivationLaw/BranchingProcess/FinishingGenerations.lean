/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
import PricedGrammars.ChargedOperator.SubcriticalCertificate
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingCriterion
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingProbability

/-!
# The rows law of a law that finishes, and its mean-matrix powers

For proper rows `Q` on a skeleton, the rows law `G.rowsLaw Q hQ` is the offspring law whose
production weights are the entries of `Q`; a complete derivation from `R` carries the product of
`Q` over its internal nodes, and `DerivationLaw.mass (G.rowsLaw Q hQ) R` is the total of these
weights, the probability that a derivation from `R` finishes. This file reads two facts about that
law in the coordinates of `M_Q = G.meanMatrix Q`.

## Main results

* `Skeleton.mass_rowsLaw_eq_one_of_realRadius_le_one` — on a productive skeleton, at
  proper strictly positive rows `Q` with `ρ(M_Q) ≤ 1` (safe or critical), the rows law has total
  mass one at every rule: every derivation finishes with probability one.
* `Skeleton.lawMeanMatrix_rowsLaw_pow_apply` — at any proper rows `Q`, the powers of the
  `ℝ≥0∞` mean matrix of the rows law are entrywise `ENNReal.ofReal` of the powers of `M_Q`.

## Modeling decisions

* **The law on finite derivations is the rows law.** The masses are summed in `ℝ≥0∞` over the
  complete derivations only; `DerivationLaw.mass` reads the total weight of these, so the first
  result is a statement about finite derivations and holds at the critical radius `ρ(M_Q) = 1`,
  where no subcriticality is available.
* **The radius is the real spectral radius** `Matrix.realRadius` of `M_Q`, as in
  `Skeleton.forall_extinctionVector_eq_one_iff`, through which the first result is read: the
  extinction vector is the real reading of the mass (`Skeleton.extinctionVector_eq_toReal_mass`).
* **Two coordinate systems for one mean matrix.** `DerivationLaw.lawMeanMatrix` of the rows law
  lives in `ℝ≥0∞` and `M_Q` in `ℝ`; the second result identifies their powers, so a census
  identity proved in `ℝ≥0∞` can be read on `M_Q`.
* **The rows are an input.** Nothing here forms or edits a row: `Q` is any proper row assignment
  and the theorems measure the law it defines.

## Scope

* The mass-one result assumes productivity, strict positivity of `Q` and
  `ρ(M_Q) ≤ 1`, the hypotheses of `Skeleton.forall_extinctionVector_eq_one_iff`; it says nothing
  at a supercritical law, where some rule finishes with probability below one.
* The power identity needs only properness of `Q`; it is an identity of matrices and makes no
  claim about finishing.
-/

@[expose] public section

open scoped BigOperators ENNReal Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **Every derivation finishes at radius at most one.** On a productive skeleton, at proper
strictly positive rows `Q` with `ρ(M_Q) ≤ 1`, `M_Q` the mean matrix, the rows law has total mass one
at every rule. -/
theorem mass_rowsLaw_eq_one_of_realRadius_le_one (hG : G.Productive)
    {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q)
    (hρ : (G.meanMatrix Q).realRadius ≤ 1) (R : V) :
    DerivationLaw.mass (G.rowsLaw Q hQ) R = 1 := by
  have h1 := ((forall_extinctionVector_eq_one_iff hG hQ hQpos).2 hρ) R
  rwa [extinctionVector_eq_toReal_mass hQ, ENNReal.toReal_eq_one_iff] at h1

/-- **The mean-matrix powers of the rows law are those of `M_Q`.** At proper rows `Q`, the `ℝ≥0∞`
mean matrix of the rows law has `k`-th power entrywise `ENNReal.ofReal` of `M_Q ^ k`, `M_Q` the mean
matrix of `Q`. -/
theorem lawMeanMatrix_rowsLaw_pow_apply {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (k : ℕ)
    (R S : V) :
    (DerivationLaw.lawMeanMatrix (G.rowsLaw Q hQ) ^ k) R S =
      ENNReal.ofReal ((G.meanMatrix Q ^ k) R S) := by
  rw [SubcriticalCertificate.lawMeanMatrix_pow_apply, ← meanMatrix_prodProb_rowsLaw hQ,
    SubcriticalCertificate.meanMatrix_pow_apply, ENNReal.ofReal_coe_nnreal]

end Skeleton

end PricedGrammars
