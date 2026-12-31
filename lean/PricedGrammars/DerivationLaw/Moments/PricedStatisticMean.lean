/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
public import PricedGrammars.Estimation.ShareTuning
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Classical.NonnegMatrix.NeumannInverse
import PricedGrammars.DerivationLaw.Moments.DerivationStatisticMean
import PricedGrammars.DerivationLaw.Moments.PricedAccumulatedCharge

/-!
# The solved charge of a priced grammar is the expected charge

At a priced grammar on a skeleton, the rows it outputs are subcritical, so the derivation from any
rule is finite almost surely and every signed statistic has a finite expectation. This file records
what the solved-charge vector `Γ̄` then is:

* the expectation of the charge accumulated along a random derivation;
* the share each production carries, `P(p|R)·Γ̄(p) = m_p·Γ̄(R)/n_R`;
* the pairing of the charge per node against the tree-law visitation from a start.

That `Γ̄` is the unique real solution of the affine system `x = d + M·x` (with `d` the charge
per node and `M` the mean matrix of the output) and the sum of the Neumann series
`Σ_k M^k·d` is proved in `PricedAccumulatedCharge`. The share identity is recorded also at the cut
triple of a cut pricing.

## Main results

* `Skeleton.PricedGrammar.integrable_pathStat`,
  `Skeleton.PricedGrammar.hasSum_pow_mulVec_pricedAvg` — every signed statistic
  has a finite expectation, and the Neumann series of its per-rule average converges to it.
* `Skeleton.PricedGrammar.statMean_charge_eq_solvedCharge_apply` — the expectation of
  the accumulated charge is the solved charge.
* `Skeleton.PricedGrammar.sum_meanTreeLawVisitation_mul_chargePerNode` — the charge
  per node paired with the tree-law visitation from a start is the solved charge there.
* `Skeleton.PricedGrammar.output_mul_prodSolvedCharge` — the share identity
  `P(p|R)·Γ̄(p) = m_p·Γ̄(R)/n_R` at every priced grammar.
* `Skeleton.CutPricing.output_mul_prodSolvedCharge` — the same share identity at the cut
  triple of a cut pricing.

## Modeling decisions

* **Pricing coordinates only.** Every object is a pricing-coordinate object of the priced
  grammar — charge, shares, solved charges, solved charges through the productions, mean matrix,
  charge per node, tree-law visitation — and the output rows are its pricing, never an edited
  probability.
* **Finiteness is integrability.** "The expectation is finite" is `Integrable` of the total of
  the statistic against the derivation measure, and "the Neumann series is the mean" is a
  `HasSum`, so no junk value of a Neumann solve is read.
* **No extra hypothesis.** Subcriticality of the output rows is the consequence of the pricing,
  and no reachability, positivity or nonemptiness assumption is added.

## Scope

Nothing here bounds the solved charge, measures a higher moment, a variance or an entropy, or
treats the re-chart of a cut pricing onto the ambient skeleton: the drawn arm records only the
share identity at the cut triple. Termination and the expectation clauses at the drawn rows are
the general subcritical-law lemmas applied to `CutPricing.isSubcriticalLaw_drawnRows`.

## Tags

priced grammar, expected charge, solved charge, Neumann series, statistic, cut pricing
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

namespace PricedGrammar

/-- **Every signed statistic has a finite expectation.** On a skeleton, the total of a real
production function along a derivation of a priced grammar is integrable. -/
theorem integrable_pathStat (P : G.PricedGrammar) (f : G.ProdFun)
    (R : V) :
    Integrable (fun τ : G.Derivation R => τ.pathStat f) (P.derivationMeasure R) :=
  G.integrable_pathStat_of_isSubcriticalLaw P.output_isProperLaw
    (P.isSubcriticalLaw_output) f R

/-- **The Neumann series of a statistic converges to its mean.** On a skeleton, `Σ_k M^k·f̄`
converges at every rule to the expectation of the total of the statistic, with `f̄(S)` the priced
average of `f` over the productions of `S`. -/
theorem hasSum_pow_mulVec_pricedAvg (P : G.PricedGrammar)
    (f : G.ProdFun) (R : V) :
    HasSum (fun k : ℕ => ((P.meanMat ^ k) *ᵥ fun S => G.pricedAvg P.output S (f S)) R)
      (P.statMean f R) :=
  G.hasSum_pow_mulVec_pricedAvg_of_isSubcriticalLaw P.output_isProperLaw
    (P.isSubcriticalLaw_output) f R

/-- **The solved charge is the expected charge.** The expectation of the charge accumulated along a
random derivation from `R` is the solved charge at `R`. -/
theorem statMean_charge_eq_solvedCharge_apply (P : G.PricedGrammar) (R : V) :
    P.statMean P.charge R = P.solvedCharge R := by
  rw [P.statMean_eq P.charge R,
    G.statMean_eq_meanVector_of_isSubcriticalLaw P.output_isProperLaw
      (P.isSubcriticalLaw_output) P.charge R]
  exact (congrFun (P.solvedCharge_eq_expectedCharge) R).symm

/-- **The charge per node, paired with the tree-law visitation, is the solved charge.** On a
skeleton, summing the charge per node against the tree-law visitation from a start `s` returns the
solved charge at `s`. -/
theorem sum_meanTreeLawVisitation_mul_chargePerNode (P : G.PricedGrammar)
    (s : V) :
    ∑ R, G.meanTreeLawVisitation P.charge P.shares s R * P.chargePerNode R = P.solvedCharge s := by
  have hsub := P.isSubcriticalLaw_output
  have hsum : ∀ i j, Summable fun k => ((P.meanMat : Matrix V V ℝ) ^ k) i j :=
    Matrix.summable_pow_apply_of_spectralRadius_lt_one hsub
  have hW : G.chargedLfp P.charge P.shares = P.solvedCharge :=
    ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint
        P.charge_pos P.isShareVector.1
      P.isFixedPoint
  have hvis : ∀ R, G.meanTreeLawVisitation P.charge P.shares s R = ∑' k : ℕ, (P.meanMat ^ k) s R
      := by
    intro R
    rw [G.meanTreeLawVisitation_eq P.charge P.shares s, hW]
    refine tsum_congr fun k => ?_
    rw [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single s (fun j _ hj => by simp [hj]) (by simp)]
    simp only [Pi.single_eq_same, mul_one]
    rw [← Matrix.transpose_pow, Matrix.transpose_apply, P.meanMat_eq]
  calc ∑ R, G.meanTreeLawVisitation P.charge P.shares s R * P.chargePerNode R
      = ∑ R, (∑' k : ℕ, ((P.meanMat : Matrix V V ℝ) ^ k) s R) * P.chargePerNode R :=
        Finset.sum_congr rfl fun R _ => by rw [hvis R]
    _ = P.meanMat.neumannSolve P.chargePerNode s :=
        (Matrix.neumannSolve_eq_sum_visitation P.chargePerNode hsum s).symm
    _ = P.solvedCharge s := (congrFun (P.solvedCharge_eq_expectedCharge)
        s).symm

omit [DecidableEq V] in
/-- **The share each production carries.** At every priced grammar, every production carries the
share `P(p|R)·Γ̄(p) = m_p·Γ̄(R)/n_R`. -/
theorem output_mul_prodSolvedCharge (P : G.PricedGrammar) (R : V) (p : G.Production R) :
    P.output R p * P.prodSolvedCharge R p = P.shares R p * P.solvedCharge R / (G.n R : ℝ) :=
  G.chargedPAtShares_mul_prodCharge (P.prodCharge_charge_solvedCharge_pos p).ne'


end PricedGrammar

namespace CutPricing

/-- **The share each production carries at a cut pricing.** At the cut triple of a cut pricing,
every production carries the share `P(p|R)·Γ̄(p) = m_p·Γ̄(R)/n_R`. -/
theorem output_mul_prodSolvedCharge (cp : G.CutPricing) (R : V) (p : G.Production R) :
    cp.output R p * cp.prodSolvedCharge R p = cp.shares R p * cp.solvedCharge R
        / (G.n R : ℝ) :=
  (Condensation.cutGraph G).chargedPAtShares_mul_prodCharge
    (cp.prodCharge_charge_solvedCharge_pos p).ne'


end CutPricing

end Skeleton

end PricedGrammars
