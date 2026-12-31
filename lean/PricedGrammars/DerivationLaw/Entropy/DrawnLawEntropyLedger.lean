/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Entropy.DerivationEntropy
import PricedGrammars.DerivationLaw.Entropy.DerivationEntropyLedger
import PricedGrammars.DerivationLaw.Entropy.RootProductionDiversity
import PricedGrammars.Estimation.CorpusCounts
import PricedGrammars.Pricing.ComponentPassSolve
import PricedGrammars.Pricing.RowEntropySolvedChargeForm

/-!
# The entropy ledger of the law a cut pricing draws

A cut pricing is a priced grammar of the cut skeleton; the rows it outputs are drawn on the full
skeleton, where they define a derivation law whose mean matrix sees every reference, those
leaving a component included. This file reads the entropy ledger of that law: the row entropy of the
cut triple is the Shannon entropy of the drawn row, the entropy of the cut law from a start is
the visit-weighted total of those row entropies, the ledger is the Neumann solve of the drawn
mean matrix against them, and the drawn diversity satisfies the one-step product recursion and
the product reading of the law conditioned on its root production.

Every statement is the corresponding statement of the sibling modules, read at the drawn rows on
the full skeleton and at the cut triple's row entropy.

## Main results

* `DrawnLedger.rowEntropy_apply`, `DrawnLedger.rowEntropy_eq` — the cut triple's row entropy is
  the Shannon entropy of the drawn row.
* `DrawnLedger.rowEntropy_eq_expect`, `DrawnLedger.sum_output_mul_log_ratio_eq`,
  `DrawnLedger.rowEntropy_eq_log_n_sub`, `DrawnLedger.rowEntropy_nonneg`,
  `DrawnLedger.rowEntropy_le_log_n`, `DrawnLedger.rowEntropy_eq_log_n_iff` — the
  solved-charge-form readings and the two bounds at the cut triple.
* `DrawnLedger.summable_negMulLog_prob`, `DrawnLedger.derivationEntropy_eq_sum` — the entropy
  series of the cut law converges to the visit-weighted total.
* `DrawnLedger.hasSum_pow_mulVec_rowEntropy`, `DrawnLedger.neumannSolve_eq_add_mulVec`,
  `DrawnLedger.eq_neumannSolve_of_affine`,
  `DrawnLedger.neumannSolve_apply_eq_derivationEntropy` — the ledger of the cut law.
* `DrawnLedger.derivationDiversity_eq_exp_sum`,
  `DrawnLedger.derivationDiversity_eq_exp_rowEntropy_mul_prod` — the drawn diversity.
* `DrawnLedger.exp_tsum_negMulLog_cond` — the diversity of the cut law conditioned on its root
  production: the product of the diversities of the referenced rules, once per occurrence.

## Modeling decisions

* **Two skeletons, one row.** The row entropy is read on the cut skeleton, where the harmonic
  fixed point lives; the law, its mean matrix, its visitation and its ledger are read on the full
  skeleton, where the derivations live. The two are joined by the fact that the cut skeleton
  carries the same productions as the full one, so the drawn row and the cut output are the same
  function.
* **Pricing coordinates.** The drawn rows are the cut pricing's output; nothing is reweighted, mixed
  or renormalised to obtain them.

## Scope

Nothing here compares the cut law with the law of a priced grammar of the full skeleton, and nothing
here re-charts the drawn rows against a charge on the full skeleton; those are separate statements.
The only bounds proved are `0 ≤ H_R ≤ ln n_R` on the row entropies (`DrawnLedger.rowEntropy_nonneg`,
`DrawnLedger.rowEntropy_le_log_n`).

## Tags

cut pricing, cut law, entropy ledger, diversity, visitation, skeleton
-/

@[expose] public section

open scoped BigOperators ENNReal

open Matrix MeasureTheory ProbabilityTheory

namespace PricedGrammars

namespace DrawnLedger

open Skeleton DerivationLaw

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### The row entropy of the cut triple -/

/-- **The cut triple's row entropy is the Shannon entropy of the drawn row.** -/
theorem rowEntropy_apply (cp : G.CutPricing) (R : V) :
    cp.rowEntropy R = ∑ p : G.Production R, Real.negMulLog (cp.output R p) :=
  SolvedChargeEntropy.rowEntropy_eq_sum_negMulLog cp R

/-- The row entropies of a cut pricing are the rule entropies of its drawn rows, as vectors. -/
theorem rowEntropy_eq (cp : G.CutPricing) :
    cp.rowEntropy = DerivationLaw.ruleEntropy G cp.drawnRows :=
  funext fun R => rowEntropy_apply cp R

/-- **The cut triple's row entropy in solved-charge form.** -/
theorem rowEntropy_eq_expect (cp : G.CutPricing) (R : V) :
    cp.rowEntropy R = Real.log ((G.n R : ℝ) / cp.solvedCharge R) +
      G.pricedAvg cp.drawnRows R (fun p => Real.log (cp.prodSolvedCharge R p)) -
      G.pricedAvg cp.drawnRows R (fun p => Real.log (cp.shares R p)) :=
  SolvedChargeEntropy.rowEntropy_eq_expect cp R

/-- **The relative entropy of the drawn row over the normalised cut shares.** -/
theorem sum_output_mul_log_ratio_eq (cp : G.CutPricing) (R : V) :
    ∑ p : G.Production R, cp.output R p * Real.log (cp.output R p / (cp.shares R p / (G.n R : ℝ))) =
      Real.log (cp.solvedCharge R) -
        G.pricedAvg cp.drawnRows R (fun p => Real.log (cp.prodSolvedCharge R p)) :=
  SolvedChargeEntropy.sum_output_mul_log_ratio_eq cp R

/-- **The cut triple's row entropy as the log out-degree less the mean log share less the
relative entropy.** -/
theorem rowEntropy_eq_log_n_sub (cp : G.CutPricing) (R : V) :
    cp.rowEntropy R = Real.log (G.n R : ℝ) -
      G.pricedAvg cp.drawnRows R (fun p => Real.log (cp.shares R p)) -
      ∑ p : G.Production R,
        cp.output R p * Real.log (cp.output R p / (cp.shares R p / (G.n R : ℝ))) :=
  SolvedChargeEntropy.rowEntropy_eq_log_n_sub cp R

/-- **The cut triple's row entropy is nonnegative.** -/
theorem rowEntropy_nonneg (cp : G.CutPricing) (R : V) :
    0 ≤ cp.rowEntropy R :=
  SolvedChargeEntropy.rowEntropy_nonneg cp R

/-- **The cut triple's row entropy is at most the logarithm of the out-degree.** -/
theorem rowEntropy_le_log_n (cp : G.CutPricing) (R : V) :
    cp.rowEntropy R ≤ Real.log (G.n R : ℝ) :=
  SolvedChargeEntropy.rowEntropy_le_log_n cp R

/-- **The cut triple's row entropy is `ln n_R` exactly at a proportional rule**, one whose solved
charges through the productions are a common multiple of the cut shares. -/
theorem rowEntropy_eq_log_n_iff (cp : G.CutPricing) (R : V) :
    cp.rowEntropy R = Real.log (G.n R : ℝ) ↔
      ∃ c : ℝ, ∀ p : G.Production R, cp.prodSolvedCharge R p = c * cp.shares R p :=
  SolvedChargeEntropy.rowEntropy_eq_log_n_iff cp R

/-! ### The entropy of the cut law -/

/-- **The entropy series of the cut law converges.** -/
theorem summable_negMulLog_prob (cp : G.CutPricing) (s : V) :
    Summable (fun τ : G.Derivation s => Real.negMulLog (τ.prob cp.drawnRows)) :=
  EntropyLedger.summable_negMulLog_prob G cp.drawnRows_isProperLaw
    (CutPricing.isSubcriticalLaw_drawnRows cp) s

/-- **The entropy of the cut law is the visit-weighted total of the cut row entropies.** -/
theorem derivationEntropy_eq_sum (cp : G.CutPricing) (s : V) :
    G.derivationEntropy cp.drawnRows s =
      ∑ R, cp.drawnMeanᵀ.neumannSolve (Pi.single s 1) R * cp.rowEntropy R := by
  rw [EntropyLedger.derivationEntropy_eq_sum_neumannSolve_mul G cp.drawnRows_isProperLaw
    (CutPricing.isSubcriticalLaw_drawnRows cp) s]
  exact Finset.sum_congr rfl fun R _ => by rw [rowEntropy_apply cp R]; rfl

/-! ### The ledger of the cut law -/

/-- **The ledger of the cut law is the sum of the Neumann series.** -/
theorem hasSum_pow_mulVec_rowEntropy (cp : G.CutPricing) :
    HasSum (fun k : ℕ => (cp.drawnMean ^ k) *ᵥ cp.rowEntropy)
      (cp.drawnMean.neumannSolve cp.rowEntropy) := by
  have hsum : ∀ i j : V, Summable fun k : ℕ => (cp.drawnMean ^ k) i j :=
    Matrix.summable_pow_apply_of_spectralRadius_lt_one
      (CutPricing.isSubcriticalLaw_drawnRows cp)
  rw [Pi.hasSum]
  exact fun R => (Matrix.summable_pow_mulVec_of_summable_apply hsum cp.rowEntropy R).hasSum

/-- **The ledger of the cut law solves its affine system.** -/
theorem neumannSolve_eq_add_mulVec (cp : G.CutPricing) :
    cp.drawnMean.neumannSolve cp.rowEntropy =
      cp.rowEntropy + cp.drawnMean *ᵥ cp.drawnMean.neumannSolve cp.rowEntropy :=
  Matrix.neumannSolve_eq
    (Matrix.summable_pow_apply_of_spectralRadius_lt_one
      (CutPricing.isSubcriticalLaw_drawnRows cp)) cp.rowEntropy

/-- **The ledger of the cut law is the only solution of its affine system.** -/
theorem eq_neumannSolve_of_affine (cp : G.CutPricing) (x : V → ℝ)
    (hx : x = cp.rowEntropy + cp.drawnMean *ᵥ x) :
    x = cp.drawnMean.neumannSolve cp.rowEntropy :=
  Matrix.eq_neumannSolve
    (Matrix.summable_pow_apply_of_spectralRadius_lt_one
      (CutPricing.isSubcriticalLaw_drawnRows cp)) hx

/-- **The ledger at a rule is the entropy of the cut law from that rule.** -/
theorem neumannSolve_apply_eq_derivationEntropy (cp : G.CutPricing) (s : V) :
    cp.drawnMean.neumannSolve cp.rowEntropy s = G.derivationEntropy cp.drawnRows s := by
  rw [rowEntropy_eq cp,
    EntropyLedger.derivationEntropy_eq_logDiversity G cp.drawnRows_isProperLaw
      (CutPricing.isSubcriticalLaw_drawnRows cp) s]
  rfl

/-! ### The diversity of the cut law -/

/-- **The diversity of the cut law from a start.** -/
theorem derivationDiversity_eq_exp_sum (cp : G.CutPricing) (s : V) :
    G.derivationDiversity cp.drawnRows s =
      Real.exp (∑ R, cp.drawnMeanᵀ.neumannSolve (Pi.single s 1) R * cp.rowEntropy R) := by
  rw [G.derivationDiversity_eq cp.drawnRows s, derivationEntropy_eq_sum cp s]

/-- **The one-step product recursion of the drawn diversity.** -/
theorem derivationDiversity_eq_exp_rowEntropy_mul_prod (cp : G.CutPricing)
    (R : V) :
    G.derivationDiversity cp.drawnRows R =
      Real.exp (cp.rowEntropy R) *
        ∏ S, G.derivationDiversity cp.drawnRows S ^ cp.drawnMean R S := by
  rw [EntropyLedger.derivationDiversity_eq_exp_ruleEntropy_mul_prod G cp.drawnRows_isProperLaw
    (CutPricing.isSubcriticalLaw_drawnRows cp) R, rowEntropy_apply cp R]
  rfl

/-! ### The conditioned reading at a root production -/

/-- **The diversity of the cut law conditioned on its root production**: the product over the rules
of their diversities, each to the power of its number of occurrences in the production. -/
theorem exp_tsum_negMulLog_cond (cp : G.CutPricing) (R : V) (p : G.Production R) :
    Real.exp (∑' τ : G.Derivation R, Real.negMulLog
        ((ProbabilityTheory.cond (G.derivationMeasure cp.drawnRows cp.output_isProperLaw R)
          {σ : G.Derivation R | ∃ ch, σ = Derivation.node p ch}) {τ}).toReal) =
      ∏ S, G.derivationDiversity cp.drawnRows S ^ G.mult R p S :=
  RootConditioning.exp_tsum_negMulLog_cond_eq_prod G cp.output_isProperLaw
    (CutPricing.isSubcriticalLaw_drawnRows cp) cp.output_pos R p

end DrawnLedger

namespace PathClassPressure

open Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V]

end PathClassPressure

end PricedGrammars
