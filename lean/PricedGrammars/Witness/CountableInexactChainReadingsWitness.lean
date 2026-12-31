/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.DerivationLaw
public import PricedGrammars.Countable.InexactnessResidual
public import PricedGrammars.Witness.CountableBoundaryWalkWitness
public import PricedGrammars.Witness.CountableChainWitness
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.PricedLawUnderFloor
import PricedGrammars.Witness.CountableInexactChainResidualWitness
import PricedGrammars.Witness.CountableInexactChainSpineWitness
import PricedGrammars.Witness.CountableInexactChainTargetWitness

/-!
# The inexact chain sorts the readings: row identities hold, accumulated readings fail

On the chain `R_n → a | ⟨R_{n+1}⟩` at the unit charge and the inexact profile
`sp(a at R_n) = 1/(2(2 + 2^n))`, the solved charge is `x(R_n) = 2 + 2^n` while the law
`P = (1/2, 1/2)` it prices has expected charge `y = 2`. The rule-local identities of the pricing
hold at `(sp, x)`; every reading that identifies `x` with the law's expected charge fails. The
agreement residual of the read-off against the profile is positive on the chain, and on the boundary
walk at the unit charge with equal shares the read-off of the priced law is not the equal shares.

## Main results

* `CountableSkeleton.InexactChainWitness.standingClause_readings` — the five row identities
  (the law's mean of the solved charges through the productions, the share identity, the covariance
  with the indicator of `a`, the row entropy and the order-two entropy in pricing form, both `ln 2`)
  and the failures (`𝔼X^γ = Σ_k M^k d = 𝔼|τ| = 2` against `x(R_0) = 3`; the variance formula `(1 +
  2^n)²`, `4` and `81` at `R_0`, `R_3`, against the law's row variance `1`; the root choice `(1/4,
  3/4)` against `sp = (1/6, 5/6)`).
* `CountableSkeleton.InexactChainWitness.agreementResidual_values` — the residual from `R_0` is
  positive, in `(0.17426, 0.17430)`, with `R_0`'s contribution `(1/4)·ln(3/2) + (3/4)·ln(9/10)`;
  on the boundary walk the read-off of the equal-share pricing is not the equal shares.
* `CountableSkeleton.InexactChainWitness.extinctionVector_halfLaw` — the law `(1/2, 1/2)`
  finishes.

## Modeling decisions

* The row quantities are read in `ℝ` through `ENNReal.toReal` of the library's objects:
  `γ_x(p)` is `CountableSkeleton.prodCharge` at `x`, the law is `halfLaw`, the profile `shares`.
  The covariance, the entropies and the variances are written out on the two-production row.
* The expected charge is the series of `derivMass · accumulatedCharge` over the finite
  derivations, equal to `CountableSkeleton.expectedCharge` because the law finishes.

## Scope

A witness: one grammar, one profile (and, for the equal shares, the boundary walk). The general
row identities are not restated here.

## Tags

witness, inexact chain, standing clause, entropy, variance, residual
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace InexactChainWitness

theorem toReal_halfLaw_rows (n : ℕ) (b : passStop.Production n) :
    (halfLaw.rows n b).toReal = 1 / 2 := by
  rw [halfLaw_rows, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]

theorem toReal_prodCharge_solvedCharge (n : ℕ) (b : passStop.Production n) :
    (passStop.prodCharge passStop.unitCharge solvedCharge b).toReal =
      if b then 3 + 2 * 2 ^ n else 1 := by
  cases b
  · rw [prodCharge_false]
    simp
  · rw [prodCharge_solvedCharge_true, toReal_three_add, if_pos rfl]

theorem toReal_shares_eq (n : ℕ) (b : passStop.Production n) :
    (shares n b).toReal = if b then (3 + 2 * 2 ^ n) / (2 * (2 + 2 ^ n)) else
      1 / (2 * (2 + 2 ^ n)) := by
  rw [InexactChainResidualWitness.toReal_shares, InexactChainResidualWitness.stopShare]
  cases b
  · rfl
  · simp only [if_true]
    field_simp
    ring

/-- **The law `(1/2, 1/2)` finishes** from every rule. -/
theorem extinctionVector_halfLaw (n : ℕ) : passStop.extinctionVector halfLaw.rows n = 1 := by
  rw [chain_extinctionVector_eq_of_linear halfLaw (fun _ b => by cases b <;> simp) n]
  simp only [chainMean_halfLaw, Finset.prod_const, Finset.card_range]
  have h0 : ⨅ j : ℕ, (2⁻¹ : ℝ≥0∞) ^ j = 0 := by
    refine le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_iff.2
      (ENNReal.inv_lt_one.2 (by norm_num))) fun j => iInf_le _ j) zero_le
  rw [h0, tsub_zero]

/-- **The readings of the standing clause on the inexact chain**, at the unit charge and the profile
`shares`, its solved charge `x(R_n) = 2 + 2^n` and its law `P = (1/2, 1/2)` (expected charge
`y = 2`). The rule-local identities hold: (i) `Σ_p P(p|R)·γ_x(p) = x(R)`; (ii)
`P(p|R)·γ_x(p) = sp_p·x(R)`; (iii) the covariance under `P` of `γ_x(·)` with the indicator of `a` is
`x(R)·(sp_a − P(a|R))`; (iv) the row entropy in pricing form, `Σ_p P(p|R)·ln(γ_x(p)/(sp_p·x(R)))`,
and the Shannon entropy of the row are `ln 2`; (v) the order-two entropy in pricing form,
`−ln Σ_p (sp_p·x(R)/γ_x(p))²`, is `ln 2`. The accumulated-charge readings fail: (vi) the expected
charge from `R_0` is `2` while `x(R_0) = 3`; (vii) `Σ_k M^k d = 2` at `R_0`; (viii) the variance
formula `x(R)·(Σ_p sp_p·γ_x(p) − x(R))` gives `(1 + 2^n)²` (`4` at `R_0`, `81` at `R_3`) while the
law's row variance of `γ_y(·)` is `1`; (ix) the expected size from `R_0` is `2`; (x) the root choice
at `R_0` is `(1/4, 3/4)` while `sp = (1/6, 5/6)`. -/
theorem standingClause_readings :
    (∀ n, ∑' b : passStop.Production n,
        halfLaw.rows n b * passStop.prodCharge passStop.unitCharge solvedCharge b =
      solvedCharge n) ∧
    (∀ n (b : passStop.Production n),
      halfLaw.rows n b * passStop.prodCharge passStop.unitCharge solvedCharge b =
        shares n b * solvedCharge n) ∧
    (∀ n, (halfLaw.rows n false).toReal *
          (passStop.prodCharge passStop.unitCharge solvedCharge (R := n) false).toReal -
        (solvedCharge n).toReal * (halfLaw.rows n false).toReal =
      (solvedCharge n).toReal * ((shares n false).toReal - (halfLaw.rows n false).toReal)) ∧
    (∀ n, ∑ b : Bool, (halfLaw.rows n b).toReal *
        Real.log ((passStop.prodCharge passStop.unitCharge solvedCharge (R := n) b).toReal /
          ((shares n b).toReal * (solvedCharge n).toReal)) = Real.log 2 ∧
      -∑ b : Bool, (halfLaw.rows n b).toReal * Real.log (halfLaw.rows n b).toReal =
        Real.log 2) ∧
    (∀ n, -Real.log (∑ b : Bool, ((shares n b).toReal * (solvedCharge n).toReal /
        (passStop.prodCharge passStop.unitCharge solvedCharge (R := n) b).toReal) ^ 2) =
      Real.log 2) ∧
    (∑' τ : passStop.Derivation 0,
        passStop.derivMass halfLaw.rows τ * Derivation.accumulatedCharge passStop.unitCharge τ =
      2 ∧ solvedCharge 0 = 3) ∧
    passStop.expectedCharge passStop.unitCharge halfLaw.rows 0 = 2 ∧
    (∀ n, (solvedCharge n).toReal * (∑ b : Bool, (shares n b).toReal *
          (passStop.prodCharge passStop.unitCharge solvedCharge (R := n) b).toReal -
        (solvedCharge n).toReal) = (1 + 2 ^ n) ^ 2) ∧
    (∀ n, ∑ b : Bool, (halfLaw.rows n b).toReal * (passStop.prodCharge passStop.unitCharge
          (passStop.expectedCharge passStop.unitCharge halfLaw.rows) (R := n) b).toReal ^ 2 -
        (∑ b : Bool, (halfLaw.rows n b).toReal * (passStop.prodCharge passStop.unitCharge
          (passStop.expectedCharge passStop.unitCharge halfLaw.rows) (R := n) b).toReal) ^ 2 =
      1) ∧
    passStop.expectedSize halfLaw.rows 0 = 2 ∧
    (passStop.chartInv passStop.unitCharge halfLaw 0 false = 4⁻¹ ∧
      passStop.chartInv passStop.unitCharge halfLaw 0 true = 3 / 4) ∧
    (shares 0 false = 6⁻¹ ∧ shares 0 true = 5 / 6) := by
  have hy : ∀ n (b : passStop.Production n), (passStop.prodCharge passStop.unitCharge
      (passStop.expectedCharge passStop.unitCharge halfLaw.rows) b).toReal =
        if b then 3 else 1 := by
    intro n b
    cases b
    · rw [prodCharge_false]; simp
    · rw [chain_prodCharge]
      simp only [expectedCharge_halfLaw, Bool.toNat_true, Nat.cast_one, one_mul, unitCharge,
        ENNReal.coe_one, if_true]
      rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
      norm_num
  refine ⟨(target_count).1, fun n b => isSolvedCharge_solvedCharge.pricingOutput_mul_prodCharge b
    |>.symm ▸ by rw [pricingOutput_solvedCharge], fun n => ?_, fun n => ⟨?_, ?_⟩, fun n => ?_,
    ⟨?_, by norm_num [solvedCharge]⟩, expectedCharge_halfLaw 0, fun n => ?_, fun n => ?_,
    ?_, InexactChainSpineWitness.chartInv_halfLaw 0, InexactChainSpineWitness.shares_zero⟩
  all_goals try simp only [Fintype.sum_bool, toReal_halfLaw_rows, toReal_prodCharge_solvedCharge,
    toReal_shares_eq, toReal_solvedCharge, hy, if_true, Bool.false_eq_true, if_false]
  · field_simp
  · have hk : (0 : ℝ) < 2 ^ n := by positivity
    have h1 : (3 + 2 * 2 ^ n : ℝ) / ((3 + 2 * 2 ^ n) / (2 * (2 + 2 ^ n)) * (2 + 2 ^ n)) = 2 := by
      field_simp
    have h2 : (1 : ℝ) / (1 / (2 * (2 + 2 ^ n)) * (2 + 2 ^ n)) = 2 := by
      field_simp
    rw [h1, h2]
    ring
  · rw [one_div, Real.log_inv]
    ring
  · have hk : (0 : ℝ) < 2 ^ n := by positivity
    have h1 : (3 + 2 * 2 ^ n) / (2 * (2 + 2 ^ n)) * (2 + 2 ^ n) / (3 + 2 * 2 ^ n : ℝ) = 1 / 2 := by
      field_simp
    have h2 : 1 / (2 * (2 + 2 ^ n)) * (2 + 2 ^ n) / (1 : ℝ) = 1 / 2 := by
      field_simp
    rw [h1, h2, show ((1 : ℝ) / 2) ^ 2 + (1 / 2) ^ 2 = 2⁻¹ by norm_num, Real.log_inv, neg_neg]
  · rw [tsum_derivMass_mul_accumulatedCharge_eq passStop.unitCharge halfLaw
      (extinctionVector_halfLaw 0), expectedCharge_halfLaw]
  · have hk : (0 : ℝ) < 2 ^ n := by positivity
    field_simp
    ring
  · norm_num
  · rw [← expectedCharge_unitCharge, expectedCharge_halfLaw]

/-- **The agreement residual measures inexactness; the agreement criterion breaks.** On the inexact
chain at the unit charge the residual from `R_0` is positive and lies in `(0.17426, 0.17430)`, and
the contribution of `R_0` (visited once) is `(1/4)·ln(3/2) + (3/4)·ln(9/10)`. On the boundary walk
with equal shares `1/3` (finitely many productions at every rule, unit charge) the read-off of the
priced law is not `1/3`: the cross shares `n_R·rtr(𝟙/3)` are not `𝟙`, and at some rule they are not
even equal. -/
theorem agreementResidual_values :
    (passStop.inexactnessResidual passStop.unitCharge shares 0 ≠ 0 ∧
      ENNReal.ofReal (17426 / 100000) <
        passStop.inexactnessResidual passStop.unitCharge shares 0 ∧
      passStop.inexactnessResidual passStop.unitCharge shares 0 <
        ENNReal.ofReal (17430 / 100000)) ∧
    (passStop.meanMatrix (passStop.pricingOutput passStop.unitCharge shares
        (passStop.chargedLfp passStop.unitCharge shares))).green 0 0 *
      InformationTheory.discDiv (passStop.readOffPricedLaw passStop.unitCharge shares 0)
        (shares 0) =
      ENNReal.ofReal (1 / 4 * Real.log (3 / 2) + 3 / 4 * Real.log (9 / 10)) ∧
    BoundaryWalkWitness.boundaryWalk.readOffPricedLaw
        BoundaryWalkWitness.boundaryWalk.unitCharge BoundaryWalkWitness.third ≠
      BoundaryWalkWitness.third ∧
    ∃ n p q, BoundaryWalkWitness.boundaryWalk.readOffPricedLaw
        BoundaryWalkWitness.boundaryWalk.unitCharge BoundaryWalkWitness.third n p ≠
      BoundaryWalkWitness.boundaryWalk.readOffPricedLaw
        BoundaryWalkWitness.boundaryWalk.unitCharge BoundaryWalkWitness.third n q :=
  ⟨⟨inexactnessResidual_ne_zero, InexactChainResidualWitness.inexactnessResidual_bracket⟩,
    InexactChainResidualWitness.treeLawVisitation_mul_discDiv_zero,
    BoundaryWalkWitness.readOffPricedLaw_third_ne, BoundaryWalkWitness.exists_readOffPricedLaw_ne⟩

end InexactChainWitness

end CountableSkeleton

end PricedGrammars
