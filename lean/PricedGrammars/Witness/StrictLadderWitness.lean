/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.DerivationLaw.Collision.DiversityRenyiOrder
public import PricedGrammars.Witness.DiversityLadderStrictWitness
import PricedGrammars.DerivationLaw.Collision.PoweredSystemReal
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.Diversity.CompoundingShannonRung

/-!
# Compounding fails off the Shannon rung: the strict-ladder witness

On the two-rule skeleton of `StrictLadderWitness` (the first rule has one production referring once
to the second rule and one referring to nothing, the second rule has two productions referring to
nothing; the charge pays two on the terminating production of the first rule and one elsewhere; the
shares are equal), the compounded product of the row diversities, each raised to the expected
visits, reads two to the three halves at every order `k ≥ 0`, while the powered sum of the first
rule is `2^{-k} + 2^{1-2k}`. On this grammar the compounding identity holds only at the Shannon
rung.

## Main results

* `StrictLadderWitness.derivMass_rpow_false`, `StrictLadderWitness.derivMass_rpow_true` — the
  powered derivation masses of the two rules under the uniform rows, at every order `β ≥ 0`.
* `StrictLadderWitness.compounding_exists_pricedGrammar_charge_eq` — the witness is priced at its
  charge and equal shares.
* `StrictLadderWitness.compounding_maxDiversity_ne_renyiDiversity` — on this priced grammar the
  maximal diversity of the first rule is `2`, the compounded product is `2^{3/2}` at every order
  `k ≥ 0`, the powered sum exceeds `2^{3(1−k)/2}` by `2^{−k}(2^{(1−k)/2} − 1)²`, and neither the
  maximal diversity nor the Rényi diversity at any order `k ≥ 0`, `k ≠ 1`, equals the compounded
  product.

## Modeling decisions

* The pricing output is read through `StrictLadderWitness.output_eq` (both rows uniform over two
  productions); the visits are the expected visits of the derivation law.

## Scope

* This module is a witness: a hand-built grammar on which the compounding identity fails without
  the order-one hypothesis; nothing here is a result about every admissible grammar.
* One priced grammar. It guards the order-one hypothesis of the compounding identity
  `Skeleton.derivationDiversity_eq_prod_rowRenyi_one` (the diversity of the derivation law
  is the product of the order-one row diversities raised to the expected visits): at every other
  order `k ≥ 0` and at the far end of the ladder the identity fails here.

## Tags

witness, diversity, Rényi order, compounding
-/

@[expose] public section

namespace PricedGrammars.StrictLadderWitness

open PricedGrammars.DerivationLaw PricedGrammars.Skeleton in
open PricedGrammars.GradedMass PricedGrammars.DerivationLaw in
open scoped ENNReal in
/-- **The second rule's graded mass at a real order `β ≥ 0`** under the uniform rows of the witness:
its two derivations are its two productions, each carrying one half. -/
theorem derivMass_rpow_false {β : ℝ} (hβ : (0 : ℝ) ≤ β) :
    PricedGrammars.GradedMass.derivMass (PricedGrammars.ResidualLedger.lawOf
    PricedGrammars.StrictLadderWitness.skeleton
    PricedGrammars.StrictLadderWitness.uniformRows) β Bool.false = ENNReal.ofReal ((2 : ℝ)
    * (1 / 2 : ℝ) ^ β) := by
  have hterm : ∀ p : skeleton.Production false,
      (ResidualLedger.lawOf skeleton uniformRows).productionLaw false p ^ β
        * ∏ S, derivMass (ResidualLedger.lawOf skeleton uniformRows) β S ^ skeleton.mult false p S
        = ENNReal.ofReal ((1 / 2 : ℝ) ^ β) := by
    intro p
    rw [productionLaw_eq false p, prod_false, mul_one, ENNReal.ofReal_rpow_of_pos (by norm_num)]
  rw [derivMass_rpow _ hβ, Finset.sum_congr rfl fun p _ => hterm p,
    Finset.sum_const, Finset.card_univ, card_production false, nsmul_eq_mul,
    show ((2 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]

open PricedGrammars.DerivationLaw PricedGrammars.Skeleton in
open PricedGrammars.GradedMass PricedGrammars.DerivationLaw in
open scoped ENNReal in
/-- **The first rule's graded mass at a real order `β ≥ 0`** under the uniform rows of the witness:
the recursive production scales the second rule's mass by its own power, and the terminating
production adds that power once more. -/
theorem derivMass_rpow_true {β : ℝ} (hβ : (0 : ℝ) ≤ β) :
    PricedGrammars.GradedMass.derivMass (PricedGrammars.ResidualLedger.lawOf
    PricedGrammars.StrictLadderWitness.skeleton
    PricedGrammars.StrictLadderWitness.uniformRows) β Bool.true = ENNReal.ofReal ((1 / 2 :
    ℝ) ^ β * ((2 : ℝ) * (1 / 2 : ℝ) ^ β) + (1 / 2 : ℝ) ^ β) := by
  have hterm : ∀ p : skeleton.Production true,
      (ResidualLedger.lawOf skeleton uniformRows).productionLaw true p ^ β
        * ∏ S, derivMass (ResidualLedger.lawOf skeleton uniformRows) β S ^ skeleton.mult true p S
        = ENNReal.ofReal ((1 / 2 : ℝ) ^ β)
          * ∏ S, derivMass (ResidualLedger.lawOf skeleton uniformRows) β S
              ^ skeleton.mult true p S := by
    intro p
    rw [productionLaw_eq true p, ENNReal.ofReal_rpow_of_pos (by norm_num)]
  rw [derivMass_rpow _ hβ, Finset.sum_congr rfl fun p _ => hterm p,
    sum_production, prod_true_true, prod_true_false, derivMass_rpow_false hβ, mul_one,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]

section

open PricedGrammars.DerivationLaw PricedGrammars.Skeleton
open PricedGrammars.GradedMass PricedGrammars.DerivationLaw
open scoped ENNReal

/-- **The witness is priced.** At the charge that pays two on the terminating production of the
first rule and one on every other production, and at equal shares, a priced grammar exists. -/
theorem compounding_exists_pricedGrammar_charge_eq :
    ∃ P : skeleton.PricedGrammar, P.charge = charge ∧ P.shares = skeleton.equalShares :=
  ⟨priced, rfl, rfl⟩

/-- **Compounding holds only at the Shannon rung on the witness.** At every priced grammar of the
witness at the charge that pays two on the terminating production of the first rule and one on
every other production, and at equal shares: the far end of the first rule reads two; the rows
compound to two to the three halves at every real order `k ≥ 0`; the powered sum of order `k ≥ 0`
is finite and exceeds `2^{3(1-k)/2}` by the square `2^{-k}(2^{(1-k)/2} - 1)^2`; and neither the
far end nor any rung of real order `k ≥ 0` other than one reads two to the three halves.

Kept, though the proof does not read it: `k ≥ 0`. The Rényi diversities are read at orders `≥ 0`. -/
theorem compounding_maxDiversity_ne_renyiDiversity (P : skeleton.PricedGrammar)
    (hc : P.charge = charge) (hm : P.shares = skeleton.equalShares) :
    P.maxDiversity true = 2 ∧
    (∀ k : ℝ, 0 ≤ k →
      ∏ R : Bool, DerivationLaw.rowRenyi skeleton P.output k R ^ P.expectedVisits true R =
        (2 : ℝ) ^ (3 / 2 : ℝ)) ∧
    (∀ k : ℝ, 0 ≤ k → P.poweredSum k true ≠ ⊤ ∧
      (P.poweredSum k true).toReal - (2 : ℝ) ^ (3 * (1 - k) / 2) =
        (2 : ℝ) ^ (-k) * ((2 : ℝ) ^ ((1 - k) / 2) - 1) ^ 2) ∧
    P.maxDiversity true ≠ ENNReal.ofReal ((2 : ℝ) ^ (3 / 2 : ℝ)) ∧
    ∀ k : ℝ, 0 ≤ k → k ≠ 1 →
      P.renyiDiversity k true ≠ ENNReal.ofReal ((2 : ℝ) ^ (3 / 2 : ℝ)) := by
  have hmax := (ladder_values_of_charge_eq P hc hm).1
  have ho : P.output = uniformRows := output_eq P hc hm
  have hY : ∀ k : ℝ, 0 ≤ k → P.poweredSum k true
      = ENNReal.ofReal ((1 / 2 : ℝ) ^ k * (2 * (1 / 2 : ℝ) ^ k) + (1 / 2 : ℝ) ^ k) := by
    intro k hk
    rw [PricedGrammar.poweredSum_eq, ho,
      BatchCollision.poweredSum_eq_derivMass_lawOf uniformRows isProperLaw_uniformRows,
      derivMass_rpow_true hk]
  have hhalf : ∀ k : ℝ, (1 / 2 : ℝ) ^ k = (2 : ℝ) ^ (-k) := by
    intro k
    rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]
  have hc32 : ∀ k : ℝ, ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ (1 - k) = (2 : ℝ) ^ (3 * (1 - k) / 2) := by
    intro k
    rw [← Real.rpow_mul (by norm_num)]
    ring_nf
  have htwo : (2 : ℝ) < (2 : ℝ) ^ (3 / 2 : ℝ) := by
    have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (1 : ℝ) < 3 / 2)
    rwa [Real.rpow_one] at h
  refine ⟨hmax, fun k _ => ?_, fun k hk => ⟨?_, ?_⟩, ?_, fun k hk hk1 => ?_⟩
  · -- the compounded product does not depend on the order
    have hgen : ∀ (Q : skeleton.ProdFun) (hQ : skeleton.IsProperLaw Q), Q = uniformRows →
        ∏ R : Bool, DerivationLaw.rowRenyi skeleton Q k R ^ skeleton.expectedVisits Q hQ true R
          = (2 : ℝ) ^ (3 / 2 : ℝ) := by
      rintro Q hQ rfl
      rw [prod_rowRenyi_eq_of_uniform skeleton uniformRows
          (fun R p => by rw [n_eq]; norm_num [uniformRows]) k 1,
        ← derivationDiversity_eq_prod_rowRenyi_one hQ isSubcriticalLaw_uniformRows true,
        derivationDiversity_true]
    simp_rw [PricedGrammar.expectedVisits_eq]
    exact hgen P.output _ ho
  · rw [hY k hk]
    exact ENNReal.ofReal_ne_top
  · rw [hY k hk, ENNReal.toReal_ofReal (by positivity), ← hc32, sub_compounded_unifPair_eq_sq,
      hhalf]
  · rw [hmax, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact fun h => htwo.ne ((ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by positivity)).1 h)
  · have hden : (1 : ℝ) - k ≠ 0 := sub_ne_zero.2 (Ne.symm hk1)
    set Y : ℝ := (1 / 2 : ℝ) ^ k * (2 * (1 / 2 : ℝ) ^ k) + (1 / 2 : ℝ) ^ k with hYdef
    have hYpos : 0 < Y := by positivity
    rw [PricedGrammar.renyiDiversity_eq, renyiDiversity_of_ne_one _ _ hk1,
      ← PricedGrammar.poweredSum_eq, hY k hk, ENNReal.ofReal_rpow_of_pos hYpos]
    intro h
    have h' := (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).1 h
    have hback : Y = ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ (1 - k) := by
      rw [← h', ← Real.rpow_mul hYpos.le, one_div_mul_cancel hden, Real.rpow_one]
    exact (compounded_lt_derivMass_unifPair hk1).ne hback.symm

end

end PricedGrammars.StrictLadderWitness
