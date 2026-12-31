/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.EqualBill
public import PricedGrammars.Pricing.ThomsonEnergy
public import PricedGrammars.Solver.ExpectedChargeCertificates
public import PricedGrammars.Witness.CriticalPairWitness
public import PricedGrammars.Witness.HubWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Countable.FiniteSkeletonBillExpectation
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingProbability

/-!
# Witness: infinite trees count in the expected bill, and the energy may be infinite

The energy of a proper law is the expected bill of the tree it draws, the infinite trees included.
Two grammars with one rule and two productions, at the unit charge, show that the
infinite trees cannot be left out and that the value may be infinite.

* `S → ⟨S⟩⟨S⟩ | a`, normalised shares `3/4` and `1/4`, law `3/5` and `2/5`. A tree finishes with
  probability `2/3`. The energy is `28`; the bills of the finished derivations, each times its
  probability, sum to `64/27`; and `64/27 < 1 + √3`, the solved charge. So the sum over the finished
  derivations is not an upper bound of the solved charge.
* `S → ⟨S⟩ | a`, normalised shares `1/10` and `9/10`, law `1/2` and `1/2`. Derivations finish
  with probability one; the energy is infinite.

## Main definitions

* `BillExpectationWitness.branchShares`, `BillExpectationWitness.branchLaw` — the first example.
* `BillExpectationWitness.loopShares`, `BillExpectationWitness.loopLaw` — the second.

## Main results

* `BillExpectationWitness.chargedLfp_branch` — the solved charge of the first example is `1 + √3`.
* `BillExpectationWitness.energy_branch` — its energy is `28`.
* `BillExpectationWitness.extinctionVector_branchLaw` — its derivations finish with probability
  `2/3`: a finite energy does not ask that they finish almost surely.
* `BillExpectationWitness.tsum_prob_mul_bill_branch` — the finished derivations pay `64/27`.
* `BillExpectationWitness.tsum_prob_mul_bill_lt_solvedCharge` — less than the solved charge.
* `BillExpectationWitness.energy_loop` — the energy of the second example is infinite, while
  `BillExpectationWitness.extinctionVector_loop` — its derivations finish with probability one.

## Modeling decisions

* Shares are normalised to the production count: `(3/2, 1/2)` and `(1/5, 9/5)`.
* The finished sum is computed through the law `(2/5, 3/5)`, which finishes with probability one and
  whose derivations have `3/2` times the probability of the original ones.

## Scope

* Two numerical examples at the unit charge; no family is treated.

## Tags

witness, energy, bill, infinite tree, solved charge
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace PricedGrammars

namespace BillExpectationWitness

open Skeleton CriticalPair

/-! ### The grammar `S → ⟨S⟩⟨S⟩ | a` -/

/-- The shares `3/2` of the branching production and `1/2` of the terminal one. -/
noncomputable def branchShares : branchOrHalt.ProdFun := fun _ p =>
  if (p : ℕ) = 0 then 3 / 2 else 1 / 2

/-- The law `3/5` on the branching production and `2/5` on the terminal one. -/
noncomputable def branchLaw : branchOrHalt.ProdFun := fun _ p =>
  if (p : ℕ) = 0 then 3 / 5 else 2 / 5

/-- The unit charge on `S → ⟨S⟩⟨S⟩ | a`. -/
noncomputable def branchCharge : branchOrHalt.ProdFun := fun _ _ => 1

/-- The law `2/5`, `3/5`: the law `branchLaw` conditioned on finishing. -/
noncomputable def conditionedLaw : branchOrHalt.ProdFun := fun _ p =>
  if (p : ℕ) = 0 then 2 / 5 else 3 / 5

/-- Unnormalised shares `1` on the branching production and `3/4` on the terminal one, at which
`conditionedLaw` has the use ratios of `branchLaw` at `branchShares`. They add up to `7/4` and not
to the production count `2`, so they are no share vector. -/
noncomputable def conditionedUnnormalizedShares : branchOrHalt.ProdFun := fun _ p =>
  if (p : ℕ) = 0 then 1 else 3 / 4

/-- The shares form a share vector. Here the shares are `(3/2, 1/2)` on `S → ⟨S⟩⟨S⟩ | a`. -/
theorem isShareVector_branchShares : branchOrHalt.IsShareVector branchShares := by
  refine ⟨fun _ p => ?_, fun _ => ?_⟩
  · unfold branchShares; split_ifs <;> norm_num
  · change ∑ p : Fin 2, _ = ((Fintype.card (Fin 2) : ℕ) : ℝ)
    rw [Fin.sum_univ_two, Fintype.card_fin]
    norm_num [branchShares]

/-- The law `3/5`, `2/5` on `S → ⟨S⟩⟨S⟩ | a` is proper. -/
theorem isProperLaw_branchLaw : branchOrHalt.IsProperLaw branchLaw := by
  refine ⟨fun _ p => ?_, fun _ => ?_⟩
  · unfold branchLaw; split_ifs <;> norm_num
  · change ∑ p : Fin 2, _ = (1 : ℝ)
    rw [Fin.sum_univ_two]
    norm_num [branchLaw]

/-- The law conditioned on finishing is proper. -/
theorem isProperLaw_conditionedLaw : branchOrHalt.IsProperLaw conditionedLaw := by
  refine ⟨fun _ p => ?_, fun _ => ?_⟩
  · unfold conditionedLaw; split_ifs <;> norm_num
  · change ∑ p : Fin 2, _ = (1 : ℝ)
    rw [Fin.sum_univ_two]
    norm_num [conditionedLaw]

/-- The unit charge is positive. -/
theorem isPositiveCharge_branchCharge : branchOrHalt.IsPositiveCharge branchCharge :=
  fun _ _ => one_pos

/-- **The solved charge is `1 + √3`** at the unit charge and the shares `(3/2, 1/2)` on
`S → ⟨S⟩⟨S⟩ | a`. -/
theorem chargedLfp_branch (R : Unit) :
    branchOrHalt.chargedLfp branchCharge branchShares R = 1 + √3 := by
  have h3 : (0 : ℝ) ≤ √3 := Real.sqrt_nonneg 3
  have hs : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hfix : branchOrHalt.IsNonnegFixedPoint branchCharge branchShares fun _ => 1 + √3 := by
    refine ⟨fun _ => by positivity, fun _ => ?_⟩
    rw [chargedPhiAtShares_apply]
    change ((Fintype.card (Fin 2) : ℕ) : ℝ) / ∑ p : Fin 2, _ = _
    rw [Fin.sum_univ_two, Fintype.card_fin]
    simp only [branchShares, branchCharge, prodCharge, Fintype.sum_unique]
    norm_num
    field_simp
    nlinarith
  rw [ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint isPositiveCharge_branchCharge
    isShareVector_branchShares.1 hfix]

/-- The energy system of `S → ⟨S⟩⟨S⟩ | a` at the unit charge. -/
theorem energyStep_branch (Q m : branchOrHalt.ProdFun) (e : Unit → ℝ≥0∞) :
    branchOrHalt.energyStep Q branchCharge m e () =
      ENNReal.ofReal (Q () 0 ^ 2 * 2 / m () 0) * (1 + 2 * e ()) +
        ENNReal.ofReal (Q () 1 ^ 2 * 2 / m () 1) := by
  unfold energyStep
  change ∑ p : Fin 2, _ = _
  rw [Fin.sum_univ_two]
  have hn : (branchOrHalt.n () : ℝ) = 2 := by
    change ((Fintype.card (Fin 2) : ℕ) : ℝ) = 2
    rw [Fintype.card_fin]; norm_num
  simp [branchCharge, hn]

/-- A solution of `e = a·(1 + 2e) + b` in `[0, ∞]` below a finite number is the real solution. Here
`a` and `b` are nonnegative and `2a < 1`. -/
theorem eq_ofReal_of_eq {e : ℝ≥0∞} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 2 * a < 1)
    (h : ENNReal.ofReal a * (1 + 2 * e) + ENNReal.ofReal b = e) (he : e ≠ ⊤) :
    e = ENNReal.ofReal ((a + b) / (1 - 2 * a)) := by
  have h1 := congrArg ENNReal.toReal h
  have h2 : (2 : ℝ≥0∞) * e ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) he
  have h3 : (1 : ℝ≥0∞) + 2 * e ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, h2⟩
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h3) ENNReal.ofReal_ne_top,
    ENNReal.toReal_mul, ENNReal.toReal_add ENNReal.one_ne_top h2, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb, ENNReal.toReal_one,
    ENNReal.toReal_ofNat] at h1
  rw [← ENNReal.ofReal_toReal he]
  congr 1
  rw [eq_div_iff (by linarith)]
  linarith

/-- The energy of a law `Q` on `S → ⟨S⟩⟨S⟩ | a` at the unit charge and shares `m` is
`(a + b)/(1 − 2a)`, where `a = 2·Q(⟨S⟩⟨S⟩)²/m(⟨S⟩⟨S⟩)` and `b = 2·Q(a)²/m(a)` are nonnegative and
`2a < 1`. -/
theorem energy_branch_eq {Q m : branchOrHalt.ProdFun} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 2 * a < 1) (h0 : Q () 0 ^ 2 * 2 / m () 0 = a) (h1 : Q () 1 ^ 2 * 2 / m () 1 = b) :
    branchOrHalt.energy Q branchCharge m () = ENNReal.ofReal ((a + b) / (1 - 2 * a)) := by
  have hd : (0 : ℝ) < 1 - 2 * a := by linarith
  refine eq_ofReal_of_eq ha hb hab ?_ ?_
  · rw [← h0, ← h1, ← energyStep_branch, energyStep_energy]
  · refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (energy_le_of_energyStep_le
      (e := fun _ => ENNReal.ofReal ((a + b) / (1 - 2 * a))) (fun R => le_of_eq ?_) ())
    rw [energyStep_branch, h0, h1]
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    have h3 : 0 ≤ (a + b) / (1 - 2 * a) := div_nonneg (add_nonneg ha hb) hd.le
    rw [h2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (by positivity), ← ENNReal.ofReal_mul ha,
      ← ENNReal.ofReal_add (by positivity) hb]
    congr 1
    have h4 := div_mul_cancel₀ (a + b) hd.ne'
    linear_combination -h4

/-- **The energy is `28`** for the law `3/5`, `2/5` on `S → ⟨S⟩⟨S⟩ | a` at the unit charge and the
shares `(3/2, 1/2)`. -/
theorem energy_branch : branchOrHalt.energy branchLaw branchCharge branchShares () = 28 := by
  rw [energy_branch_eq (a := 12 / 25) (b := 16 / 25) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [branchLaw, branchShares]) (by norm_num [branchLaw, branchShares])]
  norm_num

/-- **The derivations of the law `3/5`, `2/5` on `S → ⟨S⟩⟨S⟩ | a` finish with probability `2/3`.**
-/
theorem extinctionVector_branchLaw : branchOrHalt.extinctionVector branchLaw () = 2 / 3 := by
  have h1 := extinctionVector_mem_Icc isProperLaw_branchLaw ()
  have h4 : branchOrHalt.extinctionVector branchLaw () = ∑ p : Fin 2, branchLaw () p *
      ∏ S : Unit, branchOrHalt.extinctionVector branchLaw S ^ branchOrHalt.mult () p S :=
    extinctionVector_eq_sum isProperLaw_branchLaw ()
  rw [Fin.sum_univ_two] at h4
  set q := branchOrHalt.extinctionVector branchLaw () with hq
  have h5 : q = 3 / 5 * q ^ 2 + 2 / 5 := by simpa [branchLaw, ← hq] using h4
  have h6 : q ≤ 2 / 3 := extinctionVector_le_of_generatingMap_le (x := fun _ => 2 / 3)
    isProperLaw_branchLaw.1 (fun _ => by norm_num) (fun R => by
      rw [generatingMap_apply]
      change ∑ p : Fin 2, _ ≤ _
      rw [Fin.sum_univ_two]
      norm_num [branchLaw]) ()
  nlinarith

/-- The law `2/5`, `3/5` finishes with probability one. -/
theorem extinctionVector_conditionedLaw : branchOrHalt.extinctionVector conditionedLaw () = 1 := by
  obtain ⟨h0, h1⟩ := extinctionVector_mem_Icc isProperLaw_conditionedLaw ()
  have h2 := (extinctionVector_eq_sum isProperLaw_conditionedLaw ()).symm
  set q := branchOrHalt.extinctionVector conditionedLaw () with hq
  have h3 : 2 / 5 * q ^ 2 + 3 / 5 = q := by
    have h4 : ∑ p : Fin 2, conditionedLaw () p * ∏ S : Unit,
        branchOrHalt.extinctionVector conditionedLaw S ^ branchOrHalt.mult () p S = q := h2
    rw [Fin.sum_univ_two] at h4
    simpa [conditionedLaw, ← hq] using h4
  nlinarith

/-- Under the law `3/5`, `2/5` on `S → ⟨S⟩⟨S⟩ | a` a finished derivation has `2/3` of its
probability under the law `2/5`, `3/5`. -/
theorem prob_branchLaw {R : Unit} (τ : branchOrHalt.Derivation R) :
    τ.prob branchLaw = 2 / 3 * τ.prob conditionedLaw := by
  induction τ with
  | @node R p ch ih =>
    rw [Derivation.prob_node, Derivation.prob_node, Finset.prod_congr rfl fun c _ => ih c.1 c.2,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    have hc : Fintype.card (Σ S : Unit, Fin (branchOrHalt.mult R p S)) =
        if (p : ℕ) = 0 then 2 else 0 := by
      rw [Fintype.card_sigma, Fintype.sum_unique, Fintype.card_fin]
    rw [hc]
    by_cases hp : (p : ℕ) = 0
    · simp only [branchLaw, conditionedLaw, if_pos hp]; ring
    · simp only [branchLaw, conditionedLaw, if_neg hp]; ring

/-- The laws `3/5`, `2/5` and `2/5`, `3/5` on `S → ⟨S⟩⟨S⟩ | a` bill every derivation alike at the
unit charge, the first at the shares `(3/2, 1/2)` and the second at the unnormalised shares `(1,
3/4)`. -/
theorem bill_conditionedLaw {R : Unit} (τ : branchOrHalt.Derivation R) :
    bill branchLaw branchCharge branchShares τ =
      bill conditionedLaw branchCharge conditionedUnnormalizedShares τ := by
  induction τ with
  | @node R p ch ih =>
    rw [bill_node, bill_node, Finset.sum_congr rfl fun c _ => ih c.1 c.2]
    congr 1
    rw [useRatio_apply, useRatio_apply]
    by_cases hp : (p : ℕ) = 0
    · simp only [branchLaw, conditionedLaw, branchShares, conditionedUnnormalizedShares, if_pos hp]
      ring
    · simp only [branchLaw, conditionedLaw, branchShares, conditionedUnnormalizedShares, if_neg hp]
      ring

/-- **The finished derivations pay `64/27`** under the law `3/5`, `2/5` on `S → ⟨S⟩⟨S⟩ | a` at the
unit charge and the shares `(3/2, 1/2)`. -/
theorem tsum_prob_mul_bill_branch :
    ∑' τ : branchOrHalt.Derivation (), ENNReal.ofReal
      (τ.prob branchLaw * bill branchLaw branchCharge branchShares τ) =
        ENNReal.ofReal (64 / 27) := by
  have h1 := energy_eq_tsum_prob_mul_bill (γ := branchCharge) (m := conditionedUnnormalizedShares)
    (fun _ _ => zero_le_one)
    (fun _ p => by unfold conditionedUnnormalizedShares; split_ifs <;> norm_num)
    isProperLaw_conditionedLaw extinctionVector_conditionedLaw
  rw [energy_branch_eq (a := 8 / 25) (b := 24 / 25) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [conditionedLaw, conditionedUnnormalizedShares])
    (by norm_num [conditionedLaw, conditionedUnnormalizedShares])] at h1
  simp only [prob_branchLaw, bill_conditionedLaw, mul_assoc]
  simp only [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 / 3 by norm_num)]
  rw [ENNReal.tsum_mul_left, ← h1, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- **The finished derivations pay less than the solved charge**: `64/27 < 1 + √3`, under the law
`3/5`, `2/5` on `S → ⟨S⟩⟨S⟩ | a` at the unit charge and the shares `(3/2, 1/2)`. -/
theorem tsum_prob_mul_bill_lt_solvedCharge :
    ∑' τ : branchOrHalt.Derivation (), ENNReal.ofReal
      (τ.prob branchLaw * bill branchLaw branchCharge branchShares τ) <
        ENNReal.ofReal (branchOrHalt.chargedLfp branchCharge branchShares ()) := by
  rw [tsum_prob_mul_bill_branch, chargedLfp_branch]
  have h : (3 / 2 : ℝ) < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)

/-! ### The grammar `S → ⟨S⟩ | a` -/

/-- The shares `1/5` of the production `⟨S⟩` and `9/5` of the terminal one. -/
noncomputable def loopShares : (HubWitness.hub 1).ProdFun := fun _ p =>
  if (p : ℕ) = 0 then 1 / 5 else 9 / 5

/-- The law `1/2`, `1/2` on `S → ⟨S⟩ | a`. -/
noncomputable def loopLaw : (HubWitness.hub 1).ProdFun := fun _ _ => 1 / 2

/-- The shares form a share vector. Here the shares are `(1/5, 9/5)` on `S → ⟨S⟩ | a`. -/
theorem isShareVector_loopShares : (HubWitness.hub 1).IsShareVector loopShares := by
  refine ⟨fun _ p => ?_, fun _ => ?_⟩
  · unfold loopShares; split_ifs <;> norm_num
  · change ∑ p : Fin 2, _ = ((Fintype.card (Fin 2) : ℕ) : ℝ)
    rw [Fin.sum_univ_two, Fintype.card_fin]
    norm_num [loopShares]

/-- The law `1/2`, `1/2` on `S → ⟨S⟩ | a` is proper. -/
theorem isProperLaw_loopLaw : (HubWitness.hub 1).IsProperLaw loopLaw := by
  refine ⟨fun _ _ => by norm_num [loopLaw], fun _ => ?_⟩
  change ∑ p : Fin 2, (1 / 2 : ℝ) = 1
  norm_num

/-- Derivations under the law `1/2`, `1/2` on `S → ⟨S⟩ | a` finish with probability one. -/
theorem extinctionVector_loop : (HubWitness.hub 1).extinctionVector loopLaw () = 1 := by
  have h2 := (extinctionVector_eq_sum isProperLaw_loopLaw ()).symm
  set q := (HubWitness.hub 1).extinctionVector loopLaw () with hq
  have h3 : 1 / 2 * q + 1 / 2 = q := by
    have h4 : ∑ p : Fin 2, loopLaw () p * ∏ S : Unit,
        (HubWitness.hub 1).extinctionVector loopLaw S ^ (HubWitness.hub 1).mult () p S = q := h2
    rw [Fin.sum_univ_two] at h4
    simpa [loopLaw, ← hq] using h4
  linarith

/-- **The energy is infinite** for the law `1/2`, `1/2` on `S → ⟨S⟩ | a` at the unit charge and the
shares `(1/5, 9/5)`. -/
theorem energy_loop :
    (HubWitness.hub 1).energy loopLaw (fun _ _ => 1) loopShares () = ⊤ := by
  set e := (HubWitness.hub 1).energy loopLaw (fun _ _ => 1) loopShares () with he
  have hn : ((HubWitness.hub 1).n () : ℝ) = 2 := by rw [HubWitness.hub_n]; norm_num
  have h1 : ENNReal.ofReal (5 / 2) * (1 + e) + ENNReal.ofReal (5 / 18) = e := by
    have h2 := congrFun (energyStep_energy (G := HubWitness.hub 1) (Q := loopLaw)
      (γ := fun _ _ => 1) (m := loopShares)) ()
    unfold energyStep at h2
    have h3 : ∑ p : Fin 2, ENNReal.ofReal (loopLaw () p ^ 2 * ((HubWitness.hub 1).n () : ℝ) /
        loopShares () p) * (ENNReal.ofReal 1 + ∑ S : Unit, ((HubWitness.hub 1).mult () p S : ℝ≥0∞) *
          (HubWitness.hub 1).energy loopLaw (fun _ _ => 1) loopShares S) = e := h2
    rw [Fin.sum_univ_two, hn] at h3
    norm_num [loopLaw, loopShares, ← he] at h3
    norm_num
    exact h3
  by_contra ht
  have h2 : ENNReal.ofReal (5 / 2) * e ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht
  have h3 := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ht⟩)) ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
    ENNReal.toReal_add ENNReal.one_ne_top ht, ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_one] at h3
  linarith [ENNReal.toReal_nonneg (a := e)]

end BillExpectationWitness

end PricedGrammars
