/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.SizeTilt
public import PricedGrammars.DerivationLaw.Divergence.VisitWeightedKL
public import PricedGrammars.Pricing.ShareScaleChart
public import PricedGrammars.Solver.ExpectedChargeCertificates
public import PricedGrammars.Witness.CriticalPairWitness
import PricedGrammars.Pricing.NamedTargetDivergence
import PricedGrammars.Witness.LawFamilySharesWitness
import PricedGrammars.Witness.NaturalDomainWitness
import PricedGrammars.Witness.ShareScalePathWitness
import PricedGrammars.Witness.SizeTargetWitness

/-!
# Witnesses for the shares of a law at a named target's expected charges

Two witnesses on the one-rule witness grammar "branch or halt", `S → ⟨S⟩⟨S⟩ | ε`
(`CriticalPair.branchOrHalt`, production `0` the branching one), at the unit charge, with rows
`(a, 1 − a)` written `fun _ p => if (p : ℕ) = 0 then a else 1 − a`.

* **The recast law.** At `Q = (1/2, 1/2)` the target is the size tilt at `x = 4/5`, rows
  `(1/5, 4/5)`, expected charge `5/3`. The shares of `Q` at the target's expected
  charges are `(13/5, 3/5)`, the shares read off the target `(26/25, 24/25)`; the excess is
  `3/5 = 1 − 2/5`, the difference of the spectral radii; and the derivation divergence of the
  target from `Q` is `(5/3) ln(4/5) + ln 2`.
* **The conditioned law.** At `Q = (3/5, 2/5)` the finishing probability is `2/3` and the target
  is the law conditioned on finishing, rows `(2/5, 3/5)`, expected charge `5`. The
  shares of `Q` at the target's expected charges are `(66/25, 4/25)`, the shares read off the
  target `(44/25, 6/25)`; the excess is `2/5 = 6/5 − 4/5`; and the derivation divergence of the
  target from `Q` is `ln(3/2) = −ln(2/3)`.

## Main results

* `TargetChargeSharesWitness.recast_witness` — the recast-law witness.
* `TargetChargeSharesWitness.conditioned_witness` — the conditioned-law witness.

## Modeling decisions

* The grammar and the laws are the existing witnesses: `CriticalPair.branchOrHalt`,
  `CriticalPair.branchOrHaltLaw` (the rows `(1/2, 1/2)`) and `ConditionedWitness.importLaw` (the
  rows `(3/5, 2/5)`); the rows are written in the `(a, 1 − a)` form and identified with them.
* The shares at the target's expected charges are written out as the family point
  `n_R·Q(p|R)·Γ̄_P(p)/Γ̄_P(R)` with `Γ̄_P(p) = Skeleton.prodChargeAtExpected`.

## Scope

These are witnesses on one hand-built grammar at the unit charge; nothing here is a statement
about every admissible grammar.

## Tags

witness, size tilt, conditioned law, shares, excess, derivation divergence, branch or halt
-/

@[expose] public section

open scoped BigOperators ENNReal Matrix

namespace PricedGrammars

namespace TargetChargeSharesWitness

open Skeleton CriticalPair

/-- The expected charge at the unit charge of the rows `(a, 1 − a)` on "branch or halt" is
`1/(1 − 2a)` when `0 ≤ a` and `2a < 1`. -/
theorem expectedCharge_rows {a : ℝ} (ha : 0 ≤ a) (ha2 : 2 * a < 1) :
    branchOrHalt.expectedCharge branchOrHalt.unitCharge
        (fun _ p => if (p : ℕ) = 0 then a else 1 - a) = fun _ => 1 / (1 - 2 * a) := by
  funext R
  rw [← discountedExpectedCharge_one, ShareScalePathWitness.discountedExpectedCharge_eq
    (fun R p => by fin_cases p <;> simp <;> linarith) (by simpa using ha2)]
  simp

/-- **The recast-law witness.** On "branch or halt" at the unit charge, at `Q = (1/2, 1/2)`: `4/5`
lies below the radius of convergence, the size tilt at `4/5` has rows `(1/5, 4/5)` with expected
charge `5/3`, the shares of `Q` at the target's expected charges are `(13/5, 3/5)` against the
target's read shares `(26/25, 24/25)`, the excess is `3/5`, equal to the difference
`ρ(M_Q) − ρ(M_P)` of the spectral radii of the mean matrices of `Q` and of the target `P`, and the
derivation divergence of the target from `Q` is `(5/3) ln(4/5) + ln 2`. -/
theorem recast_witness :
    ENNReal.ofReal (4 / 5) < branchOrHalt.sizeWall
      (fun _ p => if (p : ℕ) = 0 then (1 / 2 : ℝ) else 1 - 1 / 2) () ∧
    branchOrHalt.sizeTiltRows (fun _ p => if (p : ℕ) = 0 then (1 / 2 : ℝ) else 1 - 1 / 2)
        (4 / 5) =
      ((fun _ p => if (p : ℕ) = 0 then (1 / 5 : ℝ) else 1 - 1 / 5) : branchOrHalt.ProdFun) ∧
    branchOrHalt.expectedCharge branchOrHalt.unitCharge
        (fun _ p => if (p : ℕ) = 0 then (1 / 5 : ℝ) else 1 - 1 / 5) () = 5 / 3 ∧
    (∀ p : branchOrHalt.Production (),
      (branchOrHalt.n () : ℝ) * (if (p : ℕ) = 0 then (1 / 2 : ℝ) else 1 - 1 / 2) *
          branchOrHalt.prodChargeAtExpected branchOrHalt.unitCharge
            (fun _ p => if (p : ℕ) = 0 then (1 / 5 : ℝ) else 1 - 1 / 5) () p /
          branchOrHalt.expectedCharge branchOrHalt.unitCharge
            (fun _ p => if (p : ℕ) = 0 then (1 / 5 : ℝ) else 1 - 1 / 5) () =
        if (p : ℕ) = 0 then 13 / 5 else 3 / 5) ∧
    (∀ p : branchOrHalt.Production (),
      branchOrHalt.chartInv branchOrHalt.unitCharge
          (fun _ p => if (p : ℕ) = 0 then (1 / 5 : ℝ) else 1 - 1 / 5) () p =
        if (p : ℕ) = 0 then 26 / 25 else 24 / 25) ∧
    branchOrHalt.shareScale (fun R p => (branchOrHalt.n R : ℝ) *
        (if (p : ℕ) = 0 then (1 / 2 : ℝ) else 1 - 1 / 2) *
        branchOrHalt.prodChargeAtExpected branchOrHalt.unitCharge
          (fun _ p => if (p : ℕ) = 0 then (1 / 5 : ℝ) else 1 - 1 / 5) R p /
        branchOrHalt.expectedCharge branchOrHalt.unitCharge
          (fun _ p => if (p : ℕ) = 0 then (1 / 5 : ℝ) else 1 - 1 / 5) R) () - 1 = 3 / 5 ∧
    (branchOrHalt.meanMatrix
        (fun _ p => if (p : ℕ) = 0 then (1 / 2 : ℝ) else 1 - 1 / 2)).realRadius -
      (branchOrHalt.meanMatrix
        (fun _ p => if (p : ℕ) = 0 then (1 / 5 : ℝ) else 1 - 1 / 5)).realRadius = 3 / 5 ∧
    VisitKL.treeDivergence branchOrHalt ()
        (fun _ p => if (p : ℕ) = 0 then (1 / 5 : ℝ) else 1 - 1 / 5)
        (fun _ p => if (p : ℕ) = 0 then (1 / 2 : ℝ) else 1 - 1 / 2) =
      5 / 3 * Real.log (4 / 5) + Real.log 2 := by
  have hL : (fun (_ : Unit) (p : branchOrHalt.Production ()) =>
      if (p : ℕ) = 0 then (1 / 2 : ℝ) else 1 - 1 / 2) = branchOrHaltLaw := by
    funext R p
    split_ifs <;> norm_num
  obtain ⟨-, hwall, -, hZ, h0, h1, -, -, hsize, -⟩ := SizeTargetWitness.criticalWitness_sizeTarget
  have hlt : ENNReal.ofReal (4 / 5) < branchOrHalt.sizeWall branchOrHaltLaw () := by
    rw [hwall]
    exact ENNReal.ofReal_lt_one.2 (by norm_num)
  have htilt : branchOrHalt.sizeTiltRows branchOrHaltLaw (4 / 5) =
      ((fun _ p => if (p : ℕ) = 0 then (1 / 5 : ℝ) else 1 - 1 / 5) : branchOrHalt.ProdFun) := by
    funext R p
    fin_cases R
    fin_cases p
    · simpa using h0
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, if_false]
      rw [h1]
      norm_num
  have hΓ := expectedCharge_rows (a := 1 / 5) (by norm_num) (by norm_num)
  have hΓ' : branchOrHalt.expectedCharge branchOrHalt.unitCharge
      (fun _ p => if (p : ℕ) = 0 then (1 / 5 : ℝ) else 1 - 1 / 5) = fun _ => 5 / 3 := by
    rw [hΓ]
    norm_num
  refine ⟨hL ▸ hlt, hL ▸ htilt, by rw [hΓ'], fun p => ?_, fun p => ?_, ?_, ?_, ?_⟩
  · simp only [prodChargeAtExpected, hΓ']
    fin_cases p
    · refine (LawFamilyWitness.branchOrHalt_family_zero
        (fun _ p => if (p : ℕ) = 0 then (1 / 2 : ℝ) else 1 - 1 / 2) (5 / 3)).trans ?_
      norm_num
    · refine (LawFamilyWitness.branchOrHalt_family_one
        (fun _ p => if (p : ℕ) = 0 then (1 / 2 : ℝ) else 1 - 1 / 2) (5 / 3)).trans ?_
      norm_num
  · rw [chartInv_apply]
    simp only [prodChargeAtExpected, hΓ']
    fin_cases p
    · refine (LawFamilyWitness.branchOrHalt_family_zero
        (fun _ p => if (p : ℕ) = 0 then (1 / 5 : ℝ) else 1 - 1 / 5) (5 / 3)).trans ?_
      norm_num
    · refine (LawFamilyWitness.branchOrHalt_family_one
        (fun _ p => if (p : ℕ) = 0 then (1 / 5 : ℝ) else 1 - 1 / 5) (5 / 3)).trans ?_
      norm_num
  · simp only [prodChargeAtExpected, hΓ']
    rw [LawFamilyWitness.branchOrHalt_shareScale _ _ (by norm_num)]
    norm_num
  · rw [NaturalDomainWitness.realRadius_branchOrHalt_rows (by norm_num),
      NaturalDomainWitness.realRadius_branchOrHalt_rows (by norm_num)]
    norm_num
  · have hpos : branchOrHalt.IsPositiveLaw branchOrHaltLaw := isPositiveLaw_branchOrHaltLaw
    have h := (treeDivergence_sizeTiltRows branchOrHalt branchOrHalt_productive branchOrHaltLaw
      hpos () (4 / 5) (by norm_num) hlt).2.2
    rw [htilt, hsize, hZ, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by norm_num)] at h
    rw [hL, h, one_div, Real.log_inv]
    ring

/-- **The conditioned-law witness.** On "branch or halt" at the unit charge, at `Q = (3/5, 2/5)`:
the finishing probability is `2/3`, the law conditioned on finishing has rows `(2/5, 3/5)` with
expected charge `5`, the shares of `Q` at the target's expected charges are `(66/25, 4/25)` against
the target's read shares `(44/25, 6/25)`, the excess is `2/5`, equal to the difference
`ρ(M_Q) − ρ(M_P)` of the spectral radii of the mean matrices of `Q` and of the target `P`, and the
derivation divergence of the target from `Q` is `ln(3/2)`. -/
theorem conditioned_witness :
    branchOrHalt.extinctionVector
        (fun _ p => if (p : ℕ) = 0 then (3 / 5 : ℝ) else 1 - 3 / 5) () = 2 / 3 ∧
    branchOrHalt.extinctionDualRows
        (fun _ p => if (p : ℕ) = 0 then (3 / 5 : ℝ) else 1 - 3 / 5) =
      ((fun _ p => if (p : ℕ) = 0 then (2 / 5 : ℝ) else 1 - 2 / 5) : branchOrHalt.ProdFun) ∧
    branchOrHalt.expectedCharge branchOrHalt.unitCharge
        (fun _ p => if (p : ℕ) = 0 then (2 / 5 : ℝ) else 1 - 2 / 5) () = 5 ∧
    (∀ p : branchOrHalt.Production (),
      (branchOrHalt.n () : ℝ) * (if (p : ℕ) = 0 then (3 / 5 : ℝ) else 1 - 3 / 5) *
          branchOrHalt.prodChargeAtExpected branchOrHalt.unitCharge
            (fun _ p => if (p : ℕ) = 0 then (2 / 5 : ℝ) else 1 - 2 / 5) () p /
          branchOrHalt.expectedCharge branchOrHalt.unitCharge
            (fun _ p => if (p : ℕ) = 0 then (2 / 5 : ℝ) else 1 - 2 / 5) () =
        if (p : ℕ) = 0 then 66 / 25 else 4 / 25) ∧
    (∀ p : branchOrHalt.Production (),
      branchOrHalt.chartInv branchOrHalt.unitCharge
          (fun _ p => if (p : ℕ) = 0 then (2 / 5 : ℝ) else 1 - 2 / 5) () p =
        if (p : ℕ) = 0 then 44 / 25 else 6 / 25) ∧
    branchOrHalt.shareScale (fun R p => (branchOrHalt.n R : ℝ) *
        (if (p : ℕ) = 0 then (3 / 5 : ℝ) else 1 - 3 / 5) *
        branchOrHalt.prodChargeAtExpected branchOrHalt.unitCharge
          (fun _ p => if (p : ℕ) = 0 then (2 / 5 : ℝ) else 1 - 2 / 5) R p /
        branchOrHalt.expectedCharge branchOrHalt.unitCharge
          (fun _ p => if (p : ℕ) = 0 then (2 / 5 : ℝ) else 1 - 2 / 5) R) () - 1 = 2 / 5 ∧
    (branchOrHalt.meanMatrix
        (fun _ p => if (p : ℕ) = 0 then (3 / 5 : ℝ) else 1 - 3 / 5)).realRadius -
      (branchOrHalt.meanMatrix
        (fun _ p => if (p : ℕ) = 0 then (2 / 5 : ℝ) else 1 - 2 / 5)).realRadius = 2 / 5 ∧
    VisitKL.treeDivergence branchOrHalt ()
        (fun _ p => if (p : ℕ) = 0 then (2 / 5 : ℝ) else 1 - 2 / 5)
        (fun _ p => if (p : ℕ) = 0 then (3 / 5 : ℝ) else 1 - 3 / 5) =
      Real.log (3 / 2) := by
  have hL : (fun (_ : Unit) (p : branchOrHalt.Production ()) =>
      if (p : ℕ) = 0 then (3 / 5 : ℝ) else 1 - 3 / 5) = ConditionedWitness.importLaw := by
    funext R p
    split_ifs <;> norm_num
  have hdual : branchOrHalt.extinctionDualRows ConditionedWitness.importLaw =
      ((fun _ p => if (p : ℕ) = 0 then (2 / 5 : ℝ) else 1 - 2 / 5) : branchOrHalt.ProdFun) := by
    funext R p
    fin_cases R
    fin_cases p
    · simpa using ConditionedWitness.import_extinctionDualRows_zero
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, if_false]
      rw [ConditionedWitness.import_extinctionDualRows_one]
      norm_num
  have hΓ := expectedCharge_rows (a := 2 / 5) (by norm_num) (by norm_num)
  have hΓ' : branchOrHalt.expectedCharge branchOrHalt.unitCharge
      (fun _ p => if (p : ℕ) = 0 then (2 / 5 : ℝ) else 1 - 2 / 5) = fun _ => 5 := by
    rw [hΓ]
    norm_num
  refine ⟨hL ▸ ConditionedWitness.import_extinctionVector, hL ▸ hdual, by rw [hΓ'],
    fun p => ?_, fun p => ?_, ?_, ?_, ?_⟩
  · simp only [prodChargeAtExpected, hΓ']
    fin_cases p
    · refine (LawFamilyWitness.branchOrHalt_family_zero
        (fun _ p => if (p : ℕ) = 0 then (3 / 5 : ℝ) else 1 - 3 / 5) 5).trans ?_
      norm_num
    · refine (LawFamilyWitness.branchOrHalt_family_one
        (fun _ p => if (p : ℕ) = 0 then (3 / 5 : ℝ) else 1 - 3 / 5) 5).trans ?_
      norm_num
  · rw [chartInv_apply]
    simp only [prodChargeAtExpected, hΓ']
    fin_cases p
    · refine (LawFamilyWitness.branchOrHalt_family_zero
        (fun _ p => if (p : ℕ) = 0 then (2 / 5 : ℝ) else 1 - 2 / 5) 5).trans ?_
      norm_num
    · refine (LawFamilyWitness.branchOrHalt_family_one
        (fun _ p => if (p : ℕ) = 0 then (2 / 5 : ℝ) else 1 - 2 / 5) 5).trans ?_
      norm_num
  · simp only [prodChargeAtExpected, hΓ']
    rw [LawFamilyWitness.branchOrHalt_shareScale _ _ (by norm_num)]
    norm_num
  · rw [NaturalDomainWitness.realRadius_branchOrHalt_rows (by norm_num),
      NaturalDomainWitness.realRadius_branchOrHalt_rows (by norm_num)]
    norm_num
  · have hq : 0 < branchOrHalt.extinctionVector ConditionedWitness.importLaw () := by
      rw [ConditionedWitness.import_extinctionVector]
      norm_num
    have h := (treeDivergence_extinctionDualRows branchOrHalt
      ConditionedWitness.importLaw ConditionedWitness.isProperLaw_importLaw () hq).2
    rw [hdual, ConditionedWitness.import_extinctionVector] at h
    rw [hL, h, ← Real.log_inv]
    norm_num

end TargetChargeSharesWitness

end PricedGrammars
