/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Chart
public import PricedGrammars.Countable.Components
public import PricedGrammars.Countable.InexactnessResidual
public import PricedGrammars.Countable.ShareTransferMonotonicity
public import PricedGrammars.Witness.CountablePhantomShareWitness
import PricedGrammars.Countable.FixedPointExactFiniteRules
import PricedGrammars.Countable.LeastFixedPoint
import PricedGrammars.Countable.ProductiveRestriction

/-!
# The phantom production against the injective chart, the dearer receiver and the residual

On the phantom skeleton `R → a | ⟨D⟩`, `D → ⟨D⟩`
(`CountableSkeleton.PhantomShareWitness.phantomSkeleton`) at the unit charge, every share profile
has least fixed point `∞` at `D` and `1/sp(a)` at `R`, so its chart is `1` at `a` and `0` at the
phantom `⟨D⟩`, whatever the profile. The skeleton has finitely many rules (so the well-founded
class), a charge floor, the positive rule floor (RF) at every profile, and is not productive. Each
of the three refutations below states every hypothesis of a statement proved on productive skeletons
as it holds here, and refutes that statement's conclusion.

## Main results

* `chart_eq_of_isShareProfile` — the chart of every share profile is `1` at `a`, `0` at `⟨D⟩`
  and `0` at `D`.
* `phantomSkeleton_chart_not_injective` — the statement that on a skeleton of the well-founded
  class at a positive charge the chart is injective on the profiles with (RF) fails: the profiles
  `(1/2, 1/2)` and `(1/4, 3/4)` at `R` have one chart.
* `phantomSkeleton_receiver_not_drawn_more` — the statement that on finitely many rules, at a share
  profile with (RF), a transfer of share toward the dearer production draws the receiver more fails:
  the receiver `⟨D⟩` is dearer (`γ_Γ̄ = ∞`) and is drawn with probability `0` before and after.
* `phantomSkeleton_inexactnessResidual_ne_zero` — the statement that under a charge floor the
  inexactness residual from a start is zero exactly when the profile is exact on the rules the
  start reaches fails: the profile `(1/2, 1/2)` is exact, yet the residual from `R` is at least
  `1/2` (the read-off gives the phantom the share `0`, the profile `1/2`).

## Modeling decisions

* The skeleton and the profile `(1/2, 1/2)` are those of the module
  `PricedGrammars.Witness.CountablePhantomShareWitness`; `transferShares` is the profile
  `(1/4, 3/4)` at `R`, reached from it by the transfer of `1/4` from `a` to `⟨D⟩`.

## Scope

This module is a witness: one hand-built skeleton, not productive; nothing here is a result about
every admissible grammar. Each refuted statement is proved in this library with a productive
skeleton among its hypotheses (`CountableSkeleton.eq_of_chart_eq_of_isClassWF`,
`CountableSkeleton.IsShareTransfer.selfCompensation_of_finite_of_lt`,
`CountableSkeleton.inexactnessResidual_eq_zero_iff`).

## Tags

witness, countable skeleton, phantom production, chart, share transfer, inexactness residual
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace PhantomReceiverWitness

open PhantomShareWitness

/-- **The shares after the transfer**: `(1/4, 3/4)` at `R` (`1/4` at `a`), `1` at `D`. -/
def transferShares : ∀ R, phantomSkeleton.Production R → ℝ≥0∞
  | false => fun (b : Bool) => if b then 2⁻¹ + 4⁻¹ else 2⁻¹ - 4⁻¹
  | true => fun _ => 1

/-- `1/4 < 1/2` in `[0, ∞]`. -/
theorem inv_four_lt_inv_two : (4⁻¹ : ℝ≥0∞) < 2⁻¹ :=
  ENNReal.inv_lt_inv.2 (by norm_num)

/-- **The transfer of `1/4` from `a` to `⟨D⟩` at `R`** on the phantom skeleton takes the shares
`(1/2, 1/2)` at `R` to `transferShares`. -/
theorem isShareTransfer_transferShares :
    phantomSkeleton.IsShareTransfer halfShares transferShares (R := false) true false 4⁻¹ where
  ne := Bool.true_eq_false.mp.mt (by simp)
  pos := by simp
  lt_giver := by simpa [halfShares] using inv_four_lt_inv_two
  receiver := by simp [halfShares, transferShares]
  giver := by simp [halfShares, transferShares]
  row_eq T hT r := by
    have : T = true := by simpa using hT
    subst this
    simp [halfShares, transferShares]
  rival_eq r h1 h2 := by cases r <;> simp_all

/-- `transferShares` is a share profile of the phantom skeleton. -/
theorem isShareProfile_transferShares : phantomSkeleton.IsShareProfile transferShares :=
  isShareTransfer_transferShares.isShareProfile isShareProfile_halfShares

/-- The positive rule floor (RF) at every share profile of the phantom skeleton, at the unit charge.
-/
theorem hasPositiveRuleFloor_of_isShareProfile {sp : ∀ R, phantomSkeleton.Production R → ℝ≥0∞}
    (hsp : phantomSkeleton.IsShareProfile sp) :
    phantomSkeleton.HasPositiveRuleFloor phantomSkeleton.unitCharge sp :=
  hasPositiveRuleFloor_of_hasFiniteProductions (G := phantomSkeleton)
    (fun v => match v with
      | false => inferInstanceAs (Finite Bool)
      | true => inferInstanceAs (Finite Unit))
    phantomSkeleton.isPositiveCharge_unitCharge
    (fun R p => (hsp.1 R p).2)

/-- At every share profile of the phantom skeleton, at the unit charge, the least fixed point is `∞`
at `D`. -/
theorem chargedLfp_true_of_isShareProfile {sp : ∀ R, phantomSkeleton.Production R → ℝ≥0∞}
    (hsp : phantomSkeleton.IsShareProfile sp) :
    phantomSkeleton.chargedLfp phantomSkeleton.unitCharge sp true = ⊤ :=
  (chargedLfp_eq_top_iff_not_isProductive hsp.1 hasChargeFloor_unitCharge
    (fun R => (hsp.2 R).le)).2 not_isProductive_true

/-- At every share profile of the phantom skeleton the production charge of the phantom `⟨D⟩` at the
unit charge and the least fixed point is `∞`. -/
theorem prodCharge_phantom_of_isShareProfile {sp : ∀ R, phantomSkeleton.Production R → ℝ≥0∞}
    (hsp : phantomSkeleton.IsShareProfile sp) :
    phantomSkeleton.prodCharge phantomSkeleton.unitCharge
      (phantomSkeleton.chargedLfp phantomSkeleton.unitCharge sp) (R := false) true = ⊤ := by
  rw [prodCharge_false_true, chargedLfp_true_of_isShareProfile hsp, add_top]

/-- **The chart of every share profile of the phantom skeleton at the unit charge**: `1` at `a`, `0`
at the phantom `⟨D⟩` and `0` at `D`. -/
theorem chart_eq_of_isShareProfile {sp : ∀ R, phantomSkeleton.Production R → ℝ≥0∞}
    (hsp : phantomSkeleton.IsShareProfile sp) :
    phantomSkeleton.chart phantomSkeleton.unitCharge sp =
      fun v (b : phantomSkeleton.Production v) =>
        match v, b with
        | false, false => 1
        | false, true => 0
        | true, _ => 0 := by
  set x := phantomSkeleton.chargedLfp phantomSkeleton.unitCharge sp with hx
  have hD : x true = ⊤ := chargedLfp_true_of_isShareProfile hsp
  have ha0 : sp false false ≠ 0 := (hsp.1 false false).1.ne'
  have hat : sp false false ≠ ⊤ := (hsp.1 false false).2
  have hR : x false = (sp false false)⁻¹ := by
    have h := congrFun (chargedPhiAtShares_chargedLfp phantomSkeleton.unitCharge sp) false
    rw [← hx, chargedPhiAtShares_apply, tsum_false, prodCharge_false_false, prodCharge_false_true,
      hD, add_top, ENNReal.div_top, add_zero, div_one] at h
    exact h.symm
  funext v b
  cases v
  · cases b
    · change sp false false * x false / phantomSkeleton.prodCharge phantomSkeleton.unitCharge x
        (R := false) false = 1
      rw [prodCharge_false_false, div_one, hR, ENNReal.mul_inv_cancel ha0 hat]
    · change sp false true * x false / phantomSkeleton.prodCharge phantomSkeleton.unitCharge x
        (R := false) true = 0
      rw [prodCharge_false_true, hD, add_top, ENNReal.div_top]
  · change sp true b * x true / phantomSkeleton.prodCharge phantomSkeleton.unitCharge x b = 0
    rw [prodCharge_true, hD, add_top, ENNReal.div_top]

/-- **The injective chart needs a productive skeleton**: the phantom skeleton is in the well-founded
class, its unit charge is positive, and at that charge the two share profiles `(1/2, 1/2)` and
`(1/4, 3/4)` at `R` have the positive rule floor (RF) and one chart, and they differ. -/
theorem phantomSkeleton_chart_not_injective :
    ¬ phantomSkeleton.Productive ∧ phantomSkeleton.IsClassWF ∧
      phantomSkeleton.IsPositiveCharge phantomSkeleton.unitCharge ∧
      ¬ ∀ sp₁ sp₂, phantomSkeleton.IsShareProfile sp₁ → phantomSkeleton.IsShareProfile sp₂ →
        phantomSkeleton.HasPositiveRuleFloor phantomSkeleton.unitCharge sp₁ →
        phantomSkeleton.HasPositiveRuleFloor phantomSkeleton.unitCharge sp₂ →
        phantomSkeleton.chart phantomSkeleton.unitCharge sp₁ =
          phantomSkeleton.chart phantomSkeleton.unitCharge sp₂ → sp₁ = sp₂ := by
  refine ⟨fun h => not_isProductive_true (h true), isClassWF_of_finite phantomSkeleton,
    phantomSkeleton.isPositiveCharge_unitCharge, fun h => ?_⟩
  have heq := h halfShares transferShares isShareProfile_halfShares isShareProfile_transferShares
    (hasPositiveRuleFloor_of_isShareProfile isShareProfile_halfShares)
    (hasPositiveRuleFloor_of_isShareProfile isShareProfile_transferShares)
    ((chart_eq_of_isShareProfile isShareProfile_halfShares).trans
      (chart_eq_of_isShareProfile isShareProfile_transferShares).symm)
  have h1 := congrFun (congrFun heq false) true
  have h2 := isShareTransfer_transferShares.receiver
  rw [← h1] at h2
  have h3 : (2⁻¹ : ℝ≥0∞) = 2⁻¹ + 4⁻¹ := by simpa [halfShares] using h2
  have h4 : (4⁻¹ : ℝ≥0∞) = 0 := by
    have := (ENNReal.add_right_inj (a := 2⁻¹) (by simp)).1 (h3.symm.trans (add_zero _).symm)
    exact this
  simp at h4

/-- **The dearer receiver needs a productive skeleton**: on the phantom skeleton (finitely many
rules, not productive) at the unit charge and the share profile `(1/2, 1/2)` with the positive rule
floor (RF), the transfer of `1/4` from `a` to the phantom `⟨D⟩`, which gives `transferShares`, goes
toward the dearer production (`γ_Γ̄(a) = 1 < γ_Γ̄(⟨D⟩) = ∞`), and the receiver is not drawn more: it
is drawn with probability `0` before and after (`chart_eq_of_isShareProfile`). -/
theorem phantomSkeleton_receiver_not_drawn_more :
    ¬ phantomSkeleton.Productive ∧ phantomSkeleton.IsShareProfile halfShares ∧
      phantomSkeleton.HasPositiveRuleFloor phantomSkeleton.unitCharge halfShares ∧
      phantomSkeleton.IsShareTransfer halfShares transferShares (R := false) true false 4⁻¹ ∧
      phantomSkeleton.prodCharge phantomSkeleton.unitCharge
          (phantomSkeleton.chargedLfp phantomSkeleton.unitCharge halfShares) (R := false) false <
        phantomSkeleton.prodCharge phantomSkeleton.unitCharge
          (phantomSkeleton.chargedLfp phantomSkeleton.unitCharge halfShares) (R := false) true ∧
      ¬ phantomSkeleton.pricingOutput phantomSkeleton.unitCharge halfShares
          (phantomSkeleton.chargedLfp phantomSkeleton.unitCharge halfShares) false true <
        phantomSkeleton.pricingOutput phantomSkeleton.unitCharge transferShares
          (phantomSkeleton.chargedLfp phantomSkeleton.unitCharge transferShares) false true := by
  refine ⟨fun h => not_isProductive_true (h true), isShareProfile_halfShares,
    hasPositiveRuleFloor_of_isShareProfile isShareProfile_halfShares,
    isShareTransfer_transferShares, ?_, ?_⟩
  · rw [prodCharge_false_false, prodCharge_phantom_of_isShareProfile isShareProfile_halfShares]
    exact ENNReal.one_lt_top
  · have h1 := congrFun (congrFun (chart_eq_of_isShareProfile isShareProfile_halfShares) false) true
    have h2 := congrFun (congrFun (chart_eq_of_isShareProfile isShareProfile_transferShares)
      false) true
    rw [chart_apply] at h1 h2
    rw [h1, h2]
    exact lt_irrefl 0

/-- **The residual's reading needs a productive skeleton**: on the phantom skeleton, which is not
productive, under the unit charge (a charge floor) the share profile `(1/2, 1/2)` is exact at every
rule that `R` reaches, yet the inexactness residual from `R` is at least `1/2`. -/
theorem phantomSkeleton_inexactnessResidual_ne_zero :
    ¬ phantomSkeleton.Productive ∧ phantomSkeleton.HasChargeFloor phantomSkeleton.unitCharge ∧
      phantomSkeleton.IsShareProfile halfShares ∧
      (∀ R, phantomSkeleton.Reach false R →
        phantomSkeleton.harmonicPart phantomSkeleton.unitCharge halfShares
          (phantomSkeleton.chargedLfp phantomSkeleton.unitCharge halfShares) R = 0) ∧
      2⁻¹ ≤ phantomSkeleton.inexactnessResidual phantomSkeleton.unitCharge halfShares false ∧
      ¬ (phantomSkeleton.inexactnessResidual phantomSkeleton.unitCharge halfShares false = 0 ↔
        ∀ R, phantomSkeleton.Reach false R →
          phantomSkeleton.harmonicPart phantomSkeleton.unitCharge halfShares
            (phantomSkeleton.chargedLfp phantomSkeleton.unitCharge halfShares) R = 0) := by
  have hex : phantomSkeleton.IsExactProfile phantomSkeleton.unitCharge halfShares :=
    CountableSkeleton.isExactProfile_of_finite_of_isPositiveCharge
      phantomSkeleton.isPositiveCharge_unitCharge isShareProfile_halfShares.1 (fun R =>
        (isShareProfile_halfShares.2 R).le)
  have hharm : ∀ R, phantomSkeleton.Reach false R →
      phantomSkeleton.harmonicPart phantomSkeleton.unitCharge halfShares
        (phantomSkeleton.chargedLfp phantomSkeleton.unitCharge halfShares) R = 0 :=
    fun R _ => congrFun hex R
  have hread : phantomSkeleton.readOffPricedLaw phantomSkeleton.unitCharge halfShares false true =
      0 := by
    rw [readOffPricedLaw, pricingOutput_apply,
      prodCharge_phantom_of_isShareProfile isShareProfile_halfShares, ENNReal.div_top, zero_mul,
      ENNReal.zero_div]
  have hres : 2⁻¹ ≤ phantomSkeleton.inexactnessResidual phantomSkeleton.unitCharge halfShares
      false := by
    have hkl := InformationTheory.klTerm_le_discDiv
      (phantomSkeleton.readOffPricedLaw phantomSkeleton.unitCharge halfShares false)
      (halfShares false) true
    rw [hread] at hkl
    have hk : InformationTheory.klTerm (0 : ℝ≥0∞).toReal (halfShares false true).toReal = 2⁻¹ := by
      simp [InformationTheory.klTerm, halfShares]
    rw [hk] at hkl
    have hg : 1 ≤ (phantomSkeleton.meanMatrix (phantomSkeleton.pricingOutput
        phantomSkeleton.unitCharge halfShares
        (phantomSkeleton.chargedLfp phantomSkeleton.unitCharge halfShares))).green false false := by
      rw [NonnegKernel.green]
      refine le_trans ?_ (ENNReal.le_tsum 0)
      simp
    calc (2⁻¹ : ℝ≥0∞) ≤ 1 * InformationTheory.discDiv
          (phantomSkeleton.readOffPricedLaw phantomSkeleton.unitCharge halfShares false)
          (halfShares false) := by rw [one_mul]; exact hkl
      _ ≤ _ := by
        rw [inexactnessResidual]
        exact le_trans (by gcongr) (ENNReal.le_tsum false)
  refine ⟨fun h => not_isProductive_true (h true), hasChargeFloor_unitCharge,
    isShareProfile_halfShares, hharm, hres, fun h => ?_⟩
  have h0 := h.2 hharm
  rw [h0] at hres
  simp at hres

end PhantomReceiverWitness

end CountableSkeleton

end PricedGrammars

end
