/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableComputablePresentationWitness
import Mathlib.Computability.Halting
import PricedGrammars.Classical.Computability.PrimrecElementary
import PricedGrammars.Countable.ComputablePricing
import PricedGrammars.Countable.PassStopHarmonicRay
import PricedGrammars.Countable.ProductiveRestriction
import PricedGrammars.Witness.CountableExactnessHaltingWitness

/-!
# Witness: exactness is neither semi-decidable nor co-semi-decidable, and the sides it costs

On the pass/stop chain `R_n → a | ⟨R_{n+1}⟩` at the unit charge, presented computably, the event
shares of the stages by which a code has halted on `n` form a share profile exact iff the code
halts, and those of the stages before the halt one exact iff it does not
(`CountableSkeleton.ExactnessHaltingWitness.exactness_undecidable`,
`CountableSkeleton.ExactnessHaltingWitness.exactness_not_halted_undecidable`). Put together over
the pairs of a Boolean and a code, they are one computable row of share profiles on which
exactness is neither recursively enumerable nor co-recursively enumerable: a machine can neither
confirm nor refute exactness on that one family.

On the first family alone the skeleton is productive and the unit charge has a floor, so the solved
charge is computable (`CountableSkeleton.ComputablePresentation.isComputable_chargedLfp`); the
expected charge of the pricing output then cannot be upper semicomputable, and the solved charge
minus it — the harmonic part — cannot be lower semicomputable: either would make "the code does not
halt" recursively enumerable, through "the harmonic part is positive at some rule". Under these
hypotheses the expected charge is lower semicomputable
(`CountableSkeleton.ComputablePresentation.isLowerSemicomputable_expectedCharge_pricingOutput`) and
the solved charge minus it is upper semicomputable
(`CountableSkeleton.ComputablePresentation.isUpperSemicomputable_chargedLfp_sub_expectedCharge`), so
each of the two is approached from one side only on this family.

## Main definitions

* `CountableSkeleton.ExactnessHaltingWitness.haltingEvents` — over a Boolean and a code, the
  stages by which the code has halted (at `true`) or the stages before the halt (at `false`).

## Main results

* `CountableSkeleton.ExactnessHaltingWitness.exactness_not_rePred_not_rePred_not` — at the events
  `haltingEvents`: a computable row, a share profile for every pair, and exactness is neither
  recursively enumerable nor is its negation.
* `CountableSkeleton.ExactnessHaltingWitness.harmonicPart_eq_chargedLfp_sub_expectedCharge` — on
  the first family the harmonic part is the solved charge minus the expected charge of the
  pricing output, at every rule.
* `ExactnessHaltingWitness.not_isLowerSemicomputable_chargedLfp_sub_expectedCharge` — on the
  first family, the solved charge minus the expected charge is not lower semicomputable
  as a family over the codes and the rules.
* `CountableSkeleton.ExactnessHaltingWitness.not_isUpperSemicomputable_expectedCharge` — on the
  first family, the expected charge of the pricing output is not upper semicomputable as a family
  over the codes and the rules.

## Modeling decisions

* **One family.** The parameter of the presentation is `Bool × Code`; the Boolean selects the
  events of halting or the events before the halt, so both reductions live on one computable row.
* **Hypotheses as data.** The second pair of statements is on the family of
  `exactness_undecidable`: the presented pass/stop chain (productive,
  `CountableSkeleton.passStop_productive`), the unit charge (a charge floor) and a
  share profile that is a computable row.
* **The reduction** reads "the harmonic part is positive at some rule" from a lower
  semicomputable family through its supremum over the rules
  (`ENNReal.IsLowerSemicomputable.iSup`, `ENNReal.isLowerSemicomputable_iff_rePred`) and meets
  Mathlib's `ComputablePred.halting_problem_not_re`.

## Scope

This module is a witness: one presented skeleton, one charge and families of share profiles over
the codes; nothing here is a result about every admissible grammar. No level of the arithmetical
hierarchy is stated. Without a charge floor, whether the harmonic part can fail to be upper
semicomputable on a productive skeleton is not treated here.

## Tags

witness, countable skeleton, exact profile, harmonic part, expected charge, computable
presentation, recursively enumerable, halting problem
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Nat.Partrec

namespace PricedGrammars

namespace CountableSkeleton

namespace ExactnessHaltingWitness

open EventChainWitness HaltingChainWitness ComputablePresentationWitness

/-! ### Neither semi-decidable nor co-semi-decidable on one family -/

/-- **The events of halting and of not having halted**, over a Boolean and a code: at `true`, the
stages by which the code has halted on `n`; at `false`, the stages by which it has not. -/
def haltingEvents (n : ℕ) (q : Bool × Code) (t : ℕ) : Bool :=
  bif q.1 then halted q.2 n t else !halted q.2 n t

/-- The halting events are computable in the pair and the step. -/
theorem computable₂_haltingEvents (n : ℕ) : Computable₂ (haltingEvents n) :=
  (Computable.cond (Computable.fst.comp Computable.fst)
    ((computable₂_halted n).comp (Computable.snd.comp Computable.fst) Computable.snd)
    (Primrec.not.to_comp.comp ((computable₂_halted n).comp (Computable.snd.comp Computable.fst)
      Computable.snd))).to₂

/-- The event shares of the pass/stop chain at the halting events are exact at the unit charge
exactly when the flag agrees with the halting of the code on `n`. -/
theorem isExactProfile_haltingEvents_iff (n : ℕ) (q : Bool × Code) :
    passStop.IsExactProfile passStop.unitCharge (eventShares (haltingEvents n q)) ↔
      (q.1 = true ↔ (q.2.eval n).Dom) := by
  obtain ⟨b, c⟩ := q
  cases b
  · exact ((exactness_not_halted_undecidable n).2.2.1 c).trans (by simp)
  · exact ((exactness_undecidable n).2.2.1 c).trans (by simp)

/-- **Exactness can be neither confirmed nor refuted by a machine on one family**: over the pairs
of a Boolean and a code, the event shares at `haltingEvents` are a computable row of the
presented pass/stop chain, each a share profile, and exactness at the unit charge is not
recursively enumerable, nor is its negation, as a predicate of the pair. -/
theorem exactness_not_rePred_not_rePred_not (n : ℕ) :
    (passStopComputablePresentation (Bool × Code)).IsComputableRow
        (fun q k b ↦ eventShares (haltingEvents n q) k b) ∧
    (∀ q, passStop.IsShareProfile (eventShares (haltingEvents n q))) ∧
    ¬ REPred (fun q : Bool × Code ↦
        passStop.IsExactProfile passStop.unitCharge (eventShares (haltingEvents n q))) ∧
    ¬ REPred (fun q : Bool × Code ↦
        ¬ passStop.IsExactProfile passStop.unitCharge (eventShares (haltingEvents n q))) := by
  refine ⟨isComputableRow_eventShares (computable₂_haltingEvents n),
    fun q ↦ isShareProfile_eventShares _, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hf : Computable fun c : Code ↦ (false, c) := (Computable.const _).pair Computable.id
    refine ComputablePred.halting_problem_not_re n ?_
    have h' : REPred fun c : Code ↦ passStop.IsExactProfile passStop.unitCharge
        (eventShares (haltingEvents n (false, c))) := by
      unfold REPred at h ⊢
      exact Partrec.comp h hf
    exact h'.of_eq fun c ↦ (isExactProfile_haltingEvents_iff n (false, c)).trans (by simp)
  · have hf : Computable fun c : Code ↦ (true, c) := (Computable.const _).pair Computable.id
    refine ComputablePred.halting_problem_not_re n ?_
    have h' : REPred fun c : Code ↦ ¬ passStop.IsExactProfile passStop.unitCharge
        (eventShares (haltingEvents n (true, c))) := by
      unfold REPred at h ⊢
      exact Partrec.comp h hf
    exact h'.of_eq fun c ↦ not_congr ((isExactProfile_haltingEvents_iff n (true, c)).trans
      (by simp))

/-! ### The expected charge from below only, the harmonic part from above only -/

/-- On the event shares at the stages by which the code has halted on `n`, at the unit charge, the
harmonic part is the solved charge minus the expected charge of the pricing output, at every rule:
the solved charge is finite on the productive pass/stop chain under the unit charge's floor. -/
theorem harmonicPart_eq_chargedLfp_sub_expectedCharge (n : ℕ) (c : Code) (R : ℕ) :
    passStop.harmonicPart passStop.unitCharge (eventShares (halted c n))
        (passStop.chargedLfp passStop.unitCharge (eventShares (halted c n))) R =
      passStop.chargedLfp passStop.unitCharge (eventShares (halted c n)) R -
        passStop.expectedCharge passStop.unitCharge
          (passStop.pricingOutput passStop.unitCharge (eventShares (halted c n))
            (passStop.chargedLfp passStop.unitCharge (eventShares (halted c n)))) R := by
  have hsp := isShareProfile_eventShares (halted c n)
  have hfin : ∀ S, passStop.chargedLfp passStop.unitCharge (eventShares (halted c n)) S ≠ ⊤ :=
    fun S ↦ by
      rw [Ne, chargedLfp_eq_top_iff_not_isProductive hsp.1 hasChargeFloor_unitCharge
        (fun R ↦ (hsp.2 R).le), not_not]
      exact passStop_productive S
  have hadd := congrFun (expectedCharge_add_harmonicPart isPositiveCharge_unitCharge
    hsp.isClosedShareProfile hfin) R
  rw [Pi.add_apply] at hadd
  have hy : passStop.expectedCharge passStop.unitCharge
      (passStop.pricingOutput passStop.unitCharge (eventShares (halted c n))
        (passStop.chargedLfp passStop.unitCharge (eventShares (halted c n)))) R ≠ ⊤ :=
    ne_top_of_le_ne_top (hfin R) (hadd ▸ le_self_add)
  rw [← hadd, ENNReal.add_sub_cancel_left hy]

/-- **The harmonic part is not approached from below**: on the presented pass/stop chain at the
unit charge and the event shares of halting (a computable row of share profiles), the solved
charge minus the expected charge of the pricing output is not lower semicomputable as a family
over the codes and the rules. -/
theorem not_isLowerSemicomputable_chargedLfp_sub_expectedCharge (n : ℕ) :
    ¬ ENNReal.IsLowerSemicomputable fun q : Code × ℕ ↦
      passStop.chargedLfp passStop.unitCharge (eventShares (halted q.1 n)) q.2 -
        passStop.expectedCharge passStop.unitCharge
          (passStop.pricingOutput passStop.unitCharge (eventShares (halted q.1 n))
            (passStop.chargedLfp passStop.unitCharge (eventShares (halted q.1 n)))) q.2 := by
  intro h
  obtain ⟨F, hFdef⟩ : ∃ F : Code → ℕ → ℝ≥0∞, F = fun c R ↦
      passStop.chargedLfp passStop.unitCharge (eventShares (halted c n)) R -
        passStop.expectedCharge passStop.unitCharge
          (passStop.pricingOutput passStop.unitCharge (eventShares (halted c n))
            (passStop.chargedLfp passStop.unitCharge (eventShares (halted c n)))) R :=
    ⟨_, rfl⟩
  have h' : ENNReal.IsLowerSemicomputable fun p : Code × ℕ ↦ F p.1 p.2 := by
    subst hFdef; exact h
  have hS : REPred fun p : Code × (ℕ × ℕ) ↦ ENNReal.ofFracCode (some p.2) < ⨆ R, F p.1 R :=
    ENNReal.isLowerSemicomputable_iff_rePred.1 (ENNReal.IsLowerSemicomputable.iSup h')
  have hre : REPred fun c : Code ↦ ENNReal.ofFracCode (some ((0, 0) : ℕ × ℕ)) < ⨆ R, F c R := by
    obtain ⟨g, hg, hgS⟩ := rePred_iff_exists_computable₂.1 hS
    exact rePred_iff_exists_computable₂.2 ⟨fun c k ↦ g (c, (0, 0)) k,
      hg.comp (Computable.fst.pair (Computable.const _)) Computable.snd,
      fun c ↦ hgS (c, (0, 0))⟩
  have hkey : ∀ c : Code, ENNReal.ofFracCode (some ((0, 0) : ℕ × ℕ)) < ⨆ R, F c R ↔
      ¬ passStop.IsExactProfile passStop.unitCharge (eventShares (halted c n)) := by
    intro c
    have h0 : ENNReal.ofFracCode (some ((0, 0) : ℕ × ℕ)) = 0 := by
      rw [ENNReal.ofFracCode_some]; simp
    have hFc : ∀ R, F c R = passStop.harmonicPart passStop.unitCharge (eventShares (halted c n))
        (passStop.chargedLfp passStop.unitCharge (eventShares (halted c n))) R :=
      fun R ↦ by rw [hFdef]; exact (harmonicPart_eq_chargedLfp_sub_expectedCharge n c R).symm
    rw [h0, IsExactProfile, IsExactAt, lt_iSup_iff, funext_iff]
    simp only [hFc, Pi.zero_apply, pos_iff_ne_zero, not_forall]
  refine ComputablePred.halting_problem_not_re n (hre.of_eq fun c ↦ ?_)
  rw [hkey c, (exactness_undecidable n).2.2.1 c]

/-- **The expected charge is not approached from above**: on the presented pass/stop chain at the
unit charge and the event shares of halting (a computable row of share profiles), the expected
charge of the pricing output at the solved charge is not upper semicomputable as a family over
the codes and the rules. -/
theorem not_isUpperSemicomputable_expectedCharge (n : ℕ) :
    ¬ ENNReal.IsUpperSemicomputable fun q : Code × ℕ ↦
      passStop.expectedCharge passStop.unitCharge
        (passStop.pricingOutput passStop.unitCharge (eventShares (halted q.1 n))
          (passStop.chargedLfp passStop.unitCharge (eventShares (halted q.1 n)))) q.2 := by
  intro h
  have hx := (passStopComputablePresentation Code).isComputable_chargedLfp
    (γ := fun _ ↦ passStop.unitCharge) (m := fun c ↦ eventShares (halted c n))
    (passStopComputablePresentation Code).isComputableRow_unitCharge
    (exactness_undecidable n).1 (fun c ↦ (isShareProfile_eventShares _).1)
    (fun _ ↦ hasChargeFloor_unitCharge) fun c R ↦ ((isShareProfile_eventShares _).2 R).le
  exact not_isLowerSemicomputable_chargedLfp_sub_expectedCharge n (hx.1.sub h)

end ExactnessHaltingWitness

end CountableSkeleton

end PricedGrammars
