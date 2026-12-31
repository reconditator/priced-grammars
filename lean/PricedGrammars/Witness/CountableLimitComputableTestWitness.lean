/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Computability.LimitComputable
public import PricedGrammars.Witness.CountableEventChainPresentationWitness
public import PricedGrammars.Witness.CountableEventGateChainWitness
public import PricedGrammars.Witness.CountableSizeLevelWitness
import PricedGrammars.Classical.Computability.EventSequence
import PricedGrammars.Witness.CountableEventChainPackagingWitness

/-!
# No limit-computable test for the questions of the pricing

A limit-computable test gives, at each stage, an answer that may still change, and is right from
some stage on without saying from which. Questions about a single halting program have such a test:
answer "no" until the program halts. A question complete at the second level has none. This file
states it for productivity, finishing, exactness, the root-choice test, finite expected size and
safety, on families where the start reaches every rule and nothing is zero that should be positive.

## Main results

* `LimitTestWitness.not_isLimitComputable_questions` — none of the questions has a limit-computable
  test, with reachability, positivity and computable rows inside the statement.

## Modeling decisions

* **Everything the family satisfies is in the statement**, so that the negative result is read on
  families that the program accepts.

## Scope

* One statement for the questions together; their exact levels are in
  `PricedGrammars.Witness.CountableQuestionLevelWitness` and
  `PricedGrammars.Witness.CountableSizeLevelWitness`.

## Tags

witness, countable skeleton, limit-computable, finishing, exactness, expected size
-/

@[expose] public section

open Nat.Partrec ArithmeticalHierarchy
open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace LimitTestWitness

open EventChainWitness SpineLoopWitness ComputablePresentationWitness

/-- **No limit-computable test, with the start reaching every rule.** One computable family of event
sequences carries: productivity of every rule, on skeletons with a strictly positive proper law;
finishing at strictly positive proper laws; finishing at strictly positive proper laws of
irreducible mean matrix; exactness of a share profile at the unit charge; and the root-choice test
of a share profile. On one skeleton a family of strictly positive proper laws carries finite
expected size at every rule and safety. All rows are computable, and in every member the start
reaches every rule. No
computable sequence of answers is right from some stage on for any of these questions. -/
theorem not_isLimitComputable_questions :
    (∃ ev : Code → ℕ → Bool, ∃ hev : Computable₂ ev,
      ((∀ c n, (gateChain (ev c)).Reach 0 n) ∧ (∀ n, passStop.Reach 0 n) ∧
        (∀ S R, returnChain.Reach S R)) ∧
      ((∀ c, IsPositiveLaw (fairLaw (ev c))) ∧ (∀ c, IsPositiveLaw (finishLaw (ev c))) ∧
        (∀ c, IsPositiveLaw (returnLaw (ev c))) ∧
        (∀ c, (returnChain.meanMatrix (returnLaw (ev c)).rows).IsIrreducible) ∧
        (∀ c, passStop.IsShareProfile (eventShares (ev c)))) ∧
      ((gateChainPresentation hev).IsComputableRow (fun c ↦ (fairLaw (ev c)).rows) ∧
        (passStopComputablePresentation Code).IsComputableRow (fun c ↦ (finishLaw (ev c)).rows) ∧
        (returnPresentation Code).IsComputableRow (fun c ↦ (returnLaw (ev c)).rows) ∧
        (passStopComputablePresentation Code).IsComputableRow (fun c ↦ eventShares (ev c))) ∧
      ¬ IsLimitComputable (fun c ↦ (gateChain (ev c)).Productive) ∧
      ¬ IsLimitComputable (fun c ↦ passStop.IsFinishing (finishLaw (ev c)).rows) ∧
      ¬ IsLimitComputable (fun c ↦ returnChain.IsFinishing (returnLaw (ev c)).rows) ∧
      ¬ IsLimitComputable (fun c ↦ passStop.IsExactProfile passStop.unitCharge
        (eventShares (ev c))) ∧
      ¬ IsLimitComputable (fun c ↦ passStop.IsFinishing
        (isShareProfile_finishLaw_rows (ev c)).rootChoiceLaw.rows)) ∧
    ∃ Q : Code → spineLoops.ProperLaw,
      ((∀ R, spineLoops.Reach (Sum.inl 0) R) ∧ spineLoops.Productive ∧ spineLoops.RefsBoundedBy 2) ∧
      (∀ c, IsPositiveLaw (Q c)) ∧
      (spinePresentation Code).IsComputableRow (fun c ↦ (Q c).rows) ∧
      ¬ IsLimitComputable (fun c ↦ spineLoops.HasFiniteExpectedSize (Q c).rows) ∧
      ¬ IsLimitComputable (fun c ↦ spineLoops.IsSafeLaw (Q c)) := by
  obtain ⟨ev, hev, he⟩ := exists_events_infinite_iff_forall_eval_dom
  have tr : ∀ {p : Code → Prop}, (∀ c, p c ↔ {t | ev c t = true}.Infinite) →
      ¬ IsLimitComputable p := fun hp ↦ (isPiComplete_of_iff_infinite he hp).not_isLimitComputable
  obtain ⟨Q, hR, hQ, hr, -, k1, k2, -⟩ := exists_isSigmaComplete_hasFiniteExpectedSize
  exact ⟨⟨ev, hev, ⟨fun c ↦ reach_gateChain _, reach_passStop, reach_of_isIrreducible
      (isPositiveLaw_returnLaw (ev Code.zero)) (isIrreducible_meanMatrix_returnLaw _)⟩,
    ⟨fun c ↦ isPositiveLaw_fairLaw _, fun c ↦ isPositiveLaw_finishLaw _,
      fun c ↦ isPositiveLaw_returnLaw _, fun c ↦ isIrreducible_meanMatrix_returnLaw _,
      fun c ↦ isShareProfile_eventShares _⟩,
    ⟨isComputableRow_fairLaw hev, isComputableRow_finishLaw hev, isComputableRow_returnLaw hev,
      isComputableRow_eventShares hev⟩, tr fun c ↦ productive_gateChain_iff _,
    tr fun c ↦ isFinishing_finishLaw_iff _, tr fun c ↦ isFinishing_returnLaw_iff _,
    tr fun c ↦ isExactProfile_eventShares_iff _, tr fun c ↦ isFinishing_finishLaw_iff _⟩,
    Q, hR, hQ, hr, k1.not_isLimitComputable, k2.not_isLimitComputable⟩

end LimitTestWitness

end CountableSkeleton

end PricedGrammars
