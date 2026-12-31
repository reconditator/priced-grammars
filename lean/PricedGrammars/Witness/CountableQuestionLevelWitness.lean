/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Computability.ArithmeticalHierarchy
public import PricedGrammars.Witness.CountableEventChainPresentationWitness
public import PricedGrammars.Witness.CountableEventGateChainWitness
public import PricedGrammars.Witness.CountableMissingCentreWitness
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.Computability.EventSequence
import PricedGrammars.Countable.ExpectedChargeReach
import PricedGrammars.Countable.PassStopHarmonicRay
import PricedGrammars.Witness.CountableEventChainPackagingWitness
import PricedGrammars.Witness.CountableHaltingFloorChainWitness
import PricedGrammars.Witness.CountableUniquenessHaltingWitness

/-!
# Productivity, finishing, exactness and uniqueness at the second level

A computable event sequence can be made to have infinitely many events exactly when a given program
halts on every input. The chains of the library indexed by an event sequence turn "infinitely many
events" into a question of the pricing: every rule is productive, the law finishes, the share
profile is exact, the solved charge is unique. Each of these questions is therefore `Π⁰₂`-complete,
and "the charge has a floor", which holds with finitely many events, is `Σ⁰₂`-complete. On every
family below the start `R_0` reaches every rule, laws, charges and shares are positive everywhere,
and the rows are computable: the level is not raised by a defect of the family.

## Main results

* `EventChainWitness.exists_isPiComplete_productive` — "every rule is productive".
* `EventChainWitness.exists_isPiComplete_isFinishing`,
  `EventChainWitness.exists_isPiComplete_isFinishing_isIrreducible` — finishing, from every rule and
  from the start, also at laws with irreducible mean matrix.
* `EventChainWitness.exists_isPiComplete_isExactProfile` — exactness of a share profile, and "the
  harmonic part is zero at the start".
* `EventChainWitness.exists_isPiComplete_isFinishing_rootChoiceLaw` — the root-choice test.
* `EventChainWitness.exists_isPiComplete_existsUnique_isSolvedCharge` — uniqueness of the solved
  charge.
* `EventChainWitness.exists_isSigmaComplete_hasChargeFloor` — a floor of a positive charge.

## Modeling decisions

* **The conditions on the family are in the statements**: reachability from the start,
  productivity where it is not the question, positivity, and computable rows.
* The parameter is the code of a program.

## Scope

* The module shows that the levels are attained; that no question rises above them is proved in
  `PricedGrammars.Countable.QuestionLevels` and `PricedGrammars.Countable.HypothesisLevels`.
* Exactness is at the unit charge; uniqueness is at one share profile.

## Tags

witness, countable skeleton, arithmetical hierarchy, finishing, exactness, uniqueness, charge floor
-/

@[expose] public section

open Nat.Partrec ArithmeticalHierarchy
open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace EventChainWitness

open EqualShareChainWitness (halfShares isShareProfile_halfShares)
open ComputablePresentationWitness UniquenessHaltingWitness HaltingFloorChainWitness

/-- Infinitely many events: an event at or after every stage. -/
theorem infinite_setOf_iff {ev : ℕ → Bool} :
    {t | ev t = true}.Infinite ↔ ∀ K, ∃ k, K ≤ k ∧ ev k = true :=
  ⟨fun h K ↦ (h.exists_gt K).imp fun _ hk ↦ ⟨hk.2.le, hk.1⟩, fun h ↦
    Set.infinite_of_not_bddAbove fun ⟨b, hb⟩ ↦ by
      obtain ⟨k, hk, hk'⟩ := h (b + 1)
      exact absurd (hb hk') (by omega)⟩

/-- **"Every rule is productive" is `Π⁰₂`-complete with the start reaching every rule**, on a
computably presented family that carries strictly positive proper laws with computable rows. -/
theorem exists_isPiComplete_productive : ∃ ev : Code → ℕ → Bool, ∃ hev : Computable₂ ev,
    (∀ c n, (gateChain (ev c)).Reach 0 n) ∧ (∀ c, IsPositiveLaw (fairLaw (ev c))) ∧
    (gateChainPresentation hev).IsComputableRow (fun c ↦ (fairLaw (ev c)).rows) ∧
    IsPiComplete 2 fun c ↦ (gateChain (ev c)).Productive := by
  obtain ⟨ev, hev, he⟩ := exists_events_infinite_iff_forall_eval_dom
  exact ⟨ev, hev, fun c ↦ reach_gateChain _, fun c ↦ isPositiveLaw_fairLaw _,
    isComputableRow_fairLaw hev, isPiComplete_of_iff_infinite he fun c ↦ productive_gateChain_iff _⟩

/-- **Finishing is `Π⁰₂`-complete with the start reaching every rule**, at strictly positive proper
laws with computable rows on the one productive pass/stop chain: from every rule, and from `R_0`. -/
theorem exists_isPiComplete_isFinishing : ∃ Q : Code → passStop.ProperLaw,
    ((∀ n, passStop.Reach 0 n) ∧ passStop.Productive) ∧ (∀ c, IsPositiveLaw (Q c)) ∧
    (passStopComputablePresentation Code).IsComputableRow (fun c ↦ (Q c).rows) ∧
    IsPiComplete 2 (fun c ↦ passStop.IsFinishing (Q c).rows) ∧
    IsPiComplete 2 (fun c ↦ passStop.extinctionVector (Q c).rows 0 = 1) := by
  obtain ⟨ev, hev, he⟩ := exists_events_infinite_iff_forall_eval_dom
  exact ⟨fun c ↦ finishLaw (ev c), ⟨reach_passStop, passStop_productive⟩,
    fun c ↦ isPositiveLaw_finishLaw _, isComputableRow_finishLaw hev,
    isPiComplete_of_iff_infinite he fun c ↦ isFinishing_finishLaw_iff _,
    isPiComplete_of_iff_infinite he fun c ↦ extinctionVector_finishLaw_zero_eq_one_iff _⟩

/-- **Finishing stays `Π⁰₂`-complete at irreducible laws**: on one productive skeleton with at most
one reference per production, where every rule reaches every rule, at strictly positive proper laws
with computable rows and irreducible mean matrix; from every rule, and from `R_0`. -/
theorem exists_isPiComplete_isFinishing_isIrreducible : ∃ Q : Code → returnChain.ProperLaw,
    ((∀ S R, returnChain.Reach S R) ∧ returnChain.Productive ∧ returnChain.RefsBoundedBy 1) ∧
    (∀ c, IsPositiveLaw (Q c)) ∧ (∀ c, (returnChain.meanMatrix (Q c).rows).IsIrreducible) ∧
    (returnPresentation Code).IsComputableRow (fun c ↦ (Q c).rows) ∧
    IsPiComplete 2 (fun c ↦ returnChain.IsFinishing (Q c).rows) ∧
    IsPiComplete 2 (fun c ↦ returnChain.extinctionVector (Q c).rows 0 = 1) := by
  obtain ⟨ev, hev, he⟩ := exists_events_infinite_iff_forall_eval_dom
  exact ⟨fun c ↦ returnLaw (ev c), ⟨reach_of_isIrreducible (isPositiveLaw_returnLaw (ev Code.zero))
    (isIrreducible_meanMatrix_returnLaw _), productive_returnChain, refsBoundedBy_one_returnChain⟩,
    fun c ↦ isPositiveLaw_returnLaw _, fun c ↦ isIrreducible_meanMatrix_returnLaw _,
    isComputableRow_returnLaw hev, isPiComplete_of_iff_infinite he fun c ↦
      isFinishing_returnLaw_iff _, isPiComplete_of_iff_infinite he fun c ↦
        extinctionVector_returnLaw_zero_eq_one_iff _⟩

/-- **Exactness is `Π⁰₂`-complete with the start reaching every rule**, at the unit charge, for
share profiles with computable rows on the pass/stop chain: exactness of the profile, and "the
harmonic part is zero at `R_0`". -/
theorem exists_isPiComplete_isExactProfile :
    ∃ m : Code → ∀ n, passStop.Production n → ℝ≥0∞,
      ((∀ n, passStop.Reach 0 n) ∧ passStop.Productive) ∧ (∀ c, passStop.IsShareProfile (m c)) ∧
      (passStopComputablePresentation Code).IsComputableRow m ∧
      IsPiComplete 2 (fun c ↦ passStop.IsExactProfile passStop.unitCharge (m c)) ∧
      IsPiComplete 2 (fun c ↦ passStop.harmonicPart passStop.unitCharge (m c)
        (passStop.chargedLfp passStop.unitCharge (m c)) 0 = 0) := by
  obtain ⟨ev, hev, he⟩ := exists_events_infinite_iff_forall_eval_dom
  have h := isPiComplete_of_iff_infinite he fun c ↦ isExactProfile_eventShares_iff (ev c)
  refine ⟨fun c ↦ eventShares (ev c), ⟨reach_passStop, passStop_productive⟩,
    fun c ↦ isShareProfile_eventShares _, isComputableRow_eventShares hev, h, h.of_eq fun c ↦ ?_⟩
  have hs := isShareProfile_eventShares (ev c)
  exact isExactProfile_iff_of_reach passStop_productive hs
    (hasChargeFloor_unitCharge.hasPerRuleChargeFloor.hasPositiveRuleFloor fun R ↦ by
      rw [hs.2 R]; exact ENNReal.one_ne_top) reach_passStop

/-- **The root-choice test is `Π⁰₂`-complete with the start reaching every rule**: "the root-choice
law of the share profile finishes", for share profiles with computable rows on the pass/stop
chain. -/
theorem exists_isPiComplete_isFinishing_rootChoiceLaw :
    ∃ (m : Code → ∀ n, passStop.Production n → ℝ≥0∞) (hm : ∀ c, passStop.IsShareProfile (m c)),
      ((∀ n, passStop.Reach 0 n) ∧ passStop.Productive) ∧
      (passStopComputablePresentation Code).IsComputableRow m ∧
      IsPiComplete 2 fun c ↦ passStop.IsFinishing (hm c).rootChoiceLaw.rows := by
  obtain ⟨ev, hev, he⟩ := exists_events_infinite_iff_forall_eval_dom
  exact ⟨fun c ↦ (finishLaw (ev c)).rows, fun c ↦ isShareProfile_finishLaw_rows _,
    ⟨reach_passStop, passStop_productive⟩, isComputableRow_finishLaw hev,
    isPiComplete_of_iff_infinite he fun c ↦ isFinishing_finishLaw_iff _⟩

/-- **Uniqueness of the solved charge is `Π⁰₂`-complete with the start reaching every rule**, for
positive charges with computable rows at the one share profile `1/2, 1/2` on the pass/stop chain. -/
theorem exists_isPiComplete_existsUnique_isSolvedCharge :
    ∃ γ : Code → ∀ n, passStop.Production n → ℝ≥0,
      ((∀ n, passStop.Reach 0 n) ∧ passStop.Productive ∧ passStop.IsShareProfile halfShares) ∧
      (∀ c, passStop.IsPositiveCharge (γ c)) ∧
      ((passStopComputablePresentation Code).IsComputableRow (fun c n p ↦ (γ c n p : ℝ≥0∞)) ∧
        (passStopComputablePresentation Code).IsComputableRow (fun _ ↦ halfShares)) ∧
      IsPiComplete 2 fun c ↦ ∃! x, passStop.IsSolvedCharge (γ c) halfShares x := by
  obtain ⟨ev, hev, he⟩ := exists_events_infinite_iff_forall_eval_dom
  refine ⟨fun c ↦ quarterPassCharge fun k ↦ !ev c k, ⟨reach_passStop,
    passStop_productive, isShareProfile_halfShares⟩,
    fun c ↦ isPositiveCharge_quarterPassCharge _,
    ⟨isComputableRow_quarterPassCharge (Primrec.not.to_comp.comp hev).to₂,
      ⟨fun _ _ ↦ some (1, 1), (Computable.const _).to₂, fun _ _ _ ↦ ?_⟩⟩,
    isPiComplete_of_iff_infinite he fun c ↦ ?_⟩
  · simp [halfShares, one_add_one_eq_two]
  · rw [existsUnique_isSolvedCharge_quarterPassCharge_iff, infinite_setOf_iff]
    simp

/-- **"The charge has a floor" is `Σ⁰₂`-complete with the start reaching every rule**, for positive
charges with computable rows on the pass/stop chain. -/
theorem exists_isSigmaComplete_hasChargeFloor :
    ∃ γ : Code → ∀ n, passStop.Production n → ℝ≥0,
      ((∀ n, passStop.Reach 0 n) ∧ passStop.Productive) ∧
      (∀ c, passStop.IsPositiveCharge (γ c)) ∧
      (passStopComputablePresentation Code).IsComputableRow (fun c n p ↦ (γ c n p : ℝ≥0∞)) ∧
      IsSigmaComplete 2 fun c ↦ passStop.HasChargeFloor (γ c) := by
  obtain ⟨ev, hev, he⟩ := exists_events_infinite_iff_forall_eval_dom
  refine ⟨fun c ↦ halfPowCharge (ev c), ⟨reach_passStop, passStop_productive⟩,
    fun c ↦ isPositiveCharge_halfPowCharge _, isComputableRow_halfPowCharge hev,
    isSigmaComplete_of_iff_finite he fun c ↦ ?_⟩
  rw [← Set.not_infinite, infinite_setOf_iff, hasChargeFloor_halfPowCharge_iff]
  simp

end EventChainWitness

end CountableSkeleton

end PricedGrammars
