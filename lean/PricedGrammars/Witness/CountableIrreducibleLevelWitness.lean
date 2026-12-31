/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import PricedGrammars.Classical.Computability.ArithmeticalHierarchy
public import PricedGrammars.Countable.ComputablePresentation
public import PricedGrammars.Countable.Law
import PricedGrammars.Classical.Computability.EventSequence

/-!
# The level of an irreducible mean matrix is attained

On the line `R_t → ⟨R_{t+1}⟩` with one more reference back to the start at every event, a rule
comes back to the start exactly when an event lies ahead of it. So the references are strongly
connected exactly when there are infinitely many events, and "the mean matrix of the only law is
irreducible" is as hard as "infinitely many events".

## Main results

* `IrreducibleLevelWitness.isIrreducible_onlyLaw_iff` — the mean matrix is irreducible exactly when
  there are infinitely many events.
* `IrreducibleLevelWitness.exists_isPiComplete_isIrreducible` — "the law is strictly positive with
  an irreducible mean matrix" is `Π⁰₂`-complete on a family in a computable presentation whose start
  reaches every rule.

## Modeling decisions

* The references depend on the event sequence; the law is the same at every member, with
  probability one on the only production of each rule.

## Scope

* No rule is productive. The upper bound is
  `CountableSkeleton.EnumeratedPresentation.isPi_two_isPositiveLaw_and_isIrreducible`.

## Tags

witness, countable skeleton, irreducible mean matrix, arithmetical hierarchy
-/

@[expose] public section

noncomputable section

open Nat.Partrec ArithmeticalHierarchy
open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace IrreducibleLevelWitness

/-- **The line with event returns**: `R_t → ⟨R_{t+1}⟩⟨R_0⟩` at an event `t`, `R_t → ⟨R_{t+1}⟩` at
any other. -/
def eventReturns (ev : ℕ → Bool) : CountableSkeleton ℕ where
  Production _ := Unit
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult t _ := Finsupp.single (t + 1) 1 + bif ev t then Finsupp.single 0 1 else 0

/-- The only law of the line with event returns: the one production of every rule has probability
one. -/
def onlyLaw (ev : ℕ → Bool) : (eventReturns ev).ProperLaw where
  productionLaw _ := (PMF.pure () : PMF Unit)

/-- The only law of the line with event returns is strictly positive. -/
theorem isPositiveLaw_onlyLaw (ev : ℕ → Bool) : IsPositiveLaw (onlyLaw ev) := fun _ _ ↦ by
  change (0 : ℝ≥0∞) < PMF.pure () ()
  simp

variable {ev : ℕ → Bool}

/-- The references of the line with event returns: `R_t` references `R_s` exactly when `s = t + 1`,
or `s = 0` and `t` is an event. -/
theorem refs_eventReturns_iff (t s : ℕ) :
    (eventReturns ev).Refs t s ↔ s = t + 1 ∨ (s = 0 ∧ ev t = true) := by
  have h : (eventReturns ev).Refs t s ↔ (eventReturns ev).mult t () s ≠ 0 :=
    ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨(), h⟩⟩
  rw [h]
  cases he : ev t <;> simp [eventReturns, he, Finsupp.single_apply, eq_comm]
  tauto

/-- On the line with event returns every rule `t` reaches every rule `t + s`; so the start reaches
every rule. -/
theorem reach_eventReturns (t s : ℕ) : (eventReturns ev).Reach t (t + s) := by
  induction s with
  | zero => exact Relation.ReflTransGen.refl
  | succ s ih => exact ih.tail ((refs_eventReturns_iff _ _).2 (Or.inl (by omega)))

/-- **The mean matrix is irreducible exactly when there are infinitely many events.** Here the law
is the only law of the line with event returns. -/
theorem isIrreducible_onlyLaw_iff : ((eventReturns ev).meanMatrix (onlyLaw ev).rows).IsIrreducible ↔
    {t | ev t = true}.Infinite := by
  rw [isIrreducible_meanMatrix_iff (isPositiveLaw_onlyLaw ev)]
  constructor
  · intro h
    refine Set.infinite_of_not_bddAbove fun ⟨N, hN⟩ ↦ ?_
    have hstay : ∀ s, Relation.TransGen (eventReturns ev).Refs (N + 1) s → N < s := fun s hs ↦ by
      induction hs with
      | single h =>
        rcases (refs_eventReturns_iff _ _).1 h with rfl | ⟨-, h⟩
        · omega
        · exact absurd (hN h) (by omega)
      | tail _ h ih =>
        rcases (refs_eventReturns_iff _ _).1 h with rfl | ⟨-, h⟩
        · omega
        · exact absurd (hN h) (by omega)
    exact absurd (hstay 0 (h _ _)) (by omega)
  · intro h R S
    obtain ⟨s, hs, hRs⟩ := h.exists_gt R
    obtain ⟨d, rfl⟩ : ∃ d, s = R + d := ⟨s - R, by omega⟩
    refine Relation.TransGen.trans_left (Relation.TransGen.tail' (reach_eventReturns R d)
      ((refs_eventReturns_iff _ 0).2 (Or.inr ⟨rfl, hs⟩))) ?_
    have h0 := reach_eventReturns (ev := ev) 0 S
    rwa [Nat.zero_add] at h0

/-- The line with event returns, presented computably for a computable family of event sequences. -/
def presentation {α : Type*} [Primcodable α] {ev : α → ℕ → Bool} (hev : Computable₂ ev) :
    ComputablePresentation fun a ↦ eventReturns (ev a) where
  refLists a t := [(t + 1) :: bif ev a t then [0] else []]
  computable_rows := (Computable.list_cons.comp (Computable.list_cons.comp
    (Computable.succ.comp Computable.snd) (Computable.cond hev (Computable.const [0])
      (Computable.const []))) (Computable.const [])).to₂
  prodEquiv _ _ := Equiv.ofUnique Unit (Fin 1)
  mult_eq a t p := by
    change _ = (((t + 1) :: bif ev a t then [0] else []).map fun S ↦ Finsupp.single S 1).sum
    cases h : ev a t <;> simp [eventReturns, h]

/-- **"The law is strictly positive with an irreducible mean matrix" is `Π⁰₂`-complete** on a family
in a computable presentation whose start reaches every rule. -/
theorem exists_isPiComplete_isIrreducible :
    ∃ (G : Code → CountableSkeleton.{0, 0} ℕ) (P : ComputablePresentation G)
      (Q : ∀ c, (G c).ProperLaw), (∀ c R, (G c).Reach 0 R) ∧
      P.IsComputableRow (fun c ↦ (Q c).rows) ∧
      IsPiComplete 2 fun c ↦
        IsPositiveLaw (Q c) ∧ ((G c).meanMatrix (Q c).rows).IsIrreducible := by
  obtain ⟨ev, hev, he⟩ := exists_events_infinite_iff_forall_eval_dom
  refine ⟨fun c ↦ eventReturns (ev c), presentation hev, fun c ↦ onlyLaw (ev c),
    fun c R ↦ by simpa using reach_eventReturns (ev := ev c) 0 R,
    ⟨fun _ _ ↦ FracCode.ofNat 1, (Computable.const _).to₂, fun c t p ↦ ?_⟩,
    isPiComplete_of_iff_infinite he fun c ↦
      ⟨fun h ↦ isIrreducible_onlyLaw_iff.1 h.2, fun h ↦ ⟨isPositiveLaw_onlyLaw _,
        isIrreducible_onlyLaw_iff.2 h⟩⟩⟩
  change PMF.pure () () = _
  simp

end IrreducibleLevelWitness

end CountableSkeleton

end PricedGrammars
