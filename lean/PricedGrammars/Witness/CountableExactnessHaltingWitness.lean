/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableComputablePresentationWitness
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Computability.Halting

/-!
# Witness: exactness of a share profile is not computable

On the pass/stop chain `R_n → a | ⟨R_{n+1}⟩` at the unit charge, the event shares of a Boolean
sequence `ev` form a share profile that is exact iff `ev` has infinitely many events
(`CountableSkeleton.EventChainWitness.isExactProfile_eventShares_iff`). Fix a code `c` of a
partial recursive function and an input `n`, and let the event at stage `t` be "`c` has halted on
`n` within `t` steps". The events are monotone in `t`, so there are infinitely many of them iff
`c` halts on `n`. Over the codes, these profiles are a computable row of the computable
presentation of the pass/stop chain, each one a share profile, and the profile of `c` is exact
iff `c` halts on `n`. So exactness, as a predicate of the code, is the halting problem: not
computable, and recursively enumerable. With the events taken before the halt (the event at
stage `t` is "`c` has not halted within `t` steps") the profile is exact iff `c` does not halt,
and exactness is not recursively enumerable there.

## Main results

* `CountableSkeleton.ExactnessHaltingWitness.halted_infinite_iff`,
  `CountableSkeleton.ExactnessHaltingWitness.not_halted_infinite_iff` — the stages by which `c`
  has halted on `n` are infinitely many iff `c` halts; the stages before the halt are infinitely
  many iff `c` does not halt.
* `CountableSkeleton.ExactnessHaltingWitness.computable₂_halted` — halting within `t` steps is
  computable jointly in the code and `t`.
* `CountableSkeleton.ExactnessHaltingWitness.exactness_undecidable` — at the events of halting:
  a computable row, a share profile for every code, exact iff `c` halts on `n`; exactness is not
  computable and is recursively enumerable as a predicate of the code.
* `CountableSkeleton.ExactnessHaltingWitness.exactness_not_halted_undecidable` — at the events
  before the halt: a computable row, a share profile for every code, exact iff `c` does not halt
  on `n`; exactness is neither computable nor recursively enumerable as a predicate of the code.

## Modeling decisions

* **Codes** are Mathlib's `Nat.Partrec.Code`; halting within `t` steps is
  `CountableSkeleton.HaltingChainWitness.halted`, Mathlib's bounded evaluation. The predicates
  are Mathlib's `ComputablePred` and `REPred`, and the undecidability is Mathlib's halting problem
  (`ComputablePred.halting_problem`, `ComputablePred.halting_problem_re`,
  `ComputablePred.halting_problem_not_re`), transported along an equality of predicates.
* **The family** is the event shares over the codes on the one presented skeleton, the pass/stop
  chain, at its unit charge
  (`CountableSkeleton.ComputablePresentationWitness.passStopComputablePresentation`); the
  computable row is `CountableSkeleton.ComputablePresentationWitness.isComputableRow_eventShares`.
* **Exact** is `CountableSkeleton.IsExactProfile`: the harmonic part of the profile is zero.

## Scope

This module is a witness: one presented skeleton, one charge and two families of profiles over
the codes, on which exactness, as a predicate of the code, is not computable; on the first family
exactness is recursively enumerable. The exact level of exactness, and that no complete test for it
is limit-computable, are in `PricedGrammars.Witness.CountableQuestionLevelWitness` and
`PricedGrammars.Witness.CountableLimitComputableTestWitness`.

## Tags

witness, countable skeleton, exact profile, harmonic part, computable presentation, halting
problem, recursively enumerable
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Nat.Partrec

namespace PricedGrammars

namespace CountableSkeleton

namespace ExactnessHaltingWitness

open EventChainWitness HaltingChainWitness ComputablePresentationWitness

/-- **The stages by which a code has halted are infinitely many iff it halts.** -/
theorem halted_infinite_iff (c : Code) (n : ℕ) :
    {t | halted c n t = true}.Infinite ↔ (c.eval n).Dom := by
  rw [← exists_halted_iff]
  constructor
  · intro h
    obtain ⟨t, ht⟩ := h.nonempty
    exact ⟨t, ht⟩
  · rintro ⟨k, hk⟩
    refine Set.infinite_of_not_bddAbove fun ⟨b, hb⟩ => ?_
    have := hb (show max k (b + 1) ∈ {t | halted c n t = true} from
      halted_mono (le_max_left _ _) hk)
    omega

/-- **The stages before the halt are infinitely many iff the code does not halt.** -/
theorem not_halted_infinite_iff (c : Code) (n : ℕ) :
    {t | (!halted c n t) = true}.Infinite ↔ ¬ (c.eval n).Dom := by
  rw [← exists_halted_iff]
  constructor
  · rintro h ⟨k, hk⟩
    refine h ((Set.finite_lt_nat k).subset fun t ht => ?_)
    by_contra hlt
    have := halted_mono (not_lt.mp hlt) hk
    simp_all
  · intro h
    convert Set.infinite_univ (α := ℕ)
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, Bool.not_eq_true']
    by_contra ht
    exact h ⟨t, by simpa using ht⟩

/-- **Halting within `t` steps is computable** jointly in the code and `t`. -/
theorem computable₂_halted (n : ℕ) : Computable₂ fun (c : Code) (t : ℕ) => halted c n t :=
  (Primrec.option_isSome.comp (Code.primrec_evaln.comp
    ((Primrec.pair Primrec.snd Primrec.fst).pair (Primrec.const n)))).to_comp.to₂

/-- **Exactness is not computable**: over the codes, the event shares at the stages by which the
code has halted on `n` are a computable row of the presented pass/stop chain, each a share
profile, exact at the unit charge iff the code halts on `n`; so exactness, as a predicate of the
code, is not computable and is recursively enumerable. -/
theorem exactness_undecidable (n : ℕ) :
    (passStopComputablePresentation Code).IsComputableRow
        (fun c k b => eventShares (halted c n) k b) ∧
    (∀ c, passStop.IsShareProfile (eventShares (halted c n))) ∧
    (∀ c, passStop.IsExactProfile passStop.unitCharge (eventShares (halted c n)) ↔
      (c.eval n).Dom) ∧
    ¬ ComputablePred
        (fun c : Code => passStop.IsExactProfile passStop.unitCharge (eventShares (halted c n))) ∧
    REPred (fun c : Code =>
        passStop.IsExactProfile passStop.unitCharge (eventShares (halted c n))) := by
  have h : ∀ c : Code, passStop.IsExactProfile passStop.unitCharge (eventShares (halted c n)) ↔
      (c.eval n).Dom := fun c => (isExactProfile_eventShares_iff _).trans (halted_infinite_iff c n)
  have he : (fun c : Code => passStop.IsExactProfile passStop.unitCharge
      (eventShares (halted c n))) = fun c => (c.eval n).Dom := funext fun c => propext (h c)
  refine ⟨isComputableRow_eventShares (computable₂_halted n), fun c => isShareProfile_eventShares _,
    h, ?_, ?_⟩
  · rw [he]; exact ComputablePred.halting_problem n
  · rw [he]; exact ComputablePred.halting_problem_re n

/-- **Exactness is not recursively enumerable at the events before the halt**: over the codes,
the event shares at the stages by which the code has not halted on `n` are a computable row of
the presented pass/stop chain, each a share profile, exact at the unit charge iff the code does
not halt on `n`; so exactness, as a predicate of the code, is neither computable nor recursively
enumerable. -/
theorem exactness_not_halted_undecidable (n : ℕ) :
    (passStopComputablePresentation Code).IsComputableRow
        (fun c k b => eventShares (fun t => !halted c n t) k b) ∧
    (∀ c, passStop.IsShareProfile (eventShares fun t => !halted c n t)) ∧
    (∀ c, passStop.IsExactProfile passStop.unitCharge (eventShares fun t => !halted c n t) ↔
      ¬ (c.eval n).Dom) ∧
    ¬ ComputablePred (fun c : Code =>
        passStop.IsExactProfile passStop.unitCharge (eventShares fun t => !halted c n t)) ∧
    ¬ REPred (fun c : Code =>
        passStop.IsExactProfile passStop.unitCharge (eventShares fun t => !halted c n t)) := by
  have h : ∀ c : Code,
      passStop.IsExactProfile passStop.unitCharge (eventShares fun t => !halted c n t) ↔
        ¬ (c.eval n).Dom :=
    fun c => (isExactProfile_eventShares_iff _).trans (not_halted_infinite_iff c n)
  have he : (fun c : Code => passStop.IsExactProfile passStop.unitCharge
      (eventShares fun t => !halted c n t)) = fun c => ¬ (c.eval n).Dom :=
    funext fun c => propext (h c)
  have hre : ¬ REPred (fun c : Code =>
      passStop.IsExactProfile passStop.unitCharge (eventShares fun t => !halted c n t)) := by
    rw [he]; exact ComputablePred.halting_problem_not_re n
  refine ⟨isComputableRow_eventShares
      (Primrec.not.to_comp.comp (computable₂_halted n)).to₂, fun c => isShareProfile_eventShares _,
    h, fun hc => hre hc.to_re, hre⟩

end ExactnessHaltingWitness

end CountableSkeleton

end PricedGrammars

end
