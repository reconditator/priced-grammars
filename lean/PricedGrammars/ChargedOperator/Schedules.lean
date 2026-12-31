/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Data.Fintype.Defs
public import PricedGrammars.Skeleton.Basic -- shake: keep (variable)
import Mathlib.Order.Lattice.Nat

/-!
# Fair schedules

A schedule for an asynchronous (Kleene) iteration of the charged operator is a sequence `U t` of
finite rule sets, step `t` recomputing exactly the rules in `U t`. This file defines fairness of a
schedule and proves its two basic facts: the synchronous (Jacobi) schedule, which updates every
rule at every step, is fair; and under a fair schedule on a finite rule type every time is
followed by a finite window in which every rule is rescheduled.

## Main definitions

* `Skeleton.IsFair` — every rule is rescheduled beyond every time.

## Main results

* `Skeleton.isFair_const_univ` — the constant-universe (synchronous) schedule is fair.
* `Skeleton.IsFair.exists_window` — under a fair schedule on a finite rule type, after
  every time there is a later time by which every rule has been rescheduled.

## Modeling decisions

* **Schedules.** A schedule is any sequence `U t` of finite rule sets. Fair means every rule is
  recomputed infinitely often; no bound on the gaps is assumed.

## Scope

Only the combinatorics of schedules is treated here. The asynchronous iteration itself, its
convergence, its schedule-independence and its divergence at unproductive rules are not stated
in this file; the synchronous iteration is treated in `Convergence`.

## Tags

skeleton, asynchronous iteration, fair schedule
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-- **Fair schedule**: every rule is rescheduled beyond every time. -/
def IsFair (U : ℕ → Finset V) : Prop := ∀ R t, ∃ s, t ≤ s ∧ R ∈ U s

omit [DecidableEq V] in
/-- The constant-universe (Jacobi) schedule is fair. -/
lemma isFair_const_univ : IsFair (fun _ => (Finset.univ : Finset V)) :=
  fun R t => ⟨t, le_rfl, Finset.mem_univ R⟩

omit [Fintype V] [DecidableEq V] in
/-- Under a fair schedule on a finite rule type, after every time `t` there is a time `t'` by which
every rule has been scheduled at some time in `[t, t')`. -/
theorem IsFair.exists_window [Finite V] {U : ℕ → Finset V} (hU : IsFair U) (t : ℕ) :
    ∃ t', ∀ R, ∃ s, t ≤ s ∧ s < t' ∧ R ∈ U s := by
  have := Fintype.ofFinite V
  choose s hs using fun R => hU R t
  refine ⟨Finset.univ.sup fun R => s R + 1, fun R => ⟨s R, (hs R).1, ?_, (hs R).2⟩⟩
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
    (Finset.le_sup (f := fun R => s R + 1) (Finset.mem_univ R))

variable {U : ℕ → Finset V}

end Skeleton

end PricedGrammars
