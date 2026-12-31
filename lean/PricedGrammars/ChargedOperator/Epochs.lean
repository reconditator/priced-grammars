/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Skeleton.Basic

/-!
# Epochs of an asynchronous schedule

An *epoch* `[t, t')` of a schedule `U` is a finite stretch of consecutive
steps during which every rule is recomputed at least once. The synchronous
schedule, which updates every rule at every step, is the extreme case: every single step
is an epoch (`isEpoch_const_univ`).

## Main definitions

* `PricedGrammars.Epochs.IsEpoch` — the epoch predicate.

## Main results

* `IsEpoch.exists_mem` — inside an epoch, every rule is recomputed at
  some step.
* `isEpoch_const_univ` — every single step of the synchronous schedule is an epoch.

## Modeling decisions

* **An epoch is a round of the solver.** An epoch is a stretch of an asynchronous update
  schedule `U : ℕ → Finset V` that recomputes every rule at least once; it is not a
  sweep over share vectors.

## Scope

The predicate and its synchronous instance only. Nothing here proves that a fair schedule
carries a sequence of epochs, and no rate of convergence of the asynchronous iteration
across an epoch is stated.

## Tags

asynchronous iteration, epoch, schedule
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Epochs

open PricedGrammars PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-! ### Epochs -/

/-- **Epoch.** `[t, t')` is an epoch of `U` when every
rule is recomputed at some step inside it. -/
def IsEpoch (_G : Skeleton V) (U : ℕ → Finset V) (t t' : ℕ) : Prop :=
  t ≤ t' ∧ ∀ R, ∃ s, t ≤ s ∧ s < t' ∧ R ∈ U s

variable {G}

/-- **An epoch recomputes every rule**: if `[t, t')` is an epoch of `U`, the rule `R` is in `U s`
for some `s` with `t ≤ s < t'`. -/
lemma IsEpoch.exists_mem {U : ℕ → Finset V} {t t' : ℕ}
    (hb : IsEpoch G U t t') {R : V} :
    ∃ s, t ≤ s ∧ s < t' ∧ R ∈ U s := hb.2 R

variable (G)

/-! ### The synchronous specialization -/

/-- Every single step of the synchronous schedule is an epoch. -/
lemma isEpoch_const_univ (t : ℕ) :
    IsEpoch G (fun _ => (Finset.univ : Finset V)) t (t + 1) :=
  ⟨Nat.le_succ t, fun R => ⟨t, le_rfl, Nat.lt_succ_self t, Finset.mem_univ R⟩⟩

variable [DecidableEq V]

end Epochs

end PricedGrammars
