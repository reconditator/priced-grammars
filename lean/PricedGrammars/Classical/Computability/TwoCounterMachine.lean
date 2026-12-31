/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Computability.RE
import Mathlib.Data.Finite.Prod
import PricedGrammars.Classical.Computability.RefutableUniversal

/-!
# Two-counter machines

A two-counter machine has finitely many states and two counters, which hold natural numbers. In one
step it sees its state and which of the counters is zero, moves each counter by at most one and goes
to a state, or it halts. Whether it halts from a configuration, a state with two numbers, is
recursively enumerable: follow the run and wait.

## Main definitions

* `TwoCounterMachine` — the finite table of a machine with `n` states.
* `TwoCounterMachine.Config` — a state and the two counters.
* `TwoCounterMachine.next` — the next configuration, or `none` at a halt.
* `TwoCounterMachine.Halts` — the run from a configuration halts.

## Main results

* `TwoCounterMachine.computable_next` — the step of a machine is computable.
* `TwoCounterMachine.rePred_halts` — halting is recursively enumerable, at every machine.
* `Computable.rePred_exists_iterate_eq_none` — the same for every computable step on a coded type.

## Modeling decisions

* A machine is deterministic, and its table is a function of a state and two truth values. A move is
  a digit: `0` takes one away, `1` leaves the counter, `2` adds one; a counter at zero stays at zero
  when one is taken away.
* The table has no entry, `none`, exactly where the machine halts.
* A run halts when some number of steps reaches a configuration with no next one: some iterate of
  the step, `none` staying `none`, is `none`.
* A machine has no input and no output of its own: a configuration is the input.

## Scope

* Which predicates the halting of a two-counter machine can express is not treated here.

## References

* M. L. Minsky, *Computation: Finite and Infinite Machines*, Prentice-Hall, 1967.

## Tags

counter machine, two-counter machine, halting, recursively enumerable
-/

@[expose] public section

/-- **Halting is recursively enumerable** for every computable step: "some number of steps from `c`
leads to a halt". -/
theorem Computable.rePred_exists_iterate_eq_none {C : Type*} [Primcodable C] {next : C → Option C}
    (h : Computable next) :
    REPred fun c ↦ ∃ t, (fun o : Option C ↦ o.bind next)^[t] (some c) = none := by
  have hit : Computable₂ fun (c : C) (t : ℕ) ↦ (fun o : Option C ↦ o.bind next)^[t] (some c) := by
    refine (Computable.nat_rec (f := fun x : C × ℕ ↦ x.2) (g := fun x ↦ some x.1)
      (h := fun _ y ↦ y.2.bind next) Computable.snd
      (Computable.option_some.comp Computable.fst)
      (Computable.option_bind (Computable.snd.comp Computable.snd)
        (h.comp Computable.snd).to₂).to₂).of_eq fun x ↦ ?_
    induction x.2 with
    | zero => rfl
    | succ t ih =>
      change (Nat.rec (some x.1) (fun _ o ↦ o.bind next) t : Option C).bind next = _
      rw [ih]
      exact (Function.iterate_succ_apply' (fun o : Option C ↦ o.bind next) t (some x.1)).symm
  refine (REPred.exists_of_computable₂ (f := fun (c : C) (t : ℕ) ↦
    ((fun o : Option C ↦ o.bind next)^[t] (some c)).isNone) ?_).of_eq fun c ↦ ?_
  · exact ((Primrec.not.comp Primrec.option_isSome).to_comp.comp hit).of_eq fun x ↦
      Option.not_isSome _
  · simp only [Option.isNone_iff_eq_none]

/-- A **two-counter machine** with `n` states: its table gives, for a state and the answers to "is
the first counter zero" and "is the second counter zero", the next state and the moves of the two
counters (`0` down, `1` stay, `2` up), or nothing where the machine halts. -/
structure TwoCounterMachine (n : ℕ) where
  /-- The table. -/
  program : Fin n → Bool → Bool → Option (Fin n × Fin 3 × Fin 3)

namespace TwoCounterMachine

/-- A **configuration**: a state and the two counters. -/
abbrev Config (n : ℕ) : Type := Fin n × ℕ × ℕ

variable {n : ℕ} (M : TwoCounterMachine n)

/-- The next configuration, or `none` where the machine halts. -/
def next (c : Config n) : Option (Config n) :=
  (M.program c.1 (decide (c.2.1 = 0)) (decide (c.2.2 = 0))).map fun m ↦
    (m.1, c.2.1 + m.2.1 - 1, c.2.2 + m.2.2 - 1)

/-- **The machine halts from a configuration**: some number of steps from it leads to a halt. -/
def Halts (c : Config n) : Prop :=
  ∃ t, (fun o : Option (Config n) ↦ o.bind M.next)^[t] (some c) = none

/-- One step from `c` leads to `d`. -/
def Steps (c d : Config n) : Prop := M.next c = some d

variable {M}

theorem halts_of_next_eq_none {c : Config n} (h : M.next c = none) : M.Halts c := ⟨1, h⟩

/-- A machine halts from a configuration iff it halts from the next one. -/
theorem halts_iff_of_steps {c d : Config n} (h : M.Steps c d) : M.Halts c ↔ M.Halts d := by
  have e : ∀ t, (fun o : Option (Config n) ↦ o.bind M.next)^[t + 1] (some c) =
      (fun o : Option (Config n) ↦ o.bind M.next)^[t] (some d) := fun t ↦ by
    rw [Function.iterate_succ_apply]
    exact congrArg _ h
  constructor
  · rintro ⟨_ | t, ht⟩
    · exact absurd ht (Option.some_ne_none c)
    · exact ⟨t, by rw [← e, ht]⟩
  · rintro ⟨t, ht⟩
    exact ⟨t + 1, by rw [e, ht]⟩

theorem halts_iff_of_transGen {c d : Config n} (h : Relation.TransGen M.Steps c d) :
    M.Halts c ↔ M.Halts d := by
  induction h with
  | single h => exact halts_iff_of_steps h
  | tail _ h ih => exact ih.trans (halts_iff_of_steps h)

/-- A machine that passes through a sequence of configurations `C 0, C 1, …`, with at least one step
from each to the next, does not halt from `C 0`. -/
theorem not_halts_of_forall_transGen {C : ℕ → Config n}
    (hC : ∀ k, Relation.TransGen M.Steps (C k) (C (k + 1))) : ¬ M.Halts (C 0) := by
  suffices H : ∀ t c, (∃ k, Relation.TransGen M.Steps c (C k)) →
      (fun o : Option (Config n) ↦ o.bind M.next)^[t] (some c) ≠ none from
    fun ⟨t, ht⟩ ↦ H t _ ⟨1, hC 0⟩ ht
  intro t
  induction t with
  | zero => exact fun c _ ↦ Option.some_ne_none c
  | succ t ih =>
    rintro c ⟨k, hk⟩
    obtain ⟨d, hd, hdk⟩ := Relation.TransGen.head'_iff.1 hk
    rw [Function.iterate_succ_apply]
    change (fun o : Option (Config n) ↦ o.bind M.next)^[t] (M.next c) ≠ none
    rw [show M.next c = some d from hd]
    rcases Relation.reflTransGen_iff_eq_or_transGen.1 hdk with h' | h'
    · exact ih d ⟨k + 1, h' ▸ hC k⟩
    · exact ih d ⟨k, h'⟩

variable (M)

/-- **The step of a two-counter machine is computable.** -/
theorem computable_next : Computable M.next := by
  have hz : Computable fun k : ℕ ↦ decide (k = 0) :=
    Primrec.eq.decide.to_comp.comp Computable.id (Computable.const 0)
  have h1 : Computable fun c : Config n ↦ c.2.1 := Computable.fst.comp Computable.snd
  have h2 : Computable fun c : Config n ↦ c.2.2 := Computable.snd.comp Computable.snd
  have hv : Computable fun k : Fin 3 ↦ (k : ℕ) := (Primrec.dom_finite _).to_comp
  have hM : Computable fun x : Fin n × Bool × Bool ↦ M.program x.1 x.2.1 x.2.2 :=
    (Primrec.dom_finite _).to_comp
  have hs {f : Config n → ℕ} {g : Fin n × Fin 3 × Fin 3 → Fin 3} (hf : Computable f)
      (hg : Computable g) :
      Computable fun x : Config n × (Fin n × Fin 3 × Fin 3) ↦ f x.1 + (g x.2 : ℕ) - 1 :=
    Primrec.nat_sub.to_comp.comp (Primrec.nat_add.to_comp.comp (hf.comp Computable.fst)
      (hv.comp (hg.comp Computable.snd))) (Computable.const 1)
  exact Computable.option_map
    (hM.comp (Computable.fst.pair ((hz.comp h1).pair (hz.comp h2))))
    ((Computable.fst.comp Computable.snd).pair
      ((hs h1 (Computable.fst.comp Computable.snd)).pair
        (hs h2 (Computable.snd.comp Computable.snd)))).to₂

/-- **Halting is recursively enumerable**, as a predicate of the configuration, at every machine. -/
theorem rePred_halts : REPred M.Halts := M.computable_next.rePred_exists_iterate_eq_none

end TwoCounterMachine
