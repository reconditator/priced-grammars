/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Computability.RE
import PricedGrammars.Classical.Computability.PrimrecElementary

/-!
# A universal statement over a computable test is refutable

A predicate of the form "for every `b`, the test `f a b` passes", where `f` is a computable
`Bool`-valued function of a coded `a` and a coded `b`, fails exactly when some `b` makes the test
fail. A machine that runs through the codes of `b` finds such a `b` when there is one: the
failure is recursively enumerable. Nothing is said about the predicate itself, which in general
is not recursively enumerable.

## Main results

* `REPred.exists_of_computable₂` — for a computable `f : α → β → Bool` on coded types, the
  predicate `a ↦ ∃ b, f a b = true` is recursively enumerable.
* `REPred.not_forall_of_computable₂` — for the same `f`, the predicate
  `a ↦ ¬ ∀ b, f a b = true` is recursively enumerable: a universal statement over a computable
  test can be refuted by a machine in finite time.

## Modeling decisions

* **Tests are `Bool`-valued.** The test is a computable function to `Bool` (Mathlib's
  `Computable₂`), so that "the test passes" is the equation `f a b = true`; a decidable
  proposition enters through `decide`.
* **Any coded witness type.** The witnesses range over any `Primcodable` type; the search runs
  through the natural numbers and reads each as a witness by `Encodable.decode`.

## Scope

* One-sided: the refutation is recursively enumerable; the universal statement is not claimed to
  be decidable or recursively enumerable, and no level of the arithmetical hierarchy is named.
* The test must be computable on its whole domain; a partial test is not treated.

## Tags

recursively enumerable, computable predicate, universal statement, refutation
-/

@[expose] public section

namespace REPred

variable {α β : Type*} [Primcodable α] [Primcodable β]

/-- **A search over a computable test is recursively enumerable**: for a computable `Bool`-valued
`f` on coded types, the predicate "some `b` passes the test `f a b`" is recursively enumerable. -/
theorem exists_of_computable₂ {f : α → β → Bool} (hf : Computable₂ f) :
    REPred fun a ↦ ∃ b, f a b = true := by
  refine rePred_iff_exists_computable₂.2
    ⟨fun a n ↦ @Option.casesOn β (fun _ ↦ Bool) (Encodable.decode (α := β) n) false (f a), ?_,
      fun a ↦ ?_⟩
  · have h : Computable fun x : α × ℕ ↦
        @Option.casesOn β (fun _ ↦ Bool) (Encodable.decode (α := β) x.2) false (f x.1) :=
      Computable.option_casesOn (o := fun x : α × ℕ ↦ Encodable.decode (α := β) x.2)
        (Computable.decode.comp Computable.snd) (Computable.const false)
        (hf.comp (Computable.fst.comp Computable.fst) Computable.snd)
    exact h.to₂
  · constructor
    · rintro ⟨b, hb⟩
      exact ⟨Encodable.encode b, by simpa using hb⟩
    · rintro ⟨n, hn⟩
      cases h : Encodable.decode (α := β) n with
      | none => simp [h] at hn
      | some b => exact ⟨b, by simpa [h] using hn⟩

/-- **A universal statement over a computable test is refutable**: for a computable
`Bool`-valued `f` on coded types, the predicate "not every `b` passes the test `f a b`" is
recursively enumerable. -/
theorem not_forall_of_computable₂ {f : α → β → Bool} (hf : Computable₂ f) :
    REPred fun a ↦ ¬ ∀ b, f a b = true :=
  (exists_of_computable₂ (f := fun a b ↦ !f a b)
    (Primrec.not.to_comp.comp hf).to₂).of_eq fun a ↦ by simp

end REPred
