/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Computability.RE
import PricedGrammars.Classical.Computability.PrimrecElementary
import PricedGrammars.Classical.Computability.RefutableUniversal

/-!
# The projection of a recursively enumerable predicate is recursively enumerable

A recursively enumerable predicate of a pair `(a, b)` of coded values becomes, after the
existential quantifier over `b`, a recursively enumerable predicate of `a`: a machine runs
through the pairs of a code of `b` and a search step, and stops when the search for some `b`
succeeds.

## Main results

* `REPred.exists_of_prod` — if `(a, b) ↦ p a b` is recursively enumerable on a product of coded
  types, so is `a ↦ ∃ b, p a b`.

## Modeling decisions

* **The witness type is any coded type.** The witnesses range over any `Primcodable` type `β`;
  the statement reads the predicate on the product `α × β` through its two projections.

## Scope

* Only the existential projection is stated; the universal quantifier is not treated here, and
  no level of the arithmetical hierarchy is named.

## Tags

recursively enumerable, projection, existential quantifier
-/

@[expose] public section

namespace REPred

variable {α β : Type*} [Primcodable α] [Primcodable β]

/-- **The projection of a recursively enumerable predicate is recursively enumerable**: if the
predicate `(a, b) ↦ p a b` on a product of coded types is recursively enumerable, so is
`a ↦ ∃ b, p a b`. -/
theorem exists_of_prod {p : α → β → Prop} (h : REPred fun x : α × β ↦ p x.1 x.2) :
    REPred fun a ↦ ∃ b, p a b := by
  obtain ⟨f, hf, hfp⟩ := rePred_iff_exists_computable₂.1 h
  have hg : Computable₂ fun (a : α) (y : β × ℕ) ↦ f (a, y.1) y.2 :=
    hf.comp (Computable.fst.pair (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd)
  refine (exists_of_computable₂ hg).of_eq fun a ↦ ?_
  constructor
  · rintro ⟨⟨b, n⟩, hn⟩
    exact ⟨b, (hfp (a, b)).2 ⟨n, hn⟩⟩
  · rintro ⟨b, hb⟩
    obtain ⟨n, hn⟩ := (hfp (a, b)).1 hb
    exact ⟨(b, n), hn⟩

end REPred
