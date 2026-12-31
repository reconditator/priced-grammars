/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Computability.Reduce

/-!
# Every semi-decidable predicate reduces to the halting problem

A recursively enumerable predicate `p` on a coded type is the halting set of one partial
recursive code read through currying: there is a code `c` such that, for every `a` and every
input `n`, the curried code `curry c (encode a)` halts on `n` exactly when `p a` holds. Hence `p`
many-one reduces to the halting problem at any fixed input, and the complement of `p` to the
complement of the halting problem.

## Main results

* `Nat.Partrec.Code.exists_eval_curry_dom_iff`: for a recursively enumerable `p` there is a code
  `c` with `(eval (curry c (encode a)) n).Dom ↔ p a` for every `a` and every input `n`.
* `REPred.manyOneReducible_eval_dom`: a recursively enumerable predicate many-one reduces to
  "the code halts on the input `n`", for every `n`.
* `REPred.manyOneReducible_not_eval_dom`: its complement many-one reduces to "the code does not
  halt on the input `n`", by the same reduction.

## Modeling decisions

* The halting problem is Mathlib's: the predicate `fun c ↦ (c.eval n).Dom` on the codes of
  `Nat.Partrec.Code`, recursively enumerable (`ComputablePred.halting_problem_re`) and not
  computable (`ComputablePred.halting_problem`). A reduction is Mathlib's `ManyOneReducible`: a
  computable map carrying the one predicate onto the other.
* The reduction ignores the input: the curried code halts on every input or on none, so one
  reduction serves every fixed input `n`.

## Scope

* Many-one reductions only, between predicates on coded types; no arithmetical hierarchy and no
  Turing degrees are stated here. Together with `ComputablePred.halting_problem_re` the first
  reduction says that the halting problem at any input is as hard as any recursively
  enumerable predicate; the second, that its complement is as hard as any predicate whose
  complement is recursively enumerable.
-/

@[expose] public section

open Nat.Partrec Encodable

namespace Nat.Partrec.Code

/-- **A semi-decidable predicate is a halting set read through currying**: for a recursively
enumerable predicate `p` on a coded type there is a code `c` such that, for every `a` and every
input `n`, the curried code `curry c (encode a)` halts on `n` exactly when `p a` holds. -/
theorem exists_eval_curry_dom_iff {α : Type*} [Primcodable α] {p : α → Prop} (hp : REPred p) :
    ∃ c : Code, ∀ a n, (eval (curry c (encode a)) n).Dom ↔ p a := by
  have hg : Partrec₂ fun (_ : ℕ) (a : α) ↦
      (Part.assert (p a) fun _ ↦ Part.some ()).map fun _ ↦ (0 : ℕ) :=
    ((hp.comp Computable.snd).map (Computable.const 0).to₂).to₂
  have h0 : Partrec fun m : ℕ ↦ ((decode (α := α) (Nat.unpair m).1 : Option α) : Part α).bind
      fun a ↦ (Part.assert (p a) fun _ ↦ Part.some ()).map fun _ ↦ (0 : ℕ) :=
    (Computable.ofOption (Computable.decode.comp (Computable.fst.comp Computable.unpair))).bind hg
  obtain ⟨c, hc⟩ := Code.exists_code.1 (Partrec.nat_iff.1 h0)
  refine ⟨c, fun a n ↦ ?_⟩
  rw [Code.eval_curry, hc]
  simp only [Nat.unpair_pair, encodek, Part.coe_some, Part.bind_some, Part.map_Dom]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, trivial⟩⟩

end Nat.Partrec.Code

namespace REPred

/-- **A semi-decidable predicate many-one reduces to the halting problem** at any fixed input:
the reduction sends `a` to the curried code that halts exactly when `p a` holds. -/
theorem manyOneReducible_eval_dom {α : Type*} [Primcodable α] {p : α → Prop} (hp : REPred p)
    (n : ℕ) : ManyOneReducible p fun c : Code ↦ (c.eval n).Dom := by
  obtain ⟨c, hc⟩ := Code.exists_eval_curry_dom_iff hp
  exact ⟨fun a ↦ Code.curry c (encode a),
    (Code.primrec₂_curry.comp (Primrec.const c) Primrec.encode).to_comp,
    fun a ↦ (hc a n).symm⟩

/-- **The complement of a semi-decidable predicate many-one reduces to the complement of the
halting problem** at any fixed input, by the same reduction. -/
theorem manyOneReducible_not_eval_dom {α : Type*} [Primcodable α] {p : α → Prop}
    (hp : REPred p) (n : ℕ) :
    ManyOneReducible (fun a ↦ ¬ p a) fun c : Code ↦ ¬ (c.eval n).Dom := by
  obtain ⟨f, hf, hfp⟩ := hp.manyOneReducible_eval_dom n
  exact ⟨f, hf, fun a ↦ not_congr (hfp a)⟩

end REPred
