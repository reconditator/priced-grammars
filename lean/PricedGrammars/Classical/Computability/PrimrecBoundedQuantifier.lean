/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Computability.Primrec.List
public import Mathlib.Computability.RE
import Mathlib.Algebra.BigOperators.Fin
import PricedGrammars.Classical.Computability.RefutableUniversal

/-!
# Bounded quantifiers with a parameter, and predicates with a finite certificate

A quantifier over a list that is a primitive recursive function of the argument, or over the indices
below a fixed number, keeps a predicate primitive recursive; a finite sum of primitive recursive
functions over such indices, or over the entries of a list, is primitive recursive. A predicate
that holds iff some element of a coded type passes a primitive recursive test is recursively
enumerable.

## Main results

* `PrimrecPred.forall_mem_of`, `PrimrecPred.exists_mem_of`, `PrimrecPred.forall_fin`,
  `PrimrecPred.exists_fin` — the quantifiers.
* `Primrec.sum_fin`, `Primrec.list_map_sum` — the sums.
* `ComputablePred.and` — the conjunction of two computable predicates.
* `REPred.of_primrecPred_exists` — predicates with a certificate.

## Modeling decisions

* The list and the predicate depend on the same argument; the predicate is read on pairs.

## Scope

* The number of indices is fixed; it is not part of the argument.

## Tags

primitive recursive, bounded quantifier, recursively enumerable, certificate
-/

@[expose] public section

open Primrec

/-- A quantifier over a list that is a primitive recursive function of the argument keeps a
predicate primitive recursive. -/
theorem PrimrecPred.forall_mem_of {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {R : α → β → Prop} (hf : Primrec f)
    (hR : PrimrecPred fun z : α × β => R z.1 z.2) : PrimrecPred fun a => ∀ b ∈ f a, R a b :=
  (hR.forall_mem_list.comp (list_map hf (Primrec.pair fst snd).to₂)).of_eq fun a => by simp

/-- An existential quantifier over a list that is a primitive recursive function of the argument
keeps a predicate primitive recursive. -/
theorem PrimrecPred.exists_mem_of {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {R : α → β → Prop} (hf : Primrec f)
    (hR : PrimrecPred fun z : α × β => R z.1 z.2) : PrimrecPred fun a => ∃ b ∈ f a, R a b :=
  (hR.exists_mem_list.comp (list_map hf (Primrec.pair fst snd).to₂)).of_eq fun a => by simp

/-- A quantifier over the indices keeps a predicate primitive recursive. -/
theorem PrimrecPred.forall_fin {α : Type*} [Primcodable α] {m : ℕ} {R : α → Fin m → Prop}
    (hR : PrimrecPred fun z : α × Fin m => R z.1 z.2) : PrimrecPred fun a => ∀ φ, R a φ :=
  (PrimrecPred.forall_mem_of (const (List.finRange m)) hR).of_eq fun a => by simp

/-- An existential quantifier over the indices keeps a predicate primitive recursive. -/
theorem PrimrecPred.exists_fin {α : Type*} [Primcodable α] {m : ℕ} {R : α → Fin m → Prop}
    (hR : PrimrecPred fun z : α × Fin m => R z.1 z.2) : PrimrecPred fun a => ∃ φ, R a φ :=
  (PrimrecPred.exists_mem_of (const (List.finRange m)) hR).of_eq fun a => by simp

/-- The sum of a primitive recursive function over a list that is a primitive recursive function of
the argument is primitive recursive. -/
theorem Primrec.list_map_sum {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {g : α → β → ℕ} (hf : Primrec f) (hg : Primrec₂ g) :
    Primrec fun a => ((f a).map (g a)).sum :=
  (list_foldr (list_map hf hg) (const 0)
    (nat_add.comp (fst.comp snd) (snd.comp snd)).to₂).of_eq fun _ => rfl

/-- The sum over the indices of a primitive recursive function is primitive recursive. -/
theorem Primrec.sum_fin {α : Type*} [Primcodable α] {m : ℕ} {g : α → Fin m → ℕ}
    (hg : Primrec₂ g) : Primrec fun a => ∑ φ, g a φ :=
  (Primrec.list_map_sum (const (List.finRange m)) hg).of_eq fun _ =>
    (Fin.sum_univ_def _).symm

/-- The conjunction of two computable predicates is computable. -/
theorem ComputablePred.and {α : Type*} [Primcodable α] {p q : α → Prop} (hp : ComputablePred p)
    (hq : ComputablePred q) : ComputablePred fun a => p a ∧ q a := by
  classical
  obtain ⟨_, hp⟩ := hp
  obtain ⟨_, hq⟩ := hq
  exact ⟨inferInstance, (Primrec.and.to_comp.comp hp hq).of_eq fun a =>
    (Bool.decide_and ..).symm⟩

/-- A predicate with a primitive recursive certificate from a coded type is recursively
enumerable. -/
theorem REPred.of_primrecPred_exists {α β : Type*} [Primcodable α] [Primcodable β]
    {R : α → β → Prop} (hR : PrimrecPred fun z : α × β => R z.1 z.2) :
    REPred fun a => ∃ b, R a b := by
  classical
  obtain ⟨_, h⟩ := hR
  exact (REPred.exists_of_computable₂ (f := fun a b => decide (R a b))
    (h.to_comp.of_eq fun _ => decide_eq_decide.2 Iff.rfl)).of_eq fun a => by simp

end
