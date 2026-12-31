/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Visitation.CountFlow

/-!
# The reach of a start, and how it travels along maps of grammars

`Reach(s)`, the closure of a start `s` under references, is the part of a grammar a single
start can use. This file names it and proves the skeleton facts about it: it is closed under
references, it survives added productions, it maps along embeddings of grammars that transport
multiplicities, and, along an embedding that also sends no reference outside its image, a rule
reachable from an image rule is itself an image and productivity is carried over.

## Main definitions

* `Skeleton.Reach` — the closure of a start under references.

## Main results

* `reach_of_reach_of_mult_ne_zero` — a production of a rule reachable from `s` references only
  rules reachable from `s`.
* `reach_of_addProductions`, `reach_map_of_embedding`, `exists_of_reach_map_embedding`,
  `isProductive_map_of_embedding` — reachability transported along added productions and along
  embeddings that transport multiplicities; along an embedding that also sends no reference outside
  the image, reachable rules of an image pulled back and productivity transported.
* `IsProductive.of_map` — productivity carried along any map of rules that gives every production
  one whose references are images of references of the first.

## Modeling decisions

* `Reach G s` is `CountFlow.UsedReaches` with no restriction on the productions used, so it is
  reflexive: `s` reaches itself.
* An embedding is a map `f` of rules with, at every rule, an equivalence of production types
  `e u : G.Production u ≃ G'.Production (f u)` under which the multiplicities at image rules agree.

## Scope

* Every result here is a skeleton fact: it reads no charge, share or law.
* Pulling reachable rules back, and carrying productivity, need the embedding to send no
  reference outside its image; carrying reachability forward does not.

## Tags

skeleton, productivity, reachability, embedding
-/

@[expose] public section

open scoped BigOperators Topology Matrix

open Filter Matrix

namespace PricedGrammars

namespace Skeleton

open PricedGrammars.CountFlow

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-! ### Reachability from a start -/

/-- `Reach(s)` — the closure of `{s}` under references, i.e. `UsedReaches`
with no production restriction. -/
abbrev Reach (s : V) : V → Prop := UsedReaches G (fun _ _ => True) s

/-! ### The reach is closed under references, and survives added productions -/

omit [DecidableEq V] in
/-- **The reach of a start rule is closed under references**: a production of a rule reachable
from `s` references only rules reachable from `s`. -/
theorem reach_of_reach_of_mult_ne_zero {s R : V} (hR : G.Reach s R) (p : G.Production R) {S : V}
    (hm : G.mult R p S ≠ 0) : G.Reach s S :=
  CountFlow.UsedReaches.step hR p trivial hm

omit [DecidableEq V] in
/-- **Reachability from a start rule survives added productions.** If the productions of every
rule of `G` map into those of `G'` preserving multiplicities, every rule reachable from `s` in
`G` is reachable from `s` in `G'`. -/
theorem reach_of_addProductions (G G' : Skeleton V) (ι : ∀ R, G.Production R → G'.Production
    R)
    (hmult : ∀ R (p : G.Production R) S, G'.mult R (ι R p) S = G.mult R p S) {s R : V}
    (h : G.Reach s R) : G'.Reach s R := by
  induction h with
  | refl => exact CountFlow.UsedReaches.refl
  | step _ q _ hm ih =>
    exact CountFlow.UsedReaches.step ih (ι _ q) trivial (by rwa [hmult])

/-- **Reachability maps along an embedding** that transports multiplicities. -/
theorem reach_map_of_embedding.{u, v} {V : Type u} [Fintype V] {V' : Type v} [Fintype V']
    {G : PricedGrammars.Skeleton V} {G' : PricedGrammars.Skeleton V'}
    (f : V → V') (e : (u : V) → G.Production u ≃ G'.Production (f u))
    (hmult : ∀ (u : V) (p : G.Production u) (v : V),
      G'.mult (f u) ((e u : G.Production u → G'.Production (f u)) p) (f v) = G.mult u p v)
    {R S : V} (h : G.Reach R S) : G'.Reach (f R) (f S) := by
  induction h with
  | refl => exact CountFlow.UsedReaches.refl
  | step _ q _ hm ih => exact ih.step (e _ q) trivial (by rw [hmult]; exact hm)

/-- **A rule reachable from an image rule is an image of a reachable rule**, along a map of rules
that carries the productions one for one with their multiplicities and sends no reference outside
the image. -/
theorem exists_of_reach_map_embedding.{u, v} {V : Type u} [Fintype V] {V' : Type v} [Fintype V']
    {G : PricedGrammars.Skeleton V} {G' : PricedGrammars.Skeleton V'}
    (f : V → V') (e : (u : V) → G.Production u ≃ G'.Production (f u))
    (hmult : ∀ (u : V) (p : G.Production u) (v : V),
      G'.mult (f u) ((e u : G.Production u → G'.Production (f u)) p) (f v) = G.mult u p v)
    (hout : ∀ (u : V) (p : G.Production u) (T : V'),
      G'.mult (f u) ((e u : G.Production u → G'.Production (f u)) p) T ≠ (0 : ℕ) → ∃ v, f v = T)
    {R : V} {S' : V'} (h : G'.Reach (f R) S') : ∃ S, f S = S' ∧ G.Reach R S := by
  induction h with
  | refl => exact ⟨R, rfl, CountFlow.UsedReaches.refl⟩
  | @step T' U' _ q _ hm ih =>
    obtain ⟨T, rfl, hT⟩ := ih
    have hm' : G'.mult (f T) (e T ((e T).symm q)) U' ≠ 0 := by
      rw [Equiv.apply_symm_apply]; exact hm
    obtain ⟨S, rfl⟩ := hout T ((e T).symm q) _ hm'
    refine ⟨S, rfl, hT.step ((e T).symm q) trivial ?_⟩
    rw [← hmult]; exact hm'

/-- **A productive rule is carried along a map of rules** `f` when every production of a rule `R`
has a production of `f R` whose references are all images of references of the first. -/
theorem IsProductive.of_map.{u, v} {V : Type u} [Fintype V] {W : Type v} [Fintype W]
    {G : PricedGrammars.Skeleton V} {H : PricedGrammars.Skeleton W} (f : V → W)
    (hf : ∀ R (p : G.Production R), ∃ q : H.Production (f R),
      ∀ T, H.mult (f R) q T ≠ 0 → ∃ S, f S = T ∧ G.mult R p S ≠ 0) {R : V}
    (hR : G.IsProductive R) : H.IsProductive (f R) := by
  induction hR with
  | @step R p _ ih =>
    obtain ⟨q, hq⟩ := hf R p
    refine IsProductive.step q fun T hT ↦ ?_
    obtain ⟨S, rfl, hS⟩ := hq T hT
    exact ih S hS

/-- **Productivity maps along an embedding** that transports multiplicities and sends no
reference outside the image. -/
theorem isProductive_map_of_embedding.{u, v} {V : Type u} [Fintype V] {V' : Type v} [Fintype V']
    {G : PricedGrammars.Skeleton V} {G' : PricedGrammars.Skeleton V'}
    (f : V → V') (e : (u : V) → G.Production u ≃ G'.Production (f u))
    (hmult : ∀ (u : V) (p : G.Production u) (v : V),
      G'.mult (f u) ((e u : G.Production u → G'.Production (f u)) p) (f v) = G.mult u p v)
    (hout : ∀ (u : V) (p : G.Production u) (T : V'),
      G'.mult (f u) ((e u : G.Production u → G'.Production (f u)) p) T ≠ (0 : ℕ) → ∃ v, f v = T)
    {R : V} (h : G.IsProductive R) : G'.IsProductive (f R) :=
  h.of_map f fun R p => ⟨e R p, fun T hT => by
    obtain ⟨v, rfl⟩ := hout R p T hT
    exact ⟨v, rfl, by rwa [hmult] at hT⟩⟩

end Skeleton

end PricedGrammars
