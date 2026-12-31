/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Skeleton.GrammarCoarsening

/-!
# The quotient of a grammar by a class map on rules

A *merge* partitions the rules of a grammar into blocks (the fibres of a class map
`cls : V → W`) and reads the grammar through the partition. This file builds the quotient
grammar as an object and exhibits the coarsening arrow onto it.

The construction rests on one decision: **productions with equal images are identified, not
kept parallel**. A production is represented in the quotient by its *profile*: the function
sending each block to the number of the production's children that fall in that block. Two
productions of rules in one block that differ only in which member of a block they refer to
have equal profiles and collapse to a single quotient production.

## Main definitions

* `quotMult` — the right-hand side of a production, read blockwise.
* `quotMults` — the profiles realized at a block.
* `quotientGraph` — the quotient grammar: at each block, the productions are the
  realized profiles, and a profile *is* its own multiplicity function.
* `quotEmap` — the image of a production in the quotient.
* `quotientCoarsening` — the arrow. Its reference bijection is the decomposition of a
  finite type as the sum of the fibres of a labelling, here the labelling of a production's
  references by the block of the child's rule.

## Main results

* `quotientGraph` and `quotientCoarsening` (for a class map onto the blocks) — the object and
  the arrow.
* `quotientGraph_prod_nonempty` — on a grammar, every block of the quotient keeps a
  production.
* `mem_quotMults` — a profile is realized at a block exactly when some production of a
  rule in that block has it.
* Through `quotientCoarsening`, the general results of
  `PricedGrammars.Skeleton.GrammarCoarsening` apply to the quotient: the tree map
  `Coarsening.forget` and the count-aggregation identities `Coarsening.prodCount_forget` and
  `Coarsening.visitCount_forget`.

## Modeling decisions

* The class map is onto (`Function.Surjective cls`): every block holds a rule, so a block is
  never a rule of the quotient that no rule of `G` stands behind.
* Rules of the quotient are the blocks `W`; its productions at a block are the profiles
  realized by productions of rules in that block, so distinct fine productions with the same
  profile give one quotient production (identification, not a multiset).
* The quotient has traversal cost `0`, so its step charge is the unit charge.
* The block type is taken in the smallest universe because a quotient production is a
  function on blocks and the grammar structure asks for its production type there; nothing
  else in the file depends on the universe.
* Every rule of a skeleton keeps a production, so every block of the quotient keeps one
  (`quotientGraph_prod_nonempty`).

## Scope

* A class map that misses a block is not treated here.
* Only the unit charge is carried by `quotientGraph`; this file proves nothing about the
  quotient's operator, fixed points, solved charges or laws, and nothing about how much a
  merge loses. A quotient carrying a general step charge is not built here.
* No theorem here characterises when two productions have the same image under `quotEmap`;
  which profiles are realized at a block is described by `mem_quotMults`.

## Tags

grammar, quotient, merge, coarsening, blockwise profile, skeleton
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace QuotientGrammar

open PricedGrammars PricedGrammars.Skeleton
open PricedGrammars.GrammarCoarsening

variable {V : Type*} [Fintype V] {W : Type} [Fintype W] [DecidableEq W]

/-- The **blockwise right-hand side** of a production: how many of its children
fall in each block. -/
noncomputable def quotMult (G : Skeleton V) (cls : V → W) (e : Prods G) :
    W → ℕ := fun T =>
  Fintype.card {x : Σ S : V, Fin (G.mult e.1 e.2 S) // cls x.1 = T}

open scoped Classical in
/-- The profiles realized at a block: the quotient's production list. -/
noncomputable def quotMults (G : Skeleton V) (cls : V → W) (T : W) :
    Finset (W → ℕ) :=
  (Finset.univ.filter fun e : Prods G => cls e.1 = T).image (quotMult G cls)

/-- A profile is realized at a block exactly when some production of a rule in
that block has it as its blockwise right-hand side. -/
theorem mem_quotMults (G : Skeleton V) (cls : V → W) {T : W} {f : W → ℕ} :
    f ∈ quotMults G cls T ↔ ∃ e : Prods G, cls e.1 = T ∧ quotMult G cls e = f := by
  classical
  simp [quotMults]

/-- A production's blockwise right-hand side is realized at its own block. -/
theorem quotMult_mem (G : Skeleton V) (cls : V → W) (e : Prods G) :
    quotMult G cls e ∈ quotMults G cls (cls e.1) :=
  (mem_quotMults G cls).mpr ⟨e, rfl, rfl⟩

/-- **The quotient grammar.** Its rules are the blocks, its productions at a block are the realized
blockwise right-hand sides, and a production is its own multiplicity function. It is formed for a
class map onto the blocks, so that every block holds a rule. Every surcharge is `0`. -/
noncomputable def quotientGraph (G : Skeleton V) (cls : V → W)
    (_hcls : Function.Surjective cls) : Skeleton W where
  Production := fun T => {f : W → ℕ // f ∈ quotMults G cls T}
  eFin := fun _ => FinsetCoe.fintype _
  nonempty := fun T => by
    obtain ⟨R, rfl⟩ := _hcls T
    let p : G.Production R := Classical.arbitrary _
    exact ⟨⟨quotMult G cls ⟨R, p⟩, quotMult_mem G cls ⟨R, p⟩⟩⟩
  mult := fun _ f U => f.1 U
  cost := fun _ _ => 0
  cost_nonneg := fun _ _ => le_rfl

/-- **Every block of the quotient keeps a production**: the profile of a production of a rule in the
block. Here the class map is onto the blocks. -/
theorem quotientGraph_prod_nonempty (G : Skeleton V) (cls : V → W)
    (hcls : Function.Surjective cls) (T : W) :
    Nonempty ((quotientGraph G cls hcls).Production T) := by
  obtain ⟨R, rfl⟩ := hcls T
  obtain ⟨p⟩ := G.nonempty R
  exact ⟨⟨quotMult G cls ⟨R, p⟩, quotMult_mem G cls ⟨R, p⟩⟩⟩

/-- A quotient production is its own multiplicity function. Here the class map is onto the blocks.
-/
@[simp] theorem quotientGraph_mult (G : Skeleton V) (cls : V → W)
    (hcls : Function.Surjective cls) (T : W)
    (f : (quotientGraph G cls hcls).Production T) (U : W) :
    (quotientGraph G cls hcls).mult T f U = f.1 U := rfl

/-- The image of a production in the quotient: its blockwise right-hand side. Here the class map is
onto the blocks. -/
noncomputable def quotEmap (G : Skeleton V) (cls : V → W) (hcls : Function.Surjective cls)
    (R : V) (p : G.Production R) : (quotientGraph G cls hcls).Production (cls R) :=
  ⟨quotMult G cls ⟨R, p⟩, quotMult_mem G cls ⟨R, p⟩⟩

/-- **The arrow onto the quotient.** Here the class map is onto the blocks. -/
noncomputable def quotientCoarsening (G : Skeleton V) (cls : V → W)
    (hcls : Function.Surjective cls) :
    Coarsening G (quotientGraph G cls hcls) where
  vmap := cls
  emap := quotEmap G cls hcls
  ref := fun R p => (fiberFinEquiv fun x : Σ S : V, Fin (G.mult R p S) => cls x.1).symm
  ref_fst := fun _ _ x => label_fiberFinEquiv_symm _ x

/-- The arrow onto the quotient sends a rule to its block. Here the class map is onto the blocks. -/
@[simp] theorem quotientCoarsening_vmap (G : Skeleton V) (cls : V → W)
    (hcls : Function.Surjective cls) (R : V) :
    (quotientCoarsening G cls hcls).vmap R = cls R := rfl

/-- The arrow onto the quotient sends a production to its blockwise right-hand side. Here the class
map is onto the blocks. -/
@[simp] theorem quotientCoarsening_emap (G : Skeleton V) (cls : V → W)
    (hcls : Function.Surjective cls) (R : V) (p : G.Production R) :
    (quotientCoarsening G cls hcls).emap R p = quotEmap G cls hcls R p := rfl

end QuotientGrammar

end PricedGrammars
