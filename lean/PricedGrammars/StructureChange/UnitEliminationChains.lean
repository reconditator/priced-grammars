/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.ReferenceInlining
public import PricedGrammars.StructureChange.UnitElimination

/-!
# Unit-production elimination: the chain each production contracts

A run of unit-production elimination inlines, one step at a time, marked productions of the
current skeleton. Every production of a reached skeleton stands for a sequence of productions of
the starting grammar `G`: the productions it contracts. This module defines that correspondence.

One inlining `ι` (at the production `p = ι.prod` of `ι.rule`, at its reference to `ι.target`) has
a *production map*: a kept production `ι.baseProduction q` comes from `q`, and the lifted production
`p[ref := x]` (`ι.liftedProduction x`) comes from the pair `(p, x)`. A *chain* of `G` is a nonempty
list of productions of `G`, written as its first productions followed by its last one. A state of
the procedure enriched with chains carries, for every production of its skeleton, a chain of `G`;
a step extends them along the production map: a kept production keeps its chain, and the lifted
`p[ref := x]` gets the chain of `p` followed by the chain of `x`. At the start every production
of `G` has the one-element chain of itself. Along a chain one reads the charge summed over its
productions and the references of its last production.

## Main definitions

* `Skeleton.InlineSite.productionOrigin` — the production map of one inlining: a production of
  the inlined skeleton comes from a kept production or from a production of the inlined rule.
* `Skeleton.ProdChain` — a nonempty chain of productions of a grammar (`init`, `last`).
* `Skeleton.ProdChain.toList`, `ProdChain.single`, `ProdChain.append` — the chain as a list,
  the one-element chain, and the concatenation of two chains.
* `Skeleton.ProdChain.sum` — the charge summed along a chain.
* `Skeleton.ProdChain.lastMult` — the references (child multiplicities) of the last production.
* `Skeleton.InlineSite.stepChains` — the chains after one inlining.
* `Skeleton.UnitElimChainState` — a state of unit-production elimination with a chain of
  `G` for every production of its skeleton.
* `Skeleton.unitElimChainInit` — the initial state: `G`, the marks, the identity tree map,
  and one-element chains.
* `Skeleton.UnitElimChainStep` — one step, extending the chains.
* `Skeleton.UnitElimChainState.chainCharge` — the charge of each production of the current
  skeleton read on its chain.

## Main results

Definitional lemmas only.

* `Skeleton.InlineSite.productionOrigin_baseProduction`, `productionOrigin_liftedProduction` —
  the production map
  sends a kept production `q` to `q` and the lifted production of `x` to `x`.
* `Skeleton.ProdChain.toList_ne_nil`, `toList_single`, `toList_append`, `last_append` — a chain is
  nonempty; concatenation of chains is concatenation of lists and has the last production of the
  second chain.
* `Skeleton.ProdChain.sum_single`, `sum_append`, `lastMult_single`, `lastMult_append` — the
  accumulated charge of a one-element chain is the charge of its production and is additive under
  concatenation; the references are those of the last production.
* `Skeleton.InlineSite.stepChains_baseProduction`, `stepChains_liftedProduction` — the chain
  of a kept
  production is unchanged; the chain of the lifted `p[ref := x]` is the chain of `p` followed by
  the chain of `x`.
* `Skeleton.unitElimChainInit_chain` — at the start every production has its one-element
  chain.

## Modeling decisions

* **The production map is a sum type.** `productionOrigin` lands in `H.Production R ⊕ H.Production
  ι.target`: the
  left summand is the kept production at the same rule, the right summand is the production `x`
  of the inlined rule, the inlined production `ι.prod` being implicit. The lifted case recovers
  `x` from its two-node block by choice; it is unique because distinct `x` give distinct blocks.
* **A chain is first productions plus a last one.** `ProdChain` stores a list `init` and a
  production `last`, so that it is nonempty by construction and its last production needs no
  hypothesis. Nothing in the type requires the first productions to be marked or the last one to be
  unmarked. Along a run with one-reference marks the first productions are marked, and the last one
  is marked exactly when the production carrying the chain is; that is proved in another module
  (`Skeleton.unitElimChain_run_invariant`).
* **The lifted chain is a concatenation.** The inlined production `p` is a production of the
  current skeleton, not of `G`; the lifted `p[ref := x]` therefore gets `chain(p) ++ chain(x)`.
  At the first step `chain(p)` is the one-element chain `[p]`, and this is `p :: chain(x)`.
* **Chains are carried alongside a state.** `UnitElimChainState` pairs a `UnitElimState` (skeleton,
  marks, tree map) with a chain function; `UnitElimChainStep` is `UnitElimStep` together with
  `stepChains`, so any order of steps is admitted, as for the plain step relation.
* **The charge is read on the chain.** `ProdChain.sum γ` sums a charge `γ` of `G` over the chain;
  `chainCharge` is that sum for every production of the current skeleton. The references read are
  the child multiplicities of the last production of `G`.

## Scope

Definitions and their unfolding lemmas only. Nothing here proves that a chain step forgets to a step
of `Skeleton.UnitElimStep` or that a step lifts to a chain step, that the accumulated charge of a
chain is positive for a positive charge, that the chains of a run have marked first productions,
that the charge of a production of a reached skeleton (its surcharge, or a carried charge) equals
the accumulated charge of its chain, that its references are those of its last production, or any
statement about the accumulated charge of derivations or the carried law: none of the claims of
unit-production elimination about charges is proved in this module.

## Tags

unit production, inlining, production map, chain, summed data
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type} [Fintype V]

/-! ### The production map of one inlining -/

namespace InlineSite

variable [DecidableEq V] {H : Skeleton V} (ι : H.InlineSite)

/-- **The production map of one inlining**: a production of the inlined skeleton comes either from a
production `q` of the skeleton `H` before the inlining, at the same rule (it is the kept
`ι.baseProduction q`), or from a production `x` of the inlined rule (it is the lifted
`ι.liftedProduction x`, contracting the pair `(ι.prod, x)`). -/
noncomputable def productionOrigin {R : V} (e : ι.graph.Production R) : H.Production R ⊕
    H.Production ι.target :=
  Sum.elim (fun q => .inl q) (fun β => .inr (ι.exists_eq_block β).choose)
    (e.1 : H.Production R ⊕ BlockLift.blocksAt H ι.blocks R)

/-- The production map sends a kept production to itself. -/
@[simp]
theorem productionOrigin_baseProduction {R : V} (q : H.Production R)
    (hq : (⟨R, q⟩ : Σ R', H.Production R') ≠ ⟨ι.rule, ι.prod⟩) :
    ι.productionOrigin (ι.baseProduction q hq) = .inl q := rfl

/-- The production map sends the lifted production of a production `x` of the inlined rule to `x`.
-/
@[simp]
theorem productionOrigin_liftedProduction (x : H.Production ι.target) :
    ι.productionOrigin (ι.liftedProduction x) = .inr x := by
  have h := (ι.exists_eq_block ⟨ι.block x, ι.block_mem_blocksAt x⟩).choose_spec
  exact congrArg Sum.inr (ι.block_injective (eq_of_heq (Sigma.mk.inj_iff.1 h).2).symm)

end InlineSite

/-! ### Chains of productions -/

/-- **A chain of productions of `G`**: a nonempty sequence of productions of `G`, stored as its
first productions `init` followed by its last production `last`. -/
structure ProdChain (G : Skeleton V) where
  /-- The productions before the last one, in order. -/
  init : List (Σ R : V, G.Production R)
  /-- The last production of the chain. -/
  last : Σ R : V, G.Production R

namespace ProdChain

variable {G : Skeleton V}

/-- The chain as a list of productions: its first productions, then its last one. -/
def toList (c : G.ProdChain) : List (Σ R : V, G.Production R) := c.init ++ [c.last]

/-- The one-element chain of a production. -/
def single (e : Σ R : V, G.Production R) : G.ProdChain := ⟨[], e⟩

/-- The concatenation of two chains `c` and `d`: the productions of `c`, then those of `d`. -/
def append (c d : G.ProdChain) : G.ProdChain := ⟨c.toList ++ d.init, d.last⟩

/-- **The charge summed along a chain**: the sum of `γ` over the productions of the chain. -/
def sum (γ : G.ProdFun) (c : G.ProdChain) : ℝ := (c.toList.map fun e => γ e.1 e.2).sum

/-- **The references of a chain**: the child multiplicities `c_p(S)` of its last production `p`. -/
def lastMult (c : G.ProdChain) (S : V) : ℕ := G.mult c.last.1 c.last.2 S

/-- **A chain is nonempty**: its list of productions is not the empty list. -/
theorem toList_ne_nil (c : G.ProdChain) : c.toList ≠ [] := by
  simp [toList]

/-- **The one-element chain as a list**: the list of the one-element chain of a production has that
production as its only entry. -/
@[simp]
theorem toList_single (e : Σ R : V, G.Production R) : (single e).toList = [e] := rfl

/-- **Concatenation of chains is concatenation of lists**: the list of the concatenation of two
chains is the list of the first followed by the list of the second. -/
@[simp]
theorem toList_append (c d : G.ProdChain) : (c.append d).toList = c.toList ++ d.toList := by
  simp [append, toList]

/-- **The last production of a concatenation** of two chains is the last production of the second
chain. -/
@[simp]
theorem last_append (c d : G.ProdChain) : (c.append d).last = d.last := rfl

/-- **The charge summed along a one-element chain** is the charge of its production. -/
@[simp]
theorem sum_single (γ : G.ProdFun) (e : Σ R : V, G.Production R) : (single e).sum γ = γ e.1 e.2
    := by
  simp [sum]

/-- **The charge summed along a chain is additive**: along the concatenation of two chains it is the
sum of the charges summed along each. -/
theorem sum_append (γ : G.ProdFun) (c d : G.ProdChain) :
    (c.append d).sum γ = c.sum γ + d.sum γ := by
  simp [sum]

/-- **The references of a one-element chain** are those of its production. -/
@[simp]
theorem lastMult_single (e : Σ R : V, G.Production R) (S : V) : (single e).lastMult S = G.mult e.1
    e.2 S
    :=
  rfl

/-- **The references of a concatenation** of two chains are those of the second chain. -/
@[simp]
theorem lastMult_append (c d : G.ProdChain) : (c.append d).lastMult = d.lastMult := rfl

end ProdChain

/-! ### Chains carried by one inlining -/

namespace InlineSite

variable [DecidableEq V] {G H : Skeleton V} (ι : H.InlineSite)

/-- **The chains after one inlining**: given a chain of `G` for every production of the skeleton `H`
before the inlining, a kept production keeps its chain, and the lifted production of `x` gets the
chain of the inlined production `ι.prod` followed by the chain of `x`. -/
noncomputable def stepChains (c : ∀ R : V, H.Production R → G.ProdChain) :
    ∀ R : V, ι.graph.Production R → G.ProdChain := fun R e =>
  Sum.elim (c R) (fun x => (c ι.rule ι.prod).append (c ι.target x)) (ι.productionOrigin e)

/-- The chain of a kept production is unchanged. -/
@[simp]
theorem stepChains_baseProduction (c : ∀ R : V, H.Production R → G.ProdChain) {R : V} (q :
    H.Production R)
    (hq : (⟨R, q⟩ : Σ R', H.Production R') ≠ ⟨ι.rule, ι.prod⟩) :
    ι.stepChains c R (ι.baseProduction q hq) = c R q := rfl

/-- The chain of the lifted production of `x`, a production of the inlined rule, is the chain of the
inlined production `ι.prod` followed by that of `x`. -/
@[simp]
theorem stepChains_liftedProduction (c : ∀ R : V, H.Production R → G.ProdChain) (x : H.Production
    ι.target) :
    ι.stepChains c ι.rule (ι.liftedProduction x) = (c ι.rule ι.prod).append (c ι.target x) := by
  simp only [stepChains, productionOrigin_liftedProduction, Sum.elim_inr]

end InlineSite

/-! ### States and steps with chains -/

/-- **A state of unit-production elimination with chains**: a state (skeleton, marks, composite
tree map) and, for every production of its skeleton, a chain of productions of `G`. -/
abbrev UnitElimChainState (G : Skeleton V) (s : V) : Type 1 :=
  Σ x : UnitElimState G s, ∀ R : V, x.1.Production R → G.ProdChain

/-- **The initial state with chains**: the skeleton `G`, the marks `U`, the identity tree map, and
the one-element chain of every production. -/
def unitElimChainInit (G : Skeleton V) (s : V) (U : Set (Σ R : V, G.Production R)) :
    UnitElimChainState G s :=
  ⟨⟨G, U, id⟩, fun R p => .single ⟨R, p⟩⟩

/-- **The chain charge** of a state: each production of the current skeleton is charged the
charge `γ` of `G` summed along its chain. -/
def UnitElimChainState.chainCharge {G : Skeleton V} {s : V} (x : UnitElimChainState G s)
    (γ : G.ProdFun) : x.1.1.ProdFun := fun R e => (x.2 R e).sum γ

/-- At the start every production has its one-element chain. -/
@[simp]
theorem unitElimChainInit_chain (G : Skeleton V) (s : V) (U : Set (Σ R : V, G.Production R))
    (R : V) (p : G.Production R) : (unitElimChainInit G s U).2 R p = .single ⟨R, p⟩ := rfl

variable [DecidableEq V]

/-- **One step with chains**: a step of `UnitElimStep` at an inlining `ι` of a marked production,
the chains extended by `ι.stepChains`. -/
def UnitElimChainStep (G : Skeleton V) (s : V) (x y : UnitElimChainState G s) : Prop :=
  ∃ ι : x.1.1.InlineSite, (⟨ι.rule, ι.prod⟩ : Σ R, x.1.1.Production R) ∈ x.1.2.1 ∧
    y = ⟨⟨ι.graph, inlineMarks ι x.1.2.1, fun τ => ι.contract (x.1.2.2 τ)⟩, ι.stepChains x.2⟩

end Skeleton

end PricedGrammars
