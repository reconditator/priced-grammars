/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.LiftCharge
public import PricedGrammars.StructureChange.Merge

/-!
# Chains of block lifts reduce to base blocks

A fragment `β'` of a lifted skeleton `G[ℬ]` is read back in `G` as its base fragment `U(β')`
(every node of a block's production expanded into the block). This file proves that `U(β')` has
the same frontier as `β'`, at least as many production nodes, and occurs in the unfold of every
derivation `β'` occurs in; so a block of a derivation of `G[ℬ]` gives a block of its unfold. It
then identifies a lift of a lift, `G[ℬ][ℬ']`, with the single lift `G[ℬ̄]` of the base block set
`ℬ̄ = chainBase G ℬ ℬ'` by a coarsening: the identity on rules and onto on productions.

## Main results

* `BlockLift.frontierMult_baseFragment`, `BlockLift.order_le_order_baseFragment`,
  `BlockLift.isBlockOf_baseFragment_unfold` — the base fragment keeps the frontier, does not lose
  production nodes, and is a block of the unfold.
* `BlockLift.chainCoarsening`, `BlockLift.chainProductionMap_surjective` — the coarsening of a lift
  of a lift onto the lift of its base block set, onto on productions.

## Modeling decisions

* The coarsening sends an inherited base production to itself, a production of a block of `ℬ` to
  the production of that block in `G[ℬ̄]`, and the production of a block `β'` of `ℬ'` to the
  production of `U(β')`. References are matched through the equality of frontiers.

## Scope

The coarsening is not claimed injective: a block of `ℬ` and the base fragment of a block of `ℬ'`
may coincide, and two blocks of `ℬ'` may have one base fragment. No token content of fragments is
modelled.

## Tags

lift, chain, base fragment, coarsening, frontier
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace BlockLift

open Skeleton GrammarCoarsening

variable {V : Type} [Fintype V] [DecidableEq V]

variable (G : Skeleton V) (ℬ : BlockSet G)

/-! ### The base fragment -/

/-- **The base fragment keeps the frontier**: for every fragment `β'` of `G[ℬ]`, its base fragment
`U(β')` has the frontier multiplicities of `β'` at every rule. -/
theorem frontierMult_baseFragment :
    ∀ {R : V} (β' : Fragment (liftGraph G ℬ) R) (U : V),
      (baseFragment G ℬ β').frontierMult U = β'.frontierMult U := by
  intro R β'
  induction β' with
  | hole R => exact fun _ => rfl
  | node e ch ih =>
    cases e with
    | inl p =>
      exact fun U => Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun i _ => ih S i U
    | inr β =>
      intro U
      change (β.1.graft fun S s => baseFragment G ℬ (ch S (β.1.holeEquiv S s))).frontierMult U =
        ∑ S, ∑ i, (ch S i).frontierMult U
      rw [Fragment.frontierMult_graft]
      exact Finset.sum_congr rfl fun S _ =>
        Fintype.sum_equiv (β.1.holeEquiv S) _ _ fun s => ih S _ U

/-- The base fragment keeps the frontier, as an equality of frontier functions. -/
theorem frontierMult_baseFragment_eq {R : V} (β' : Fragment (liftGraph G ℬ) R) :
    (baseFragment G ℬ β').frontierMult = β'.frontierMult :=
  funext (frontierMult_baseFragment G ℬ β')

/-- **The base fragment has at least as many production nodes**: a node of a block's production
is replaced by the block, of order at least two. -/
theorem order_le_order_baseFragment :
    ∀ {R : V} (β' : Fragment (liftGraph G ℬ) R), β'.order ≤ (baseFragment G ℬ β').order := by
  intro R β'
  induction β' with
  | hole R => exact le_rfl
  | node e ch ih =>
    cases e with
    | inl p =>
      exact Nat.add_le_add_left
        (Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun i _ => ih S i) 1
    | inr β =>
      change 1 + ∑ S, ∑ i, (ch S i).order ≤
        (β.1.graft fun S s => baseFragment G ℬ (ch S (β.1.holeEquiv S s))).order
      rw [Fragment.order_graft]
      have hb : 2 ≤ β.1.order := ((mem_blocksAt G).1 β.2).2
      have hs : ∑ S, ∑ i, (ch S i).order ≤
          ∑ S, ∑ s : β.1.Hole S, (baseFragment G ℬ (ch S (β.1.holeEquiv S s))).order :=
        Finset.sum_le_sum fun S _ => le_of_le_of_eq
          (Finset.sum_le_sum fun i _ => ih S i)
          (Fintype.sum_equiv (β.1.holeEquiv S) _ _ fun _ => rfl).symm
      omega

/-- The base fragment of a block is a block. -/
theorem isBlock_baseFragment {R : V} {β' : Fragment (liftGraph G ℬ) R} (h : β'.IsBlock) :
    (baseFragment G ℬ β').IsBlock :=
  le_trans h (order_le_order_baseFragment G ℬ β')

/-- **Matching passes to the unfold**: if a fragment `β'` of `G[ℬ]` matches a derivation of `G[ℬ]`
at its root, its base fragment matches the unfold. -/
theorem matches_baseFragment_unfold {R : V} {β' : Fragment (liftGraph G ℬ) R}
    {τ' : (liftGraph G ℬ).Derivation R} (h : β'.Matches τ') :
    (baseFragment G ℬ β').Matches (unfold G ℬ τ') := by
  induction h with
  | hole τ => exact Fragment.Matches.hole _
  | node e _ ih =>
    cases e with
    | inl p => exact Fragment.Matches.node p fun S i => ih S i
    | inr β =>
      exact Fragment.matches_graft_fill β.1 _ _ fun S s => ih S (β.1.holeEquiv S s)

/-- **Occurrence passes to the unfold**: if a fragment `β'` of `G[ℬ]` occurs in a derivation of
`G[ℬ]`, its base fragment occurs in the unfold. -/
theorem occursIn_baseFragment_unfold {R : V} {β' : Fragment (liftGraph G ℬ) R} {S : V}
    {τ' : (liftGraph G ℬ).Derivation S} (h : β'.OccursIn τ') :
    (baseFragment G ℬ β').OccursIn (unfold G ℬ τ') := by
  induction h with
  | here hm => exact Fragment.OccursIn.here (matches_baseFragment_unfold G ℬ hm)
  | child e ch T i _ ih =>
    cases e with
    | inl p => exact Fragment.OccursIn.child p _ T i ih
    | inr β =>
      refine Fragment.occursIn_fill _ β.1 _ T ((β.1.holeEquiv T).symm i) ?_
      exact (congrArg (fun j : Fin (β.1.frontierMult T) =>
        (baseFragment G ℬ β').OccursIn (unfold G ℬ (ch T j)))
          ((β.1.holeEquiv T).apply_symm_apply i)).mpr ih

/-- **A block of a lifted derivation gives a block of its unfold**: the base fragment of a block of
a derivation `τ'` of `G[ℬ]` is a block of the unfold `U(τ')`. -/
theorem isBlockOf_baseFragment_unfold {R S : V} {β' : Fragment (liftGraph G ℬ) R}
    {τ' : (liftGraph G ℬ).Derivation S} (h : β'.IsBlockOf τ') :
    (baseFragment G ℬ β').IsBlockOf (unfold G ℬ τ') :=
  ⟨isBlock_baseFragment G ℬ h.1, occursIn_baseFragment_unfold G ℬ h.2⟩

/-! ### The chain coarsening -/

variable (ℬ' : BlockSet (liftGraph G ℬ))

/-- The base fragment of a block of `ℬ'`, a block set of `G[ℬ]`, is a block of the base block set of
the lift of a lift `G[ℬ][ℬ']`. -/
theorem baseFragment_mem_blocksAt_chainBase {R : V} {β' : Fragment (liftGraph G ℬ) R}
    (h : β' ∈ blocksAt (liftGraph G ℬ) ℬ' R) :
    baseFragment G ℬ β' ∈ blocksAt G (chainBase G ℬ ℬ') R := by
  classical
  rw [mem_blocksAt] at h ⊢
  refine ⟨Finset.mem_union_right _ (Finset.mem_image.2 ⟨⟨R, β'⟩, ?_, rfl⟩),
    isBlock_baseFragment G ℬ h.2⟩
  exact Finset.mem_filter.2 ⟨h.1, h.2⟩

/-- **The production map of the chain coarsening** of a lift of a lift `G[ℬ][ℬ']`: an inherited base
production to itself, the production of a block of `ℬ` to the production of that block, and the
production of a block `β'` of `ℬ'` to the production of its base fragment. -/
noncomputable def chainProductionMap (R : V) :
    (liftGraph (liftGraph G ℬ) ℬ').Production R → (liftGraph G (chainBase G ℬ ℬ')).Production R
  | .inl (.inl p) => .inl p
  | .inl (.inr β₀) => .inr ⟨β₀.1, mem_blocksAt_chainBase_of_mem G ℬ ℬ' β₀.2⟩
  | .inr β' => .inr ⟨baseFragment G ℬ β'.1, baseFragment_mem_blocksAt_chainBase G ℬ ℬ' β'.2⟩

/-- The chain production map keeps multiplicities. -/
theorem mult_chainProductionMap {R : V} (e : (liftGraph (liftGraph G ℬ) ℬ').Production R) (S : V) :
    (liftGraph G (chainBase G ℬ ℬ')).mult R (chainProductionMap G ℬ ℬ' R e) S =
      (liftGraph (liftGraph G ℬ) ℬ').mult R e S := by
  rcases e with (p | β₀) | β'
  · rfl
  · rfl
  · exact frontierMult_baseFragment G ℬ β'.1 S

/-- **The chain coarsening** of a lift of a lift `G[ℬ][ℬ']` onto the lift `G[ℬ̄]` of the base
block set: the identity on rules, `chainProductionMap` on productions, references matched through
the
equality of multiplicities. -/
noncomputable def chainCoarsening :
    Coarsening (liftGraph (liftGraph G ℬ) ℬ') (liftGraph G (chainBase G ℬ ℬ')) where
  vmap := id
  emap := chainProductionMap G ℬ ℬ'
  ref _ e := Equiv.sigmaCongrRight fun S => finCongr (mult_chainProductionMap G ℬ ℬ' e S)
  ref_fst _ _ _ := rfl

/-- The chain production map is onto at every rule. -/
theorem chainProductionMap_surjective (R : V) : Function.Surjective (chainProductionMap G ℬ ℬ' R)
    := by
  classical
  rintro (p | ⟨β, hβ⟩)
  · exact ⟨.inl (.inl p), rfl⟩
  · have hβ' := (mem_blocksAt G).1 hβ
    rcases Finset.mem_union.1 hβ'.1 with h | h
    · exact ⟨.inl (.inr ⟨β, (mem_blocksAt G).2 ⟨h, hβ'.2⟩⟩), rfl⟩
    · obtain ⟨⟨R', β'⟩, hx, hxe⟩ := Finset.mem_image.1 h
      obtain ⟨rfl, hh⟩ := Sigma.mk.inj_iff.1 hxe
      have hβeq : baseFragment G ℬ β' = β := eq_of_heq hh
      have hmem := Finset.mem_filter.1 hx
      refine ⟨.inr ⟨β', (mem_blocksAt _).2 ⟨hmem.1, hmem.2⟩⟩, ?_⟩
      subst hβeq
      rfl

section

variable {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V) (ℬ : BlockSet G)

/-- **The chain coarsening, and the value it gives a chain block's production.** The coarsening of
a lift of a lift `G[ℬ][ℬ']` onto the lift `G[ℬ̄]` of the base block set is the identity on rules
and onto on productions; it is injective on the productions of `G[ℬ]`; two productions of chain
blocks collide only when their base fragments agree; a production of `G[ℬ]` collides with the
production of a chain block `β` only when it is the production of the block `U(β)`; it sends the
production of `β` to the production of `U(β)`; and so the family's charge on `G[ℬ̄]`, read back
along it, gives the production of `β` the value of the production of `U(β)`. -/
theorem exists_chainCoarsening_pull (ℬ' : BlockSet (liftGraph G ℬ)) :
    ∃ c : GrammarCoarsening.Coarsening (liftGraph (liftGraph G ℬ) ℬ')
        (liftGraph G (chainBase G ℬ ℬ')),
      (∀ R, c.vmap R = R) ∧ (∀ R, Function.Surjective (c.emap R)) ∧
      (∀ R, Function.Injective fun p : (liftGraph G ℬ).Production R => c.emap R (Sum.inl p)) ∧
      (∀ R (β₁ β₂ : blocksAt (liftGraph G ℬ) ℬ' R),
        c.emap R (Sum.inr β₁) = c.emap R (Sum.inr β₂) →
          baseFragment G ℬ β₁.1 = baseFragment G ℬ β₂.1) ∧
      (∀ R (p : (liftGraph G ℬ).Production R) (β : blocksAt (liftGraph G ℬ) ℬ' R),
        c.emap R (Sum.inl p) = c.emap R (Sum.inr β) →
          ∃ β₀ : blocksAt G ℬ R, p = Sum.inr β₀ ∧ β₀.1 = baseFragment G ℬ β.1) ∧
      (∀ R (β : blocksAt (liftGraph G ℬ) ℬ' R),
        ∃ β₀ : blocksAt G (chainBase G ℬ ℬ') R,
          β₀.1 = baseFragment G ℬ β.1 ∧
            HEq (c.emap R (Sum.inr β))
              (Sum.inr β₀ : (liftGraph G (chainBase G ℬ ℬ')).Production R)) ∧
      ∀ (F : CostFamily V) (R : V) (β : blocksAt (liftGraph G ℬ) ℬ' R)
        (β₀ : blocksAt G (chainBase G ℬ ℬ') R),
        β₀.1 = baseFragment G ℬ β.1 →
          c.pullProdFun (liftFamilyCharge G (chainBase G ℬ ℬ') F) R (Sum.inr β) =
            liftFamilyCharge G (chainBase G ℬ ℬ') F R (Sum.inr β₀) := by
  refine ⟨chainCoarsening G ℬ ℬ', fun _ => rfl, chainProductionMap_surjective G ℬ ℬ', ?_, ?_, ?_,
    fun R β => ⟨⟨_, baseFragment_mem_blocksAt_chainBase G ℬ ℬ' β.2⟩, rfl, HEq.rfl⟩, ?_⟩
  · intro R p q hpq
    rcases p with p | p <;> rcases q with q | q
    · have h : (Sum.inl p : G.Production R ⊕ blocksAt G (chainBase G ℬ ℬ') R) = Sum.inl q := hpq
      cases h
      rfl
    · have h : (Sum.inl p : G.Production R ⊕ blocksAt G (chainBase G ℬ ℬ') R) =
          Sum.inr ⟨q.1, mem_blocksAt_chainBase_of_mem G ℬ ℬ' q.2⟩ := hpq
      cases h
    · have h : (Sum.inr ⟨p.1, mem_blocksAt_chainBase_of_mem G ℬ ℬ' p.2⟩ :
          G.Production R ⊕ blocksAt G (chainBase G ℬ ℬ') R) = Sum.inl q := hpq
      cases h
    · have h : (Sum.inr ⟨p.1, mem_blocksAt_chainBase_of_mem G ℬ ℬ' p.2⟩ :
          G.Production R ⊕ blocksAt G (chainBase G ℬ ℬ') R) =
          Sum.inr ⟨q.1, mem_blocksAt_chainBase_of_mem G ℬ ℬ' q.2⟩ := hpq
      exact congrArg Sum.inr (Subtype.ext (Subtype.mk.inj (Sum.inr.inj h)))
  · intro R β₁ β₂ hβ
    have h : (Sum.inr ⟨baseFragment G ℬ β₁.1, baseFragment_mem_blocksAt_chainBase G ℬ ℬ' β₁.2⟩ :
        G.Production R ⊕ blocksAt G (chainBase G ℬ ℬ') R) =
        Sum.inr ⟨baseFragment G ℬ β₂.1, baseFragment_mem_blocksAt_chainBase G ℬ ℬ' β₂.2⟩ := hβ
    exact congrArg Subtype.val (Sum.inr.inj h)
  · intro R p β hpβ
    rcases p with p | β₀
    · have h : (Sum.inl p : G.Production R ⊕ blocksAt G (chainBase G ℬ ℬ') R) =
          Sum.inr ⟨baseFragment G ℬ β.1, baseFragment_mem_blocksAt_chainBase G ℬ ℬ' β.2⟩ := hpβ
      cases h
    · have h : (Sum.inr ⟨β₀.1, mem_blocksAt_chainBase_of_mem G ℬ ℬ' β₀.2⟩ :
          G.Production R ⊕ blocksAt G (chainBase G ℬ ℬ') R) =
          Sum.inr ⟨baseFragment G ℬ β.1, baseFragment_mem_blocksAt_chainBase G ℬ ℬ' β.2⟩ := hpβ
      exact ⟨β₀, rfl, congrArg Subtype.val (Sum.inr.inj h)⟩
  · intro F R β β₀ h
    change liftFamilyCharge G (chainBase G ℬ ℬ') F R
        (Sum.inr ⟨baseFragment G ℬ β.1, baseFragment_mem_blocksAt_chainBase G ℬ ℬ' β.2⟩) = _
    exact congrArg (fun x => liftFamilyCharge G (chainBase G ℬ ℬ') F R (Sum.inr x))
      (Subtype.ext h.symm)

end

end BlockLift

end PricedGrammars
