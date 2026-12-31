/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Skeleton.GrammarIso
public import PricedGrammars.StructureChange.ReplicatingAnnotation
public import PricedGrammars.StructureChange.UnionComposeAdmissibility

/-!
# Inverses of a lift and of a union, as isomorphisms of grammars

Two structure changes are undone by deleting what they added. A lift adds the block productions
to each rule; keeping only the inherited productions returns the original grammar. A union adds a
fresh start over disjoint summands; preconditioning the union at the start of one summand keeps
exactly the rules reachable from it, which, for a summand whose every rule is reachable from its
start, are the rules of that summand. Both returns are isomorphisms of grammars.

## Main results

* `BlockLift.isKeptSet_inherited` — the inherited productions of a lift are a kept set: a rule
  with a block keeps the block's root production.
* `BlockLift.liftMaskInheritedIso` — **masking a lift to its inherited productions returns the
  grammar**.
* `Skeleton.ReachAgreement.preconditionIso` — an agreement from a start of a preconditioned
  grammar is an isomorphism onto the other skeleton preconditioned at the corresponding rule.
* `Skeleton.unionPreconditionIso` — **preconditioning a union at the start of a summand
  returns that summand**, for a summand preconditioned at its start.
* `ReplicatingAnnotation.exists_programMerge_eraseCoarsening` — when the start carries a single
  value, erasing the values of an annotation is a merge from the start copy.
* `Skeleton.structureChange_inverses` — the three returns together: the lift's mask, the
  annotation's erasure as a merge, and a union of admissible summands preconditioned at a summand.

## Modeling decisions

* **Through the agreement.** The union's return is read off the agreement of a
  summand with the union from its start; nothing about the union is recomputed.
* **Only the reach is asked of the summand.** The union's return needs every rule of the summand
  to be reachable from its start and nothing else (in particular no charge).

## Scope

Isomorphisms of grammars in the sense: rules, productions and multiplicities. No pricing
statement is made here; the pricing consequence is read through the isomorphism elsewhere.

## Tags

inverse, lift, union, preconditioning, isomorphism, structure change
-/

@[expose] public section

namespace PricedGrammars

namespace BlockLift

variable {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V) (ℬ : BlockSet G)

open scoped Classical in
/-- **The inherited productions of a lift keep a production at every rule**: a
rule of the lift with a block production is the root of a block, whose root node is a production
of the original rule. -/
theorem isKeptSet_inherited :
    (liftGraph G ℬ).IsKeptSet fun R =>
      Finset.univ.filter fun e : (liftGraph G ℬ).Production R => e.isLeft := by
  intro R
  have hR : Fintype.card ((liftGraph G ℬ).Production R) ≠ 0 := Fintype.card_ne_zero
  obtain ⟨e⟩ := Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero hR)
  cases e with
  | inl p => exact ⟨.inl p, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
  | inr β =>
    obtain ⟨β, hβ⟩ := β
    cases β with
    | hole => exact absurd (Finset.mem_filter.1 hβ).2 (by simp [Fragment.IsBlock, Fragment.order])
    | node p _ => exact ⟨.inl p, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩

open scoped Classical in
/-- The inherited productions of a rule of the lift, as productions of the original rule. -/
noncomputable def inheritedEquiv (R : V) :
    G.Production R ≃ ((liftGraph G ℬ).maskSub ⟨fun R =>
      Finset.univ.filter fun e : (liftGraph G ℬ).Production R => e.isLeft,
      isKeptSet_inherited G ℬ⟩).Production R where
  toFun p := ⟨Sum.inl p, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
  invFun e := Sum.getLeft e.1 (Finset.mem_filter.1 e.2).2
  left_inv _ := rfl
  right_inv e := by
    obtain ⟨e, he⟩ := e
    cases e with
    | inl p => rfl
    | inr β => exact absurd (Finset.mem_filter.1 he).2 Bool.false_ne_true

open scoped Classical in
/-- **Masking a lift to its inherited productions returns the grammar**: the rules are
untouched, the inherited productions are the original productions, and they keep their
multiplicities. -/
noncomputable def liftMaskInheritedIso :
    GrammarIso.Iso G ((liftGraph G ℬ).maskSub ⟨fun R =>
      Finset.univ.filter fun e : (liftGraph G ℬ).Production R => e.isLeft,
      isKeptSet_inherited G ℬ⟩) where
  vmap := Equiv.refl V
  emap := inheritedEquiv G ℬ
  mult_eq _ _ _ := rfl

end BlockLift

namespace Skeleton

namespace ReachAgreement

variable {V V' : Type} [Fintype V] [Fintype V'] {G : Skeleton V} {G' : Skeleton V'}
  {R₀ : V} {R₀' : V'}

/-- **An agreement from the start of a preconditioned grammar is an isomorphism** onto the other
skeleton preconditioned at the corresponding rule: every rule is reachable from the start, so the
rule bijection of the agreement is a bijection of all the rules onto the reach of the
corresponding rule. -/
noncomputable def preconditionIso (a : G.ReachAgreement G' R₀ R₀') (hpre : G.IsPreconditioned R₀) :
    GrammarIso.Iso G (G'.precondition R₀') where
  vmap := ((Equiv.subtypeUnivEquiv hpre).symm.trans a.ruleEquiv).trans
    (Equiv.subtypeEquivRight fun _ => G'.mem_reachSet.symm)
  emap R := a.productionEquiv ⟨R, hpre R⟩
  mult_eq R p S := a.mult_eq ⟨R, hpre R⟩ p ⟨S, hpre S⟩

end ReachAgreement

section Union

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {V : ι → Type} [∀ i, Fintype (V i)]
  [∀ i, DecidableEq (V i)]

/-- **Preconditioning a union at the start of a summand returns that summand**, for a summand
whose every rule is reachable from its start: the rules reachable from the summand's start in the
union are the summand's rules, with their productions and multiplicities. -/
noncomputable def unionPreconditionIso (G : ∀ i, Skeleton (V i)) (s : ∀ i, V i) (i : ι)
    (hpre : (G i).IsPreconditioned (s i)) :
    GrammarIso.Iso (G i) ((unionGraph G s).precondition (some ⟨i, s i⟩)) :=
  (unionAgreement G s i (s i)).preconditionIso hpre

end Union

end Skeleton

namespace ReplicatingAnnotation

open ReplicatingDuplication GrammarCoarsening

variable {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V) (Φ : V → Type)
  [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)]

section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **Erasing the values of an annotation is a merge** from the start copy, when the start
carries a single value: every rule and every production has a copy, and the start copy is the
only copy of the start. -/
theorem exists_programMerge_eraseCoarsening (G : Skeleton V) (s : V) (Φ : V → Type)
    [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)] [Unique (Φ s)] :
    ∃ μ : Merge (replicateGraph G Φ) ⟨s, default⟩ G,
      μ.toCoarsening = eraseCoarsening G Φ :=
  ⟨{ toCoarsening := eraseCoarsening G Φ
     vmap_surjective := fun R => ⟨⟨R, Classical.arbitrary _⟩, rfl⟩
     start_fiber := fun x hx => by
       obtain ⟨R, j⟩ := x
       change R = s at hx
       subst hx
       rw [Unique.eq_default j]
     emap_onto := fun A q =>
       ⟨⟨A, Classical.arbitrary _⟩, ⟨q, fun _ => Classical.arbitrary _⟩, rfl⟩ },
    rfl⟩

end

end ReplicatingAnnotation

section

open PricedGrammars.Skeleton

open scoped Classical in
/-- **The inverses of three structure changes.** Masking a lift to its inherited productions
returns the grammar; erasing the values of an annotation is a merge from the start copy whenever
the start carries one value; and preconditioning a union of admissible summands at the start of a
summand returns that summand. -/
theorem Skeleton.structureChange_inverses {V : Type} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (s : V) :
    (∀ (ℬ : BlockLift.BlockSet G),
      Nonempty (GrammarIso.Iso G ((BlockLift.liftGraph G ℬ).maskSub
        ⟨fun R => Finset.univ.filter fun e : (BlockLift.liftGraph G ℬ).Production R => e.isLeft,
          BlockLift.isKeptSet_inherited G ℬ⟩))) ∧
    (∀ (Φ : V → Type) [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)]
      [Unique (Φ s)],
      ∃ μ : Merge (ReplicatingDuplication.replicateGraph G Φ) ⟨s, default⟩ G,
        μ.toCoarsening = ReplicatingAnnotation.eraseCoarsening G Φ) ∧
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (Gs : ι → Skeleton V)
      (ss : ι → V) (γs : ∀ i, (Gs i).ProdFun),
      (∀ i, (Gs i).IsAdmissibleGrammar (ss i) (γs i)) →
      ∀ i : ι, Nonempty (GrammarIso.Iso (Gs i)
        ((unionGraph Gs ss).precondition (some ⟨i, ss i⟩))) :=
  ⟨fun ℬ => ⟨BlockLift.liftMaskInheritedIso G ℬ⟩,
    fun Φ _ _ _ _ => ReplicatingAnnotation.exists_programMerge_eraseCoarsening G s Φ,
    fun Gs ss _ hadm i => ⟨unionPreconditionIso Gs ss i (hadm i).preconditioned⟩⟩

end

end PricedGrammars
