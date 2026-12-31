/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.ChargeReadoutRecharge
public import PricedGrammars.StructureChange.LiftCharge
import PricedGrammars.Skeleton.ReachAcyclicDerivations
import PricedGrammars.StructureChange.AddedProductions

/-!
# Lifted skeletons: one-block sets, locality, and emphases over the family's lifted charge

Lifting a finite set `ℬ` of blocks adds to each root rule `R` one production `p_β` per block
`β`, carrying the block's content: its frontier, multiplicity counted, and its production data
(the base surcharge summed over the block's production nodes). This file collects facts about
the lifted skeleton `G[ℬ]` that hold for every cost family: the one-block set of a fragment, the
preservation of productivity, the locality of reach below the lifted roots,
the lifted operator at a rule carrying no block, node sums of grafts and base fragments, and,
over the family's charge read on the whole lifted skeleton (`BlockLift.liftFamilyCharge`), the
expansion-neutral emphasis and the reparameterisation of an emphasis into one over the
accumulated charge.

## Main definitions

* `BlockLift.singleBlock` — the one-block set of a fragment.
* `BlockLift.familyLiftNeutralDegree` — the expansion-neutral emphasis
  `ln(node sum / lifted charge)` on a lifted production, every charge read through
  `BlockLift.liftFamilyCharge`.

## Main results

* `BlockLift.mem_blocksAt_singleBlock` — a block is a block of its one-block set at its root.
* `BlockLift.liftGraph_productive` — the lift keeps a productive skeleton so.
* `BlockLift.liftGraph_reach_iff` — the reach from a rule is the same in `G[ℬ]` as in `G`.
* `BlockLift.liftGraph_chargedPhiAtShares_of_isEmpty` — at a rule carrying no block, the row of
  the lifted charged operator is the row of the base one, when the lifted charge and shares agree
  with the base ones on the rule's productions.
* `BlockLift.nodeSum_graft`, `BlockLift.nodeSum_baseFragment`, `BlockLift.liftCharge_cost`,
  `BlockLift.nodeSum_cost_baseFragment` — node sums of grafts and base fragments; a chain block
  `β'` and its base fragment `U(β')` carry one surcharge.
* `Recharge.rechargedCharge_familyLiftNeutralDegree_inr` — at the expansion-neutral emphasis
  a lifted production carries the node sum of the family's charge over its block (from the
  skeleton ticket, on a preconditioned, productive skeleton).

## Modeling decisions

* **The lifted charge is the family's charge on the whole lifted skeleton**,
  `BlockLift.liftFamilyCharge`: the emphases here read it and nothing else.
* **Universes.** The lifted skeleton needs `V : Type`.

## Scope

Nothing here reads solved charges of a lifted skeleton, and the lifted charged operator is related
to the base one only at a rule carrying no block. For a chain lift only the surcharge is related to
the base fragment's (`nodeSum_cost_baseFragment`). Nothing here identifies the expansion-neutral
emphasis with the library's `unfoldingNeutralDegree`: that identification would go through the
family's charge agreeing, on inherited productions, between the base skeleton and the whole lifted
skeleton, which is not assumed here.

## Tags

cost family, lift, locality, Diversity, emphasis
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace BlockLift

open Skeleton

variable {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-! ### The one-block set -/

/-- **The one-block set** `{β}` of a fragment `β` rooted at `R`. -/
def singleBlock {R : V} (β : Fragment G R) : BlockSet G := {⟨R, β⟩}

omit [DecidableEq V] in
/-- A block is a block of its one-block set at its root. -/
theorem mem_blocksAt_singleBlock {R : V} {β : Fragment G R} (hβ : β.IsBlock) :
    β ∈ blocksAt G (singleBlock G β) R :=
  (mem_blocksAt G).2 ⟨Finset.mem_singleton_self _, hβ⟩

/-! ### Productivity of the lift -/

/-- **The lift keeps a productive skeleton productive.** -/
theorem liftGraph_productive (ℬ : BlockSet G) (hprod : G.Productive) :
    (liftGraph G ℬ).Productive := by
  obtain ⟨hP, -, -⟩ := Skeleton.addProductions_monotone G (liftGraph G ℬ)
    (fun _ => Function.Embedding.inl) (fun _ _ _ => rfl)
  exact fun R => hP R (hprod R)

/-! ### Locality below the lifted roots -/

/-- The reach from a rule is the same in `G[ℬ]` as in `G`: the lift adds only shortcuts. -/
theorem liftGraph_reach_iff (ℬ : BlockSet G) {S T : V} :
    (liftGraph G ℬ).Reach S T ↔ G.Reach S T := by
  rw [Skeleton.reach_iff_eq_or_reach, Skeleton.reach_iff_eq_or_reach,
    reach_liftGraph_iff]

/-! ### A chain block carries the surcharge of its base fragment -/

/-- **The node sum of a graft** is the node sum of the fragment plus the node sums of the
fragments grafted at its holes. -/
theorem nodeSum_graft (γ : ∀ R : V, G.Production R → ℝ) :
    ∀ {R : V} (β : Fragment G R) (f : ∀ S, β.Hole S → Fragment G S),
      (β.graft f).nodeSum γ = β.nodeSum γ + ∑ S, ∑ s : β.Hole S, (f S s).nodeSum γ := by
  intro R β
  induction β with
  | hole R =>
    intro f
    rw [Fragment.graft_hole, Fragment.nodeSum_hole, zero_add,
      Finset.sum_eq_single R (fun S _ hS => ?_) (fun h => absurd (Finset.mem_univ R) h)]
    · rw [Fintype.sum_eq_single ⟨PUnit.unit, rfl⟩ fun x hx => absurd (Subtype.ext rfl) hx]
    · have : IsEmpty ((Fragment.hole R : Fragment G R).Hole S) := ⟨fun x => hS x.2.symm⟩
      exact Finset.sum_of_isEmpty _
  | node p ch ih =>
    intro f
    rw [Fragment.graft_node, Fragment.nodeSum_node, Fragment.nodeSum_node, add_assoc]
    congr 1
    have key : ∀ S, ∑ s : (Fragment.node p ch).Hole S, (f S s).nodeSum γ =
        ∑ T, ∑ i, ∑ s : (ch T i).Hole S, (f S ⟨T, i, s⟩).nodeSum γ := fun S =>
      (Fintype.sum_sigma (fun x : (Σ T, Σ i : Fin (G.mult _ p T), (ch T i).Hole S) =>
        (f S x).nodeSum γ)).trans (Finset.sum_congr rfl fun T _ => Fintype.sum_sigma _)
    calc ∑ T, ∑ i, ((ch T i).graft fun S s => f S ⟨T, i, s⟩).nodeSum γ
        = ∑ T, ∑ i, ((ch T i).nodeSum γ +
            ∑ S, ∑ s : (ch T i).Hole S, (f S ⟨T, i, s⟩).nodeSum γ) :=
          Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun i _ => ih T i _
      _ = ∑ T, ∑ i, (ch T i).nodeSum γ +
            ∑ T, ∑ i, ∑ S, ∑ s : (ch T i).Hole S, (f S ⟨T, i, s⟩).nodeSum γ := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun T _ => Finset.sum_add_distrib
      _ = ∑ T, ∑ i, (ch T i).nodeSum γ + ∑ S, ∑ s : (Fragment.node p ch).Hole S,
            (f S s).nodeSum γ := by
          congr 1
          simp_rw [key]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun T _ => Finset.sum_comm

/-- **The base fragment of a fragment of `G[ℬ]` has the node sum of its lifted charge**: for every
production function `γ` of `G`, the node sum of `γ` over `U(β')` is the node sum over `β'` of the
lifted-block charge `liftCharge G ℬ γ`. -/
theorem nodeSum_baseFragment (ℬ : BlockSet G) (γ : ∀ R : V, G.Production R → ℝ) :
    ∀ {R : V} (β' : Fragment (liftGraph G ℬ) R),
      (baseFragment G ℬ β').nodeSum γ = β'.nodeSum (liftCharge G ℬ γ) := by
  intro R β'
  induction β' with
  | hole R => rfl
  | node e ch ih =>
    cases e with
    | inl p =>
      change γ _ p + ∑ S, ∑ i, (baseFragment G ℬ (ch S i)).nodeSum γ =
        γ _ p + ∑ S, ∑ i, (ch S i).nodeSum (liftCharge G ℬ γ)
      simp_rw [ih]
    | inr β =>
      change (β.1.graft fun S s => baseFragment G ℬ (ch S (β.1.holeEquiv S s))).nodeSum γ =
        β.1.nodeSum γ + ∑ S, ∑ i, (ch S i).nodeSum (liftCharge G ℬ γ)
      rw [nodeSum_graft]
      congr 1
      exact Finset.sum_congr rfl fun S _ =>
        Fintype.sum_equiv (β.1.holeEquiv S) _ _ fun s => ih S _

/-- The lifted-block charge of the surcharge field is the surcharge field of the lifted
skeleton. -/
theorem liftCharge_cost (ℬ : BlockSet G) : liftCharge G ℬ G.cost = (liftGraph G ℬ).cost := by
  funext R e
  cases e <;> rfl

/-- **A chain block carries the surcharge of its base fragment**: the base surcharge summed over
`U(β')` is the lifted skeleton's surcharge summed over `β'`, so the production `p_{β'}` of a
chain lift and the production `p_{U(β')}` of the base lift carry one surcharge. -/
theorem nodeSum_cost_baseFragment (ℬ : BlockSet G) {R : V} (β' : Fragment (liftGraph G ℬ) R) :
    (baseFragment G ℬ β').nodeSum G.cost = β'.nodeSum (liftGraph G ℬ).cost := by
  rw [nodeSum_baseFragment, liftCharge_cost]

end BlockLift

/-! ### Emphases over the family's lifted charge -/

namespace BlockLift

open Skeleton BlockLift

variable {V : Type} [Fintype V] [DecidableEq V] (F : CostFamily V) (G : Skeleton V)
  (ℬ : BlockSet G)

/-- **The expansion-neutral emphasis of a family**: `0` on an inherited production, and
`ln(Σ_{v ∈ β} γ̄(p_v) / γ̄(p_β))` on the production of a block, `γ̄` the lifted charge
everywhere — the family's charge on the lifted skeleton, `liftFamilyCharge`. JUNK VALUE: `0` where
the sum or `γ̄(p_β)` is `0`. -/
noncomputable def familyLiftNeutralDegree : (liftGraph G ℬ).ProdFun
  | _, .inl _ => 0
  | R, .inr β =>
      Real.log ((β.1).nodeSum (fun S p => liftFamilyCharge G ℬ F S (.inl p)) /
        liftFamilyCharge G ℬ F R (.inr β))

/-- An inherited production carries no expansion-neutral emphasis. -/
@[simp]
lemma familyLiftNeutralDegree_inl {R : V} (p : G.Production R) :
    familyLiftNeutralDegree F G ℬ R (.inl p) = 0 := rfl

/-- On a lifted production the expansion-neutral emphasis is the log of the node sum over the
lifted charge. -/
@[simp]
lemma familyLiftNeutralDegree_inr {R : V} (β : blocksAt G ℬ R) :
    familyLiftNeutralDegree F G ℬ R (.inr β) =
      Real.log ((β.1).nodeSum (fun S p => liftFamilyCharge G ℬ F S (.inl p)) /
        liftFamilyCharge G ℬ F R (.inr β)) := rfl

end BlockLift

namespace Recharge

open Skeleton BlockLift

/-- **At the expansion-neutral emphasis a lifted production carries the node sum**: re-charging
the family's charge on the lift by the expansion-neutral emphasis gives the production of a block
the sum of the family's charge over the block's (inherited) productions. The family holds the
skeleton ticket and the base skeleton is preconditioned and productive, so both the
lifted charge and the node sum are positive. -/
theorem rechargedCharge_familyLiftNeutralDegree_inr {V : Type} [Fintype V] [DecidableEq V]
    (F : PricedGrammars.CostFamily V) (G : PricedGrammars.Skeleton V)
    (ℬ : PricedGrammars.BlockLift.BlockSet G) (hF : F.HasSkeletonTicket) {s : V}
    (hpre : G.IsPreconditioned s) (hprod : G.Productive) {R : V}
    (β : ↥(PricedGrammars.BlockLift.blocksAt G ℬ R)) :
    PricedGrammars.Recharge.rechargedCharge
    (PricedGrammars.BlockLift.liftFamilyCharge G ℬ F)
    (PricedGrammars.BlockLift.familyLiftNeutralDegree F G ℬ) R (Sum.inr β) =
    PricedGrammars.BlockLift.Fragment.nodeSum
    (fun S q ↦ PricedGrammars.BlockLift.liftFamilyCharge G ℬ F S (Sum.inl q))
    (↑β : PricedGrammars.BlockLift.Fragment G R) := by
  have hl := liftGraph_isPreconditioned_productive G ℬ hpre hprod
  have hadm := hF.isAdmissibleGrammar hl.1 hl.2
  have hpos : ∀ (S : V) (e : (liftGraph G ℬ).Production S), 0 < liftFamilyCharge G ℬ F S e :=
    hadm.charge_pos
  have hβ : (β.1).order ≠ 0 := by
    have := ((mem_blocksAt G).1 β.2).2
    unfold Fragment.IsBlock at this
    omega
  have hN : 0 < (β.1).nodeSum fun S q => liftFamilyCharge G ℬ F S (Sum.inl q) :=
    nodeSum_pos (fun S q => hpos S (Sum.inl q)) hβ
  change liftFamilyCharge G ℬ F R (Sum.inr β) *
      Real.exp (Real.log (((β.1).nodeSum fun S q => liftFamilyCharge G ℬ F S (Sum.inl q)) /
        liftFamilyCharge G ℬ F R (Sum.inr β))) = _
  have key : ∀ a b : ℝ, 0 < a → 0 < b → a * Real.exp (Real.log (b / a)) = b := by
    intro a b ha hb
    rw [Real.exp_log (div_pos hb ha)]
    field_simp
  exact key _ _ (hpos R _) hN

end Recharge

open PricedGrammars.Skeleton in
/-- At a rule carrying no block, the row of the lifted operator is the row of the base operator,
when the lifted charge and shares agree with the base ones on the rule's productions. -/
theorem BlockLift.liftGraph_chargedPhiAtShares_of_isEmpty {V : Type} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V)
    (ℬ : PricedGrammars.BlockLift.BlockSet G) {γ m : G.ProdFun}
    {γ' m' : (PricedGrammars.BlockLift.liftGraph G ℬ).ProdFun} (x : V → ℝ) {R : V}
    (hR : IsEmpty ↥(PricedGrammars.BlockLift.blocksAt G ℬ R))
    (hγ : ∀ (p : G.Production R), γ' R (Sum.inl p) = γ R p)
    (hm : ∀ (p : G.Production R), m' R (Sum.inl p) = m R p) :
        (PricedGrammars.BlockLift.liftGraph
    G ℬ).chargedPhiAtShares γ' m' x R = G.chargedPhiAtShares γ m x R := by
  have hcard : (blocksAt G ℬ R).card = 0 := by
    rw [Finset.card_eq_zero]
    exact Finset.isEmpty_coe_sort.mp hR
  have hn : (liftGraph G ℬ).n R = G.n R := by rw [liftGraph_n, hcard, add_zero]
  unfold chargedPhiAtShares
  rw [hn]
  congr 1
  rw [show (∑ e : (liftGraph G ℬ).Production R, m' R e * ((liftGraph G ℬ).prodCharge γ' x e)⁻¹) =
      ∑ e : G.Production R ⊕ blocksAt G ℬ R, m' R e * ((liftGraph G ℬ).prodCharge γ' x e)⁻¹ from
          rfl,
    Fintype.sum_sum_type]
  have h0 : ∑ β : blocksAt G ℬ R,
      m' R (.inr β) * ((liftGraph G ℬ).prodCharge γ' x (.inr β))⁻¹ = 0 := by
    have := hR
    exact Fintype.sum_empty _
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hm p]
  congr 2
  change γ' R (.inl p) + _ = _
  rw [hγ p]
  rfl

end PricedGrammars
