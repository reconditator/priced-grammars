/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.KeptRestrictionRecord
public import PricedGrammars.StructureChange.ReferenceInlining
import PricedGrammars.Charge.DerivationChargeLinearity
import PricedGrammars.DerivationLaw.Visitation.VisitationNeumann

/-!
# Inlining a reference: admissibility, the derivation set, the carried law, the round trip

Inlining a rule `X` at a child occurrence `i` of a production `p` of a rule `R` (an `InlineSite`)
replaces `p` by one production `p[i := x]` per production `x` of `X`, and preconditioning at the
start prunes `X` when `X` is not the start and nothing else references it. The inlining does the
following to an admissible grammar, the declaration named where another module proves it:

* the preconditioned result is preconditioned and productive
  (`Skeleton.precondition_isPreconditioned_productive` at `InlineSite.graph_productive`), so
  admissible under every family holding the skeleton ticket;
* the tree map (`InlineSite.contract`) is a bijection read from the root down
  (`InlineSite.contract_bijective`, `InlineSite.contract_node_prod`), and a derivation has the nodes
  of its image plus one per lifted node of the image (`InlineSite.nodeCount_contract`) — one per use
  of `p` when `X ≠ R`;
* under a data-charge family every production but the lifted ones keeps its charge and a lifted
  production is charged on its content; accumulated surcharges are kept, accumulated step charges
  fall by one per lifted node; the law of a pricing of `G`, carried along the tree map, is the
  pricing of the result at exactly one share vector at every positive charge
  (`InlineSite.existsUnique_chart_eq_preconditionedRows`);
* at a start that derives within the inline's kept set on the lift, reinstating the restriction
  along the kept set by its own record and masking the lifted productions returns `G` up to
  isomorphism, and inlining the fresh rule of a factoring undoes the factoring
  (`Factoring.inlineSite_iso`).

## Main results

* `InlineSite.liftedUses_contract_of_ne` — when the inlined rule is not the rule holding the
  reference, the lifted nodes of the image of a derivation are its uses of `p`.
* `InlineSite.derivCharge_stepCharge_contract` — the accumulated step charge falls by one per lifted
  node of the image.
* `InlineSite.sum_graph_mult_liftedProduction` — the reference count of a lifted production, without
  subtraction.
* `InlineSite.charge_baseProduction_of_dataCharge`,
  `InlineSite.charge_liftedProduction_of_dataCharge` — under a data-charge family, the charges of
  the inherited and the lifted productions.
* `InlineSite.derivCharge_stepCharge_contract_add_prodCount` — the accumulated step charge falls by
  one per use of `prod` when the inlined rule is not the rule holding the reference.
* `InlineSite.prob_treeMap_preconditionedRows` — the carried law gives every derivation's image
  the likelihood of the derivation.
* `InlineSite.isKeptSet_undoMask` — the productions of the reinstated restriction of the lift
  matched with inherited productions (the undo family `InlineSite.undoFamilyA`) keep a production
  at every rule.
* `InlineSite.nonempty_iso_maskSub_reinstate` — the unmask round trip returns `G`, at a start that
  derives within the kept set (where the restriction along it is formed).

## Modeling decisions

* **Lifted nodes against uses of `p`.** The count of uses of `p` is read through the accumulated
  charge of the indicator of `p`, which the tree map carries to the indicator of the lifted
  productions when the inlined rule differs from the rule holding the reference.
* **The round trip composes isomorphisms.** The reinstatement of the restriction along the kept
  set by its own record is isomorphic to the lift (`ChangeRecord.reinstateKeptRestrictionIso`);
  restricted to the inherited productions it is isomorphic to the lift masked to its inherited
  productions, which is isomorphic to `G` (`BlockLift.liftMaskInheritedIso`). The restriction
  along the kept set is formed only where the start derives within it, so the round trip takes
  that proof.

## Scope

Everything here is about the skeleton, the accumulated charges and the carried law of a pricing.
Nothing about a re-solved base of the result.

## Tags

structure change, inlining, admissible, tree map, carried law, round trip
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

namespace InlineSite

open BlockLift

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} (ι : G.InlineSite)

/-! ### Lifted nodes and uses of the inlined production -/

open Classical in
/-- The **indicator of the inlined production** `prod`, as a charge of `G`. -/
noncomputable def prodIndicator : ∀ R : V, G.Production R → ℝ := fun R q =>
  if (⟨R, q⟩ : Σ R', G.Production R') = ⟨ι.rule, ι.prod⟩ then 1 else 0

/-- The accumulated indicator of `prod` counts the uses of `prod`. -/
theorem derivCharge_prodIndicator {R : V} (τ : G.Derivation R) :
    BlockLift.derivCharge ι.prodIndicator τ = (ResidualLedger.prodCount G ι.prod τ : ℝ) := by
  classical
  rw [derivCharge_eq_pathStat, pathStat_eq_sum_useCount, ← VisitationNeumann.useCount_eq]
  unfold prodIndicator
  simp only [Sigma.eta, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ (⟨ι.rule, ι.prod⟩ : Σ R', G.Production R'),
    if_pos (Finset.mem_univ _)]

/-- When the inlined rule is not the rule holding the reference, the number of nodes of a derivation
applying a lifted production is its accumulated carried indicator of `prod`. -/
theorem liftedUses_eq_derivCharge_inlinedCharge (hne : ι.target ≠ ι.rule) {R : V}
    (w : ι.graph.Derivation R) :
    (ι.liftedUses w : ℝ) = BlockLift.derivCharge (ι.inlinedCharge ι.prodIndicator) w := by
  induction w with
  | @node R e ch ih =>
    rw [BlockLift.derivCharge_node]
    rcases ι.production_cases e with ⟨q, hq, rfl⟩ | ⟨x, hx⟩
    · rw [liftedUses_baseProduction, inlinedCharge_baseProduction]
      unfold prodIndicator
      rw [if_neg hq, zero_add]
      push_cast
      exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun i _ => ih S i
    · obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 hx
      obtain rfl := eq_of_heq h
      rw [liftedUses_liftedProduction, inlinedCharge_liftedProduction]
      unfold prodIndicator
      rw [if_pos rfl, if_neg fun h => hne (Sigma.mk.inj_iff.1 h).1, add_zero]
      push_cast
      exact congrArg _ (Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun i _ => ih S i)

/-- **One lifted node per use of `prod`**: when the inlined rule is not the rule holding the
reference, the number of lifted nodes of the image of a derivation under the tree map is the number
of its nodes applying `prod`. -/
theorem liftedUses_contract_of_ne (hne : ι.target ≠ ι.rule) {R : V} (τ : G.Derivation R) :
    ι.liftedUses (ι.contract τ) = ResidualLedger.prodCount G ι.prod τ := by
  have h := ι.liftedUses_eq_derivCharge_inlinedCharge hne (ι.contract τ)
  rw [derivCharge_contract, derivCharge_prodIndicator] at h
  exact_mod_cast h

/-! ### Accumulated charges -/

/-- **The accumulated surcharge is kept** by the tree map. -/
theorem derivCharge_cost_contract {R : V} (τ : G.Derivation R) :
    BlockLift.derivCharge ι.graph.cost (ι.contract τ) = BlockLift.derivCharge G.cost τ := by
  rw [← ι.inlinedCharge_cost, derivCharge_contract]

/-- **The accumulated step charge falls by one per lifted node** of the image. -/
theorem derivCharge_stepCharge_contract {R : V} (τ : G.Derivation R) :
    BlockLift.derivCharge ι.graph.stepCharge (ι.contract τ) + ι.liftedUses (ι.contract τ) =
      BlockLift.derivCharge G.stepCharge τ := by
  rw [BlockLift.derivCharge_stepCharge, BlockLift.derivCharge_stepCharge,
      ι.derivCharge_cost_contract,
    ← ι.nodeCount_contract τ]
  push_cast
  ring

/-- **The reference count of a lifted production**, without subtraction: the references of `prod`
less the inlined one, plus the references of the production `x` of the inlined rule. -/
theorem sum_graph_mult_liftedProduction (x : G.Production ι.target) :
    (∑ S, ι.graph.mult ι.rule (ι.liftedProduction x) S) + 1 =
      ∑ S, G.mult ι.rule ι.prod S + ∑ S, G.mult ι.target x S := by
  have h := Finset.sum_congr rfl fun S (_ : S ∈ Finset.univ) => ι.block_frontierMult x S
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ _),
    Finset.sum_add_distrib] at h
  exact h

/-! ### Charges, the carried law and the round trip -/

/-- **A production other than `prod` keeps its charge** under a data-charge family (a function `φ`
of surcharge and reference count). -/
theorem charge_baseProduction_of_dataCharge (F : CostFamily V) (φ : ℝ → ℕ → ℝ)
    (hF : ∀ (H : Skeleton V) (R : V) (p : H.Production R),
      F.charge H R p = φ (H.cost R p) (∑ S, H.mult R p S))
    {R : V} (q : G.Production R) (hq : (⟨R, q⟩ : Σ R', G.Production R') ≠ ⟨ι.rule, ι.prod⟩) :
    F.charge ι.graph R (ι.baseProduction q hq) = F.charge G R q := by
  rw [hF, hF]
  rfl

/-- **The lifted production of a production `x` of the inlined rule is charged on the summed
surcharge** of `prod` and `x` and on its own reference count, under a data-charge family (a function
`φ` of surcharge and reference count). -/
theorem charge_liftedProduction_of_dataCharge (F : CostFamily V) (φ : ℝ → ℕ → ℝ)
    (hF : ∀ (H : Skeleton V) (R : V) (p : H.Production R),
      F.charge H R p = φ (H.cost R p) (∑ S, H.mult R p S))
    (x : G.Production ι.target) :
    F.charge ι.graph ι.rule (ι.liftedProduction x) =
      φ (G.cost ι.rule ι.prod + G.cost ι.target x)
        (∑ S, ι.graph.mult ι.rule (ι.liftedProduction x) S) := by
  rw [hF, graph_cost_liftedProduction]

/-- **The accumulated step charge falls by one per use of `prod`** when the inlined rule is not
the rule holding the reference. -/
theorem derivCharge_stepCharge_contract_add_prodCount (hne : ι.target ≠ ι.rule) {R : V}
    (τ : G.Derivation R) :
    BlockLift.derivCharge ι.graph.stepCharge (ι.contract τ) +
        ResidualLedger.prodCount G ι.prod τ =
      BlockLift.derivCharge G.stepCharge τ := by
  rw [← ι.liftedUses_contract_of_ne hne τ]
  exact_mod_cast ι.derivCharge_stepCharge_contract τ

/-- **The carried law gives every derivation's image the likelihood of the derivation**: for every
production function `P` of `G`, carried to the preconditioned result. -/
theorem prob_treeMap_preconditionedRows (s : V) (P : G.ProdFun) (τ : G.Derivation s) :
    (ι.treeMap s τ).prob (ι.preconditionedRows s P) = τ.prob P :=
  calc (ι.treeMap s τ).prob (ι.preconditionedRows s P)
      = ((ι.graph.preconditionCoarsening s).forget (ι.graph.reachStart s)
          (ι.treeMap s τ)).prob (ι.carriedRows P) :=
        (prob_preconditionCoarsening_forget ι.graph s _ _).symm
    _ = (ι.contract τ).prob (ι.carriedRows P) :=
        congrArg (Derivation.prob (ι.carriedRows P)) (ι.forget_treeMap s τ)
    _ = τ.prob P := ι.prob_contract _ τ

/-- **The undo family of an inlining**: on the restriction of the lift along the inline's kept set
at a start `s` that derives within it, reinstated by its own record
(`ChangeRecord.keptRestrictionRecord`), the productions whose match on the lift is inherited
(`isLeft`), i.e. not a lifted production. -/
noncomputable def undoFamilyA (s : V) (hs : (liftGraph G ι.blocks).IsMaskProductive ι.keptSet s)
    (x : {R : V // R ∈ (liftGraph G ι.blocks).keptReachSet ι.keptSet s hs} ⊕
      {R : V // R ∉ (liftGraph G ι.blocks).keptReachSet ι.keptSet s hs}) :
    Finset ((ChangeRecord.reinstate ((liftGraph G ι.blocks).restrictToKept ι.keptSet s hs)
      (ChangeRecord.keptRestrictionRecord (liftGraph G ι.blocks) ι.keptSet s hs)).Production x) :=
  Finset.univ.filter fun e =>
    (ChangeRecord.reinstateKeptRestrictionEquiv (liftGraph G ι.blocks) ι.keptSet s hs x e).isLeft

/-- **The productions whose match is inherited keep a production at every rule** of the
restriction of the lift along the inline's kept set reinstated by its own record (the undo family
`undoFamilyA`), at a start that derives within the kept set: a rule matches a
rule of the lift, where an inherited production is kept
(`BlockLift.isKeptSet_inherited`). -/
theorem isKeptSet_undoMask (G : Skeleton V) (s : V) (ι : G.InlineSite)
    (hs : (liftGraph G ι.blocks).IsMaskProductive ι.keptSet s) :
    (ChangeRecord.reinstate ((liftGraph G ι.blocks).restrictToKept ι.keptSet s hs)
      (ChangeRecord.keptRestrictionRecord (liftGraph G ι.blocks) ι.keptSet s hs)).IsKeptSet
      (ι.undoFamilyA s hs) := by
  intro x
  obtain ⟨e, he⟩ := isKeptSet_inherited G ι.blocks
    (ChangeRecord.keptRestoredRule (liftGraph G ι.blocks) ι.keptSet s hs x)
  refine ⟨(ChangeRecord.reinstateKeptRestrictionEquiv (liftGraph G ι.blocks) ι.keptSet s hs
    x).symm e, ?_⟩
  simp only [undoFamilyA, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.apply_symm_apply] at he ⊢
  exact he

/-- **The unmask round trip of an inlining.** At a start that derives within the inline's kept
set on the lift of the two-node blocks, reinstating the restriction along the kept set by its own
record (the deleted rules and productions, the inlined production among them) and masking the
productions matched with lifted ones returns `G` up to isomorphism. -/
theorem nonempty_iso_maskSub_reinstate (s : V)
    (hs : (liftGraph G ι.blocks).IsMaskProductive ι.keptSet s) :
    Nonempty (GrammarIso.Iso
      ((ChangeRecord.reinstate ((liftGraph G ι.blocks).restrictToKept ι.keptSet s hs)
          (ChangeRecord.keptRestrictionRecord (liftGraph G ι.blocks) ι.keptSet s hs)).maskSub
        ⟨ι.undoFamilyA s hs, isKeptSet_undoMask G s ι hs⟩)
      G) := by
  refine ⟨GrammarIso.Iso.trans
    ((ChangeRecord.reinstateKeptRestrictionIso (liftGraph G ι.blocks) ι.keptSet s hs).maskSub _
      _ fun x e => ?_)
    (BlockLift.liftMaskInheritedIso G ι.blocks).symm⟩
  simp only [undoFamilyA, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

end InlineSite

end Skeleton

end PricedGrammars
