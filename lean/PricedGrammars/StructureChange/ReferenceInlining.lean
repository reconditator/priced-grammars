/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.DerivationLaw.BranchingProcess.FragmentFillLikelihood
public import PricedGrammars.Skeleton.FragmentCut
public import PricedGrammars.StructureChange.CarriedTriple
public import PricedGrammars.StructureChange.FactoringInlining
public import PricedGrammars.Sweep.Ramp.CounterLawDoors -- shake: keep (name)
import PricedGrammars.StructureChange.LiftUnfoldCharge

/-!
# Inlining a reference: lift the two-node blocks, mask the production

Inlining a rule `X` at a child occurrence `i` of a production `p` of a rule `R` replaces `p` by one
production `p[i := x]` per production `x` of `X`: the body of `p` with the occurrence `i` replaced
by the body of `x`, its data the two productions' summed data. It is built from the block
operations. The node applying `p` together with its child at `i` applying `x` is a *two-node block*;
lifting the blocks of all the productions `x` adds the productions `p[i := x]` to `R`, and masking
`p` removes it. Preconditioning at the start then prunes `X` when `X` is not the start and nothing
else references it.

The tree map reads a derivation from the root down: a node applying `p` whose child at `i` applies
`x` becomes one node applying `p[i := x]`, the other children of both nodes becoming its children.
It is defined as the inverse of the *expansion*, which replaces every node of a lifted production
by its two-node block, and the expansion is proved bijective.

## Main definitions

* `Skeleton.InlineSite` — the reference to inline: rule, production, inlined rule, child occurrence.
* `InlineSite.block`, `InlineSite.blocks` — the two-node block of a production of the inlined rule,
  and the block set of all of them.
* `InlineSite.keptSet`, `InlineSite.graph` — the kept set masking the inlined production, and the
  inlined skeleton (lift, then mask); `InlineSite.baseProduction`, `InlineSite.liftedProduction` its
  productions.
* `InlineSite.expand`, `InlineSite.contract`, `InlineSite.contractEquiv` — the expansion and its
  inverse, the tree map.
* `InlineSite.liftedUses` — the number of nodes of a lifted production in a derivation.
* `InlineSite.inlinedCharge`, `InlineSite.carriedRows` — a charge and rows of `G` carried to the
  inlined skeleton (summed, resp. multiplied, over the two-node block at a lifted production).
* `InlineSite.treeMap`, `InlineSite.preconditionedRows`, `InlineSite.change` — the tree map onto the
  preconditioned result, the carried rows there, and the inlining as a structure change.
* `Factoring.inlineSite` — the reference to the fresh rule of a factoring.
* `Factoring.inlineSiteProductionMap` — the production map of the inlined factoring at an old
  rule:
  a kept production is itself, the lifted production is the factored production.
* `Factoring.inlineSkeletonIso` — the inlined skeleton of a factoring, preconditioned at
  `some s`, as an isomorphism of skeletons with starts onto `G` (for `G` preconditioned at `s`).

## Main results

* `InlineSite.block_order`, `block_nodeSum`, `block_nodeProd`, `block_frontierMult` — the block has
  two nodes, the summed data, the product of rows and the frontier of `p[i := x]`.
* `InlineSite.graph_n_rule`, `graph_n_of_ne` — production counts
  of the inlined skeleton; `InlineSite.graph_productive` — the inlined skeleton of a
  productive grammar is productive.
* `InlineSite.expand_bijective`, `contract_bijective`, `treeMap_bijective` — the tree maps are
  bijections.
* `InlineSite.contract_node_of_ne`, `contract_fill_block`, `contract_node_prod` — the root-down
  equations of the tree map.
* `Skeleton.exists_mult_eq_ite_of_sum_eq_one`, `InlineSite.mult_prod_of_sum_eq_one`,
  `InlineSite.graph_mult_liftedProduction_of_sum_eq_one` — a one-reference production holds exactly
  one rule, once (at an inlining site, the inlined rule), and the lifted production of a
  one-reference inlined production holds what the production `x` of the inlined rule holds.
* `InlineSite.nodeCount_contract` — a derivation has the nodes of its image plus one per lifted
  node of the image.
* `InlineSite.derivCharge_contract`, `InlineSite.prob_contract` — the accumulated charge and the
  likelihood are carried along the tree map.
* `Factoring.inlineSite_blocks`, `Factoring.inlineSite_iso` — the block set of the fresh reference
  is the one-block set of the factoring's two-node fragment, and, for `G` preconditioned at `s`,
  inlining it and preconditioning at the start `some s` returns `G` up to isomorphism.
* `Factoring.inlineSite_reach` — after the inlining the fresh rule is unreachable from an old
  start of a preconditioned grammar, and every old rule is reachable.
* `Factoring.inlineSiteProductionMap_bijective`, `mult_inlineSiteProductionMap`,
  `cost_inlineSiteProductionMap`
  — the production map is a bijection at every old rule keeping references and surcharges.
* `InlineSite.isMaskProductive_lift_of_isProductive` — inlining keeps every finite derivation: a
  rule from which a derivation finishes in `G` derives within the inline's kept set on the lift;
  `InlineSite.usedReaches_of_usedReaches_lift` — a rule reached on the lift through the kept set
  is reached in `G`.
* `InlineSite.not_isMaskRefused_lift` — the inline's mask on the lift is not refused at `s` when
  every rule the start reaches in `G` finishes; `not_isMaskRefused_lift_of_productive`,
  `not_isMaskRefused_lift_of_isAdmissibleGrammar` — hence on every productive and every
  admissible grammar.

## Modeling decisions

* **Lift, then mask.** The inlined skeleton is the unmasked subgraph of the block lift, on the
  rules of `G` (no fresh rule). The lifted production of `x` references the frontier of its block;
  its surcharge is the block's summed surcharge. The undoing of a factoring then reduces to the one
  (`Factoring.inline_iso`).
* **Holes are numbered arbitrarily.** The children of a lifted node are matched with the holes of
  its block through `BlockLift.Fragment.holeEquiv`, a fixed but arbitrary numbering; no order of
  the occurrences is modelled.
* **The inlined rule has a production** (every rule of a finite skeleton has one): otherwise no
  derivation could apply `p`, and the tree map would not be total. It is also the inlining's
  formation fact: `rule` gains a lifted production for every production of the inlined rule, so
  the inlining never deletes a rule's only production, and `InlineSite.keptSet` is a kept set.
* **The tree map is the inverse of the expansion.** Read from the root down, a chain of uses of
  `p` at the occurrence `i` (when `X = R`) pairs up from the top; the node count is stated through
  the number of lifted nodes of the image.
* **Carried rows name a target.** `carriedRows` and `preconditionedRows` name the law carried
  along the tree map; no row is installed or edited. A pricing of the result installs a share
  vector (the chart's read-off of the target), and the charge and shares of `change` are supplied.

## Scope

Definitions, the bijection of the tree maps, the bookkeeping identities (including those at a
one-reference production) and the productivity of the inlined skeleton only. Nothing here proves
that the preconditioned result is admissible, that the carried law is the pricing of the result at
some share vector, or anything about a re-solved base; the number of lifted nodes of the image is
not identified with the number of uses of `p` (when `X ≠ R` the two are equal:
`InlineSite.liftedUses_contract_of_ne`). The skeleton round trip with a factoring is stated, as a
grammar isomorphism and, with starts and named productions, as a skeleton isomorphism; no pricing of
either side is compared here. The round trip with the unmask of `p` is not stated.

## Tags

structure change, inlining, block lift, mask, tree map, bijection, summed data
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

open BlockLift

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Replacing one child occurrence changes a sum over the occurrences by the difference of the
two values there. -/
theorem sum_replaceChild_add {G : Skeleton V} {F : V → Type} {M : Type*}
    [AddCommMonoid M] {R : V} {p : G.Production R} (f : ∀ T, Fin (G.mult R p T) → F T) {S : V}
    (i : Fin (G.mult R p S)) (v : F S) (h : ∀ T, F T → M) :
    (∑ T, ∑ j, h T (replaceChild f i v T j)) + h S (f S i) =
      (∑ T, ∑ j, h T (f T j)) + h S v := by
  have key : ∀ g : ∀ T, Fin (G.mult R p T) → F T,
      ∑ T, ∑ j, h T (g T j) = ∑ c : Σ U, Fin (G.mult R p U), h c.1 (g c.1 c.2) := by
    intro g
    rw [Fintype.sum_sigma]
  rw [key, key]
  have hu : ∀ c : Σ U, Fin (G.mult R p U), h c.1 (replaceChild f i v c.1 c.2) =
      Function.update (fun c : Σ U, Fin (G.mult R p U) => h c.1 (f c.1 c.2)) ⟨S, i⟩ (h S v) c := by
    intro c
    by_cases hc : c = ⟨S, i⟩
    · subst hc
      rw [Function.update_self, replaceChild_self]
    · rw [Function.update_of_ne hc, replaceChild_of_ne _ _ _ hc]
  simp_rw [hu]
  rw [Finset.sum_update_of_mem (Finset.mem_univ _)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨S, i⟩ : Σ U, Fin (G.mult R p U)))]
  simp only [add_comm, add_left_comm, Finset.sdiff_singleton_eq_erase]

/-- Replacing one child occurrence changes a product over the occurrences by the ratio of the two
values there (stated without division). -/
theorem prod_replaceChild_mul {G : Skeleton V} {F : V → Type} {M : Type*}
    [CommMonoid M] {R : V} {p : G.Production R} (f : ∀ T, Fin (G.mult R p T) → F T) {S : V}
    (i : Fin (G.mult R p S)) (v : F S) (h : ∀ T, F T → M) :
    (∏ T, ∏ j, h T (replaceChild f i v T j)) * h S (f S i) =
      (∏ T, ∏ j, h T (f T j)) * h S v := by
  have key : ∀ g : ∀ T, Fin (G.mult R p T) → F T,
      ∏ T, ∏ j, h T (g T j) = ∏ c : Σ U, Fin (G.mult R p U), h c.1 (g c.1 c.2) := by
    intro g
    rw [Fintype.prod_sigma]
  rw [key, key]
  have hu : ∀ c : Σ U, Fin (G.mult R p U), h c.1 (replaceChild f i v c.1 c.2) =
      Function.update (fun c : Σ U, Fin (G.mult R p U) => h c.1 (f c.1 c.2)) ⟨S, i⟩ (h S v) c := by
    intro c
    by_cases hc : c = ⟨S, i⟩
    · subst hc
      rw [Function.update_self, replaceChild_self]
    · rw [Function.update_of_ne hc, replaceChild_of_ne _ _ _ hc]
  simp_rw [hu]
  rw [Finset.prod_update_of_mem (Finset.mem_univ _)]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨S, i⟩ : Σ U, Fin (G.mult R p U)))]
  simp only [mul_comm, mul_left_comm, Finset.sdiff_singleton_eq_erase]

omit [DecidableEq V] in
/-- A derivation placed at a hole of a fragment has at most the nodes of the filled derivation,
less the fragment's own. -/
theorem nodeCount_add_order_le_fill {G : Skeleton V} {R : V} (β : Fragment G R)
    (g : ∀ S, β.Hole S → G.Derivation S) (S : V) (s : β.Hole S) :
    DerivationLaw.nodeCount (g S s) + β.order ≤ DerivationLaw.nodeCount (β.fill g) := by
  classical
  rw [Fragment.nodeCount_fill]
  have h := (Finset.single_le_sum (f := fun s => DerivationLaw.nodeCount (g S s))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)).trans
    (Finset.single_le_sum (f := fun S => ∑ s, DerivationLaw.nodeCount (g S s))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ S))
  omega

variable (G : Skeleton V)

/-- A **reference to inline**: a production `prod` of a rule `rule`, and one of its child
occurrences `ref`, standing at the rule `target`. -/
structure InlineSite where
  /-- The rule whose production holds the reference. -/
  rule : V
  /-- The production holding the reference. -/
  prod : G.Production rule
  /-- The referenced (inlined) rule. -/
  target : V
  /-- The child occurrence of `target` in `prod` that is inlined. -/
  ref : Fin (G.mult rule prod target)

namespace InlineSite

variable {G} (ι : G.InlineSite)

/-- The **two-node block** of the site at a production `x` of the inlined rule: `prod` at the
root, `x` at the inlined occurrence, and holes at every other occurrence of both. -/
def block (x : G.Production ι.target) : Fragment G ι.rule :=
  .node ι.prod (replaceChild (F := Fragment G) (fun S _ => Fragment.hole S) ι.ref
    (Fragment.node x fun T _ => Fragment.hole T))

/-- Unfolding the two-node block. -/
theorem block_eq (x : G.Production ι.target) :
    ι.block x = .node ι.prod (replaceChild (F := Fragment G) (fun S _ => Fragment.hole S) ι.ref
      (Fragment.node x fun T _ => Fragment.hole T)) := rfl

/-- The two-node block has two production nodes. -/
theorem block_order (x : G.Production ι.target) : (ι.block x).order = 2 := by
  have h := sum_replaceChild_add (F := Fragment G) (fun S _ => Fragment.hole S) ι.ref
    (Fragment.node x fun T _ => Fragment.hole T) (fun _ β => β.order)
  simp only [Fragment.order_hole, Finset.sum_const_zero, add_zero, zero_add,
    Fragment.order_node] at h
  rw [block_eq, Fragment.order_node, h]

/-- The two-node block is a block. -/
theorem block_isBlock (x : G.Production ι.target) : (ι.block x).IsBlock :=
  le_of_eq (ι.block_order x).symm

/-- **Summed data**: a charge summed over the two-node block is the charge of `prod` plus the charge
of the production `x` of the inlined rule. -/
theorem block_nodeSum (γ : ∀ R : V, G.Production R → ℝ) (x : G.Production ι.target) :
    (ι.block x).nodeSum γ = γ ι.rule ι.prod + γ ι.target x := by
  have h := sum_replaceChild_add (F := Fragment G) (fun S _ => Fragment.hole S) ι.ref
    (Fragment.node x fun T _ => Fragment.hole T) (fun _ β => β.nodeSum γ)
  simp only [Fragment.nodeSum_hole, Finset.sum_const_zero, add_zero, zero_add,
    Fragment.nodeSum_node] at h
  rw [block_eq, Fragment.nodeSum_node, h]

/-- The product of rows over the two-node block is the row entry of `prod` times that of the
production `x` of the inlined rule. -/
theorem block_nodeProd (Q : G.ProdFun) (x : G.Production ι.target) :
    (ι.block x).nodeProd Q = Q ι.rule ι.prod * Q ι.target x := by
  have h := prod_replaceChild_mul (F := Fragment G) (fun S _ => Fragment.hole S) ι.ref
    (Fragment.node x fun T _ => Fragment.hole T) (fun _ β => β.nodeProd Q)
  simp only [Fragment.nodeProd_hole, Finset.prod_const_one, mul_one, one_mul,
    Fragment.nodeProd_node] at h
  rw [block_eq, Fragment.nodeProd_node, h]

/-- **The frontier of the two-node block**: the references of `prod` with the inlined occurrence
removed, and those of the production `x` of the inlined rule added (stated without subtraction). -/
theorem block_frontierMult (x : G.Production ι.target) (S : V) :
    (ι.block x).frontierMult S + (if ι.target = S then 1 else 0) =
      G.mult ι.rule ι.prod S + G.mult ι.target x S := by
  have h := sum_replaceChild_add (F := Fragment G) (fun S _ => Fragment.hole S) ι.ref
    (Fragment.node x fun T _ => Fragment.hole T) (fun _ β => β.frontierMult S)
  simp only [Fragment.frontierMult_hole, Fragment.frontierMult_node, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
  rw [block_eq, Fragment.frontierMult_node, h]

/-- Distinct productions of the inlined rule give distinct blocks. -/
theorem block_injective : Function.Injective ι.block := by
  intro x y h
  rw [block_eq, block_eq] at h
  injection h with _ _ hch
  have h1 := congrFun (congrFun hch ι.target) ι.ref
  rw [replaceChild_self, replaceChild_self] at h1
  injection h1

open Classical in
/-- The **block set** of the site: one two-node block per production of the inlined rule, all
rooted at `rule`. -/
noncomputable def blocks : BlockSet G :=
  Finset.univ.image fun x : G.Production ι.target => (⟨ι.rule, ι.block x⟩ : Σ R, Fragment G R)

/-- A fragment is a block of the site's block set exactly when it is a two-node block, rooted at
`rule`. -/
theorem mem_blocksAt_iff {R : V} {β : Fragment G R} :
    β ∈ blocksAt G ι.blocks R ↔
      ∃ x : G.Production ι.target, (⟨R, β⟩ : Σ R, Fragment G R) = ⟨ι.rule, ι.block x⟩ := by
  classical
  rw [mem_blocksAt]
  constructor
  · rintro ⟨h, -⟩
    obtain ⟨x, -, hx⟩ := Finset.mem_image.1 h
    exact ⟨x, hx.symm⟩
  · rintro ⟨x, hx⟩
    obtain ⟨rfl, hβ⟩ := Sigma.mk.inj_iff.1 hx
    obtain rfl := eq_of_heq hβ
    exact ⟨Finset.mem_image.2 ⟨x, Finset.mem_univ _, rfl⟩, ι.block_isBlock x⟩

/-- Every two-node block is a block of the site's block set. -/
theorem block_mem_blocksAt (x : G.Production ι.target) : ι.block x ∈ blocksAt G ι.blocks ι.rule :=
  ι.mem_blocksAt_iff.2 ⟨x, rfl⟩

/-- A block of the site's block set at `R` is rooted at `rule` and is a two-node block. -/
theorem exists_eq_block {R : V} (β : blocksAt G ι.blocks R) :
    ∃ x : G.Production ι.target, (⟨R, β.1⟩ : Σ R, Fragment G R) = ⟨ι.rule, ι.block x⟩ :=
  ι.mem_blocksAt_iff.1 β.2

open Classical in
/-- The blocks at `rule` are exactly the two-node blocks. -/
theorem blocksAt_rule :
    blocksAt G ι.blocks ι.rule = Finset.univ.image ι.block := by
  ext β
  rw [ι.mem_blocksAt_iff, Finset.mem_image]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, Finset.mem_univ _, (eq_of_heq (Sigma.mk.inj_iff.1 hx).2).symm⟩
  · rintro ⟨x, -, rfl⟩
    exact ⟨x, rfl⟩

/-- No block is rooted at a rule other than `rule`. -/
theorem blocksAt_of_ne {R : V} (hR : R ≠ ι.rule) : blocksAt G ι.blocks R = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun β hβ => ?_
  obtain ⟨x, hx⟩ := ι.mem_blocksAt_iff.1 hβ
  exact hR (Sigma.mk.inj_iff.1 hx).1

/-- The inlined production `prod`, as a base production of the lifted skeleton. -/
noncomputable def prodProduction : (liftGraph G ι.blocks).Production ι.rule := Sum.inl ι.prod

open Classical in
/-- The **kept set** of the lifted skeleton: every production but the inlined production
`prod`. It keeps a production at every rule: at `rule` the lifted production of
a production of the inlined rule, which has one, elsewhere every production. The inlining never
deletes a rule's only production. -/
noncomputable def keptSet : (liftGraph G ι.blocks).KeptSet :=
  ⟨fun R => Finset.univ.filter fun e =>
      (⟨R, e⟩ : Σ R', (liftGraph G ι.blocks).Production R') ≠ ⟨ι.rule, ι.prodProduction⟩,
    fun R => by
      by_cases h : R = ι.rule
      · subst h
        obtain ⟨x⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero (G.n_ne_zero ι.target))
        exact ⟨.inr ⟨ι.block x, ι.block_mem_blocksAt x⟩, Finset.mem_filter.2
          ⟨Finset.mem_univ _, fun h' => Sum.inr_ne_inl (eq_of_heq (Sigma.mk.inj_iff.1 h').2)⟩⟩
      · obtain ⟨e⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero
          (Fintype.card_ne_zero (α := (liftGraph G ι.blocks).Production R)))
        exact ⟨e, Finset.mem_filter.2
          ⟨Finset.mem_univ _, fun h' => h (Sigma.mk.inj_iff.1 h').1⟩⟩⟩

/-- Membership in the kept set: not the inlined production. -/
theorem mem_keptSet {R : V} {e : (liftGraph G ι.blocks).Production R} :
    e ∈ ι.keptSet R ↔
      (⟨R, e⟩ : Σ R', (liftGraph G ι.blocks).Production R') ≠ ⟨ι.rule, ι.prodProduction⟩ := by
  classical
  exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

/-- The **inlined skeleton**, before preconditioning: lift the two-node blocks of the site, then
mask the inlined production. The rules are those of `G`; `rule` keeps its other productions and
gains one production per production of the inlined rule. -/
noncomputable def graph : Skeleton V := (liftGraph G ι.blocks).maskSub ι.keptSet

/-- Unfolding the inlined skeleton. -/
theorem graph_eq : ι.graph = (liftGraph G ι.blocks).maskSub ι.keptSet := rfl

/-- A production of `G` other than the inlined one, as a production of the inlined skeleton. -/
def baseProduction {R : V} (q : G.Production R) (hq : (⟨R, q⟩ : Σ R', G.Production R') ≠ ⟨ι.rule,
    ι.prod⟩) :
    ι.graph.Production R :=
  ⟨.inl q, ι.mem_keptSet.2 fun h => hq (by
    obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 h
    rw [Sum.inl_injective (eq_of_heq h')])⟩

/-- The **lifted production** of a production `x` of the inlined rule: the production
`prod[ref := x]` of `rule`. -/
def liftedProduction (x : G.Production ι.target) : ι.graph.Production ι.rule :=
  ⟨.inr ⟨ι.block x, ι.block_mem_blocksAt x⟩, ι.mem_keptSet.2 fun h =>
    Sum.inr_ne_inl (eq_of_heq (Sigma.mk.inj_iff.1 h).2)⟩

/-- A kept base production keeps its multiplicities. -/
@[simp]
theorem graph_mult_baseProduction {R : V} (q : G.Production R)
    (hq : (⟨R, q⟩ : Σ R', G.Production R') ≠ ⟨ι.rule, ι.prod⟩) (S : V) :
    ι.graph.mult R (ι.baseProduction q hq) S = G.mult R q S := rfl

/-- A lifted production references the frontier of its block. -/
@[simp]
theorem graph_mult_liftedProduction (x : G.Production ι.target) (S : V) :
    ι.graph.mult ι.rule (ι.liftedProduction x) S = (ι.block x).frontierMult S := rfl

/-- A kept base production keeps its surcharge. -/
@[simp]
theorem graph_cost_baseProduction {R : V} (q : G.Production R)
    (hq : (⟨R, q⟩ : Σ R', G.Production R') ≠ ⟨ι.rule, ι.prod⟩) :
    ι.graph.cost R (ι.baseProduction q hq) = G.cost R q := rfl

/-- **Summed data**: the surcharge of a lifted production is the surcharge of `prod` plus that of
the production `x` of the inlined rule. -/
theorem graph_cost_liftedProduction (x : G.Production ι.target) :
    ι.graph.cost ι.rule (ι.liftedProduction x) = G.cost ι.rule ι.prod + G.cost ι.target x :=
  ι.block_nodeSum G.cost x

/-- Every production of the inlined skeleton is a kept base production or a lifted one. -/
theorem production_cases {R : V} (e : ι.graph.Production R) :
    (∃ (q : G.Production R) (hq : (⟨R, q⟩ : Σ R', G.Production R') ≠ ⟨ι.rule, ι.prod⟩),
      e = ι.baseProduction q hq) ∨
    ∃ x : G.Production ι.target, (⟨R, e⟩ : Σ R', ι.graph.Production R') = ⟨ι.rule,
        ι.liftedProduction x⟩ := by
  obtain ⟨q | β, he⟩ := e
  · refine Or.inl ⟨q, fun h => (ι.mem_keptSet.1 he) ?_, rfl⟩
    obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 h
    rw [eq_of_heq h']
    rfl
  · right
    obtain ⟨x, hx⟩ := ι.exists_eq_block β
    obtain ⟨b, hb⟩ := β
    obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 hx
    obtain rfl := eq_of_heq h'
    exact ⟨x, rfl⟩

/-- **The production count at `rule`**: the inlined production is removed and one lifted
production is added per production of the inlined rule. -/
theorem graph_n_rule : ι.graph.n ι.rule + 1 = G.n ι.rule + G.n ι.target := by
  classical
  rw [graph_eq, maskSub_n]
  have hcard : (ι.keptSet ι.rule).card + 1 = (liftGraph G ι.blocks).n ι.rule := by
    have : ι.keptSet ι.rule = Finset.univ.erase ι.prodProduction := by
      ext e
      rw [mem_keptSet, Finset.mem_erase]
      simp only [Finset.mem_univ, and_true, ne_eq, Sigma.mk.inj_iff, heq_eq_eq, true_and]
    rw [this, Finset.card_erase_add_one (Finset.mem_univ _), Finset.card_univ]
    rfl
  rw [maskDeg, hcard, liftGraph_n, blocksAt_rule,
    Finset.card_image_of_injective _ ι.block_injective, Finset.card_univ]
  rfl

/-- At a rule other than `rule` the production count is unchanged. -/
theorem graph_n_of_ne {R : V} (hR : R ≠ ι.rule) : ι.graph.n R = G.n R := by
  classical
  rw [graph_eq, maskSub_n]
  have : ι.keptSet R = Finset.univ := by
    ext e
    rw [mem_keptSet]
    simp only [Finset.mem_univ, iff_true]
    exact fun h => hR (Sigma.mk.inj_iff.1 h).1
  rw [maskDeg, this, Finset.card_univ]
  change Fintype.card ((liftGraph G ι.blocks).Production R) = _
  rw [← Skeleton.n, liftGraph_n, ι.blocksAt_of_ne hR, Finset.card_empty, add_zero]


/-! ### The tree maps -/

/-- The **expansion** of a derivation of the inlined skeleton to a derivation of `G`: a kept base
node is copied, and a node of a lifted production is replaced by its two-node block, with the
expansions of the node's children placed at the block's holes (through `holeEquiv`). It is the
unfold of the block lift, read on the kept productions. -/
noncomputable def expand : ∀ {R : V}, ι.graph.Derivation R → G.Derivation R
  | _, .node ⟨.inl q, _⟩ ch => .node q fun S i => expand (ch S i)
  | _, .node ⟨.inr β, _⟩ ch => β.1.fill fun S s => expand (ch S (β.1.holeEquiv S s))

/-- The expansion copies a kept base node. -/
theorem expand_baseProduction {R : V} (q : G.Production R)
    (hq : (⟨R, q⟩ : Σ R', G.Production R') ≠ ⟨ι.rule, ι.prod⟩)
    (ch : ∀ S, Fin (ι.graph.mult R (ι.baseProduction q hq) S) → ι.graph.Derivation S) :
    ι.expand (.node (ι.baseProduction q hq) ch) = .node q fun S i => ι.expand (ch S i) := rfl

/-- The expansion replaces a node of a lifted production by its two-node block. -/
theorem expand_liftedProduction (x : G.Production ι.target)
    (ch : ∀ S, Fin (ι.graph.mult ι.rule (ι.liftedProduction x) S) → ι.graph.Derivation S) :
    ι.expand (.node (ι.liftedProduction x) ch) =
      (ι.block x).fill fun S s => ι.expand (ch S ((ι.block x).holeEquiv S s)) := rfl

/-- The filled two-node block of a production `x` of the inlined rule applies `prod` at the root and
`x` at the inlined occurrence. -/
theorem exists_fill_block_child (x : G.Production ι.target)
    (g : ∀ S, (ι.block x).Hole S → G.Derivation S) :
    ∃ (ch : ∀ S, Fin (G.mult ι.rule ι.prod S) → G.Derivation S)
      (ch' : ∀ S, Fin (G.mult ι.target x S) → G.Derivation S),
      (ι.block x).fill g = .node ι.prod ch ∧ ch ι.target ι.ref = .node x ch' := by
  have key : ∀ (β : Fragment G ι.target) (g' : ∀ S, β.Hole S → G.Derivation S),
      β = .node x (fun T _ => .hole T) →
        ∃ ch' : ∀ S, Fin (G.mult ι.target x S) → G.Derivation S, β.fill g' = .node x ch' := by
    rintro β g' rfl
    exact ⟨_, rfl⟩
  obtain ⟨ch', hch'⟩ := key _ (fun S s => g S ⟨ι.target, ι.ref, s⟩) (replaceChild_self _ _ _)
  exact ⟨_, ch', rfl, hch'⟩

/-- **The expansion is injective**: distinct derivations of the inlined skeleton expand to
distinct derivations of `G`. -/
theorem expand_injective {R : V} : Function.Injective (ι.expand (R := R)) := by
  intro w₁
  induction w₁ with
  | @node R e₁ ch₁ ih =>
    intro w₂ hw
    cases w₂ with
    | node e₂ ch₂ =>
      rcases ι.production_cases e₁ with ⟨q₁, hq₁, rfl⟩ | ⟨x₁, hx₁⟩ <;>
        rcases ι.production_cases e₂ with ⟨q₂, hq₂, rfl⟩ | ⟨x₂, hx₂⟩
      · rw [expand_baseProduction, expand_baseProduction] at hw
        injection hw with _ hq hch
        subst hq
        have hch := eq_of_heq hch
        refine congrArg (Derivation.node _) (funext fun S => funext fun i => ?_)
        exact ih S i (congrFun (congrFun hch S) i)
      · obtain ⟨rfl, h₂⟩ := Sigma.mk.inj_iff.1 hx₂
        obtain rfl := eq_of_heq h₂
        obtain ⟨ch, ch', hfill, -⟩ := ι.exists_fill_block_child x₂
          (fun S s => ι.expand (ch₂ S ((ι.block x₂).holeEquiv S s)))
        rw [expand_baseProduction, expand_liftedProduction, hfill] at hw
        injection hw with _ hq
        exact absurd (congrArg (Sigma.mk ι.rule) hq) hq₁
      · obtain ⟨rfl, h₁⟩ := Sigma.mk.inj_iff.1 hx₁
        obtain rfl := eq_of_heq h₁
        obtain ⟨ch, ch', hfill, -⟩ := ι.exists_fill_block_child x₁
          (fun S s => ι.expand (ch₁ S ((ι.block x₁).holeEquiv S s)))
        rw [expand_baseProduction, expand_liftedProduction, hfill] at hw
        injection hw with _ hq
        exact absurd (congrArg (Sigma.mk ι.rule) hq.symm) hq₂
      · obtain ⟨rfl, h₁⟩ := Sigma.mk.inj_iff.1 hx₁
        obtain rfl := eq_of_heq h₁
        obtain ⟨-, h₂⟩ := Sigma.mk.inj_iff.1 hx₂
        obtain rfl := eq_of_heq h₂
        rw [expand_liftedProduction, expand_liftedProduction] at hw
        have hx : x₁ = x₂ := by
          obtain ⟨c₁, c₁', hf₁, hc₁⟩ := ι.exists_fill_block_child x₁
            (fun S s => ι.expand (ch₁ S ((ι.block x₁).holeEquiv S s)))
          obtain ⟨c₂, c₂', hf₂, hc₂⟩ := ι.exists_fill_block_child x₂
            (fun S s => ι.expand (ch₂ S ((ι.block x₂).holeEquiv S s)))
          rw [hf₁, hf₂] at hw
          injection hw with _ _ hc
          have := congrFun (congrFun hc ι.target) ι.ref
          rw [hc₁, hc₂] at this
          injection this
        subst hx
        have hg := Fragment.fill_injective _ _ _ hw
        refine congrArg (Derivation.node _) (funext fun S => funext fun j => ?_)
        refine ih S j ?_
        have := congrFun (congrFun hg S) (((ι.block x₁).holeEquiv S).symm j)
        have e : ((ι.block x₁).holeEquiv S) (((ι.block x₁).holeEquiv S).symm j) = j :=
          Equiv.apply_symm_apply _ j
        simp only [e] at this
        exact this

/-- A derivation applying `prod` at its root and a production `x` of the inlined rule at the inlined
occurrence agrees with the two-node block of `x`. -/
theorem matches_block (x : G.Production ι.target)
    (ch : ∀ S, Fin (G.mult ι.rule ι.prod S) → G.Derivation S)
    (ch' : ∀ S, Fin (G.mult ι.target x S) → G.Derivation S)
    (h : ch ι.target ι.ref = .node x ch') : (ι.block x).Matches (.node ι.prod ch) := by
  rw [block_eq]
  refine Fragment.Matches.node ι.prod fun T i => ?_
  by_cases hTi : (⟨T, i⟩ : Σ U, Fin (G.mult ι.rule ι.prod U)) = ⟨ι.target, ι.ref⟩
  · obtain ⟨rfl, hi⟩ := Sigma.mk.inj_iff.1 hTi
    obtain rfl := eq_of_heq hi
    rw [replaceChild_self, h]
    exact Fragment.Matches.node x fun _ _ => Fragment.Matches.hole _
  · rw [replaceChild_of_ne _ _ _ hTi]
    exact Fragment.Matches.hole _

/-- **The expansion is surjective**: every derivation of `G` is the expansion of a derivation of
the inlined skeleton. Every node applying `prod` has a production of the inlined rule at the
inlined occurrence, so it is covered by a two-node block. -/
theorem expand_surjective {R : V} : Function.Surjective (ι.expand (R := R)) := by
  suffices h : ∀ n : ℕ, ∀ {R : V} (τ : G.Derivation R), DerivationLaw.nodeCount τ < n →
      ∃ w, ι.expand w = τ from fun τ => h _ τ (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro R τ h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro R τ hτ
    cases τ with
    | node q ch =>
      by_cases hq : (⟨R, q⟩ : Σ R', G.Production R') = ⟨ι.rule, ι.prod⟩
      · obtain ⟨rfl, hq'⟩ := Sigma.mk.inj_iff.1 hq
        obtain rfl := eq_of_heq hq'
        obtain ⟨x, ch', hc⟩ : ∃ x ch', ch ι.target ι.ref = .node x ch' := by
          cases hc : ch ι.target ι.ref with
          | node x ch' => exact ⟨x, ch', rfl⟩
        obtain ⟨g, hg⟩ := Fragment.exists_fill_of_matches (ι.matches_block x ch ch' hc)
        have hsmall : ∀ S s, DerivationLaw.nodeCount (g S s) < n := by
          intro S s
          have h1 := nodeCount_add_order_le_fill (ι.block x) g S s
          rw [hg, ι.block_order] at h1
          omega
        choose w hw using fun S s => ih (g S s) (hsmall S s)
        refine ⟨.node (ι.liftedProduction x) fun S j => w S (((ι.block x).holeEquiv S).symm j), ?_⟩
        rw [expand_liftedProduction, ← hg]
        congr 1
        funext S s
        simp only [Equiv.symm_apply_apply]
        exact hw S s
      · have hsmall : ∀ S i, DerivationLaw.nodeCount (ch S i) < n := by
          intro S i
          rw [DerivationLaw.nodeCount_node_sum] at hτ
          have h := (Finset.single_le_sum (f := fun i => DerivationLaw.nodeCount (ch S i))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
            (Finset.single_le_sum (f := fun S => ∑ i, DerivationLaw.nodeCount (ch S i))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ S))
          omega
        choose w hw using fun S i => ih (ch S i) (hsmall S i)
        refine ⟨.node (ι.baseProduction q hq) fun S i => w S i, ?_⟩
        rw [expand_baseProduction]
        exact congrArg (Derivation.node q) (funext fun S => funext fun i => hw S i)

/-- **The expansion is a bijection** between the derivations of the inlined skeleton and those
of `G`, at every rule. -/
theorem expand_bijective {R : V} : Function.Bijective (ι.expand (R := R)) :=
  ⟨ι.expand_injective, ι.expand_surjective⟩

/-- The **contraction** (the tree map of the inlining), as an equivalence: the inverse of the
expansion. Read from the root down, a node applying `prod` whose child at the inlined occurrence
applies `x` becomes one node applying the lifted production of `x`
(`contract_fill_block`, `contract_node_prod`), and every other node is copied
(`contract_node_of_ne`). -/
noncomputable def contractEquiv (R : V) : G.Derivation R ≃ ι.graph.Derivation R :=
  (Equiv.ofBijective _ (ι.expand_bijective (R := R))).symm

/-- The **tree map of the inlining**: a derivation of `G` sent to the derivation of the inlined
skeleton that expands to it. -/
noncomputable def contract {R : V} (τ : G.Derivation R) : ι.graph.Derivation R :=
  ι.contractEquiv R τ

/-- The contraction is the equivalence `contractEquiv`. -/
theorem contractEquiv_apply {R : V} (τ : G.Derivation R) :
    ι.contractEquiv R τ = ι.contract τ := rfl

/-- Expanding the contraction returns the derivation. -/
@[simp]
theorem expand_contract {R : V} (τ : G.Derivation R) : ι.expand (ι.contract τ) = τ :=
  (Equiv.ofBijective _ (ι.expand_bijective (R := R))).apply_symm_apply τ

/-- Contracting the expansion returns the derivation. -/
@[simp]
theorem contract_expand {R : V} (w : ι.graph.Derivation R) : ι.contract (ι.expand w) = w :=
  (Equiv.ofBijective _ (ι.expand_bijective (R := R))).symm_apply_apply w

/-- **The tree map is a bijection** from the derivations of `G` onto those of the inlined
skeleton, at every rule. -/
theorem contract_bijective {R : V} : Function.Bijective (ι.contract (R := R)) :=
  (ι.contractEquiv R).bijective

/-- The contraction copies a node applying a production other than `prod`. -/
theorem contract_node_of_ne {R : V} (q : G.Production R)
    (hq : (⟨R, q⟩ : Σ R', G.Production R') ≠ ⟨ι.rule, ι.prod⟩)
    (ch : ∀ S, Fin (G.mult R q S) → G.Derivation S) :
    ι.contract (.node q ch) = .node (ι.baseProduction q hq) fun S i => ι.contract (ch S i) := by
  apply ι.expand_injective
  rw [expand_contract, expand_baseProduction]
  simp only [expand_contract]

/-- The contraction of a filled two-node block is one node of its lifted production, with the
contractions of the filled derivations as children. -/
theorem contract_fill_block (x : G.Production ι.target)
    (g : ∀ S, (ι.block x).Hole S → G.Derivation S) :
    ι.contract ((ι.block x).fill g) =
      .node (ι.liftedProduction x) fun S j => ι.contract (g S (((ι.block x).holeEquiv S).symm j))
          := by
  apply ι.expand_injective
  rw [expand_contract, expand_liftedProduction]
  congr 1
  funext S s
  rw [expand_contract, Equiv.symm_apply_apply]

/-- **Root-down reading at `prod`**: a node applying `prod` whose child at the inlined occurrence
applies `x` is cut into the two-node block of `x` and the derivations at its holes, and contracts
to one node of the lifted production of `x`. -/
theorem contract_node_prod (x : G.Production ι.target)
    (ch : ∀ S, Fin (G.mult ι.rule ι.prod S) → G.Derivation S)
    (ch' : ∀ S, Fin (G.mult ι.target x S) → G.Derivation S)
    (h : ch ι.target ι.ref = .node x ch') :
    ∃ g : ∀ S, (ι.block x).Hole S → G.Derivation S,
      (ι.block x).fill g = .node ι.prod ch ∧
      ι.contract (.node ι.prod ch) =
        .node (ι.liftedProduction x) fun S j => ι.contract (g S (((ι.block x).holeEquiv S).symm j))
            := by
  obtain ⟨g, hg⟩ := Fragment.exists_fill_of_matches (ι.matches_block x ch ch' h)
  exact ⟨g, hg, hg ▸ ι.contract_fill_block x g⟩

/-! ### Node count, accumulated charge, likelihood -/

/-- The number of nodes of a derivation of the inlined skeleton applying a **lifted
production**. -/
noncomputable def liftedUses : ∀ {R : V}, ι.graph.Derivation R → ℕ
  | _, .node ⟨.inl _, _⟩ ch => ∑ S, ∑ i, liftedUses (ch S i)
  | _, .node ⟨.inr _, _⟩ ch => 1 + ∑ S, ∑ i, liftedUses (ch S i)

/-- A kept base node is not lifted. -/
theorem liftedUses_baseProduction {R : V} (q : G.Production R)
    (hq : (⟨R, q⟩ : Σ R', G.Production R') ≠ ⟨ι.rule, ι.prod⟩)
    (ch : ∀ S, Fin (ι.graph.mult R (ι.baseProduction q hq) S) → ι.graph.Derivation S) :
    ι.liftedUses (.node (ι.baseProduction q hq) ch) = ∑ S, ∑ i, ι.liftedUses (ch S i) := rfl

/-- A node of a lifted production counts once. -/
theorem liftedUses_liftedProduction (x : G.Production ι.target)
    (ch : ∀ S, Fin (ι.graph.mult ι.rule (ι.liftedProduction x) S) → ι.graph.Derivation S) :
    ι.liftedUses (.node (ι.liftedProduction x) ch) = 1 + ∑ S, ∑ i, ι.liftedUses (ch S i) := rfl

/-- **The node count of the expansion**: expanding adds one node per node of a lifted
production. -/
theorem nodeCount_expand {R : V} (w : ι.graph.Derivation R) :
    DerivationLaw.nodeCount (ι.expand w) = DerivationLaw.nodeCount w + ι.liftedUses w := by
  induction w with
  | @node R e ch ih =>
    rcases ι.production_cases e with ⟨q, hq, rfl⟩ | ⟨x, hx⟩
    · rw [expand_baseProduction, DerivationLaw.nodeCount_node_sum, DerivationLaw.nodeCount_node_sum,
          liftedUses_baseProduction]
      have hre : ∀ S, ∑ i : Fin (G.mult R q S), DerivationLaw.nodeCount (ι.expand (ch S i)) =
          ∑ i : Fin (ι.graph.mult R (ι.baseProduction q hq) S),
            (DerivationLaw.nodeCount (ch S i) + ι.liftedUses (ch S i)) :=
        fun S => Finset.sum_congr rfl fun i _ => ih S i
      simp only [hre, Finset.sum_add_distrib]
      omega
    · obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 hx
      obtain rfl := eq_of_heq h
      rw [expand_liftedProduction, Fragment.nodeCount_fill,
          DerivationLaw.nodeCount_node_sum,
        liftedUses_liftedProduction, block_order]
      have hre : ∀ S, ∑ s : (ι.block x).Hole S,
          DerivationLaw.nodeCount (ι.expand (ch S ((ι.block x).holeEquiv S s))) =
            ∑ j, (DerivationLaw.nodeCount (ch S j) + ι.liftedUses (ch S j)) := by
        intro S
        rw [← Equiv.sum_comp ((ι.block x).holeEquiv S).symm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Equiv.apply_symm_apply]
        exact ih S j
      simp only [hre, Finset.sum_add_distrib]
      omega

/-- **The node count of the tree map**: a derivation of `G` has the nodes of its image plus one
per node of a lifted production in the image. -/
theorem nodeCount_contract {R : V} (τ : G.Derivation R) :
    DerivationLaw.nodeCount (ι.contract τ) + ι.liftedUses (ι.contract τ) = DerivationLaw.nodeCount τ
        := by
  rw [← ι.nodeCount_expand, expand_contract]

/-- The **charge carried to the inlined skeleton** from a charge `γ` of `G`: `γ` at every kept base
production and, at a lifted production, the charge summed over its two-node block. -/
noncomputable def inlinedCharge (γ : ∀ R : V, G.Production R → ℝ) : ι.graph.ProdFun :=
  fun R e => liftCharge G ι.blocks γ R e.1

/-- The carried charge of a kept base production. -/
@[simp]
theorem inlinedCharge_baseProduction (γ : ∀ R : V, G.Production R → ℝ) {R : V} (q : G.Production R)
    (hq : (⟨R, q⟩ : Σ R', G.Production R') ≠ ⟨ι.rule, ι.prod⟩) :
    ι.inlinedCharge γ R (ι.baseProduction q hq) = γ R q := rfl

/-- **Summed data**: the carried charge of a lifted production is the charge of `prod` plus that of
the production `x` of the inlined rule. -/
theorem inlinedCharge_liftedProduction (γ : ∀ R : V, G.Production R → ℝ) (x : G.Production ι.target)
    :
    ι.inlinedCharge γ ι.rule (ι.liftedProduction x) = γ ι.rule ι.prod + γ ι.target x :=
  ι.block_nodeSum γ x

/-- The surcharge of the inlined skeleton is the carried surcharge of `G`. -/
theorem inlinedCharge_cost : ι.inlinedCharge G.cost = ι.graph.cost := by
  funext R e
  rcases ι.production_cases e with ⟨q, hq, rfl⟩ | ⟨x, hx⟩
  · rfl
  · obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 hx
    obtain rfl := eq_of_heq h
    rfl

/-- **The accumulated charge is kept**: a derivation of the inlined skeleton accumulates under the
carried charge what its expansion accumulates under the charge `γ` of `G`. -/
theorem derivCharge_expand (γ : ∀ R : V, G.Production R → ℝ) {R : V} (w : ι.graph.Derivation R) :
    BlockLift.derivCharge γ (ι.expand w) = BlockLift.derivCharge (ι.inlinedCharge γ) w := by
  induction w with
  | @node R e ch ih =>
    rcases ι.production_cases e with ⟨q, hq, rfl⟩ | ⟨x, hx⟩
    · rw [expand_baseProduction, BlockLift.derivCharge_node, BlockLift.derivCharge_node]
      exact congrArg _ (Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun i _ => ih S i)
    · obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 hx
      obtain rfl := eq_of_heq h
      rw [expand_liftedProduction, BlockLift.derivCharge_fill, BlockLift.derivCharge_node]
      congr 1
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [← Equiv.sum_comp ((ι.block x).holeEquiv S).symm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Equiv.apply_symm_apply]
      exact ih S j

/-- **The accumulated charge of the tree map**: the image of a derivation accumulates under the
carried charge what the derivation accumulates under the charge `γ` of `G`. -/
theorem derivCharge_contract (γ : ∀ R : V, G.Production R → ℝ) {R : V} (τ : G.Derivation R) :
    BlockLift.derivCharge (ι.inlinedCharge γ) (ι.contract τ) = BlockLift.derivCharge γ τ := by
  rw [← ι.derivCharge_expand, expand_contract]

/-- The **rows carried along the tree map** from rows `Q` of `G`: `Q` at every kept base production
and, at the lifted production of a production `x` of the inlined rule,
`Q(prod | rule) · Q(x | target)` (`carriedRows_liftedProduction`). Applied to the law of a pricing
of `G`, these are the rows of the law carried to the inlined skeleton. This names a target law only:
it is never installed as rows. What a pricing of the inlined skeleton installs is the share vector
the chart reads off it. -/
noncomputable def carriedRows (Q : G.ProdFun) : ι.graph.ProdFun := fun R e =>
  match e with
  | ⟨.inl q, _⟩ => Q R q
  | ⟨.inr β, _⟩ => β.1.nodeProd Q

/-- The carried row entry of a kept base production is its row entry in `G`. -/
@[simp]
theorem carriedRows_baseProduction (Q : G.ProdFun) {R : V} (q : G.Production R)
    (hq : (⟨R, q⟩ : Σ R', G.Production R') ≠ ⟨ι.rule, ι.prod⟩) :
    ι.carriedRows Q R (ι.baseProduction q hq) = Q R q := rfl

/-- For rows `Q` of `G`, the carried row entry of the lifted production of a production `x` of the
inlined rule is `Q(prod | rule) · Q(x | target)`. -/
theorem carriedRows_liftedProduction (Q : G.ProdFun) (x : G.Production ι.target) :
    ι.carriedRows Q ι.rule (ι.liftedProduction x) = Q ι.rule ι.prod * Q ι.target x :=
  ι.block_nodeProd Q x

/-- **The likelihood is carried**: a derivation of the inlined skeleton has, under the carried rows,
the likelihood its expansion has under the rows `Q` of `G`. -/
theorem prob_expand (Q : G.ProdFun) {R : V} (w : ι.graph.Derivation R) :
    (ι.expand w).prob Q = w.prob (ι.carriedRows Q) := by
  induction w with
  | @node R e ch ih =>
    rcases ι.production_cases e with ⟨q, hq, rfl⟩ | ⟨x, hx⟩
    · rw [expand_baseProduction, Derivation.prob_node, Derivation.prob_node]
      exact congrArg _ (Finset.prod_congr rfl fun c _ => ih c.1 c.2)
    · obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 hx
      obtain rfl := eq_of_heq h
      rw [expand_liftedProduction, Fragment.prob_fill, Derivation.prob_node, Fintype.prod_sigma]
      congr 1
      refine Finset.prod_congr rfl fun S _ => ?_
      rw [← Equiv.prod_comp ((ι.block x).holeEquiv S).symm]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Equiv.apply_symm_apply]
      exact ih S j

/-- **The likelihood of the tree map**: the image of a derivation has, under the carried rows, the
likelihood the derivation has under the rows `Q` of `G`. -/
theorem prob_contract (Q : G.ProdFun) {R : V} (τ : G.Derivation R) :
    (ι.contract τ).prob (ι.carriedRows Q) = τ.prob Q := by
  rw [← ι.prob_expand, expand_contract]

/-! ### The preconditioned result and the change -/

/-- The **tree map onto the preconditioned inlined skeleton** at the start `s`: the contraction,
read on the rules reachable from `s` (the inlined rule is pruned when it is not `s` and nothing else
references it). -/
noncomputable def treeMap (s : V) :
    G.Derivation s → (ι.graph.precondition s).Derivation (ι.graph.reachStart s) :=
  fun τ => (Equiv.ofBijective _ (ι.graph.bijective_preconditionCoarsening_forget s
    (ι.graph.reachStart s))).symm (ι.contract τ)

/-- Reading the image of the tree map in the inlined skeleton gives the contraction. -/
theorem forget_treeMap (s : V) (τ : G.Derivation s) :
    (ι.graph.preconditionCoarsening s).forget (ι.graph.reachStart s) (ι.treeMap s τ) =
      ι.contract τ :=
  (Equiv.ofBijective _ (ι.graph.bijective_preconditionCoarsening_forget s
    (ι.graph.reachStart s))).apply_symm_apply _

/-- **The tree map onto the preconditioned inlined skeleton is a bijection.** -/
theorem treeMap_bijective (s : V) : Function.Bijective (ι.treeMap s) :=
  (Equiv.ofBijective _ (ι.graph.bijective_preconditionCoarsening_forget s
    (ι.graph.reachStart s))).symm.bijective.comp ι.contract_bijective

/-- The **rows carried to the preconditioned inlined skeleton** at the start `s`: the carried
rows, read on the reachable rules. This names a target law only: the object a pricing installs is
the share vector the chart reads off it, never these rows. -/
noncomputable def preconditionedRows (s : V) (Q : G.ProdFun) :
    (ι.graph.precondition s).ProdFun :=
  ι.graph.restrictProdFun s (ι.carriedRows Q)

/-- The **inlining as a structure change** from `G` at `s` to the preconditioned inlined skeleton
at `s`: every rule has itself as origin; the charge and the shares on the result are supplied
(the family's charge of the result, and the shares of the caller's policy); the tree map is
`treeMap`. No rule is new, so the start value of the re-solve at a new rule is never read; it is
`0`. -/
noncomputable def change (s : V) (charge shares : (ι.graph.precondition s).ProdFun) :
    StructureChange G s (ι.graph.precondition s) (ι.graph.reachStart s) where
  origin R := some R.1
  charge := charge
  shares := shares
  treeMap := ι.treeMap s
  newRuleStart := fun _ => 0

section Change

variable (s : V) (charge shares : (ι.graph.precondition s).ProdFun)

/-- Every rule of the result has itself as origin. -/
@[simp]
theorem change_origin (R : {R : V // R ∈ ι.graph.reachSet s}) :
    (ι.change s charge shares).origin R = some R.1 := rfl

/-- The charge of the change is the supplied charge. -/
@[simp]
theorem change_charge : (ι.change s charge shares).charge = charge := rfl

/-- The shares of the change are the supplied shares. -/
@[simp]
theorem change_shares : (ι.change s charge shares).shares = shares := rfl

/-- The tree map of the change is `treeMap`. -/
@[simp]
theorem change_treeMap : (ι.change s charge shares).treeMap = ι.treeMap s := rfl

end Change

/-! ### The inline's mask is not refused where every rule the start reaches finishes -/

/-- A rule referenced by a two-node block is referenced by `prod` or by the production of the
inlined rule the block carries. -/
theorem block_frontierMult_ne_zero (x : G.Production ι.target) {S : V}
    (h : (ι.block x).frontierMult S ≠ 0) :
    G.mult ι.rule ι.prod S ≠ 0 ∨ G.mult ι.target x S ≠ 0 := by
  have hb := ι.block_frontierMult x S
  by_contra hc
  push Not at hc
  rw [hc.1, hc.2] at hb
  split_ifs at hb <;> omega

/-- A rule referenced by a block of the site's block set is referenced by `prod` or by some
production of the inlined rule; the block is rooted at `rule`. -/
theorem frontierMult_ne_zero_of_mem {R : V} (β : blocksAt G ι.blocks R) {S : V}
    (h : β.1.frontierMult S ≠ 0) :
    R = ι.rule ∧ ∃ x : G.Production ι.target,
      G.mult ι.rule ι.prod S ≠ 0 ∨ G.mult ι.target x S ≠ 0 := by
  obtain ⟨x, hx⟩ := ι.exists_eq_block β
  obtain ⟨rfl, hb⟩ := Sigma.mk.inj_iff.1 hx
  rw [eq_of_heq hb] at h
  exact ⟨rfl, x, ι.block_frontierMult_ne_zero x h⟩

/-- **Inlining keeps every finite derivation**: a rule from which a derivation finishes in `G`
derives within the inline's kept set on the lift of the site's blocks. -/
theorem isMaskProductive_lift_of_isProductive {R : V} (h : G.IsProductive R) :
    (liftGraph G ι.blocks).IsMaskProductive ι.keptSet R := by
  induction h with
  | @step R p hch ih =>
    by_cases hp : (⟨R, p⟩ : Σ R', G.Production R') = ⟨ι.rule, ι.prod⟩
    · obtain ⟨rfl, hpp⟩ := Sigma.mk.inj_iff.1 hp
      obtain rfl := eq_of_heq hpp
      have ht := ih ι.target ι.ref.pos.ne'
      by_cases htr : ι.target = ι.rule
      · exact htr ▸ ht
      · rcases ht with ⟨e, -, hch'⟩
        rcases e with x | β
        · refine .step (.inr ⟨ι.block x, ι.block_mem_blocksAt x⟩)
            (ι.mem_keptSet.2 fun h' => Sum.inr_ne_inl (eq_of_heq (Sigma.mk.inj_iff.1 h').2))
            fun S hS => ?_
          rcases ι.block_frontierMult_ne_zero x hS with h1 | h1
          · exact ih S h1
          · exact hch' S h1
        · obtain ⟨x, hx⟩ := ι.exists_eq_block β
          exact absurd (Sigma.mk.inj_iff.1 hx).1 htr
    · refine .step (.inl p) (ι.mem_keptSet.2 fun h' => hp ?_) fun S hS => ih S hS
      obtain ⟨rfl, h''⟩ := Sigma.mk.inj_iff.1 h'
      rw [Sum.inl_injective (eq_of_heq h'')]

/-- **A rule reached on the lift through the kept set is reached in `G`**: a block production
references what `prod` and a production of the inlined rule reference. -/
theorem usedReaches_of_usedReaches_lift {s R : V}
    (h : CountFlow.UsedReaches (liftGraph G ι.blocks) (fun T q => q ∈ ι.keptSet T) s R) :
    CountFlow.UsedReaches G (fun T q => q ∈ (fun _ => Finset.univ : ∀ R, Finset (G.Production R)) T)
      s R := by
  induction h with
  | refl => exact .refl
  | @step T S _ q _ hm ih =>
    rcases q with q | β
    · exact ih.step q (Finset.mem_univ _) hm
    · obtain ⟨rfl, x, h1 | h1⟩ := ι.frontierMult_ne_zero_of_mem β hm
      · exact ih.step ι.prod (Finset.mem_univ _) h1
      · exact (ih.step ι.prod (Finset.mem_univ _) ι.ref.pos.ne').step x (Finset.mem_univ _) h1

/-- **The inline's mask is not refused where `G`'s own is not**: when every rule the start `s`
reaches in `G` finishes (the mask of `G` by all its productions is not refused at `s`), the mask of
the inlined production on the lift of the site's blocks is not refused at `s`. -/
theorem not_isMaskRefused_lift {s : V} (h : ¬ G.IsMaskRefused (fun _ => Finset.univ) s) :
    ¬ (liftGraph G ι.blocks).IsMaskRefused ι.keptSet s := by
  rintro ⟨R, hR, hng⟩
  exact h ⟨R, ι.usedReaches_of_usedReaches_lift hR, fun hk =>
    hng (ι.isMaskProductive_lift_of_isProductive (G.isMaskProductive_univ_iff.1 hk))⟩

/-- **The inline's mask is not refused on a productive `G`**, at every start. -/
theorem not_isMaskRefused_lift_of_productive (hp : G.Productive) (s : V) :
    ¬ (liftGraph G ι.blocks).IsMaskRefused ι.keptSet s :=
  ι.not_isMaskRefused_lift fun ⟨_, _, hng⟩ =>
    hng (G.isMaskProductive_univ_iff.2 (hp _))

/-- **The inline's mask is not refused on an admissible grammar**, at its start. -/
theorem not_isMaskRefused_lift_of_isAdmissibleGrammar {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) :
    ¬ (liftGraph G ι.blocks).IsMaskRefused ι.keptSet s :=
  ι.not_isMaskRefused_lift_of_productive hadm.productive s

end InlineSite

/-! ### Inlining the fresh rule of a factoring -/

namespace Factoring

variable {G} (f : G.Factoring)

/-- The **reference to the fresh rule** of a factoring: the factored production at the factored
rule, its one occurrence of the fresh rule. -/
def inlineSite : f.graph.InlineSite where
  rule := some f.rule
  prod := f.oldProduction f.prod
  target := none
  ref := ⟨0, by rw [graph_mult_factored_none]; exact Nat.one_pos⟩

/-- The two-node block of the fresh production is the two-node fragment of the factoring. -/
theorem inlineSite_block (x : f.graph.Production f.inlineSite.target) :
    f.inlineSite.block x = f.inlineFragment := by
  rw [InlineSite.block_eq, inlineFragment]
  refine congrArg (Fragment.node (f.oldProduction f.prod)) (funext fun T => funext fun j => ?_)
  cases T with
  | none =>
    have hj : j = f.inlineSite.ref := by
      apply Fin.ext
      have h1 := j.2
      change j.1 < f.graph.mult (some f.rule) (f.oldProduction f.prod) none at h1
      rw [graph_mult_factored_none] at h1
      change j.1 = 0
      omega
    subst hj
    exact replaceChild_self _ _ _
  | some S =>
    exact replaceChild_of_ne _ _ _ fun h => Option.some_ne_none S (Sigma.mk.inj_iff.1 h).1

/-- **The block set of the fresh reference is the one-block set of the two-node fragment**: the
bridge to the undoing of a factoring by a block lift and a mask. -/
theorem inlineSite_blocks :
    f.inlineSite.blocks = BlockLift.singleBlock f.graph f.inlineFragment := by
  classical
  ext b
  rw [InlineSite.blocks, Finset.mem_image, BlockLift.singleBlock, Finset.mem_singleton]
  constructor
  · rintro ⟨u, -, rfl⟩
    exact congrArg (Sigma.mk (β := Fragment f.graph) (some f.rule)) (f.inlineSite_block u)
  · rintro rfl
    exact ⟨f.freshProduction, Finset.mem_univ _,
      congrArg (Sigma.mk (β := Fragment f.graph) (some f.rule)) (f.inlineSite_block _)⟩

/-- **Inlining undoes a factoring**: inlining the fresh rule at the factored production and
preconditioning at the start `some s` gives a skeleton isomorphic to `G`, when `G` is preconditioned
at `s`. -/
theorem inlineSite_iso {s : V} (hpre : G.IsPreconditioned s) :
    Nonempty (GrammarIso.Iso (f.inlineSite.graph.precondition (some s)) G) := by
  classical
  have key : ∀ ℬ : BlockLift.BlockSet f.graph, ℬ = f.inlineSite.blocks →
      ∀ K : (BlockLift.liftGraph f.graph ℬ).KeptSet, (∀ R e, e ∈ K R ↔
        (⟨R, e⟩ : Σ R', (BlockLift.liftGraph f.graph ℬ).Production R') ≠
          ⟨some f.rule, Sum.inl (f.oldProduction f.prod)⟩) →
      Nonempty (GrammarIso.Iso (((BlockLift.liftGraph f.graph ℬ).maskSub K).precondition
        (some s)) G) := by
    intro ℬ hℬ K hK
    rw [inlineSite_blocks] at hℬ
    subst hℬ
    exact f.inline_iso (A := K) hK hpre
  exact key _ rfl f.inlineSite.keptSet fun _ _ => f.inlineSite.mem_keptSet

end Factoring

/-- **The inlined skeleton of a productive grammar is productive**: every derivation of `G` has
an image under the tree map. -/
theorem InlineSite.graph_productive {V : Type} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} (ι : G.InlineSite) (hp : G.Productive) :
    ι.graph.Productive := fun R =>
  (ι.graph.nonempty_derivation_iff R).1
    ⟨ι.contract (Classical.choice ((G.nonempty_derivation_iff R).2 (hp R)))⟩

/-- A block of the inline site of a factoring is rooted at the factored rule. -/
theorem Factoring.inlineSite_root {V : Type} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} (f : G.Factoring) {T : V}
    (b : ↥(PricedGrammars.BlockLift.blocksAt f.graph f.inlineSite.blocks
      (Option.some T))) :
    f.rule = T := by
  obtain ⟨x, hx⟩ := f.inlineSite.exists_eq_block b
  exact (Option.some_injective _ (Sigma.mk.inj_iff.1 hx).1).symm

/-- A block of the inline site of a factoring is the two-node fragment. -/
theorem Factoring.inlineSite_block_val {V : Type} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} (f : G.Factoring)
    (b : ↥(PricedGrammars.BlockLift.blocksAt f.graph f.inlineSite.blocks
      (Option.some f.rule))) :
    (↑b : PricedGrammars.BlockLift.Fragment f.graph (Option.some f.rule)) =
    f.inlineFragment := by
  obtain ⟨x, hx⟩ := f.inlineSite.exists_eq_block b
  exact (eq_of_heq (Sigma.mk.inj_iff.1 hx).2).trans (f.inlineSite_block x)

/-- A kept old production of the inline site is not the factored production. -/
theorem Factoring.not_isFactored_of_mem_keptSet {V : Type} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} (f : G.Factoring) {T : V} {p : G.Production
        T}
    (he : Sum.inl (f.oldProduction p) ∈ f.inlineSite.keptSet (Option.some T)) : ¬f.IsFactored T p
        := by
  intro h
  obtain ⟨rfl, hp⟩ := Sigma.mk.inj_iff.1 h
  obtain rfl := eq_of_heq hp
  exact f.inlineSite.mem_keptSet.1 he rfl

/-- After inlining the fresh rule of a factoring, the fresh rule is unreachable from an old start
of a preconditioned grammar and every old rule is reachable from it. -/
theorem Factoring.inlineSite_reach {V : Type} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} (f : G.Factoring) {s : V}
    (hpre : G.IsPreconditioned s) : Option.none ∉ f.inlineSite.graph.reachSet (Option.some s) ∧ ∀ (T
    : V), Option.some T ∈ f.inlineSite.graph.reachSet (Option.some s) := by
  classical
  have key : ∀ ℬ : BlockLift.BlockSet f.graph, ℬ = f.inlineSite.blocks →
      ∀ K : (BlockLift.liftGraph f.graph ℬ).KeptSet, (∀ R e, e ∈ K R ↔
        (⟨R, e⟩ : Σ R', (BlockLift.liftGraph f.graph ℬ).Production R') ≠
          ⟨some f.rule, Sum.inl (f.oldProduction f.prod)⟩) →
      none ∉ ((BlockLift.liftGraph f.graph ℬ).maskSub K).reachSet (some s) ∧
      ∀ T : V, some T ∈ ((BlockLift.liftGraph f.graph ℬ).maskSub K).reachSet (some s) := by
    intro ℬ hℬ K hK
    rw [inlineSite_blocks] at hℬ
    subst hℬ
    have hA : f.MasksFactored K := hK
    exact ⟨fun h => reach_inline_ne_none hA ((Skeleton.mem_reachSet _).1 h) rfl,
      fun T => (Skeleton.mem_reachSet _).2 (reach_inline_some hA (hpre T))⟩
  exact key _ rfl f.inlineSite.keptSet fun _ _ => f.inlineSite.mem_keptSet

namespace Factoring

variable {G} (f : G.Factoring)

/-- The **production map of the inlined factoring** at an old rule: a kept production is itself,
and the lifted production (the factored production with the fresh rule inlined) is the factored
production. -/
def inlineSiteProductionMap (T : V) : f.inlineSite.graph.Production (some T) → G.Production T
  | ⟨Sum.inl p, _⟩ => p
  | ⟨Sum.inr b, _⟩ => cast (congrArg G.Production (f.inlineSite_root b)) f.prod

/-- The production map of the inlined factoring keeps multiplicities. -/
theorem mult_inlineSiteProductionMap (T : V) (e : f.inlineSite.graph.Production (some T)) (S : V) :
    G.mult T (f.inlineSiteProductionMap T e) S = f.inlineSite.graph.mult (some T) e (some S) := by
  obtain ⟨p | b, he⟩ := e
  · change G.mult T p S = f.graph.mult (some T) (f.oldProduction p) (some S)
    rw [f.graph_mult_some_some_of_not (f.not_isFactored_of_mem_keptSet he)]
  · obtain rfl := f.inlineSite_root b
    change G.mult f.rule f.prod S = b.1.frontierMult (some S)
    rw [f.inlineSite_block_val b, inlineFragment_frontierMult_some]

/-- The production map of the inlined factoring keeps surcharges. -/
theorem cost_inlineSiteProductionMap (T : V) (e : f.inlineSite.graph.Production (some T)) :
    G.cost T (f.inlineSiteProductionMap T e) = f.inlineSite.graph.cost (some T) e := by
  obtain ⟨p | b, he⟩ := e
  · rfl
  · obtain rfl := f.inlineSite_root b
    change G.cost f.rule f.prod = b.1.nodeSum f.graph.cost
    rw [f.inlineSite_block_val b, inlineFragment_nodeSum_cost]

/-- The production map of the inlined factoring is a bijection at every old rule. -/
theorem inlineSiteProductionMap_bijective (T : V) : Function.Bijective (f.inlineSiteProductionMap T)
    := by
  refine ⟨?_, fun q => ?_⟩
  · rintro ⟨p | b, hp⟩ ⟨p' | b', hp'⟩ h
    · change p = p' at h
      subst h
      rfl
    · obtain rfl := f.inlineSite_root b'
      change p = f.prod at h
      subst h
      exact absurd f.isFactored_self (f.not_isFactored_of_mem_keptSet hp)
    · obtain rfl := f.inlineSite_root b
      change f.prod = p' at h
      subst h
      exact absurd f.isFactored_self (f.not_isFactored_of_mem_keptSet hp')
    · obtain rfl := f.inlineSite_root b
      have hb : b = b' := Subtype.ext ((f.inlineSite_block_val b).trans
        (f.inlineSite_block_val b').symm)
      subst hb
      rfl
  · by_cases hq : f.IsFactored T q
    · obtain ⟨rfl, hqq⟩ := Sigma.mk.inj_iff.1 hq
      obtain rfl := eq_of_heq hqq
      exact ⟨f.inlineSite.liftedProduction f.freshProduction, rfl⟩
    · refine ⟨f.inlineSite.baseProduction (f.oldProduction q) fun h => hq ?_, rfl⟩
      obtain ⟨hT, hqq⟩ := Sigma.mk.inj_iff.1 h
      obtain rfl := Option.some_injective _ hT
      exact congrArg (Sigma.mk _) (eq_of_heq hqq)

/-- **Inlining the fresh rule of a factoring returns the grammar, with starts**: the inlined
skeleton preconditioned at `some s` is isomorphic to `G` as a skeleton with starts, through
`Factoring.inlineSiteProductionMap`, when `G` is preconditioned at `s`. -/
noncomputable def inlineSkeletonIso {s : V} (hpre : G.IsPreconditioned s) :
    (f.inlineSite.graph.precondition (some s)).SkeletonIso G
      (f.inlineSite.graph.reachStart (some s)) s :=
  optionPreconditionSkeletonIso _ G s (f.inlineSite_reach hpre).1 (f.inlineSite_reach hpre).2
    (fun T => Equiv.ofBijective _ (f.inlineSiteProductionMap_bijective T))
        f.mult_inlineSiteProductionMap
    f.cost_inlineSiteProductionMap

end Factoring

/-- A one-reference production holds exactly one rule, once. -/
theorem exists_mult_eq_ite_of_sum_eq_one {V : Type} [Fintype V] [DecidableEq V]
    {H : PricedGrammars.Skeleton V} {R : V} {e : H.Production R}
    (h1 : ∑ S, H.mult R e S = (1 : ℕ)) : ∃ Y, ∀ (S : V), H.mult R e S = if Y = S then (1 : ℕ) else
        (0
    : ℕ) := by
  classical
  obtain ⟨Y, -, hY⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1.symm ▸ one_ne_zero :
    ∑ S, H.mult R e S ≠ 0)
  have hsum := Finset.add_sum_erase Finset.univ (fun S => H.mult R e S) (Finset.mem_univ Y)
  rw [h1] at hsum
  refine ⟨Y, fun S => ?_⟩
  by_cases hS : Y = S
  · subst hS
    rw [if_pos rfl]
    omega
  · rw [if_neg hS]
    have hle := Finset.single_le_sum (f := fun S => H.mult R e S) (fun _ _ => Nat.zero_le _)
      (Finset.mem_erase.2 ⟨Ne.symm hS, Finset.mem_univ S⟩)
    omega

/-- An inlined one-reference production holds the inlined rule once and nothing else. -/
theorem InlineSite.mult_prod_of_sum_eq_one {V : Type} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} (ι : G.InlineSite)
    (h1 : ∑ S, G.mult ι.rule ι.prod S = (1 : ℕ)) (S : V) : G.mult ι.rule ι.prod S = if ι.target = S
    then (1 : ℕ) else (0 : ℕ) := by
  obtain ⟨Y, hY⟩ := exists_mult_eq_ite_of_sum_eq_one h1
  have hX : G.mult ι.rule ι.prod ι.target ≠ 0 := (Fin.pos ι.ref).ne'
  rw [hY] at hX
  have hYX : Y = ι.target := by
    by_contra h
    exact hX (if_neg h)
  rw [hY, hYX]

/-- **The lifted production of a one-reference inlined production holds what the production `x` of
the inlined rule holds.** -/
theorem InlineSite.graph_mult_liftedProduction_of_sum_eq_one {V : Type} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} (ι : G.InlineSite)
    (h1 : ∑ S, G.mult ι.rule ι.prod S = (1 : ℕ)) (x : G.Production ι.target) (S : V) : ι.graph.mult
        ι.rule
    (ι.liftedProduction x) S = G.mult ι.target x S := by
  have h := ι.block_frontierMult x S
  rw [ι.mult_prod_of_sum_eq_one h1 S] at h
  rw [graph_mult_liftedProduction]
  omega

end Skeleton

end PricedGrammars
