/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Skeleton.GrammarIso
public import PricedGrammars.StructureChange.Factoring
public import PricedGrammars.StructureChange.LiftLaw

/-!
# Undoing a factoring: lift the two-node block, mask the factored production

Factoring a production `p` of a rule `R` through a fresh rule `M` (`Skeleton.Factoring`) is
reversible by the block operations alone when the skeleton is preconditioned at its start. In the
factored skeleton, the factored production followed by the one production of `M` is a block of order
two, rooted at `R`, whose frontier is the reference multiset of the original `p` and whose summed
surcharge is `p`'s own. Lifting that block adds a production of `R` equal to the original `p`;
masking the factored production then leaves `M` referenced by nothing, and preconditioning at the
start prunes it. The result is isomorphic to the original skeleton.

## Main definitions

* `Factoring.inlineFragment` — the two-node fragment: the factored production at the factored
  rule, the fresh production at its reference to the fresh rule, holes everywhere else.
* `Factoring.MasksFactored` — a family of productions of the lifted skeleton that removes exactly
  the factored production.
* `Factoring.inlineProductionMap` — the production map of the inversion at an old rule, on any kept
  set of the lifted skeleton.

## Main results

* `Factoring.inlineFragment_order`, `inlineFragment_isBlock`,
  `inlineFragment_frontierMult_some`, `inlineFragment_frontierMult_none`,
  `inlineFragment_nodeSum_cost` — the fragment is a block of order two with the frontier and the
  surcharge of the original production.
* `Factoring.isKeptSet_inlineMask`, `Factoring.MasksFactored.isKeptSet` — masking the factored
  production of a block lift keeps a production at every rule: the mask is a kept set.
* `Factoring.reach_inline_some`, `Factoring.reach_inline_ne_none` — after the lift and
  the mask every old rule stays reachable and the fresh rule is unreachable.
* `Factoring.inline_iso` — lifting the fragment, masking the factored production and
  preconditioning at the start gives a skeleton isomorphic to `G`, when `G` is preconditioned.
* `Factoring.exists_inline_block` — the whole inverse statement in one piece.

## Modeling decisions

* The masked production is named as a `Sigma` pair, `⟨some rule, Sum.inl prod⟩`; productions carry
  no decidable equality, so the kept set is a classical filter. The masked skeleton is formed on
  the family bundled with its kept-set proof (`MasksFactored.isKeptSet`, `isKeptSet_inlineMask`);
  in `exists_inline_block` that proof rests on the block conjunct, so the block is bound as a
  witness `hβ`. The production map is defined on any kept set; its multiplicity and bijectivity
  lemmas read it on the family that masks exactly the factored production, which they need.
* The isomorphism sends the lifted block production to the original production and every other
  kept production to itself; it reads multiplicities only (`GrammarIso.Iso`).

## Scope

The skeleton round trip only. Nothing here states the charge, pricing or law consequences of the
isomorphism, and the isomorphism is claimed only for a skeleton preconditioned at its start.

## Tags

structure change, factoring, inlining, block lift, mask, precondition, isomorphism
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

namespace Factoring

open BlockLift

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} (f : G.Factoring)

/-- The **two-node fragment** of a factoring: at the factored rule, the factored production; at its
reference to the fresh rule, the fresh production with holes at all its references; holes at every
old reference. -/
def inlineFragment : Fragment f.graph (some f.rule) :=
  .node (f.oldProduction f.prod) fun
    | none => fun _ => .node f.freshProduction fun T _ => .hole T
    | some S => fun _ => .hole (some S)

omit [DecidableEq V] in
/-- The two-node fragment has two production nodes. -/
theorem inlineFragment_order : f.inlineFragment.order = 2 := by
  simp [inlineFragment, Fintype.sum_option]

omit [DecidableEq V] in
/-- The two-node fragment is a block. -/
theorem inlineFragment_isBlock : f.inlineFragment.IsBlock :=
  le_of_eq f.inlineFragment_order.symm

/-- The frontier of the two-node fragment at an old rule is the multiplicity of the original
production: the kept references at the factored production and the moved ones below it. -/
theorem inlineFragment_frontierMult_some (S : V) :
    f.inlineFragment.frontierMult (some S) = G.mult f.rule f.prod S := by
  rw [← f.kept_add_moved S]
  simp [inlineFragment, Fintype.sum_option, add_comm]

/-- The frontier of the two-node fragment has no hole at the fresh rule. -/
theorem inlineFragment_frontierMult_none : f.inlineFragment.frontierMult none = 0 := by
  simp [inlineFragment, Fintype.sum_option]

omit [DecidableEq V] in
/-- The surcharge summed over the two-node fragment is the surcharge of the original production:
the fresh production carries none. -/
theorem inlineFragment_nodeSum_cost :
    f.inlineFragment.nodeSum f.graph.cost = G.cost f.rule f.prod := by
  simp only [inlineFragment, Fragment.nodeSum_node, Fintype.sum_option, Fragment.nodeSum_hole,
    Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.card_univ, graph_mult_factored_none,
    Fintype.card_unique, one_smul]
  exact add_zero _

/-! ### The lifted and masked skeleton -/

omit [DecidableEq V] in
/-- A block of the one-block set of the two-node fragment is the two-node fragment, at the
factored rule. -/
theorem eq_inlineFragment_of_mem {T : Option V}
    (b : blocksAt f.graph (singleBlock f.graph f.inlineFragment) T) :
    (⟨T, b.1⟩ : Σ R, Fragment f.graph R) = ⟨some f.rule, f.inlineFragment⟩ :=
  Finset.mem_singleton.1 ((mem_blocksAt f.graph).1 b.2).1

omit [DecidableEq V] in
/-- A block of the one-block set of the two-node fragment is rooted at the factored rule. -/
theorem root_eq_of_mem_inline {T : V}
    (b : blocksAt f.graph (singleBlock f.graph f.inlineFragment) (some T)) : T = f.rule :=
  Option.some_injective _ (congrArg Sigma.fst (f.eq_inlineFragment_of_mem b))

/-- A block of the one-block set of the two-node fragment has its frontier. -/
theorem frontierMult_of_mem_inline {T : Option V}
    (b : blocksAt f.graph (singleBlock f.graph f.inlineFragment) T) (X : Option V) :
    b.1.frontierMult X = f.inlineFragment.frontierMult X :=
  congrArg (fun x : Σ R, Fragment f.graph R => x.2.frontierMult X) (f.eq_inlineFragment_of_mem b)

variable (A : ∀ R : Option V,
    Finset ((liftGraph f.graph (singleBlock f.graph f.inlineFragment)).Production R))

/-- The family `A` of kept productions **masks exactly the factored production** of the lifted
skeleton (the factored skeleton with its two-node fragment lifted): it keeps every other production
and not that one. -/
def MasksFactored : Prop :=
  ∀ (R : Option V) (e : (liftGraph f.graph (singleBlock f.graph f.inlineFragment)).Production R),
    e ∈ A R ↔ (⟨R, e⟩ : Σ R', (liftGraph f.graph (singleBlock f.graph f.inlineFragment)).Production
        R') ≠
      ⟨some f.rule, Sum.inl (f.oldProduction f.prod)⟩

variable {f A}

/-- Under a mask of exactly the factored production of the lifted skeleton, an old production kept
at an old rule is not the factored production. -/
theorem not_isFactored_of_mem (hA : f.MasksFactored A) {T : V} {p : G.Production T}
    (hp : (Sum.inl (f.oldProduction p) : (liftGraph f.graph (singleBlock f.graph
        f.inlineFragment)).Production
      (some T)) ∈ A (some T)) : ¬ f.IsFactored T p := by
  intro h
  obtain ⟨rfl, hpq⟩ := Sigma.mk.inj_iff.1 h
  obtain rfl := eq_of_heq hpq
  exact (hA _ _).1 hp rfl

/-- Under a mask of exactly the factored production of the lifted skeleton, every old production
that is not the factored one is kept. -/
theorem mem_of_not_isFactored (hA : f.MasksFactored A) {T : V} {p : G.Production T}
    (hp : ¬ f.IsFactored T p) :
    (Sum.inl (f.oldProduction p) : (liftGraph f.graph (singleBlock f.graph
        f.inlineFragment)).Production
      (some T)) ∈ A (some T) := by
  refine (hA _ _).2 fun h => hp ?_
  obtain ⟨hT, hpq⟩ := Sigma.mk.inj_iff.1 h
  obtain rfl := Option.some_injective _ hT
  exact congrArg (Sigma.mk _) (Sum.inl_injective (eq_of_heq hpq))

/-- Under a mask of exactly the factored production of the lifted skeleton, the lifted production of
the block is kept. -/
theorem mem_block (hA : f.MasksFactored A)
    (b : blocksAt f.graph (singleBlock f.graph f.inlineFragment) (some f.rule)) :
    (Sum.inr b : (liftGraph f.graph (singleBlock f.graph f.inlineFragment)).Production (some
        f.rule)) ∈
      A (some f.rule) :=
  (hA _ _).2 fun h => Sum.inr_ne_inl (eq_of_heq (Sigma.mk.inj_iff.1 h).2)

variable (f) in
open scoped Classical in
/-- **Masking the factored production of a block lift keeps a production at every rule**: at the
factored rule the lifted block production stays, and every other rule keeps all its productions. -/
theorem isKeptSet_inlineMask {β : Fragment f.graph (some f.rule)} (hβ : β.IsBlock) :
    (liftGraph f.graph (singleBlock f.graph β)).IsKeptSet fun R => Finset.univ.filter fun e =>
      (⟨R, e⟩ : Σ R' : Option V, (liftGraph f.graph (singleBlock f.graph β)).Production R') ≠
        ⟨some f.rule, Sum.inl (f.oldProduction f.prod)⟩ := by
  intro R
  by_cases hRr : R = some f.rule
  · subst hRr
    exact ⟨Sum.inr ⟨β, mem_blocksAt_singleBlock f.graph hβ⟩, Finset.mem_filter.2
      ⟨Finset.mem_univ _, fun h => Sum.inr_ne_inl (eq_of_heq (Sigma.mk.inj_iff.1 h).2)⟩⟩
  · have hR : (liftGraph f.graph (singleBlock f.graph β)).n R ≠ 0 := Fintype.card_ne_zero
    obtain ⟨e⟩ := Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero hR)
    exact ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => hRr (congrArg Sigma.fst h)⟩⟩

open scoped Classical in
/-- A family that masks exactly the factored production is a kept set. -/
theorem MasksFactored.isKeptSet (hA : f.MasksFactored A) :
    (liftGraph f.graph (singleBlock f.graph f.inlineFragment)).IsKeptSet A := by
  have hAe : A = fun R => Finset.univ.filter fun e =>
      (⟨R, e⟩ : Σ R' : Option V,
        (liftGraph f.graph (singleBlock f.graph f.inlineFragment)).Production R') ≠
        ⟨some f.rule, Sum.inl (f.oldProduction f.prod)⟩ :=
    funext fun R => Finset.ext fun e => by
      rw [hA, Finset.mem_filter]
      exact (and_iff_right (Finset.mem_univ e)).symm
  rw [hAe]
  exact isKeptSet_inlineMask f f.inlineFragment_isBlock

/-- **Reachability survives the inversion**: every rule reachable from a rule `S` in `G` is
reachable from `some S` in the lifted skeleton with exactly the factored production masked; the
block production stands in for the factored one. -/
theorem reach_inline_some (hA : f.MasksFactored A) {S T : V} (hT : G.Reach S T) :
    ((liftGraph f.graph (singleBlock f.graph f.inlineFragment)).maskSub ⟨A, hA.isKeptSet⟩).Reach
      (some S) (some T) := by
  induction hT with
  | refl => exact CountFlow.UsedReaches.refl
  | @step U T _ q _ hm ih =>
    by_cases hq : f.IsFactored U q
    · obtain ⟨rfl, hqq⟩ := Sigma.mk.inj_iff.1 hq
      obtain rfl := eq_of_heq hqq
      let b : blocksAt f.graph (singleBlock f.graph f.inlineFragment) (some f.rule) :=
        ⟨f.inlineFragment, mem_blocksAt_singleBlock f.graph f.inlineFragment_isBlock⟩
      refine CountFlow.UsedReaches.step ih ⟨Sum.inr b, mem_block hA b⟩ trivial ?_
      change f.inlineFragment.frontierMult (some T) ≠ 0
      rwa [inlineFragment_frontierMult_some]
    · refine CountFlow.UsedReaches.step ih ⟨Sum.inl (f.oldProduction q), mem_of_not_isFactored hA
          hq⟩
        trivial ?_
      change f.graph.mult (some U) (f.oldProduction q) (some T) ≠ 0
      rwa [f.graph_mult_some_some_of_not hq]

/-- **The fresh rule is pruned**: in the lifted skeleton with exactly the factored production
masked, nothing reachable from an old rule is the fresh rule. -/
theorem reach_inline_ne_none (hA : f.MasksFactored A) {S : V} {x : Option V}
    (hx : ((liftGraph f.graph (singleBlock f.graph f.inlineFragment)).maskSub
      ⟨A, hA.isKeptSet⟩).Reach (some S) x) : x ≠ none := by
  induction hx with
  | refl => exact Option.some_ne_none S
  | @step Y Z _ e _ hm ih =>
    rintro rfl
    obtain ⟨U, rfl⟩ := Option.ne_none_iff_exists'.1 ih
    obtain ⟨e | b, he⟩ := e
    · have hnf := not_isFactored_of_mem (p := e) hA he
      exact hm (f.graph_mult_some_none_of_not hnf)
    · change b.1.frontierMult none ≠ 0 at hm
      rw [f.frontierMult_of_mem_inline b, inlineFragment_frontierMult_none] at hm
      exact hm rfl

variable (f) in
/-- The **production map of the inversion** at an old rule, on any kept set `K` of the lifted
skeleton: a kept old production is itself, and the lifted production of the block is the original
factored production. -/
def inlineProductionMap
    (K : (liftGraph f.graph (singleBlock f.graph f.inlineFragment)).KeptSet) (T : V) :
    ((liftGraph f.graph (singleBlock f.graph f.inlineFragment)).maskSub K).Production (some T) →
      G.Production T
  | ⟨Sum.inl p, _⟩ => p
  | ⟨Sum.inr b, _⟩ => cast (congrArg G.Production (f.root_eq_of_mem_inline b).symm) f.prod

/-- The production map of the inversion keeps the multiplicities of the old rules, on the lifted
skeleton with exactly the factored production masked. -/
theorem mult_inlineProductionMap (hA : f.MasksFactored A) (T : V)
    (e : ((liftGraph f.graph (singleBlock f.graph f.inlineFragment)).maskSub
      ⟨A, hA.isKeptSet⟩).Production (some T))
    (S : V) :
    G.mult T (f.inlineProductionMap ⟨A, hA.isKeptSet⟩ T e) S =
      ((liftGraph f.graph (singleBlock f.graph f.inlineFragment)).maskSub
        ⟨A, hA.isKeptSet⟩).mult (some T) e (some S) := by
  obtain ⟨p | b, he⟩ := e
  · have hnf := not_isFactored_of_mem (p := p) hA he
    change G.mult T p S = f.graph.mult (some T) (f.oldProduction p) (some S)
    rw [f.graph_mult_some_some_of_not hnf]
  · obtain rfl := f.root_eq_of_mem_inline b
    change G.mult f.rule f.prod S = b.1.frontierMult (some S)
    rw [f.frontierMult_of_mem_inline b, inlineFragment_frontierMult_some]

/-- The production map of the inversion is a bijection at every old rule, on the lifted skeleton
with exactly the factored production masked. -/
theorem inlineProductionMap_bijective (hA : f.MasksFactored A) (T : V) :
    Function.Bijective (f.inlineProductionMap ⟨A, hA.isKeptSet⟩ T) := by
  refine ⟨?_, fun p => ?_⟩
  · rintro ⟨p | b, hp⟩ ⟨p' | b', hp'⟩ h
    · change p = p' at h
      subst h
      rfl
    · obtain rfl := f.root_eq_of_mem_inline b'
      change p = f.prod at h
      subst h
      exact absurd f.isFactored_self (not_isFactored_of_mem hA hp)
    · obtain rfl := f.root_eq_of_mem_inline b
      change f.prod = p' at h
      subst h
      exact absurd f.isFactored_self (not_isFactored_of_mem hA hp')
    · obtain rfl := f.root_eq_of_mem_inline b
      have hb : b = b' := Subtype.ext (sigma_mk_injective
        ((f.eq_inlineFragment_of_mem b).trans (f.eq_inlineFragment_of_mem b').symm))
      subst hb
      rfl
  · by_cases hp : f.IsFactored T p
    · obtain ⟨rfl, hpp⟩ := Sigma.mk.inj_iff.1 hp
      obtain rfl := eq_of_heq hpp
      let b : blocksAt f.graph (singleBlock f.graph f.inlineFragment) (some f.rule) :=
        ⟨f.inlineFragment, mem_blocksAt_singleBlock f.graph f.inlineFragment_isBlock⟩
      exact ⟨⟨Sum.inr b, mem_block hA b⟩, rfl⟩
    · exact ⟨⟨Sum.inl (f.oldProduction p), mem_of_not_isFactored hA hp⟩, rfl⟩

/-- **The inversion returns `G`**: on a skeleton preconditioned at `s`, lifting the two-node
fragment, masking the factored production and preconditioning at `some s` gives a skeleton
isomorphic to `G`. -/
theorem inline_iso (hA : f.MasksFactored A) {s : V} (hpre : G.IsPreconditioned s) :
    Nonempty (GrammarIso.Iso
      (((liftGraph f.graph (singleBlock f.graph f.inlineFragment)).maskSub
        ⟨A, hA.isKeptSet⟩).precondition (some s)) G) := by
  set M := (liftGraph f.graph (singleBlock f.graph f.inlineFragment)).maskSub ⟨A, hA.isKeptSet⟩
    with hM
  have hnone : none ∉ M.reachSet (some s) := fun h =>
    reach_inline_ne_none hA ((M.mem_reachSet).1 h) rfl
  have hsome : ∀ T, some T ∈ M.reachSet (some s) := fun T =>
    (M.mem_reachSet).2 (reach_inline_some hA (hpre T))
  have hget : ∀ r : {x // x ∈ M.reachSet (some s)}, r.1.isSome := fun r =>
    Option.ne_none_iff_isSome.1 fun h => hnone (h ▸ r.2)
  let vmap : {x // x ∈ M.reachSet (some s)} ≃ V :=
    { toFun := fun r => r.1.get (hget r)
      invFun := fun T => ⟨some T, hsome T⟩
      left_inv := fun r => Subtype.ext (Option.some_get _)
      right_inv := fun _ => rfl }
  refine ⟨{ vmap := vmap, emap := fun r => ?_, mult_eq := ?_ }⟩
  · obtain ⟨_ | T, hr⟩ := r
    · exact absurd hr hnone
    · exact Equiv.ofBijective (f.inlineProductionMap ⟨A, hA.isKeptSet⟩ T)
        (inlineProductionMap_bijective hA T)
  · rintro ⟨_ | T, hr⟩ e ⟨_ | S, hS⟩
    · exact absurd hr hnone
    · exact absurd hr hnone
    · exact absurd hS hnone
    · exact mult_inlineProductionMap hA T e S

variable (f)

open scoped Classical in
/-- **A factoring is undone by a block lift and a mask**: the factored skeleton has a block of
order two at the factored rule, with the frontier and the surcharge of the original production and
no hole at the fresh rule, such that lifting it, masking the factored production and
preconditioning at `some s` gives back `G` up to isomorphism, when `G` is preconditioned at
`s`. -/
theorem exists_inline_block {s : V} (hpre : G.IsPreconditioned s) :
    ∃ β : BlockLift.Fragment f.graph (some f.rule),
      ∃ hβ : β.IsBlock, β.order = 2 ∧
      (∀ S : V, β.frontierMult (some S) = G.mult f.rule f.prod S) ∧
      β.frontierMult none = 0 ∧
      β.nodeSum f.graph.cost = G.cost f.rule f.prod ∧
      Nonempty (GrammarIso.Iso
        (((BlockLift.liftGraph f.graph (BlockLift.singleBlock f.graph β)).maskSub
            ⟨fun R => Finset.univ.filter fun e =>
              (⟨R, e⟩ : Σ R' : Option V, (BlockLift.liftGraph f.graph
                  (BlockLift.singleBlock f.graph β)).Production R') ≠
                ⟨some f.rule, Sum.inl (f.oldProduction f.prod)⟩,
              isKeptSet_inlineMask f hβ⟩).precondition (some s)) G) :=
  ⟨f.inlineFragment, f.inlineFragment_isBlock, f.inlineFragment_order,
    f.inlineFragment_frontierMult_some, f.inlineFragment_frontierMult_none,
    f.inlineFragment_nodeSum_cost,
    inline_iso (fun R e => by rw [Finset.mem_filter]; exact and_iff_right (Finset.mem_univ e))
      hpre⟩

end Factoring

end Skeleton

end PricedGrammars
