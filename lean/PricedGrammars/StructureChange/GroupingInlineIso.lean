/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.ProductionGrouping
public import PricedGrammars.StructureChange.ReferenceInlining

/-!
# Inlining the fresh rule of a grouping returns the grammar

Grouping a set `K` of productions of a rule `R` under a fresh rule `X` (a `Grouping`) replaces the
members of `K` at `R` by one production `R → ⟨X⟩` whose one reference is `X`, whose productions are
the copies of the members. Inlining `X` at `R → ⟨X⟩` (an `InlineSite` of the grouped skeleton)
replaces `R → ⟨X⟩` by one production per copy, with the references of the copy; the fresh rule is
then referenced by nothing, and preconditioning at an old start prunes it. The result is `G` up to
renaming when every rule of `G` is reachable from that start.

## Main results

* `Grouping.groupInlineSite` — the inline site of the fresh rule at `R → ⟨X⟩`.
* `Grouping.eq_groupInlineSite` — every inline site at `R → ⟨X⟩` is that one.
* `Grouping.groupInlineSite_iso` — inlining it and preconditioning at `some s` gives a skeleton
  isomorphic to `G`, when `G` is preconditioned at `s`.
* `Grouping.inline_theory` — such a site exists, and every such site returns `G` up to renaming,
  when `G` is preconditioned at `s`.
* `Grouping.cost_inlineProductionMap` — the production map of the inlined grouping keeps surcharges;
  `Grouping.sigma_inlineProductionMap_liftedProduction` — it sends the lifted production of a copy
  to the
  member it copies.
* `Grouping.inlineSkeletonIso` — the inlined skeleton preconditioned at `some s`, as an
  isomorphism of skeletons with starts onto `G` (start, references and surcharges kept), when `G`
  is preconditioned at `s`.

## Modeling decisions

* **Isomorphism of skeletons.** "Up to renaming" is `GrammarIso.Iso`: bijections of rules and of
  productions keeping multiplicities. The surcharges agree too (a lifted production carries the
  summed surcharge `0 + cost(x)`); `GrammarIso.Iso` does not record them, and
  `Grouping.inlineSkeletonIso` records them with the start, through the same production map
  `Grouping.inlineProductionMap`.

## Scope

The skeleton round trip only; the charge and pricing consequences are those of an isomorphism.

## Tags

structure change, grouping, inlining, fresh rule, isomorphism, reversibility
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

namespace Grouping

open BlockLift

variable {V : Type} [Fintype V] {G : Skeleton V} (g : G.Grouping)

/-- The **inline site of the fresh rule** at the grouping production `R → ⟨X⟩`: its one occurrence
of `X`. -/
def groupInlineSite : g.graph.InlineSite where
  rule := some g.rule
  prod := g.groupProduction
  target := none
  ref := ⟨0, Nat.one_pos⟩

/-- **Every inline site at the grouping production `R → ⟨X⟩` is the inline site of the fresh rule**:
its target is the one rule `R → ⟨X⟩` references, and it has one occurrence there. -/
theorem eq_groupInlineSite (ι : g.graph.InlineSite)
    (h : (⟨ι.rule, ι.prod⟩ : Σ R, g.graph.Production R) = ⟨some g.rule, g.groupProduction⟩) :
    ι = g.groupInlineSite := by
  obtain ⟨rule, prod, target, ref⟩ := ι
  obtain ⟨rfl, hp⟩ := Sigma.mk.inj_iff.1 h
  obtain rfl := eq_of_heq hp
  cases target with
  | none =>
    have h1 : ref = ⟨0, Nat.one_pos⟩ :=
      Fin.ext (by
        have : ref.1 < 1 := ref.2
        change ref.1 = 0
        omega)
    subst h1
    rfl
  | some S =>
    exfalso
    have : ref.1 < 0 := ref.2
    exact Nat.not_lt_zero _ this

variable [DecidableEq V]

/-- The frontier of the block of a copy at the inline site of the fresh rule is the references of
the copy. -/
theorem frontierMult_block (x : g.graph.Production none) (S : Option V) :
    (g.groupInlineSite.block x).frontierMult S = g.graph.mult none x S := by
  have h := g.groupInlineSite.block_frontierMult x S
  have e1 : g.graph.mult g.groupInlineSite.rule g.groupInlineSite.prod S +
      g.graph.mult g.groupInlineSite.target x S =
      (if g.groupInlineSite.target = S then 1 else 0) + g.graph.mult none x S := by
    cases S <;> rfl
  rw [e1] at h
  omega

/-- The **copy behind a block** of the inline site of the fresh rule. -/
noncomputable def blockCopy {T : Option V}
    (b : blocksAt g.graph g.groupInlineSite.blocks T) : g.graph.Production none :=
  Classical.choose (g.groupInlineSite.exists_eq_block b)

/-- A block of the inline site of the fresh rule is the block of its copy, rooted at the grouped
rule. -/
theorem blockCopy_spec {T : Option V} (b : blocksAt g.graph g.groupInlineSite.blocks T) :
    (⟨T, b.1⟩ : Σ R, Fragment g.graph R) =
      ⟨some g.rule, g.groupInlineSite.block (g.blockCopy b)⟩ :=
  Classical.choose_spec (g.groupInlineSite.exists_eq_block b)

/-- A block of the inline site of the fresh rule is rooted at the grouped rule. -/
theorem root_eq_of_block {T : Option V} (b : blocksAt g.graph g.groupInlineSite.blocks T) :
    T = some g.rule :=
  (Sigma.mk.inj_iff.1 (g.blockCopy_spec b)).1

/-- The copy behind a block of the inline site of the fresh rule at an old rule `T` is a copy of a
production of `T`. -/
theorem blockCopy_root {T : V} (b : blocksAt g.graph g.groupInlineSite.blocks (some T)) :
    (g.blockCopy b).1.1 = T := by
  rw [g.rule_eq_of_mem (g.blockCopy b).2]
  exact (Option.some_injective _ (g.root_eq_of_block b)).symm

/-- A block of the inline site of the fresh rule has the frontier of its copy. -/
theorem frontierMult_of_block {T : Option V} (b : blocksAt g.graph g.groupInlineSite.blocks T)
    (S : Option V) : b.1.frontierMult S = g.graph.mult none (g.blockCopy b) S := by
  have h := congrArg (fun p : Σ R, Fragment g.graph R => p.2.frontierMult S) (g.blockCopy_spec b)
  exact h.trans (g.frontierMult_block _ S)

omit [DecidableEq V] in
/-- Reading a production of `G` across an equality of rules keeps multiplicities. -/
private theorem mult_cast {R T : V} (h : R = T) (q : G.Production R) (S : V) :
    G.mult T (cast (congrArg G.Production h) q) S = G.mult R q S := by
  subst h
  rfl

omit [DecidableEq V] in
/-- Reading a production of `G` across an equality of rules keeps it as a tagged production. -/
private theorem sigma_cast {R T : V} (h : R = T) (q : G.Production R) :
    (⟨T, cast (congrArg G.Production h) q⟩ : Σ R, G.Production R) = ⟨R, q⟩ := by
  subst h
  rfl

/-- The **production map of the inlined skeleton** at an old rule: a kept production is itself, and
the lifted production of a copy is the member it copies. The grouping production `R → ⟨X⟩` is
masked, so the second case is impossible. -/
noncomputable def inlineProductionMap (T : V) : g.groupInlineSite.graph.Production (some T)
    → G.Production T
  | ⟨Sum.inl (Sum.inl q), _⟩ => q.1
  | ⟨Sum.inl (Sum.inr u), he⟩ => absurd (by
      obtain ⟨⟨⟩, hu⟩ := u
      subst hu
      rfl) (g.groupInlineSite.mem_keptSet.1 he)
  | ⟨Sum.inr b, _⟩ => cast (congrArg G.Production (g.blockCopy_root b)) (g.blockCopy b).1.2

/-- The production map of the inlined skeleton keeps multiplicities. -/
theorem mult_inlineProductionMap (T : V) (e : g.groupInlineSite.graph.Production (some T)) (S : V) :
    G.mult T (g.inlineProductionMap T e) S = g.groupInlineSite.graph.mult (some T) e (some S) := by
  obtain ⟨(q | ⟨⟨⟩, hu⟩) | b, he⟩ := e
  · rfl
  · exact absurd (by subst hu; rfl) (g.groupInlineSite.mem_keptSet.1 he)
  · change G.mult T (cast _ (g.blockCopy b).1.2) S = b.1.frontierMult (some S)
    rw [mult_cast (g.blockCopy_root b), g.frontierMult_of_block b]
    rfl

/-- The image of a lifted production, as a tagged production of `G`, is the member copied. -/
theorem sigma_inlineProductionMap_inr {T : V} (b : blocksAt g.graph g.groupInlineSite.blocks (some
    T))
    (he : (Sum.inr b : (liftGraph g.graph g.groupInlineSite.blocks).Production (some T)) ∈
      g.groupInlineSite.keptSet (some T)) :
    (⟨T, g.inlineProductionMap T ⟨Sum.inr b, he⟩⟩ : Σ R, G.Production R) = (g.blockCopy b).1 :=
  sigma_cast (g.blockCopy_root b) _

/-- The production map of the inlined skeleton is a bijection at every old rule. -/
theorem inlineProductionMap_bijective (T : V) : Function.Bijective (g.inlineProductionMap T) := by
  refine ⟨?_, fun q => ?_⟩
  · rintro ⟨(q | ⟨⟨⟩, hu⟩) | b, hq⟩ ⟨(q' | ⟨⟨⟩, hu'⟩) | b', hq'⟩ h
    · change q.1 = q'.1 at h
      obtain rfl := Subtype.ext h
      rfl
    · exact absurd (by subst hu'; rfl) (g.groupInlineSite.mem_keptSet.1 hq')
    · exfalso
      have h1 := g.sigma_inlineProductionMap_inr b' hq'
      rw [← h] at h1
      apply q.2
      change (⟨T, q.1⟩ : Σ R, G.Production R) ∈ g.memberSet
      rw [show (⟨T, q.1⟩ : Σ R, G.Production R) = (g.blockCopy b').1 from h1]
      exact (g.blockCopy b').2
    · exact absurd (by subst hu; rfl) (g.groupInlineSite.mem_keptSet.1 hq)
    · exact absurd (by subst hu; rfl) (g.groupInlineSite.mem_keptSet.1 hq)
    · exact absurd (by subst hu; rfl) (g.groupInlineSite.mem_keptSet.1 hq)
    · exfalso
      have h1 := g.sigma_inlineProductionMap_inr b hq
      rw [h] at h1
      apply q'.2
      change (⟨T, q'.1⟩ : Σ R, G.Production R) ∈ g.memberSet
      rw [show (⟨T, q'.1⟩ : Σ R, G.Production R) = (g.blockCopy b).1 from h1]
      exact (g.blockCopy b).2
    · exact absurd (by subst hu'; rfl) (g.groupInlineSite.mem_keptSet.1 hq')
    · have h1 := g.sigma_inlineProductionMap_inr b hq
      have h2 := g.sigma_inlineProductionMap_inr b' hq'
      rw [h] at h1
      have hx : g.blockCopy b = g.blockCopy b' := Subtype.ext (h1.symm.trans h2)
      have hb : b = b' := Subtype.ext (sigma_mk_injective
        ((g.blockCopy_spec b).trans (hx ▸ (g.blockCopy_spec b').symm)))
      subst hb
      rfl
  · by_cases hq : g.IsGrouped T q
    · have hT : T = g.rule := g.rule_eq_of_mem hq
      subst hT
      let b : blocksAt g.graph g.groupInlineSite.blocks (some g.rule) :=
        ⟨g.groupInlineSite.block (g.copyProduction q hq),
          g.groupInlineSite.block_mem_blocksAt (g.copyProduction q hq)⟩
      have he : (Sum.inr b : (liftGraph g.graph g.groupInlineSite.blocks).Production (some g.rule))
          ∈
          g.groupInlineSite.keptSet (some g.rule) :=
        (g.groupInlineSite.liftedProduction (g.copyProduction q hq)).2
      refine ⟨⟨Sum.inr b, he⟩, ?_⟩
      have hx : g.blockCopy b = g.copyProduction q hq :=
        (g.groupInlineSite.block_injective (eq_of_heq (Sigma.mk.inj_iff.1
          (g.blockCopy_spec b)).2)).symm
      have h1 := g.sigma_inlineProductionMap_inr b he
      rw [hx] at h1
      exact eq_of_heq (Sigma.mk.inj_iff.1 h1).2
    · refine ⟨⟨Sum.inl (Sum.inl ⟨q, hq⟩), g.groupInlineSite.mem_keptSet.2 fun h => ?_⟩, rfl⟩
      have hT := Option.some_injective _ (Sigma.mk.inj_iff.1 h).1
      subst hT
      exact hq (by
        have h' := eq_of_heq (Sigma.mk.inj_iff.1 h).2
        cases h')

/-- **Reachability survives the inlining**: every rule reachable from `S` in `G` is reachable from
`some S` in the inlined skeleton; the lifted production of a copy stands in for its member. -/
theorem reach_inline_some {S T : V} (hT : G.Reach S T) :
    g.groupInlineSite.graph.Reach (some S) (some T) := by
  induction hT with
  | refl => exact CountFlow.UsedReaches.refl
  | @step U T _ q _ hm ih =>
    by_cases hq : g.IsGrouped U q
    · have hU : U = g.rule := g.rule_eq_of_mem hq
      subst hU
      refine CountFlow.UsedReaches.step ih (g.groupInlineSite.liftedProduction (g.copyProduction q
          hq))
        trivial ?_
      change (g.groupInlineSite.block (g.copyProduction q hq)).frontierMult (some T) ≠ 0
      rw [g.frontierMult_block]
      exact hm
    · refine CountFlow.UsedReaches.step ih
        ⟨Sum.inl (Sum.inl ⟨q, hq⟩), g.groupInlineSite.mem_keptSet.2 fun h => ?_⟩ trivial hm
      have hT := Option.some_injective _ (Sigma.mk.inj_iff.1 h).1
      subst hT
      exact hq (by
        have h' := eq_of_heq (Sigma.mk.inj_iff.1 h).2
        cases h')

/-- **The fresh rule is pruned**: after the inlining nothing reachable from an old rule is the
fresh rule. -/
theorem reach_inline_ne_none {S : V} {x : Option V}
    (hx : g.groupInlineSite.graph.Reach (some S) x) : x ≠ none := by
  induction hx with
  | refl => exact Option.some_ne_none S
  | @step Y Z _ e _ hm ih =>
    rintro rfl
    obtain ⟨U, rfl⟩ := Option.ne_none_iff_exists'.1 ih
    obtain ⟨(q | ⟨⟨⟩, hu⟩) | b, he⟩ := e
    · exact hm rfl
    · exact absurd (by subst hu; rfl) (g.groupInlineSite.mem_keptSet.1 he)
    · change b.1.frontierMult none ≠ 0 at hm
      rw [g.frontierMult_of_block b] at hm
      exact hm rfl

/-- **Inlining the fresh rule returns the grammar**: inlining the fresh rule at the grouping
production `R → ⟨X⟩` and preconditioning at `some s` gives a skeleton isomorphic to `G`, when `G` is
preconditioned at `s`. -/
theorem groupInlineSite_iso {s : V} (hpre : G.IsPreconditioned s) :
    Nonempty (GrammarIso.Iso (g.groupInlineSite.graph.precondition (some s)) G) := by
  set M := g.groupInlineSite.graph with hM
  have hnone : none ∉ M.reachSet (some s) := fun h =>
    g.reach_inline_ne_none ((M.mem_reachSet).1 h) rfl
  have hsome : ∀ T, some T ∈ M.reachSet (some s) := fun T =>
    (M.mem_reachSet).2 (g.reach_inline_some (hpre T))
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
    · exact Equiv.ofBijective (g.inlineProductionMap T) (g.inlineProductionMap_bijective T)
  · rintro ⟨_ | T, hr⟩ e ⟨_ | S, hS⟩
    · exact absurd hr hnone
    · exact absurd hr hnone
    · exact absurd hS hnone
    · exact g.mult_inlineProductionMap T e S

/-- **The grouping is reversible**: an inline site of the grouped skeleton at the grouping
production `R → ⟨X⟩` exists, and inlining at any such site and preconditioning at `some s` returns
`G` up to renaming, when `G` is preconditioned at `s`. -/
theorem inline_theory {s : V} (hpre : G.IsPreconditioned s) :
    (∃ ι : g.graph.InlineSite,
      (⟨ι.rule, ι.prod⟩ : Σ R, g.graph.Production R) = ⟨some g.rule, g.groupProduction⟩) ∧
    ∀ ι : g.graph.InlineSite,
      (⟨ι.rule, ι.prod⟩ : Σ R, g.graph.Production R) = ⟨some g.rule, g.groupProduction⟩ →
        Nonempty (GrammarIso.Iso (ι.graph.precondition (some s)) G) :=
  ⟨⟨g.groupInlineSite, rfl⟩, fun ι h => by
    rw [g.eq_groupInlineSite ι h]
    exact g.groupInlineSite_iso hpre⟩

/-- The production map of the inlined grouping keeps surcharges. -/
theorem cost_inlineProductionMap {V : Type} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} (g : G.Grouping) (T : V)
    (e : g.groupInlineSite.graph.Production (Option.some T)) : G.cost T (g.inlineProductionMap T e)
        =
    g.groupInlineSite.graph.cost (Option.some T) e := by
  obtain ⟨(q | ⟨⟨⟩, hu⟩) | b, he⟩ := e
  · rfl
  · exact absurd (by subst hu; rfl) (g.groupInlineSite.mem_keptSet.1 he)
  · have h1 := congrArg (fun x : Σ R, G.Production R => G.cost x.1 x.2)
      (g.sigma_inlineProductionMap_inr b he)
    have h2 := congrArg (fun x : Σ R, BlockLift.Fragment g.graph R => x.2.nodeSum g.graph.cost)
      (g.blockCopy_spec b)
    change G.cost T (g.inlineProductionMap T ⟨Sum.inr b, he⟩) = b.1.nodeSum g.graph.cost
    simp only at h1 h2
    rw [h1, h2]
    exact ((g.groupInlineSite.block_nodeSum g.graph.cost (g.blockCopy b)).trans
      (zero_add _)).symm

section

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : Skeleton V} (g : G.Grouping)

/-- The lifted production of a copy is mapped to the member it copies. -/
theorem sigma_inlineProductionMap_liftedProduction (c : g.graph.Production none) :
    (⟨g.rule, g.inlineProductionMap g.rule (g.groupInlineSite.liftedProduction c)⟩ : Σ R,
        G.Production R) =
      c.1 :=
  (g.sigma_inlineProductionMap_inr ⟨g.groupInlineSite.block c, g.groupInlineSite.block_mem_blocksAt
      c⟩
    (g.groupInlineSite.liftedProduction c).2).trans (congrArg Subtype.val
      (g.groupInlineSite.block_injective (eq_of_heq (Sigma.mk.inj_iff.1
        (g.blockCopy_spec (T := some g.rule)
          ⟨g.groupInlineSite.block c, g.groupInlineSite.block_mem_blocksAt c⟩)).2)).symm)

/-- **Inlining the fresh rule of a grouping returns the grammar, with starts**: the inlined
skeleton preconditioned at `some s` is isomorphic to `G` as a skeleton with starts, through
`Grouping.inlineProductionMap`, when `G` is preconditioned at `s`. -/
noncomputable def inlineSkeletonIso {V : Type} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} (g : G.Grouping) {s : V}
    (hpre : G.IsPreconditioned s) : (g.groupInlineSite.graph.precondition (Option.some
    s)).SkeletonIso G (g.groupInlineSite.graph.reachStart (Option.some s)) s :=
  optionPreconditionSkeletonIso _ G s
    (fun h => g.reach_inline_ne_none ((g.groupInlineSite.graph.mem_reachSet).1 h) rfl)
    (fun T => (g.groupInlineSite.graph.mem_reachSet).2 (g.reach_inline_some (hpre T)))
    (fun T => Equiv.ofBijective _ (g.inlineProductionMap_bijective T)) g.mult_inlineProductionMap
    g.cost_inlineProductionMap

end

end Grouping

end Skeleton

end PricedGrammars
