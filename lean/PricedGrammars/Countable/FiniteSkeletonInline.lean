/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.FiniteSkeletonFragments
public import PricedGrammars.Countable.FragmentInlining
public import PricedGrammars.StructureChange.ReferenceInlining
import PricedGrammars.Countable.FiniteSkeletonMasses -- shake: keep (example)

/-!
# A finite skeleton as a countable skeleton: inlining a reference

On a finite skeleton, inlining a reference (`Skeleton.InlineSite`: lift the two-node
blocks of the site, then mask the production holding the reference) is one step of INLINE on the
one-node system of the countable skeleton (`CountableSkeleton.FragmentSystem.inlineAt`, at the
one-node fragment of that production and the inlined hole). The inlined skeleton is the fragment
skeleton of that step, its inlined charge and its carried rows are the accumulated charge and the
carried rows of the system, and its expansion is the expansion of the system.

## Main definitions

* `Skeleton.InlineSite.prodFragment`, `Skeleton.InlineSite.prodHole` — the one-node fragment of the
  production holding the reference, and the inlined hole.
* `Skeleton.InlineSite.inlineSystem` — the step of INLINE there.
* `Skeleton.InlineSite.inlineProductionEquiv`, `Skeleton.InlineSite.graphSystemIso` — the
  productions of the inlined skeleton as the fragments of the step, and the isomorphism of
  skeletons.

## Main results

All on a finite skeleton.
* `Skeleton.InlineSite.toCountable_block` — the two-node block of a production `x` of the
  inlined rule is the graft of the one-node fragment of `x` at the inlined hole.
* `Skeleton.InlineSite.graphSystemIso` — the inlined skeleton is, as a countable skeleton, the
  fragment skeleton of the step.
* `Skeleton.InlineSite.fragmentCharge_graphSystemIso`,
  `Skeleton.InlineSite.fragmentCharge_cost_graphSystemIso` — the accumulated charge of the step is
  the inlined charge (at a nonnegative function `γ` in place of the charge); the summed surcharge is
  the surcharge field.
* `Skeleton.InlineSite.fragmentRows_graphSystemIso` — the carried rows of the step are the carried
  rows of the inlining (nonnegative rows).
* `Skeleton.InlineSite.fragmentExpand_graphSystemIso` — the expansion of the inlined skeleton is
  the expansion of the step, read through the isomorphism.

## Modeling decisions

* **The kept productions are the one-node fragments left by the step.** A kept base production
  stands for its one-node fragment, the lifted production of `x` for the two-node block of `x`;
  the masked production is the one-node fragment the step removes. The references follow both fixed
  enumerations of the holes, as in `BlockLift.liftGraphSystemIso`.
* **Real data read in `[0, ∞]`**, with `0 ≤ γ` and `0 ≤ Q` where `γ` or the rows are read.

## Scope

* Two finite theorems are re-derived from the countable side as examples: that the expansion is
  a bijection (`InlineSite.expand_bijective`) and, at nonnegative rows, that it carries the
  likelihood (`InlineSite.prob_expand`). The finite theorems hold at any real rows; both proofs
  stand.
* The contraction, the node counts, the accumulated charge of the expansion, the tree map onto the
  preconditioned skeleton and the structure change are not bridged here; nor are the finite
  grouping and factoring round trips.
* One step at one reference only; words of steps are not compared.

## Tags

countable skeleton, finite skeleton, inlining, fragment system, isomorphism, expansion
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal BigOperators

namespace PricedGrammars

namespace Skeleton

namespace InlineSite

open BlockLift CountableSkeleton CountableSkeleton.FragmentSystem

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} (ι : G.InlineSite)

/-- The one-node fragment of the production holding the reference, as a fragment of the one-node
system of the countable skeleton. -/
def prodFragment :
    (oneNode (G.toCountableSkeleton)).FragmentSet ⟨ι.rule, Set.mem_univ _⟩ :=
  ⟨CountableSkeleton.Fragment.ofProduction ι.prod, ι.prod, rfl⟩

/-- The inlined child occurrence, as a hole position of the one-node fragment of the production
holding it. -/
def prodHole : (ι.prodFragment).1.Hole :=
  (Fragment.ofProduction ι.prod).toCountableHole (Fragment.productionHole ι.prod ι.ref)

/-- **The inlining as a step on the one-node system**: the one-node fragment of the production
holding the reference is replaced by its grafts at the inlined hole. Its fragment skeleton is the
inlined skeleton (`graphSystemIso`). -/
def inlineSystem : (G.toCountableSkeleton).FragmentSystem Set.univ :=
  (oneNode (G.toCountableSkeleton)).inlineAt (ι.prodFragment) (ι.prodHole)

/-- **The two-node block is the graft**: the countable fragment of the two-node block of a
production `x` of the inlined rule is the one-node fragment of the production holding the
reference with the one-node fragment of `x` grafted at the inlined hole. -/
theorem toCountable_block (x : G.Production ι.target) :
    (ι.block x).toCountable =
      (ι.prodFragment).1.graftAt (ι.prodHole) (CountableSkeleton.Fragment.ofProduction x)
          := by
  rw [block_eq]
  change CountableSkeleton.Fragment.node (G := G.toCountableSkeleton) ι.prod
      (fun T (j : Fin (G.mult _ ι.prod T)) =>
        (replaceChild (F := Fragment G) (fun S _ => Fragment.hole S) ι.ref
          (Fragment.node x fun T _ => Fragment.hole T) T j).toCountable) =
    CountableSkeleton.Fragment.node (G := G.toCountableSkeleton) ι.prod
      (fun T (j : Fin (G.mult _ ι.prod T)) =>
        ((ι.prodFragment).1.graftAtFun (ι.prodHole) (CountableSkeleton.Fragment.ofProduction
            x)
          ⟨⟨⟨T, CountableSkeleton.Fragment.mem_support_of_fin j⟩, j⟩, PUnit.unit⟩ :
          (G.toCountableSkeleton).Fragment T))
  congr 1
  funext T j
  by_cases h : (⟨T, j⟩ : Σ T, Fin (G.mult _ ι.prod T)) = ⟨ι.target, ι.ref⟩
  · obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.mp h
    obtain rfl := eq_of_heq h
    rw [replaceChild_self]
    exact (CountableSkeleton.Fragment.graftAtFun_self (ι.prodFragment).1 (ι.prodHole)
      (CountableSkeleton.Fragment.ofProduction x)).symm
  · rw [replaceChild_of_ne _ _ _ h]
    refine (CountableSkeleton.Fragment.graftAtFun_ne (ι.prodFragment).1 (i := ι.prodHole)
      (s := ⟨⟨⟨T, CountableSkeleton.Fragment.mem_support_of_fin j⟩, j⟩, PUnit.unit⟩) ?_
      (CountableSkeleton.Fragment.ofProduction x)).symm
    intro hs
    exact h (congrArg (fun s : (ι.prodFragment).1.Hole =>
      (⟨s.1.1.1, s.1.2⟩ : Σ T, Fin (G.mult _ ι.prod T))) hs)

/-- The countable fragment of every production of the inlined skeleton is a fragment of the
step. -/
theorem mem_inlineSystem {R : V} (e : ι.graph.Production R) :
    (⟨R, (productionFragment G ι.blocks e.1).toCountable⟩ :
      Σ S : V, (G.toCountableSkeleton).Fragment S) ∈ (ι.inlineSystem).frags := by
  obtain ⟨q | β, he⟩ := e
  · refine Or.inl ⟨⟨q, rfl⟩, fun h => (ι.mem_keptSet.1 he) ?_⟩
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.mp h
    have h' := eq_of_heq h
    change CountableSkeleton.Fragment.ofProduction (G := G.toCountableSkeleton) q =
      CountableSkeleton.Fragment.ofProduction ι.prod at h'
    simp only [CountableSkeleton.Fragment.ofProduction] at h'
    injection h' with h1 h2
    subst h2
    rfl
  · obtain ⟨x, hx⟩ := ι.mem_blocksAt_iff.1 β.2
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.mp hx
    refine Or.inr ⟨CountableSkeleton.Fragment.ofProduction x, ⟨x, rfl⟩, ?_⟩
    change (⟨ι.rule, β.1.toCountable⟩ : Σ S : V, (G.toCountableSkeleton).Fragment S) = _
    rw [eq_of_heq h, toCountable_block ι]

/-- **The productions of the inlined skeleton are the fragments of the inlined system**, rule by
rule: a kept base production goes to its one-node fragment, the lifted production of `x` to the
graft of `x` at the inlined hole. -/
def inlineProductionEquiv (R : V) :
    ι.graph.Production R ≃ (ι.inlineSystem).FragmentSet ⟨R, Set.mem_univ R⟩ :=
  Equiv.ofBijective
    (fun e => ⟨(productionFragment G ι.blocks e.1).toCountable, ι.mem_inlineSystem e⟩)
    ⟨fun e₁ e₂ h => Subtype.ext (productionFragment_injective ι.blocks R
      (BlockLift.Fragment.toCountable_injective R (congrArg Subtype.val h))),
    fun ⟨F, hF⟩ => by
      rcases hF with ⟨⟨p, hp⟩, hne⟩ | ⟨H, ⟨x, hx⟩, he⟩
      · refine ⟨⟨.inl p, ι.mem_keptSet.2 fun h => hne ?_⟩, ?_⟩
        · obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.mp h
          obtain rfl := Sum.inl_injective (eq_of_heq h)
          change (⟨ι.rule, F⟩ : Σ S : V, (G.toCountableSkeleton).Fragment S) =
            ⟨ι.rule, CountableSkeleton.Fragment.ofProduction ι.prod⟩
          rw [show F = _ from hp]
        · apply Subtype.ext
          change CountableSkeleton.Fragment.ofProduction p = F
          exact hp.symm
      · obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp he
        change R = ι.rule at h1
        subst h1
        refine ⟨ι.liftedProduction x, Subtype.ext ?_⟩
        change (ι.block x).toCountable = F
        rw [eq_of_heq h2, show H = _ from hx]
        exact ι.toCountable_block x⟩

@[simp]
theorem inlineProductionEquiv_apply_coe {R : V} (e : ι.graph.Production R) :
    (ι.inlineProductionEquiv R e).1 = (productionFragment G ι.blocks e.1).toCountable :=
  rfl

/-- **The inlined skeleton is the fragment skeleton of the inlined system**: the rules of `G` are
the rules of `Set.univ`, a production is the countable fragment it stands for, and the child
occurrences are matched with the holes through the fixed enumerations of the two sides, so that
the expansion of the inlined skeleton is the expansion of the system
(`fragmentExpand_graphSystemIso`). -/
def graphSystemIso :
    CountableSkeleton.SkeletonRuleIso (ι.graph.toCountableSkeleton)
      (fragmentSkeleton (ι.inlineSystem)) where
  ruleEquiv := (Equiv.Set.univ V).symm
  productionEquiv := ι.inlineProductionEquiv
  refEquiv _ e S :=
    (productionFragmentHoleEquiv G ι.blocks e.1 S).symm.trans
      ((productionFragment G ι.blocks e.1).holeIndexEquiv S)

/-- **The accumulated charge is the inlined charge**: at a nonnegative function in place of the
charge, the countable accumulated charge of the fragment of every production of the inlined skeleton
is the inlined charge read through the embedding. -/
theorem fragmentCharge_graphSystemIso {γ : G.ProdFun} (hγ : ∀ R p, 0 ≤ γ R p)
    (R : V) (e : ι.graph.Production R) :
    fragmentCharge (G.toCountableCharge γ) (ι.inlineSystem)
        ((ι.graphSystemIso).ruleEquiv R) ((ι.graphSystemIso).productionEquiv R e) =
      ι.graph.toCountableCharge (ι.inlinedCharge γ) R e :=
  fragmentCharge_liftGraphSystemIso ι.blocks hγ R e.1

/-- The surcharge field of the inlined skeleton is the summed surcharge of the fragments. -/
theorem fragmentCharge_cost_graphSystemIso (R : V) (e : ι.graph.Production R) :
    fragmentCharge (G.toCountableCharge G.cost) (ι.inlineSystem)
        ((ι.graphSystemIso).ruleEquiv R) ((ι.graphSystemIso).productionEquiv R e) =
      ι.graph.toCountableCharge ι.graph.cost R e := by
  rw [fragmentCharge_graphSystemIso ι G.cost_nonneg, inlinedCharge_cost]

/-- **The carried rows of the system are the carried rows of the inlining**: at nonnegative rows
read in `[0, ∞]`, the carried row of the fragment of every production of the inlined skeleton is
the carried row `carriedRows` read in `[0, ∞]`. -/
theorem fragmentRows_graphSystemIso {Q : G.ProdFun} (hQ : ∀ R p, 0 ≤ Q R p)
    (R : V) (e : ι.graph.Production R) :
    fragmentRows (fun R p => ENNReal.ofReal (Q R p)) (ι.inlineSystem)
        ((ι.graphSystemIso).ruleEquiv R) ((ι.graphSystemIso).productionEquiv R e) =
      ENNReal.ofReal (ι.carriedRows Q R e) := by
  refine (Fragment.mass_toCountable hQ _).trans (congrArg ENNReal.ofReal ?_)
  obtain ⟨q | β, he⟩ := e
  · change BlockLift.Fragment.nodeProd Q (BlockLift.Fragment.node q fun S _ => .hole S) = Q R q
    simp [BlockLift.Fragment.nodeProd_node]
  · rfl

/-- The expansion reads every production of the inlined skeleton as its fragment. -/
theorem expand_node_eq_fill {R : V} (e : ι.graph.Production R)
    (ch : ∀ S, Fin (ι.graph.mult R e S) → ι.graph.Derivation S) :
    ι.expand (.node e ch) = (productionFragment G ι.blocks e.1).fill fun S s =>
      ι.expand (ch S (productionFragmentHoleEquiv G ι.blocks e.1 S s)) := by
  obtain ⟨q | β, he⟩ := e
  · exact congrArg (Skeleton.Derivation.node (G := G) q) (funext fun S => funext fun i =>
      congrArg (fun j => ι.expand (ch S j))
        ((Fragment.productionHoleEquiv q S).symm_apply_apply i).symm)
  · rfl

/-- **The expansion of the inlined skeleton is the expansion of the system**: a derivation of the
inlined skeleton, read in the fragment skeleton of the inlined system and expanded there, is its
expansion read in the countable skeleton. -/
theorem fragmentExpand_graphSystemIso {R : V} (w : ι.graph.Derivation R) :
    (fragmentExpand (ι.inlineSystem) (R := ⟨R, Set.mem_univ R⟩)
        ((ι.graphSystemIso).mapDerivation (w.toCountable)) :
        (G.toCountableSkeleton).Derivation R) =
      (ι.expand w).toCountable := by
  induction w with
  | @node R e ch ih =>
    rw [expand_node_eq_fill, Fragment.fill_toCountable,
      Derivation.toCountable_node,
      SkeletonRuleIso.mapDerivation_node]
    refine (fragmentExpand_node _ _ _).trans ?_
    refine congrArg (CountableSkeleton.Fragment.fill _) (funext fun t => ?_)
    refine Eq.trans ?_ (ih _ _)
    refine congrArg (fragmentExpand (ι.inlineSystem)) ?_
    refine (congrFun ((ι.graphSystemIso).piCongrLeft_apply_ruleEquiv e _
      (((productionFragment G ι.blocks e.1).toCountable).holeRule t)) _).trans ?_
    congr 3
    change (productionFragmentHoleEquiv G ι.blocks e.1 _)
      (((productionFragment G ι.blocks e.1).holeIndexEquiv _).symm
        (((productionFragment G ι.blocks e.1).toCountable).holeIndex t)) = _
    exact congrArg _ (Fragment.holeIndexEquiv_symm_holeIndex _ t)

/-- **The expansion of the inlined skeleton is a bijection** (`InlineSite.expand_bijective`), read
from the countable side: the passage to the countable skeleton, the
isomorphism with the inlined system, the expansion of a tiling system (one step of inlining on the
one-node system keeps tiling) and the passage back. -/
example {R : V} : Function.Bijective (ι.expand (R := R)) := by
  have key : ι.expand (R := R) = (G.toCountableDerivation R).symm ∘
      fragmentExpand (ι.inlineSystem) (R := ⟨R, Set.mem_univ R⟩) ∘
      (ι.graphSystemIso).mapDerivation (R := R) ∘
      ι.graph.toCountableDerivation R := by
    funext w
    exact ((G.toCountableDerivation R).eq_symm_apply).2
      (ι.fragmentExpand_graphSystemIso w).symm
  rw [key]
  exact (Equiv.bijective _).comp ((isTiling_oneNode.inlineAt _ _ ⟨R, Set.mem_univ R⟩).comp
    (((ι.graphSystemIso).mapDerivation_bijective R).comp (Equiv.bijective _)))

/-- **The likelihood is carried** (`InlineSite.prob_expand`), read from the countable side at
nonnegative rows: the mass of the expansion is the mass under the carried
rows of the system, which are the carried rows of the inlining. -/
example {Q : G.ProdFun} (hQ : ∀ R p, 0 ≤ Q R p) {R : V}
    (w : ι.graph.Derivation R) : (ι.expand w).prob Q = w.prob (ι.carriedRows Q) := by
  have hc : ∀ R e, 0 ≤ ι.carriedRows Q R e := by
    rintro R ⟨q | β, _⟩
    · exact hQ R q
    · exact Fragment.nodeProd_nonneg hQ β.1
  refine (ENNReal.ofReal_eq_ofReal_iff (Derivation.prob_nonneg hQ _)
    (Derivation.prob_nonneg hc _)).1 ?_
  rw [← derivMass_toCountable hQ, ← ι.fragmentExpand_graphSystemIso w]
  refine (derivMass_fragmentExpand _ (ι.inlineSystem) _).trans ?_
  exact ((ι.graphSystemIso).derivMass_mapDerivation
      (fun R e => ι.fragmentRows_graphSystemIso hQ R e) _).trans
    (derivMass_toCountable hc w)

end InlineSite

end Skeleton

end PricedGrammars

end
