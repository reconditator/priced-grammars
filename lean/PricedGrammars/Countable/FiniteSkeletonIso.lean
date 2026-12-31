/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.FiniteSkeleton
public import PricedGrammars.Countable.FlatLaw
public import PricedGrammars.Countable.SkeletonRuleIso
public import PricedGrammars.Skeleton.GrammarIso
import PricedGrammars.StructureChange.MaskOrphanRecord

/-!
# A finite skeleton as a countable skeleton: isomorphisms and equal shares

An isomorphism of finite skeletons with starts (`Skeleton.SkeletonIso`) is an isomorphism of
their countable skeletons with the same bijections of rules and
productions. Charges and shares carried production by production by the finite isomorphism are
carried by the countable one after the embedding's maps on the data; the equal shares of a finite
skeleton are the equal shares of its countable skeleton.

## Main definitions

* `Skeleton.SkeletonIso.toCountableRuleIso` — an isomorphism of finite skeletons with starts as an
  isomorphism of their countable skeletons.

## Main results

* `Skeleton.SkeletonIso.toCountableCharge_toCountableRuleIso`,
  `Skeleton.SkeletonIso.toCountableShares_toCountableRuleIso` — a real charge and real shares
  carried production by production by a finite isomorphism are carried, read through the
  embedding, by the countable isomorphism; the shares read the production counts, which the
  isomorphism keeps (`MaskOrphanRecord.n_skeletonIso`).
* `Skeleton.equalShares_toCountableSkeleton` — the equal shares `1/n_R` of the countable
  skeleton of a skeleton are the countable shares of the finite equal shares.

## Modeling decisions

* **Carried, not formed.** The transport lemmas take the second charge or share function as an
  argument with the hypothesis that it corresponds production by production, the form the
  countable transfer lemmas (`CountableSkeleton.SkeletonRuleIso.derivMass_mapDerivation`,
  `CountableSkeleton.SkeletonRuleIso.chargedLfp_ruleEquiv`) read.
* **The start and the surcharge field are dropped**: a countable skeleton has neither; the step
  charge `1 + cost` of a finite skeleton is carried as any other charge.

## Scope

* The finite and the countable theorems about isomorphic skeletons keep their own proofs; the
  finite pricing of isomorphic skeletons is not re-derived here from the countable one (the
  countable reading assumes a productive skeleton, a positive charge and unnormalised shares,
  which the finite theorem does not ask).

## Tags

countable skeleton, finite skeleton, isomorphism, transport, equal shares
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace Skeleton

namespace SkeletonIso

variable {V : Type*} [Fintype V] {V' : Type*} [Fintype V'] {G : Skeleton V} {G' : Skeleton V'}
  {s : V} {s' : V'} (e : G.SkeletonIso G' s s')

/-- **An isomorphism of finite skeletons with starts as an isomorphism of countable skeletons**:
the same bijections of rules and productions, the references matched in their order. -/
def toCountableRuleIso :
    CountableSkeleton.SkeletonRuleIso (G.toCountableSkeleton)
      (G'.toCountableSkeleton) :=
  .ofMultEq e.ruleEquiv e.productionEquiv e.mult_eq

/-- The rule bijection of the countable isomorphism is the rule bijection. -/
@[simp]
theorem toCountableRuleIso_ruleEquiv :
    (e.toCountableRuleIso).ruleEquiv = e.ruleEquiv :=
  rfl

/-- The production bijections of the countable isomorphism are the production bijections. -/
@[simp]
theorem toCountableRuleIso_productionEquiv (R : V) :
    (e.toCountableRuleIso).productionEquiv R = e.productionEquiv R :=
  rfl

/-- **A carried charge stays carried**: a real charge `γ'` of `G'` reading `γ` along the
isomorphism, read through the embedding, reads `γ` along the countable isomorphism. -/
theorem toCountableCharge_toCountableRuleIso {γ : G.ProdFun} {γ' : G'.ProdFun}
    (hγ : ∀ R p, γ' (e.ruleEquiv R) (e.productionEquiv R p) = γ R p) (R : V)
    (p : G.Production R) :
    G'.toCountableCharge γ' ((e.toCountableRuleIso).ruleEquiv R)
        ((e.toCountableRuleIso).productionEquiv R p) = G.toCountableCharge γ R p :=
  congrArg Real.toNNReal (hγ R p)

/-- **Carried shares stay carried**: real shares `m'` of `G'` reading `m` along the isomorphism,
read through the embedding as `m' / n`, read `m / n` along the countable isomorphism. -/
theorem toCountableShares_toCountableRuleIso {m : G.ProdFun} {m' : G'.ProdFun}
    (hm : ∀ R p, m' (e.ruleEquiv R) (e.productionEquiv R p) = m R p) (R : V)
    (p : G.Production R) :
    G'.toCountableShares m' ((e.toCountableRuleIso).ruleEquiv R)
        ((e.toCountableRuleIso).productionEquiv R p) = G.toCountableShares m R p := by
  change ENNReal.ofReal (m' (e.ruleEquiv R) (e.productionEquiv R p)) / G'.n (e.ruleEquiv R) =
    ENNReal.ofReal (m R p) / G.n R
  rw [hm, MaskOrphanRecord.n_skeletonIso e R]

end SkeletonIso

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **Equal shares agree**: the equal shares `1/n_R` of the countable
skeleton are the countable shares `1/n_R` of the finite equal shares `m ≡ 1`. -/
theorem equalShares_toCountableSkeleton :
    (G.toCountableSkeleton).equalShares = G.toCountableShares G.equalShares := by
  funext R p
  rw [toCountableShares_apply, CountableSkeleton.equalShares]
  change _ = ENNReal.ofReal 1 / (Fintype.card (G.Production R) : ℝ≥0∞)
  rw [ENNReal.ofReal_one, one_div]

end Skeleton

end PricedGrammars

end
