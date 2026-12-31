/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.FamilyContractInvariance
public import PricedGrammars.Pricing.FamilyBaseReadout
public import PricedGrammars.StructureChange.CoarsestMerge
public import PricedGrammars.StructureChange.Merge
import PricedGrammars.Classical.Order.FiniteHeightFixedPoint
import PricedGrammars.Classical.Order.SetoidCard
import PricedGrammars.StructureChange.BisimulationMergeComponents
import PricedGrammars.StructureChange.BisimulationMergePricing
import PricedGrammars.StructureChange.BisimulationMergeTransport
import PricedGrammars.StructureChange.CoarsestMergeFactoring
import PricedGrammars.StructureChange.StructureChangeAdmissibility

/-!
# The coarsest merge is the universal merge

The coarsest merge of a grammar identifies two rules exactly when the classical minimisation by
partition refinement does: the start stays alone, and related rules are twins (their productions
pair one for one with equal surcharges and equal class profiles). This file proves that it is
the universal merge of skeletons.

## Main results

* `Skeleton.le_coarsestMerge_of_twins`, `Skeleton.le_coarsestMergeInComponents_of_twins`
  — the coarsest merge and its component-respecting variant are the greatest equivalences with
  their defining properties (the start a class alone, related rules twins, and in one component for
  the variant).
* `Skeleton.splitRound_card_eq_coarsestMerge`,
  `Skeleton.twinSplitInComponentsHom_iterate_card` — the rounds of splitting from the
  one-class partition reach them after as many rounds as there are rules.
* `Skeleton.SkeletonMerge.exists_factor_twinQuotient` — the merge onto `G/E` factors
  through every merge whose kernel lies below the post-fixed equivalence `E`, and on productions
  the composite agrees with the class merge up to an automorphism of `G/E` fixing every rule.
* `Skeleton.SkeletonMerge.coarsestMerge_factor`,
  `Skeleton.SkeletonMerge.coarsestMergeInComponents_factor` — the coarsest merge factors
  through every merge; the component-respecting one through every merge fusing no components.
* `Skeleton.SkeletonMerge.card_coarsestMerge_le`,
  `Skeleton.SkeletonMerge.card_coarsestMergeInComponents_le` — fewest rules, and a merge
  with as many rules is the merged grammar up to renaming.
* `Skeleton.coarsestMerge_admissible`, `Skeleton.SkeletonMerge.pricing_theory`,
  `Skeleton.coarsestMergeInComponents_fusesNoComponents_charge` — the merged grammars are
  admissible, the pricing is carried across every merge of skeletons (both class merges among
  them), and the component-respecting class merge fuses no components, so the charge of every
  family satisfying the contract and its base readout pull back.

## Modeling decisions

* A merge is a `SkeletonMerge`; the admissibility and pricing transfers are read through
  `SkeletonMerge.toProgramMerge`, which is a bisimulation.
* The automorphism comparing the composite with the class merge depends on the fine rule: two
  rules of one fiber may be sent through different production bijections.

## Scope

The hypotheses are those of each signature. The extremality, splitting-round, factoring and
rule-count results take no hypothesis on the grammar (the component-respecting factoring and count
ask that the merge fuse no components). `coarsestMerge_admissible` assumes the fine grammar
admissible at some charge. `SkeletonMerge.pricing_theory` assumes a positive charge and a share
vector of the coarse grammar; it does not assume admissibility.
`coarsestMergeInComponents_fusesNoComponents_charge` assumes the fine grammar productive.

## Tags

bisimulation, coarsest merge, minimisation, universal property, partition refinement
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

open GrammarCoarsening

namespace Skeleton

/-! ### Existence -/

/-- **Every twin equivalence fixing the start lies below the coarsest merge**: every equivalence in
which the start is a class alone and related rules are twins lies below the coarsest merge. -/
theorem le_coarsestMerge_of_twins {V : Type*} [Fintype V] (G : Skeleton V) (s : V)
    (E : Setoid V) (hs : ∀ R : V, E R s → R = s) (ht : ∀ R R' : V, E R R' → G.Twins E R R') :
    E ≤ G.coarsestMerge s :=
  G.le_coarsestMerge s ((G.le_twinSplit_iff s E).2 ⟨hs, ht⟩)

/-- **The component-respecting coarsest merge is the greatest such equivalence**: every
equivalence in which the start is a class alone and related rules are twins in one component of the
dependency graph lies below the component-respecting coarsest merge. -/
theorem le_coarsestMergeInComponents_of_twins {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (s : V) (E : Setoid V) (hs : ∀ R : V, E R s → R = s)
    (ht : ∀ R R' : V, E R R' → G.Twins E R R' ∧ R' ∈ Condensation.component G R) :
    E ≤ G.coarsestMergeInComponents s :=
  G.le_coarsestMergeInComponents s ((G.le_twinSplitInComponents_iff s E).2
    ⟨(G.le_twinSplit_iff s E).2 ⟨hs, fun R R' h => (ht R R' h).1⟩, fun R R' h => (ht R R' h).2⟩)

/-- **The rounds of splitting reach the coarsest merge** after as many rounds as there are
rules. -/
theorem splitRound_card_eq_coarsestMerge {V : Type*} [Fintype V] (G : Skeleton V) (s : V) :
    G.splitRound s (Fintype.card V) = G.coarsestMerge s :=
  OrderHom.iterate_top_eq_gfp_of_krullDim_le _ (Setoid.krullDim_le.trans
    (by rw [Nat.card_eq_fintype_card]; exact_mod_cast Nat.sub_le _ 1))

/-- **The component-respecting rounds of splitting reach the component-respecting coarsest
merge** after as many rounds as there are rules. -/
theorem twinSplitInComponentsHom_iterate_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (s : V) :
    (G.twinSplitInComponentsHom s)^[Fintype.card V] ⊤ = G.coarsestMergeInComponents s :=
  OrderHom.iterate_top_eq_gfp_of_krullDim_le _ (Setoid.krullDim_le.trans
    (by rw [Nat.card_eq_fintype_card]; exact_mod_cast Nat.sub_le _ 1))

/-! ### The class merge factors through every merge -/

namespace SkeletonMerge

variable {V : Type*} [Fintype V] {G : Skeleton V} {s : V}
variable {U : Type*} [Fintype U] {H : Skeleton U} {s' : U}

/-- **Factoring a class merge.** For a post-fixed equivalence `E` containing the kernel of a
merge `μ`, some merge `ν` onto the merged grammar `G/E` satisfies `ν ∘ μ = ψ_E` on rules, with `ψ_E`
the class merge of `G` onto `G/E`, and at every fine rule the composite agrees with `ψ_E` on
productions up to an automorphism of `G/E` fixing every rule. -/
theorem exists_factor_twinQuotient {E : Setoid V} [Fintype (Quotient E)]
    (hE : E ≤ G.twinSplit s E) (μ : G.SkeletonMerge H s s')
    (hker : ∀ R R' : V, μ.vmap R = μ.vmap R' → E R R') :
    ∃ ν : H.SkeletonMerge (G.twinQuotient E) s' (Quotient.mk E s),
      (∀ R : V, ν.vmap (μ.vmap R) = Quotient.mk E R) ∧
      ∀ R : V, ∃ e : (G.twinQuotient E).SkeletonIso (G.twinQuotient E) (Quotient.mk E s)
          (Quotient.mk E s),
        (∀ c, e.ruleEquiv c = c) ∧
        ∀ p : G.Production R,
          (Coarsening.comp μ.toCoarsening ν.toCoarsening).imgProd ⟨R, p⟩ =
            ⟨e.ruleEquiv (Quotient.mk E R),
              e.productionEquiv _ ((G.twinQuotientMerge s hE).emap R p)⟩ := by
  set ψ := G.twinQuotientMerge s hE
  have hk : ∀ R R' : V, μ.vmap R = μ.vmap R' → ψ.vmap R = ψ.vmap R' :=
    fun R R' h => Quotient.sound (hker R R' h)
  refine ⟨μ.factor ψ hk, μ.factor_vmap ψ hk, fun R => ?_⟩
  exact Coarsening.exists_skeletonIso_imgProd
    (Coarsening.comp μ.toCoarsening (μ.factor ψ hk).toCoarsening) ψ.toCoarsening
    (fun R => ((μ.factor ψ hk).emap_bijective (μ.vmap R)).comp (μ.emap_bijective R))
    ψ.emap_bijective (μ.factor_vmap ψ hk)
    (fun R p => ((μ.factor ψ hk).cost_eq _ _).trans (μ.cost_eq R p)) ψ.cost_eq _ R

/-- **The coarsest merge factors through every merge**: the kernel of a merge lies in the coarsest
merge `E*`, and the class merge `ψ_{E*}` onto `G/E*` factors through it, on rules exactly and on
productions up to an automorphism of `G/E*` fixing every rule. -/
theorem coarsestMerge_factor [Fintype (Quotient (G.coarsestMerge s))]
    (μ : G.SkeletonMerge H s s') :
    (∀ R R' : V, μ.vmap R = μ.vmap R' → G.coarsestMerge s R R') ∧
    ∃ ν : H.SkeletonMerge (G.twinQuotient (G.coarsestMerge s)) s'
        (Quotient.mk (G.coarsestMerge s) s),
      (∀ R : V, ν.vmap (μ.vmap R) = Quotient.mk (G.coarsestMerge s) R) ∧
      ∀ R : V, ∃ e : (G.twinQuotient (G.coarsestMerge s)).SkeletonIso
          (G.twinQuotient (G.coarsestMerge s)) (Quotient.mk (G.coarsestMerge s) s)
          (Quotient.mk (G.coarsestMerge s) s),
        (∀ c, e.ruleEquiv c = c) ∧
        ∀ p : G.Production R,
          (Coarsening.comp μ.toCoarsening ν.toCoarsening).imgProd ⟨R, p⟩ =
            ⟨e.ruleEquiv (Quotient.mk (G.coarsestMerge s) R),
              e.productionEquiv _
                ((G.twinQuotientMerge s (G.coarsestMerge_le_twinSplit s)).emap R p)⟩ := by
  have hker : ∀ R R' : V, μ.vmap R = μ.vmap R' → G.coarsestMerge s R R' :=
    fun R R' h => G.le_coarsestMerge s μ.ker_le_twinSplit (Setoid.ker_def.2 h)
  exact ⟨hker, exists_factor_twinQuotient (G.coarsestMerge_le_twinSplit s) μ hker⟩

/-- The kernel of a merge fusing no components lies inside the components of the dependency graph.
-/
theorem mem_component_of_vmap_eq [DecidableEq V] [DecidableEq U] (μ : G.SkeletonMerge H s s')
    (hμ : μ.FusesNoComponents) {R R' : V} (h : μ.vmap R = μ.vmap R') :
    R' ∈ Condensation.component G R :=
  (hμ R R').2 (h ▸ Condensation.mem_component_self H (μ.vmap R'))

/-- **The component-respecting coarsest merge factors through every merge fusing no components**:
the kernel of such a merge lies in that equivalence `E*_c`, and the class merge `ψ_{E*_c}` onto
`G/E*_c` factors through it, on rules exactly and on productions up to an automorphism of `G/E*_c`
fixing every rule. -/
theorem coarsestMergeInComponents_factor [DecidableEq V] [DecidableEq U]
    [Fintype (Quotient (G.coarsestMergeInComponents s))] (μ : G.SkeletonMerge H s s')
    (hμ : μ.FusesNoComponents) :
    (∀ R R' : V, μ.vmap R = μ.vmap R' → G.coarsestMergeInComponents s R R') ∧
    ∃ ν : H.SkeletonMerge (G.twinQuotient (G.coarsestMergeInComponents s)) s'
        (Quotient.mk (G.coarsestMergeInComponents s) s),
      (∀ R : V, ν.vmap (μ.vmap R) = Quotient.mk (G.coarsestMergeInComponents s) R) ∧
      ∀ R : V, ∃ e : (G.twinQuotient (G.coarsestMergeInComponents s)).SkeletonIso
          (G.twinQuotient (G.coarsestMergeInComponents s))
          (Quotient.mk (G.coarsestMergeInComponents s) s)
          (Quotient.mk (G.coarsestMergeInComponents s) s),
        (∀ c, e.ruleEquiv c = c) ∧
        ∀ p : G.Production R,
          (Coarsening.comp μ.toCoarsening ν.toCoarsening).imgProd ⟨R, p⟩ =
            ⟨e.ruleEquiv (Quotient.mk (G.coarsestMergeInComponents s) R),
              e.productionEquiv _ ((G.twinQuotientMerge s
                (G.coarsestMergeInComponents_le_twinSplit s)).emap R p)⟩ := by
  have hker : ∀ R R' : V, μ.vmap R = μ.vmap R' → G.coarsestMergeInComponents s R R' :=
    fun R R' h => G.le_coarsestMergeInComponents s
      ((G.le_twinSplitInComponents_iff s _).2
        ⟨μ.ker_le_twinSplit, fun _ _ h' => μ.mem_component_of_vmap_eq hμ (Setoid.ker_def.1 h')⟩)
      (Setoid.ker_def.2 h)
  exact ⟨hker, exists_factor_twinQuotient (G.coarsestMergeInComponents_le_twinSplit s) μ hker⟩

/-! ### Fewest rules, and uniqueness -/

/-- A grammar with a merge `ν` onto a grammar `K` has at least as many rules as `K`, and with as
many it is `K` up to renaming. -/
theorem card_le_of_skeletonMerge {W : Type*} [Fintype W] {K : Skeleton W} {t : W}
    (ν : H.SkeletonMerge K s' t) :
    Fintype.card W ≤ Fintype.card U ∧
      (Fintype.card U = Fintype.card W → Nonempty (H.SkeletonIso K s' t)) :=
  ⟨Fintype.card_le_of_surjective ν.vmap ν.vmap_surjective, fun h =>
    ⟨ν.toSkeletonIso ((Fintype.bijective_iff_surjective_and_card ν.vmap).2
      ⟨ν.vmap_surjective, h⟩)⟩⟩

/-- **No merge has fewer rules than `G/E*`**, and one with as many is `G/E*` up to renaming. Here
`G/E*` is the merged grammar of the coarsest merge `E*` of `G`. -/
theorem card_coarsestMerge_le [Fintype (Quotient (G.coarsestMerge s))]
    (μ : G.SkeletonMerge H s s') :
    Fintype.card (Quotient (G.coarsestMerge s)) ≤ Fintype.card U ∧
    (Fintype.card U = Fintype.card (Quotient (G.coarsestMerge s)) →
      Nonempty (H.SkeletonIso (G.twinQuotient (G.coarsestMerge s)) s'
        (Quotient.mk (G.coarsestMerge s) s))) := by
  obtain ⟨ν, -⟩ := (coarsestMerge_factor μ).2
  exact card_le_of_skeletonMerge ν

/-- **No merge fusing no components has fewer rules than `G/E*_c`**, and one with as many is
`G/E*_c` up to renaming. Here `G/E*_c` is the merged grammar of the component-respecting coarsest
merge `E*_c` of `G`. -/
theorem card_coarsestMergeInComponents_le [DecidableEq V] [DecidableEq U]
    [Fintype (Quotient (G.coarsestMergeInComponents s))] (μ : G.SkeletonMerge H s s')
    (hμ : μ.FusesNoComponents) :
    Fintype.card (Quotient (G.coarsestMergeInComponents s)) ≤ Fintype.card U ∧
    (Fintype.card U = Fintype.card (Quotient (G.coarsestMergeInComponents s)) →
      Nonempty (H.SkeletonIso (G.twinQuotient (G.coarsestMergeInComponents s)) s'
        (Quotient.mk (G.coarsestMergeInComponents s) s))) := by
  obtain ⟨ν, -⟩ := (coarsestMergeInComponents_factor μ hμ).2
  exact card_le_of_skeletonMerge ν

end SkeletonMerge

/-! ### Admissibility and pricing across the class merges -/

section Transfer

universe u

/-- **The merged grammars are admissible.** When `G` is admissible at some charge, the merged
grammars `G/E*` and `G/E*_c` of the coarsest merge `E*` and of the component-respecting one `E*_c`
are preconditioned at the class of the start and productive, and are admissible there at the charge
of every family holding the ticket on every type of rules. -/
theorem coarsestMerge_admissible {V : Type u} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V) [Fintype (Quotient (G.coarsestMerge s))] [DecidableEq (Quotient (G.coarsestMerge s))]
    [Fintype (Quotient (G.coarsestMergeInComponents s))]
    [DecidableEq (Quotient (G.coarsestMergeInComponents s))]
    {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ) :
    (((G.twinQuotient (G.coarsestMerge s)).IsPreconditioned
          (Quotient.mk (G.coarsestMerge s) s) ∧
        (G.twinQuotient (G.coarsestMerge s)).Productive) ∧
      ∀ 𝓕 : UniformCostFamily.{u}, 𝓕.HasSkeletonTickets →
        (G.twinQuotient (G.coarsestMerge s)).IsAdmissibleGrammar
          (Quotient.mk (G.coarsestMerge s) s)
          ((𝓕.family (Quotient (G.coarsestMerge s))).charge
            (G.twinQuotient (G.coarsestMerge s)))) ∧
    (((G.twinQuotient (G.coarsestMergeInComponents s)).IsPreconditioned
          (Quotient.mk (G.coarsestMergeInComponents s) s) ∧
        (G.twinQuotient (G.coarsestMergeInComponents s)).Productive) ∧
      ∀ 𝓕 : UniformCostFamily.{u}, 𝓕.HasSkeletonTickets →
        (G.twinQuotient (G.coarsestMergeInComponents s)).IsAdmissibleGrammar
          (Quotient.mk (G.coarsestMergeInComponents s) s)
          ((𝓕.family (Quotient (G.coarsestMergeInComponents s))).charge
            (G.twinQuotient (G.coarsestMergeInComponents s)))) :=
  ⟨Merge.admissible_of_bisimulation
      (G.twinQuotientMerge s (G.coarsestMerge_le_twinSplit s)).toProgramMerge
      (G.twinQuotientMerge s (G.coarsestMerge_le_twinSplit s)).toProgramMerge_isBisimulation hadm,
    Merge.admissible_of_bisimulation
      (G.twinQuotientMerge s (G.coarsestMergeInComponents_le_twinSplit s)).toProgramMerge
      (G.twinQuotientMerge s
        (G.coarsestMergeInComponents_le_twinSplit s)).toProgramMerge_isBisimulation hadm⟩

/-- **The pricing is carried across a merge of skeletons**: for every positive charge and every
share vector of the coarse grammar, a nonnegative fixed point of the coarse grammar pulls back to
one of the fine grammar at the pulled-back charge and shares; any two such fixed points are related
by the rule map, and so are the production charges at the fixed points and the pricing outputs; the
mean matrix lumps; every component of the fine grammar over a component of the coarse one has a
component radius at most the coarse one, and some such component attains it; the tree map is a
bijection at every rule and keeps node counts. -/
theorem SkeletonMerge.pricing_theory {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U]
    [DecidableEq U] {G : Skeleton V} {s : V} {H : Skeleton U} {s' : U}
    (μ : G.SkeletonMerge H s s') {γ' m' : H.ProdFun}
    (hγ' : H.IsPositiveCharge γ') (hm' : H.IsShareVector m') :
    (∀ Γ' : U → ℝ, H.IsNonnegFixedPoint γ' m' Γ' →
      G.IsNonnegFixedPoint (μ.toCoarsening.pullProdFun γ') (μ.toCoarsening.pullProdFun m')
        (Γ' ∘ μ.vmap)) ∧
    (∀ (Γ : V → ℝ) (Γ' : U → ℝ),
      G.IsNonnegFixedPoint (μ.toCoarsening.pullProdFun γ')
          (μ.toCoarsening.pullProdFun m') Γ →
      H.IsNonnegFixedPoint γ' m' Γ' →
        Γ = Γ' ∘ μ.vmap ∧
        (∀ R p, G.prodChargeFun (μ.toCoarsening.pullProdFun γ') Γ R p =
          H.prodChargeFun γ' Γ' (μ.vmap R) (μ.emap R p)) ∧
        (∀ R p, G.pricingOutput (μ.toCoarsening.pullProdFun γ')
            (μ.toCoarsening.pullProdFun m') Γ R p =
          H.pricingOutput γ' m' Γ' (μ.vmap R) (μ.emap R p)) ∧
        Merge.IsLumpingOf μ.vmap
          (G.meanMat (μ.toCoarsening.pullProdFun γ') (μ.toCoarsening.pullProdFun m') Γ)
          (H.meanMat γ' m' Γ') ∧
        ∀ A : U,
          (∀ R, μ.vmap R ∈ Condensation.component H A →
            Matrix.componentRadius
                (G.meanMat (μ.toCoarsening.pullProdFun γ') (μ.toCoarsening.pullProdFun m') Γ)
                (Condensation.component G R) ≤
              Matrix.componentRadius (H.meanMat γ' m' Γ') (Condensation.component H A)) ∧
          ∃ R, μ.vmap R ∈ Condensation.component H A ∧
            Matrix.componentRadius
                (G.meanMat (μ.toCoarsening.pullProdFun γ') (μ.toCoarsening.pullProdFun m') Γ)
                (Condensation.component G R) =
              Matrix.componentRadius (H.meanMat γ' m' Γ') (Condensation.component H A)) ∧
    (∀ R : V, Function.Bijective (μ.toCoarsening.forget R)) ∧
    ∀ (R : V) (τ : G.Derivation R),
      DerivationLaw.nodeCount (μ.toCoarsening.forget R τ) = DerivationLaw.nodeCount τ :=
  ⟨fun _ hΓ' => μ.toProgramMerge.isNonnegFixedPoint_comp_vmap
      μ.toProgramMerge_isBisimulation hΓ',
    fun _ _ hΓ hΓ' =>
      ⟨μ.toProgramMerge.eq_comp_vmap_of_isNonnegFixedPoint μ.toProgramMerge_isBisimulation
          hγ' hm' hΓ hΓ',
        μ.toProgramMerge.prodChargeFun_pullProdFun_eq μ.toProgramMerge_isBisimulation hγ' hm'
          hΓ hΓ',
        μ.toProgramMerge.pricingOutput_pullProdFun_eq μ.toProgramMerge_isBisimulation hγ' hm' hΓ
          hΓ',
        μ.toProgramMerge.isLumpingOf_meanMat_of_isNonnegFixedPoint
          μ.toProgramMerge_isBisimulation hγ' hm' hΓ hΓ',
        μ.toProgramMerge.componentRadius_meanMat_of_isNonnegFixedPoint
          μ.toProgramMerge_isBisimulation hγ' hm' hΓ hΓ'⟩,
    μ.toProgramMerge.forget_bijective μ.toProgramMerge_isBisimulation,
    fun _ τ => μ.toProgramMerge.nodeCount_forget τ⟩

/-- **The component-respecting class merge fuses no components**, and on a productive grammar the
charge of every family satisfying the contract pulls back along it, and so do the solved charges of
its base readout. -/
theorem coarsestMergeInComponents_fusesNoComponents_charge {V : Type u} [Fintype V]
    [DecidableEq V] (G : Skeleton V) (s : V)
    [Fintype (Quotient (G.coarsestMergeInComponents s))]
    [DecidableEq (Quotient (G.coarsestMergeInComponents s))]
    (hprod : G.Productive) :
    (G.twinQuotientMerge s (G.coarsestMergeInComponents_le_twinSplit s)).FusesNoComponents ∧
    ∀ 𝓕 : UniformCostFamily.{u}, 𝓕.SatisfiesContract →
      (𝓕.family V).charge G =
          GrammarCoarsening.Coarsening.pullProdFun
            (G.twinQuotientMerge s (G.coarsestMergeInComponents_le_twinSplit s)).toCoarsening
            ((𝓕.family (Quotient (G.coarsestMergeInComponents s))).charge
              (G.twinQuotient (G.coarsestMergeInComponents s))) ∧
        ((PricingReadout.familyReadout (𝓕.family V) G).solvedCharge =
            (PricingReadout.familyReadout (𝓕.family (Quotient (G.coarsestMergeInComponents s)))
                (G.twinQuotient (G.coarsestMergeInComponents s))).solvedCharge ∘
              Quotient.mk (G.coarsestMergeInComponents s)) := by
  set ψ := G.twinQuotientMerge s (G.coarsestMergeInComponents_le_twinSplit s)
  have hfuse : ψ.FusesNoComponents :=
    ψ.fusesNoComponents_of_ker_le fun _ _ h =>
      G.coarsestMergeInComponents_le_componentSetoid s (Quotient.exact h)
  exact ⟨hfuse, fun 𝓕 h𝓕 =>
    ⟨ψ.toProgramMerge.charge_eq_pullProdFun hprod ψ.toProgramMerge_isBisimulation
        (fun R S => (hfuse R S).2) ψ.cost_eq 𝓕 h𝓕,
      ψ.toProgramMerge.familyReadout_solvedCharge_eq hprod ψ.toProgramMerge_isBisimulation
        (fun R S => (hfuse R S).2) ψ.cost_eq 𝓕 h𝓕⟩⟩

end Transfer

end Skeleton

end PricedGrammars
