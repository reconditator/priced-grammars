/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.FamilyContractInvariance
public import PricedGrammars.StructureChange.CoarsestMerge
public import PricedGrammars.StructureChange.Merge
import PricedGrammars.StructureChange.BisimulationMergeComponents
import PricedGrammars.StructureChange.BisimulationMergeTransport
import PricedGrammars.StructureChange.ProductionProfileCount

/-!
# Merges of skeletons: kernels and factoring

A merge of skeletons sends rules onto rules and, at every rule, its productions bijectively onto
the productions of the image, keeping every production's surcharge and matching references rule
by rule. This file proves the structural facts that make the coarsest merge the universal merge.

## Main definitions

* `Skeleton.SkeletonMerge.toProgramMerge` — a merge of skeletons as a merge of programs
  (the productions are onto because the rule map is onto and the production maps are
  bijective).
* `Skeleton.SkeletonMerge.factor` — for two merges `μ` and `ψ` out of one grammar such that
  rules identified by `μ` are identified by `ψ`, the merge `ν` with `ν ∘ μ = ψ` on rules.
* `Skeleton.SkeletonMerge.toSkeletonIso` — a merge with a bijective rule map as an
  isomorphism of skeletons.

## Main results

* `Skeleton.SkeletonMerge.twins_ker` and `ker_le_twinSplit` — rules with the same image are
  twins under the kernel of the rule map, and the kernel is a post-fixed point of the splitting.
* `Skeleton.SkeletonMerge.factor_vmap` — the factoring satisfies `ν ∘ μ = ψ` on rules.
* `GrammarCoarsening.Coarsening.exists_skeletonIso_imgProd` — two coarsenings with the same rule
  map, bijective production maps and kept surcharges differ, at each fine rule, by an
  automorphism of the target fixing every rule.
* `Skeleton.SkeletonMerge.fusesNoComponents_of_ker_le` — a merge whose kernel lies inside
  the components of the dependency graph fuses no components.

## Modeling decisions

* The kernel of a rule map is `Setoid.ker`; the class profile under it is the image production's
  multiplicity (`classProfile_ker`), read off the reference bijection.
* The factoring chooses a preimage of every rule (`Function.surjInv`); the choice matters only up
  to the kernel, which the second merge identifies.

## Scope

Structural statements on skeletons only. Nothing here reads a charge, a pricing, or a law; the
pricing and admissibility transfers apply `toProgramMerge`. Nothing here bounds the
rounds of splitting.

## Tags

bisimulation, merge, kernel, factoring
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

open GrammarCoarsening

/-! ### Two coarsenings with the same rule map -/

namespace GrammarCoarsening.Coarsening

variable {V V' : Type*} [Fintype V] [Fintype V'] {G : Skeleton V} {G' : Skeleton V'}

/-- **Two coarsenings with the same rule map differ by an automorphism fixing every rule.** If
both have bijective production maps and keep every surcharge, then at every fine rule `R` some
isomorphism of the target onto itself, the identity on rules, carries the image under `c` of every
production of `R` to its image under `c₁`. -/
theorem exists_skeletonIso_imgProd {W : Type*} [Fintype W] {K : Skeleton W}
    (c₁ c : Coarsening G K) (hc₁ : ∀ R, Function.Bijective (c₁.emap R))
    (hc : ∀ R, Function.Bijective (c.emap R)) (hv : ∀ R, c₁.vmap R = c.vmap R)
    (hcost₁ : ∀ R p, K.cost (c₁.vmap R) (c₁.emap R p) = G.cost R p)
    (hcost : ∀ R p, K.cost (c.vmap R) (c.emap R p) = G.cost R p) (t : W) (R : V) :
    ∃ e : K.SkeletonIso K t t, (∀ x, e.ruleEquiv x = x) ∧
      ∀ p : G.Production R, c₁.imgProd ⟨R, p⟩ = ⟨e.ruleEquiv (c.vmap R), e.productionEquiv _ (c.emap
          R p)⟩ := by
  classical
  let f : ∀ x : W, K.Production x ≃ K.Production x := fun x =>
    if h : c.vmap R = x then
      (c.productionEquivOfEq hc h).symm.trans (c₁.productionEquivOfEq hc₁ ((hv R).trans h))
    else Equiv.refl _
  have key : ∀ (x : W) (h : c.vmap R = x) (p : G.Production R),
      (⟨x, f x (c.productionEquivOfEq hc h p)⟩ : Prods K) = c₁.imgProd ⟨R, p⟩ := by
    intro x h p
    simp only [f, dif_pos h, Equiv.trans_apply, Equiv.symm_apply_apply]
    exact c₁.sigma_productionEquivOfEq hc₁ _ p
  have hmult : ∀ (p : G.Production R) (y : W), K.mult (c₁.vmap R) (c₁.emap R p) y =
      K.mult (c.vmap R) (c.emap R p) y := by
    intro p y
    rw [ProductionProfileCount.mult_emap_eq_card_fiber c₁ p y,
        ProductionProfileCount.mult_emap_eq_card_fiber c p y]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun z => by rw [hv])
  have hpos : ∀ (x : W) (h : c.vmap R = x) (q : K.Production x),
      (∀ y, K.mult x (f x q) y = K.mult x q y) ∧ K.cost x (f x q) = K.cost x q := by
    intro x h q
    obtain ⟨p, rfl⟩ := (c.productionEquivOfEq hc h).surjective q
    have h₁ := key x h p
    have h₂ := c.sigma_productionEquivOfEq hc h p
    refine ⟨fun y => ?_, ?_⟩
    · rw [congrArg (fun z : Prods K => K.mult z.1 z.2 y) h₁,
        congrArg (fun z : Prods K => K.mult z.1 z.2 y) h₂]
      exact hmult p y
    · rw [congrArg (fun z : Prods K => K.cost z.1 z.2) h₁,
        congrArg (fun z : Prods K => K.cost z.1 z.2) h₂]
      exact (hcost₁ R p).trans (hcost R p).symm
  have hneg : ∀ (x : W), ¬ c.vmap R = x → ∀ q : K.Production x, f x q = q := by
    intro x h q
    simp only [f, dif_neg h, Equiv.refl_apply]
  refine ⟨⟨Equiv.refl W, rfl, f, fun x q y => ?_, fun x q => ?_⟩, fun _ => rfl, fun p => ?_⟩
  · by_cases h : c.vmap R = x
    · exact (hpos x h q).1 y
    · change K.mult x (f x q) y = K.mult x q y
      rw [hneg x h q]
  · by_cases h : c.vmap R = x
    · exact (hpos x h q).2
    · change K.cost x (f x q) = K.cost x q
      rw [hneg x h q]
  · exact (key _ rfl p).symm

end GrammarCoarsening.Coarsening

/-! ### The merge of skeletons as a merge of programs -/

namespace Skeleton.SkeletonMerge

variable {V V' W : Type*} [Fintype V] [Fintype V'] [Fintype W]
variable {G : Skeleton V} {G' : Skeleton V'} {K : Skeleton W}
variable {s : V} {s' : V'} {t : W}

/-- **A merge of skeletons is a merge of programs**: the rule map and the production maps are
kept; the productions of every coarse rule are images because the rule map is onto and the
production maps are bijective. -/
def toProgramMerge (μ : G.SkeletonMerge G' s s') : Merge G s G' where
  toCoarsening := μ.toCoarsening
  vmap_surjective := μ.vmap_surjective
  start_fiber R h := μ.start_fiber R (h.trans μ.vmap_start)
  emap_onto A q := by
    obtain ⟨R, rfl⟩ := μ.vmap_surjective A
    obtain ⟨p, rfl⟩ := (μ.emap_bijective R).2 q
    exact ⟨R, p, rfl⟩

/-- The merge of programs of a merge of skeletons is a bisimulation. -/
theorem toProgramMerge_isBisimulation (μ : G.SkeletonMerge G' s s') :
    μ.toProgramMerge.IsBisimulation :=
  μ.emap_bijective

/-! ### The kernel of the rule map -/

/-- The class profile of a production under the kernel of the rule map, at the class of a rule `S`,
is the multiplicity of the image production at the image of `S`. -/
theorem classProfile_ker (μ : G.SkeletonMerge G' s s') (R : V) (p : G.Production R) (S : V) :
    G.classProfile (Setoid.ker μ.vmap) R p (Quotient.mk _ S) =
      G'.mult (μ.vmap R) (μ.emap R p) (μ.vmap S) := by
  classical
  rw [ProductionProfileCount.mult_emap_eq_card_fiber μ.toCoarsening p (μ.vmap S)]
  unfold classProfile
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun x => Quotient.eq)

/-- **Rules with the same image are twins** under the kernel of the rule map. -/
theorem twins_ker (μ : G.SkeletonMerge G' s s') {R R' : V} (h : μ.vmap R = μ.vmap R') :
    G.Twins (Setoid.ker μ.vmap) R R' := by
  let e₁ := μ.toCoarsening.productionEquivOfEq μ.emap_bijective h
  let e₂ := μ.toCoarsening.productionEquivOfEq μ.emap_bijective (rfl : μ.vmap R' = μ.vmap R')
  have hP : ∀ p, μ.imgProd ⟨R', e₂.symm (e₁ p)⟩ = μ.imgProd ⟨R, p⟩ := fun p => by
    rw [← μ.toCoarsening.sigma_productionEquivOfEq μ.emap_bijective h p,
      ← μ.toCoarsening.sigma_productionEquivOfEq μ.emap_bijective rfl, Equiv.apply_symm_apply]
  refine ⟨e₁.trans e₂.symm, fun p => ⟨?_, ?_⟩⟩
  · rw [← μ.cost_eq, ← μ.cost_eq]
    exact congrArg (fun x : Prods G' => G'.cost x.1 x.2) (hP p)
  · funext c
    induction c using Quotient.ind with
    | _ S =>
      rw [μ.classProfile_ker, μ.classProfile_ker]
      exact congrArg (fun x : Prods G' => G'.mult x.1 x.2 (μ.vmap S)) (hP p)

/-- **The kernel of the rule map is a post-fixed point of the splitting**: the start is alone
and related rules are twins. -/
theorem ker_le_twinSplit (μ : G.SkeletonMerge G' s s') :
    Setoid.ker μ.vmap ≤ G.twinSplit s (Setoid.ker μ.vmap) :=
  (G.le_twinSplit_iff s _).2
    ⟨fun R h => μ.start_fiber R ((Setoid.ker_def.1 h).trans μ.vmap_start),
      fun _ _ h => μ.twins_ker (Setoid.ker_def.1 h)⟩

/-! ### Factoring one merge through another -/

section Factor

variable (μ : G.SkeletonMerge G' s s') (ψ : G.SkeletonMerge K s t)
  (hker : ∀ R R' : V, μ.vmap R = μ.vmap R' → ψ.vmap R = ψ.vmap R')

/-- The chosen preimage of a rule of the target of a merge `μ`. -/
noncomputable def preimageRule (A : V') : V := Function.surjInv μ.vmap_surjective A

/-- The chosen preimage lies over the rule. -/
theorem vmap_preimageRule (A : V') : μ.vmap (μ.preimageRule A) = A :=
  Function.surjInv_eq μ.vmap_surjective A

/-- The production of the chosen preimage over a production of the target of a merge `μ`. -/
noncomputable def preimageProduction (A : V') (q : G'.Production A) : G.Production (μ.preimageRule
    A) :=
  (μ.toCoarsening.productionEquivOfEq μ.emap_bijective (μ.vmap_preimageRule A)).symm q

/-- The image of the preimage production is the production. -/
theorem imgProd_preimageProduction (A : V') (q : G'.Production A) :
    μ.imgProd ⟨μ.preimageRule A, μ.preimageProduction A q⟩ = ⟨A, q⟩ := by
  rw [← μ.toCoarsening.sigma_productionEquivOfEq μ.emap_bijective (μ.vmap_preimageRule A)]
  unfold preimageProduction
  rw [Equiv.apply_symm_apply]

/-- The references of a preimage production correspond to those of the production, keeping each
reference's rule up to the merge `μ`. -/
noncomputable def preimageRef (A : V') (q : G'.Production A) :
    (Σ S : V, Fin (G.mult (μ.preimageRule A) (μ.preimageProduction A q) S)) ≃
      Σ B : V', Fin (G'.mult A q B) :=
  (μ.ref (μ.preimageRule A) (μ.preimageProduction A q)).symm.trans
    (G'.refCast (μ.imgProd_preimageProduction A q))

/-- The reference correspondence of a preimage production keeps each reference's rule up to the
merge `μ`. -/
theorem vmap_preimageRef (A : V') (q : G'.Production A)
    (z : Σ S : V, Fin (G.mult (μ.preimageRule A) (μ.preimageProduction A q) S)) :
    μ.vmap z.1 = (μ.preimageRef A q z).1 := by
  have h1 := μ.ref_fst (μ.preimageRule A) (μ.preimageProduction A q)
    ((μ.ref (μ.preimageRule A) (μ.preimageProduction A q)).symm z)
  rw [Equiv.apply_symm_apply] at h1
  rw [h1]
  exact (G'.refCast_fst (μ.imgProd_preimageProduction A q) _).symm

/-- **The factoring** of a merge `ψ` through a merge `μ` of the same grammar and start, for `ψ`
identifying every two rules that `μ` identifies: a rule of the target of `μ` goes where `ψ` sends
its chosen preimage, and a production through the preimage production. -/
noncomputable def factor : G'.SkeletonMerge K s' t where
  vmap A := ψ.vmap (μ.preimageRule A)
  emap A q := ψ.emap (μ.preimageRule A) (μ.preimageProduction A q)
  ref A q := (ψ.ref (μ.preimageRule A) (μ.preimageProduction A q)).trans (μ.preimageRef A q)
  ref_fst A q x := by
    rw [Equiv.trans_apply, ← μ.vmap_preimageRef,
      ← ψ.ref_fst (μ.preimageRule A) (μ.preimageProduction A q) x]
    exact hker _ _ (μ.vmap_preimageRule _)
  vmap_surjective c := by
    obtain ⟨R, rfl⟩ := ψ.vmap_surjective c
    exact ⟨μ.vmap R, hker _ _ (μ.vmap_preimageRule _)⟩
  vmap_start := by
    have : μ.preimageRule s' = s := μ.start_fiber _ (μ.vmap_preimageRule s')
    simp only [this, ψ.vmap_start]
  start_fiber A h := by
    have : μ.preimageRule A = s := ψ.start_fiber _ h
    rw [← μ.vmap_preimageRule A, this, μ.vmap_start]
  emap_bijective A := (ψ.emap_bijective (μ.preimageRule A)).comp
    (μ.toCoarsening.productionEquivOfEq μ.emap_bijective (μ.vmap_preimageRule A)).symm.bijective
  cost_eq A q := by
    rw [ψ.cost_eq, ← μ.cost_eq]
    exact congrArg (fun x : Prods G' => G'.cost x.1 x.2) (μ.imgProd_preimageProduction A q)

/-- **The factoring satisfies `ν ∘ μ = ψ` on rules.** Here `μ` and `ψ` are merges of one grammar
with one start, `ψ` identifies every two rules that `μ` identifies, and `ν` is the factoring of `ψ`
through `μ`. -/
theorem factor_vmap (R : V) : (μ.factor ψ hker).vmap (μ.vmap R) = ψ.vmap R :=
  hker _ _ (μ.vmap_preimageRule _)

end Factor

/-! ### A merge with a bijective rule map is an isomorphism -/

/-- **A merge whose rule map is bijective is an isomorphism of skeletons with starts.** -/
noncomputable def toSkeletonIso (ν : G'.SkeletonMerge K s' t) (hν : Function.Bijective ν.vmap) :
    G'.SkeletonIso K s' t where
  ruleEquiv := Equiv.ofBijective _ hν
  ruleEquiv_start := ν.vmap_start
  productionEquiv A := Equiv.ofBijective _ (ν.emap_bijective A)
  mult_eq A q B := by
    classical
    change K.mult (ν.vmap A) (ν.emap A q) (ν.vmap B) = G'.mult A q B
    rw [ProductionProfileCount.mult_emap_eq_card_fiber ν.toCoarsening q (ν.vmap B),
      ← SplitGrammar.card_refAt G' q B]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun y => hν.1.eq_iff)
  cost_eq A q := ν.cost_eq A q

/-! ### Components -/

/-- **A merge whose kernel lies inside the components of the dependency graph fuses no
components.** -/
theorem fusesNoComponents_of_ker_le [DecidableEq V] [DecidableEq V']
    (μ : G.SkeletonMerge G' s s')
    (hker : ∀ R R' : V, μ.vmap R = μ.vmap R' → R' ∈ Condensation.component G R) :
    μ.FusesNoComponents := by
  intro R S
  refine ⟨fun h => μ.toCoarsening.vmap_mem_component h, fun h => ?_⟩
  rcases (Condensation.mem_component_iff G' _ _).1 h with h | ⟨h₁, h₂⟩
  · exact hker R S h.symm
  · obtain ⟨T, hT, hRT⟩ :=
      μ.toProgramMerge.exists_reach_of_reach μ.toProgramMerge_isBisimulation h₁
    obtain ⟨T', hT', hST'⟩ :=
      μ.toProgramMerge.exists_reach_of_reach μ.toProgramMerge_isBisimulation h₂
    have hTS := (Condensation.mem_component_iff G _ _).1 (hker S T hT.symm)
    have hT'R := (Condensation.mem_component_iff G _ _).1 (hker R T' hT'.symm)
    refine (Condensation.mem_component_iff G _ _).2 (Or.inr ⟨?_, ?_⟩)
    · rcases hTS with rfl | ⟨-, hTS⟩
      · exact hRT
      · exact hRT.trans hTS
    · rcases hT'R with rfl | ⟨-, hT'R⟩
      · exact hST'
      · exact hST'.trans hT'R

end Skeleton.SkeletonMerge

end PricedGrammars
