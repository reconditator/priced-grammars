/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.RClassification
public import PricedGrammars.Countable.Chart
public import PricedGrammars.Countable.LawClasses
public import PricedGrammars.Countable.LawRates
public import PricedGrammars.Countable.PricingLumping
public import PricedGrammars.Countable.SkeletonRuleIso
public import PricedGrammars.Countable.TreeSystem
import PricedGrammars.Classical.NonnegKernel.Relabel

/-!
# The pricing and the tree system carried along an isomorphism of countable skeletons

An isomorphism `e` of countable skeletons (`CountableSkeleton.SkeletonRuleIso`) matches the rules by
`ρ`, the productions of every rule with those of its image, and the references. When a charge,
shares or a row function on the second skeleton read at `(ρ R, π p)` the values of the first at
`(R, p)`, every rule-local object of the pricing and of the tree system is carried: the production
charge of a production at a state, the charged operator, its least fixed point `Γ̄`, the pricing
output and the chart, the mean matrix, the tree system, the tree total, the height masses and the
conditioned rows, the avoidance vector and the local extinction probability of a set of rules, the
share-profile predicate, and through the kernel relabelling (`NonnegKernel.pow_apply_equiv`) the
local and global rates, the expected size, the first-return mass and R-transience.

## Main results

* `CountableSkeleton.SkeletonRuleIso.isLumpingOf`,
  `CountableSkeleton.SkeletonRuleIso.isLumpingOf_symm`,
  `CountableSkeleton.SkeletonRuleIso.isPricingLumpingOf`,
  `CountableSkeleton.SkeletonRuleIso.isPricingLumpingOf_symm` — an isomorphism is a lumping and a
  pricing lumping in each direction.
* `CountableSkeleton.SkeletonRuleIso.chargedPhiAtShares_ruleEquiv` —
  `Φ'_{m'}(x')(ρ R) = Φ_m(x' ∘ ρ)(R)`.
* `CountableSkeleton.SkeletonRuleIso.chargedLfp_ruleEquiv` — `Γ̄'(ρ R) = Γ̄(R)`.
* `CountableSkeleton.SkeletonRuleIso.chart_ruleEquiv`,
  `CountableSkeleton.SkeletonRuleIso.pricingOutput_ruleEquiv` — the pricing output and the chart
  are carried.
* `CountableSkeleton.SkeletonRuleIso.meanMatrix_ruleEquiv` — `M'(ρ R, ρ S) = M(R, S)`.
* `CountableSkeleton.SkeletonRuleIso.extinctionVector_ruleEquiv`,
  `CountableSkeleton.SkeletonRuleIso.extinctionDualRows_ruleEquiv` — the tree total and the
  conditioned rows are carried.
* `CountableSkeleton.SkeletonRuleIso.heightMass_ruleEquiv` — the height masses are carried.
* `CountableSkeleton.SkeletonRuleIso.avoidanceVector_ruleEquiv`,
  `CountableSkeleton.SkeletonRuleIso.localExtinctionProb_ruleEquiv` — the avoidance vector and the
  local extinction probability of a set of rules are those of its image.
* `CountableSkeleton.SkeletonRuleIso.localRate_ruleEquiv`,
  `CountableSkeleton.SkeletonRuleIso.globalRate_ruleEquiv`,
  `CountableSkeleton.SkeletonRuleIso.expectedSize_ruleEquiv`,
  `CountableSkeleton.SkeletonRuleIso.firstReturnMass_ruleEquiv`,
  `CountableSkeleton.SkeletonRuleIso.isRTransient_meanMatrix_ruleEquiv_iff` — the rates, the
  expected size, the first-return mass and R-transience (the R-classes of the mean matrix through
  `NonnegKernel.isRPositive_equiv_iff`, `NonnegKernel.isRNull_equiv_iff`).
* `CountableSkeleton.SkeletonRuleIso.isShareProfile_iff` — a profile is a share profile iff the
  carried one is.

## Modeling decisions

* **An isomorphism is a lumping along a bijection.** With corresponding objects it is a lumping
  (`CountableSkeleton.IsLumpingOf`) and a pricing lumping (`CountableSkeleton.IsPricingLumpingOf`)
  in each direction (`SkeletonRuleIso.isLumpingOf`, `isLumpingOf_symm`, `isPricingLumpingOf`,
  `isPricingLumpingOf_symm`). What the lumping theory transports (the charged operator, `Γ̄`, the
  mean matrix, the tree system, the tree total, the height masses, the global rate, the
  expected size) is read from it; proved here are what it gives only by class sums or as an
  inequality: the pricing output, the chart and the conditioned rows at a single production, the
  local rate, the first-return mass, R-transience and the share-profile predicate.
* **Correspondence as a hypothesis.** The objects on the two skeletons are given separately with
  the hypothesis that they agree at corresponding productions (`γ' (ρ R) (π p) = γ R p`), as the
  transfer lemmas of `CountableSkeleton.SkeletonRuleIso` take them; no carried object is
  defined.
* **Vectors** on the second skeleton are read on the first by precomposition with `ρ`; the least
  fixed points are carried by `OrderHom.lfp_eq_comp_of_semiconj`.

## Scope

Exactness, the harmonic part, the spine, the block rate and the laws built from them are not carried
here. The lumping identities are stated in both directions (`isLumpingOf_symm`,
`isPricingLumpingOf_symm`, along the inverse rule bijection); the transported identities (pricing,
`Γ̄`, tree system, tree total, heights, local extinction) are stated from `G` to `G'` only, and no
inverse `SkeletonRuleIso` is defined here.

## Tags

countable skeleton, isomorphism, transfer, charged operator, least fixed point, tree total
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace SkeletonRuleIso

variable {V V' : Type*} {G : CountableSkeleton V} {G' : CountableSkeleton V'}
  (e : SkeletonRuleIso G G')

/-- A finite sum over the references of a corresponding production reads the references of the
first. -/
theorem sum_mult_ruleEquiv (R : V) (p : G.Production R) (x' : V' → ℝ≥0∞) :
    ∑ S' ∈ (G'.mult (e.ruleEquiv R) (e.productionEquiv R p)).support,
        (G'.mult (e.ruleEquiv R) (e.productionEquiv R p) S' : ℝ≥0∞) * x' S' =
      ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * x' (e.ruleEquiv S) := by
  rw [e.support_mult, Finset.sum_map]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp [e.mult_eq]

/-- A product over the references of a corresponding production reads the references of the
first. -/
theorem prod_mult_ruleEquiv (R : V) (p : G.Production R) (s' : V' → ℝ≥0∞) :
    ((G'.mult (e.ruleEquiv R) (e.productionEquiv R p)).prod fun S' k => s' S' ^ k) =
      (G.mult R p).prod fun S k => s' (e.ruleEquiv S) ^ k := by
  unfold Finsupp.prod
  rw [e.support_mult, Finset.prod_map]
  refine Finset.prod_congr rfl fun S _ => ?_
  simp [e.mult_eq]

/-- The production charge of a corresponding production at a state, for charges that correspond
production by production. -/
theorem prodCharge_ruleEquiv {γ : ∀ R, G.Production R → ℝ≥0} {γ' : ∀ R, G'.Production R → ℝ≥0}
    (hγ : ∀ R p, γ' (e.ruleEquiv R) (e.productionEquiv R p) = γ R p) (x' : V' → ℝ≥0∞) (R : V)
    (p : G.Production R) :
    G'.prodCharge γ' x' (e.productionEquiv R p) = G.prodCharge γ (x' ∘ e.ruleEquiv) p := by
  rw [prodCharge, prodCharge, hγ, e.sum_mult_ruleEquiv]
  rfl

/-- **An isomorphism is a lumping**: row functions agreeing at corresponding productions make the
second skeleton a lumping of the first along the rule bijection. -/
theorem isLumpingOf {Q : ∀ R, G.Production R → ℝ≥0∞} {Q' : ∀ R, G'.Production R → ℝ≥0∞}
    (hQ : ∀ R p, Q' (e.ruleEquiv R) (e.productionEquiv R p) = Q R p) :
    G.IsLumpingOf G' e.ruleEquiv Q Q' := fun R c => by
  rw [← (e.productionEquiv R).tsum_eq]
  refine tsum_congr fun p => ?_
  rw [hQ, e.mult_eq_mapDomain R p]

/-- **An isomorphism is a lumping backwards**: for row functions agreeing at corresponding
productions, the first skeleton is a lumping of the second along the inverse rule bijection. -/
theorem isLumpingOf_symm {Q : ∀ R, G.Production R → ℝ≥0∞} {Q' : ∀ R, G'.Production R → ℝ≥0∞}
    (hQ : ∀ R p, Q' (e.ruleEquiv R) (e.productionEquiv R p) = Q R p) :
    G'.IsLumpingOf G e.ruleEquiv.symm Q' Q := fun R' c => by
  obtain ⟨R, rfl⟩ := e.ruleEquiv.surjective R'
  rw [e.ruleEquiv.symm_apply_apply, ← (e.productionEquiv R).tsum_eq]
  refine tsum_congr fun p => ?_
  rw [hQ, e.mult_eq_mapDomain R p, ← Finsupp.mapDomain_comp, Equiv.symm_comp_self,
    Finsupp.mapDomain_id]

/-- **An isomorphism is a pricing lumping**: charges and shares agreeing at corresponding
productions make the second skeleton a pricing lumping of the first along the rule bijection. -/
theorem isPricingLumpingOf {γ : ∀ R, G.Production R → ℝ≥0} {γ' : ∀ R, G'.Production R → ℝ≥0}
    (hγ : ∀ R p, γ' (e.ruleEquiv R) (e.productionEquiv R p) = γ R p)
    {m : ∀ R, G.Production R → ℝ≥0∞} {m' : ∀ R, G'.Production R → ℝ≥0∞}
    (hm : ∀ R p, m' (e.ruleEquiv R) (e.productionEquiv R p) = m R p) :
    G.IsPricingLumpingOf G' e.ruleEquiv γ m γ' m' := fun R x => by
  rw [← (e.productionEquiv R).tsum_eq]
  refine tsum_congr fun p => ?_
  rw [hγ, hm, e.mult_eq_mapDomain R p]

/-- **An isomorphism is a pricing lumping backwards**, along the inverse rule bijection, for charges
and shares that correspond production by production. -/
theorem isPricingLumpingOf_symm {γ : ∀ R, G.Production R → ℝ≥0}
    {γ' : ∀ R, G'.Production R → ℝ≥0}
    (hγ : ∀ R p, γ' (e.ruleEquiv R) (e.productionEquiv R p) = γ R p)
    {m : ∀ R, G.Production R → ℝ≥0∞} {m' : ∀ R, G'.Production R → ℝ≥0∞}
    (hm : ∀ R p, m' (e.ruleEquiv R) (e.productionEquiv R p) = m R p) :
    G'.IsPricingLumpingOf G e.ruleEquiv.symm γ' m' γ m := fun R' x => by
  obtain ⟨R, rfl⟩ := e.ruleEquiv.surjective R'
  rw [e.ruleEquiv.symm_apply_apply, ← (e.productionEquiv R).tsum_eq]
  refine tsum_congr fun p => ?_
  rw [hγ, hm, e.mult_eq_mapDomain R p, ← Finsupp.mapDomain_comp, Equiv.symm_comp_self,
    Finsupp.mapDomain_id]

/-- **The charged operator is carried**: `Φ'_{m'}(x')(ρ R) = Φ_m(x' ∘ ρ)(R)`, for charges and shares
that correspond production by production. -/
theorem chargedPhiAtShares_ruleEquiv {γ : ∀ R, G.Production R → ℝ≥0}
    {γ' : ∀ R, G'.Production R → ℝ≥0}
    (hγ : ∀ R p, γ' (e.ruleEquiv R) (e.productionEquiv R p) = γ R p)
    {m : ∀ R, G.Production R → ℝ≥0∞} {m' : ∀ R, G'.Production R → ℝ≥0∞}
    (hm : ∀ R p, m' (e.ruleEquiv R) (e.productionEquiv R p) = m R p) (x' : V' → ℝ≥0∞) (R : V) :
    G'.chargedPhiAtShares γ' m' x' (e.ruleEquiv R) =
      G.chargedPhiAtShares γ m (x' ∘ e.ruleEquiv) R :=
  (congrFun ((e.isPricingLumpingOf hγ hm).chargedPhiAtShares_comp x') R).symm

/-- **The least fixed point is carried**: `Γ̄'(ρ R) = Γ̄(R)`, for charges and shares that correspond
production by production. -/
theorem chargedLfp_ruleEquiv {γ : ∀ R, G.Production R → ℝ≥0}
    {γ' : ∀ R, G'.Production R → ℝ≥0}
    (hγ : ∀ R p, γ' (e.ruleEquiv R) (e.productionEquiv R p) = γ R p)
    {m : ∀ R, G.Production R → ℝ≥0∞} {m' : ∀ R, G'.Production R → ℝ≥0∞}
    (hm : ∀ R p, m' (e.ruleEquiv R) (e.productionEquiv R p) = m R p) (R : V) :
    G'.chargedLfp γ' m' (e.ruleEquiv R) = G.chargedLfp γ m R :=
  (congrFun (e.isPricingLumpingOf hγ hm).chargedLfp_eq_comp R).symm

/-- The pricing output at a carried vector, for charges and shares that correspond production by
production. -/
theorem pricingOutput_ruleEquiv {γ : ∀ R, G.Production R → ℝ≥0}
    {γ' : ∀ R, G'.Production R → ℝ≥0}
    (hγ : ∀ R p, γ' (e.ruleEquiv R) (e.productionEquiv R p) = γ R p)
    {m : ∀ R, G.Production R → ℝ≥0∞} {m' : ∀ R, G'.Production R → ℝ≥0∞}
    (hm : ∀ R p, m' (e.ruleEquiv R) (e.productionEquiv R p) = m R p) (x' : V' → ℝ≥0∞) (R : V)
    (p : G.Production R) :
    G'.pricingOutput γ' m' x' (e.ruleEquiv R) (e.productionEquiv R p) =
      G.pricingOutput γ m (x' ∘ e.ruleEquiv) R p := by
  rw [pricingOutput_apply, pricingOutput_apply, hm, e.prodCharge_ruleEquiv hγ]
  rfl

/-- **The chart is carried**: the priced rows at corresponding productions agree, for charges and
shares that correspond production by production. -/
theorem chart_ruleEquiv {γ : ∀ R, G.Production R → ℝ≥0} {γ' : ∀ R, G'.Production R → ℝ≥0}
    (hγ : ∀ R p, γ' (e.ruleEquiv R) (e.productionEquiv R p) = γ R p)
    {m : ∀ R, G.Production R → ℝ≥0∞} {m' : ∀ R, G'.Production R → ℝ≥0∞}
    (hm : ∀ R p, m' (e.ruleEquiv R) (e.productionEquiv R p) = m R p) (R : V)
    (p : G.Production R) :
    G'.chart γ' m' (e.ruleEquiv R) (e.productionEquiv R p) = G.chart γ m R p := by
  rw [chart_apply, chart_apply, e.pricingOutput_ruleEquiv hγ hm]
  congr 1
  funext S
  exact e.chargedLfp_ruleEquiv hγ hm S

/-- **The mean matrix is carried**: `M'(ρ R, ρ S) = M(R, S)`, for row functions that correspond
production by production. -/
theorem meanMatrix_ruleEquiv {Q : ∀ R, G.Production R → ℝ≥0∞}
    {Q' : ∀ R, G'.Production R → ℝ≥0∞}
    (hQ : ∀ R p, Q' (e.ruleEquiv R) (e.productionEquiv R p) = Q R p) (R S : V) :
    G'.meanMatrix Q' (e.ruleEquiv R) (e.ruleEquiv S) = G.meanMatrix Q R S :=
  (e.isLumpingOf hQ).isLumpingOf_meanMatrix.apply_equiv e.ruleEquiv R S

/-- The tree system is carried for row functions that correspond production by production. -/
theorem generatingMap_ruleEquiv {Q : ∀ R, G.Production R → ℝ≥0∞}
    {Q' : ∀ R, G'.Production R → ℝ≥0∞}
    (hQ : ∀ R p, Q' (e.ruleEquiv R) (e.productionEquiv R p) = Q R p) (s' : V' → ℝ≥0∞) (R : V) :
    G'.generatingMap Q' s' (e.ruleEquiv R) = G.generatingMap Q (s' ∘ e.ruleEquiv) R :=
  (congrFun ((e.isLumpingOf hQ).generatingMap_comp s') R).symm

/-- **The tree total is carried**: `q'(ρ R) = q(R)`, for row functions that correspond production by
production. -/
theorem extinctionVector_ruleEquiv {Q : ∀ R, G.Production R → ℝ≥0∞}
    {Q' : ∀ R, G'.Production R → ℝ≥0∞}
    (hQ : ∀ R p, Q' (e.ruleEquiv R) (e.productionEquiv R p) = Q R p) (R : V) :
    G'.extinctionVector Q' (e.ruleEquiv R) = G.extinctionVector Q R :=
  (congrFun (e.isLumpingOf hQ).extinctionVector_eq_comp R).symm

/-- **The avoidance vector is carried**: that of the image of `A` at `ρ R` is that of `A` at `R`,
for row functions that correspond production by production. -/
theorem avoidanceVector_ruleEquiv {Q : ∀ R, G.Production R → ℝ≥0∞}
    {Q' : ∀ R, G'.Production R → ℝ≥0∞}
    (hQ : ∀ R p, Q' (e.ruleEquiv R) (e.productionEquiv R p) = Q R p) (A : Set V) (R : V) :
    G'.avoidanceVector Q' (e.ruleEquiv '' A) (e.ruleEquiv R) = G.avoidanceVector Q A R := by
  have key : ∀ n, (G'.avoidanceMap Q' (e.ruleEquiv '' A))^[n] 1 ∘ e.ruleEquiv =
      (G.avoidanceMap Q A)^[n] 1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      funext S
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, Function.comp_apply,
        avoidanceMap_apply, avoidanceMap_apply, e.generatingMap_ruleEquiv hQ]
      by_cases hS : S ∈ A
      · rw [if_pos hS, if_pos (Set.mem_image_of_mem _ hS)]
      · rw [if_neg hS, if_neg fun h => hS (e.ruleEquiv.injective.mem_set_image.1 h)]
  simp only [avoidanceVector, iInf_apply]
  exact iInf_congr fun n => congrFun (key n) R

/-- **The local extinction probability is carried**: `q'(ρ R, ρ A) = q(R, A)`, for row functions
that correspond production by production. -/
theorem localExtinctionProb_ruleEquiv {Q : ∀ R, G.Production R → ℝ≥0∞}
    {Q' : ∀ R, G'.Production R → ℝ≥0∞}
    (hQ : ∀ R p, Q' (e.ruleEquiv R) (e.productionEquiv R p) = Q R p) (A : Set V) (R : V) :
    G'.localExtinctionProb Q' (e.ruleEquiv '' A) (e.ruleEquiv R) =
      G.localExtinctionProb Q A R := by
  have key : ∀ n, (G'.generatingMap Q')^[n] (G'.avoidanceVector Q' (e.ruleEquiv '' A)) ∘
      e.ruleEquiv = (G.generatingMap Q)^[n] (G.avoidanceVector Q A) := by
    intro n
    induction n with
    | zero => exact funext fun S => e.avoidanceVector_ruleEquiv hQ A S
    | succ n ih =>
      funext S
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, Function.comp_apply,
        e.generatingMap_ruleEquiv hQ]
  exact iSup_congr fun n => congrFun (key n) R

/-- **The height masses are carried**: `Q'(height ≤ n | ρ R) = Q(height ≤ n | R)`, for row functions
that correspond production by production. -/
theorem heightMass_ruleEquiv {Q : ∀ R, G.Production R → ℝ≥0∞}
    {Q' : ∀ R, G'.Production R → ℝ≥0∞}
    (hQ : ∀ R p, Q' (e.ruleEquiv R) (e.productionEquiv R p) = Q R p) (n : ℕ) (R : V) :
    G'.heightMass Q' n (e.ruleEquiv R) = G.heightMass Q n R :=
  ((e.isLumpingOf hQ).heightMass_eq n R).symm

/-- **The conditioned rows are carried** for row functions that correspond production by production.
-/
theorem extinctionDualRows_ruleEquiv {Q : ∀ R, G.Production R → ℝ≥0∞}
    {Q' : ∀ R, G'.Production R → ℝ≥0∞}
    (hQ : ∀ R p, Q' (e.ruleEquiv R) (e.productionEquiv R p) = Q R p) (R : V)
    (p : G.Production R) :
    G'.extinctionDualRows Q' (e.ruleEquiv R) (e.productionEquiv R p) =
      G.extinctionDualRows Q R p := by
  simp only [extinctionDualRows, hQ, e.prod_mult_ruleEquiv, e.extinctionVector_ruleEquiv hQ]

/-- **The local rate is carried**: `ρ_loc'(ρ R) = ρ_loc(R)`, for row functions that correspond
production by production. -/
theorem localRate_ruleEquiv {Q : ∀ R, G.Production R → ℝ≥0∞} {Q' : ∀ R, G'.Production R → ℝ≥0∞}
    (hQ : ∀ R p, Q' (e.ruleEquiv R) (e.productionEquiv R p) = Q R p) (R : V) :
    G'.localRate Q' (e.ruleEquiv R) = G.localRate Q R :=
  NonnegKernel.convergenceNorm_equiv e.ruleEquiv (e.meanMatrix_ruleEquiv hQ) R

/-- **The global rate is carried**: `ρ_glob'(ρ R) = ρ_glob(R)`, for row functions that correspond
production by production. -/
theorem globalRate_ruleEquiv {Q : ∀ R, G.Production R → ℝ≥0∞}
    {Q' : ∀ R, G'.Production R → ℝ≥0∞}
    (hQ : ∀ R p, Q' (e.ruleEquiv R) (e.productionEquiv R p) = Q R p) (R : V) :
    G'.globalRate Q' (e.ruleEquiv R) = G.globalRate Q R :=
  ((e.isLumpingOf hQ).globalRate_eq R).symm

/-- **The expected size is carried** for row functions that correspond production by production. -/
theorem expectedSize_ruleEquiv {Q : ∀ R, G.Production R → ℝ≥0∞}
    {Q' : ∀ R, G'.Production R → ℝ≥0∞}
    (hQ : ∀ R p, Q' (e.ruleEquiv R) (e.productionEquiv R p) = Q R p) (R : V) :
    G'.expectedSize Q' (e.ruleEquiv R) = G.expectedSize Q R :=
  (congrFun (e.isLumpingOf hQ).expectedSize_eq_comp R).symm

/-- **The first-return mass is carried** for row functions that correspond production by production.
-/
theorem firstReturnMass_ruleEquiv {Q : ∀ R, G.Production R → ℝ≥0∞}
    {Q' : ∀ R, G'.Production R → ℝ≥0∞}
    (hQ : ∀ R p, Q' (e.ruleEquiv R) (e.productionEquiv R p) = Q R p) (R : V) :
    G'.firstReturnMass Q' (e.ruleEquiv R) = G.firstReturnMass Q R := by
  rw [firstReturnMass, firstReturnMass,
    NonnegKernel.firstReturnSeries_equiv e.ruleEquiv (e.meanMatrix_ruleEquiv hQ)]

/-- **R-transience of the mean matrix is carried** for row functions that correspond production by
production. -/
theorem isRTransient_meanMatrix_ruleEquiv_iff {Q : ∀ R, G.Production R → ℝ≥0∞}
    {Q' : ∀ R, G'.Production R → ℝ≥0∞}
    (hQ : ∀ R p, Q' (e.ruleEquiv R) (e.productionEquiv R p) = Q R p) (R : V) :
    (G'.meanMatrix Q').IsRTransient (e.ruleEquiv R) ↔ (G.meanMatrix Q).IsRTransient R :=
  NonnegKernel.isRTransient_equiv_iff e.ruleEquiv (e.meanMatrix_ruleEquiv hQ) R

/-- **The share-profile predicate is carried** for shares that correspond production by production.
-/
theorem isShareProfile_iff {m : ∀ R, G.Production R → ℝ≥0∞} {m' : ∀ R, G'.Production R → ℝ≥0∞}
    (hm : ∀ R p, m' (e.ruleEquiv R) (e.productionEquiv R p) = m R p) :
    G'.IsShareProfile m' ↔ G.IsShareProfile m := by
  have hscale : ∀ R, G'.shareScale m' (e.ruleEquiv R) = G.shareScale m R := fun R => by
    rw [shareScale, shareScale, ← (e.productionEquiv R).tsum_eq]
    simp only [hm]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun R p => hm R p ▸ h1 _ _, fun R => hscale R ▸ h2 _⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun R' p' => ?_, fun R' => ?_⟩
    · obtain ⟨R, rfl⟩ := e.ruleEquiv.surjective R'
      obtain ⟨p, rfl⟩ := (e.productionEquiv R).surjective p'
      exact hm R p ▸ h1 R p
    · obtain ⟨R, rfl⟩ := e.ruleEquiv.surjective R'
      exact (hscale R).trans (h2 R)

end SkeletonRuleIso

end CountableSkeleton

end PricedGrammars

end
