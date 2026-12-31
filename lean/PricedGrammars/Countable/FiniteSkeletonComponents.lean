/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CoarsestMerge
public import PricedGrammars.Countable.ComponentSystem
public import PricedGrammars.Countable.Mask
public import PricedGrammars.Countable.ProductiveRestriction
public import PricedGrammars.Countable.SigmaStart
public import PricedGrammars.Countable.SkeletonRuleIso
public import PricedGrammars.Pricing.ComponentSystems
public import PricedGrammars.Skeleton.Masks
public import PricedGrammars.StructureChange.GrammarOps
import PricedGrammars.Countable.FiniteSkeletonReach

/-!
# A finite skeleton as a countable skeleton: component systems, merges, masks, starts

A finite skeleton is a countable skeleton (`Skeleton.toCountableSkeleton`). This
module joins the small structural objects that carry one name on both sides: the system on a set
of rules and its effective charge, the component equivalence and the coarsest merge inside
components, the merged grammar of an equivalence, the masked skeleton, the fresh start, the
preconditioned skeleton.

## Main definitions

* `Skeleton.componentSkeletonRuleIso` — the countable skeleton of the finite system on a set `C`
  of rules is isomorphic to the countable system on `C`.
* `Skeleton.preconditionRuleIso` — the countable skeleton of the finite preconditioned skeleton
  is isomorphic to the countable preconditioned skeleton.
* `Skeleton.productiveRestrictionRuleIso` — the countable skeleton of the finite productive
  restriction is isomorphic to the countable productive restriction.
* `Skeleton.addStartProductionEquiv`, `Skeleton.addStartRuleIso` — the productions of the two
  skeletons with a fresh start, rule by rule, and the isomorphism they make.

## Main results

All on a finite skeleton.
* `Skeleton.effectiveCharge_toCountableSkeleton` — at a nonnegative function in place of the charge
  and a nonnegative vector, the countable effective charge on `C` is the finite one read in `ℝ≥0`.
* `Skeleton.componentSetoid_toCountableSkeleton`,
  `Skeleton.twinSplitInComponentsHom_toCountableSkeleton`,
  `Skeleton.coarsestMergeInComponents_toCountableSkeleton` — the component equivalence, the
  component-respecting splitting round and the coarsest merge inside components (at the surcharge
  as datum) agree.
* `Skeleton.twinQuotient_toCountableSkeleton` — the countable skeleton of the finite merged
  grammar of an equivalence is the countable merged grammar.
* `Skeleton.maskSub_toCountableSkeleton` — at a mask keeping a production at every rule, the
  countable skeleton of the finite masked skeleton is the countable masked skeleton.
* `Skeleton.isPreconditioned_toCountableSkeleton_iff` — preconditioning agrees.

## Modeling decisions

* **Equalities where the data agree, isomorphisms where they do not.** The merged grammar and the
  masked skeleton are joined by equations of countable skeletons. The finite system on `C` has the
  rules `R ∉ Cᶜ`, the finite preconditioned skeleton the rules of the reach as a finite set and the
  finite productive restriction its rules and productions as finite sets; the countable ones have
  `R ∈ C`, the rules reachable from the start and the productive rules. The productions of the
  two skeletons with a fresh start agree rule by rule but are given by different case splits on
  the rule. These four are joined by isomorphisms (`CountableSkeleton.SkeletonRuleIso`) carrying
  each production to itself.
* **The datum of the merge is the surcharge**, as in `Skeleton.coarsestMerge_toCountableSkeleton`.
* **Nonnegative real data read in `ℝ≥0`**, as in `Skeleton.toCountableCharge`; the effective
  charge carries the nonnegativity that makes the reading faithful.
* Two derivations are kept as `example`s: the conclusions of
  `Skeleton.coarsestMergeInComponents_le_componentSetoid` and
  `Skeleton.coarsestMergeInComponents_le` (the finite coarsest merge inside components lies inside
  the components and inside the coarsest merge), read from the countable statements.

## Scope

* The production maps of the two merges onto their merged grammars are chosen independently on
  the two sides; they are not compared.
* The capped finite depth-unrolled skeleton is not joined here to the countable uncapped one.

## Tags

countable skeleton, finite skeleton, component system, effective charge, coarsest merge, mask,
fresh start, preconditioning
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### Preconditioning -/

/-- **Preconditioning agrees.** -/
theorem isPreconditioned_toCountableSkeleton_iff (s : V) :
    (G.toCountableSkeleton).IsPreconditioned s ↔ G.IsPreconditioned s :=
  forall_congr' fun _ => reach_toCountableSkeleton_iff

/-- **The preconditioned skeletons are isomorphic**: the countable skeleton of the finite
preconditioned skeleton at `s` and the countable preconditioned skeleton at `s` have the same
rules (the rules reachable from `s`), the same productions and the same references. -/
def preconditionRuleIso (s : V) :
    CountableSkeleton.SkeletonRuleIso ((G.precondition s).toCountableSkeleton)
      ((G.toCountableSkeleton).precondition s) :=
  .ofMultEq (Equiv.subtypeEquivRight fun R => by
      rw [mem_reachSet, reach_toCountableSkeleton_iff])
    (fun _ => Equiv.refl _) fun _ _ _ => rfl

/-- The isomorphism of the preconditioned skeletons keeps every rule. -/
theorem preconditionRuleIso_ruleEquiv (s : V)
    (R : G.reachSet s) : ((preconditionRuleIso s).ruleEquiv R).1 = R.1 :=
  rfl

/-- **The productive restrictions are isomorphic**: the countable skeleton of the finite productive
restriction and the countable productive restriction have the same rules (the productive ones), the
same productions and the same references. -/
def productiveRestrictionRuleIso :
    CountableSkeleton.SkeletonRuleIso ((G.productiveRestriction).toCountableSkeleton)
      ((G.toCountableSkeleton).productiveRestriction) :=
  .ofMultEq (Equiv.subtypeEquivRight fun R => by
      rw [mem_productiveSet, isProductive_toCountableSkeleton_iff])
    (fun R => Equiv.subtypeEquivRight fun p => by
      rw [mem_productiveMask]
      exact forall_congr' fun S =>
        imp_congr Iff.rfl isProductive_toCountableSkeleton_iff.symm) fun _ _ _ => rfl

/-! ### Masks and the fresh start -/

/-- **The masked skeletons agree**: at a mask keeping a production at every rule, the countable
skeleton of the finite masked skeleton is the countable masked skeleton. -/
theorem maskSub_toCountableSkeleton (A : ∀ R, Finset (G.Production R))
    (hA : ∀ R, (A R).Nonempty) :
    (G.maskSub ⟨A, hA⟩).toCountableSkeleton =
      (G.toCountableSkeleton).maskSub (fun R => ↑(A R))
        fun R => Finset.coe_nonempty.mpr (hA R) :=
  rfl

/-- **The productions of the two skeletons with a fresh start**, rule by rule: the indices at
the fresh start, the productions of `G` at an old rule. -/
def addStartProductionEquiv [DecidableEq V] {ι : Type} [Fintype ι] [Nonempty ι]
    (target : ι → V) :
    ∀ x, (G.addStart target).Production x ≃
      ((G.toCountableSkeleton).addStart target).Production x
  | none => Equiv.refl ι
  | some R => Equiv.refl (G.Production R)

/-- **The fresh starts are isomorphic**: with a nonempty finite index type, the countable skeleton
of the finite skeleton with a fresh start and the countable skeleton with a fresh start have the
same rules, the same productions and the same references. -/
def addStartRuleIso [DecidableEq V] {ι : Type} [Fintype ι] [Nonempty ι]
    (target : ι → V) :
    CountableSkeleton.SkeletonRuleIso ((G.addStart target).toCountableSkeleton)
      ((G.toCountableSkeleton).addStart target) :=
  .ofMultEq (Equiv.refl _) (addStartProductionEquiv target) fun x p S => by
    rcases x with _ | R
    · revert p
      change ∀ i : ι, ((G.toCountableSkeleton).addStart target).mult none i S =
        (G.addStart target).mult none i S
      intro i
      rw [CountableSkeleton.addStart_mult_none, addStart_mult_none]
      simp only [eq_comm]
    · revert p
      change ∀ q : G.Production R, ((G.toCountableSkeleton).addStart target).mult (some R) q S =
        (G.addStart target).mult (some R) q S
      intro q
      rcases S with _ | S
      · rw [CountableSkeleton.addStart_mult_some_none, addStart_mult_some_none]
      · rw [CountableSkeleton.addStart_mult_some_some, addStart_mult_some]
        rfl

/-! ### The merged grammar -/

/-- **The merged grammars agree**: the countable skeleton of the finite merged grammar of an
equivalence is the countable merged grammar of the same equivalence. -/
theorem twinQuotient_toCountableSkeleton (E : Setoid V) [Fintype (Quotient E)]
    :
    (G.twinQuotient E).toCountableSkeleton = (G.toCountableSkeleton).twinQuotient E := by
  change CountableSkeleton.mk _ _ _ _ = CountableSkeleton.mk _ _ _ _
  congr 1
  funext c p
  ext t
  exact (mapDomain_quotientMk_toCountableSkeleton G E c.out p t).symm

/-! ### The system on a set of rules -/

variable [DecidableEq V]

/-- **The systems on a set of rules are isomorphic**: the countable skeleton of the finite system
on `C` (rules `R ∉ Cᶜ`) and the countable system on `C` (rules `R ∈ C`) have the same rules, the
same productions and the same references. -/
def componentSkeletonRuleIso (C : Finset V) :
    CountableSkeleton.SkeletonRuleIso ((G.componentSkeleton C).toCountableSkeleton)
      ((G.toCountableSkeleton).componentSkeleton ↑C) :=
  .ofMultEq (Equiv.subtypeEquivRight fun R => by simp) (fun _ => Equiv.refl _)
    fun _ _ _ => rfl

/-- The isomorphism of the systems keeps every rule. -/
theorem componentSkeletonRuleIso_ruleEquiv (C : Finset V)
    (R : {R : V // R ∉ Cᶜ}) :
    ((componentSkeletonRuleIso (G := G) C).ruleEquiv R).1 = R.1 :=
  rfl

/-- **The effective charges agree**: at a nonnegative function in place of the charge and a
nonnegative vector, the countable effective charge on `C` (that function plus the references leaving
`C` priced at the vector) is the finite effective charge read in `ℝ≥0`. -/
theorem effectiveCharge_toCountableSkeleton {γ : G.ProdFun}
    (hγ : ∀ R p, 0 ≤ γ R p) {x : V → ℝ} (hx : ∀ S, 0 ≤ x S) (C : Finset V) (R : (↑C : Set V))
    (p : G.Production R.1) :
    (G.toCountableSkeleton).effectiveCharge (G.toCountableCharge γ)
        (fun S => ENNReal.ofReal (x S)) ↑C R p =
      (G.effectiveCharge γ x C R.1 p).toNNReal := by
  set f : V → ℝ := fun S => (G.mult R.1 p S : ℝ) * if S ∈ C then 0 else x S with hf
  have hsum : 0 ≤ ∑ S ∈ Cᶜ, (G.mult R.1 p S : ℝ) * x S :=
    Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hx S)
  have hL : ∑ S ∈ ((G.toCountableSkeleton).mult R.1 p).support,
      (((G.toCountableSkeleton).mult R.1 p S : ℝ≥0) *
        (↑C : Set V)ᶜ.indicator (fun S => (ENNReal.ofReal (x S)).toNNReal) S : ℝ) = ∑ S, f S := by
    refine Finset.sum_subset (Finset.subset_univ _) (fun S _ hS => ?_) |>.trans
      (Finset.sum_congr rfl fun S _ => ?_)
    · rw [Finsupp.notMem_support_iff.mp hS]
      simp
    · simp only [hf, Set.indicator_apply, Set.mem_compl_iff, Finset.mem_coe, NNReal.coe_natCast]
      split_ifs <;> simp [ENNReal.ofReal, Real.coe_toNNReal _ (hx S)]
  have hR : ∑ S ∈ Cᶜ, (G.mult R.1 p S : ℝ) * x S = ∑ S, f S := by
    refine (Finset.sum_congr rfl fun S hS => ?_).trans
      (Finset.sum_subset (Finset.subset_univ _) fun S _ hS => ?_)
    · simp only [hf]
      rw [if_neg (Finset.mem_compl.mp hS)]
    · simp only [hf]
      rw [if_pos (by simpa using hS), mul_zero]
  apply NNReal.eq
  rw [effectiveCharge_apply, Real.coe_toNNReal _ (add_nonneg (hγ _ _) hsum), hR, ← hL]
  simp only [CountableSkeleton.effectiveCharge, NNReal.coe_add, NNReal.coe_sum, toCountableCharge,
    Real.coe_toNNReal _ (hγ _ _), NNReal.coe_mul]

/-! ### The component equivalence and the merge inside components -/

/-- **The component equivalences agree.** -/
theorem componentSetoid_toCountableSkeleton :
    (G.toCountableSkeleton).componentSetoid = G.componentSetoid := by
  ext R S
  change S ∈ (G.toCountableSkeleton).component R ↔ S ∈ Condensation.component G R
  rw [component_toCountableSkeleton, Finset.mem_coe]

/-- **The component-respecting splitting rounds agree** at the surcharge. -/
theorem twinSplitInComponentsHom_toCountableSkeleton (s : V) :
    CountingBisimulation.refine (fun R p => G.cost R p) (G.toCountableSkeleton).mult
        (CountableSkeleton.startSetoid s ⊓ (G.toCountableSkeleton).componentSetoid) =
      G.twinSplitInComponentsHom s := by
  ext E R R'
  have h : ((R = s ↔ R' = s) ∧ (G.toCountableSkeleton).Twins (fun R p => G.cost R p) E R R') ↔
      G.twinSplit s E R R' := by
    rw [← CountableSkeleton.twinSplitHom_apply_iff, twinSplitHom_toCountableSkeleton]
    exact Iff.rfl
  change (((R = s ↔ R' = s) ∧ (G.toCountableSkeleton).componentSetoid R R') ∧
      (G.toCountableSkeleton).Twins (fun R p => G.cost R p) E R R') ↔
    G.twinSplit s E R R' ∧ G.componentSetoid R R'
  rw [componentSetoid_toCountableSkeleton, ← h]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

/-- **The coarsest merges inside components agree** at the surcharge. -/
theorem coarsestMergeInComponents_toCountableSkeleton (s : V) :
    (G.toCountableSkeleton).coarsestMergeInComponents (fun R p => G.cost R p) s =
      G.coarsestMergeInComponents s :=
  congrArg OrderHom.gfp (twinSplitInComponentsHom_toCountableSkeleton s)

/-- The conclusion of `Skeleton.coarsestMergeInComponents_le_componentSetoid` (the finite merge
inside components lies inside the components), read from the countable statement. -/
example (s : V) : G.coarsestMergeInComponents s ≤ G.componentSetoid := by
  rw [← coarsestMergeInComponents_toCountableSkeleton, ← componentSetoid_toCountableSkeleton]
  exact CountableSkeleton.coarsestMergeInComponents_le_componentSetoid s

/-- The conclusion of `Skeleton.coarsestMergeInComponents_le` (the finite merge inside components
lies inside the coarsest merge), read from the countable statement. -/
example (s : V) : G.coarsestMergeInComponents s ≤ G.coarsestMerge s := by
  rw [← coarsestMergeInComponents_toCountableSkeleton, ← coarsestMerge_toCountableSkeleton G]
  exact CountableSkeleton.coarsestMergeInComponents_le s

end Skeleton

end PricedGrammars

end
