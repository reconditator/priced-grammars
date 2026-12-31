/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.CutSkeletonChoice
public import PricedGrammars.Classical.NonnegMatrix.RealRadius
public import PricedGrammars.Countable.Components
public import PricedGrammars.Countable.DiversityExport
public import PricedGrammars.Countable.FiniteSkeleton
public import PricedGrammars.Countable.LapsDecoratedCopy
public import PricedGrammars.Countable.LawRates
public import PricedGrammars.Countable.StayRow
public import PricedGrammars.Skeleton.ComponentStructure
public import PricedGrammars.Skeleton.ProductiveDepth
public import PricedGrammars.Skeleton.ReachProductivity
import PricedGrammars.Classical.NonnegKernel.GlobalRateIrreducible

/-!
# A finite skeleton as a countable skeleton: reach, productivity, components, the radius

A finite skeleton is a countable skeleton (`Skeleton.toCountableSkeleton`). This
module proves that the structure read off the countable skeleton without any charge or share is
the finite library's structure: the dependency relation, the reach of a start rule, the
productive rules with their stages and productive depth, the component of a rule, stays, exits,
all-exit rules and the rules on a cycle; the cyclic components of the finite skeleton enter the
countable components injectively. With nonnegative rows, the bounded spectral radius of the
countable mean matrix is the spectral radius of the finite mean matrix, so a law is subcritical
exactly when that radius is below one.

## Main definitions

* `Skeleton.CycComponent.toCountableComponent` — a cyclic component of the finite skeleton as a
  component of the countable skeleton.

## Main results

All on a finite skeleton.
* `Skeleton.refs_toCountableSkeleton_iff`, `Skeleton.transGen_refs_toCountableSkeleton_iff`,
  `Skeleton.reach_toCountableSkeleton_iff`, `Skeleton.reachSet_toCountableSkeleton` — the
  dependency relation, reachability along a nonempty path, the reach of a start (the start
  included) and the reach set agree.
* `Skeleton.isProductive_toCountableSkeleton_iff`, `Skeleton.productive_toCountableSkeleton_iff`,
  `Skeleton.prodStage_toCountableSkeleton`, `Skeleton.depth_toCountableSkeleton` — productive
  rules, the stages and productive depth agree (depth at every rule, the junk value `0` included).
* `Skeleton.component_toCountableSkeleton` — the component of a rule is the finite component.
* `Skeleton.isStay_toCountableSkeleton_iff`, `Skeleton.isExit_toCountableSkeleton_iff`,
  `Skeleton.isExitRule_toCountableSkeleton_iff`, `Skeleton.isAllExit_toCountableSkeleton_iff`,
  `Skeleton.isCyclicRule_toCountableSkeleton_iff` — stays, exits, rules with an exit, all-exit
  rules agree; a rule lies on a cycle of the countable skeleton exactly when its finite component
  is not acyclic.
* `Skeleton.CycComponent.toCountableComponent_injective`,
  `Skeleton.CycComponent.rules_toCountableComponent`,
  `Skeleton.CycComponent.toCountableComponent_eq_toComponent`,
  `Skeleton.CycComponent.exists_toCountableComponent_eq_iff` — the cyclic components enter the
  countable components injectively, with the same rules; their images are the components of the
  rules on a cycle.
* `Skeleton.boundedSpectralRadius_toCountableSkeleton` — at nonnegative rows the bounded spectral
  radius of the countable skeleton is the spectral radius of the finite mean matrix read in
  `[0, ∞]`; `Skeleton.isSubcriticalLaw_iff_boundedSpectralRadius_lt_one` — at nonnegative rows a
  law is subcritical exactly when that radius is below one.
* `Skeleton.reachesCyclic_toCountableSkeleton_iff` — a rule reaches a rule on a cycle of the
  countable skeleton exactly when it is not acyclic below.

## Modeling decisions

* **Two reachabilities.** The finite library keeps reachability from a start (reflexive,
  `Skeleton.Reach`) apart from reachability along a nonempty path (`Condensation.ReachByStep`); the
  countable `CountableSkeleton.Reach` is reflexive and is joined to the first, the transitive
  closure of the countable dependency relation to the second.
* **Rules on a cycle.** The countable skeleton names a rule on a cycle by a stay
  (`CountableSkeleton.IsCyclicRule`); the finite library names the rules whose component is not
  acyclic (`Condensation.IsAcyclicComponent`). The two are joined as an equivalence.
* **The injection of cyclic components** reads a representative rule of a cyclic component; the
  image does not depend on it (`Skeleton.CycComponent.toCountableComponent_eq_toComponent`).
* **One equation per object**, the countable object at the image on the left, as in
  `Skeleton.toCountableSkeleton`'s module.

## Scope

* Nothing here reads a charge or a share; the derivation masses and laws are read elsewhere.
* The finite statements keep their own proofs; these equations join the two roads and replace
  neither.
* The radius is joined at nonnegative rows only; the subcritical law is not asked to be proper.

## Tags

countable skeleton, finite skeleton, reach, productive, productive depth, component, stay, exit,
spectral radius
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### The dependency relation and the reach -/

/-- **The dependency relation agrees.** -/
theorem refs_toCountableSkeleton_iff {R S : V} :
    (G.toCountableSkeleton).Refs R S ↔ Condensation.Refs G R S :=
  Iff.rfl

/-- **Reachability along a nonempty path agrees.** -/
theorem transGen_refs_toCountableSkeleton_iff {R S : V} :
    Relation.TransGen (G.toCountableSkeleton).Refs R S ↔ Condensation.ReachByStep G R S :=
  Iff.rfl

/-- **Reachability from a start agrees**, the start included. -/
theorem reach_toCountableSkeleton_iff {R S : V} :
    (G.toCountableSkeleton).Reach R S ↔ G.Reach R S := by
  constructor
  · intro h
    induction h with
    | refl => exact CountFlow.UsedReaches.refl
    | tail _ hT ih =>
      obtain ⟨p, hp⟩ := hT
      exact ih.step p trivial hp
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | step _ q _ hm ih => exact ih.tail ⟨q, hm⟩

/-- **The reach of a start agrees**: the countable reach set is the finite reach as a set. -/
theorem reachSet_toCountableSkeleton (s : V) :
    (G.toCountableSkeleton).reachSet s = ↑(G.reachSet s) := by
  ext R
  rw [CountableSkeleton.mem_reachSet, Finset.mem_coe, mem_reachSet,
    reach_toCountableSkeleton_iff]

/-! ### Productive rules, stages and productive depth -/

/-- **The productive rules agree.** -/
theorem isProductive_toCountableSkeleton_iff {R : V} :
    (G.toCountableSkeleton).IsProductive R ↔ G.IsProductive R := by
  constructor
  · intro h
    induction h with
    | step p _ ih => exact .step p ih
  · intro h
    induction h with
    | step p _ ih => exact .step p ih

/-- **Productivity agrees.** -/
theorem productive_toCountableSkeleton_iff :
    (G.toCountableSkeleton).Productive ↔ G.Productive :=
  forall_congr' fun _ => isProductive_toCountableSkeleton_iff

/-- **The stages agree**: the zeroth stage is empty on both sides. -/
theorem prodStage_toCountableSkeleton (k : ℕ) :
    (G.toCountableSkeleton).prodStage k = G.prodStage k := by
  induction k with
  | zero =>
    ext R
    exact ⟨fun h => absurd h (Set.notMem_empty R), fun h => absurd h (Set.notMem_empty R)⟩
  | succ k ih =>
    have key : ∀ R, R ∈ (G.toCountableSkeleton).prodStage (k + 1) ↔
        ∃ p : G.Production R, ∀ S, G.mult R p S ≠ 0 → S ∈ G.prodStage k := fun R => by
      rw [CountableSkeleton.mem_prodStage_succ, ih]
      rfl
    ext R
    rw [key]
    refine ⟨fun h => Or.inr h, ?_⟩
    rintro (h | h)
    · rw [← key]
      rw [← ih] at h
      exact (G.toCountableSkeleton).prodStage_subset_succ k h
    · exact h

/-- **Productive depth agrees** at every rule, the junk value `0` off the productive
rules included. -/
theorem depth_toCountableSkeleton (R : V) :
    (G.toCountableSkeleton).depth R = G.depth R := by
  classical
  by_cases h : G.IsProductive R
  · refine le_antisymm ((G.toCountableSkeleton).depth_le ?_) (G.depth_le ?_)
    · rw [prodStage_toCountableSkeleton]
      exact G.mem_prodStage_depth h
    · rw [← prodStage_toCountableSkeleton]
      exact (G.toCountableSkeleton).mem_prodStage_depth
        ((isProductive_toCountableSkeleton_iff).mpr h)
  · have h' : ¬ ∃ k, R ∈ G.prodStage k := fun ⟨_, hk⟩ => h (G.isProductive_of_mem_prodStage hk)
    have hc : ¬ ∃ k, R ∈ (G.toCountableSkeleton).prodStage k := by
      simpa only [prodStage_toCountableSkeleton] using h'
    rw [CountableSkeleton.depth, dif_neg hc, Skeleton.depth, dif_neg h']

/-! ### Components, stays, exits, rules on a cycle -/

variable [DecidableEq V]

/-- **The component of a rule agrees**: the countable component is the finite component as a
set. -/
theorem component_toCountableSkeleton (R : V) :
    (G.toCountableSkeleton).component R = ↑(Condensation.component G R) := by
  ext S
  rw [CountableSkeleton.mem_component_iff, Finset.mem_coe, Condensation.mem_component_iff]
  change Relation.ReflTransGen (Condensation.Refs G) R S ∧
      Relation.ReflTransGen (Condensation.Refs G) S R ↔ _
  rw [Relation.reflTransGen_iff_eq_or_transGen, Relation.reflTransGen_iff_eq_or_transGen]
  constructor
  · rintro ⟨h1 | h1, h2 | h2⟩
    · exact Or.inl h1
    · exact Or.inl h1
    · exact Or.inl h2.symm
    · exact Or.inr ⟨h1, h2⟩
  · rintro (rfl | ⟨h1, h2⟩)
    · exact ⟨Or.inl rfl, Or.inl rfl⟩
    · exact ⟨Or.inr h1, Or.inr h2⟩

/-- **Stays agree.** -/
theorem isStay_toCountableSkeleton_iff {R : V} (p : G.Production R) :
    (G.toCountableSkeleton).IsStay p ↔ Condensation.IsStay G R p := by
  constructor
  · rintro ⟨S, hS, hSR⟩
    refine ⟨S, ?_, hS⟩
    rw [← Finset.mem_coe, ← component_toCountableSkeleton]
    exact ⟨Relation.ReflTransGen.single ⟨p, hS⟩, hSR⟩
  · rintro ⟨S, hmem, hS⟩
    rw [← Finset.mem_coe, ← component_toCountableSkeleton] at hmem
    exact ⟨S, hS, hmem.2⟩

/-- **Exits agree.** -/
theorem isExit_toCountableSkeleton_iff {R : V} (p : G.Production R) :
    (G.toCountableSkeleton).IsExit p ↔ Condensation.IsExit G R p :=
  (isStay_toCountableSkeleton_iff p).not

/-- **Rules with an exit agree.** -/
theorem isExitRule_toCountableSkeleton_iff {R : V} :
    (G.toCountableSkeleton).IsExitRule R ↔ Condensation.HasExit G R :=
  exists_congr fun p => isExit_toCountableSkeleton_iff p

/-- **All-exit rules agree.** -/
theorem isAllExit_toCountableSkeleton_iff {R : V} :
    (G.toCountableSkeleton).IsAllExit R ↔ Condensation.IsAllExit G R :=
  forall_congr' fun p => isExit_toCountableSkeleton_iff p

/-- **A rule lies on a cycle exactly when its finite component is not acyclic**: a rule of the
countable skeleton has a stay exactly when its finite component is not the singleton of a rule
that does not reference itself. -/
theorem isCyclicRule_toCountableSkeleton_iff {R : V} :
    (G.toCountableSkeleton).IsCyclicRule R ↔ ¬ Condensation.IsAcyclicComponent G R := by
  constructor
  · rintro ⟨p, hp⟩ ⟨hc, hnr⟩
    obtain ⟨S, hmem, hS⟩ := (isStay_toCountableSkeleton_iff p).mp hp
    rw [hc, Finset.mem_singleton] at hmem
    subst hmem
    exact hnr ⟨p, hS⟩
  · intro hac
    by_contra hno
    have hno' : ∀ (p : G.Production R) (S : V), G.mult R p S ≠ 0 →
        ¬ (G.toCountableSkeleton).Reach S R :=
      fun p S hS hSR => hno ⟨p, S, hS, hSR⟩
    refine hac ⟨?_, fun ⟨p, hp⟩ => hno' p R hp Relation.ReflTransGen.refl⟩
    ext S
    rw [Condensation.mem_component_iff, Finset.mem_singleton]
    constructor
    · rintro (h | ⟨h1, h2⟩)
      · exact h
      · obtain ⟨T, ⟨p, hp⟩, hTS⟩ := Relation.TransGen.head'_iff.mp h1
        exact absurd (hTS.trans h2.to_reflTransGen) (hno' p T hp)
    · exact Or.inl

/-! ### The cyclic components among the countable components -/

/-- **A cyclic component as a component of the countable skeleton**: the countable component of
any of its rules. -/
def CycComponent.toCountableComponent (C : G.CycComponent) :
    (G.toCountableSkeleton).Component :=
  (G.toCountableSkeleton).toComponent ((Condensation.mem_cycComponents G C.1).mp C.2).choose

/-- **The image of a cyclic component has the same rules.** -/
theorem CycComponent.rules_toCountableComponent (C : G.CycComponent) :
    (C.toCountableComponent).rules = ↑C.1 := by
  have h := ((Condensation.mem_cycComponents G C.1).mp C.2).choose_spec
  rw [CycComponent.toCountableComponent, CountableSkeleton.Component.rules_toComponent,
    component_toCountableSkeleton, h.2]

/-- **The image of a cyclic component is the countable component of each of its rules.** -/
theorem CycComponent.toCountableComponent_eq_toComponent (C : G.CycComponent)
    {R : V} (hR : R ∈ C.1) :
    C.toCountableComponent = (G.toCountableSkeleton).toComponent R := by
  have h : R ∈ (C.toCountableComponent).rules := by
    rw [rules_toCountableComponent]
    exact hR
  exact h.symm

/-- **Distinct cyclic components have distinct images.** -/
theorem CycComponent.toCountableComponent_injective :
    Function.Injective (CycComponent.toCountableComponent (G := G)) := fun C D h => by
  have h' := congrArg CountableSkeleton.Component.rules h
  rw [rules_toCountableComponent, rules_toCountableComponent, Finset.coe_inj] at h'
  exact Subtype.ext h'

/-- **The images are the components of the rules on a cycle**: the countable component of a rule
is the image of a cyclic component exactly when the rule lies on a cycle. -/
theorem CycComponent.exists_toCountableComponent_eq_iff (R : V) :
    (∃ C : G.CycComponent, C.toCountableComponent = (G.toCountableSkeleton).toComponent R) ↔
      (G.toCountableSkeleton).IsCyclicRule R := by
  rw [isCyclicRule_toCountableSkeleton_iff]
  constructor
  · rintro ⟨C, hC⟩
    have hR : R ∈ (C.toCountableComponent).rules := hC.symm
    rw [rules_toCountableComponent, Finset.mem_coe] at hR
    exact CensusShape.not_isAcyclicComponent_of_mem_cycComponents C.2 hR
  · intro h
    let C : G.CycComponent :=
      ⟨Condensation.component G R, (Condensation.mem_cycComponents G _).mpr ⟨R, h, rfl⟩⟩
    exact ⟨C, C.toCountableComponent_eq_toComponent (Condensation.mem_component_self G R)⟩

/-! ### The radius -/

/-- **The bounded spectral radius agrees**: at nonnegative rows, the bounded spectral radius of
the countable mean matrix is the spectral radius of the finite mean matrix read in `[0, ∞]`. -/
theorem boundedSpectralRadius_toCountableSkeleton {Q : G.ProdFun}
    (hQ : ∀ R p, 0 ≤ Q R p) :
    (G.toCountableSkeleton).boundedSpectralRadius (fun R p => ENNReal.ofReal (Q R p)) =
      ENNReal.ofReal (G.meanMatrix Q).realRadius := by
  rw [CountableSkeleton.boundedSpectralRadius, NonnegKernel.boundedSpectralRadius_eq_realRadius,
    toMatrix_meanMatrix_toCountableSkeleton hQ]
  intro i j
  rw [meanMatrix_toCountableSkeleton hQ, NonnegKernel.ofMatrix_apply]
  exact ENNReal.ofReal_ne_top

/-- **A law is subcritical exactly when the radius is below one**: at nonnegative rows, the
finite law is subcritical exactly when the bounded spectral radius of the countable skeleton at
its rows is below one. -/
theorem isSubcriticalLaw_iff_boundedSpectralRadius_lt_one {Q : G.ProdFun}
    (hQ : ∀ R p, 0 ≤ Q R p) :
    G.IsSubcriticalLaw Q ↔
      (G.toCountableSkeleton).boundedSpectralRadius (fun R p => ENNReal.ofReal (Q R p)) < 1 := by
  rw [boundedSpectralRadius_toCountableSkeleton hQ, ENNReal.ofReal_lt_one,
    Matrix.realRadius_lt_one_iff]
  rfl

end Skeleton

namespace Skeleton

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **A rule reaches a cycle exactly when it is not acyclic below**: some rule on a cycle of the
countable skeleton is reachable from `S` exactly when some rule of a cyclic component lies in the
down-closure of `S`. -/
theorem reachesCyclic_toCountableSkeleton_iff {S : V} :
    (G.toCountableSkeleton).ReachesCyclic S ↔ ¬ Condensation.IsAcyclicBelow G S := by
  unfold CountableSkeleton.ReachesCyclic Condensation.IsAcyclicBelow
  push Not
  constructor
  · rintro ⟨T, hST, hT⟩
    refine ⟨T, ?_, (isCyclicRule_toCountableSkeleton_iff).mp hT⟩
    rw [Condensation.mem_downClosure]
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp hST with h | h
    · exact Or.inl h
    · exact Or.inr ((transGen_refs_toCountableSkeleton_iff).mp h)
  · rintro ⟨T, hT, hac⟩
    refine ⟨T, ?_, (isCyclicRule_toCountableSkeleton_iff).mpr hac⟩
    rcases (Condensation.mem_downClosure G S T).mp hT with rfl | h
    · exact Relation.ReflTransGen.refl
    · exact ((transGen_refs_toCountableSkeleton_iff).mpr h).to_reflTransGen

end Skeleton

end PricedGrammars

end
