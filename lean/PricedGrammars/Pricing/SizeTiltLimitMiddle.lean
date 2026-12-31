/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.RealRadius
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailReducible
public import PricedGrammars.Pricing.PricingOutput
public import PricedGrammars.Skeleton.ComponentStructure
import PricedGrammars.ChargedOperator.CondensationRadius
import PricedGrammars.Classical.NonnegMatrix.ClassLinearCertificates
import PricedGrammars.Pricing.CyclicBlockRadiusClass

/-!
# Critical components, critical rules and the middle rules of a skeleton

A cyclic component whose block of the mean matrix has radius one is critical; a rule reaches a
critical component along the reference relation; a middle rule reaches one without lying in one.

## Main results

* `Skeleton.IsCriticalComponent`, `Skeleton.ReachesCritical`, `Skeleton.IsCriticalRule`,
  `Skeleton.IsMiddleRule`, `Skeleton.middleSet` — the notions.
* `Skeleton.isCriticalComponent_iff_isCriticalClass` — at a strictly positive law, the critical
  components are the critical classes of the mean matrix.
* `Skeleton.componentRadius_lt_one_or_isCriticalComponent` — at radius at most one every
  component is below one or critical.
* `Skeleton.spectralRadius_blockOn_middleSet_lt_one` — the mean matrix on the middle rules has
  spectral radius below one.

## Modeling decisions

* The middle rules are a `Finset` by classical decidability.

## Scope

A finite skeleton. The two radius statements take a nonnegative law of mean-matrix real radius at
most one, the comparison with the critical classes a strictly positive law; no properness is used.

## Tags

critical component, middle rules, spectral radius
-/

@[expose] public section

open Filter Topology
open scoped Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}


/-- **A critical component** of the table `Q`: a cyclic component `C` of `G` whose block of the mean
matrix of `Q` has radius one (`Matrix.componentRadius`). -/
def IsCriticalComponent (G : Skeleton V) (Q : G.ProdFun) (C : Finset V) : Prop :=
  C ∈ Condensation.cycComponents G ∧ (G.meanMatrix Q).componentRadius C = 1

/-- **A critical component is a critical class of the mean matrix**: at a strictly positive law the
critical components of the skeleton are the critical classes (`DepthTail.IsCriticalClass`) of its
mean matrix. -/
theorem isCriticalComponent_iff_isCriticalClass {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q)
    {C : Finset V} :
    G.IsCriticalComponent Q C ↔ DepthTail.IsCriticalClass (G.meanMatrix Q) (C : Set V) := by
  rw [IsCriticalComponent, DepthTail.IsCriticalClass, mem_cycComponents_iff_isClass_meanMatrix hQ,
    Matrix.componentRadius, Matrix.realRadius, ENNReal.toReal_eq_one_iff]

/-- **A rule reaches a critical component** of the table `Q`: some critical component of `Q` has a
rule reachable from `R` along the references, `R` itself included. -/
def ReachesCritical (G : Skeleton V) (Q : G.ProdFun) (R : V) : Prop :=
  ∃ C, IsCriticalComponent G Q C ∧ ∃ T ∈ C, Relation.ReflTransGen (Condensation.Refs G) R T

/-- A rule lies in a critical component of the table `Q`. -/
def IsCriticalRule (G : Skeleton V) (Q : G.ProdFun) (R : V) : Prop :=
  ∃ C, IsCriticalComponent G Q C ∧ R ∈ C

/-- A rule reaches a critical component of the table `Q` without lying in one. -/
def IsMiddleRule (G : Skeleton V) (Q : G.ProdFun) (R : V) : Prop :=
  G.ReachesCritical Q R ∧ ¬ G.IsCriticalRule Q R

open Classical in
/-- The middle rules as a finset. -/
noncomputable def middleSet (G : Skeleton V) (Q : G.ProdFun) : Finset V :=
  Finset.univ.filter (G.IsMiddleRule Q)

theorem mem_middleSet {Q : G.ProdFun} {R : V} : R ∈ G.middleSet Q ↔ G.IsMiddleRule Q R := by
  classical
  simp [middleSet]

/-- A critical rule reaches a critical component. -/
theorem IsCriticalRule.reachesCritical {Q : G.ProdFun} {R : V} (h : G.IsCriticalRule Q R) :
    G.ReachesCritical Q R :=
  let ⟨C, hC, hR⟩ := h
  ⟨C, hC, R, hR, Relation.ReflTransGen.refl⟩

/-- A critical component is the component of each of its rules. -/
theorem IsCriticalComponent.component_eq {Q : G.ProdFun} {C : Finset V}
    (hC : IsCriticalComponent G Q C) {R : V} (hR : R ∈ C) :
    Condensation.component G R = C :=
  CensusShape.component_eq_of_mem_cycComponents hC.1 hR

/-- **Every component has radius below one or is critical.** At a nonnegative law of mean-matrix
radius at most one, the block of a component is below one unless the component is critical. -/
theorem componentRadius_lt_one_or_isCriticalComponent {Q : G.ProdFun}
    (hQ : ∀ R p, 0 ≤ Q R p) (hcrit : (G.meanMatrix Q).realRadius ≤ 1) (x : V) :
    (G.meanMatrix Q).componentRadius (Condensation.component G x) < 1 ∨
      IsCriticalComponent G Q (Condensation.component G x) := by
  by_cases hcyc : Condensation.component G x ∈ Condensation.cycComponents G
  · have hle := Matrix.componentRadius_le_realRadius (G.meanMatrix_nonneg hQ)
      (Condensation.component G x)
    rcases (hle.trans hcrit).lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨hcyc, h⟩
  · left
    have hac : Condensation.IsAcyclicComponent G x := by
      by_contra hn
      exact hcyc ((Condensation.mem_cycComponents G _).2 ⟨x, hn, rfl⟩)
    rw [Matrix.componentRadius_lt_one_iff_exists_gap (G.meanMatrix_nonneg hQ)]
    refine ⟨fun _ => 1, fun _ _ => zero_le_one, fun i hi => ?_⟩
    rw [hac.1, Finset.mem_singleton] at hi
    subst hi
    rw [hac.1, Finset.sum_singleton]
    have : G.meanMatrix Q i i = 0 := by
      rw [G.meanMatrix_apply]
      refine Finset.sum_eq_zero fun p _ => ?_
      by_contra hne
      exact hac.2 ⟨p, fun h => hne (by simp [h])⟩
    simp [this]


/-- **The mean matrix on the middle rules has spectral radius below one.** Every strongly connected
class of the block lies in one component, which is below one or critical, and a critical component
has no middle rule. Here `Q` is nonnegative and `ρ(M_Q) ≤ 1`. -/
theorem spectralRadius_blockOn_middleSet_lt_one [Nonempty V] {Q : G.ProdFun}
    (hQ : ∀ R p, 0 ≤ Q R p) (hcrit : (G.meanMatrix Q).realRadius ≤ 1) :
    spectralRadius ℂ (((G.meanMatrix Q).blockOn (↑(G.middleSet Q) : Set V)).map Complex.ofReal)
      < 1 := by
  classical
  have hM := G.meanMatrix_nonneg hQ
  have hA := Matrix.blockOn_nonneg hM (↑(G.middleSet Q) : Set V)
  rw [Matrix.spectralRadius_eq_iSup_condensationClass hA]
  obtain ⟨x₀, hx₀⟩ := Finite.exists_max fun x => spectralRadius ℂ
    ((((G.meanMatrix Q).blockOn (↑(G.middleSet Q) : Set V)).blockOn
      (Matrix.condensationClass ((G.meanMatrix Q).blockOn (↑(G.middleSet Q) : Set V)) x)).map
        Complex.ofReal)
  refine lt_of_le_of_lt (iSup_le hx₀) ?_
  set A' := (G.meanMatrix Q).blockOn (↑(G.middleSet Q) : Set V) with hA'
  set cls := Matrix.condensationClass A' x₀ with hcls
  have hsub : cls ⊆ (↑(Condensation.component G x₀) : Set V) :=
    PoweredDivergence.sccClass_subset_component hQ hA
      (fun i j => Matrix.blockOn_le hM _ i j) x₀
  set D := Condensation.component G x₀ with hD
  set E : Finset V := (G.middleSet Q).filter (· ∈ D) with hE
  have hsubE : (↑(G.middleSet Q) : Set V) ∩ cls ⊆ ↑E := by
    intro y hy
    simp only [hE, Finset.coe_filter, Set.mem_ofPred_eq]
    exact ⟨hy.1, hsub hy.2⟩
  have h1 : spectralRadius ℂ ((A'.blockOn cls).map Complex.ofReal)
      ≤ spectralRadius ℂ (((G.meanMatrix Q).blockOn (↑E : Set V)).map Complex.ofReal) := by
    rw [hA', Matrix.blockOn_blockOn]
    exact Matrix.spectralRadius_blockOn_le_of_subset hM hsubE
  refine lt_of_le_of_lt h1 ?_
  rcases componentRadius_lt_one_or_isCriticalComponent hQ hcrit x₀ with h | h
  · have hED : (↑E : Set V) ⊆ ↑D := fun y hy => by
      simp only [hE, Finset.coe_filter, Set.mem_ofPred_eq] at hy
      exact hy.2
    refine lt_of_le_of_lt (Matrix.spectralRadius_blockOn_le_of_subset hM hED) ?_
    rw [← Matrix.ofReal_componentRadius]
    exact ENNReal.ofReal_lt_one.2 h
  · have hE0 : E = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun y hy => ?_
      simp only [hE, Finset.mem_filter, mem_middleSet] at hy
      exact hy.1.2 ⟨D, h, hy.2⟩
    rw [hE0, Finset.coe_empty, Matrix.blockOn_empty]
    simp

end Skeleton

end PricedGrammars
