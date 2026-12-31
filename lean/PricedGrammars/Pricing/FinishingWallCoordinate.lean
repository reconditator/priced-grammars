/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.RealRadius
public import PricedGrammars.Skeleton.ComponentStructure
public import PricedGrammars.Solver.ExpectedChargeCertificates
import PricedGrammars.Classical.Topology.InvarianceOfDomain
import PricedGrammars.Pricing.FinishingFrontier
import PricedGrammars.Pricing.NaturalDomainInterior
import PricedGrammars.Pricing.PivotCoordinates

/-!
# Coordinates of the finishing laws and the wall: invariance of domain

Let `G` be a finite skeleton and `d = Σ_R (n_R − 1)`, where `n_R` is the number of productions of
the rule `R`. Reading a law at the productions that are not pivots (the pivot coordinates
`Skeleton.pivotCoords`, one production dropped per rule) identifies the proper strictly positive
laws on `G` with an open subset of `ℝ^d`. By invariance of domain, a map from a `d`-dimensional real
normed space into these laws, continuous and injective on a neighbourhood of a point, carries that
neighbourhood onto a neighbourhood of the value. Against the topology of the finishing laws on a
productive skeleton (`Skeleton.finishing_positiveLaws_frontier`: closed, with interior the laws of
spectral radius below one, and not open at a branching component) this gives the two statements of
the module: no such map from an open set is onto the laws that finish when some rule lies in a
branching component, and a coordinate whose values are laws that finish reaches the laws of spectral
radius one only at boundary points of its domain.

## Main results

* `Skeleton.image_mem_nhds_positiveLaws_of_continuousOn_injOn` — on any finite skeleton, a map
  from a real normed space of dimension `d` into the proper strictly positive laws, continuous
  and injective on a neighbourhood `s` of `x`, carries `s` onto a neighbourhood of its value at
  `x`.
* `Skeleton.realRadius_lt_one_of_continuousOn_injOn_finishing` — on a productive
  skeleton, a map from a subset `U` of a real normed space of dimension `d`, continuous and
  injective on `U`, whose values on `U` are strictly positive proper laws that finish, sends
  every interior point of `U` to a law of spectral radius below one. No branching component is
  assumed.
* `Skeleton.not_exists_continuous_injOn_onto_finishing_positiveLaws` — on a productive
  skeleton with a rule in a branching component, no map continuous and injective on an open
  subset of a real normed space of dimension `d` carries it onto the strictly positive proper
  laws that finish.
* `Skeleton.exists_continuous_injOn_onto_finishing_positiveLaws_iff` — on a productive
  skeleton such a map exists exactly when no rule lies in a branching component.

## Modeling decisions

* A law here is a law that is read: a proper strictly positive row function, in the subtype
  `{Q : G.ProdFun // G.IsProperLaw Q ∧ G.IsPositiveLaw Q}` with the subspace topology of the
  product topology on the rows, the frame of `Skeleton.finishing_positiveLaws_frontier`. A
  coordinate is a continuous injective map into that subtype; nothing is installed in `G`.
* The coordinates of the laws are the pivot coordinates of `PricedGrammars.Pricing.PivotCoordinates`
  at an arbitrary choice of pivots: an open embedding of the proper strictly positive laws
  (`Skeleton.isOpenEmbedding_pivotCoords`) into a space of dimension `Σ_R (n_R − 1)`
  (`Skeleton.finrank_pivotCoordIdx`). The statements about coordinates of the laws do not depend
  on that choice, which is made inside the proofs.
* The domain is any finite-dimensional real normed space `E` with `finrank ℝ E = Σ_R (n_R − 1)`;
  `EuclideanSpace ℝ (Fin d)` and `Fin d → ℝ` are instances.
* "Finishes" is `∀ R, G.extinctionVector Q R = 1`; the threshold is spectral radius one,
  `(G.meanMatrix Q).realRadius = 1`.
* The rule type is finite and every rule has finitely many productions. The start rule plays no
  part, and the statements do not ask that the start reach every rule.

## Scope

* Only finite skeletons are treated; nothing is stated on infinite ones.
* In the second statement the domain must have dimension exactly `Σ_R (n_R − 1)`, the values
  must finish and the coordinate must be injective and continuous: the witnesses
  `DoublingFinishingWitness.exists_coordinate_realRadius_eq_one_of_finrank_ne`,
  `DoublingFinishingWitness.exists_coordinate_realRadius_eq_one_of_not_mapsTo_finishing`,
  `DoublingFinishingWitness.exists_coordinate_realRadius_eq_one_of_not_injOn` and
  `DoublingFinishingWitness.exists_coordinate_realRadius_eq_one_of_not_continuousOn` show that
  none of the four can be dropped.
* Laws with a zero entry are outside the space considered.
* The hypothesis that every rule is productive is that of
  `Skeleton.finishing_positiveLaws_frontier`; it is not examined here.

## Tags

invariance of domain, finishing, spectral radius, coordinate, strictly positive law
-/

@[expose] public section

noncomputable section

open Set Topology Filter Module

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **Invariance of domain for the strictly positive laws.** On a finite skeleton, a map from a
real normed space of dimension `Σ_R (n_R − 1)` into the proper strictly positive laws that is
continuous and injective on a neighbourhood `s` of `x` carries `s` onto a neighbourhood of its
value at `x`. -/
theorem image_mem_nhds_positiveLaws_of_continuousOn_injOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hE : finrank ℝ E = ∑ R, (G.n R - 1)) {s : Set E} {x : E}
    {f : E → {Q : G.ProdFun // G.IsProperLaw Q ∧ G.IsPositiveLaw Q}} (hs : s ∈ 𝓝 x)
    (hf : ContinuousOn f s) (hinj : InjOn f s) : f '' s ∈ 𝓝 (f x) := by
  let piv : G.PivotChoice := fun R ↦
    (Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero Fintype.card_ne_zero) :
      Nonempty (G.Production R)).some
  have hemb := G.isOpenEmbedding_pivotCoords piv
  have key := image_mem_nhds_of_continuousOn_injOn_of_finrank_eq
    (hE.trans (G.finrank_pivotCoordIdx piv).symm) hs (hemb.continuous.comp_continuousOn hf)
    (hemb.injective.comp_injOn hinj)
  rw [image_comp] at key
  rw [hemb.isInducing.nhds_eq_comap]
  exact ⟨_, key, (hemb.injective.preimage_image _).subset⟩

variable [DecidableEq V]

/-- **The wall enters a coordinate only at the boundary of its domain.** On a productive
skeleton, a map from a subset `U` of a real normed space of dimension `Σ_R (n_R − 1)`, continuous
and injective on `U`, whose values on `U` are strictly positive proper laws that finish, sends
every interior point of `U` to a law of spectral radius below one. -/
theorem realRadius_lt_one_of_continuousOn_injOn_finishing (hG : G.Productive)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hE : finrank ℝ E = ∑ R, (G.n R - 1)) {U : Set E}
    {f : E → {Q : G.ProdFun // G.IsProperLaw Q ∧ G.IsPositiveLaw Q}} (hf : ContinuousOn f U)
    (hinj : InjOn f U) (hmaps : MapsTo f U {Q | ∀ R, G.extinctionVector Q.1 R = 1}) :
    ∀ x ∈ interior U, (G.meanMatrix (f x).1).realRadius < 1 := by
  intro x hx
  have h := image_mem_nhds_positiveLaws_of_continuousOn_injOn hE
    (mem_interior_iff_mem_nhds.mp hx) hf hinj
  have hx' : f x ∈ interior {Q : {Q : G.ProdFun // G.IsProperLaw Q ∧ G.IsPositiveLaw Q} |
      ∀ R, G.extinctionVector Q.1 R = 1} :=
    mem_interior_iff_mem_nhds.mpr (mem_of_superset h (image_subset_iff.mpr hmaps))
  rw [interior_finishing_positiveLaws hG] at hx'
  exact hx'

/-- **No open coordinate of the finishing laws at a branching component.** On a
productive skeleton with a rule in a branching component, no map continuous and injective on an
open subset of a real normed space of dimension `Σ_R (n_R − 1)` carries it onto the strictly
positive proper laws that finish. -/
theorem not_exists_continuous_injOn_onto_finishing_positiveLaws
    (hG : G.Productive) (hbr : ∃ R, Condensation.IsBranchingComponent G R) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hE : finrank ℝ E = ∑ R, (G.n R - 1)) :
    ¬ ∃ (U : Set E) (f : E → {Q : G.ProdFun // G.IsProperLaw Q ∧ G.IsPositiveLaw Q}),
      IsOpen U ∧ ContinuousOn f U ∧ InjOn f U ∧
        f '' U = {Q | ∀ R, G.extinctionVector Q.1 R = 1} := by
  rintro ⟨U, f, hU, hf, hinj, himg⟩
  refine (isOpen_finishing_positiveLaws_iff hG).mp ?_ hbr
  rw [← himg, isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  exact image_mem_nhds_positiveLaws_of_continuousOn_injOn hE (hU.mem_nhds hx) hf hinj

/-- On a productive skeleton, a map continuous and injective on an open subset of a real
normed space of dimension `Σ_R (n_R − 1)` and onto the strictly positive proper laws that finish
exists exactly when no rule lies in a branching component. -/
theorem exists_continuous_injOn_onto_finishing_positiveLaws_iff
    (hG : G.Productive) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : finrank ℝ E = ∑ R, (G.n R - 1)) :
    (∃ (U : Set E) (f : E → {Q : G.ProdFun // G.IsProperLaw Q ∧ G.IsPositiveLaw Q}),
      IsOpen U ∧ ContinuousOn f U ∧ InjOn f U ∧
        f '' U = {Q | ∀ R, G.extinctionVector Q.1 R = 1}) ↔
      ¬ ∃ R, Condensation.IsBranchingComponent G R := by
  refine ⟨fun h hbr ↦ not_exists_continuous_injOn_onto_finishing_positiveLaws hG hbr hE h,
    fun hnbr ↦ ?_⟩
  classical
  let piv : G.PivotChoice := fun R ↦
    (Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero Fintype.card_ne_zero) :
      Nonempty (G.Production R)).some
  set φ : {Q : G.ProdFun // G.IsProperLaw Q ∧ G.IsPositiveLaw Q} → (G.PivotCoordIdx piv → ℝ) :=
    fun Q ↦ G.pivotCoords piv Q.1 with hφ
  have hemb : IsOpenEmbedding φ := G.isOpenEmbedding_pivotCoords piv
  have hall : {Q : {Q : G.ProdFun // G.IsProperLaw Q ∧ G.IsPositiveLaw Q} |
      ∀ R, G.extinctionVector Q.1 R = 1} = univ := by
    rw [finishing_positiveLaws_eq hG, eq_univ_iff_forall]
    intro Q
    exact ((Matrix.realRadius_lt_one_iff _).mpr
      (NaturalDomain.isSubcriticalLaw_of_forall_not_isBranchingComponent hG Q.2.1 Q.2.2
        fun R hR ↦ hnbr ⟨R, hR⟩)).le
  let e : E ≃L[ℝ] (G.PivotCoordIdx piv → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (hE.trans (G.finrank_pivotCoordIdx piv).symm)
  have hn : ∀ R, (0 : ℝ) < G.n R := fun R ↦ Nat.cast_pos.mpr (G.n_pos R)
  have : Nonempty {Q : G.ProdFun // G.IsProperLaw Q ∧ G.IsPositiveLaw Q} :=
    ⟨⟨fun R _ ↦ (G.n R : ℝ)⁻¹, ⟨fun R _ ↦ (inv_pos.mpr (hn R)).le, fun R ↦ by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_inv_cancel₀ (hn R).ne'⟩, fun R _ ↦ inv_pos.mpr (hn R)⟩⟩
  set g := Function.invFun φ with hg
  have hgr : ∀ v ∈ range φ, φ (g v) = v := fun v hv ↦ Function.invFun_eq hv
  refine ⟨e ⁻¹' range φ, g ∘ e, hemb.isOpen_range.preimage e.continuous, ?_, ?_, ?_⟩
  · rw [hemb.isInducing.continuousOn_iff]
    refine e.continuous.continuousOn.congr fun x hx ↦ ?_
    simp only [Function.comp_apply, hgr _ hx]
  · intro x hx y hy hxy
    have := congrArg φ hxy
    simp only [Function.comp_apply, hgr _ hx, hgr _ hy] at this
    exact e.injective this
  · rw [hall, eq_univ_iff_forall]
    intro Q
    refine ⟨e.symm (φ Q), by simp, ?_⟩
    simp only [Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply, hg]
    exact Function.leftInverse_invFun hemb.injective Q

end Skeleton

end PricedGrammars
