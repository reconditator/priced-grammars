/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.Classical.NonnegMatrix.RealRadius
public import PricedGrammars.Skeleton.ComponentStructure
public import PricedGrammars.Solver.ExpectedChargeCertificates
import PricedGrammars.Classical.NonnegMatrix.Perron
import PricedGrammars.Classical.NonnegMatrix.RealRadiusContinuity
import PricedGrammars.Classical.NonnegMatrix.SpectralContinuity
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalLawExistence
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingCriterion
import PricedGrammars.DerivationLaw.Entropy.RadiusTargetEntropy
import PricedGrammars.DerivationLaw.Enumeration.DerivationCountAcyclic
import PricedGrammars.Pricing.CyclicBlockRadius
import PricedGrammars.Pricing.NaturalDomainInterior
import PricedGrammars.Pricing.PoleLimit

/-!
# Strictly positive finishing laws on a productive skeleton: the frontier is spectral radius one

Let `G` be a finite skeleton on which every rule is productive. Among the proper,
strictly positive laws on `G` (with the topology of the rows, the product topology on
`G.ProdFun`), the laws under which a derivation finishes almost surely from every rule form a
closed set whose interior is the set of laws of spectral radius below one and whose frontier is
the set of laws of spectral radius exactly one. That frontier is nonempty, and the finishing set
fails to be open, exactly when the skeleton has a branching component.

## Main results

* `Skeleton.mem_closure_setOf_realRadius_lt` — at a proper strictly positive law, on a productive
  skeleton with a cyclic component, laws of strictly larger spectral radius come
  arbitrarily near: the spectral radius has no local maximum on the strictly positive laws.
* `Skeleton.isClosed_finishing_positiveLaws`,
  `Skeleton.interior_finishing_positiveLaws`, `Skeleton.frontier_finishing_positiveLaws` — on
  the strictly positive proper laws (productive): the finishing laws are closed, their
  interior is `ρ(M_Q) < 1`, their frontier is `ρ(M_Q) = 1`.
* `Skeleton.frontier_finishing_positiveLaws_nonempty_iff`,
  `Skeleton.isOpen_finishing_positiveLaws_iff` — the frontier is nonempty, and the finishing set
  is not open, exactly when some rule lies in a branching component.
* `Skeleton.finishing_positiveLaws_frontier` — the five statements together.

## Modeling decisions

* A law is a proper row function `Q : G.ProdFun` (`Skeleton.IsProperLaw`); strictly positive is
  `Skeleton.IsPositiveLaw`. The space of strictly positive laws is the subtype of `G.ProdFun`
  they form, with the subspace topology of the product topology on the rows; interior, closure
  and frontier are read in that subtype, so the boundary of the simplex of rows (laws with a zero
  entry) plays no part.
* "Finishes" is `∀ R, G.extinctionVector Q R = 1`: a derivation from every rule finishes almost
  surely. Under preconditioning at a start `s` this is equivalent to finishing from `s`
  (`Skeleton.finishing_criterion`).
* The spectral radius is `Matrix.realRadius` of the mean matrix.

## Scope

* The rule type is finite. The countable form is not stated here.
* That on a productive skeleton with a rule in a branching component no map
  continuous and injective on an open subset of a real normed space of dimension
  `Σ_R (n_R − 1)` carries it onto the finishing strictly positive laws is not stated here; it is
  `Skeleton.not_exists_continuous_injOn_onto_finishing_positiveLaws` (invariance of domain).
  What is proved here is the topological fact it rests on: the finishing set is closed, not
  open when a branching component exists, with frontier the laws of spectral radius one.
* The laws with a zero entry are outside the space considered.

## Tags

spectral radius, finishing, frontier, interior, critical law, strictly positive law
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The spectral radius has no local maximum on the strictly positive laws**: on a
productive skeleton with a cyclic component, every proper strictly positive law is a limit of
proper strictly positive laws of strictly larger spectral radius. -/
theorem mem_closure_setOf_realRadius_lt (hG : G.Productive) {Q : G.ProdFun}
    (hQp : G.IsProperLaw Q) (hQ : G.IsPositiveLaw Q)
    (hcyc : (Condensation.cycComponents G).Nonempty) :
    Q ∈ closure {P : G.ProdFun | G.IsProperLaw P ∧ G.IsPositiveLaw P ∧
      (G.meanMatrix Q).realRadius < (G.meanMatrix P).realRadius} := by
  classical
  obtain ⟨C, hC, hCrad⟩ := exists_mem_cycComponents_componentRadius_eq_realRadius hQ hcyc
  obtain ⟨R₀, hR₀⟩ := PoweredComponent.nonempty_of_mem_cycComponents hC
  have hR₀C : R₀ ∈ C := hR₀
  obtain ⟨R', hR'mem, p₀, hexit⟩ := Condensation.exists_isExit_of_productive G hG R₀
  rw [CensusShape.component_eq_of_mem_cycComponents hC hR₀C] at hR'mem
  have hcompR' : Condensation.component G R' = C :=
    CensusShape.component_eq_of_mem_cycComponents hC hR'mem
  have hp₀ : ∀ b ∈ C, G.mult R' p₀ b = 0 := by
    intro b hb
    by_contra hne
    exact hexit ⟨b, hcompR' ▸ hb, hne⟩
  obtain ⟨p₁, S₁, hS₁, hp₁⟩ := PoweredComponent.exists_stay_of_mem_cycComponents hC hR'mem
  have hp₀₁ : p₀ ≠ p₁ := fun h => hp₁ (h ▸ hp₀ S₁ hS₁)
  -- the direction: move mass from `p₀` to `p₁` at `R'`
  set D : G.ProdFun := fun R p => if h : R = R' then
    (if (h ▸ p : G.Production R') = p₁ then 1 else 0) -
      (if (h ▸ p : G.Production R') = p₀ then 1 else 0) else 0 with hDdef
  have hDne : ∀ R, R ≠ R' → ∀ p, D R p = 0 := fun R hR p => by simp [hDdef, hR]
  have hD' : ∀ p, D R' p = (if p = p₁ then 1 else 0) - (if p = p₀ then 1 else 0) := fun p => by
    simp [hDdef]
  have hDsum : ∀ R, ∑ p, D R p = 0 := fun R => by
    by_cases hR : R = R'
    · subst hR
      simp only [hD', Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
        sub_self]
    · simp [hDne R hR]
  set P : ℝ → G.ProdFun := fun ε R p => Q R p + ε * D R p with hPdef
  have hM : ∀ ε a b, G.meanMatrix (P ε) a b =
      G.meanMatrix Q a b + ε * ∑ p, D a p * (G.mult a p b : ℝ) := fun ε a b => by
    simp only [meanMatrix_apply, hPdef, add_mul, Finset.sum_add_distrib, Finset.mul_sum,
      mul_assoc]
  have hMR' : ∀ b, ∑ p, D R' p * (G.mult R' p b : ℝ) =
      (G.mult R' p₁ b : ℝ) - (G.mult R' p₀ b : ℝ) := fun b => by
    simp only [hD', sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have htend : Tendsto P (𝓝[>] 0) (𝓝 Q) := by
    have hc : Continuous P := by
      refine continuous_pi fun R => continuous_pi fun p => ?_
      exact continuous_const.add (continuous_id.mul continuous_const)
    have h0 : P 0 = Q := by funext R p; simp [hPdef]
    exact h0 ▸ (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsGT (hQ R' p₀)] with ε hε
  obtain ⟨hε0, hεQ⟩ := hε
  have hPpos : G.IsPositiveLaw (P ε) := fun R p => by
    change 0 < Q R p + ε * D R p
    by_cases hR : R = R'
    · subst hR
      rw [hD']
      by_cases h₀ : p = p₀
      · subst h₀
        rw [if_neg hp₀₁, if_pos rfl]
        linarith
      · rw [if_neg h₀]
        have : 0 ≤ ε * ((if p = p₁ then 1 else 0) - 0 : ℝ) := by
          split_ifs <;> nlinarith
        linarith [hQ R p]
    · rw [hDne R hR, mul_zero, add_zero]
      exact hQ R p
  refine ⟨⟨fun R p => (hPpos R p).le, fun R => ?_⟩, hPpos, ?_⟩
  · change ∑ p, (Q R p + ε * D R p) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hDsum, mul_zero, add_zero]
    exact hQp.2 R
  -- compare the blocks on `C`
  set A := (G.meanMatrix Q).submatrix (fun x : ↥(C : Set V) => (x : V))
    (fun x : ↥(C : Set V) => (x : V)) with hA
  set B := (G.meanMatrix (P ε)).submatrix (fun x : ↥(C : Set V) => (x : V))
    (fun x : ↥(C : Set V) => (x : V)) with hB
  have hAirr : A.IsIrreducible := isIrreducible_submatrix_meanMatrix hQ hC
  have hle : ∀ a b, A a b ≤ B a b := fun a b => by
    simp only [hA, hB, Matrix.submatrix_apply, hM]
    by_cases ha : (a : V) = R'
    · rw [ha, hMR', hp₀ b b.2, Nat.cast_zero, sub_zero]
      have := mul_nonneg hε0.le (Nat.cast_nonneg (α := ℝ) (G.mult R' p₁ b))
      linarith
    · simp [hDne _ ha]
  have hlt : A ⟨R', hR'mem⟩ ⟨S₁, hS₁⟩ < B ⟨R', hR'mem⟩ ⟨S₁, hS₁⟩ := by
    simp only [hA, hB, Matrix.submatrix_apply, hM, hMR', hp₀ S₁ hS₁, Nat.cast_zero, sub_zero]
    have : (0 : ℝ) < G.mult R' p₁ S₁ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp₁)
    have := mul_pos hε0 this
    linarith
  have hAB := Matrix.spectralRadius_lt_of_entrywise_lt hAirr hle hlt
  have hBle : spectralRadius ℂ (B.map Complex.ofReal) ≤
      spectralRadius ℂ ((G.meanMatrix (P ε)).map Complex.ofReal) := by
    have : Nonempty ↥(C : Set V) := ⟨⟨R', hR'mem⟩⟩
    exact Matrix.spectralRadius_submatrix_le (G.meanMatrix_nonneg fun R p => (hPpos R p).le)
      Subtype.val_injective
  have hArad : A.realRadius = (G.meanMatrix Q).realRadius := by
    rw [← hCrad]
    have hcr := Matrix.componentRadius_eq_of_equiv (G.meanMatrix Q) A C
      (Finset.univ : Finset ↥(C : Set V))
      { toFun := fun i => ⟨⟨i.1, i.2⟩, Finset.mem_univ _⟩
        invFun := fun i => ⟨i.1.1, i.1.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl } (fun _ _ => rfl)
    rw [← hcr, Matrix.componentRadius_eq, Finset.coe_univ, Matrix.blockOn_univ]
  rw [← hArad]
  unfold Matrix.realRadius
  exact (ENNReal.toReal_lt_toReal (Matrix.spectralRadius_map_ofReal_ne_top A)
    (Matrix.spectralRadius_map_ofReal_ne_top _)).mpr (hAB.trans_le hBle)

/-- The spectral radius of the mean matrix is continuous in the rows. -/
theorem continuous_realRadius_meanMatrix :
    Continuous fun Q : G.ProdFun => (G.meanMatrix Q).realRadius := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact continuous_of_const fun Q P => by
      rw [Subsingleton.elim (G.meanMatrix Q) (G.meanMatrix P)]
  · exact Matrix.continuous_toReal_spectralRadius_real.comp continuous_meanMatrix

/-- On the strictly positive proper laws of a productive skeleton, the finishing laws
are the laws of spectral radius at most one. -/
theorem finishing_positiveLaws_eq (hG : G.Productive) :
    {Q : {Q : G.ProdFun // G.IsProperLaw Q ∧ G.IsPositiveLaw Q} |
        ∀ R, G.extinctionVector Q.1 R = 1} =
      {Q | (G.meanMatrix Q.1).realRadius ≤ 1} :=
  Set.ext fun Q => forall_extinctionVector_eq_one_iff hG Q.2.1 Q.2.2

omit [DecidableEq V] in
/-- **The finishing laws are closed** among the strictly positive proper laws of a
productive skeleton. -/
theorem isClosed_finishing_positiveLaws (hG : G.Productive) :
    IsClosed {Q : {Q : G.ProdFun // G.IsProperLaw Q ∧ G.IsPositiveLaw Q} |
      ∀ R, G.extinctionVector Q.1 R = 1} := by
  classical
  rw [finishing_positiveLaws_eq hG]
  exact isClosed_le (continuous_realRadius_meanMatrix.comp continuous_subtype_val)
    continuous_const

/-- **The interior of the finishing laws is the subcritical laws**: among the strictly positive
proper laws of a productive skeleton, a law is interior to the finishing laws exactly
when its spectral radius is below one. -/
theorem interior_finishing_positiveLaws (hG : G.Productive) :
    interior {Q : {Q : G.ProdFun // G.IsProperLaw Q ∧ G.IsPositiveLaw Q} |
        ∀ R, G.extinctionVector Q.1 R = 1} =
      {Q | (G.meanMatrix Q.1).realRadius < 1} := by
  rw [finishing_positiveLaws_eq hG]
  have hf : Continuous fun Q : {Q : G.ProdFun // G.IsProperLaw Q ∧ G.IsPositiveLaw Q} =>
      (G.meanMatrix Q.1).realRadius := continuous_realRadius_meanMatrix.comp continuous_subtype_val
  refine Set.Subset.antisymm (fun Q hQ => ?_)
    (interior_maximal (fun _ hQ => by rw [Set.mem_ofPred_eq] at hQ ⊢; exact hQ.le)
      (isOpen_lt hf continuous_const))
  by_contra hlt
  have hle : (G.meanMatrix Q.1).realRadius ≤ 1 := by
    have h := interior_subset hQ
    rwa [Set.mem_ofPred_eq] at h
  have heq : (G.meanMatrix Q.1).realRadius = 1 := le_antisymm hle (not_lt.mp hlt)
  have hcyc : (Condensation.cycComponents G).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [realRadius_meanMatrix_eq_zero_of_cycComponents_eq_empty
      (fun R p => (Q.2.2 R p).le) h] at heq
    exact zero_ne_one heq
  have hcl := mem_closure_setOf_realRadius_lt hG Q.2.1 Q.2.2 hcyc
  have hcl' : Q ∈ closure {P : {Q : G.ProdFun // G.IsProperLaw Q ∧ G.IsPositiveLaw Q} |
      (G.meanMatrix Q.1).realRadius < (G.meanMatrix P.1).realRadius} := by
    rw [closure_subtype]
    convert hcl using 2
    ext P
    constructor
    · rintro ⟨P', hP', rfl⟩
      exact ⟨P'.2.1, P'.2.2, hP'⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨P, h1, h2⟩, h3, rfl⟩
  obtain ⟨P, hPint, hPlt⟩ := mem_closure_iff_nhds.mp hcl' _ (isOpen_interior.mem_nhds hQ)
  have : (G.meanMatrix P.1).realRadius ≤ 1 := by
    have h := interior_subset hPint
    rwa [Set.mem_ofPred_eq] at h
  linarith [hPlt.trans_le this, heq]

/-- **The laws at spectral radius one are the frontier of the finishing laws**: among the strictly
positive proper laws of a productive skeleton, the frontier of the finishing laws is
the set of laws whose mean matrix has spectral radius exactly one. -/
theorem frontier_finishing_positiveLaws (hG : G.Productive) :
    frontier {Q : {Q : G.ProdFun // G.IsProperLaw Q ∧ G.IsPositiveLaw Q} |
        ∀ R, G.extinctionVector Q.1 R = 1} =
      {Q | (G.meanMatrix Q.1).realRadius = 1} := by
  rw [frontier, (isClosed_finishing_positiveLaws hG).closure_eq,
    interior_finishing_positiveLaws hG, finishing_positiveLaws_eq hG]
  ext Q
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_lt]
  exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

/-- **The frontier is nonempty exactly at a branching component**: on a productive
skeleton, some strictly positive proper law has spectral radius one exactly when some rule lies
in a branching component. -/
theorem frontier_finishing_positiveLaws_nonempty_iff (hG : G.Productive) :
    (frontier {Q : {Q : G.ProdFun // G.IsProperLaw Q ∧ G.IsPositiveLaw Q} |
        ∀ R, G.extinctionVector Q.1 R = 1}).Nonempty ↔
      ∃ R, Condensation.IsBranchingComponent G R := by
  rw [frontier_finishing_positiveLaws hG]
  constructor
  · rintro ⟨Q, hQ⟩
    by_contra hb
    push Not at hb
    have h := NaturalDomain.isSubcriticalLaw_of_forall_not_isBranchingComponent hG Q.2.1
      Q.2.2 hb
    have h' := (Matrix.realRadius_lt_one_iff _).mpr h
    rw [Set.mem_ofPred_eq] at hQ
    linarith
  · intro hb
    obtain ⟨⟨Q, hQp, hQ, hρ⟩, -⟩ := exists_critical_and_supercritical_of_isBranchingComponent
      hG hb
    exact ⟨⟨Q, hQp, hQ⟩, hρ⟩

/-- **The finishing laws are open exactly without a branching component**: on a
productive skeleton, the finishing laws are an open set of strictly positive proper laws exactly
when no rule lies in a branching component (and then every strictly positive proper law
finishes). -/
theorem isOpen_finishing_positiveLaws_iff (hG : G.Productive) :
    IsOpen {Q : {Q : G.ProdFun // G.IsProperLaw Q ∧ G.IsPositiveLaw Q} |
        ∀ R, G.extinctionVector Q.1 R = 1} ↔
      ¬ ∃ R, Condensation.IsBranchingComponent G R := by
  rw [← frontier_finishing_positiveLaws_nonempty_iff hG, Set.not_nonempty_iff_eq_empty]
  constructor
  · intro ho
    exact (IsClopen.frontier_eq ⟨isClosed_finishing_positiveLaws hG, ho⟩)
  · intro he
    rw [← interior_eq_iff_isOpen, interior_finishing_positiveLaws hG,
      finishing_positiveLaws_eq hG]
    ext Q
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun h => h.le, fun h => lt_of_le_of_ne h fun h1 => ?_⟩
    have : Q ∈ frontier {Q : {Q : G.ProdFun // G.IsProperLaw Q ∧ G.IsPositiveLaw Q} |
        ∀ R, G.extinctionVector Q.1 R = 1} := by
      rw [frontier_finishing_positiveLaws hG]
      exact h1
    rw [he] at this
    exact this

/-- **The laws at spectral radius one sit on the frontier of the finishing laws.** On a
productive skeleton, among the strictly positive proper laws (subspace topology of the
rows): the finishing laws are the laws of spectral radius at most one, they form a closed set,
its interior is the laws of spectral radius below one, its frontier the laws of spectral radius
exactly one; that frontier is nonempty, and the finishing set is not open, exactly when some
rule lies in a branching component. -/
theorem finishing_positiveLaws_frontier (hG : G.Productive) :
    {Q : {Q : G.ProdFun // G.IsProperLaw Q ∧ G.IsPositiveLaw Q} |
        ∀ R, G.extinctionVector Q.1 R = 1} = {Q | (G.meanMatrix Q.1).realRadius ≤ 1} ∧
    IsClosed {Q : {Q : G.ProdFun // G.IsProperLaw Q ∧ G.IsPositiveLaw Q} |
        ∀ R, G.extinctionVector Q.1 R = 1} ∧
    interior {Q : {Q : G.ProdFun // G.IsProperLaw Q ∧ G.IsPositiveLaw Q} |
        ∀ R, G.extinctionVector Q.1 R = 1} = {Q | (G.meanMatrix Q.1).realRadius < 1} ∧
    frontier {Q : {Q : G.ProdFun // G.IsProperLaw Q ∧ G.IsPositiveLaw Q} |
        ∀ R, G.extinctionVector Q.1 R = 1} = {Q | (G.meanMatrix Q.1).realRadius = 1} ∧
    ((frontier {Q : {Q : G.ProdFun // G.IsProperLaw Q ∧ G.IsPositiveLaw Q} |
        ∀ R, G.extinctionVector Q.1 R = 1}).Nonempty ↔
      ∃ R, Condensation.IsBranchingComponent G R) ∧
    (IsOpen {Q : {Q : G.ProdFun // G.IsProperLaw Q ∧ G.IsPositiveLaw Q} |
        ∀ R, G.extinctionVector Q.1 R = 1} ↔ ¬ ∃ R, Condensation.IsBranchingComponent G R) :=
  ⟨finishing_positiveLaws_eq hG, isClosed_finishing_positiveLaws hG,
    interior_finishing_positiveLaws hG, frontier_finishing_positiveLaws hG,
    frontier_finishing_positiveLaws_nonempty_iff hG, isOpen_finishing_positiveLaws_iff hG⟩

end Skeleton

end PricedGrammars
