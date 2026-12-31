/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.NaturalDomain
public import PricedGrammars.Solver.ExpectedChargeCertificates
import PricedGrammars.ChargedOperator.ComponentLocality
import PricedGrammars.Classical.NonnegMatrix.BlockTriangular
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingCriterion
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingProbability
import PricedGrammars.DerivationLaw.BranchingProcess.TreeTotalInstancesBase
import PricedGrammars.Pricing.ConditionedSkeleton
import PricedGrammars.Pricing.ConditionedSubcritical
import PricedGrammars.Pricing.NaturalDomainInterior
import PricedGrammars.Pricing.NaturalDomainLines
import PricedGrammars.Pricing.SizeTargetImport
import PricedGrammars.Skeleton.ReachAcyclicDerivations

/-!
# The natural domain read component by component

On a productive skeleton preconditioned at `s`, the log-weight tables whose tree total from `s` is
finite form the natural domain `D_s`, whose interior is the safe laws. This module reads two of its
points on the components of the skeleton.

A proper, strictly positive, supercritical law `P` has `log P` in `D_s`, where it names `P`
conditioned on finishing. On a component that fails to finish with positive probability,
conditioning makes the law subcritical; on a component that finishes with probability one it leaves
the rows as they are. So `log P` is interior exactly when every component that finishes with
probability one is subcritical under `P`. On a one-rule skeleton no component of a supercritical law
finishes with probability one, and `log P` is interior.

On a linear reach `D_s` is open. For a proper, strictly positive, subcritical law `P`, the line
`β·log P` leaves the interior at the discovery exponent `β*`, so when the derivations from `s` are
infinitely many the powered sum at `β*` itself is infinite.

## Main results

* `NaturalDomain.isSubcriticalLaw_extinctionDualRows_iff` — on a productive skeleton, at a proper,
  strictly positive law `P`, the conditioned rows are subcritical exactly when every component on
  which the finishing probability is one is subcritical under `P`.
* `NaturalDomain.shareLogits_mem_interior_iff` — on a productive skeleton preconditioned at `s`, at
  a proper, strictly positive law `P`, `log P` lies in the interior of `D_s` exactly in that case.
* `NaturalDomain.shareLogits_mem_interior_of_subsingleton` — on a one-rule skeleton, a proper,
  strictly positive, supercritical law `P` has `log P` in the interior.
* `NaturalDomain.poweredSum_discoveryExponent_eq_top_of_linear` — on a productive skeleton
  preconditioned at `s`, at a proper, strictly positive, subcritical law `P`, when no rule reached
  from `s` lies in a branching component and `s` has infinitely many derivations, `Y_{β*}(s) = ∞`.

## Modeling decisions

* The finishing probabilities are `Skeleton.extinctionVector P`; a component is
  `Condensation.component G R` and its radius `Matrix.componentRadius`, the spectral radius of the
  block of the mean matrix (zero at an acyclic component).
* On a productive skeleton under strictly positive rows every finishing probability is positive, so
  the conditioned rows are read on the whole skeleton and no production is dropped.

## Scope

Nothing is said here of the powered sum at `β*` on a branching reach. The conditioned law on a
skeleton with rules that never finish is
`Skeleton.isSubcriticalLaw_precondition_extinctionDualRows_iff`.

## Tags

natural domain, supercritical law, conditioned law, component, discovery exponent, linear reach
-/

@[expose] public section

open Filter Topology Matrix
open scoped ENNReal BigOperators

namespace PricedGrammars

namespace NaturalDomain

open Skeleton DerivationLaw BranchingGap DualWeights

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {P : G.ProdFun}

/-- On a component the finishing probabilities are all one or all below one. Here `P` is a proper,
strictly positive law. -/
theorem extinctionVector_component_eq_one_or_lt_one (hP : G.IsProperLaw P)
    (hpos : G.IsPositiveLaw P) (R : V) :
    (∀ T ∈ Condensation.component G R, G.extinctionVector P T = 1) ∨
      ∀ T ∈ Condensation.component G R, G.extinctionVector P T < 1 := by
  by_cases h : ∃ T ∈ Condensation.component G R, G.extinctionVector P T = 1
  · obtain ⟨T, hT, hT1⟩ := h
    left
    intro U hU
    exact extinctionVector_eq_one_of_reach hP hpos
      (((Condensation.mem_component_iff_reach_and_reach G).1 hT).2.trans
        ((Condensation.mem_component_iff_reach_and_reach G).1 hU).1) hT1
  · push Not at h
    right
    intro T hT
    exact lt_of_le_of_ne (extinctionVector_mem_Icc hP T).2 (h T hT)

/-- **Where finishing is certain the conditioned rows are the rows**: on a component where the
finishing probability is one the blocks of the two mean matrices coincide. Here `P` is proper and
strictly positive. -/
theorem blockOn_meanMatrix_extinctionDualRows_eq (hP : G.IsProperLaw P) (hpos : G.IsPositiveLaw P)
    {R : V} (h1 : ∀ T ∈ Condensation.component G R, G.extinctionVector P T = 1) :
    (G.meanMatrix (G.extinctionDualRows P)).blockOn (Condensation.component G R : Set V) =
      (G.meanMatrix P).blockOn (Condensation.component G R : Set V) := by
  ext i j
  by_cases hi : i ∈ (Condensation.component G R : Set V)
  · by_cases hj : j ∈ (Condensation.component G R : Set V)
    · rw [blockOn_of_mem hi hj, blockOn_of_mem hi hj, meanMatrix_apply, meanMatrix_apply]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hq := h1 i (Finset.mem_coe.1 hi)
      rw [extinctionDualRows_apply, prod_eq_one_of_extinctionVector_eq_one hP hq (hpos i p), hq,
        mul_one, div_one]
    · rw [blockOn_of_notMem_right hj, blockOn_of_notMem_right hj]
  · rw [blockOn_of_notMem_left hi, blockOn_of_notMem_left hi]

/-- **When the law conditioned on finishing is subcritical**, on a productive skeleton under a
proper, strictly positive law: exactly when every component on which the finishing probability is
one is subcritical under the law. -/
theorem isSubcriticalLaw_extinctionDualRows_iff [Nonempty V] (hG : G.Productive)
    (hP : G.IsProperLaw P) (hpos : G.IsPositiveLaw P) :
    G.IsSubcriticalLaw (G.extinctionDualRows P) ↔
      ∀ R : V, (∀ T ∈ Condensation.component G R, G.extinctionVector P T = 1) →
        componentRadius (G.meanMatrix P) (Condensation.component G R) < 1 := by
  have hD0 := extinctionDualRows_nonneg hP
  have hq0 := extinctionVector_pos_of_productive hG hP hpos
  constructor
  · intro hsub R h1
    rw [← ENNReal.ofReal_lt_one, Matrix.ofReal_componentRadius,
      ← blockOn_meanMatrix_extinctionDualRows_eq hP hpos h1]
    exact lt_of_le_of_lt (Matrix.spectralRadius_blockOn_le (G.meanMatrix_nonneg hD0) _) hsub
  · intro h
    refine spectralRadius_meanMatrix_lt_one_of_forall_blockOn_component _ hD0 fun R => ?_
    rcases extinctionVector_component_eq_one_or_lt_one hP hpos R with h1 | hlt
    · rw [blockOn_meanMatrix_extinctionDualRows_eq hP hpos h1, ← Matrix.ofReal_componentRadius]
      exact ENNReal.ofReal_lt_one.2 (h R h1)
    · refine spectralRadius_blockOn_dualProb_lt_one (H := G) (P := P)
        (q := G.extinctionVector P) hpos hq0 (fun S => (extinctionVector_mem_Icc hP S).2)
        (fun S => (hP.2 S).le) (extinctionVector_eq_sum hP) (fun x hx0 _ hsup => ?_) R hlt
      intro S
      refine extinctionVector_le_of_generatingMap_le hP.1 hx0 (fun T => ?_) S
      rw [generatingMap_apply]
      exact hsup T

/-- **When `log P` is an interior table.** On a productive skeleton preconditioned at `s`, at a
proper, strictly positive law `P`, the table `log P` lies in the interior of the natural domain
exactly when every component on which the finishing probability is one is subcritical under `P`. -/
theorem shareLogits_mem_interior_iff (hG : G.Productive) {s : V} (hpre : G.IsPreconditioned s)
    (hP : G.IsProperLaw P) (hpos : G.IsPositiveLaw P) :
    G.shareLogits P ∈ interior (natDomain s) ↔
      ∀ R : V, (∀ T ∈ Condensation.component G R, G.extinctionVector P T = 1) →
        componentRadius (G.meanMatrix P) (Condensation.component G R) < 1 := by
  have : Nonempty V := ⟨s⟩
  have htot : treeTotal (G.shareLogits P) s = ENNReal.ofReal (G.extinctionVector P s) := by
    rw [← treeTotal_eq_treeTotal_shareLogits hpos,
      TreeSystem.ofReal_extinctionVector_eq_treeTotal P hP s]
    rfl
  have hmem : G.shareLogits P ∈ natDomain s := by
    rw [mem_natDomain, htot]
    exact ENNReal.ofReal_ne_top
  have hrows : G.namedRows (expTable (G.shareLogits P)) = G.extinctionDualRows P := by
    rw [expTable_shareLogits hpos, ← sizeTiltRows_one_eq_extinctionDualRows hP,
      sizeTiltRows_eq_namedRows _ zero_le_one]
    simp only [one_mul]
  rw [mem_interior_natDomain_iff_isSubcriticalLaw hG hpre hmem, hrows,
    isSubcriticalLaw_extinctionDualRows_iff hG hP hpos]

/-- **On one rule a supercritical law is named by an interior table**: on a productive skeleton with
one rule, a proper, strictly positive law of radius above one has `log P` in the interior of the
natural domain. -/
theorem shareLogits_mem_interior_of_subsingleton [Subsingleton V] (hG : G.Productive) (s : V)
    (hP : G.IsProperLaw P) (hpos : G.IsPositiveLaw P)
    (hsup : 1 < Matrix.realRadius (G.meanMatrix P)) :
    G.shareLogits P ∈ interior (natDomain s) := by
  have hpre : G.IsPreconditioned s := fun R => Subsingleton.elim s R ▸ CountFlow.UsedReaches.refl
  refine (shareLogits_mem_interior_iff hG hpre hP hpos).2 fun R h => ?_
  have hlt := extinctionVector_lt_one_of_one_lt_realRadius (G := G) (s := R)
    (fun T => Subsingleton.elim R T ▸ CountFlow.UsedReaches.refl) hP hpos hsup
  exact absurd (h R (Condensation.mem_component_self G R)) hlt.ne

/-- **On a linear reach the powered sum at the discovery exponent is infinite.** On a productive
skeleton preconditioned at `s`, when no rule reached from `s` lies in a branching component and the
derivations from `s` are infinitely many, a safe law `P` has `Y_{β*}(s) = ∞`. -/
theorem poweredSum_discoveryExponent_eq_top_of_linear (hG : G.Productive) {s : V}
    (hpre : G.IsPreconditioned s)
    (hlin : ∀ R ∈ Condensation.downClosure G s, ¬ Condensation.IsBranchingComponent G R)
    [Infinite (G.Derivation s)]
    (hP : G.IsProperLaw P ∧ G.IsPositiveLaw P ∧ G.IsSubcriticalLaw P) :
    G.poweredSum P (G.discoveryExponent P s) s = ⊤ := by
  by_contra hne
  obtain ⟨hsum, -, hiff, -⟩ := natDomain_escort G hG s hpre P hP
  have hopen := (natDomain_diff_interior_eq_critical G hG s hpre).2.2 hlin
  have hmem : G.discoveryExponent P s • G.shareLogits P ∈ natDomain s := by
    rw [mem_natDomain, ← hsum]
    exact hne
  rw [← hopen.interior_eq] at hmem
  exact lt_irrefl _ ((hiff inferInstance _).1 hmem)

end NaturalDomain

end PricedGrammars
