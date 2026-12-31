/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.RealRadius
public import PricedGrammars.Pricing.PricingOutput
public import PricedGrammars.Skeleton.ReferenceComponents
import PricedGrammars.ChargedOperator.CondensationRadius
import PricedGrammars.Classical.NonnegMatrix.BlockTriangular
import PricedGrammars.Pricing.ChargedCertificate
import PricedGrammars.Pricing.ChargedChartBijection

/-!
# The cut skeleton's radius, and the chart it carries

The cut skeleton deletes every reference that leaves a rule's component of the dependency graph.
This file shows that the deletion is invisible to the spectral radius of a mean matrix, and
draws the consequence for the chart.

A nonnegative assignment's mean matrix is block triangular in the condensation order, and every
strongly connected block of it lies inside one component of the dependency graph. So the radius of
the mean matrix is the supremum, over the rules, of the radii of the component blocks. The cut
skeleton's mean matrix has exactly those component blocks — inside a component the multiplicities
are untouched — and its own strongly connected blocks lie inside the same components, so its radius
is the same supremum. Cutting therefore preserves the radius, hence subcriticality; and, on a
productive skeleton, the chart of the cut skeleton at a positive charge, which is
already known to be a bijection from share vectors onto the cut's proper positive subcritical laws,
is a bijection onto the *skeleton's* proper positive subcritical laws.

## Main results

* `Skeleton.spectralRadius_meanMatrix_cutGraph_eq_iSup_blockOn_component` — the radius of the
  cut's nonnegative mean matrix is the supremum of the component blocks' radii.
* `Skeleton.spectralRadius_meanMatrix_cutGraph_eq` — **cutting preserves the radius.**
* `Skeleton.isSubcriticalLaw_cutGraph_iff`, `Skeleton.properLaws_cutGraph_eq` — hence
  the cut's proper, strictly positive, subcritical laws are the skeleton's.
* `Skeleton.realRadius_meanMatrix_cutGraph_eq` — the real radius of a mean matrix is the
  cut skeleton's.
* `Skeleton.bijOn_chart_cutGraph` — on a productive skeleton, the chart of the
  cut skeleton at a positive charge is a bijection from the share vectors onto the skeleton's
  proper, strictly positive, subcritical laws.
* That a nonnegative subcritical law on the grammar is subcritical on its skeleton chosen by the cut
  flag, `Skeleton.isSubcriticalLaw_cutIf`, is in
  `PricedGrammars.Sweep.CutSkeletonLaw`.

## Modeling decisions

* **The components are the skeleton's, not the cut's.** Every block statement is indexed by
  `Condensation.component G R`. The cut's own components are contained in them
  (`Condensation.component_cutGraph_subset`), which is all the condensation route needs; that the
  two
  families in fact coincide is not used and not claimed.
* **The blocks are indexed by rules, not by components.** `⨆ R : V` repeats each component once per
  member, which changes no supremum and needs neither a quotient nor a choice of representative.
* **The empty rule type is carried explicitly.** The condensation route is stated on a nonempty
  index type; with no rules at all both mean matrices are the unique matrix, the spectrum is empty
  and every radius is `0`, so that cutting preserves the radius without a nonemptiness hypothesis.
* **Nonnegativity is the only hypothesis on the assignment.** No radius statement reads row
  normalisation, strict positivity or a charge; `Skeleton.properLaws_cutGraph_eq` reads
  properness only through its nonnegativity clause.
* **The real radius is `ENNReal.toReal` of the extended one.** Nothing is claimed about
  `Matrix.realRadius` at an infinite radius, which cannot occur for a matrix over a finite rule
  type.

## Scope

Only the radius and the chart. Nothing here says that the components of the cut skeleton equal the
components of the skeleton, that the cut's mean matrix is block diagonal as a matrix identity, that
the supremum over components is attained at a distinguished component, or that a component block's
radius is positive. No statement is made about a law that is not nonnegative, and none about the
charge beyond its positivity; the chart statement is made only on a productive skeleton.

## Tags

skeleton, cut skeleton, dependency graph, component, condensation, block triangular,
spectral radius, subcritical, external law, chart, bijection
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace PricedGrammars

/-! ### The radius as the supremum of the component blocks' radii -/

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The radius of the cut skeleton's mean matrix, read at the skeleton's components**: at
nonnegative rows it is the supremum of the radii of the blocks on those components. The cut's own
components sit inside the skeleton's, which is what the condensation route consumes. -/
theorem spectralRadius_meanMatrix_cutGraph_eq_iSup_blockOn_component [Nonempty V]
    (G : Skeleton V) {P : ∀ R : V, G.Production R → ℝ}
    (hP : ∀ (R : V) (p : G.Production R), 0 ≤ P R p) :
    spectralRadius ℂ (((Condensation.cutGraph G).meanMatrix P).map Complex.ofReal)
      = ⨆ R : V, spectralRadius ℂ
          ((((Condensation.cutGraph G).meanMatrix P).blockOn
            (↑(Condensation.component G R) : Set V)).map Complex.ofReal) := by
  have hnn := (Condensation.cutGraph G).meanMatrix_nonneg hP
  refine le_antisymm ?_ (iSup_le fun R => Matrix.spectralRadius_blockOn_le hnn _)
  rw [Matrix.spectralRadius_eq_iSup_condensationClass hnn]
  refine iSup_le fun x => le_iSup_of_le x
    (Matrix.spectralRadius_blockOn_le_of_subset hnn ?_)
  exact (CondensationRadius.condensationClass_subset_component (Condensation.cutGraph G) hP x).trans
    (fun S hS => Finset.mem_coe.mpr
      (Condensation.component_cutGraph_subset G x (Finset.mem_coe.mp hS)))

/-- **Cutting preserves the spectral radius of a nonnegative mean matrix.** Both radii are the
supremum of the same component blocks' radii, the blocks on a component being untouched by the
cut. -/
theorem spectralRadius_meanMatrix_cutGraph_eq (G : Skeleton V)
    {P : ∀ R : V, G.Production R → ℝ} (hP : ∀ (R : V) (p : G.Production R), 0 ≤ P R p) :
    spectralRadius ℂ (((Condensation.cutGraph G).meanMatrix P).map Complex.ofReal)
      = spectralRadius ℂ ((G.meanMatrix P).map Complex.ofReal) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have hm : (Condensation.cutGraph G).meanMatrix P = G.meanMatrix P := by
      ext R S
      exact (IsEmpty.false R).elim
    rw [hm]
  · rw [spectralRadius_meanMatrix_cutGraph_eq_iSup_blockOn_component G hP,
      spectralRadius_meanMatrix_eq_iSup_blockOn_component G hP]
    exact iSup_congr fun R => by rw [Condensation.blockOn_meanMatrix_component_eq G P R]

/-! ### The real radius -/

/-- **Cutting preserves the real radius of a nonnegative mean matrix.** -/
theorem realRadius_meanMatrix_cutGraph_eq (G : Skeleton V)
    {P : ∀ R : V, G.Production R → ℝ} (hP : ∀ (R : V) (p : G.Production R), 0 ≤ P R p) :
    Matrix.realRadius (G.meanMatrix P) = Matrix.realRadius ((Condensation.cutGraph G).meanMatrix P)
        :=
  (congrArg ENNReal.toReal (spectralRadius_meanMatrix_cutGraph_eq G hP)).symm

/-! ### External laws, and the chart of the cut skeleton -/

/-- **Cutting preserves subcriticality of a nonnegative external law.** -/
theorem isSubcriticalLaw_cutGraph_iff (G : Skeleton V) {Q : G.ProdFun}
    (hQ : ∀ (R : V) (p : G.Production R), 0 ≤ Q R p) :
    (Condensation.cutGraph G).IsSubcriticalLaw Q ↔ G.IsSubcriticalLaw Q :=
  Iff.of_eq (congrArg (· < 1) (spectralRadius_meanMatrix_cutGraph_eq G hQ))

/-- **The cut skeleton's proper, strictly positive, subcritical laws are the skeleton's.**
Properness and strict positivity read only the productions, which the cut leaves alone, and
subcriticality is preserved because the radius is. -/
theorem properLaws_cutGraph_eq (G : Skeleton V) :
    {Q : G.ProdFun | (Condensation.cutGraph G).IsProperLaw Q ∧
        (Condensation.cutGraph G).IsPositiveLaw Q ∧ (Condensation.cutGraph G).IsSubcriticalLaw Q}
      = {Q : G.ProdFun | G.IsProperLaw Q ∧ G.IsPositiveLaw Q ∧ G.IsSubcriticalLaw Q} := by
  ext Q
  exact and_congr_right fun h => and_congr_right fun _ => isSubcriticalLaw_cutGraph_iff G h.1

/-- **The chart of the cut skeleton is a bijection onto the skeleton's laws.** At a positive
charge on the cut skeleton of a productive skeleton, the chart carries the share
vectors bijectively onto the proper, strictly positive, subcritical assignments of the
skeleton itself. -/
theorem bijOn_chart_cutGraph (G : Skeleton V) (hG : G.Productive)
    {γ : (Condensation.cutGraph G).ProdFun}
    (hγ : (Condensation.cutGraph G).IsPositiveCharge γ) :
    Set.BijOn ((Condensation.cutGraph G).chart γ)
      {m | (Condensation.cutGraph G).IsShareVector m}
      {Q : G.ProdFun | G.IsProperLaw Q ∧ G.IsPositiveLaw Q ∧ G.IsSubcriticalLaw Q} :=
  properLaws_cutGraph_eq G ▸ ChargedChartBijection.bijOn_chart
    (G := Condensation.cutGraph G)
    (Condensation.cutGraph_productive G hG) hγ

end Skeleton

end PricedGrammars
