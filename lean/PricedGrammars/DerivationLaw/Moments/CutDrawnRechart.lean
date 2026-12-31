/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.DerivationLaw.Moments.CumulantSources
public import PricedGrammars.Estimation.CorpusCounts
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Classical.NonnegMatrix.NeumannInverse
import PricedGrammars.DerivationLaw.Moments.PricedStatisticMean
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.ComponentPassSolve

/-!
# The rows a cut pricing draws, read on the full skeleton: their visitation and their re-charting

A cut pricing prices the cut skeleton — the skeleton with every reference leaving a rule's component
deleted — and its output rows are then read on the FULL skeleton, the deleted references included.
On a skeleton those rows are a proper, strictly positive, subcritical law on the full skeleton. Two
things follow.

* **Visitation.** The expected node counts of the cut law are finite, the visitation vector from
  a start is the Neumann solve of the transposed drawn mean matrix at the one-hot source, and the
  expected application count of a production factors through it.
* **Re-charting.** The chart at any positive charge reads a share vector off the drawn rows: its
  chart is the drawn rows (on a productive skeleton it is the only share vector with that chart),
  and it carries a priced grammar of the full skeleton whose solved charge is the expected charge of
  the cut law.

## Main results

Visitation: the drawn rows are proper and subcritical on the full skeleton
(`Skeleton.CutPricing.isSubcriticalLaw_drawnRows`, in
`PricedGrammars.Pricing.ComponentPassSolve`), so the visitation statements of `VisitationNeumann`
(`VisitationNeumann.expectedVisits_eq_neumannSolve`,
`VisitationNeumann.expectedUses_eq_expectedVisits_mul`, …) apply to them as they stand.
Re-charting (a new charge positive on every production):

* `CutDrawnRechart.rechartChargedLfp_eq_expectedCharge` — the re-charted solved charge is
  the accumulated-charge solve of the drawn rows at the new charge.
* `CutDrawnRechart.exists_pricedGrammar_rechart` — a priced grammar of the full skeleton with the
  new charge, the re-chart shares, the re-charted solved charge and the drawn rows as its output.
* `CutDrawnRechart.statMean_eq_rechartChargedLfp` — the mean accumulated charge of the cut law
  at the new charge is the re-charted solved charge.
* `CutDrawnRechart.isShareVector_rechart`, `CutDrawnRechart.chart_rechart`,
  `CutDrawnRechart.existsUnique_shareVector_chart_eq_drawnRows` — the re-chart is a share vector,
  charts to the drawn rows, and (on a productive skeleton) is the only share vector that does.
* `CutDrawnRechart.rechartChargedLfp_eq_inv_one_sub_mulVec`,
  `CutDrawnRechart.rechartProdCharge_eq_condStat` — the resolvent form of the re-charted
  solved charge, and the conditional form of the re-charted production
  charges.

## Modeling decisions

* **The drawn rows are the cut pricing's own output.** Nothing is reweighted or renormalised when
  the rows move from the cut skeleton to the full one: the mean matrix changes because the deleted
  references come back, the rows do not.
* **The application count is read on the cut triple.** The factor in the application count is the
  cut pricing's own shares, solved charges and solved charges through its productions, which is what
  its output is.
* **The new charge is arbitrary and positive.** The re-charting statements are at every charge
  positive on every production, not at a distinguished one.
* **The re-chart is what the chart reads off the drawn rows.** `CutPricing.rechart` is `chartInv`
  at the drawn rows; uniqueness is uniqueness of the chart on share vectors.

## Scope

The standing hypothesis is that every rule of the skeleton has a production; subcriticality of the
drawn mean matrix on the full skeleton is derived from it, not assumed. The re-chart uniqueness
statement also assumes the skeleton productive. Nothing here compares the drawn visitation with the
visitation of the cut skeleton itself or with the visitation at the re-chart, nothing compares the
re-charted solved charge with the cut pricing's own solved charge, and nothing is said about the
piece of a derivation.

## Tags

cut pricing, cut law, visitation, Neumann series, mean matrix, reading off by the chart,
accumulated charge,
resolvent, skeleton
-/

@[expose] public section
section DrawnRechart

open scoped BigOperators Topology ENNReal

open MeasureTheory Matrix Filter

namespace PricedGrammars

namespace CutDrawnRechart

open PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The re-charted solved charge is the accumulated-charge solve of the drawn rows.** The
from-zero solve at the new charge and the re-chart shares is the Neumann solve of the drawn mean
matrix against the drawn charge per node. Here the drawn rows are those of a cut pricing and `γ'` is
a positive charge. -/
theorem rechartChargedLfp_eq_expectedCharge (cp : G.CutPricing) {γ'
    : G.ProdFun}
    (hγ : G.IsPositiveCharge γ') :
    cp.rechartChargedLfp γ' = G.expectedCharge γ' cp.drawnRows := by
  have hpos : G.IsPositiveLaw cp.drawnRows := fun R p => cp.output_pos R p
  have hfix :=
      (ChargedChartBijection.isNonnegFixedPoint_chartInv_expectedCharge hγ
    cp.drawnRows_isProperLaw (CutPricing.isSubcriticalLaw_drawnRows cp)).1
  have hsv := ChargedChartBijection.isShareVector_chartInv hγ cp.drawnRows_isProperLaw
    hpos (CutPricing.isSubcriticalLaw_drawnRows cp)
  rw [CutPricing.rechartChargedLfp_eq]
  exact ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint
      hγ hsv.1 hfix

/-- **The re-chart carries a priced grammar of the full skeleton.** At every positive charge there
is a priced grammar of the full skeleton whose charge is the new charge, whose shares are the
re-chart, whose solved charge is the from-zero solve at the new charge and the re-chart shares and
whose output is the drawn rows. -/
theorem exists_pricedGrammar_rechart (cp : G.CutPricing) {γ' : G.ProdFun}
    (hγ : G.IsPositiveCharge γ') :
    ∃ P' : G.PricedGrammar, P'.charge = γ' ∧ P'.shares = cp.rechart γ' ∧
      P'.solvedCharge = cp.rechartChargedLfp γ' ∧ P'.output = cp.drawnRows := by
  have hpos : G.IsPositiveLaw cp.drawnRows := fun R p => cp.output_pos R p
  have hsub := CutPricing.isSubcriticalLaw_drawnRows cp
  have hsv := ChargedChartBijection.isShareVector_chartInv hγ cp.drawnRows_isProperLaw
    hpos hsub
  have hW : cp.rechartChargedLfp γ' = G.expectedCharge γ' cp.drawnRows :=
    rechartChargedLfp_eq_expectedCharge cp hγ
  have hfix := ChargedChartBijection.isNonnegFixedPoint_chartInv_expectedCharge hγ
    cp.drawnRows_isProperLaw hsub
  refine ⟨⟨γ', cp.rechart γ', cp.rechartChargedLfp γ', hγ, hsv, ?_⟩, rfl, rfl, rfl, ?_⟩
  · rw [hW]; exact hfix.1
  · change G.pricingOutput γ' (cp.rechart γ') (cp.rechartChargedLfp γ') = cp.drawnRows
    rw [hW]; exact hfix.2

/-- **The mean accumulated charge of the cut law is the re-charted solved charge.** Under the
law the cut pricing draws on the full skeleton, the expected charge at a new positive
charge is the re-charted solved charge at that charge. -/
theorem statMean_eq_rechartChargedLfp (cp : G.CutPricing) {γ' : G.ProdFun}
    (hγ : G.IsPositiveCharge γ') (R : V) :
    G.statMean cp.drawnRows cp.drawnRows_isProperLaw γ' R = cp.rechartChargedLfp γ' R := by
  obtain ⟨P', hc, -, hw, ho⟩ := exists_pricedGrammar_rechart cp hγ
  have h := PricedGrammar.statMean_charge_eq_solvedCharge_apply P' R
  rw [PricedGrammar.statMean_eq, hc, hw] at h
  simpa only [ho] using h

/-- **The re-charted solved charge in resolvent form.** The drawn mean matrix has invertible
complement and the re-charted solved charge is `(1 - M)⁻¹` against the drawn charge per node. Here
the drawn rows are those of a cut pricing and `γ'` is a positive charge. -/
theorem rechartChargedLfp_eq_inv_one_sub_mulVec (cp : G.CutPricing)
    {γ' : G.ProdFun} (hγ : G.IsPositiveCharge γ') :
    cp.rechartChargedLfp γ' = (1 - cp.drawnMean)⁻¹ *ᵥ G.chargePerNode γ' cp.drawnRows := by
  have hsum : ∀ i j : V, Summable fun k => (cp.drawnMean ^ k) i j :=
    Matrix.summable_pow_apply_of_spectralRadius_lt_one
      (CutPricing.isSubcriticalLaw_drawnRows cp)
  rw [rechartChargedLfp_eq_expectedCharge cp hγ,
    Matrix.inv_one_sub_mulVec_eq_neumannSolve hsum]
  rfl

/-- **The re-chart is a share vector.** On a skeleton, at every charge positive on every production,
the re-chart of a cut pricing is a share vector. -/
theorem isShareVector_rechart (cp : G.CutPricing) {γ' : G.ProdFun}
    (hγ : G.IsPositiveCharge γ') : G.IsShareVector (cp.rechart γ') :=
  ChargedChartBijection.isShareVector_chartInv hγ cp.drawnRows_isProperLaw
    (fun R p => cp.output_pos R p) (CutPricing.isSubcriticalLaw_drawnRows cp)

/-- **The re-chart charts to the drawn rows.** On a skeleton, at every charge positive on every
production, the chart of the re-chart is the drawn rows. -/
theorem chart_rechart (cp : G.CutPricing) {γ' : G.ProdFun}
    (hγ : G.IsPositiveCharge γ') : G.chart γ' (cp.rechart γ') = cp.drawnRows :=
  ChargedChartBijection.chart_chartInv hγ cp.drawnRows_isProperLaw
    (fun R p => cp.output_pos R p) (CutPricing.isSubcriticalLaw_drawnRows cp)

/-- **Exactly one share vector charts to the drawn rows.** On a productive skeleton, at every charge
positive on every production, exactly one share vector charts to the drawn rows of a cut pricing (it
is the re-chart). -/
theorem existsUnique_shareVector_chart_eq_drawnRows (hprod : G.Productive)
    (cp : G.CutPricing) {γ' : G.ProdFun} (hγ : G.IsPositiveCharge γ') :
    ∃! m' : G.ProdFun, G.IsShareVector m' ∧ G.chart γ' m' = cp.drawnRows :=
  ⟨cp.rechart γ', ⟨isShareVector_rechart cp hγ, chart_rechart cp hγ⟩, fun _ hm' =>
    ImportedLaw.eq_chartInv_of_chart_eq hprod hγ hm'.1 hm'.2⟩

/-- **The re-charted production charges are conditional means.** On a skeleton, at every charge
positive on every production, the re-charted production charges are the conditional means of the
accumulated charge under the cut law. -/
theorem rechartProdCharge_eq_condStat (cp : G.CutPricing)
    {γ' : G.ProdFun} (hγ : G.IsPositiveCharge γ') :
    cp.rechartProdCharge γ' = G.condStat cp.drawnRows cp.drawnRows_isProperLaw γ' := by
  have hmean : ∀ R : V, G.statMean cp.drawnRows cp.drawnRows_isProperLaw γ' R
      = cp.rechartChargedLfp γ' R := statMean_eq_rechartChargedLfp cp hγ
  funext R p
  rw [CutPricing.rechartProdCharge_eq, G.condStat_apply]
  change G.prodCharge γ' (cp.rechartChargedLfp γ') p = G.prodCharge γ' _ p
  rw [funext hmean]

end CutDrawnRechart

end PricedGrammars

end DrawnRechart
