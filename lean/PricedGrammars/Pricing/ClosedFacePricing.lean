/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Charge.CutSkeletonChoice
public import PricedGrammars.Estimation.ShareEstimators
public import PricedGrammars.Pricing.GatedShare
public import PricedGrammars.Pricing.MaskShares
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.CutSkeletonChartRadius
import PricedGrammars.Pricing.MaskGatePricing

/-!
# Pricing a closed share vector by its support mask

A closed share vector `m^cl` (nonnegative, summing to the production count at every rule) may vanish
on some productions. Its support mask keeps, at every rule, the productions of positive share, so it
is a kept set (`IsClosedShare.support`); the restricted grammar `G_A = G.maskSub hm.support` carries
the inherited charge and the face's unnormalised shares `faceMult m^cl`. At a positive charge, when
that restricted grammar is productive, the re-priced grammar of the mask is well behaved: the
from-zero solve on `G_A` is a nonnegative fixed point, and the re-priced output (the chart of `G_A`,
extended by zero off the support) is a proper law, strictly positive on the support of `m^cl`, and
subcritical.

## Main results

* `Skeleton.repricedOutput_pricing` — on any skeleton at a positive charge: the from-zero
  solve of a closed share vector over a productive support mask is a nonnegative fixed point
  of the restricted grammar, and the re-priced output is proper, positive on the support and
  subcritical.
* `Skeleton.cutIf_repricedOutput_pricing` — the same on the priced skeleton of
  either arm (the grammar itself, or its cut skeleton), with the output's properness and
  subcriticality read on the grammar itself.
* `Skeleton.repricedOutput_pricing_of_isGatedClosedShare` — at an admissible grammar, on
  either arm, a gated closed share vector of the priced skeleton is priced by its support mask.
* `Skeleton.cutIf_repricedOutput_pos_iff` — there the re-priced output is positive exactly
  on the support of the shares.

## Modeling decisions

* **The face is its own grammar.** The re-priced output is the chart of `G` at `m`; at a closed
  share vector it is the chart of the restricted grammar at the face's unnormalised shares,
  extended by zero (`maskLaw_faceShares_eq_chart`), and the re-priced from-zero solve is
  the face's (`maskChargedLfp_faceShares_eq_chargedLfp`). The chart theory at a share vector of a
  productive grammar is applied to the restricted grammar.
* **The two arms share their productions.** The cut skeleton has the productions and out-degrees
  of the grammar and only deletes references, so properness is the same statement on both, and
  subcriticality of a nonnegative law on the cut skeleton is subcriticality on the grammar.

## Scope

* The productivity of the support mask is a hypothesis: it is the gate, and it is not implied by
  closedness (a face may keep only self-referencing productions).
* Only the properties of the re-priced output are proved here; its identification with the face's
  pricing at a closed share vector is `maskLaw_faceShares_eq_chart` (with `repricedOutput_eq`) and
  `maskChargedLfp_faceShares_eq_chargedLfp`.
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V]

/-- **Pricing by the support mask.** On a skeleton `H` at a positive charge `γ`, let
`m` be a closed share vector whose support mask gives a productive restricted grammar. Then the
from-zero solve `repricedChargedLfp γ m` is a nonnegative fixed point of the restricted grammar at
the inherited charge and the rescaled face shares, and the re-priced output is a proper law,
strictly positive on the support of `m`, and subcritical. -/
theorem repricedOutput_pricing [DecidableEq V] (H : Skeleton V)
    {γ m : H.ProdFun} (hγ : H.IsPositiveCharge γ) (hm : H.IsClosedShare m)
    (hprod : (H.maskSub hm.support).Productive) :
    (H.maskSub hm.support).IsNonnegFixedPoint (H.maskCharge γ hm.support)
        (H.maskSubShares hm.support (H.faceShares m hm.2.isKeptSet_supportMask))
        (H.repricedChargedLfp γ m) ∧
      H.IsProperLaw (H.repricedOutput γ m) ∧
      (∀ R (p : H.Production R), 0 < m R p → 0 < H.repricedOutput γ m R p) ∧
      H.IsSubcriticalLaw (H.repricedOutput γ m) := by
  have hpos : (H.maskSub hm.support).IsPositiveCharge (H.maskCharge γ hm.support) :=
    H.isPositiveCharge_maskCharge γ hγ _
  have hsv := H.isShareVector_faceMult m hm
  have hc := ChargedChartBijection.chart_mem hprod hpos hsv
  have heq : H.repricedOutput γ m = H.maskExtend hm.support
      ((H.maskSub hm.support).chart (H.maskCharge γ hm.support)
        (H.faceMult m hm.2.isKeptSet_supportMask)) := by
    rw [repricedOutput_eq, ← H.maskLaw_faceShares_eq_chart γ m hm.2.isKeptSet_supportMask hm.1]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [repricedChargedLfp_eq,
      ← H.maskChargedLfp_faceShares_eq_chargedLfp γ m hm.2.isKeptSet_supportMask hm.1]
    exact ChargedLfp.isNonnegFixedPoint_chargedLfp hpos hsv.1 hprod
  · rw [heq]
    exact H.isProperLaw_maskExtend hm.support hc.1
  · intro R p hp
    have hmem : p ∈ hm.support R := (H.mem_supportMask m p).mpr hp
    rw [heq, H.maskExtend_of_mem _ _ hmem]
    exact hc.2.1 R ⟨p, hmem⟩
  · rw [heq]
    exact (H.isSubcriticalLaw_maskExtend_iff _ _).mpr hc.2.2

/-- **Pricing by the support mask, on either arm.** For a grammar `G` at a positive charge `γ`, and
a closed share vector `m` with productive support on the priced skeleton `G.cutIf cut` (the grammar
itself, or its cut skeleton): the from-zero solve of the support mask is a nonnegative fixed point,
and the re-priced output is a proper law on `G`, strictly positive on the support of `m`, and
subcritical on `G`. -/
theorem cutIf_repricedOutput_pricing [DecidableEq V] (G : Skeleton V)
    (cut : Bool) {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hm : G.IsClosedShare m)
    (hprod : ((G.cutIf cut).maskSub
      ((G.cutIf cut).supportOf m hm.2.isKeptSet_supportMask)).Productive) :
    ((G.cutIf cut).maskSub ((G.cutIf cut).supportOf m hm.2.isKeptSet_supportMask)).Productive ∧
      ((G.cutIf cut).maskSub
          ((G.cutIf cut).supportOf m hm.2.isKeptSet_supportMask)).IsNonnegFixedPoint
        ((G.cutIf cut).maskCharge γ ((G.cutIf cut).supportOf m hm.2.isKeptSet_supportMask))
        ((G.cutIf cut).maskSubShares ((G.cutIf cut).supportOf m hm.2.isKeptSet_supportMask)
          ((G.cutIf cut).faceShares m hm.2.isKeptSet_supportMask))
        ((G.cutIf cut).repricedChargedLfp γ m) ∧
      G.IsProperLaw ((G.cutIf cut).repricedOutput γ m) ∧
      (∀ R (p : G.Production R), 0 < m R p → 0 < (G.cutIf cut).repricedOutput γ m R p) ∧
      G.IsSubcriticalLaw ((G.cutIf cut).repricedOutput γ m) := by
  obtain ⟨hfix, hprop, hposit, hsub⟩ :=
    (G.cutIf cut).repricedOutput_pricing hγ hm hprod
  refine ⟨hprod, hfix, hprop, hposit, ?_⟩
  cases cut
  · exact hsub
  · exact (G.isSubcriticalLaw_cutGraph_iff hprop.1).mp hsub

open MeasureTheory ProbabilityTheory in
open scoped BigOperators ENNReal in
/-- **A gated closed share vector is priced by its support mask**, on either arm, at an admissible
grammar: the mask is productive, its from-zero solve is a nonnegative fixed point, and the re-priced
output is proper, strictly positive on the support and subcritical on `G`. -/
theorem repricedOutput_pricing_of_isGatedClosedShare {V : Type*} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m : G.ProdFun}
    (hm : (G.cutIf cut).IsGatedClosedShare m) :
    ((G.cutIf cut).maskSub ((G.cutIf cut).supportOf m
      hm.share.isKeptSet_supportMask)).Productive ∧
    ((G.cutIf cut).maskSub ((G.cutIf cut).supportOf m
      hm.share.isKeptSet_supportMask)).IsNonnegFixedPoint
      ((G.cutIf cut).maskCharge γ ((G.cutIf cut).supportOf m hm.share.isKeptSet_supportMask))
      ((G.cutIf cut).maskSubShares ((G.cutIf cut).supportOf m hm.share.isKeptSet_supportMask)
        ((G.cutIf cut).faceShares m hm.share.isKeptSet_supportMask))
      ((G.cutIf cut).repricedChargedLfp γ m) ∧
    G.IsProperLaw ((G.cutIf cut).repricedOutput γ m) ∧
    (∀ (R : V) (p : G.Production R), (0 : ℝ) < m R p →
      (0 : ℝ) < (G.cutIf cut).repricedOutput γ m R p) ∧
    G.IsSubcriticalLaw ((G.cutIf cut).repricedOutput γ m) :=
  cutIf_repricedOutput_pricing G cut hadm.charge_pos ⟨hm.nonneg, hm.share⟩
    hm.productive

section Positivity

variable [DecidableEq V] {G : Skeleton V} {s : V} {γ : G.ProdFun}

/-- At a gated closed share vector of the priced skeleton (either arm, admissible grammar), the
re-priced output is positive exactly on the support of the shares. -/
theorem cutIf_repricedOutput_pos_iff (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {m : G.ProdFun} (hm : (G.cutIf cut).IsGatedClosedShare m) (R : V) (p : G.Production R) :
    0 < (G.cutIf cut).repricedOutput γ m R p ↔ 0 < m R p :=
  ⟨fun h => pos_of_repricedOutput_ne_zero (G.cutIf cut) γ m hm.nonneg h.ne',
    (G.repricedOutput_pricing_of_isGatedClosedShare hadm cut hm).2.2.2.1 R p⟩

end Positivity

end Skeleton

end PricedGrammars
