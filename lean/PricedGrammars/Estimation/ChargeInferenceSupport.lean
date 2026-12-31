/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Divergence.TwoLawDivergence
public import PricedGrammars.Estimation.ChargeInference
public import PricedGrammars.Pricing.ConditionedSkeleton
import PricedGrammars.ChargedOperator.ChargedLfpComap
import PricedGrammars.Classical.NonnegMatrix.SpectralContinuity
import PricedGrammars.DerivationLaw.Divergence.VisitWeightedLedger
import PricedGrammars.Estimation.ChargeInferenceCone
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.ImportedLawSupport
import PricedGrammars.Skeleton.ReachAcyclicDerivations

/-!
# Charge inference as minimum description length, read on the support

A proper subcritical law `Q̂` on a skeleton may vanish on some productions. Its support subskeleton
(the productions with `Q̂(p|R) > 0`), preconditioned at a start `s`, is a skeleton `H` on which `Q̂`
reads as a proper, strictly positive, subcritical law `Q̂_H`. This file shows that `H` is productive
and that the entropy is unchanged by this reading; charge inference as minimum description length on
`H` is proved in another module (`Skeleton.chargeInference_precondition_supportMask`). It also
proves the positive description excess of a law with a zero on a visited row on the full skeleton,
and the agreement of the inference cones of `G` and `H` when `Q̂` is strictly positive and every
rule is reachable.

## Main results

* `Skeleton.mem_inferredCharges_iff_restrict_mem` — at a proper, strictly positive,
  subcritical law on a skeleton, with every rule in the down-closure of the start, a
  charge is in the inference cone exactly when its restriction is in the inference cone of the
  preconditioned support.
* `Skeleton.productive_precondition_supportMask` — on a skeleton, at every proper
  subcritical law `Q̂` (zeros allowed) and start `s`, the preconditioned support `H` is productive
  (`Q̂_H` is proper, strictly positive and subcritical:
  `ImportedLaw.isProperLaw_restrict`,
  `ImportedLaw.isPositiveLaw_restrict_keptSet`, `ImportedLaw.isSubcriticalLaw_restrict`); charge
  inference as minimum description length then reads on `H`
  (`Skeleton.treeDivergence_chart_equalShares_eq_zero_iff`,
  `Skeleton.setOf_isMin_codeLength_eq_inferredCharges`).
* `Skeleton.treeDivergence_chart_equalShares_pos_of_visited_zero` — on a productive skeleton, at a
  proper subcritical `Q̂` and every positive charge, the divergence from the equal-share pricing is
  positive when a visited row of `Q̂` has a zero; the mean code length in the equal-share code is
  the entropy plus this divergence
  (`Skeleton.integral_codeLength_eq_derivationEntropy_add_treeDivergence`).
* `Skeleton.restrictToKept_supportMask_readings` — on a skeleton, at a proper
  subcritical law `Q̂` and any start `s` (every rule derives within the support of `Q̂`), the
  restriction along the support of `Q̂` at `s` is productive, `Q̂` read on it is
  proper, strictly positive and subcritical, and its entropy from the start of the restriction is
  the entropy of `Q̂` from `s`.

The entropy transfer to the restriction along the support is proved in
`PricedGrammars.Pricing.ConditionedSkeleton`: for a nonnegative production function on a
skeleton and a start that derives within its support, the entropy read on the
restriction is the entropy on the skeleton
(`Skeleton.derivationEntropy_precondition_supportMask`).

## Modeling decisions

* **The support skeleton is built from existing operations**: the support of a proper law as a
  kept set (`IsProperLaw.support`, which keeps a production at every rule),
  `maskSub`, `precondition`, `reachStart` and `restrictProdFun`/`supportRestrict`; this file adds
  no definition.
* **Charges of `H` are charges of the support.** The minimisation in
  `Skeleton.chargeInference_precondition_supportMask` ranges over the positive charges of `H` (one
  value per kept production of a reached rule); a charge of `G` enters only through its restriction.
* **The excess on the full skeleton** is the divergence `KL_s(Q̂ ‖ χ_γ(𝟙))` in the mean code length
  identity, which holds at every proper subcritical `Q̂`; "a visited row" is a rule of positive
  tree-law visitation `0 < treeLawVisitation Q̂ s R`.
* **Laws are pricing outputs.** The equal-share pricing `chart γ equalShares` is the output of a
  charge and a share vector; `Q̂` is an input law that is read, never edited.

## Scope

* The law must be proper and subcritical; the positive excess also needs a productive skeleton (the
  chart at a positive charge needs it).
* The divergence-zero characterisation and the minimiser statement are not made here; on `H`, where
  every rule is reachable from the start by construction, they are
  `Skeleton.chargeInference_precondition_supportMask`. Of the divergence on the full skeleton only
  the positive excess is stated.
* The cone bridge needs `Q̂` strictly positive and every rule in the down-closure of the start;
  without them `H` drops productions or rules and no comparison of the two cones is claimed.
* The restriction along the support is formed only under a proof that the start derives within the
  support; for a proper subcritical law every rule does
  (`NamedLaw.isMaskProductive_supportMask_of_isSubcriticalLaw`), so the readings take no such
  hypothesis.

## Tags

charge inference, minimum description length, support mask, preconditioning, entropy, divergence
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators
open PricedGrammars.DerivationLaw

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

variable [DecidableEq V]

/-- **The inference cones of the skeleton and of its preconditioned support agree** at a proper,
strictly positive, subcritical law on a skeleton, when every rule lies in the
down-closure of the start: a charge is inferred on the skeleton exactly when its restriction is
inferred on the preconditioned support (which is then the skeleton with its rules and productions
renamed). -/
theorem mem_inferredCharges_iff_restrict_mem {Q : G.ProdFun}
    (hQp : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q) (hQsub : G.IsSubcriticalLaw Q) {s : V}
    (hall : ∀ R : V, R ∈ Condensation.downClosure G s) (γ : G.ProdFun) :
    γ ∈ G.inferredCharges Q ↔
      (G.maskSub hQp.support).restrictProdFun s
          (G.supportRestrict Q γ hQp.isKeptSet_supportMask) ∈
        ((G.maskSub hQp.support).precondition s).inferredCharges
          ((G.maskSub hQp.support).restrictProdFun s
            (G.supportRestrict Q Q hQp.isKeptSet_supportMask)) := by
  set A := hQp.support with hAdef
  set H := (G.maskSub A).precondition s with hHdef
  have hmem : ∀ R (p : G.Production R), p ∈ A R := fun R p => (G.mem_supportMask Q p).2 (hQpos R p)
  have hreach : ∀ R, R ∈ (G.maskSub A).reachSet s := by
    intro R
    have hR : G.Reach s R :=
      (G.mem_reachSet).1 ((G.mem_reachSet_iff_mem_downClosure s R).2 (hall R))
    refine (G.maskSub A).mem_reachSet.2 ?_
    induction hR with
    | refl => exact CountFlow.UsedReaches.refl
    | step _ q _ hm ih => exact ih.step ⟨q, hmem _ q⟩ trivial hm
  have hchart : ∀ (u : {R : V // R ∈ (G.maskSub A).reachSet s}) (p : H.Production u),
      H.chart ((G.maskSub A).restrictProdFun s
          (G.supportRestrict Q γ hQp.isKeptSet_supportMask)) H.equalShares u p =
        G.chart γ G.equalShares u.1 p.1 :=
    chart_comap (H := H) (G := G) (f := Subtype.val)
      (e := fun u => Equiv.subtypeUnivEquiv (hmem u.1)) Subtype.val_injective
      (fun _ _ _ => rfl) (fun _ _ T _ => ⟨⟨T, hreach T⟩, rfl⟩) γ G.equalShares
  rw [inferredCharges_eq hQp hQpos hQsub, inferredCharges_eq
    (ImportedLaw.isProperLaw_restrict hQp s)
    (ImportedLaw.isPositiveLaw_restrict_keptSet hQp.isKeptSet_supportMask s)
    (ImportedLaw.isSubcriticalLaw_restrict hQp s hQsub)]
  refine and_congr ⟨fun h u p => h u.1 p.1, fun h R p => h ⟨R, hreach R⟩ ⟨p, hmem R p⟩⟩
    ⟨fun h => funext fun u => funext fun p => (hchart u p).trans (congrFun (congrFun h u.1) p.1),
      fun h => funext fun R => funext fun p => ?_⟩
  exact (hchart ⟨R, hreach R⟩ ⟨p, hmem R p⟩).symm.trans
    (congrFun (congrFun h ⟨R, hreach R⟩) ⟨p, hmem R p⟩)

/-- **The preconditioned support of a proper subcritical law is productive**, from every
start. -/
theorem productive_precondition_supportMask (G : Skeleton V) (s : V)
    {Qh : G.ProdFun} (hQhp : G.IsProperLaw Qh) (hQhsub : G.IsSubcriticalLaw Qh) :
    ((G.maskSub hQhp.support).precondition s).Productive :=
  ImportedLaw.productive_of_importable
    (γ := ((G.maskSub hQhp.support).precondition s).unitCharge) (fun _ _ => one_pos)
    (ImportedLaw.isProperLaw_restrict hQhp s)
    (ImportedLaw.isPositiveLaw_restrict_keptSet hQhp.isKeptSet_supportMask s)
    (ImportedLaw.isSubcriticalLaw_restrict hQhp s hQhsub)

/-- **A law with a zero on a visited row has a positive description excess**: on a
productive skeleton, at a proper subcritical law `Q̂` and a positive charge `γ`, if `Q̂` vanishes on
a production of a rule of positive tree-law visitation from `s`, the divergence `KL_s(Q̂ ‖ χ_γ(𝟙))`
from the equal-share pricing is positive. -/
theorem treeDivergence_chart_equalShares_pos_of_visited_zero (G : Skeleton V)
    (hprod : G.Productive) (s : V) {Qh : G.ProdFun} (hQhp : G.IsProperLaw Qh)
    (hQhsub : G.IsSubcriticalLaw Qh) {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hzero : ∃ (R : V) (p : G.Production R), 0 < G.treeLawVisitation Qh s R ∧ Qh R p = 0) :
    0 < VisitKL.treeDivergence G s Qh (G.chart γ G.equalShares) := by
  obtain ⟨hcp, hcpos, -⟩ :=
    ChargedChartBijection.chart_mem hprod hγ (isShareVector_equalShares (G := G))
  obtain ⟨R, p, hv, h0⟩ := hzero
  refine lt_of_le_of_ne (treeDivergence_nonneg hQhp hQhsub hcp hcpos s) fun heq => ?_
  have hrow := (treeDivergence_eq_zero_iff_of_treeLawVisitation hQhp hQhsub hcp hcpos s).1
    heq.symm R hv p
  exact (hcpos R p).ne (h0 ▸ hrow)

open NamedLaw in
/-- **The law read on the restriction along its support**: on a skeleton, for a proper
subcritical law `Q̂` and a start `s` (which derives within the support of `Q̂`, as every rule does
under these hypotheses: `NamedLaw.isMaskProductive_supportMask_of_isSubcriticalLaw`), the
restriction along the support of `Q̂` at `s` is productive, `Q̂` read on it is
proper, strictly positive and subcritical, and its entropy from the start of the restriction is
the entropy of `Q̂` from `s`. -/
theorem restrictToKept_supportMask_readings {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} (s : V) {Qh : G.ProdFun}
    (hQhp : G.IsProperLaw Qh) (hQhsub : G.IsSubcriticalLaw Qh) :
    (G.restrictToKept (G.supportMask Qh) s
      (isMaskProductive_supportMask_of_isSubcriticalLaw hQhp hQhsub s)).Productive ∧
    (G.restrictToKept (G.supportMask Qh) s
      (isMaskProductive_supportMask_of_isSubcriticalLaw hQhp hQhsub s)).IsProperLaw
      (G.keptProdFun (G.supportMask Qh) s
        (isMaskProductive_supportMask_of_isSubcriticalLaw hQhp hQhsub s) Qh) ∧
    (G.restrictToKept (G.supportMask Qh) s
      (isMaskProductive_supportMask_of_isSubcriticalLaw hQhp hQhsub s)).IsPositiveLaw
      (G.keptProdFun (G.supportMask Qh) s
        (isMaskProductive_supportMask_of_isSubcriticalLaw hQhp hQhsub s) Qh) ∧
    (G.restrictToKept (G.supportMask Qh) s
      (isMaskProductive_supportMask_of_isSubcriticalLaw hQhp hQhsub s)).IsSubcriticalLaw
      (G.keptProdFun (G.supportMask Qh) s
        (isMaskProductive_supportMask_of_isSubcriticalLaw hQhp hQhsub s) Qh) ∧
    (G.restrictToKept (G.supportMask Qh) s
      (isMaskProductive_supportMask_of_isSubcriticalLaw hQhp hQhsub s)).derivationEntropy
      (G.keptProdFun (G.supportMask Qh) s
        (isMaskProductive_supportMask_of_isSubcriticalLaw hQhp hQhsub s) Qh)
      (G.keptStart (G.supportMask Qh) s
        (isMaskProductive_supportMask_of_isSubcriticalLaw hQhp hQhsub s)) =
      G.derivationEntropy Qh s := by
  -- every rule derives within the support
  have hall : ∀ S : V, G.IsMaskProductive (G.supportMask Qh) S :=
    isMaskProductive_supportMask_of_isSubcriticalLaw hQhp hQhsub
  generalize isMaskProductive_supportMask_of_isSubcriticalLaw hQhp hQhsub s = hs
  obtain ⟨-, hprod'⟩ :=
    restrictToKept_isPreconditioned_productive G (G.supportMask Qh) hs
  -- so a production outside the kept productive mask is outside the support
  have hzero : ∀ {T : V} (p : G.Production T),
      p ∉ G.keptProductiveMask (G.supportMask Qh) T → Qh T p = 0 := fun p hp =>
    le_antisymm (not_lt.1 fun h => hp ((G.mem_keptProductiveMask _).2
      ⟨(G.mem_supportMask Qh p).2 h, fun S _ => hall S⟩)) (hQhp.1 _ p)
  refine ⟨hprod', ⟨fun R p => hQhp.1 R.1 p.1, fun R => ?_⟩,
    fun R p => (G.mem_supportMask Qh p.1).1 ((G.mem_keptProductiveMask _).1 p.2).1, ?_,
    derivationEntropy_precondition_supportMask hQhp.1 s hs⟩
  · rw [← hQhp.2 R.1]
    change ∑ p : {p : G.Production R.1 // p ∈ G.keptProductiveMask (G.supportMask Qh) R.1},
      Qh R.1 p.1 = _
    rw [Finset.sum_coe_sort (G.keptProductiveMask (G.supportMask Qh) R.1) (Qh R.1)]
    exact Finset.sum_subset (Finset.subset_univ _) fun p _ hp => hzero p hp
  · have : Nonempty {R : V // R ∈ G.keptReachSet (G.supportMask Qh) s hs} :=
      ⟨G.keptStart (G.supportMask Qh) s hs⟩
    have hmat : (G.restrictToKept (G.supportMask Qh) s hs).meanMatrix
        (G.keptProdFun (G.supportMask Qh) s hs Qh) =
        (G.meanMatrix Qh).submatrix Subtype.val Subtype.val := by
      ext R S
      rw [meanMatrix_apply, Matrix.submatrix_apply, meanMatrix_apply]
      change ∑ p : {p : G.Production R.1 // p ∈ G.keptProductiveMask (G.supportMask Qh) R.1},
        Qh R.1 p.1 * (G.mult R.1 p.1 S.1 : ℝ) = _
      rw [Finset.sum_coe_sort (G.keptProductiveMask (G.supportMask Qh) R.1)
        (fun p => Qh R.1 p * (G.mult R.1 p S.1 : ℝ))]
      exact Finset.sum_subset (Finset.subset_univ _) fun p _ hp => by
        rw [hzero p hp, zero_mul]
    unfold IsSubcriticalLaw
    rw [hmat]
    exact lt_of_le_of_lt
      (Matrix.spectralRadius_submatrix_le (G.meanMatrix_nonneg hQhp.1) Subtype.val_injective)
      hQhsub

end Skeleton

end PricedGrammars
