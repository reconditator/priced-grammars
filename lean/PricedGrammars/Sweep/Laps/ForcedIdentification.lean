/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.StructureChange.LabeledCopy
public import PricedGrammars.Sweep.Laps.DecoratedLaw
import PricedGrammars.DerivationLaw.BranchingProcess.TreeTotalInstancesBase
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.ReachAgreementSolve
import PricedGrammars.StructureChange.LabeledCopyDoor
import PricedGrammars.StructureChange.LabeledCopyTotals
import PricedGrammars.StructureChange.NamedLawInstancesConditional
import PricedGrammars.Sweep.Laps.ForcedLiveConditions
import PricedGrammars.Sweep.Laps.LapsSubcritical

/-!
# The live part of the forced table agrees with the decorated skeleton below every copy

For a setting `σ` of Laps on an admissible grammar `G` with start `s`, the forced law is the draw
law of the decorated skeleton's rows at the pricing output `G.chart γ m`, completed at the root of
the rooted labelled copy (values the labels) by the setting's start law. The decorated skeleton is
neither rooted nor preconditioned, so it is not isomorphic to the live part of the table; this
file shows instead that below every copy `y` the root reaches, the live part from `⟨some y, _⟩`
agrees with the decorated skeleton from `y` (`Skeleton.ReachAgreement`), the named law of
the table there is the decorated skeleton's masked rows, and the door share vector of the table
is the decorated skeleton's installed shares copy by copy.

## Main definitions

* `Laps.DecoratedSkeleton.skeletonSupportAgreement` — the decorated skeleton from a copy `y`
  agrees with the live part of the forced table from `some y`, for a strictly positive law, a
  formed live part and every copy the decorated skeleton reaches from `y` deriving within the
  support.

## Main results

* `Laps.DecoratedSkeleton.forced_liveRows_reachAgreement` — for `G` admissible with start `s` at
  the charge `γ`, `m` a share vector, `σ` a setting, and every copy `y` the root reaches through
  the support of the forced table: an agreement of the live part from `⟨some y, _⟩` with the
  decorated skeleton from `y`, under which the named law of the table is the masked rows; and at
  every positive charge `γ′` of the live part that is the lifted charge on the matched copies, a
  share vector of the live part prices to the named law of the table, and every such share vector
  is the installed shares `σ.installedShares γ (G.chart γ m)` on the matched copies.

## Modeling decisions

* The agreement is `skeletonSupportAgreement` inverted (rules `y ↦ some y`, productions the
  allowed productions, which are the kept productions of positive forced weight whose every
  child can finish); the live part is the restriction along the support, formed under the proof
  that the root derives within it, and a copy the root reaches through productions of positive
  weight is a rule of it because every copy has a nonzero tree total.
* The named law on the live part is computed from tree totals that are one everywhere (the
  decorated rows are proper and subcritical), so it is the table itself on the live part.
* Uniqueness reads a share vector pricing to the named law as the share vector the chart of the
  live part reads off that law (`ImportedLaw.eq_chartInv_of_chart_eq`), and transports that
  read-off along the agreement (`Skeleton.ReachAgreement.chartInv_eq`).

## Scope

The root of the live part has no counterpart on the decorated skeleton, so the root row (the
setting's start law) is not compared, and the comparison is stated copy by copy below the root,
not as one isomorphism. The results need an admissible grammar and a share vector; the charge of
the live part is assumed to be the lifted charge on the copies the agreement matches.

## Tags

Laps, decorated skeleton, forced law, rooted labelled copy, live part, reach agreement,
door share vector
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Laps

namespace DecoratedSkeleton

open Skeleton LabeledCopy ReplicatingDuplication

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- At a strictly positive law, an allowed production of a copy `u` the decorated skeleton reaches
from `y` is exactly a kept production of the support of the forced table at it, when every copy
the decorated skeleton reaches from `y` derives within that support. -/
theorem mem_allowedSet_iff_kept (σ : DecoratedSkeleton G) (s : V) {P : G.ProdFun}
    (hpos : G.IsPositiveLaw P) (y : Σ _ : V, σ.Label)
    (hgen : ∀ x, σ.skeleton.Reach y x → (rootedCopy G (fun _ => σ.Label) s).IsMaskProductive
      ((rootedCopy G (fun _ => σ.Label) s).supportMask
        (rootTable G (fun _ => σ.Label) s (σ.startLaw s) (σ.rows P))) (some x))
    {u : Σ _ : V, σ.Label} (hu : σ.skeleton.Reach y u) (e : σ.replicate.Production u) :
    e ∈ σ.allowedSet u ↔
      e ∈ (rootedCopy G (fun _ => σ.Label) s).keptProductiveMask
        ((rootedCopy G (fun _ => σ.Label) s).supportMask
          (rootTable G (fun _ => σ.Label) s (σ.startLaw s) (σ.rows P))) (some u) := by
  refine σ.mem_allowedSet.trans (Iff.trans ?_
    ((rootedCopy G (fun _ => σ.Label) s).mem_keptProductiveMask _).symm)
  constructor
  · intro h
    refine ⟨((rootedCopy G (fun _ => σ.Label) s).mem_supportMask _ (R := some u) e).2
      ((σ.rows_pos_iff hpos u e).2 h), fun S hS => ?_⟩
    cases S with
    | none => exact absurd rfl hS
    | some v => exact hgen v (hu.step ⟨e, σ.mem_allowedSet.2 h⟩ trivial hS)
  · rintro ⟨hk, -⟩
    exact (σ.rows_pos_iff hpos u e).1
      (((rootedCopy G (fun _ => σ.Label) s).mem_supportMask _ (R := some u) e).1 hk)

/-- A rule the decorated skeleton reaches from `y` is a rule of the live part of the forced table
reached from `some y`, when every copy the decorated skeleton reaches from `y` derives within the
support of the forced table. Here the law is strictly positive, the root of the rooted labelled copy
derives within the support of the forced table, and `some y` is a rule of its live part. -/
theorem skeleton_reach_live (σ : DecoratedSkeleton G) (s : V) {P : G.ProdFun}
    (hpos : G.IsPositiveLaw P)
    (hr : (rootedCopy G (fun _ => σ.Label) s).IsMaskProductive
      ((rootedCopy G (fun _ => σ.Label) s).supportMask
        (rootTable G (fun _ => σ.Label) s (σ.startLaw s) (σ.rows P))) none)
    (y : Σ _ : V, σ.Label)
    (hgen : ∀ x, σ.skeleton.Reach y x → (rootedCopy G (fun _ => σ.Label) s).IsMaskProductive
      ((rootedCopy G (fun _ => σ.Label) s).supportMask
        (rootTable G (fun _ => σ.Label) s (σ.startLaw s) (σ.rows P))) (some x))
    (hy : some y ∈ (rootedCopy G (fun _ => σ.Label) s).keptReachSet
      ((rootedCopy G (fun _ => σ.Label) s).supportMask
        (rootTable G (fun _ => σ.Label) s (σ.startLaw s) (σ.rows P))) none hr)
    {S : Σ _ : V, σ.Label} (h : σ.skeleton.Reach y S) :
    ∃ hS : some S ∈ (rootedCopy G (fun _ => σ.Label) s).keptReachSet
      ((rootedCopy G (fun _ => σ.Label) s).supportMask
        (rootTable G (fun _ => σ.Label) s (σ.startLaw s) (σ.rows P))) none hr,
      (livePart G (fun _ => σ.Label) s
        (rootTable G (fun _ => σ.Label) s (σ.startLaw s) (σ.rows P)) hr).Reach ⟨some y, hy⟩
        ⟨some S, hS⟩ := by
  induction h with
  | refl => exact ⟨hy, .refl⟩
  | @step T S' hTy q _ hm ih =>
    obtain ⟨hT, hreach⟩ := ih
    have hq := (mem_allowedSet_iff_kept σ s hpos y hgen hTy q.1).1 q.2
    have hS : some S' ∈ (rootedCopy G (fun _ => σ.Label) s).keptReachSet
        ((rootedCopy G (fun _ => σ.Label) s).supportMask
          (rootTable G (fun _ => σ.Label) s (σ.startLaw s) (σ.rows P))) none hr :=
      ((rootedCopy G (fun _ => σ.Label) s).mem_keptReachSet _ hr).2
        ((((rootedCopy G (fun _ => σ.Label) s).mem_keptReachSet _ hr).1 hT).step q.1 hq hm)
    exact ⟨hS, hreach.step ⟨q.1, hq⟩ trivial hm⟩

/-- A rule of the live part of the forced table reached from `some y` is a copy the decorated
skeleton reaches from `y`. Here the law is strictly positive, the root of the rooted labelled copy
derives within the support of the forced table, and `some y` is a rule of its live part. -/
theorem live_reach_skeleton (σ : DecoratedSkeleton G) (s : V) {P : G.ProdFun}
    (hpos : G.IsPositiveLaw P)
    (hr : (rootedCopy G (fun _ => σ.Label) s).IsMaskProductive
      ((rootedCopy G (fun _ => σ.Label) s).supportMask
        (rootTable G (fun _ => σ.Label) s (σ.startLaw s) (σ.rows P))) none)
    (y : Σ _ : V, σ.Label)
    (hy : some y ∈ (rootedCopy G (fun _ => σ.Label) s).keptReachSet
      ((rootedCopy G (fun _ => σ.Label) s).supportMask
        (rootTable G (fun _ => σ.Label) s (σ.startLaw s) (σ.rows P))) none hr)
    {S' : {x // x ∈ (rootedCopy G (fun _ => σ.Label) s).keptReachSet
      ((rootedCopy G (fun _ => σ.Label) s).supportMask
        (rootTable G (fun _ => σ.Label) s (σ.startLaw s) (σ.rows P))) none hr}}
    (h : (livePart G (fun _ => σ.Label) s
      (rootTable G (fun _ => σ.Label) s (σ.startLaw s) (σ.rows P)) hr).Reach ⟨some y, hy⟩ S') :
    ∃ S, S'.1 = some S ∧ σ.skeleton.Reach y S := by
  induction h with
  | refl => exact ⟨y, rfl, .refl⟩
  | @step T S' _ q _ hm ih =>
    obtain ⟨u, hu, hreach⟩ := ih
    obtain ⟨T, hT⟩ := T
    obtain ⟨S', hS'⟩ := S'
    simp only at hu
    subst hu
    cases S' with
    | none => exact absurd rfl hm
    | some v =>
      refine ⟨v, rfl, hreach.step ⟨q.1, σ.mem_allowedSet.2 ((σ.rows_pos_iff hpos u q.1).1
        (((rootedCopy G (fun _ => σ.Label) s).mem_supportMask _ (R := some u) q.1).1
          (((rootedCopy G (fun _ => σ.Label) s).mem_keptProductiveMask _).1 q.2).1))⟩
        trivial hm⟩

/-- **The decorated skeleton below a copy is the live part of the forced table below it**: for a
strictly positive law `P`, when the live part of the forced table (the rows of `σ` at `P` completed
by the start law) is formed, every copy the decorated skeleton reaches from `y` derives within its
support and `some y` is a rule of it, the decorated skeleton from `y` agrees with the live part
from `⟨some y, _⟩`, an allowed production being a kept production of positive forced weight. -/
noncomputable def skeletonSupportAgreement (σ : DecoratedSkeleton G) (s : V) {P : G.ProdFun}
    (hpos : G.IsPositiveLaw P)
    (hr : (rootedCopy G (fun _ => σ.Label) s).IsMaskProductive
      ((rootedCopy G (fun _ => σ.Label) s).supportMask
        (rootTable G (fun _ => σ.Label) s (σ.startLaw s) (σ.rows P))) none)
    (y : Σ _ : V, σ.Label)
    (hgen : ∀ x, σ.skeleton.Reach y x → (rootedCopy G (fun _ => σ.Label) s).IsMaskProductive
      ((rootedCopy G (fun _ => σ.Label) s).supportMask
        (rootTable G (fun _ => σ.Label) s (σ.startLaw s) (σ.rows P))) (some x))
    (hy : some y ∈ (rootedCopy G (fun _ => σ.Label) s).keptReachSet
      ((rootedCopy G (fun _ => σ.Label) s).supportMask
        (rootTable G (fun _ => σ.Label) s (σ.startLaw s) (σ.rows P))) none hr) :
    σ.skeleton.ReachAgreement (livePart G (fun _ => σ.Label) s
      (rootTable G (fun _ => σ.Label) s (σ.startLaw s) (σ.rows P)) hr) y ⟨some y, hy⟩ where
  ruleEquiv :=
    { toFun := fun S => ⟨⟨some S.1, (skeleton_reach_live σ s hpos hr y hgen hy S.2).1⟩,
        (skeleton_reach_live σ s hpos hr y hgen hy S.2).2⟩
      invFun := fun S' => ⟨(live_reach_skeleton σ s hpos hr y hy S'.2).choose,
        (live_reach_skeleton σ s hpos hr y hy S'.2).choose_spec.2⟩
      left_inv := fun S => Subtype.ext (Option.some_injective _
        (live_reach_skeleton σ s hpos hr y hy
          (skeleton_reach_live σ s hpos hr y hgen hy S.2).2).choose_spec.1.symm)
      right_inv := fun S' => Subtype.ext (Subtype.ext
        (live_reach_skeleton σ s hpos hr y hy S'.2).choose_spec.1.symm) }
  ruleEquiv_root := rfl
  productionEquiv S := Equiv.subtypeEquivRight fun e =>
    mem_allowedSet_iff_kept σ s hpos y hgen S.2 e
  mult_eq _ _ _ := rfl
  cost_eq _ _ := rfl

/-- **Below every copy the live part of the forced table agrees with the decorated skeleton, and
its door share vector is the installed shares.** Let `G` be admissible with start `s` at the charge
`γ`, `m` a share vector and `σ` a setting. The live part of the forced table is formed (the root
derives within its support). For every copy `y` the root reaches through the support
of the forced table, `some y` is a rule of the live part and an agreement carries the live part
from `⟨some y, _⟩` onto the decorated
skeleton from `y`; the named law of the table there is the masked rows; and at every positive
charge `γ′` of the live part equal to the lifted charge on the matched copies, some share vector
of the live part prices to the named law of the table, and every such share vector is the
installed shares on the matched copies. -/
theorem forced_liveRows_reachAgreement (G : Skeleton V) (s : V) (γ m : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m) (σ : DecoratedSkeleton G) :
    ∃ hr : (rootedCopy G (fun _ => σ.Label) s).IsMaskProductive
        ((rootedCopy G (fun _ => σ.Label) s).supportMask
          (rootTable G (fun _ => σ.Label) s (σ.startLaw s) (σ.rows (G.chart γ m)))) none,
    ∀ (y : Σ _ : V, σ.Label),
      CountFlow.UsedReaches (rootedCopy G (fun _ => σ.Label) s)
        (fun T e => e ∈ (rootedCopy G (fun _ => σ.Label) s).supportMask
          (rootTable G (fun _ => σ.Label) s (σ.startLaw s) (σ.rows (G.chart γ m))) T) none
        (some y) →
      ∃ hmem : some y ∈ (rootedCopy G (fun _ => σ.Label) s).keptReachSet
          ((rootedCopy G (fun _ => σ.Label) s).supportMask
            (rootTable G (fun _ => σ.Label) s (σ.startLaw s) (σ.rows (G.chart γ m)))) none hr,
      ∃ a : (livePart G (fun _ => σ.Label) s
          (rootTable G (fun _ => σ.Label) s (σ.startLaw s) (σ.rows (G.chart γ m))) hr
          ).ReachAgreement σ.skeleton ⟨some y, hmem⟩ y,
        (∀ S p, liveRows G (fun _ => σ.Label) s
            (rootTable G (fun _ => σ.Label) s (σ.startLaw s) (σ.rows (G.chart γ m))) hr S.1 p =
          σ.maskedRows (G.chart γ m) (a.ruleEquiv S).1 (a.productionEquiv S p)) ∧
        ∀ γ' : (livePart G (fun _ => σ.Label) s
            (rootTable G (fun _ => σ.Label) s (σ.startLaw s) (σ.rows (G.chart γ m))) hr).ProdFun,
          (livePart G (fun _ => σ.Label) s
            (rootTable G (fun _ => σ.Label) s (σ.startLaw s)
              (σ.rows (G.chart γ m))) hr).IsPositiveCharge γ' →
          (∀ S p, γ' S.1 p = σ.liftedCharge γ (a.ruleEquiv S).1 (a.productionEquiv S p)) →
          (∃ m' : (livePart G (fun _ => σ.Label) s
              (rootTable G (fun _ => σ.Label) s (σ.startLaw s) (σ.rows (G.chart γ m))) hr).ProdFun,
            (livePart G (fun _ => σ.Label) s
              (rootTable G (fun _ => σ.Label) s (σ.startLaw s)
                (σ.rows (G.chart γ m))) hr).IsShareVector m' ∧
            (livePart G (fun _ => σ.Label) s
                (rootTable G (fun _ => σ.Label) s (σ.startLaw s)
                  (σ.rows (G.chart γ m))) hr).chart γ' m' =
              liveRows G (fun _ => σ.Label) s
                (rootTable G (fun _ => σ.Label) s (σ.startLaw s) (σ.rows (G.chart γ m))) hr) ∧
          ∀ m' : (livePart G (fun _ => σ.Label) s
              (rootTable G (fun _ => σ.Label) s (σ.startLaw s) (σ.rows (G.chart γ m))) hr).ProdFun,
            (livePart G (fun _ => σ.Label) s
              (rootTable G (fun _ => σ.Label) s (σ.startLaw s)
                (σ.rows (G.chart γ m))) hr).IsShareVector m' →
            (livePart G (fun _ => σ.Label) s
                (rootTable G (fun _ => σ.Label) s (σ.startLaw s)
                  (σ.rows (G.chart γ m))) hr).chart γ' m' =
              liveRows G (fun _ => σ.Label) s
                (rootTable G (fun _ => σ.Label) s (σ.startLaw s) (σ.rows (G.chart γ m))) hr →
            ∀ S p, m' S.1 p =
              σ.installedShares γ (G.chart γ m) (a.ruleEquiv S).1 (a.productionEquiv S p) := by
  obtain ⟨hP, hpos, hsub⟩ := ChargedChartBijection.chart_mem hadm.productive
    hadm.charge_pos hm
  obtain ⟨hsum, -, hr, hsize⟩ := forced_liveConditions G s γ m hadm hm σ
  obtain ⟨hprod', -, -, -, hdoor⟩ := door_liveRows G (fun _ => σ.Label) s _ hr hsize
  set ω := rootTable G (fun _ => σ.Label) s (σ.startLaw s) (σ.rows (G.chart γ m)) with hω
  have hrows := isProperLaw_rows (σ := σ) hP.1
  have hrsub := σ.isSubcriticalLaw_rows hP hsub
  have hZ1 : ∀ x, NamedLaw.treeTotal (σ.rows (G.chart γ m)) x = 1 := fun x => by
    rw [NamedLaw.treeTotal, ← TreeSystem.tsum_ofReal_prob_eq_treeTotal _ hrows.1,
      tsum_ofReal_prob_eq_one hrows hrsub]
  have hωnn := rootTable_nonneg G (fun _ => σ.Label) s (σ.startLaw s) (σ.startLaw_nonneg s)
    hrows.1
  have hZs : ∀ x, NamedLaw.treeTotal ω (some x) = 1 := fun x => by
    rw [hω, treeTotal_rootTable_some G (fun _ => σ.Label) s (σ.startLaw s) hrows.1]
    exact hZ1 x
  have hZ : ∀ T, NamedLaw.treeTotal ω T = 1 := by
    rintro (_ | x)
    · rw [treeTotal_root G (fun _ => σ.Label) s (σ.startLaw s)
        (isWeightTableOn_rootTable G (fun _ => σ.Label) s (σ.startLaw s) hrows.1
          (σ.startLaw_nonneg s))]
      rw [← hω]
      simp only [hZs, mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => σ.startLaw_nonneg s a, hsum,
        ENNReal.ofReal_one]
    · exact hZs x
  have hZl : ∀ T, NamedLaw.treeTotal (liveTable G (fun _ => σ.Label) s ω hr) T = 1 :=
    fun T => (treeTotal_supportTable ω hr T).trans (hZ T.1)
  have hlr : ∀ S p, liveRows G (fun _ => σ.Label) s ω hr S p = ω S.1 p.1 := by
    intro S p
    change (livePart G (fun _ => σ.Label) s ω hr).namedRows
      (liveTable G (fun _ => σ.Label) s ω hr) S p = _
    rw [NamedLaw.namedRows_apply_treeTotal _
      fun T q => (liveTable_pos G (fun _ => σ.Label) s ω hr T q).le]
    simp only [hZl, one_pow, Finset.prod_const_one, ENNReal.toReal_one, mul_one, div_one]
    rfl
  have hgen : ∀ x, (rootedCopy G (fun _ => σ.Label) s).IsMaskProductive
      ((rootedCopy G (fun _ => σ.Label) s).supportMask ω) (some x) := fun x =>
    ((rootedCopy G (fun _ => σ.Label) s).isMaskProductive_support_iff ω (some x)).2
      (by rw [hZs x]; exact one_ne_zero)
  refine ⟨hr, fun y hy => ?_⟩
  have hmem := mem_productiveSupport_of_reach ω hr
    (fun R _ => by rw [hZ R]; exact one_ne_zero) hy
  let c := σ.skeletonSupportAgreement s hpos hr y (fun x _ => hgen x) hmem
  have hrowsc : ∀ S p, liveRows G (fun _ => σ.Label) s ω hr (c.ruleEquiv S).1
      (c.productionEquiv S p) = σ.maskedRows (G.chart γ m) S.1 p := fun S p => by
    rw [hlr]
    rfl
  have hrowsa : ∀ S p, liveRows G (fun _ => σ.Label) s ω hr S.1 p =
      σ.maskedRows (G.chart γ m) (c.symm.ruleEquiv S).1 (c.symm.productionEquiv S p) :=
    fun S p => (ReachAgreement.symm_read c _ _ hrowsc S p).symm
  refine ⟨hmem, c.symm, hrowsa, fun γ' hγ' hlift => ⟨(hdoor γ' hγ').exists,
    fun m' hm' hchart S p => ?_⟩⟩
  rw [ImportedLaw.eq_chartInv_of_chart_eq hprod' hγ' hm' hchart]
  exact (ReachAgreement.chartInv_eq c.symm (fun S hS p => (hlift ⟨S, hS⟩ p).symm)
    (fun S hS p => (hrowsa ⟨S, hS⟩ p).symm) S.1 S.2 p).symm

end DecoratedSkeleton

end Laps

end PricedGrammars
