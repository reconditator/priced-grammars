/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.Diversity.DiversityPricing
public import PricedGrammars.Skeleton.ComponentStructure
public import PricedGrammars.Skeleton.Masks
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Diversity.DiversityTicket
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.CutSkeletonChartRadius
import PricedGrammars.Pricing.ExpectedChargeSupersolutions
import PricedGrammars.Pricing.PreconditionPricing
import PricedGrammars.Skeleton.ReachAcyclicDerivations

/-!
# Masks and the Diversity base

A mask keeps a set `A R` of productions at every rule, nonempty at every rule
(a kept set, `Skeleton.KeptSet`); the masked skeleton `G.maskSub A` has the kept productions
only. This file reads the Diversity accounting through a mask in its two
modes.

* **A new base.** When every rule the start still reaches in the masked skeleton is productive
  there, the preconditioned masked skeleton is a productive
  skeleton in its own right: its Diversity export vector exists and is unique, its
  charge lies in `(0, 1]`, and its base law is proper, strictly positive and subcritical; the exit
  balancing then applies to it verbatim.
* **A restriction, no new base.** The frozen Diversity charge of `G`, read through the mask on the
  cut skeleton of `G`, is a positive charge; when the rules the start still reaches are productive
  as above, its chart at any family of shares that is a share vector on the preconditioned masked
  skeleton is proper, strictly positive and subcritical there, and surviving exits stand in the
  ratio of the shares times the ratio of the counts below.
* **The condensation moves.** A mask removing every stay of a rule leaves the rule alone in an
  acyclic component of the masked skeleton; an explicit three-rule skeleton shows a mask splitting a
  cyclic component.

## Main results

* The new base of an admissible mask is read off the preconditioned masked skeleton
  (`Skeleton.productive_precondition`, in
  `PricedGrammars.Skeleton.GrammarSkeleton`): there the Diversity export vector at
  equal shares exists, is unique and is the Diversity export vector
  (`Skeleton.diversityExportVectorAt_ticket`), and the Diversity base law is proper, strictly
  positive and subcritical (`Skeleton.diversityRows_isProperLaw_and_summable`).
* `Skeleton.precondition_chart` — the chart of a preconditioned skeleton reads the ambient
  chart.
* `Skeleton.maskSplitWitness_component` — a mask splitting a cyclic component
  (`Skeleton.isKeptSet_maskSplitWitnessMask`: the splitting mask is a kept set).
* `Skeleton.maskSub_cut_chart_safe`, `Skeleton.maskSub_cut_chart_div_eq_of_isExit` —
  the restriction mode.

## Modeling decisions

* **Pricing coordinates only.** Laws are pricing outputs (charts) at charges and shares. The
  restriction reads the frozen charge of `G` through the mask as a data charge.
* **Preconditioning.** Rules the mask cuts off from the start are pruned by preconditioning; the
  statements about laws are made on the preconditioned masked skeleton, whose rules are those
  the start reaches.
* **Graph facts from other modules.** That the gate makes the preconditioned
  skeleton productive is `Skeleton.productive_precondition` of
  `GrammarSkeleton`; that masking only removes references, that a component of the masked
  skeleton sits in a component of the skeleton, and that a rule stripped of its stays is alone and
  acyclic are `ReachAcyclicDerivations`'s (`Condensation.reach_of_reach_maskSub`, stated along
  any family of productions, and its reading on the masked grammar of a kept set
  `Condensation.reach_of_reach_maskSub_keptSet`;
  `Condensation.mem_component_of_mem_component_maskSub`,
  `Skeleton.component_maskSub_eq_singleton_of_forall_not_isStay`). All are used here.
* **The mask is a kept set.** The restriction-mode statements take the mask as a
  `Skeleton.KeptSet`; a kept set keeps a production at every rule by its definition, so the bundle
  narrows nothing.
* **Shares read at reached rules.** In the restriction mode the family of shares is arbitrary at
  rules the start does not reach; only its values at reached rules are assumed to form a share
  vector.

## Scope

`Skeleton.maskSplitWitness` is a witness: a hand-built three-rule grammar on which a mask
splits a cyclic component; it is not a result about every admissible grammar.
The new-base statements are the Diversity theory instantiated at the preconditioned
masked skeleton. Nothing is claimed here about how the Diversity export vector of the masked
skeleton compares with the Diversity export vector of `G` at rules on a cycle.

## Tags

witness, mask, closed face, Diversity base, precondition, condensation, cut skeleton, chart
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

section Gate

variable {V : Type*} [Fintype V]

/-! ### The gate -/

end Gate

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### An admissible mask solves a new base -/


/-! ### The condensation under a mask -/

/-! ### A mask splitting a cyclic component -/

/-- **The split skeleton.** Three rules `0, 1, 2` with two productions each:
`0 → ⟨1⟩ | a`, `1 → ⟨0⟩ | ⟨2⟩`, `2 → ⟨1⟩ | b`. One cyclic component `{0, 1, 2}`. -/
abbrev maskSplitWitness : Skeleton (Fin 3) where
  Production := fun _ => Fin 2
  eFin := fun _ => inferInstance
  nonempty := fun _ => inferInstance
  mult := fun R p S =>
    if R = 0 ∧ p.val = 0 ∧ S = 1 then 1
    else if R = 1 ∧ p.val = 0 ∧ S = 0 then 1
    else if R = 1 ∧ p.val = 1 ∧ S = 2 then 1
    else if R = 2 ∧ p.val = 0 ∧ S = 1 then 1
    else 0
  cost := fun _ _ => 0
  cost_nonneg := fun _ _ => le_refl 0

/-- **The splitting mask** on the split skeleton: delete `1 → ⟨2⟩`, keep every other
production. -/
def maskSplitWitnessMask : ∀ R, Finset (maskSplitWitness.Production R) :=
  fun R => if R = 1 then {(0 : Fin 2)} else Finset.univ

/-- The splitting mask on the split skeleton keeps a production at every rule: it is a kept set. -/
theorem isKeptSet_maskSplitWitnessMask : maskSplitWitness.IsKeptSet maskSplitWitnessMask :=
  fun R => ⟨0, by unfold maskSplitWitnessMask; split_ifs <;> simp⟩

/-- No rule of the masked split skeleton references rule `2`. -/
theorem not_refs_maskSplitWitness_two (X : Fin 3) :
    ¬ Condensation.Refs
      (maskSplitWitness.maskSub ⟨maskSplitWitnessMask, isKeptSet_maskSplitWitnessMask⟩) X 2 := by
  rintro ⟨⟨p, hp⟩, h⟩
  fin_cases X <;> fin_cases p <;> first | exact h rfl | exact absurd hp (by decide)

/-- No rule of the masked split skeleton reaches rule `2` along a nonempty chain of references. -/
theorem not_reach_maskSplitWitness_two (X : Fin 3) :
    ¬ Condensation.ReachByStep
      (maskSplitWitness.maskSub ⟨maskSplitWitnessMask, isKeptSet_maskSplitWitnessMask⟩) X 2 := by
  intro h
  obtain ⟨c, _, hc⟩ := Relation.TransGen.tail'_iff.mp h
  exact not_refs_maskSplitWitness_two c hc

/-- **A mask splits a cyclic component.** On the split skeleton the component of `0` is `{0, 1, 2}`;
after the splitting mask the component of `0` is `{0, 1}`, the component of `2` is `{2}`, and it is
acyclic. -/
theorem maskSplitWitness_component :
    Condensation.component maskSplitWitness 0 = {0, 1, 2} ∧
    Condensation.component
      (maskSplitWitness.maskSub ⟨maskSplitWitnessMask, isKeptSet_maskSplitWitnessMask⟩) 0 = {0, 1} ∧
    Condensation.component
      (maskSplitWitness.maskSub ⟨maskSplitWitnessMask, isKeptSet_maskSplitWitnessMask⟩) 2 = {2} ∧
    Condensation.IsAcyclicComponent
      (maskSplitWitness.maskSub ⟨maskSplitWitnessMask, isKeptSet_maskSplitWitnessMask⟩) 2 := by
  have r01 : Condensation.Refs maskSplitWitness 0 1 := ⟨(0 : Fin 2), by decide⟩
  have r10 : Condensation.Refs maskSplitWitness 1 0 := ⟨(0 : Fin 2), by decide⟩
  have r12 : Condensation.Refs maskSplitWitness 1 2 := ⟨(1 : Fin 2), by decide⟩
  have r21 : Condensation.Refs maskSplitWitness 2 1 := ⟨(0 : Fin 2), by decide⟩
  have m01 : Condensation.Refs
      (maskSplitWitness.maskSub ⟨maskSplitWitnessMask, isKeptSet_maskSplitWitnessMask⟩) 0 1 :=
    ⟨⟨(0 : Fin 2), by simp [maskSplitWitnessMask]⟩, by decide⟩
  have m10 : Condensation.Refs
      (maskSplitWitness.maskSub ⟨maskSplitWitnessMask, isKeptSet_maskSplitWitnessMask⟩) 1 0 :=
    ⟨⟨(0 : Fin 2), by simp [maskSplitWitnessMask]⟩, by decide⟩
  have hc2 : Condensation.component
      (maskSplitWitness.maskSub ⟨maskSplitWitnessMask, isKeptSet_maskSplitWitnessMask⟩) 2 =
        {2} := by
    ext S
    rw [Condensation.mem_component_iff, Finset.mem_singleton]
    constructor
    · rintro (hS | ⟨_, h2⟩)
      · exact hS
      · exact (not_reach_maskSplitWitness_two S h2).elim
    · exact Or.inl
  refine ⟨?_, ?_, hc2, hc2, fun h => not_refs_maskSplitWitness_two 2 h⟩
  · ext S
    rw [Condensation.mem_component_iff]
    fin_cases S
    · simp
    · simp only [Fin.mk_one, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun _ => by decide, fun _ => Or.inr ⟨.single r01, .single r10⟩⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun _ => by decide, fun _ => Or.inr ⟨(Relation.TransGen.single r01).tail r12,
        (Relation.TransGen.single r21).tail r10⟩⟩
  · ext S
    rw [Condensation.mem_component_iff]
    fin_cases S
    · simp
    · simp only [Fin.mk_one, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun _ => by decide, fun _ => Or.inr ⟨.single m01, .single m10⟩⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      refine ⟨?_, fun h => absurd h (by decide)⟩
      rintro (h | ⟨h, _⟩)
      · exact absurd h (by decide)
      · exact (not_reach_maskSplitWitness_two 0 h).elim

/-! ### Restriction mode: the frozen charge on the masked cut -/

omit [DecidableEq V] in
/-- **The chart of a preconditioned skeleton reads the ambient chart.** At a rule the start
reaches, the chart of the preconditioned skeleton at the restricted charge and shares is the chart
of the skeleton. -/
theorem precondition_chart (H : Skeleton V) (s : V) (γ m : H.ProdFun) (R : V)
    (hR : R ∈ H.reachSet s) (p : H.Production R) :
    (H.precondition s).chart (H.restrictProdFun s γ) (H.restrictProdFun s m) ⟨R, hR⟩ p =
      H.chart γ m R p := by
  have hW : (H.precondition s).chargedLfp (H.restrictProdFun s γ) (H.restrictProdFun s m) =
      fun T => H.chargedLfp γ m T.1 :=
    funext fun T => H.precondition_chargedLfp s γ m T.1 T.2
  rw [chart_eq, chart_eq, hW]
  exact H.precondition_pricingOutput s γ m (H.chargedLfp γ m) R hR p

omit [DecidableEq V] in
/-- **Reachability in a preconditioned skeleton gives ambient reachability**: a nonempty chain of
references there is one in the skeleton. -/
theorem chargedReach_of_reach_precondition (H : Skeleton V) (s : V)
    {R S : {R : V // R ∈ H.reachSet s}} (h : Condensation.ReachByStep (H.precondition s) R S) :
    Condensation.ReachByStep H R.1 S.1 := by
  induction h with
  | single hr => obtain ⟨p, hp⟩ := hr; exact .single ⟨p, hp⟩
  | tail _ hr ih => obtain ⟨p, hp⟩ := hr; exact ih.tail ⟨p, hp⟩

/-- **A component of a preconditioned skeleton sits in the ambient component.** -/
theorem mem_component_of_mem_component_precondition (H : Skeleton V) (s : V)
    {R S : {R : V // R ∈ H.reachSet s}} (h : S ∈ Condensation.component (H.precondition s) R) :
    S.1 ∈ Condensation.component H R.1 := by
  rw [Condensation.mem_component_iff] at h ⊢
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl (congrArg Subtype.val h)
  · exact Or.inr ⟨chargedReach_of_reach_precondition H s h1,
      chargedReach_of_reach_precondition H s h2⟩

/-- A reference of the masked cut skeleton of `G` is a reference of the masked skeleton. -/
private theorem mult_maskSub_ne_zero_of_mult_maskSub_cutGraph_ne_zero (G : Skeleton V)
    (A : G.KeptSet) {T S : V} (q : ((Condensation.cutGraph G).maskSub A).Production T)
    (h : ((Condensation.cutGraph G).maskSub A).mult T q S ≠ 0) :
    (G.maskSub A).mult T q S ≠ 0 := by
  by_cases hS : S ∈ Condensation.component G T
  · have e : ((Condensation.cutGraph G).maskSub A).mult T q S = G.mult T q.1 S :=
      Condensation.cutGraph_mult_of_mem G q.1 hS
    rwa [e] at h
  · exact absurd (Condensation.cutGraph_mult_of_not_mem G q.1 hS) h

open Condensation in
/-- **The chart rows of the masked cut at a reached rule.** `γ` is a positive charge on the masked
cut skeleton of `G`, every rule the start reaches in the masked skeleton is productive there, and
`m` restricted to those rules is a share vector of the preconditioned masked skeleton. Then at
every rule `R` the start reaches, the chart row of the masked cut is positive and sums to one, and
the solved charge of `R` there is nonnegative. -/
theorem chart_maskSub_cutGraph_row_of_reach (G : Skeleton V) (s : V) (A : G.KeptSet)
    (hgate : ∀ R, (G.maskSub A).Reach s R → (G.maskSub A).IsProductive R)
    {γ : ((cutGraph G).maskSub A).ProdFun} (hγpos : ((cutGraph G).maskSub A).IsPositiveCharge γ)
    (m : (G.maskSub A).ProdFun)
    (hm : ((G.maskSub A).precondition s).IsShareVector ((G.maskSub A).restrictProdFun s m))
    {R : V} (hR : (G.maskSub A).Reach s R) :
    (∀ p, 0 < ((cutGraph G).maskSub A).chart γ m R p) ∧
      ∑ p, ((cutGraph G).maskSub A).chart γ m R p = 1 ∧
      0 ≤ ((cutGraph G).maskSub A).chargedLfp γ m R := by
  have hHM : ∀ (T S : V) (q : ((cutGraph G).maskSub A).Production T),
      ((cutGraph G).maskSub A).mult T q S ≠ 0 → (G.maskSub A).mult T q S ≠ 0 :=
    fun T S q h => mult_maskSub_ne_zero_of_mult_maskSub_cutGraph_ne_zero G A q h
  have hreach : ∀ {T : V}, ((cutGraph G).maskSub A).Reach R T → (G.maskSub A).Reach s T := by
    intro T hT
    induction hT with
    | refl => exact hR
    | step _ q _ hq ih =>
      exact (G.maskSub A).reach_of_reach_of_mult_ne_zero ih q (hHM _ _ q hq)
  -- the local preconditioned cut at `R`
  have hmem : ∀ T : {T : V // T ∈ ((cutGraph G).maskSub A).reachSet R},
      T.1 ∈ (G.maskSub A).reachSet s := fun T =>
    ((G.maskSub A).mem_reachSet).2 (hreach ((((cutGraph G).maskSub A).mem_reachSet).1 T.2))
  have hprod : (((cutGraph G).maskSub A).precondition R).Productive :=
    ((cutGraph G).maskSub A).productive_precondition R fun T hT =>
      isProductive_of_productionMap (G.maskSub A) (H := ((cutGraph G).maskSub A)) (fun _ p => p)
        (fun T' p S hS => hHM T' S p hS) (hgate T (hreach hT))
  have hmpos : ∀ T (p : (((cutGraph G).maskSub A).precondition R).Production T),
      0 < ((cutGraph G).maskSub A).restrictProdFun R m T p :=
    fun T p => hm.1 ⟨T.1, hmem T⟩ p
  have hshare : (((cutGraph G).maskSub A).precondition R).IsShareVector
      (((cutGraph G).maskSub A).restrictProdFun R m) :=
    ⟨hmpos, fun T => hm.2 ⟨T.1, hmem T⟩⟩
  have hγ' : (((cutGraph G).maskSub A).precondition R).IsPositiveCharge
      (((cutGraph G).maskSub A).restrictProdFun R γ) :=
    fun T p => hγpos T.1 p
  have hc := ChargedChartBijection.chart_mem hprod hγ' hshare
  have hself : R ∈ ((cutGraph G).maskSub A).reachSet R :=
    ((cutGraph G).maskSub A).self_mem_reachSet R
  refine ⟨fun p => ?_, ?_, ?_⟩
  · exact lt_of_lt_of_eq (hc.2.1 ⟨R, hself⟩ p) (precondition_chart _ R γ m R hself p)
  · refine Eq.trans (Finset.sum_congr rfl fun p _ => ?_) (hc.1.2 ⟨R, hself⟩)
    exact (precondition_chart _ R γ m R hself p).symm
  · have := ChargedLfp.chargedLfp_nonneg (fun T p => (hγ' T p).le) (fun T p => (hmpos T p).le)
      ⟨R, hself⟩
    rwa [((cutGraph G).maskSub A).precondition_chargedLfp R γ m R hself] at this

open Condensation in
/-- **The frozen charge on the masked cut: a safe restriction.** Read the Diversity charge of `G`
through a mask on the cut skeleton of `G` (a positive charge there,
`Skeleton.diversityCharge_pos`). If every rule the start reaches in the masked skeleton is
productive there, then for any family of shares whose values at
the rules the start reaches form a share vector of the preconditioned masked skeleton, the chart is
proper, strictly positive and subcritical on the preconditioned masked skeleton. -/
theorem maskSub_cut_chart_safe (G : Skeleton V) (s : V) (A : G.KeptSet)
    (hgate : ∀ R, (G.maskSub A).Reach s R → (G.maskSub A).IsProductive R)
    (m : (G.maskSub A).ProdFun)
    (hm : ((G.maskSub A).precondition s).IsShareVector ((G.maskSub A).restrictProdFun s m)) :
    ((G.maskSub A).precondition s).IsProperLaw (fun R p =>
      ((Condensation.cutGraph G).maskSub A).chart (fun R p => G.diversityCharge R p.1) m R.1 p) ∧
    ((G.maskSub A).precondition s).IsPositiveLaw (fun R p =>
      ((Condensation.cutGraph G).maskSub A).chart (fun R p => G.diversityCharge R p.1) m R.1 p) ∧
    ((G.maskSub A).precondition s).IsSubcriticalLaw (fun R p =>
      ((Condensation.cutGraph G).maskSub A).chart
        (fun R p => G.diversityCharge R p.1) m R.1 p) := by
  set γ : ((cutGraph G).maskSub A).ProdFun := fun R p => G.diversityCharge R p.1 with hγ
  set Γ := ((cutGraph G).maskSub A).chargedLfp γ m with hΓdef
  have hγpos : ((cutGraph G).maskSub A).IsPositiveCharge γ :=
    fun R p => G.diversityCharge_pos R p.1
  -- a reference of the masked cut is a reference of the masked skeleton, inside the component
  have hHmult : ∀ (T S : V) (q : ((cutGraph G).maskSub A).Production T),
      ((cutGraph G).maskSub A).mult T q S = if S ∈ component G T then G.mult T q.1 S else 0 := by
    intro T S q
    by_cases hS : S ∈ component G T
    · rw [if_pos hS]; exact cutGraph_mult_of_mem G q.1 hS
    · rw [if_neg hS]; exact cutGraph_mult_of_not_mem G q.1 hS
  have hHM : ∀ (T S : V) (q : ((cutGraph G).maskSub A).Production T),
      ((cutGraph G).maskSub A).mult T q S ≠ 0 → (G.maskSub A).mult T q S ≠ 0 :=
    fun T S q h => mult_maskSub_ne_zero_of_mult_maskSub_cutGraph_ne_zero G A q h
  have hrow : ∀ R, (G.maskSub A).Reach s R →
      (∀ p, 0 < ((cutGraph G).maskSub A).chart γ m R p) ∧
        ∑ p, ((cutGraph G).maskSub A).chart γ m R p = 1 ∧ 0 ≤ Γ R :=
    fun R hR => chart_maskSub_cutGraph_row_of_reach G s A hgate hγpos m hm hR
  have hΓ : ∀ T, (G.maskSub A).Reach s T → 0 ≤ Γ T := fun T hT => (hrow T hT).2.2
  have hmemD : ∀ R : {R : V // R ∈ (G.maskSub A).reachSet s}, (G.maskSub A).Reach s R.1 :=
    fun R => ((G.maskSub A).mem_reachSet).1 R.2
  -- the production charges of the masked cut at a reached rule
  have hcond : ∀ R, (G.maskSub A).Reach s R → ∀ p : ((cutGraph G).maskSub A).Production R,
      γ R p ≤ ((cutGraph G).maskSub A).prodCharge γ Γ p := by
    intro R hR p
    refine le_add_of_nonneg_right (Finset.sum_nonneg fun T _ => ?_)
    by_cases hT : ((cutGraph G).maskSub A).mult R p T = 0
    · rw [hT, Nat.cast_zero, zero_mul]
    · exact mul_nonneg (Nat.cast_nonneg _)
        (hΓ T ((G.maskSub A).reach_of_reach_of_mult_ne_zero hR p (hHM _ _ p hT)))
  refine ⟨⟨fun R p => ((hrow R.1 (hmemD R)).1 p).le,
    fun R => (hrow R.1 (hmemD R)).2.1⟩, fun R p => (hrow R.1 (hmemD R)).1 p, ?_⟩
  -- subcriticality through the cut of the preconditioned masked skeleton
  set Q : ((G.maskSub A).precondition s).ProdFun :=
    fun R p => ((cutGraph G).maskSub A).chart γ m R.1 p with hQ
  have hQ0 : ∀ R (p : ((G.maskSub A).precondition s).Production R), 0 ≤ Q R p :=
    fun R p => ((hrow R.1 (hmemD R)).1 p).le
  have hQprop : (cutGraph ((G.maskSub A).precondition s)).IsProperLaw Q :=
    ⟨hQ0, fun R => (hrow R.1 (hmemD R)).2.1⟩
  set γP : (cutGraph ((G.maskSub A).precondition s)).ProdFun :=
    fun R p => G.diversityCharge R.1 p.1 with hγP
  have hγP : (cutGraph ((G.maskSub A).precondition s)).IsPositiveCharge γP :=
    fun R p => G.diversityCharge_pos R.1 p.1
  set x : {R : V // R ∈ (G.maskSub A).reachSet s} → ℝ := fun T => Γ T.1 with hx
  have hx0 : 0 ≤ x := fun T => hΓ T.1 (hmemD T)
  refine (isSubcriticalLaw_cutGraph_iff ((G.maskSub A).precondition s) hQ0).mp
    (isSubcriticalLaw_of_sum_mul_prodChargeFun_le (cutGraph ((G.maskSub A).precondition s))
      hγP hQprop hx0 fun R => ?_)
  -- compare the production charges of the two cuts
  have hle : ∀ p : ((G.maskSub A).precondition s).Production R,
      (cutGraph ((G.maskSub A).precondition s)).prodChargeFun γP x R p ≤
        ((cutGraph G).maskSub A).prodCharge γ Γ (R := R.1) p := by
    intro p
    refine (prodChargeFun_apply (cutGraph ((G.maskSub A).precondition s)) γP x
      (R := R) p).trans_le ?_
    refine add_le_add le_rfl ?_
    have hsub : ∑ S : {R : V // R ∈ (G.maskSub A).reachSet s},
          ((cutGraph ((G.maskSub A).precondition s)).mult R p S : ℝ) * x S ≤
        ∑ S : {R : V // R ∈ (G.maskSub A).reachSet s},
          (((cutGraph G).maskSub A).mult R.1 p S.1 : ℝ) * Γ S.1 := by
      refine Finset.sum_le_sum fun S _ => ?_
      by_cases hS : S ∈ component ((G.maskSub A).precondition s) R
      · have e2 := hHmult R.1 S.1 p
        rw [if_pos (mem_component_of_mem_component_maskSub G A
          (mem_component_of_mem_component_precondition (G.maskSub A) s hS))] at e2
        exact le_of_eq (congrArg (fun k : ℕ => (k : ℝ) * Γ S.1)
          ((cutGraph_mult_of_mem ((G.maskSub A).precondition s) p hS).trans e2.symm))
      · rw [cutGraph_mult_of_not_mem ((G.maskSub A).precondition s) p hS, Nat.cast_zero,
          zero_mul]
        exact mul_nonneg (Nat.cast_nonneg _) (hx0 S)
    refine hsub.trans (le_of_eq ?_)
    rw [Finset.sum_coe_sort ((G.maskSub A).reachSet s)
      (fun T => (((cutGraph G).maskSub A).mult R.1 p T : ℝ) * Γ T)]
    refine Finset.sum_subset (Finset.subset_univ _) fun T _ hT => ?_
    by_cases h0 : ((cutGraph G).maskSub A).mult R.1 p T = 0
    · rw [h0, Nat.cast_zero, zero_mul]
    · exact (hT (((G.maskSub A).mem_reachSet).2
        ((G.maskSub A).reach_of_reach_of_mult_ne_zero (hmemD R) p (hHM _ _ p h0)))).elim
  have hnR : (((cutGraph G).maskSub A).n R.1 : ℝ) ≠ 0 := by
    have := ((G.maskSub A)).n_ne_zero R.1
    exact Nat.cast_ne_zero.mpr this
  calc ∑ p : ((G.maskSub A).precondition s).Production R,
        Q R p * (cutGraph ((G.maskSub A).precondition s)).prodChargeFun γP x R p
      ≤ ∑ p : ((G.maskSub A).precondition s).Production R,
        Q R p * ((cutGraph G).maskSub A).prodCharge γ Γ (R := R.1) p :=
        Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hle p) (hQ0 R p)
    _ = ∑ p : ((G.maskSub A).precondition s).Production R,
        m R.1 p * Γ R.1 / (((cutGraph G).maskSub A).n R.1 : ℝ) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        have hw : 0 < ((cutGraph G).maskSub A).prodCharge γ Γ (R := R.1) p :=
          (hγpos R.1 p).trans_le (hcond R.1 (hmemD R) p)
        change m R.1 p * Γ R.1 / ((((cutGraph G).maskSub A).n R.1 : ℝ) *
            ((cutGraph G).maskSub A).prodCharge γ Γ (R := R.1) p) *
            ((cutGraph G).maskSub A).prodCharge γ Γ (R := R.1) p =
          m R.1 p * Γ R.1 / (((cutGraph G).maskSub A).n R.1 : ℝ)
        field_simp
    _ = x R := by
        change ∑ p : (G.maskSub A).Production R.1,
          m R.1 p * Γ R.1 / (((cutGraph G).maskSub A).n R.1 : ℝ) = Γ R.1
        have hsum : ∑ p : (G.maskSub A).Production R.1, m R.1 p =
            (((cutGraph G).maskSub A).n R.1 : ℝ) := hm.2 R
        rw [← Finset.sum_div, ← Finset.sum_mul, hsum]
        field_simp

open Condensation in
/-- **Exits on the masked cut stand in the ratio of shares times counts below.** Let every rule the
start reaches in the masked skeleton be productive there, and let the values of the shares at those
rules form a share vector of the preconditioned masked skeleton. Then two kept productions that are
exits of `G` at a rule the start reaches stand, under the chart of the Diversity charge on the
masked cut, in the ratio of their shares times the ratio of their counts below at the Diversity
export vector of `G`. -/
theorem maskSub_cut_chart_div_eq_of_isExit (G : Skeleton V) (s : V)
    (A : G.KeptSet)
    (hgate : ∀ R, (G.maskSub A).Reach s R → (G.maskSub A).IsProductive R)
    (m : (G.maskSub A).ProdFun)
    (hm : ((G.maskSub A).precondition s).IsShareVector ((G.maskSub A).restrictProdFun s m)) (R : V)
    (p p' : (G.maskSub A).Production R)
    (hR : (G.maskSub A).Reach s R) (hp : Condensation.IsExit G R p.1)
    (hp' : Condensation.IsExit G R p'.1) :
    ((Condensation.cutGraph G).maskSub A).chart (fun R p => G.diversityCharge R p.1) m R p /
        ((Condensation.cutGraph G).maskSub A).chart
          (fun R p => G.diversityCharge R p.1) m R p' =
      (m R p / m R p') *
        (Condensation.below G G.diversityExportVector R p.1 /
          Condensation.below G G.diversityExportVector R p'.1) := by
  set γ : ((cutGraph G).maskSub A).ProdFun := fun R p => G.diversityCharge R p.1 with hγ
  set Γ := ((cutGraph G).maskSub A).chargedLfp γ m with hΓdef
  have hHmult : ∀ (T S : V) (q : ((cutGraph G).maskSub A).Production T),
      ((cutGraph G).maskSub A).mult T q S = if S ∈ component G T then G.mult T q.1 S else 0 := by
    intro T S q
    by_cases hS : S ∈ component G T
    · rw [if_pos hS]; exact cutGraph_mult_of_mem G q.1 hS
    · rw [if_neg hS]; exact cutGraph_mult_of_not_mem G q.1 hS
  have hRmem : R ∈ (G.maskSub A).reachSet s := ((G.maskSub A).mem_reachSet).2 hR
  have hpos : 0 < ((cutGraph G).maskSub A).chart γ m R p :=
    (maskSub_cut_chart_safe G s A hgate m hm).2.1 ⟨R, hRmem⟩ p
  -- the exit ratio
  have hexit : ∀ q : ((cutGraph G).maskSub A).Production R, IsExit G R q.1 →
      ((cutGraph G).maskSub A).chart γ m R q =
        m R q * Γ R * below G G.diversityExportVector R q.1 / (((cutGraph G).maskSub A).n R) := by
    intro q hq
    have hc : ((cutGraph G).maskSub A).prodCharge γ Γ q = γ R q := by
      refine add_eq_left.mpr (Finset.sum_eq_zero fun T _ => ?_)
      rw [hHmult]
      split_ifs with hT
      · have : G.mult R q.1 T = 0 := by
          by_contra h0
          exact hq ⟨T, hT, h0⟩
        rw [this, Nat.cast_zero, zero_mul]
      · rw [Nat.cast_zero, zero_mul]
    have hb := below_pos G G.diversityExportVector G.diversityExportVector_pos R q.1
    have hγq : γ R q = (below G G.diversityExportVector R q.1)⁻¹ := rfl
    have e : ((cutGraph G).maskSub A).chart γ m R q = m R q * Γ R /
        ((((cutGraph G).maskSub A).n R : ℝ) *
          ((cutGraph G).maskSub A).prodCharge γ Γ q) := rfl
    erw [e, hc, hγq]
    field_simp
  have hΓR : Γ R ≠ 0 := by
    intro h0
    have := hpos
    have e : ((cutGraph G).maskSub A).chart γ m R p = m R p * Γ R /
        ((((cutGraph G).maskSub A).n R : ℝ) *
          ((cutGraph G).maskSub A).prodCharge γ Γ p) := rfl
    erw [e, h0] at this
    simp at this
  have hmR : ∀ q : ((cutGraph G).maskSub A).Production R, m R q ≠ 0 :=
    fun q => (hm.1 ⟨R, ((G.maskSub A).mem_reachSet).2 hR⟩ q).ne'
  have hbR : ∀ q : ((cutGraph G).maskSub A).Production R, below G G.diversityExportVector R q.1 ≠ 0
      :=
    fun q => (below_pos G G.diversityExportVector G.diversityExportVector_pos R q.1).ne'
  have hnR : (((cutGraph G).maskSub A).n R : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (((G.maskSub A)).n_ne_zero R)
  erw [hexit p hp, hexit p' hp']
  have := hmR p'
  have := hbR p'
  field_simp

end Skeleton

end PricedGrammars
