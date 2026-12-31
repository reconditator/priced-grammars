/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.ChangeShares
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Pricing.ChargedChartBijection

/-!
# Witness: the kept and the law-keeping shares differ above the changed rule

On `S → ⟨R⟩ | c | d`, `R → a | b | c`, grouping `{a, b}` under a fresh rule `X` alters the rule `R`
and leaves the productions of `S` as they are. At the unit charge and equal shares the keep vector
gives `S → ⟨R⟩` the share `1`. The law-keeping vector gives it `6/5`: the grouping raises the solved
charge of `R` from `1` to `5/3`, so the same law at `S` is priced from other shares.

## Main definitions

* `GroupingAboveWitness.graph` — the grammar; `GroupingAboveWitness.pairGrouping` — the grouping of
  `{a, b}`.
* `GroupingAboveWitness.lawVector` — the law-keeping vector: `(6/5, 9/10, 9/10)` at `S`, `8/5` on
  `R → ⟨X⟩`, `2/5` on `c`, `1` at `X`.

## Main results

* `GroupingAboveWitness.keep_ne_law_above` — the grouping leaves the three productions of `S` as
  they are; its keep vector is `1` on `S → ⟨R⟩` and its law-keeping vector `6/5`.

## Modeling decisions

* The two productions `c` and `d` of `S` keep the arithmetic rational and are otherwise idle.
* The law-keeping vector is found by exhibiting it: it is a share vector whose pricing is the law
  carried along the tree map, and the chart is injective on share vectors.

## Scope

One grammar at the unit charge and equal shares.

## Tags

witness, grouping, keep policy, law-keeping share vector, locality
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace GroupingAboveWitness

open Skeleton

/-- **The witness grammar** `S → ⟨R⟩ | c | d`, `R → a | b | c` on the rules `0` (`S`) and `1` (`R`):
production `0` of `S` references `R` once, every other production references nothing; every
surcharge is zero. -/
abbrev graph : Skeleton (Fin 2) where
  Production _ := Fin 3
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult T p U := if T = 0 ∧ p = 0 ∧ U = 1 then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **The grouping of `{a, b}`** at the rule `R`. -/
def pairGrouping : graph.Grouping where
  rule := 1
  members := ({0, 1} : Finset (Fin 3))
  two_le_card := by decide

/-- A production of `R` is grouped exactly when it is not `c`. -/
theorem isGrouped_iff (q : Fin 3) : pairGrouping.IsGrouped 1 q ↔ q ≠ 2 := by
  have h := pairGrouping.isGrouped_rule_iff q
  change pairGrouping.IsGrouped 1 q ↔ q ∈ ({0, 1} : Finset (Fin 3)) at h
  rw [h]
  fin_cases q <;> simp

/-- No production of `S` is grouped. -/
theorem not_isGrouped_zero (q : Fin 3) : ¬ pairGrouping.IsGrouped 0 q := fun h =>
  absurd (pairGrouping.rule_eq_of_mem h) (show ¬ (0 : Fin 2) = 1 by decide)

/-- `c` is kept at `R`. -/
theorem not_isGrouped_two : ¬ pairGrouping.IsGrouped 1 (2 : Fin 3) := fun h =>
  (isGrouped_iff 2).1 h rfl

/-- The sum over the productions of `S` in the grouped skeleton. -/
theorem sum_zero (f : pairGrouping.graph.Production (some 0) → ℝ) :
    ∑ p, f p = ∑ q : Fin 3, f (pairGrouping.keptProduction (R := 0) q (not_isGrouped_zero q)) := by
  refine (Fintype.sum_bijective (fun q : Fin 3 =>
    (pairGrouping.keptProduction (R := 0) q (not_isGrouped_zero q))) ⟨?_, ?_⟩ _ _
      fun _ => rfl).symm
  · intro q q' h
    exact congrArg Subtype.val (Sum.inl_injective h)
  · rintro (⟨q, hq⟩ | ⟨u, hu⟩)
    · exact ⟨q, rfl⟩
    · exact absurd hu (by decide)

/-- The sum over the productions of `R` in the grouped skeleton. -/
theorem sum_one (f : pairGrouping.graph.Production (some 1) → ℝ) :
    ∑ p, f p = f (pairGrouping.keptProduction (R := 1) (2 : Fin 3) not_isGrouped_two) +
      f pairGrouping.groupProduction := by
  refine Fintype.sum_eq_add _ _ (fun h => by cases h) fun p hp => ?_
  exfalso
  rcases p with ⟨q, hq⟩ | ⟨u, hu⟩
  · have : q = (2 : Fin 3) := by
      by_contra hq2
      exact hq ((isGrouped_iff q).2 hq2)
    subst this
    exact hp.1 rfl
  · exact hp.2 rfl

/-- The numbers of productions of the grouped skeleton. -/
theorem n_eq : pairGrouping.graph.n (some 0) = 3 ∧ pairGrouping.graph.n (some 1) = 2 ∧
    pairGrouping.graph.n none = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · exact (pairGrouping.graph_n_some_of_ne (by decide)).trans (Fintype.card_fin 3)
  · have := pairGrouping.graph_n_rule
    have h1 : pairGrouping.members.card = 2 := rfl
    have h2 : graph.n pairGrouping.rule = 3 := Fintype.card_fin 3
    rw [h1, h2] at this
    change pairGrouping.graph.n (some pairGrouping.rule) = 2
    omega
  · exact pairGrouping.graph_n_none

/-- **The law-keeping vector.** -/
noncomputable def lawVector : pairGrouping.graph.ProdFun
  | none, _ => 1
  | some T, .inl q => if T = 0 then (if q.1 = (0 : Fin 3) then 6 / 5 else 9 / 10) else 2 / 5
  | some _, .inr _ => 8 / 5

/-- The solved charges of the witness at the unit charge and equal shares: `6/5` at `S`, `1` at
`R`. -/
theorem chargedLfp_graph : graph.chargedLfp graph.unitCharge graph.equalShares =
    fun T => if T = 0 then 6 / 5 else 1 := by
  refine ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint (fun _ _ => one_pos) (fun _ _ => one_pos)
    ⟨fun T => by beta_reduce; split_ifs <;> norm_num, fun T => ?_⟩
  have hn : graph.n T = 3 := Fintype.card_fin 3
  unfold chargedPhiAtShares
  rw [hn]
  have hs : ∀ f : graph.Production T → ℝ,
      ∑ p, f p = f (0 : Fin 3) + f (1 : Fin 3) + f (2 : Fin 3) := fun f => Fin.sum_univ_three f
  rw [hs]
  fin_cases T <;> simp [prodCharge, Fin.sum_univ_two] <;> norm_num

/-- The pricing of the witness at the unit charge and equal shares: `(1/5, 2/5, 2/5)` at `S`, `1/3`
on every production of `R`. -/
theorem chart_graph (T : Fin 2) (p : Fin 3) :
    graph.chart graph.unitCharge graph.equalShares T p =
      if T = 0 then (if p = 0 then 1 / 5 else 2 / 5) else 1 / 3 := by
  rw [chart_eq, chargedLfp_graph, pricingOutput_apply]
  have hn : graph.n T = 3 := Fintype.card_fin 3
  rw [hn]
  fin_cases T <;> fin_cases p <;>
    simp [prodCharge, unitCharge, equalShares, Fin.sum_univ_two] <;> norm_num

/-- The law-keeping vector is a share vector of the grouped skeleton. -/
theorem isShareVector_lawVector : pairGrouping.graph.IsShareVector lawVector := by
  refine ⟨fun x p => ?_, fun x => ?_⟩
  · rcases x with _ | T
    · exact one_pos
    · rcases p with q | u
      · change 0 < (if T = 0 then (if q.1 = (0 : Fin 3) then (6 / 5 : ℝ) else 9 / 10) else 2 / 5)
        split_ifs <;> norm_num
      · change (0 : ℝ) < 8 / 5
        norm_num
  · rcases x with _ | T
    · change ∑ _p : pairGrouping.graph.Production none, (1 : ℝ) = _
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      rfl
    · fin_cases T
      · refine (sum_zero _).trans ?_
        rw [Fin.sum_univ_three]
        refine Eq.trans ?_ (congrArg Nat.cast n_eq.1).symm
        change (6 / 5 : ℝ) + 9 / 10 + 9 / 10 = ((3 : ℕ) : ℝ)
        norm_num
      · refine (sum_one _).trans ?_
        refine Eq.trans ?_ (congrArg Nat.cast n_eq.2.1).symm
        change (2 / 5 : ℝ) + 8 / 5 = ((2 : ℕ) : ℝ)
        norm_num

/-- The solved charges of the grouped skeleton at the unit charge and the law-keeping vector: `4/3`
at `S`, `5/3` at `R`, `1` at `X`. -/
noncomputable def lawCharges : Option (Fin 2) → ℝ
  | none => 1
  | some T => if T = 0 then 4 / 3 else 5 / 3

/-- The production charges of the kept productions at the unit charge and the solved charges
`lawCharges`: `8/3` at `S → ⟨R⟩`, `1` elsewhere. -/
theorem prodCharge_kept (T : Fin 2) (q : Fin 3) (h : ¬ pairGrouping.IsGrouped T q) :
    pairGrouping.graph.prodCharge pairGrouping.graph.unitCharge lawCharges
      (pairGrouping.keptProduction (R := T) q h) = if T = 0 ∧ q = 0 then 8 / 3 else 1 := by
  simp only [prodCharge, Fintype.sum_option, Grouping.graph_mult_kept,
    Grouping.graph_mult_kept_none]
  rw [Fin.sum_univ_two]
  change (1 : ℝ) + (((0 : ℕ) : ℝ) * 1 +
    (((if T = 0 ∧ q = 0 ∧ (0 : Fin 2) = 1 then 1 else 0 : ℕ) : ℝ) *
      (if (0 : Fin 2) = 0 then 4 / 3 else 5 / 3) +
    ((if T = 0 ∧ q = 0 ∧ (1 : Fin 2) = 1 then 1 else 0 : ℕ) : ℝ) *
      (if (1 : Fin 2) = 0 then 4 / 3 else 5 / 3))) = _
  by_cases hT : T = 0 ∧ q = 0
  · simp [hT.1, hT.2]
    norm_num
  · have h0 : ∀ U : Fin 2, (if T = 0 ∧ q = 0 ∧ U = 1 then 1 else 0 : ℕ) = 0 := fun U =>
      if_neg fun h => hT ⟨h.1, h.2.1⟩
    rw [if_neg hT, h0, h0]
    norm_num

/-- The production charge of `R → ⟨X⟩` at the unit charge and the solved charges `lawCharges` is
`2`. -/
theorem prodCharge_group :
    pairGrouping.graph.prodCharge pairGrouping.graph.unitCharge lawCharges
      pairGrouping.groupProduction = 2 := by
  simp only [prodCharge, Fintype.sum_option, Grouping.groupProduction,
    Grouping.graph_mult_groupProductionOf_none, Grouping.graph_mult_groupProductionOf_some]
  rw [Fin.sum_univ_two]
  change (1 : ℝ) + (((1 : ℕ) : ℝ) * 1 + (((0 : ℕ) : ℝ) * _ + ((0 : ℕ) : ℝ) * _)) = 2
  norm_num

/-- The production charge of a copy at the unit charge is `1`. -/
theorem prodCharge_none (e : pairGrouping.graph.Production none) :
    pairGrouping.graph.prodCharge pairGrouping.graph.unitCharge lawCharges e = 1 := by
  obtain ⟨⟨T, q⟩, he⟩ := e
  have hT : T ≠ 0 := fun h => by
    subst h
    exact not_isGrouped_zero q he
  have h0 : ∀ U : Fin 2, graph.mult T q U = 0 := fun U => if_neg fun h => hT h.1
  simp only [prodCharge, Fintype.sum_option, Fin.sum_univ_two]
  change (1 : ℝ) + (((0 : ℕ) : ℝ) * _ + ((graph.mult T q 0 : ℝ) * _ + (graph.mult T q 1 : ℝ) * _)) =
    1
  rw [h0, h0]
  norm_num

theorem chargedPhi_lawCharges (x : Option (Fin 2)) :
    pairGrouping.graph.chargedPhiAtShares pairGrouping.graph.unitCharge lawVector lawCharges x =
      lawCharges x := by
  unfold chargedPhiAtShares
  rcases x with _ | T
  · have h : ∀ e : pairGrouping.graph.Production none, lawVector none e *
        (pairGrouping.graph.prodCharge pairGrouping.graph.unitCharge lawCharges e)⁻¹ = 1 :=
      fun e => by rw [prodCharge_none]; exact (one_mul _).trans inv_one
    rw [Finset.sum_congr rfl fun e _ => h e, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact div_self (Nat.cast_ne_zero.2 (pairGrouping.graph.n_ne_zero none))
  · obtain rfl | rfl : T = 0 ∨ T = 1 := by fin_cases T <;> simp
    · rw [sum_zero, n_eq.1, Fin.sum_univ_three, prodCharge_kept, prodCharge_kept, prodCharge_kept]
      change ((3 : ℕ) : ℝ) / (6 / 5 * (if (0 : Fin 2) = 0 ∧ (0 : Fin 3) = 0 then 8 / 3 else 1)⁻¹ +
        9 / 10 * (if (0 : Fin 2) = 0 ∧ (1 : Fin 3) = 0 then 8 / 3 else 1)⁻¹ +
        9 / 10 * (if (0 : Fin 2) = 0 ∧ (2 : Fin 3) = 0 then 8 / 3 else 1)⁻¹) = 4 / 3
      rw [if_pos ⟨rfl, rfl⟩, if_neg (by decide), if_neg (by decide)]
      norm_num
    · rw [sum_one, n_eq.2.1, prodCharge_kept]
      refine (congrArg (fun z : ℝ => _ / (_ + _ * z⁻¹)) prodCharge_group).trans ?_
      change ((2 : ℕ) : ℝ) / (2 / 5 * (if (1 : Fin 2) = 0 ∧ (2 : Fin 3) = 0 then 8 / 3 else 1)⁻¹ +
        8 / 5 * (2 : ℝ)⁻¹) = 5 / 3
      norm_num

/-- The solved charges at the unit charge and the law-keeping vector are `lawCharges`. -/
theorem chargedLfp_lawVector :
    pairGrouping.graph.chargedLfp pairGrouping.graph.unitCharge lawVector = lawCharges := by
  refine ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint (fun _ _ => one_pos)
    isShareVector_lawVector.1 ⟨fun x => ?_, fun x => ?_⟩
  · rcases x with _ | T
    · exact zero_le_one
    · change (0 : ℝ) ≤ if T = 0 then 4 / 3 else 5 / 3
      split_ifs <;> norm_num
  · exact chargedPhi_lawCharges x

/-- The mass of `{a, b}` under the pricing of the witness at the unit charge and equal shares is
`2/3`. -/
theorem groupedMass_chart :
    pairGrouping.groupedMass (graph.chart graph.unitCharge graph.equalShares) = 2 / 3 := by
  rw [Grouping.groupedMass]
  change ∑ q ∈ ({0, 1} : Finset (Fin 3)), graph.chart graph.unitCharge graph.equalShares 1 q = _
  rw [Finset.sum_pair (by decide), chart_graph, chart_graph]
  norm_num

/-- **The pricing of the grouped skeleton at the unit charge and the law-keeping vector** is the
pricing of the witness at the unit charge and equal shares carried along the tree map. -/
theorem chart_lawVector : pairGrouping.graph.chart pairGrouping.graph.unitCharge lawVector =
    pairGrouping.carriedLaw (graph.chart graph.unitCharge graph.equalShares) := by
  funext x e
  rw [chart_eq, chargedLfp_lawVector, pricingOutput_apply]
  rcases x with _ | T
  · rw [prodCharge_none, n_eq.2.2, Grouping.carriedLaw_copy, groupedMass_chart]
    obtain ⟨⟨T, q⟩, he⟩ := e
    have hT : T ≠ 0 := fun h => by
      subst h
      exact not_isGrouped_zero q he
    change (1 : ℝ) * 1 / (((2 : ℕ) : ℝ) * 1) =
      graph.chart graph.unitCharge graph.equalShares T q / _
    rw [chart_graph, if_neg hT]
    norm_num
  · rcases e with ⟨q, hq⟩ | ⟨u, hu⟩
    · change lawVector (some T) (pairGrouping.keptProduction q hq) * lawCharges (some T) /
        ((pairGrouping.graph.n (some T) : ℝ) * pairGrouping.graph.prodCharge
          pairGrouping.graph.unitCharge lawCharges (pairGrouping.keptProduction (R := T) q hq)) =
            graph.chart graph.unitCharge graph.equalShares T q
      rw [prodCharge_kept, chart_graph]
      change Fin 3 at q
      obtain rfl | rfl : T = 0 ∨ T = 1 := by fin_cases T <;> simp
      · rw [n_eq.1]
        fin_cases q
        · change (6 / 5 : ℝ) * (4 / 3) / (((3 : ℕ) : ℝ) * (8 / 3)) = 1 / 5
          norm_num
        · change (9 / 10 : ℝ) * (4 / 3) / (((3 : ℕ) : ℝ) * 1) = 2 / 5
          norm_num
        · change (9 / 10 : ℝ) * (4 / 3) / (((3 : ℕ) : ℝ) * 1) = 2 / 5
          norm_num
      · rw [n_eq.2.1]
        change (2 / 5 : ℝ) * (5 / 3) / (((2 : ℕ) : ℝ) * 1) = 1 / 3
        norm_num
    · change T = 1 at hu
      subst hu
      change lawVector (some 1) pairGrouping.groupProduction * lawCharges (some 1) /
        ((pairGrouping.graph.n (some 1) : ℝ) * pairGrouping.graph.prodCharge
          pairGrouping.graph.unitCharge lawCharges pairGrouping.groupProduction) =
            pairGrouping.groupedMass (graph.chart graph.unitCharge graph.equalShares)
      rw [prodCharge_group, groupedMass_chart, n_eq.2.1]
      change (8 / 5 : ℝ) * (5 / 3) / (((2 : ℕ) : ℝ) * 2) = 2 / 3
      norm_num

/-- **KEEP and LAW differ above the changed rule.** On `S → ⟨R⟩ | c | d`, `R → a | b | c`, grouping
`{a, b}` at the unit charge from equal shares: the changed rule `R` is reachable from `S`, no
production of `S` is grouped, and on `S → ⟨R⟩` the keep vector is `1` and the law-keeping vector
`6/5`. -/
theorem keep_ne_law_above :
    Condensation.Refs graph 0 pairGrouping.rule ∧
    (∀ q : graph.Production 0, ¬ pairGrouping.IsGrouped 0 q) ∧
    ∃ k l : pairGrouping.graph.ProdFun,
      (pairGrouping.shareRules pairGrouping.graph.unitCharge graph.unitCharge
        graph.equalShares).keep = some k ∧
      (pairGrouping.shareRules pairGrouping.graph.unitCharge graph.unitCharge
        graph.equalShares).law = some l ∧
      k (some 0) (pairGrouping.keptProduction (R := 0) (0 : Fin 3) (not_isGrouped_zero 0)) = 1 ∧
      l (some 0) (pairGrouping.keptProduction (R := 0) (0 : Fin 3) (not_isGrouped_zero 0)) =
        6 / 5 := by
  refine ⟨⟨(0 : Fin 3), by decide⟩, not_isGrouped_zero, _, _, rfl, rfl, ?_, ?_⟩
  · rw [pairGrouping.keepShares_some isShareVector_equalShares, n_eq.1,
      Grouping.carriedLaw_kept]
    have hn : graph.n 0 = 3 := Fintype.card_fin 3
    rw [hn]
    change ((3 : ℕ) : ℝ) * 1 / ((3 : ℕ) : ℝ) = 1
    norm_num
  · have hprod : pairGrouping.graph.Productive := pairGrouping.graph_productive fun T =>
      .step (2 : Fin 3) fun U hU => absurd (if_neg fun h => absurd h.2.1 (by decide)) hU
    have hγ : pairGrouping.graph.IsPositiveCharge pairGrouping.graph.unitCharge :=
      fun _ _ => one_pos
    rw [lawShares_eq_chartInv, ← chart_lawVector,
      ChargedChartBijection.chartInv_chart hprod hγ isShareVector_lawVector]
    change (if (0 : Fin 2) = 0 then (if (0 : Fin 3) = 0 then (6 / 5 : ℝ) else 9 / 10) else 2 / 5) =
      6 / 5
    rw [if_pos rfl, if_pos rfl]

end GroupingAboveWitness

end PricedGrammars
