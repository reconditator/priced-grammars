/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.ProductionGrouping
import PricedGrammars.ChargedOperator.ChargedLfp

/-!
# Grouping two of three terminal productions: the share vector that carries the law

A witness. The skeleton has one rule `R` with three terminal productions `a`, `b`, `c` and zero
surcharge. Grouping `{a, b}` under a fresh rule `X` gives `R → c | ⟨X⟩`, `X → a | b`. At the unit
charge and equal shares the pricing of `R` is `(1/3, 1/3, 1/3)`; the grouped skeleton at equal
shares prices `R → ⟨X⟩` at `1/3`, `c` at `2/3` and each copy at `1/2`. The share vector `8/5` on
`R → ⟨X⟩`, `2/5` on `c` and equal shares at `X` (`carryingShares`) prices the grouped skeleton to
the carried law. That the equal-share pricing of the grouped skeleton differs from the carried
law is read off these values; it is not stated as a separate theorem here.

## Main results

* `GroupingTripleWitness.tripleGraph` — the skeleton `R → a | b | c`.
* `GroupingTripleWitness.chart_equalShares` — the pricing of `R → a | b | c` at the unit charge
  and equal shares is `1/3` on every production.
* `GroupingTripleWitness.pairGrouping`, `GroupingTripleWitness.pairGrouping_members` — the
  grouping of `{a, b}` and its grouped set.
* `GroupingTripleWitness.chart_equalShares_groupProduction`,
  `GroupingTripleWitness.chart_equalShares_kept`, `GroupingTripleWitness.chart_equalShares_copy`
  — for any grouping of `{a, b}`, the grouped skeleton at equal shares: `1/3`, `2/3`, `1/2`.
* `GroupingTripleWitness.carryingShares`, `GroupingTripleWitness.isShareVector_carryingShares`,
  `GroupingTripleWitness.chart_carryingShares` — the share vector `(8/5, 2/5)` with `1` at `X`
  is a share vector and carries the law exactly (`carryingShares_groupProduction`,
  `carryingShares_kept`, `carryingShares_none` read off its values).

## Modeling decisions

* **Any grouping of the two productions.** The grouped statements quantify over every grouping
  of the skeleton whose grouped set is `{a, b}`; the skeleton of the grouping is fixed by it.
* **Solved charges by their fixed point.** The solved charges are found by exhibiting the
  nonnegative fixed point of the harmonic-mean operator, `Γ̄(X) = 1` and `Γ̄(R) = 2/(m_c + m_X/2)`.

## Scope

One labelled witness, at the unit charge. Nothing general is claimed here.

## Tags

witness, grouping, equal shares, share vector, carried law
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace GroupingTripleWitness

open Skeleton

/-- **The witness skeleton** `R → a | b | c`: one rule with three terminal productions
(`0`, `1`, `2`), zero surcharge. -/
abbrev tripleGraph : Skeleton Unit where
  Production _ := Fin 3
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ _ _ := 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **The pricing of `R → a | b | c`** at the unit charge and equal shares is `1/3` on every
production. -/
theorem chart_equalShares (p : tripleGraph.Production ()) :
    tripleGraph.chart tripleGraph.unitCharge tripleGraph.equalShares () p = 1 / 3 := by
  have hW : tripleGraph.chargedLfp tripleGraph.unitCharge tripleGraph.equalShares =
      fun _ => 1 := by
    refine ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint (fun _
        _ => one_pos)
      (fun _ _ => one_pos) ⟨fun _ => zero_le_one, fun R => ?_⟩
    have hn : tripleGraph.n R = 3 := Fintype.card_fin 3
    unfold chargedPhiAtShares
    rw [hn]
    simp [prodCharge]
  rw [chart_eq, hW, pricingOutput_apply]
  have hn : tripleGraph.n () = 3 := Fintype.card_fin 3
  rw [hn]
  simp [prodCharge, unitCharge, equalShares]

/-- **The grouping of `{a, b}`** in `R → a | b | c`: productions `0` and `1` of the one rule. -/
def pairGrouping : tripleGraph.Grouping where
  rule := ()
  members := {0, 1}
  two_le_card := by decide

/-- The grouping of `{a, b}` groups exactly productions `0` and `1`. -/
theorem pairGrouping_members : pairGrouping.members = {0, 1} := rfl

variable (g : tripleGraph.Grouping) (hg : g.members = {0, 1})
include hg

/-- A production of the witness is grouped exactly when it is not `c`. Here the grouping is of
`{a, b}`. -/
theorem isGrouped_iff (q : Fin 3) : g.IsGrouped () q ↔ q ≠ 2 := by
  have h := g.isGrouped_rule_iff q
  change g.IsGrouped () q ↔ q ∈ g.members at h
  rw [h, hg]
  fin_cases q <;> simp

/-- `c` is kept. Here the grouping is of `{a, b}`. -/
theorem not_isGrouped_two : ¬ g.IsGrouped () 2 := fun h => ((isGrouped_iff g hg) 2).1 h rfl

/-- `a` is grouped. Here the grouping is of `{a, b}`. -/
theorem isGrouped_zero : g.IsGrouped () 0 := ((isGrouped_iff g hg) 0).2 (by decide)

/-- `b` is grouped. Here the grouping is of `{a, b}`. -/
theorem isGrouped_one : g.IsGrouped () 1 := ((isGrouped_iff g hg) 1).2 (by decide)

/-- The productions of the grouped rule are `c` and `R → ⟨X⟩`. Here the grouping is of `{a, b}`. -/
theorem sum_some {M : Type*} [AddCommMonoid M] (f : g.graph.Production (some ()) → M) :
    ∑ p, f p = f (g.keptProduction 2 (not_isGrouped_two g hg)) + f g.groupProduction := by
  refine Fintype.sum_eq_add _ _ (fun h => by cases h) fun p hp => ?_
  exfalso
  rcases p with ⟨q, hq⟩ | ⟨u, hu⟩
  · have : q = 2 := by
      by_contra hq2
      exact hq (((isGrouped_iff g hg) q).2 hq2)
    subst this
    exact hp.1 rfl
  · exact hp.2 rfl

/-- The productions of the fresh rule are the copies of `a` and `b`, after grouping `{a, b}` in
`R → a | b | c`. -/
theorem sum_none {M : Type*} [AddCommMonoid M] (f : g.graph.Production none → M) :
    ∑ e, f e =
      f (g.copyProduction 0 (isGrouped_zero g hg)) + f (g.copyProduction 1 (isGrouped_one g hg))
          := by
  refine Fintype.sum_eq_add _ _ (fun h => by cases h) fun e he => ?_
  exfalso
  obtain ⟨⟨r, q⟩, hq⟩ := e
  have hq' : g.IsGrouped () q := hq
  have hq2 : q ≠ 2 := ((isGrouped_iff g hg) q).1 hq'
  fin_cases q
  · exact he.1 rfl
  · exact he.2 rfl
  · exact hq2 rfl

/-- The grouped rule has two productions. Here the grouping is of `{a, b}`. -/
theorem n_some : g.graph.n (some ()) = 2 := by
  have := (sum_some g hg) (fun _ => (1 : ℕ))
  simpa [Skeleton.n, Finset.card_univ] using this

/-- The fresh rule has two productions. Here the grouping is of `{a, b}`. -/
theorem n_none : g.graph.n none = 2 := by
  have := (sum_none g hg) (fun _ => (1 : ℕ))
  simpa [Skeleton.n, Finset.card_univ] using this

omit hg in
/-- At the unit charge a copy has production charge `1`. -/
theorem prodCharge_none (x : Option Unit → ℝ) (e : g.graph.Production none) :
    g.graph.prodCharge g.graph.unitCharge x e = 1 := by
  simp [prodCharge, unitCharge, Fintype.sum_option]

/-- At the unit charge `c` has production charge `1`. Here the grouping is of `{a, b}`. -/
theorem prodCharge_kept (x : Option Unit → ℝ) :
    g.graph.prodCharge g.graph.unitCharge x (g.keptProduction 2 (not_isGrouped_two g hg)) = 1 := by
  simp [prodCharge, unitCharge, Fintype.sum_option]

omit hg in
/-- At the unit charge `R → ⟨X⟩` has production charge `1 + x(X)`. -/
theorem prodCharge_group (x : Option Unit → ℝ) :
    g.graph.prodCharge g.graph.unitCharge x g.groupProduction = 1 + x none := by
  simp [prodCharge, unitCharge, Fintype.sum_option, Grouping.groupProduction]

/-- **The solved charges of `R → a | b | c` grouped at `{a, b}`** at the unit charge and shares `1`
at `X`, `a` on `c` and `b` on `R → ⟨X⟩` (positive): `Γ̄(X) = 1`, `Γ̄(R) = 2/(a + b/2)`. -/
theorem chargedLfp_eq (m : g.graph.ProdFun) (hm : g.graph.IsUnnormalizedShares m)
    (hnone : ∀ e, m none e = 1) :
    g.graph.chargedLfp g.graph.unitCharge m = fun
      | none => 1
      | some _ => 2 / (m (some ()) (g.keptProduction 2 (not_isGrouped_two g hg)) +
          m (some ()) g.groupProduction / 2) := by
  have hk := hm (some ()) (g.keptProduction 2 (not_isGrouped_two g hg))
  have hgp := hm (some ()) g.groupProduction
  refine ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint (fun _ _
      => one_pos) hm
    ⟨fun x => ?_, fun x => ?_⟩
  · rcases x with _ | ⟨⟩
    · exact zero_le_one
    · change 0 ≤ 2 / (_ + _)
      positivity
  · unfold chargedPhiAtShares
    rcases x with _ | ⟨⟨⟩⟩
    · rw [(n_none g hg), (sum_none g hg)]
      erw [(prodCharge_none g)]
      rw [hnone, hnone]
      norm_num
    · rw [(n_some g hg), (sum_some g hg)]
      erw [(prodCharge_kept g hg), (prodCharge_group g)]
      change (2 : ℝ) / _ = 2 / _
      ring

omit hg in
/-- The **carrying shares** of the witness: `1` at the fresh rule, `2/5` on the kept production and
`8/5` on `R → ⟨X⟩`. -/
noncomputable def carryingShares : g.graph.ProdFun
  | none, _ => 1
  | some _, .inl _ => 2 / 5
  | some _, .inr _ => 8 / 5

/-- Every kept production of the grouped witness is `c`. Here the grouping is of `{a, b}`. -/
theorem keptProduction_eq_two (q : tripleGraph.Production ()) (h : ¬ g.IsGrouped () q) :
    g.keptProduction q h = g.keptProduction 2 (not_isGrouped_two g hg) := by
  have : q = 2 := by
    by_contra hq
    exact h ((isGrouped_iff g hg q).2 hq)
  subst this
  rfl

/-- The productions of `R` in the grouped witness are `c` and `R → ⟨X⟩`. Here the grouping is of
`{a, b}`. -/
theorem eq_keptProduction_two_or_eq_groupProduction (p : g.graph.Production (some ())) :
    p = g.keptProduction 2 (not_isGrouped_two g hg) ∨ p = g.groupProduction := by
  rcases p with ⟨q, hq⟩ | ⟨⟨⟩, hu⟩
  · exact Or.inl (keptProduction_eq_two g hg q hq)
  · exact Or.inr rfl

/-- The pricing of `R → a | b | c` at the unit charge and equal shares gives `{a, b}` the mass
`2/3`. -/
theorem groupedMass_chart_equalShares :
    g.groupedMass (tripleGraph.chart tripleGraph.unitCharge tripleGraph.equalShares) = 2 / 3 := by
  rw [Grouping.groupedMass, hg, Finset.sum_pair (show (0 : Fin 3) ≠ 1 by decide)]
  change tripleGraph.chart tripleGraph.unitCharge tripleGraph.equalShares () 0 +
    tripleGraph.chart tripleGraph.unitCharge tripleGraph.equalShares () 1 = _
  rw [chart_equalShares, chart_equalShares]
  norm_num

/-- **At the unit charge and equal shares the grouped skeleton prices `R → ⟨X⟩` at `1/3`.** Here the
grouping is of `{a, b}`. -/
theorem chart_equalShares_groupProduction :
    g.graph.chart g.graph.unitCharge g.graph.equalShares (some ()) g.groupProduction = 1 / 3 := by
  rw [chart_eq, chargedLfp_eq g hg g.graph.equalShares (fun _ _ => one_pos)
    (fun _ => rfl), pricingOutput_apply, n_some g hg]
  erw [prodCharge_group g]
  simp [equalShares, unitCharge]
  norm_num

/-- **At the unit charge and equal shares the grouped skeleton prices the kept `c` at `2/3`.** Here
the grouping is of `{a, b}`. -/
theorem chart_equalShares_kept (q : tripleGraph.Production ()) (h : ¬ g.IsGrouped () q) :
    g.graph.chart g.graph.unitCharge g.graph.equalShares (some ()) (g.keptProduction q h) =
      2 / 3 := by
  rw [keptProduction_eq_two g hg q h, chart_eq, chargedLfp_eq g hg g.graph.equalShares
    (fun _ _ => one_pos) (fun _ => rfl), pricingOutput_apply, n_some g hg]
  erw [prodCharge_kept g hg]
  simp [equalShares, unitCharge]
  norm_num

/-- **At the unit charge and equal shares the grouped skeleton prices each copy at `X` at `1/2`.**
Here the grouping is of `{a, b}`.
-/
theorem chart_equalShares_copy (e : g.graph.Production none) :
    g.graph.chart g.graph.unitCharge g.graph.equalShares none e = 1 / 2 := by
  rw [chart_eq, chargedLfp_eq g hg g.graph.equalShares (fun _ _ => one_pos)
    (fun _ => rfl), pricingOutput_apply, n_none g hg]
  erw [prodCharge_none g]
  simp [equalShares, unitCharge]

omit hg in
/-- The carrying shares put `8/5` on `R → ⟨X⟩`. -/
theorem carryingShares_groupProduction : carryingShares g (some ()) g.groupProduction = 8 / 5 :=
  rfl

/-- The carrying shares of `R → a | b | c` grouped at `{a, b}` put `2/5` on the kept `c`. -/
theorem carryingShares_kept (q : tripleGraph.Production ()) (h : ¬ g.IsGrouped () q) :
    carryingShares g (some ()) (g.keptProduction q h) = 2 / 5 := by
  rw [keptProduction_eq_two g hg q h]
  rfl

omit hg in
/-- The carrying shares put `1` on each copy at `X`. -/
theorem carryingShares_none (e : g.graph.Production none) : carryingShares g none e = 1 :=
  rfl

omit hg in
/-- The carrying shares are positive. -/
theorem isUnnormalizedShares_carryingShares : g.graph.IsUnnormalizedShares (carryingShares g) := by
  rintro (_ | ⟨⟩) (p | p) <;> simp [carryingShares]

/-- **The carrying shares are a share vector.** Here the grouping is of `{a, b}`. -/
theorem isShareVector_carryingShares : g.graph.IsShareVector (carryingShares g) := by
  refine ⟨isUnnormalizedShares_carryingShares g, ?_⟩
  rintro (_ | ⟨⟨⟩⟩)
  · rw [n_none g hg, sum_none g hg]
    norm_num [carryingShares]
  · rw [n_some g hg, sum_some g hg]
    change (2 / 5 : ℝ) + 8 / 5 = ((2 : ℕ) : ℝ)
    norm_num

/-- **The carrying shares carry the law**: at the unit charge they price the grouped skeleton to the
carried law of the pricing of `R → a | b | c` at the unit charge and equal shares. Here the grouping
is of `{a, b}`. -/
theorem chart_carryingShares :
    g.graph.chart g.graph.unitCharge (carryingShares g) =
      g.carriedLaw (tripleGraph.chart tripleGraph.unitCharge tripleGraph.equalShares) := by
  have hWc := chargedLfp_eq g hg (carryingShares g) (isUnnormalizedShares_carryingShares g)
    (fun _ => rfl)
  have hmass := groupedMass_chart_equalShares g hg
  funext x p
  rcases x with _ | ⟨⟨⟩⟩
  · rw [chart_eq, hWc, pricingOutput_apply, n_none g hg, Grouping.carriedLaw_copy, hmass]
    erw [prodCharge_none g]
    obtain ⟨⟨⟨⟩, q⟩, hq⟩ := p
    change (1 : ℝ) * 1 / (((2 : ℕ) : ℝ) * 1) =
      tripleGraph.chart tripleGraph.unitCharge tripleGraph.equalShares () q / (2 / 3)
    rw [chart_equalShares]
    norm_num
  · rcases eq_keptProduction_two_or_eq_groupProduction g hg p with rfl | rfl
    · rw [chart_eq, hWc, pricingOutput_apply, n_some g hg]
      erw [prodCharge_kept g hg, Grouping.carriedLaw_kept]
      rw [chart_equalShares]
      change (2 / 5 : ℝ) * (2 / (2 / 5 + 8 / 5 / 2)) / (((2 : ℕ) : ℝ) * 1) = 1 / 3
      norm_num
    · rw [chart_eq, hWc, pricingOutput_apply, n_some g hg]
      erw [prodCharge_group g, Grouping.carriedLaw_groupProductionOf]
      rw [hmass]
      change (8 / 5 : ℝ) * (2 / (2 / 5 + 8 / 5 / 2)) / (((2 : ℕ) : ℝ) * (1 + 1)) = 2 / 3
      norm_num

end GroupingTripleWitness

end PricedGrammars
