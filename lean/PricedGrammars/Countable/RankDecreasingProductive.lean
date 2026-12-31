/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Chart
import PricedGrammars.Countable.RankExactProfiles

/-!
# A rank-decreasing skeleton is productive

A countable skeleton is rank-decreasing when some map from its rules into a well-founded order
strictly lowers along every reference. Every rule has a production, and every reference of that
production is a rule of lower rank; by well-founded induction on the rank every rule is productive.
So the three statements on rank-decreasing skeletons that assume a productive skeleton hold
without that assumption; they are stated here.

## Main results

* `CountableSkeleton.productive_of_rank` — a rank-decreasing countable skeleton is productive.
* `CountableSkeleton.isExactProfile_of_rankDecreasing` — on a rank-decreasing skeleton at a positive
  charge, every share profile with the positive rule floor (RF) is exact and the chart is injective
  on them.
* `CountableSkeleton.isExactProfile_of_rankDecreasing_of_hasFiniteProductions` — with finitely
  many productions at every rule, every share profile is exact at a positive charge.
* `CountableSkeleton.bijOn_chart_of_rankDecreasing` — under a charge floor the chart is a bijection
  from the share profiles onto the strictly positive laws of finite expected charge.

## Modeling decisions

* The rank is `r : V → α` into a type with a preorder whose strict order is well-founded
  (`WellFoundedLT α`); "lowers along every reference" is `G.Refs R S → r S < r R`.
* The last three results are `CountableSkeleton.isExactProfile_of_rank`,
  `CountableSkeleton.isExactProfile_of_rank_of_hasFiniteProductions` and
  `CountableSkeleton.bijOn_chart_of_rank` with the productive skeleton dropped and every other
  hypothesis kept; that a skeleton has a production at every rule is part of
  `CountableSkeleton`.

## Scope

* Nothing is said about skeletons with no rank: a reference cycle (the loop `R → ⟨R⟩`) is not
  rank-decreasing, and there productivity is a separate hypothesis.
* Whether the other hypotheses of each statement are all needed is not decided here.

## Tags

countable skeleton, rank, well-founded, productive, exact profile, chart
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {α : Type*} [Preorder α] [WellFoundedLT α]

/-- **A rank-decreasing skeleton is productive**: if a map into a well-founded order strictly lowers
along every reference, every rule is productive, by induction on the rank along any production of
the rule. -/
theorem productive_of_rank (r : V → α) (hr : ∀ R S, G.Refs R S → r S < r R) : G.Productive := by
  intro R
  induction h : r R using WellFoundedLT.induction generalizing R with
  | ind a ih =>
    obtain ⟨p⟩ := G.nonempty R
    exact IsProductive.step p fun S hS => ih (r S) (h ▸ hr R S ⟨p, hS⟩) S rfl

/-- **Exactness under the positive rule floor (RF) on a rank-decreasing skeleton**, with no
productive skeleton assumed: at a positive charge every share profile with (RF) is exact, and the
chart is injective on them. -/
theorem isExactProfile_of_rankDecreasing (r : V → α) (hr : ∀ R S, G.Refs R S → r S < r R)
    {γ : ∀ R, G.Production R → ℝ≥0} (hγ : G.IsPositiveCharge γ) :
    (∀ sp, G.IsShareProfile sp → G.HasPositiveRuleFloor γ sp → G.IsExactProfile γ sp) ∧
      ∀ sp₁ sp₂, G.IsShareProfile sp₁ → G.IsShareProfile sp₂ → G.HasPositiveRuleFloor γ sp₁ →
        G.HasPositiveRuleFloor γ sp₂ → G.chart γ sp₁ = G.chart γ sp₂ → sp₁ = sp₂ :=
  isExactProfile_of_rank r hr (productive_of_rank r hr) hγ

/-- **Every profile is exact on a rank-decreasing skeleton with finitely many productions at every
rule**, at a positive charge, with no productive skeleton assumed. -/
theorem isExactProfile_of_rankDecreasing_of_hasFiniteProductions (r : V → α)
    (hr : ∀ R S, G.Refs R S → r S < r R) (hrow : G.HasFiniteProductions)
    {γ : ∀ R, G.Production R → ℝ≥0} (hγ : G.IsPositiveCharge γ)
    {sp : ∀ R, G.Production R → ℝ≥0∞} (hsp : G.IsShareProfile sp) : G.IsExactProfile γ sp :=
  isExactProfile_of_rank_of_hasFiniteProductions r hr (productive_of_rank r hr) hrow hγ hsp

/-- **The chart on a rank-decreasing skeleton under a charge floor**, with no productive skeleton
assumed: a bijection from all share profiles onto the strictly positive laws of finite expected
charge. -/
theorem bijOn_chart_of_rankDecreasing (r : V → α) (hr : ∀ R S, G.Refs R S → r S < r R)
    {γ : ∀ R, G.Production R → ℝ≥0} (hfl : G.HasChargeFloor γ) :
    Set.BijOn (G.chart γ) {sp | G.IsShareProfile sp}
      (ProperLaw.rows '' G.lawsOfFiniteExpectedCharge γ) :=
  bijOn_chart_of_rank r hr (productive_of_rank r hr) hfl

end CountableSkeleton

end PricedGrammars

end
