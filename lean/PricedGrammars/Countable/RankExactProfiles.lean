/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Chart
import PricedGrammars.Countable.AutomatonCopy
import PricedGrammars.Countable.FamilyOfALaw
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.LeastFixedPoint
import PricedGrammars.Countable.SpineRootChoice
import PricedGrammars.Countable.WellFoundedClass

/-!
# Exact share profiles on a rank-decreasing skeleton

A countable skeleton carries a **rank** when a map `r` into a well-founded order strictly lowers
along every reference: every rule calls only rules of smaller rank (every call is on a strictly
smaller input). On such a skeleton the charged operator has at most one fixed point in `[0, ∞]^V`,
so the least fixed point is the only candidate expected charge, and at every positive charge, with
no charge floor:

* every share profile with a finite rule floor (RF) is exact, and the chart is injective on those
  profiles; on finitely many productions per rule every share profile is exact;
* the chart is a bijection from the share profiles whose least fixed point is a solved charge
  onto the strictly positive laws of finite expected charge;
* with a charge floor every share profile qualifies, and the chart is a bijection from all share
  profiles onto the strictly positive laws of finite expected charge.

## Main results

* `CountableSkeleton.eq_of_chargedPhiAtShares_eq_of_rank` — on a rank-decreasing skeleton two
  fixed points of the charged operator in `[0, ∞]^V` are equal; any charge and any shares.
* `CountableSkeleton.chargedLfp_eq_of_rank` — every solved charge is the least fixed
  point.
* `CountableSkeleton.isExactProfile_of_rank` — productive, rank-decreasing, a positive charge:
  every share profile with (RF) is exact, and the chart is injective on them.
* `CountableSkeleton.isExactProfile_of_rank_of_hasFiniteProductions` — the same with finitely many
  productions per rule: every share profile is exact.
* `CountableSkeleton.bijOn_chart_of_rank_of_isPositiveCharge` — rank-decreasing, a positive
  charge, no charge floor and no productivity hypothesis: the chart is a bijection from the share
  profiles whose least fixed point is a solved charge onto the strictly positive laws of finite
  expected charge.
* `CountableSkeleton.bijOn_chart_of_rank` — productive, rank-decreasing, a charge floor: the
  chart is a bijection from all share profiles onto the strictly positive laws of finite expected
  charge.

## Modeling decisions

* **The rank.** A map `r : V → α` into a preorder with `WellFoundedLT α` and `r S < r R` whenever
  `R` references `S`. A finite skeleton with an acyclic reference graph carries one (the height);
  a recursion on input sizes `T(n) → … ⟨T(i)⟩ …` with `i < n` carries the size.
* **The domain of the floor-free bijection.** It is the set of share profiles whose least fixed
  point is finite and positive at every rule; it contains every share profile with (RF)
  (`CountableSkeleton.isSolvedCharge_chargedLfp`), and under a charge floor it is every
  share profile.
* **Laws.** `CountableSkeleton.lawsOfFiniteExpectedCharge` is the set of strictly positive proper
  laws whose expected charge is finite at every rule; the chart reads them through their rows.

## Scope

* (RF) cannot be dropped from the exactness statement at a rule with infinitely many productions: on
  a single rule with infinitely many terminal productions, at shares halving along the row and a
  charge without (RF), the charged operator is identically zero, so there is no solved charge
  (`CountableSkeleton.LeastFixedPointWitness.chargedPhiAtShares_quarterCharge`); the skeleton
  carries a rank, since its rule references nothing.
* The floor-free bijection is stated on the profiles whose least fixed point is a solved charge, not
  on the profiles with (RF); the image of the second can be smaller
  (`PricedGrammars.Witness.CountableRankDecreasingFloorWitness`).
* Only strictly decreasing ranks are treated; a rank that is non-strict with finite level sets
  gives the well-founded class (`CountableSkeleton.isClassWF_of_rank_le`), where the
  class-level statements apply.

## Tags

rank, well-founded recursion, exact profile, chart, share profile, countable skeleton
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {α : Type*} [Preorder α] [WellFoundedLT α]

/-- **One fixed point on a rank-decreasing skeleton**: two fixed points of the charged operator in
`[0, ∞]^V` are equal, at every charge and all shares. -/
theorem eq_of_chargedPhiAtShares_eq_of_rank (r : V → α) (hr : ∀ R S, G.Refs R S → r S < r R)
    {γ : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞} {x y : V → ℝ≥0∞}
    (hx : G.chargedPhiAtShares γ m x = x) (hy : G.chargedPhiAtShares γ m y = y) : x = y := by
  have key : ∀ a : α, ∀ R, r R = a → x R = y R := by
    intro a
    induction a using WellFoundedLT.induction with
    | _ a ih =>
      intro R hR
      rw [← hx, ← hy]
      change (∑' p, m R p / G.prodCharge γ x p)⁻¹ = (∑' p, m R p / G.prodCharge γ y p)⁻¹
      congr 2
      funext p
      congr 1
      unfold prodCharge
      refine congrArg _ (Finset.sum_congr rfl fun S hS => ?_)
      have hRS : G.Refs R S := ⟨p, Finsupp.mem_support_iff.mp hS⟩
      rw [ih (r S) (hR ▸ hr R S hRS) S rfl]
  funext R
  exact key _ R rfl

/-- **Every solved charge is the least fixed point** on a rank-decreasing skeleton. -/
theorem chargedLfp_eq_of_rank (r : V → α) (hr : ∀ R S, G.Refs R S → r S < r R)
    {γ : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞}
    (hx : G.IsSolvedCharge γ m x) : G.chargedLfp γ m = x :=
  eq_of_chargedPhiAtShares_eq_of_rank r hr (OrderHom.map_lfp _) hx.fixed

/-- **Exact profiles on a rank-decreasing skeleton**: on a productive skeleton, at every positive
charge, every share profile with the positive rule floor (RF) is exact, and two such profiles with
the same chart are equal. -/
theorem isExactProfile_of_rank (r : V → α) (hr : ∀ R S, G.Refs R S → r S < r R)
    (hG : G.Productive) {γ : ∀ R, G.Production R → ℝ≥0} (hγ : G.IsPositiveCharge γ) :
    (∀ sp, G.IsShareProfile sp → G.HasPositiveRuleFloor γ sp → G.IsExactProfile γ sp) ∧
      ∀ sp₁ sp₂, G.IsShareProfile sp₁ → G.IsShareProfile sp₂ → G.HasPositiveRuleFloor γ sp₁ →
        G.HasPositiveRuleFloor γ sp₂ → G.chart γ sp₁ = G.chart γ sp₂ → sp₁ = sp₂ :=
  ⟨fun _ hsp hrf => isExactProfile_of_isClassWF (isClassWF_of_rank r hr) hG hγ hsp hrf,
    fun _ _ h₁ h₂ hrf₁ hrf₂ h =>
      eq_of_chart_eq_of_isClassWF (isClassWF_of_rank r hr) hG hγ h₁ h₂ hrf₁ hrf₂ h⟩

/-- **Every share profile is exact where every rule has finitely many productions**: on a productive
rank-decreasing skeleton with finitely many productions per rule, at every positive charge. -/
theorem isExactProfile_of_rank_of_hasFiniteProductions (r : V → α) (hr : ∀ R S, G.Refs R S → r S < r
    R)
    (hG : G.Productive) (hrow : G.HasFiniteProductions) {γ : ∀ R, G.Production R → ℝ≥0}
    (hγ : G.IsPositiveCharge γ) {sp : ∀ R, G.Production R → ℝ≥0∞} (hsp : G.IsShareProfile sp) :
    G.IsExactProfile γ sp :=
  (isExactProfile_of_rank r hr hG hγ).1 sp hsp (hasPositiveRuleFloor_of_hasFiniteProductions hrow hγ
    fun R p => by simpa using (hsp.toPMF R).apply_ne_top p)

/-- **The chart without a charge floor** on a rank-decreasing skeleton: at every positive charge,
the chart is a bijection from the share profiles whose least fixed point is a solved charge onto
the strictly positive laws of finite expected charge. -/
theorem bijOn_chart_of_rank_of_isPositiveCharge (r : V → α)
    (hr : ∀ R S, G.Refs R S → r S < r R) {γ : ∀ R, G.Production R → ℝ≥0}
    (hγ : G.IsPositiveCharge γ) :
    Set.BijOn (G.chart γ)
      {sp | G.IsShareProfile sp ∧ G.IsSolvedCharge γ sp (G.chargedLfp γ sp)}
      (ProperLaw.rows '' G.lawsOfFiniteExpectedCharge γ) := by
  have hWF := isClassWF_of_rank (G := G) r hr
  refine ⟨fun sp hsp => ?_, fun sp₁ hsp₁ sp₂ hsp₂ h => ?_, fun P hP => ?_⟩
  · exact ⟨hsp.2.pricedLaw,
      hsp.2.pricedLaw_mem_lawsOfFiniteExpectedCharge hsp.1.1 fun R => (hsp.1.2 R).le, rfl⟩
  · have e₁ := hsp₁.2.readOffPricedLaw_eq_of_isExactAt hγ hsp₁.1.isClosedShareProfile
      (hsp₁.2.isExactAt_of_isClassWF hWF hγ fun R => (hsp₁.1.2 R).le)
    have e₂ := hsp₂.2.readOffPricedLaw_eq_of_isExactAt hγ hsp₂.1.isClosedShareProfile
      (hsp₂.2.isExactAt_of_isClassWF hWF hγ fun R => (hsp₂.1.2 R).le)
    rw [← e₁, ← e₂, hsp₁.2.readOffPricedLaw_eq, hsp₂.2.readOffPricedLaw_eq]
    exact readOffPricedLaw_congr h
  · obtain ⟨Q, hQ, rfl⟩ := hP
    have hx := isSolvedCharge_chartInv hγ hQ.2
    have hlfp := chargedLfp_eq_of_rank r hr hx
    refine ⟨G.chartInv γ Q, ⟨isShareProfile_chartInv hγ hQ.1 hQ.2, hlfp ▸ hx⟩, ?_⟩
    rw [chart, hlfp]
    exact pricingOutput_lawFamily hγ Q (expectedCharge_pos hγ Q) hQ.2

/-- **The chart with a charge floor** on a rank-decreasing skeleton: on a productive skeleton,
the chart is a bijection from all share profiles onto the strictly positive laws of finite
expected charge. -/
theorem bijOn_chart_of_rank (r : V → α) (hr : ∀ R S, G.Refs R S → r S < r R) (hG : G.Productive)
    {γ : ∀ R, G.Production R → ℝ≥0} (hfl : G.HasChargeFloor γ) :
    Set.BijOn (G.chart γ) {sp | G.IsShareProfile sp}
      (ProperLaw.rows '' G.lawsOfFiniteExpectedCharge γ) := by
  have hγ := hfl.hasPerRuleChargeFloor.isPositiveCharge
  have hset : {sp | G.IsShareProfile sp ∧ G.IsSolvedCharge γ sp (G.chargedLfp γ sp)} =
      {sp | G.IsShareProfile sp} := by
    ext sp
    exact ⟨fun h => h.1, fun h => ⟨h, isSolvedCharge_chargedLfp hG h.1
      (hfl.hasPerRuleChargeFloor.hasPositiveRuleFloor_of_isShareProfile h)⟩⟩
  rw [← hset]
  exact bijOn_chart_of_rank_of_isPositiveCharge r hr hγ

end CountableSkeleton

end PricedGrammars
