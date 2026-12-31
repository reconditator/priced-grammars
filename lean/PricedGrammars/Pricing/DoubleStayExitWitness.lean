/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.Diversity.DiversityPricing
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Diversity.DiversityPricingTheory
import PricedGrammars.Diversity.DiversityTicket

/-!
# The branching grammar `A → ⟨A⟩⟨A⟩ | a` and its Diversity pricing

The one-rule skeleton `A → ⟨A⟩⟨A⟩ | a` (`DiversityDivergence.doubleStayExitGraph`: production `0`
the stay, with two occurrences of `A`, production `1` the exit), whose one rule forms a branching
cyclic component, is the witness grammar of three statements in another module:
`NamedLaw.doubleStayExitGraph_witness` (a finite tree total does not make a named law subcritical,
so the chart theorem for named laws needs its subcriticality hypothesis),
`EscortMarginWitness.escort_margin_witness` (the escort certificate needs a margin `x > 1`), and
`TreeSystem.treeTotal_doubleStayExitGraph_radius_one` (radius one does not force an infinite tree
total). This file builds the grammar and prices it at the Diversity export vector along the shares
`(2 − t, t)` (stay, exit), `t ∈ (0, 2)`.

## Main definitions

* `DiversityDivergence.doubleStayExitGraph` — the branching grammar.
* `DiversityDivergence.doubleStayShares` — the shares `(2 − t, t)`.

## Main results

* `DiversityDivergence.doubleStayExitGraph_productive` — the grammar is productive.
* `DiversityDivergence.charge_eq_one_of_fin_one` — on a one-rule skeleton the charge of the
  condensation is `1` at every export vector.
* `DiversityDivergence.isShareVector_doubleStayShares` — `(2 − t, t)` is a share vector for
  `t ∈ (0, 2)`.
* `DiversityDivergence.doubleStayExitGraph_chargedLfp` — at those shares the solved charge at
  the Diversity export vector is `Γ̄(A) = (1 + √(1 + 4t))/(2t)`.
* `DiversityDivergence.doubleStayExitGraph_exit`, `DiversityDivergence.doubleStayExitGraph_stay` —
  the exit and stay probabilities `(1 + √(1 + 4t))/4` and `(3 − √(1 + 4t))/4` at the Diversity
  export vector and those shares.

## Modeling decisions

* **Skeletons as multiplicities.** Tokens are not part of a skeleton; a production is recorded by
  its multiplicities. Production `0` is the stay, production `1` the exit; the `cost` field is `0`
  and is never read.
* **Pricing coordinates only.** Probabilities are those of the pricing output at the charge of the
  Diversity export vector and the stated shares.

## Scope

One skeleton with one rule; there is no reference out of the component, so the charge is `1` on both
productions at every export vector. This is a witness grammar, not a general statement; the limits
as `t → 0⁺` are in `PricedGrammars.Witness.DiversityStayExitWitnesses`.

## Tags

witness, branching grammar, diversity, quadratic
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace DiversityDivergence

/-- **The one-rule branching grammar** `A → ⟨A⟩⟨A⟩ | a`: production `0` the stay (two occurrences
of `A`), production `1` the exit. -/
abbrev doubleStayExitGraph : Skeleton (Fin 1) where
  Production := fun _ => Fin 2
  eFin := fun _ => inferInstance
  nonempty := fun _ => inferInstance
  mult := fun _ p _ => if p = 0 then 2 else 0
  cost := fun _ _ => 0
  cost_nonneg := fun _ _ => le_refl 0

/-- The branching grammar is productive: the exit has no reference. -/
theorem doubleStayExitGraph_productive : doubleStayExitGraph.Productive := fun _ =>
  Skeleton.IsProductive.step (1 : Fin 2) fun S h => absurd (by simp) h

/-- On a one-rule skeleton every charge is `1`, at every export vector. -/
theorem charge_eq_one_of_fin_one (G : Skeleton (Fin 1)) (pool : Fin 1 → ℝ) (R : Fin 1)
    (p : G.Production R) : Condensation.charge G pool R p = 1 := by
  rw [Condensation.charge, Condensation.below, Finset.prod_eq_one, inv_one]
  intro S hS
  exact absurd (Subsingleton.elim S R ▸ Condensation.mem_component_self G R)
    (Finset.mem_filter.mp hS).2

/-- The shares `(2 − t, t)` of the branching grammar. -/
noncomputable def doubleStayShares (t : ℝ) : doubleStayExitGraph.ProdFun :=
  fun _ q => if q = 0 then 2 - t else t

/-- The shares `(2 − t, t)` form a share vector of the branching grammar for `t ∈ (0, 2)`. -/
theorem isShareVector_doubleStayShares {t : ℝ} (ht0 : 0 < t) (ht2 : t < 2) :
    doubleStayExitGraph.IsShareVector (doubleStayShares t) := by
  refine ⟨fun S q => ?_, fun S => ?_⟩
  · unfold doubleStayShares
    split_ifs <;> linarith
  · simp [doubleStayShares, Skeleton.n, Fin.sum_univ_two]

/-- **The solved charge of the branching grammar** at the Diversity export vector and shares
`(2 − t, t)`, `t ∈ (0, 2)`: `Γ̄(A) = (1 + √(1 + 4t))/(2t)`. -/
theorem doubleStayExitGraph_chargedLfp {t : ℝ} (ht0 : 0 < t) (ht2 : t < 2) :
    doubleStayExitGraph.diversityChargedLfp doubleStayExitGraph.diversityExportVector
        (doubleStayShares t) 0 = (1 + Real.sqrt (1 + 4 * t)) / (2 * t) := by
  set G := doubleStayExitGraph
  have hm := isShareVector_doubleStayShares ht0 ht2
  obtain ⟨hΓ, hΓpos⟩ := G.diversityChargedLfp_isNonnegFixedPoint_and_pos
    doubleStayExitGraph_productive G.diversityExportVector_pos hm.1
  have hfix := hΓ.2 0
  have hn : (Condensation.cutGraph G).n 0 = 2 := by simp [Skeleton.n]; rfl
  unfold Skeleton.chargedPhiAtShares at hfix
  rw [hn] at hfix
  change (2 : ℝ) / ∑ p : Fin 2, doubleStayShares t 0 p *
    (G.diversityProdCharge G.diversityExportVector (doubleStayShares t) 0 p)⁻¹ =
    G.diversityChargedLfp G.diversityExportVector (doubleStayShares t) 0 at hfix
  have hw : ∀ p : Fin 2, G.diversityProdCharge G.diversityExportVector (doubleStayShares t)
      0 p =
      1 + (if p = 0 then 2 else 0)
          * G.diversityChargedLfp G.diversityExportVector (doubleStayShares t) 0 := by
    intro p
    rw [Skeleton.diversityProdCharge_eq_charge_add_inSum, charge_eq_one_of_fin_one,
      Skeleton.diversityInSum_apply]
    have hc : Condensation.component G 0 = {0} := by
      ext S; simp [Subsingleton.elim S 0, Condensation.mem_component_self]
    rw [hc, Finset.sum_singleton]
    have hmult : G.mult 0 p 0 = if p = 0 then 2 else 0 := rfl
    rw [hmult]
    split_ifs <;> simp
  simp only [Fin.sum_univ_two, hw, doubleStayShares] at hfix
  simp only [show ((1 : Fin 2) = 0) = False by decide, if_true, if_false] at hfix
  set Γ := G.diversityChargedLfp G.diversityExportVector (doubleStayShares t) 0
  have hΓp : 0 < Γ := hΓpos 0
  have hpos : 0 < (2 - t) * (1 + 2 * Γ)⁻¹ + t * (1 + 0 * Γ)⁻¹ := by
    have : 0 < 2 - t := by linarith
    positivity
  rw [div_eq_iff hpos.ne'] at hfix
  field_simp at hfix
  -- the quadratic `tW² − Γ − 1 = 0`
  have hq : t * Γ ^ 2 - Γ - 1 = 0 := by nlinarith
  set r := Real.sqrt (1 + 4 * t) with hr
  have hr2 : r ^ 2 = 1 + 4 * t := Real.sq_sqrt (by linarith)
  have hr1 : 1 < r := by
    rw [hr, Real.lt_sqrt (by norm_num)]; linarith
  have hfac : (2 * t * Γ - 1 - r) * (2 * t * Γ - 1 + r) = 0 := by nlinarith
  have hpos' : 0 < 2 * t * Γ - 1 + r := by nlinarith
  have h0 : 2 * t * Γ - 1 - r = 0 := by
    rcases mul_eq_zero.mp hfac with h | h
    · exact h
    · linarith
  field_simp
  linarith

/-- The exit probability of the branching grammar at the Diversity export vector and shares
`(2 − t, t)`, `t ∈ (0, 2)`: `P(a|A) = (1 + √(1 + 4t))/4`. -/
theorem doubleStayExitGraph_exit {t : ℝ} (ht0 : 0 < t) (ht2 : t < 2) :
    doubleStayExitGraph.diversityRows doubleStayExitGraph.diversityExportVector
        (doubleStayShares t) 0 1 = (1 + Real.sqrt (1 + 4 * t)) / 4 := by
  set G := doubleStayExitGraph
  rw [Skeleton.diversityRows_apply, doubleStayExitGraph_chargedLfp ht0 ht2,
    Skeleton.diversityProdCharge_eq_charge_add_inSum, charge_eq_one_of_fin_one,
    Skeleton.diversityInSum_apply]
  simp [doubleStayShares, Skeleton.n]
  field_simp
  ring

/-- The stay probability of the branching grammar at the Diversity export vector and shares
`(2 − t, t)`, `t ∈ (0, 2)`: `P(⟨A⟩⟨A⟩|A) = (3 − √(1 + 4t))/4`. -/
theorem doubleStayExitGraph_stay {t : ℝ} (ht0 : 0 < t) (ht2 : t < 2) :
    doubleStayExitGraph.diversityRows doubleStayExitGraph.diversityExportVector
        (doubleStayShares t) 0 0 = (3 - Real.sqrt (1 + 4 * t)) / 4 := by
  have hP := (doubleStayExitGraph.diversityRows_isProperLaw_and_summable
    doubleStayExitGraph_productive
    doubleStayExitGraph.diversityExportVector_pos (isShareVector_doubleStayShares ht0 ht2)).1
  have hsum := hP.2 0
  rw [Fin.sum_univ_two, doubleStayExitGraph_exit ht0 ht2] at hsum
  linarith

end DiversityDivergence

end PricedGrammars
