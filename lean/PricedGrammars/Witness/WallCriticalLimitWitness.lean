/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Pricing.DoubleStayExitWitness
import Mathlib.Tactic.NormNum.RealSqrt
import PricedGrammars.Diversity.ComponentChargeGauge
import PricedGrammars.Diversity.DiversityTicket
import PricedGrammars.Pricing.NamedLawDoor
import PricedGrammars.Witness.FiniteMachineWeightingWitness

/-!
# Witness on A → ⟨A⟩⟨A⟩ | a: a vanished share keeps probability one half

On the one-rule skeleton `A → ⟨A⟩⟨A⟩ | a` (`DiversityDivergence.doubleStayExitGraph`, production
`0` the stay, production `1` the exit) at the unit charge, the closed share vector `(2, 0)`
(`DiversityDivergence.doubleStayShares 0`) keeps only the stay production, and the restricted
grammar is not productive. Along every sequence of share vectors whose exit share tends to zero,
the share vectors converge to `(2, 0)` and the pricing output at the unit charge converges to the
table `(1/2, 1/2)`, whose mean matrix has real spectral radius one: the exit production, whose
share vanishes in the limit, keeps probability one half.

## Main results

* `DiversityDivergence.isClosedShare_doubleStayShares_zero` — `(2, 0)` is a closed share vector.
* `DiversityDivergence.doubleStayExitGraph_critical_limit` — the grammar is admissible at the unit
  charge; `(2, 0)` is a closed share vector with an unproductive support; the table `(1/2, 1/2)`
  has real spectral radius one; and along share vectors with exit share tending to zero, the share
  vectors converge to `(2, 0)` and both rows of the chart at the unit charge converge to `1/2`.

## Modeling decisions

* **The support is the closed share's kept set.** The productions of positive share of `(2, 0)`
  keep the stay at the one rule; the restricted grammar is read through that kept set
  (`Skeleton.IsClosedShare.support`).
* **The rows are read through the chart.** The pricing output at the unit charge is
  `chart unitCharge`; on this one-rule skeleton it agrees with the Diversity rows
  (`Skeleton.diversityRows_eq_chart_unitCharge_of_outsideUniform`), whose closed forms
  `P(a|S) = (1 + √(1 + 4x))/4` and `P(⟨S⟩⟨S⟩|S) = (3 − √(1 + 4x))/4` at shares `(2 − x, x)` are
  `DiversityDivergence.doubleStayExitGraph_exit` and `DiversityDivergence.doubleStayExitGraph_stay`.
* **A share vector is `(2 − x, x)`.** Every share vector of this skeleton has this shape with
  `0 < x < 2`, `x` its exit share.

## Scope

* This is a witness on one grammar at one charge, the unit charge; it shows the behaviour is
  possible, not that it is general.
* The convergence of the chart is proved along sequences of share vectors whose exit share tends
  to zero; nothing is said about other approaches.

## Tags

witness
-/

@[expose] public section

open Filter Topology

namespace PricedGrammars

namespace DiversityDivergence

open Skeleton

/-- The share vector `(2, 0)` of `A → ⟨A⟩⟨A⟩ | a` is closed: nonnegative, summing to the
production count `2`. -/
theorem isClosedShare_doubleStayShares_zero :
    doubleStayExitGraph.IsClosedShare (doubleStayShares 0) := by
  refine ⟨fun _ q => ?_, fun R => ?_⟩
  · unfold doubleStayShares
    split_ifs <;> norm_num
  · simp [doubleStayShares, Skeleton.n]

/-- **A vanished share keeps probability one half.** On `A → ⟨A⟩⟨A⟩ | a` at the unit charge: the
grammar is admissible; the closed share vector `(2, 0)` has a support that is not productive; the
table `(1/2, 1/2)` has real spectral radius one; and along every sequence of share vectors whose
exit share tends to zero, the share vectors converge to `(2, 0)` and both rows of the pricing
output converge to `1/2`. -/
theorem doubleStayExitGraph_critical_limit :
    doubleStayExitGraph.IsAdmissibleGrammar 0 doubleStayExitGraph.unitCharge ∧
    doubleStayExitGraph.IsClosedShare (doubleStayShares 0) ∧
    ¬ (doubleStayExitGraph.maskSub isClosedShare_doubleStayShares_zero.support).Productive ∧
    Matrix.realRadius (doubleStayExitGraph.meanMatrix (fun _ _ => (1 / 2 : ℝ))) = 1 ∧
    ∀ m : ℕ → doubleStayExitGraph.ProdFun,
      (∀ t, doubleStayExitGraph.IsShareVector (m t)) →
      Tendsto (fun t => m t 0 1) atTop (𝓝 0) →
      Tendsto m atTop (𝓝 (doubleStayShares 0)) ∧
      Tendsto (fun t => doubleStayExitGraph.chart doubleStayExitGraph.unitCharge (m t) 0 0)
        atTop (𝓝 (1 / 2)) ∧
      Tendsto (fun t => doubleStayExitGraph.chart doubleStayExitGraph.unitCharge (m t) 0 1)
        atTop (𝓝 (1 / 2)) := by
  refine ⟨FiniteMachineWeightingWitness.doubleStayExitGraph_isAdmissibleGrammar,
    isClosedShare_doubleStayShares_zero, ?_, ?_, ?_⟩
  · intro h
    have key : ∀ R, (doubleStayExitGraph.maskSub
        isClosedShare_doubleStayShares_zero.support).IsProductive R → False := by
      intro R hR
      induction hR with
      | @step R p _ ih =>
        obtain ⟨q, hq⟩ := p
        have hq0 : q = 0 := by
          rw [coe_supportOf, mem_supportMask] at hq
          by_contra hne
          simp [doubleStayShares, hne] at hq
        subst hq0
        exact ih R (by simp [maskSub])
    exact key 0 (h 0)
  · have h := NamedLaw.doubleStayExitGraph_witness.2.2.2.2.1
    unfold Matrix.realRadius
    rw [h]
    rfl
  · intro m hm h0
    have hsum : ∀ t, m t 0 0 = 2 - m t 0 1 := fun t => by
      have h := (hm t).2 0
      simp only [Fin.sum_univ_two] at h
      have hn : (doubleStayExitGraph.n 0 : ℝ) = 2 := by
        change ((Fintype.card (Fin 2) : ℕ) : ℝ) = 2
        simp
      linarith
    have hshape : ∀ t, m t = doubleStayShares (m t 0 1) := fun t => by
      funext R q
      have hR : R = 0 := Subsingleton.elim R 0
      subst hR
      fin_cases q
      · simp [doubleStayShares, hsum t]
      · simp [doubleStayShares]
    have hx0 : ∀ t, 0 < m t 0 1 := fun t => (hm t).1 0 1
    have hx2 : ∀ t, m t 0 1 < 2 := fun t => by
      have := (hm t).1 0 0
      rw [hsum t] at this
      linarith
    have hOU : Condensation.IsOutsideUniform doubleStayExitGraph
        (Condensation.component doubleStayExitGraph 0) :=
      fun _ _ _ _ _ _ S hS =>
        absurd (Subsingleton.elim S 0 ▸ Condensation.mem_component_self doubleStayExitGraph 0) hS
    have hrow : ∀ t (q : Fin 2),
        doubleStayExitGraph.chart doubleStayExitGraph.unitCharge (m t) 0 q =
          doubleStayExitGraph.diversityRows doubleStayExitGraph.diversityExportVector
            (doubleStayShares (m t 0 1)) 0 q := fun t q => by
      rw [← hshape t]
      exact (doubleStayExitGraph.diversityRows_eq_chart_unitCharge_of_outsideUniform
        doubleStayExitGraph_productive (hm t).1
        doubleStayExitGraph.diversityExportVector_pos 0 hOU 0
        (Condensation.mem_component_self doubleStayExitGraph 0) q).symm
    have hcont : Continuous doubleStayShares := by
      refine continuous_pi fun _ => continuous_pi fun q => ?_
      by_cases hq : q = 0
      · simp only [doubleStayShares, hq, if_true]
        fun_prop
      · simp only [doubleStayShares, hq, if_false]
        fun_prop
    refine ⟨?_, ?_, ?_⟩
    · have := (hcont.tendsto 0).comp h0
      refine this.congr fun t => ?_
      exact (hshape t).symm
    · have hlim : Tendsto (fun t => (3 - Real.sqrt (1 + 4 * m t 0 1)) / 4) atTop
          (𝓝 ((3 - Real.sqrt (1 + 4 * 0)) / 4)) :=
        ((by fun_prop : Continuous fun x : ℝ => (3 - Real.sqrt (1 + 4 * x)) / 4).tendsto 0).comp h0
      have hval : (3 - Real.sqrt (1 + 4 * 0)) / 4 = (1 / 2 : ℝ) := by norm_num
      rw [hval] at hlim
      refine hlim.congr fun t => ?_
      rw [hrow t 0, doubleStayExitGraph_stay (hx0 t) (hx2 t)]
    · have hlim : Tendsto (fun t => (1 + Real.sqrt (1 + 4 * m t 0 1)) / 4) atTop
          (𝓝 ((1 + Real.sqrt (1 + 4 * 0)) / 4)) :=
        ((by fun_prop : Continuous fun x : ℝ => (1 + Real.sqrt (1 + 4 * x)) / 4).tendsto 0).comp h0
      have hval : (1 + Real.sqrt (1 + 4 * 0)) / 4 = (1 / 2 : ℝ) := by norm_num
      rw [hval] at hlim
      refine hlim.congr fun t => ?_
      rw [hrow t 1, doubleStayExitGraph_exit (hx0 t) (hx2 t)]

end DiversityDivergence

end PricedGrammars
