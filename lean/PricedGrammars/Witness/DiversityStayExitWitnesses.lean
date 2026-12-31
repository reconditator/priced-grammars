/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Diversity.DiversityStayExitClosedForm
public import PricedGrammars.Pricing.DoubleStayExitWitness
import PricedGrammars.Classical.NonnegMatrix.BlockPowerSeries
import PricedGrammars.DerivationLaw.Visitation.ComponentOccupancyClosedForm
import PricedGrammars.Diversity.DiversityPricingTheory
import PricedGrammars.Diversity.DiversityTicket

/-!
# Two one-rule witnesses: diversity and occupancy without a maximum

Two one-rule skeletons priced at the Diversity export vector, along the shares `(2 − t, t)` (stay,
exit):

* `A → a⟨A⟩ | b` (`stayExitGraph`, one occurrence of `A` in the stay): at every share vector the
  diversity from `A` is `exp(h(P_st)/(1 − P_st))`, with `P_st` the stay probability and `h` the
  binary entropy, and it tends to `+∞` as `t → 0⁺`.
* `A → ⟨A⟩⟨A⟩ | a` (`doubleStayExitGraph`, two occurrences of `A` in the stay): the from-zero solve
  is `Γ̄(A) = (1 + √(1 + 4t))/(2t)`; as `t → 0⁺` the exit probability tends to `1/2`, the occupancy
  of the component of `A` diverges, and the row entropy tends to `log 2`.

## Main results

* `DiversityDivergence.stayExitGraph_tendsto_exportMap` — the divergence on `A → a⟨A⟩ | b` (the
  closed form is `Skeleton.IsStayExit.exportMap_eq` at
  `DiversityDivergence.stayExitGraph_isStayExit`).
* `DiversityDivergence.doubleStayExitGraph_tendsto_exit`,
  `DiversityDivergence.doubleStayExitGraph_tendsto_componentOccupancy`,
  `DiversityDivergence.doubleStayExitGraph_tendsto_rowEntropy` — the limits of the exit probability,
  the occupancy and the row entropy on `A → ⟨A⟩⟨A⟩ | a`. The grammar, its shares and its closed-form
  from-zero solve (`DiversityDivergence.doubleStayExitGraph_chargedLfp`) are in
  `PricedGrammars.Pricing.DoubleStayExitWitness`.

## Modeling decisions

* **Skeletons as multiplicities.** Tokens are not part of a skeleton; a production is recorded by
  its multiplicities. Production `0` is the stay, production `1` the exit.
* **Pricing coordinates only.** Probabilities, occupancies and entropies are those of the pricing
  output at the charge of the Diversity export vector and the stated shares.

## Scope

Both skeletons have one rule; there is no reference out of the component, so the charge is `1` on
both productions at every export vector (`DiversityDivergence.charge_eq_one_of_fin_one`). These are
witnesses, not general statements.

## Tags

witness, diversity, occupancy, binary entropy, quadratic
-/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace PricedGrammars

namespace DiversityDivergence

/-! ### The linear self-loop `A → a⟨A⟩ | b` -/

/-- **The one-rule linear component** `A → a⟨A⟩ | b`: production `0` the stay (one occurrence of
`A`), production `1` the exit. -/
abbrev stayExitGraph : Skeleton (Fin 1) where
  Production := fun _ => Fin 2
  eFin := fun _ => inferInstance
  nonempty := fun _ => inferInstance
  mult := fun _ p _ => if p = 0 then 1 else 0
  cost := fun _ _ => 0
  cost_nonneg := fun _ _ => le_refl 0

/-- The rule of `A → a⟨A⟩ | b` is a stay-exit rule with stay `0` and exit `1`. -/
theorem stayExitGraph_isStayExit : stayExitGraph.IsStayExit 0 0 1 where
  ne := by decide
  cover := fun p => by fin_cases p <;> simp
  stay_mult := fun S => by fin_cases S; simp
  exit_mult := fun S => by simp

/-- The skeleton `A → a⟨A⟩ | b` is productive: the exit has no reference. -/
theorem stayExitGraph_productive : stayExitGraph.Productive := fun _ =>
  Skeleton.IsProductive.step (1 : Fin 2) fun S h => absurd (by simp) h

/-- **The diversity of the linear self-loop diverges.** On `A → a⟨A⟩ | b` along the shares
`(2 − t, t)`, the diversity from `A` tends to `+∞` as `t → 0⁺` (at every share vector it is
`exp(h(P_st)/(1 − P_st))`, with `P_st` the stay probability and `h` the binary entropy, by
`Skeleton.IsStayExit.exportMap_eq` at `DiversityDivergence.stayExitGraph_isStayExit`). Here the
charge is that of the Diversity export vector. -/
theorem stayExitGraph_tendsto_exportMap :
    Tendsto
      (fun t : ℝ => stayExitGraph.exportMap (fun _ q => if q = 0 then 2 - t else t)
        stayExitGraph.diversityExportVector 0)
      (𝓝[>] 0) atTop := by
  have h := stayExitGraph_isStayExit
  have hpool := stayExitGraph.diversityExportVector_pos
  -- the shares `(2 − t, t)` form a share vector for `t ∈ (0, 2)`
  have hsv : ∀ t : ℝ, 0 < t → t < 2 →
      stayExitGraph.IsShareVector (fun _ q => if q = 0 then 2 - t else t) := by
    intro t ht0 ht2
    refine ⟨fun S q => ?_, fun S => ?_⟩
    · change 0 < if q = 0 then 2 - t else t
      split_ifs <;> linarith
    · rw [h.sum_production]
      simp [Skeleton.n]
  -- a lower bound by `−log` of the exit probability
  have hlow : ∀ t : ℝ, 0 < t → t < 2 →
      -Real.log (Real.sqrt (t / 2)) ≤
        stayExitGraph.exportMap (fun _ q => if q = 0 then 2 - t else t)
          stayExitGraph.diversityExportVector 0 := by
    intro t ht0 ht2
    have hm := hsv t ht0 ht2
    rw [h.exportMap_eq stayExitGraph_productive hpool hm]
    have hsum := h.diversityRows_stay_add_exit stayExitGraph_productive
      hpool hm
    have hex := h.diversityRows_exit_eq stayExitGraph_productive hpool hm
    simp only [show ((1 : Fin 2) = 0) = False by decide, if_false] at hex
    set Pe := Real.sqrt (t / 2) with hPe
    have hPe0 : 0 < Pe := Real.sqrt_pos.mpr (by positivity)
    have hst : stayExitGraph.diversityRows stayExitGraph.diversityExportVector
        (fun _ q => if q = 0 then 2 - t else t) 0 0 = 1 - Pe := by linarith
    rw [hst, sub_sub_cancel, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, sub_sub_cancel]
    have hPe1 : Pe ≤ 1 := by
      rw [hPe, Real.sqrt_le_one]; linarith
    have hneg0 : 0 ≤ Real.negMulLog (1 - Pe) := Real.negMulLog_nonneg (by linarith) (by linarith)
    have hdiv : -Real.log Pe ≤ (Real.negMulLog (1 - Pe) + Real.negMulLog Pe) / Pe := by
      have e : Real.negMulLog Pe = -Pe * Real.log Pe := by rw [Real.negMulLog]
      rw [le_div_iff₀ hPe0]
      linarith
    refine hdiv.trans ?_
    exact (Real.add_one_le_exp _).trans' (by linarith)
  have hlim : Tendsto (fun t : ℝ => -Real.log (Real.sqrt (t / 2))) (𝓝[>] 0) atTop := by
    have hs : Tendsto (fun t : ℝ => Real.sqrt (t / 2)) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous fun t : ℝ => Real.sqrt (t / 2) := by fun_prop
        have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
        simpa using this
      · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        exact Real.sqrt_pos.mpr (by positivity)
    exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hs)
  refine tendsto_atTop_mono' _ ?_ hlim
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 2 by norm_num)] with t ht
  exact hlow t ht.1 ht.2

/-! ### The branching self-loop `A → ⟨A⟩⟨A⟩ | a` -/

/-- `√(1 + 4t) → 1` as `t → 0⁺`. -/
theorem tendsto_sqrt_one_add_four_mul :
    Tendsto (fun t : ℝ => Real.sqrt (1 + 4 * t)) (𝓝[>] 0) (𝓝 1) := by
  have hc : Continuous fun t : ℝ => Real.sqrt (1 + 4 * t) := by fun_prop
  have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simpa using this

/-- **The exit probability of the branching self-loop tends to `1/2`.** On `A → ⟨A⟩⟨A⟩ | a` at
shares `(2 − t, t)`, the exit probability tends to `1/2` as `t → 0⁺` (the from-zero solve in closed
form is `DiversityDivergence.doubleStayExitGraph_chargedLfp`). Here the charge is that of the
Diversity export vector. -/
theorem doubleStayExitGraph_tendsto_exit :
    Tendsto
      (fun t : ℝ => doubleStayExitGraph.diversityRows doubleStayExitGraph.diversityExportVector
        (fun _ q => if q = 0 then 2 - t else t) 0 1)
      (𝓝[>] 0) (𝓝 (1 / 2)) := by
  set G := doubleStayExitGraph
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < 2 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 2 by norm_num)] with t ht using ht
  have hsq := tendsto_sqrt_one_add_four_mul
  -- the exit probability
  have : Tendsto (fun t : ℝ => (1 + Real.sqrt (1 + 4 * t)) / 4) (𝓝[>] 0) (𝓝 (1 / 2)) := by
    have := (hsq.const_add 1).div_const 4
    norm_num at this ⊢
    exact this
  refine this.congr' ?_
  filter_upwards [hev] with t ht
  exact (doubleStayExitGraph_exit ht.1 ht.2).symm

/-- **The occupancy of the branching self-loop diverges.** On `A → ⟨A⟩⟨A⟩ | a` at shares
`(2 − t, t)`, the occupancy of the component of `A` tends to `+∞` as `t → 0⁺`. Here the charge is
that of the Diversity export vector. -/
theorem doubleStayExitGraph_tendsto_componentOccupancy :
    Tendsto
      (fun t : ℝ => componentOccupancy
        (doubleStayExitGraph.diversityMean doubleStayExitGraph.diversityExportVector
          (fun _ q => if q = 0 then 2 - t else t))
        (Condensation.component doubleStayExitGraph 0) 0)
      (𝓝[>] 0) atTop := by
  set G := doubleStayExitGraph
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < 2 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 2 by norm_num)] with t ht using ht
  have hsq := tendsto_sqrt_one_add_four_mul
  -- the occupancy
  have hocc : ∀ t : ℝ, 0 < t → t < 2 →
      componentOccupancy (G.diversityMean G.diversityExportVector (doubleStayShares t))
        (Condensation.component G 0) 0 = (((Real.sqrt (1 + 4 * t) - 1) / 2))⁻¹ := by
    intro t ht0 ht2
    obtain ⟨hP, -, hsub, -⟩ := G.diversityRows_isProperLaw_and_summable
      doubleStayExitGraph_productive G.diversityExportVector_pos
      (isShareVector_doubleStayShares ht0 ht2)
    have hMnn : ∀ i j, 0 ≤ G.diversityMean G.diversityExportVector (doubleStayShares t) i j := by
      intro i j
      rw [Skeleton.diversityMean_apply]
      exact Finset.sum_nonneg fun p _ => mul_nonneg (hP.1 i p) (Nat.cast_nonneg _)
    have hc : Condensation.component G 0 = {0} := by
      ext S; simp [Subsingleton.elim S 0, Condensation.mem_component_self]
    rw [hc, componentOccupancy_eq_one_div_of_eq_singleton hMnn hsub {0} 0 rfl,
      Matrix.componentRadius_singleton hMnn, Skeleton.diversityMean_apply, Fin.sum_univ_two,
      doubleStayExitGraph_stay ht0 ht2, doubleStayExitGraph_exit ht0 ht2]
    have h0 : G.mult 0 0 0 = 2 := rfl
    have h1 : G.mult 0 1 0 = 0 := rfl
    rw [h0, h1]
    push_cast
    ring
  have hlim : Tendsto (fun t : ℝ => ((Real.sqrt (1 + 4 * t) - 1) / 2)⁻¹) (𝓝[>] 0) atTop := by
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · have := (hsq.sub_const 1).div_const 2
      norm_num at this ⊢
      exact this
    · filter_upwards [hev] with t ht
      have : 1 < Real.sqrt (1 + 4 * t) := by
        rw [Real.lt_sqrt (by norm_num)]; linarith [ht.1]
      change 0 < (Real.sqrt (1 + 4 * t) - 1) / 2
      linarith
  refine hlim.congr' ?_
  filter_upwards [hev] with t ht
  exact (hocc t ht.1 ht.2).symm

/-- **The row entropy of the branching self-loop tends to `log 2`.** On `A → ⟨A⟩⟨A⟩ | a` at shares
`(2 − t, t)`, the entropy of the row of `A` tends to `log 2` as `t → 0⁺`. Here the charge is that of
the Diversity export vector. -/
theorem doubleStayExitGraph_tendsto_rowEntropy :
    Tendsto
      (fun t : ℝ => ∑ q : doubleStayExitGraph.Production 0, Real.negMulLog
        (doubleStayExitGraph.diversityRows doubleStayExitGraph.diversityExportVector
          (fun _ q => if q = 0 then 2 - t else t) 0 q))
      (𝓝[>] 0) (𝓝 (Real.log 2)) := by
  set G := doubleStayExitGraph
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < 2 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 2 by norm_num)] with t ht using ht
  have hsq := tendsto_sqrt_one_add_four_mul
  -- the row entropy
  have hcont : Tendsto (fun t : ℝ => Real.negMulLog ((3 - Real.sqrt (1 + 4 * t)) / 4) +
      Real.negMulLog ((1 + Real.sqrt (1 + 4 * t)) / 4)) (𝓝[>] 0)
      (𝓝 (Real.negMulLog (1 / 2) + Real.negMulLog (1 / 2))) := by
    have h1 : Tendsto (fun t : ℝ => (3 - Real.sqrt (1 + 4 * t)) / 4) (𝓝[>] 0) (𝓝 (1 / 2)) := by
      have := (hsq.const_sub 3).div_const 4
      norm_num at this ⊢
      exact this
    have h2 : Tendsto (fun t : ℝ => (1 + Real.sqrt (1 + 4 * t)) / 4) (𝓝[>] 0) (𝓝 (1 / 2)) := by
      have := (hsq.const_add 1).div_const 4
      norm_num at this ⊢
      exact this
    exact ((Real.continuous_negMulLog.tendsto _).comp h1).add
      ((Real.continuous_negMulLog.tendsto _).comp h2)
  have hval : Real.negMulLog (1 / 2) + Real.negMulLog (1 / 2) = Real.log 2 := by
    rw [Real.negMulLog, one_div, Real.log_inv]; ring
  rw [hval] at hcont
  refine hcont.congr' ?_
  filter_upwards [hev] with t ht
  change _ = ∑ q : Fin 2, Real.negMulLog (G.diversityRows G.diversityExportVector
    (doubleStayShares t) 0 q)
  rw [Fin.sum_univ_two, doubleStayExitGraph_stay ht.1 ht.2, doubleStayExitGraph_exit ht.1 ht.2]

end DiversityDivergence

end PricedGrammars
