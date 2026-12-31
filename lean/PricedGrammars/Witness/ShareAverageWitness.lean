/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Divergence.TwoLawDivergence
public import PricedGrammars.Estimation.PriorPseudoCounts
public import PricedGrammars.Witness.ShareMixingWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.ChargedSolveDynamics
import PricedGrammars.Estimation.CountConditionsClosest
import PricedGrammars.Estimation.CountTargetAttainment
import PricedGrammars.Estimation.DrawnUsesFlow
import PricedGrammars.Estimation.MomentMatchingProjection
import PricedGrammars.Estimation.PooledEstimateConsistency
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.DrawnChartSafety

/-!
# Mixing shares is not averaging laws: two witnesses

Two concrete grammars show that the share midpoint of two fitted laws and the average of the two
laws (the count-system shares of their averaged expected uses) are different pricings.

On the two-rule grammar `R₀ → ⟨R₁⟩⟨R₁⟩ | ε`, `R₁ → ⟨R₀⟩⟨R₀⟩ | ε` of
`ShareMixingWitness.graph`, with the two outputs `(0.9, 0.1; 0.2, 0.8)` and `(0.2, 0.8; 0.9, 0.1)`
at unit charge: their visit-weighted average recursive row at `R₀` (visits from `R₀`) is `11/20`;
the midpoint of their share vectors read off at unit charge prices that row below `11/20`, and the
midpoint of their share vectors read off at the charge `(1, 3; 1, 0.5)` prices it above `11/20`.

On the grammar `S → ⟨S⟩⟨A⟩ | ε`, `A → ⟨A⟩⟨A⟩ | ε` at unit charge, with share vectors
`(1.6, 0.4; 1.9, 0.1)` and `(1.8, 0.2; 0.1, 1.9)`: the from-zero solve `Γ̄(S)` at the
share midpoint is below its value at both ends, while at the count-system shares of the averaged
expected uses it is the mean of the two end values.

## Main definitions

* `ShareAverageWitness.chain` — the grammar `S → ⟨S⟩⟨A⟩ | ε`, `A → ⟨A⟩⟨A⟩ | ε`.
* `ShareAverageWitness.chainShares₁`, `ShareAverageWitness.chainShares₂` — its two share vectors.

## Main results

* `ShareAverageWitness.average_eq` — the visit-weighted average row is `11/20`.
* `ShareAverageWitness.midpoint_unit_lt` — the share midpoint at unit charge prices below `11/20`.
* `ShareAverageWitness.midpoint_charge_gt` — the share midpoint read off at `(1, 3; 1, 0.5)`
  prices above `11/20`.
* `ShareAverageWitness.chain_midpoint_lt` — on `chain`, `Γ̄(S)` at the share midpoint is below
  both ends.
* `ShareAverageWitness.chain_average_eq` — on `chain`, `Γ̄(S)` at the average of the two laws is
  the mean of the two end values.

## Modeling decisions

* **Pricing coordinates.** Every law is the pricing output of a share vector at a charge; a law is
  carried to another charge by reading off its share vector there (`Skeleton.chartInv`). The
  average of the two laws is formed from their expected uses by the count system
  (`Skeleton.countSystemShares`), never by mixing rows.
* **Exact arithmetic where it is available.** The read-off share vectors are rational and computed
  exactly; the from-zero solves are bounded through their harmonic-mean equations (an explicit root
  `(50 + 10√42)/17` at the unit-charge midpoint, a supersolution at the other charge, quadratic
  bounds on `chain`). The decimal values `0.426` and `0.587` (`abs_midpoint_unit_sub_lt`,
  `abs_midpoint_charge_sub_lt`) and `3.996`, `4.023`, `3.446` (`abs_chain_chargedLfp_sub_lt`) are
  also stated, each within `1/2000`.

## Scope

Two labelled witness grammars, each at the charges named; nothing is claimed about other grammars
or charges.

## Tags

witness
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace ShareAverageWitness

open Skeleton ShareMixingWitness

/-! ### The two-rule grammar of the share-mixing witness at a general charge -/

/-- The harmonic-mean operator of `ShareMixingWitness.graph` at a charge `γ` and shares `m`. Here
`y` is such that the charge through the recursive production of the rule `R` is its own charge plus
`2y`. -/
theorem phi_eq (γ m : graph.ProdFun) (R : Fin 2) (x : Fin 2 → ℝ) (y : ℝ)
    (hy : graph.prodCharge γ x (R := R) true = γ R true + 2 * y) :
    graph.chargedPhiAtShares γ m x R =
      2 / (m R true * (γ R true + 2 * y)⁻¹ + m R false * (γ R false)⁻¹) := by
  rw [Skeleton.chargedPhiAtShares, sum_production, hy, prodCharge_false,
    show graph.n R = 2 from Fintype.card_bool]
  push_cast
  rfl

/-- The midpoint of `sharesA` and `sharesB` is a share vector. Here the grammar is
`ShareMixingWitness.graph`. -/
theorem isShareVector_midpoint :
    graph.IsShareVector (fun R p => (sharesA R p + sharesB R p) / 2) := by
  have h := isShareVector_segment (t := 1 / 2) (by norm_num) (by norm_num)
  convert h using 3 with R p
  ring

/-- **The average of the two outputs at unit charge, read from `R₀`.** The two outputs visit `R₀`
equally often from `R₀`, so their visit-weighted average recursive row at `R₀` is the plain average
`(0.9 + 0.2)/2 = 11/20`. Here the grammar is `ShareMixingWitness.graph` and the two outputs are
those of `sharesA` and `sharesB`. -/
theorem average_eq :
    (graph.treeLawVisitation (graph.chart graph.unitCharge sharesA) 0 0 *
          graph.chart graph.unitCharge sharesA 0 true +
        graph.treeLawVisitation (graph.chart graph.unitCharge sharesB) 0 0 *
          graph.chart graph.unitCharge sharesB 0 true) /
      (graph.treeLawVisitation (graph.chart graph.unitCharge sharesA) 0 0 +
        graph.treeLawVisitation (graph.chart graph.unitCharge sharesB) 0 0) = 11 / 20 := by
  have hadm := graph_admissible (γ := graph.unitCharge) (fun _ _ => one_pos)
  obtain ⟨hQ, -, hQsub⟩ := drawnChart_safe hadm false isShareVector_sharesA
  obtain ⟨eA00, eA11, eA01, eA10⟩ := meanMatrix_entries (graph.chart graph.unitCharge sharesA)
  obtain ⟨eB00, eB11, eB01, eB10⟩ := meanMatrix_entries (graph.chart graph.unitCharge sharesB)
  obtain ⟨cA0, cA1⟩ := chart_sharesA
  obtain ⟨cB0, cB1⟩ := chart_sharesB
  have hM : graph.meanMatrix (graph.chart graph.unitCharge sharesB) =
      (graph.meanMatrix (graph.chart graph.unitCharge sharesA)).transpose := by
    ext i j
    rw [Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, eA00, eA11, eA01, eA10, eB00, eB11, eB01, eB10,
        cA0, cA1, cB0, cB1]
  have hv : graph.treeLawVisitation (graph.chart graph.unitCharge sharesB) 0 0 =
      graph.treeLawVisitation (graph.chart graph.unitCharge sharesA) 0 0 := by
    rw [treeLawVisitation_eq, treeLawVisitation_eq, Matrix.neumannSolve_transpose_single_apply,
      Matrix.neumannSolve_transpose_single_apply, hM]
    simp_rw [← Matrix.transpose_pow, Matrix.transpose_apply]
  have hpos : 1 ≤ graph.treeLawVisitation (graph.chart graph.unitCharge sharesA) 0 0 :=
    one_le_treeLawVisitation_self hQ hQsub
  rw [hv, cA0, cB0]
  field_simp
  norm_num

/-- **The share midpoint at unit charge prices the recursive row of `R₀` below `11/20`**: the
midpoint of the read-off share vectors has from-zero solves `x = (50 + 10√42)/17` at both rules, and
its recursive row at `R₀` is `1.83·x/(2(1 + 2x)) < 11/20`. Here the grammar is
`ShareMixingWitness.graph` and the midpoint is that of the shares read off at the unit charge from
the outputs of `sharesA` and `sharesB`. -/
theorem midpoint_unit_lt :
    graph.chart graph.unitCharge (fun R p =>
        (graph.chartInv graph.unitCharge (graph.chart graph.unitCharge sharesA) R p +
          graph.chartInv graph.unitCharge (graph.chart graph.unitCharge sharesB) R p) / 2)
        0 true < 11 / 20 := by
  have hu : graph.IsPositiveCharge graph.unitCharge := fun _ _ => one_pos
  rw [ChargedChartBijection.chartInv_chart graph_productive hu isShareVector_sharesA,
    ChargedChartBijection.chartInv_chart graph_productive hu isShareVector_sharesB]
  set x : ℝ := (50 + 10 * Real.sqrt 42) / 17 with hx
  have h42 : Real.sqrt 42 ^ 2 = 42 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 42 := Real.sqrt_nonneg _
  have hx0 : 0 < x := by rw [hx]; positivity
  have hxq : 17 * x ^ 2 = 100 * x + 100 := by rw [hx]; nlinarith
  have hfix : ∀ R : Fin 2, 2 / ((sharesA R true + sharesB R true) / 2 / (1 + 2 * x) +
      (sharesA R false + sharesB R false) / 2) = x := fun R => by
    have hR : (sharesA R true + sharesB R true) / 2 = 1.83 ∧
        (sharesA R false + sharesB R false) / 2 = 0.17 := by
      fin_cases R <;> norm_num [sharesA, sharesB]
    rw [hR.1, hR.2, div_eq_iff (by positivity)]
    field_simp
    nlinarith
  have hsolve := chargedLfp_eq_of_eqs isShareVector_midpoint ![x, x]
    (fun R => by fin_cases R <;> exact hx0.le) (hfix 0) (hfix 1)
  rw [(chart_true_eq _).1, hsolve]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [div_lt_iff₀ (by positivity)]
  norm_num [sharesA, sharesB]
  nlinarith

/-- **The recursive row of `R₀` at the share midpoint, unit charge**: it is `0.426` within `1/2000`.
Here the grammar is `ShareMixingWitness.graph` and the midpoint is that of the shares read off at
the unit charge from the outputs of `sharesA` and `sharesB`. -/
theorem abs_midpoint_unit_sub_lt :
    |graph.chart graph.unitCharge (fun R p =>
        (graph.chartInv graph.unitCharge (graph.chart graph.unitCharge sharesA) R p +
          graph.chartInv graph.unitCharge (graph.chart graph.unitCharge sharesB) R p) / 2)
        0 true - 0.426| < 1 / 2000 := by
  have hu : graph.IsPositiveCharge graph.unitCharge := fun _ _ => one_pos
  rw [ChargedChartBijection.chartInv_chart graph_productive hu isShareVector_sharesA,
    ChargedChartBijection.chartInv_chart graph_productive hu isShareVector_sharesB]
  set x : ℝ := (50 + 10 * Real.sqrt 42) / 17 with hx
  have h42 : Real.sqrt 42 ^ 2 = 42 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 42 := Real.sqrt_nonneg _
  have hx0 : 0 < x := by rw [hx]; positivity
  have hxq : 17 * x ^ 2 = 100 * x + 100 := by rw [hx]; nlinarith
  have hfix : ∀ R : Fin 2, 2 / ((sharesA R true + sharesB R true) / 2 / (1 + 2 * x) +
      (sharesA R false + sharesB R false) / 2) = x := fun R => by
    have hR : (sharesA R true + sharesB R true) / 2 = 1.83 ∧
        (sharesA R false + sharesB R false) / 2 = 0.17 := by
      fin_cases R <;> norm_num [sharesA, sharesB]
    rw [hR.1, hR.2, div_eq_iff (by positivity)]
    field_simp
    nlinarith
  have hsolve := chargedLfp_eq_of_eqs isShareVector_midpoint ![x, x]
    (fun R => by fin_cases R <;> exact hx0.le) (hfix 0) (hfix 1)
  rw [(chart_true_eq _).1, hsolve]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have h1 : 6.48 < Real.sqrt 42 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have h2 : Real.sqrt 42 < 6.481 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hx1 : 6.75 < x := by rw [hx]; linarith
  have hx2 : x < 6.76 := by rw [hx]; linarith
  rw [abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ (by positivity),
    div_lt_iff₀ (by positivity)]
  norm_num [sharesA, sharesB]
  constructor <;> nlinarith

/-- The expected charges of subcritical rows of `ShareMixingWitness.graph` at a charge `γ` solve the
two affine equations of the grammar. -/
theorem expectedCharge_eqs (γ : graph.ProdFun) {Q : graph.ProdFun}
    (hQsub : graph.IsSubcriticalLaw Q) :
    graph.expectedCharge γ Q 0 = Q 0 true * γ 0 true + Q 0 false * γ 0 false +
        2 * Q 0 true * graph.expectedCharge γ Q 1 ∧
      graph.expectedCharge γ Q 1 = Q 1 true * γ 1 true + Q 1 false * γ 1 false +
        2 * Q 1 true * graph.expectedCharge γ Q 0 := by
  obtain ⟨e00, e11, e01, e10⟩ := meanMatrix_entries Q
  have h := ChargedChartBijection.expectedCharge_eq_affine hQsub γ
  refine ⟨?_, ?_⟩
  · have h0 := congrFun h 0
    rw [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, e00, e01] at h0
    rw [Skeleton.chargePerNode, sum_production] at h0
    linarith
  · have h1 := congrFun h 1
    rw [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, e11, e10] at h1
    rw [Skeleton.chargePerNode, sum_production] at h1
    linarith

/-- The value of the expected charge of a law through the recursive production of `R₀` (resp. `R₁`)
and through a terminal production. Here the grammar is `ShareMixingWitness.graph`. -/
theorem prodChargeAtExpected_eqs (γ Q : graph.ProdFun) :
    graph.prodChargeAtExpected γ Q 0 true = γ 0 true + 2 * graph.expectedCharge γ Q 1 ∧
      graph.prodChargeAtExpected γ Q 1 true = γ 1 true + 2 * graph.expectedCharge γ Q 0 ∧
      ∀ R : Fin 2, graph.prodChargeAtExpected γ Q R false = γ R false := by
  refine ⟨?_, ?_, fun R => ?_⟩ <;>
    (erw [prodChargeAtExpected_apply]; simp [graph, Fin.sum_univ_two])

/-- **The share midpoint at the charge `(1, 3; 1, 0.5)` prices the recursive row of `R₀` above
`11/20`.** The two outputs of `sharesA` and `sharesB` at the unit charge, read off at that charge,
give share vectors whose midpoint has recursive row `a/(a + f₀(1 + 2Γ̄(R₁))/3)` at `R₀`, `a` and
`f₀` the shares of the midpoint at the recursive and the terminal production there; it is above
`11/20` because `Γ̄(R₁) ≤ 7`. Here the grammar is `ShareMixingWitness.graph`. -/
theorem midpoint_charge_gt :
    11 / 20 < graph.chart (fun R p => cond (show Bool from p) 1 (if R = 0 then 3 else 0.5))
      (fun R p =>
        (graph.chartInv (fun R p => cond (show Bool from p) 1 (if R = 0 then 3 else 0.5))
            (graph.chart graph.unitCharge sharesA) R p +
          graph.chartInv (fun R p => cond (show Bool from p) 1 (if R = 0 then 3 else 0.5))
            (graph.chart graph.unitCharge sharesB) R p) / 2) 0 true := by
  set c : graph.ProdFun := fun R p => cond (show Bool from p) 1 (if R = 0 then 3 else 0.5)
    with hcdef
  have hc : graph.IsPositiveCharge c := fun R p => by
    fin_cases R <;> cases p <;> norm_num [hcdef]
  have hadm := graph_admissible (γ := graph.unitCharge) (fun _ _ => one_pos)
  obtain ⟨hA, -, hAsub⟩ := drawnChart_safe hadm false isShareVector_sharesA
  obtain ⟨hB, -, hBsub⟩ := drawnChart_safe hadm false isShareVector_sharesB
  obtain ⟨cA0, cA1⟩ := chart_sharesA
  obtain ⟨cB0, cB1⟩ := chart_sharesB
  rw [show graph.drawnChart false graph.unitCharge sharesA =
    graph.chart graph.unitCharge sharesA from rfl] at hA hAsub
  rw [show graph.drawnChart false graph.unitCharge sharesB =
    graph.chart graph.unitCharge sharesB from rfl] at hB hBsub
  have rA0 := hA.2 0
  have rA1 := hA.2 1
  have rB0 := hB.2 0
  have rB1 := hB.2 1
  simp only [sum_production] at rA0 rA1 rB0 rB1
  obtain ⟨dA0, dA1⟩ := expectedCharge_eqs c hAsub
  obtain ⟨dB0, dB1⟩ := expectedCharge_eqs c hBsub
  have c0t : c 0 true = 1 := rfl
  have c0f : c 0 false = 3 := by norm_num [hcdef]
  have c1t : c 1 true = 1 := rfl
  have c1f : c 1 false = 0.5 := by norm_num [hcdef]
  rw [c0t, c0f, cA0] at dA0
  rw [c1t, c1f, cA1] at dA1
  rw [c0t, c0f, cB0] at dB0
  rw [c1t, c1f, cB1] at dB1
  rw [cA0] at rA0
  rw [cA1] at rA1
  rw [cB0] at rB0
  rw [cB1] at rB1
  have hGA0 : graph.expectedCharge c (graph.chart graph.unitCharge sharesA) 0 = 57 / 7 := by
    linarith
  have hGA1 : graph.expectedCharge c (graph.chart graph.unitCharge sharesA) 1 = 27 / 7 := by
    linarith
  have hGB0 : graph.expectedCharge c (graph.chart graph.unitCharge sharesB) 0 = 149 / 14 := by
    linarith
  have hGB1 : graph.expectedCharge c (graph.chart graph.unitCharge sharesB) 1 = 563 / 28 := by
    linarith
  obtain ⟨pA0, pA1, pAf⟩ := prodChargeAtExpected_eqs c (graph.chart graph.unitCharge sharesA)
  obtain ⟨pB0, pB1, pBf⟩ := prodChargeAtExpected_eqs c (graph.chart graph.unitCharge sharesB)
  set mlit : graph.ProdFun := fun R p => cond (show Bool from p)
    (if R = 0 then 49193 / 28310 else 143939 / 76005)
    (if R = 0 then 7427 / 28310 else 8071 / 76005) with hmlit
  have hn : ∀ R : Fin 2, (graph.n R : ℝ) = 2 := fun R => by
    rw [show graph.n R = 2 from Fintype.card_bool]; norm_num
  have e0f : graph.chart graph.unitCharge sharesA 0 false = 0.1 := by linarith
  have e0f' : graph.chart graph.unitCharge sharesB 0 false = 0.8 := by linarith
  have e1f : graph.chart graph.unitCharge sharesA 1 false = 0.8 := by linarith
  have e1f' : graph.chart graph.unitCharge sharesB 1 false = 0.1 := by linarith
  have h0t : (graph.chartInv c (graph.chart graph.unitCharge sharesA) 0 true +
      graph.chartInv c (graph.chart graph.unitCharge sharesB) 0 true) / 2 = mlit 0 true := by
    erw [chartInv_apply, chartInv_apply]
    rw [hn, pA0, pB0, c0t, hGA0, hGA1, hGB0, hGB1, cA0, cB0]
    norm_num [hmlit]
  have h0f : (graph.chartInv c (graph.chart graph.unitCharge sharesA) 0 false +
      graph.chartInv c (graph.chart graph.unitCharge sharesB) 0 false) / 2 = mlit 0 false := by
    erw [chartInv_apply, chartInv_apply]
    rw [hn, pAf, pBf, c0f, hGA0, hGB0, e0f, e0f']
    norm_num [hmlit]
  have h1t : (graph.chartInv c (graph.chart graph.unitCharge sharesA) 1 true +
      graph.chartInv c (graph.chart graph.unitCharge sharesB) 1 true) / 2 = mlit 1 true := by
    erw [chartInv_apply, chartInv_apply]
    rw [hn, pA1, pB1, c1t, hGA0, hGA1, hGB0, hGB1, cA1, cB1]
    norm_num [hmlit]
  have h1f : (graph.chartInv c (graph.chart graph.unitCharge sharesA) 1 false +
      graph.chartInv c (graph.chart graph.unitCharge sharesB) 1 false) / 2 = mlit 1 false := by
    erw [chartInv_apply, chartInv_apply]
    rw [hn, pAf, pBf, c1f, hGA1, hGB1, e1f, e1f']
    norm_num [hmlit]
  have hmid : (fun R p =>
      (graph.chartInv c (graph.chart graph.unitCharge sharesA) R p +
        graph.chartInv c (graph.chart graph.unitCharge sharesB) R p) / 2) = mlit := by
    funext R p
    fin_cases R <;> cases p
    exacts [h0f, h0t, h1f, h1t]
  rw [hmid]
  have hm : graph.IsShareVector mlit := by
    refine ⟨fun R p => ?_, fun R => ?_⟩
    · fin_cases R <;> cases p <;> norm_num [hmlit]
    · rw [sum_production, show graph.n R = 2 from Fintype.card_bool]
      fin_cases R <;> norm_num [hmlit]
  have hfix := ChargedLfp.isNonnegFixedPoint_chargedLfp hc hm.1
    graph_productive
  set Γ := graph.chargedLfp c mlit with hΓdef
  have hs0 : graph.chargedPhiAtShares c mlit ![10, 7] 0 ≤ 10 := by
    rw [phi_eq c mlit 0 _ 7 (by rw [prodCharge_zero_true]; rfl)]
    norm_num [hmlit, c0t, c0f]
  have hs1 : graph.chargedPhiAtShares c mlit ![10, 7] 1 ≤ 7 := by
    rw [phi_eq c mlit 1 _ 10 (by rw [prodCharge_one_true]; rfl)]
    norm_num [hmlit, c1t, c1f]
  have hsup : graph.IsSupersolution c mlit ![10, 7] := by
    refine ⟨fun R => by fin_cases R <;> norm_num, fun R => ?_⟩
    fin_cases R
    exacts [hs0, hs1]
  have hle := ChargedSolveDynamics.le_of_isSupersolution hc hm.1 hfix hsup
  have hY7 : Γ 1 ≤ 7 := hle 1
  have hY0 : 0 ≤ Γ 1 := hfix.1 1
  have h0 := hfix.2 0
  rw [phi_eq c mlit 0 Γ (Γ 1) (by rw [prodCharge_zero_true])] at h0
  have hch : graph.chart c mlit 0 true = mlit 0 true * Γ 0 /
      ((graph.n 0 : ℝ) * graph.prodCharge c Γ (R := 0) true) := rfl
  rw [hch, hn, prodCharge_zero_true, ← h0, c0t, c0f]
  have ha : mlit 0 true = 49193 / 28310 := rfl
  have hf : mlit 0 false = 7427 / 28310 := rfl
  rw [ha, hf]
  rw [lt_div_iff₀ (by positivity)]
  have hD : 0 < 49193 / 28310 * (1 + 2 * Γ 1)⁻¹ + 7427 / 28310 * (3 : ℝ)⁻¹ := by positivity
  rw [mul_div_assoc', lt_div_iff₀ hD]
  field_simp
  linarith

/-- **The recursive row of `R₀` at the share midpoint, second charge** `(1, 3; 1, 0.5)`: at the
midpoint of the share vectors read off at that charge from the unit-charge outputs of `sharesA` and
`sharesB`, it is `0.587` within `1/2000`. Here the grammar is `ShareMixingWitness.graph`. -/
theorem abs_midpoint_charge_sub_lt :
    |graph.chart (fun R p => cond (show Bool from p) 1 (if R = 0 then 3 else 0.5))
      (fun R p =>
        (graph.chartInv (fun R p => cond (show Bool from p) 1 (if R = 0 then 3 else 0.5))
            (graph.chart graph.unitCharge sharesA) R p +
          graph.chartInv (fun R p => cond (show Bool from p) 1 (if R = 0 then 3 else 0.5))
            (graph.chart graph.unitCharge sharesB) R p) / 2) 0 true - 0.587| < 1 / 2000 := by
  set c : graph.ProdFun := fun R p => cond (show Bool from p) 1 (if R = 0 then 3 else 0.5)
    with hcdef
  have hc : graph.IsPositiveCharge c := fun R p => by
    fin_cases R <;> cases p <;> norm_num [hcdef]
  have hadm := graph_admissible (γ := graph.unitCharge) (fun _ _ => one_pos)
  obtain ⟨hA, -, hAsub⟩ := drawnChart_safe hadm false isShareVector_sharesA
  obtain ⟨hB, -, hBsub⟩ := drawnChart_safe hadm false isShareVector_sharesB
  obtain ⟨cA0, cA1⟩ := chart_sharesA
  obtain ⟨cB0, cB1⟩ := chart_sharesB
  rw [show graph.drawnChart false graph.unitCharge sharesA =
    graph.chart graph.unitCharge sharesA from rfl] at hA hAsub
  rw [show graph.drawnChart false graph.unitCharge sharesB =
    graph.chart graph.unitCharge sharesB from rfl] at hB hBsub
  have rA0 := hA.2 0
  have rA1 := hA.2 1
  have rB0 := hB.2 0
  have rB1 := hB.2 1
  simp only [sum_production] at rA0 rA1 rB0 rB1
  obtain ⟨dA0, dA1⟩ := expectedCharge_eqs c hAsub
  obtain ⟨dB0, dB1⟩ := expectedCharge_eqs c hBsub
  have c0t : c 0 true = 1 := rfl
  have c0f : c 0 false = 3 := by norm_num [hcdef]
  have c1t : c 1 true = 1 := rfl
  have c1f : c 1 false = 0.5 := by norm_num [hcdef]
  rw [c0t, c0f, cA0] at dA0
  rw [c1t, c1f, cA1] at dA1
  rw [c0t, c0f, cB0] at dB0
  rw [c1t, c1f, cB1] at dB1
  rw [cA0] at rA0
  rw [cA1] at rA1
  rw [cB0] at rB0
  rw [cB1] at rB1
  have hGA0 : graph.expectedCharge c (graph.chart graph.unitCharge sharesA) 0 = 57 / 7 := by
    linarith
  have hGA1 : graph.expectedCharge c (graph.chart graph.unitCharge sharesA) 1 = 27 / 7 := by
    linarith
  have hGB0 : graph.expectedCharge c (graph.chart graph.unitCharge sharesB) 0 = 149 / 14 := by
    linarith
  have hGB1 : graph.expectedCharge c (graph.chart graph.unitCharge sharesB) 1 = 563 / 28 := by
    linarith
  obtain ⟨pA0, pA1, pAf⟩ := prodChargeAtExpected_eqs c (graph.chart graph.unitCharge sharesA)
  obtain ⟨pB0, pB1, pBf⟩ := prodChargeAtExpected_eqs c (graph.chart graph.unitCharge sharesB)
  set mlit : graph.ProdFun := fun R p => cond (show Bool from p)
    (if R = 0 then 49193 / 28310 else 143939 / 76005)
    (if R = 0 then 7427 / 28310 else 8071 / 76005) with hmlit
  have hn : ∀ R : Fin 2, (graph.n R : ℝ) = 2 := fun R => by
    rw [show graph.n R = 2 from Fintype.card_bool]; norm_num
  have e0f : graph.chart graph.unitCharge sharesA 0 false = 0.1 := by linarith
  have e0f' : graph.chart graph.unitCharge sharesB 0 false = 0.8 := by linarith
  have e1f : graph.chart graph.unitCharge sharesA 1 false = 0.8 := by linarith
  have e1f' : graph.chart graph.unitCharge sharesB 1 false = 0.1 := by linarith
  have h0t : (graph.chartInv c (graph.chart graph.unitCharge sharesA) 0 true +
      graph.chartInv c (graph.chart graph.unitCharge sharesB) 0 true) / 2 = mlit 0 true := by
    erw [chartInv_apply, chartInv_apply]
    rw [hn, pA0, pB0, c0t, hGA0, hGA1, hGB0, hGB1, cA0, cB0]
    norm_num [hmlit]
  have h0f : (graph.chartInv c (graph.chart graph.unitCharge sharesA) 0 false +
      graph.chartInv c (graph.chart graph.unitCharge sharesB) 0 false) / 2 = mlit 0 false := by
    erw [chartInv_apply, chartInv_apply]
    rw [hn, pAf, pBf, c0f, hGA0, hGB0, e0f, e0f']
    norm_num [hmlit]
  have h1t : (graph.chartInv c (graph.chart graph.unitCharge sharesA) 1 true +
      graph.chartInv c (graph.chart graph.unitCharge sharesB) 1 true) / 2 = mlit 1 true := by
    erw [chartInv_apply, chartInv_apply]
    rw [hn, pA1, pB1, c1t, hGA0, hGA1, hGB0, hGB1, cA1, cB1]
    norm_num [hmlit]
  have h1f : (graph.chartInv c (graph.chart graph.unitCharge sharesA) 1 false +
      graph.chartInv c (graph.chart graph.unitCharge sharesB) 1 false) / 2 = mlit 1 false := by
    erw [chartInv_apply, chartInv_apply]
    rw [hn, pAf, pBf, c1f, hGA1, hGB1, e1f, e1f']
    norm_num [hmlit]
  have hmid : (fun R p =>
      (graph.chartInv c (graph.chart graph.unitCharge sharesA) R p +
        graph.chartInv c (graph.chart graph.unitCharge sharesB) R p) / 2) = mlit := by
    funext R p
    fin_cases R <;> cases p
    exacts [h0f, h0t, h1f, h1t]
  rw [hmid]
  have hm : graph.IsShareVector mlit := by
    refine ⟨fun R p => ?_, fun R => ?_⟩
    · fin_cases R <;> cases p <;> norm_num [hmlit]
    · rw [sum_production, show graph.n R = 2 from Fintype.card_bool]
      fin_cases R <;> norm_num [hmlit]
  have hfix := ChargedLfp.isNonnegFixedPoint_chargedLfp hc hm.1
    graph_productive
  set Γ := graph.chargedLfp c mlit with hΓdef
  have hphi : ∀ y x : ℝ, graph.chargedPhiAtShares c mlit ![y, x] 0 =
        2 / (49193 / 28310 * (1 + 2 * x)⁻¹ + 7427 / 28310 * (3 : ℝ)⁻¹) ∧
      graph.chargedPhiAtShares c mlit ![y, x] 1 =
        2 / (143939 / 76005 * (1 + 2 * y)⁻¹ + 8071 / 76005 * (0.5 : ℝ)⁻¹) := fun y x => by
    rw [phi_eq c mlit 0 _ x (by rw [prodCharge_zero_true]; rfl),
      phi_eq c mlit 1 _ y (by rw [prodCharge_one_true]; rfl), c0t, c0f, c1t, c1f]
    exact ⟨rfl, rfl⟩
  have hsup : graph.IsSupersolution c mlit ![9.457, 6.50458] := by
    refine ⟨Fin.forall_fin_two.2 ⟨by norm_num, by norm_num⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · rw [(hphi _ _).1]
      norm_num
    · rw [(hphi _ _).2]
      norm_num
  have hsub : graph.IsSubsolution c mlit ![9.45661, 6.50431] := by
    refine ⟨Fin.forall_fin_two.2 ⟨by norm_num, by norm_num⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · rw [(hphi _ _).1]
      norm_num
    · rw [(hphi _ _).2]
      norm_num
  have hY1 : Γ 1 ≤ 6.50458 := ChargedLfp.chargedLfp_le_of_isSupersolution hc hm.1 hsup 1
  have hY2 : 6.50431 ≤ Γ 1 := ChargedSolveBracket.le_of_isSubsolution_of_isSupersolution hc hm.1
    hsub hfix.isSupersolution 1
  have hY0 : 0 ≤ Γ 1 := hfix.1 1
  have h0 := hfix.2 0
  rw [phi_eq c mlit 0 Γ (Γ 1) (by rw [prodCharge_zero_true])] at h0
  have hch : graph.chart c mlit 0 true = mlit 0 true * Γ 0 /
      ((graph.n 0 : ℝ) * graph.prodCharge c Γ (R := 0) true) := rfl
  rw [hch, hn, prodCharge_zero_true, ← h0, c0t, c0f]
  have ha : mlit 0 true = 49193 / 28310 := rfl
  have hf : mlit 0 false = 7427 / 28310 := rfl
  rw [ha, hf]
  have hv : 49193 / 28310 * (2 / (49193 / 28310 * (1 + 2 * Γ 1)⁻¹ + 7427 / 28310 * (3 : ℝ)⁻¹)) /
      (2 * (1 + 2 * Γ 1)) = 147579 / (155006 + 14854 * Γ 1) := by
    have : 0 < 49193 / 28310 * (1 + 2 * Γ 1)⁻¹ + 7427 / 28310 * (3 : ℝ)⁻¹ := by positivity
    have h3 : 0 < 155006 + 14854 * Γ 1 := by positivity
    field_simp
    ring
  rw [hv, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ (by positivity),
    div_lt_iff₀ (by positivity)]
  constructor <;> linarith

/-! ### The grammar `S → ⟨S⟩⟨A⟩ | ε`, `A → ⟨A⟩⟨A⟩ | ε` -/

/-- **Witness grammar** `S → ⟨S⟩⟨A⟩ | ε`, `A → ⟨A⟩⟨A⟩ | ε` on `Fin 2` (`S = 0`, `A = 1`):
production `true` is the reference production, production `false` is terminal. -/
def chain : Skeleton (Fin 2) where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := cond (show Bool from p) (if R = 0 then 1 else if S = 1 then 2 else 0) 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The share vector `(1.6, 0.4; 1.9, 0.1)` on `chain` (reference production first). -/
noncomputable def chainShares₁ : chain.ProdFun :=
  fun R p => cond (show Bool from p) (if R = 0 then 1.6 else 1.9) (if R = 0 then 0.4 else 0.1)

/-- The share vector `(1.8, 0.2; 0.1, 1.9)` on `chain` (reference production first). -/
noncomputable def chainShares₂ : chain.ProdFun :=
  fun R p => cond (show Bool from p) (if R = 0 then 1.8 else 0.1) (if R = 0 then 0.2 else 1.9)

/-- `chain` is productive: the terminal production closes every rule. -/
theorem chain_productive : chain.Productive := fun _ =>
  Skeleton.IsProductive.step (G := chain) false (fun _ h => absurd rfl h)

/-- Every rule of `chain` is reachable from `S`. -/
theorem chain_preconditioned : chain.IsPreconditioned 0 := by
  intro R
  fin_cases R
  · exact CountFlow.UsedReaches.refl
  · exact CountFlow.UsedReaches.step CountFlow.UsedReaches.refl (show chain.Production 0 from true)
      trivial (by decide)

/-- `chain` is admissible from `S` at every positive charge. -/
theorem chain_admissible {γ : chain.ProdFun} (hγ : chain.IsPositiveCharge γ) :
    chain.IsAdmissibleGrammar 0 γ :=
  IsAdmissibleGrammar.mk chain_preconditioned chain_productive (hγ.isActiveCharge 0)

/-- A sum over the productions of a rule of `chain`. -/
theorem chain_sum_production {R : Fin 2} (f : chain.Production R → ℝ) :
    ∑ p, f p = f true + f false :=
  Fintype.sum_bool f

/-- The harmonic-mean equations of `chain` at unit charge, denominators cleared: at a share vector
`m` with rows `(a, f)` at `S` and `(b, g)` at `A`, the from-zero solves `y = Γ̄(S)`,
`x = Γ̄(A)` are nonnegative and satisfy `x·b + x·g·(1 + 2x) = 2(1 + 2x)` and
`y·a + y·f·(1 + x + y) = 2(1 + x + y)`. -/
theorem chain_fixedPoint {m : chain.ProdFun} (hm : chain.IsShareVector m) {a f b g : ℝ}
    (ha : m 0 true = a) (hf : m 0 false = f) (hb : m 1 true = b) (hg : m 1 false = g) :
    0 ≤ chain.chargedLfp chain.unitCharge m 0 ∧
    0 ≤ chain.chargedLfp chain.unitCharge m 1 ∧
    chain.chargedLfp chain.unitCharge m 1 * b +
        chain.chargedLfp chain.unitCharge m 1 * g *
          (1 + 2 * chain.chargedLfp chain.unitCharge m 1) =
      2 * (1 + 2 * chain.chargedLfp chain.unitCharge m 1) ∧
    chain.chargedLfp chain.unitCharge m 0 * a +
        chain.chargedLfp chain.unitCharge m 0 * f *
          (1 + chain.chargedLfp chain.unitCharge m 0 +
            chain.chargedLfp chain.unitCharge m 1) =
      2 * (1 + chain.chargedLfp chain.unitCharge m 0 +
        chain.chargedLfp chain.unitCharge m 1) := by
  have hfix : chain.IsNonnegFixedPoint chain.unitCharge m
      (chain.chargedLfp chain.unitCharge m) :=
    ChargedLfp.isNonnegFixedPoint_chargedLfp
      (fun _ _ => one_pos) hm.1 chain_productive
  set Γ := chain.chargedLfp chain.unitCharge m with hΓ
  have hx := hfix.1 1
  have hy := hfix.1 0
  have hn : ∀ R : Fin 2, (chain.n R : ℝ) = 2 := fun R => by
    rw [show chain.n R = 2 from Fintype.card_bool]; norm_num
  have hc0 : chain.prodCharge chain.unitCharge Γ (R := 0) true = 1 + Γ 0 + Γ 1 := by
    simp [Skeleton.prodCharge, chain, Fin.sum_univ_two, unitCharge]
    ring
  have hc1 : chain.prodCharge chain.unitCharge Γ (R := 1) true = 1 + 2 * Γ 1 := by
    simp [Skeleton.prodCharge, chain, unitCharge]
  have hcf : ∀ R : Fin 2, chain.prodCharge chain.unitCharge Γ (R := R) false = 1 := fun R => by
    simp [Skeleton.prodCharge, chain, unitCharge]
  have e0 := hfix.2 0
  have e1 := hfix.2 1
  rw [Skeleton.chargedPhiAtShares, chain_sum_production, hc0, hcf, hn, ha, hf] at e0
  rw [Skeleton.chargedPhiAtShares, chain_sum_production, hc1, hcf, hn, hb, hg] at e1
  have p0t := hm.1 0 true
  have p0f := hm.1 0 false
  have p1t := hm.1 1 true
  have p1f := hm.1 1 false
  rw [ha] at p0t
  rw [hf] at p0f
  rw [hb] at p1t
  rw [hg] at p1f
  refine ⟨hy, hx, ?_, ?_⟩
  · have hD : 0 < b * (1 + 2 * Γ 1)⁻¹ + g * 1⁻¹ := by positivity
    rw [div_eq_iff hD.ne'] at e1
    field_simp at e1
    linarith
  · have hD : 0 < a * (1 + Γ 0 + Γ 1)⁻¹ + f * 1⁻¹ := by positivity
    rw [div_eq_iff hD.ne'] at e0
    field_simp at e0
    linarith

/-- `chainShares₁` and `chainShares₂` are share vectors, and so is every point of the segment
joining them. -/
theorem chain_isShareVector_segment {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    chain.IsShareVector (fun R p => t * chainShares₁ R p + (1 - t) * chainShares₂ R p) := by
  refine ⟨fun R p => ?_, fun R => ?_⟩
  · fin_cases R <;> cases p <;> simp [chainShares₁, chainShares₂] <;> nlinarith
  · rw [chain_sum_production, show chain.n R = 2 from Fintype.card_bool]
    fin_cases R <;> simp [chainShares₁, chainShares₂] <;> ring

/-- **The share midpoint lowers `Γ̄(S)` below both ends** on `chain` at unit charge: `Γ̄(S)` at the
midpoint of `chainShares₁` and `chainShares₂` is below `3.5`, while at each end it exceeds `3.9`
(`ShareAverageWitness.abs_chain_chargedLfp_sub_lt`). -/
theorem chain_midpoint_lt :
    chain.chargedLfp chain.unitCharge
        (fun R p => (chainShares₁ R p + chainShares₂ R p) / 2) 0 <
      chain.chargedLfp chain.unitCharge chainShares₁ 0 ∧
    chain.chargedLfp chain.unitCharge
        (fun R p => (chainShares₁ R p + chainShares₂ R p) / 2) 0 <
      chain.chargedLfp chain.unitCharge chainShares₂ 0 := by
  have hmid : chain.IsShareVector (fun R p => (chainShares₁ R p + chainShares₂ R p) / 2) := by
    convert chain_isShareVector_segment (t := 1 / 2) (by norm_num) (by norm_num) using 3 with R p
    ring
  have h₁ : chain.IsShareVector chainShares₁ := by
    convert chain_isShareVector_segment (t := 1) (by norm_num) (by norm_num) using 3 with R p
    ring
  have h₂ : chain.IsShareVector chainShares₂ := by
    convert chain_isShareVector_segment (t := 0) (by norm_num) (by norm_num) using 3 with R p
    ring
  obtain ⟨y0, x0, ex, ey⟩ := chain_fixedPoint hmid (a := 1.7) (f := 0.3) (b := 1) (g := 1)
    (by norm_num [chainShares₁, chainShares₂]) (by norm_num [chainShares₁, chainShares₂])
    (by norm_num [chainShares₁, chainShares₂]) (by norm_num [chainShares₁, chainShares₂])
  obtain ⟨y1, x1, ex1, ey1⟩ := chain_fixedPoint h₁ (a := 1.6) (f := 0.4) (b := 1.9) (g := 0.1)
    rfl rfl rfl rfl
  obtain ⟨y2, x2, ex2, ey2⟩ := chain_fixedPoint h₂ (a := 1.8) (f := 0.2) (b := 0.1) (g := 1.9)
    rfl rfl rfl rfl
  set y := chain.chargedLfp chain.unitCharge
    (fun R p => (chainShares₁ R p + chainShares₂ R p) / 2) 0
  set x := chain.chargedLfp chain.unitCharge
    (fun R p => (chainShares₁ R p + chainShares₂ R p) / 2) 1
  set Y₁ := chain.chargedLfp chain.unitCharge chainShares₁ 0
  set X₁ := chain.chargedLfp chain.unitCharge chainShares₁ 1
  set Y₂ := chain.chargedLfp chain.unitCharge chainShares₂ 0
  set X₂ := chain.chargedLfp chain.unitCharge chainShares₂ 1
  have hx : x < 1.62 := by nlinarith
  have hy : y < 3.5 := by nlinarith
  have hX₁ : 10.9 < X₁ := by nlinarith
  have hY₁ : 3.9 < Y₁ := by nlinarith
  have hX₂ : 1 < X₂ := by nlinarith
  have hY₂ : 3.9 < Y₂ := by nlinarith
  exact ⟨by linarith, by linarith⟩

/-- The charged operator of `chain` at the unit charge. -/
theorem chain_phi (m : chain.ProdFun) (x : Fin 2 → ℝ) :
    chain.chargedPhiAtShares chain.unitCharge m x 0 =
        2 / (m 0 true * (1 + x 0 + x 1)⁻¹ + m 0 false) ∧
      chain.chargedPhiAtShares chain.unitCharge m x 1 =
        2 / (m 1 true * (1 + 2 * x 1)⁻¹ + m 1 false) := by
  have hn : ∀ R : Fin 2, (chain.n R : ℝ) = 2 := fun R => by
    rw [show chain.n R = 2 from Fintype.card_bool]; norm_num
  have hc0 : chain.prodCharge chain.unitCharge x (R := 0) true = 1 + x 0 + x 1 := by
    simp [Skeleton.prodCharge, chain, Fin.sum_univ_two, unitCharge]
    ring
  have hc1 : chain.prodCharge chain.unitCharge x (R := 1) true = 1 + 2 * x 1 := by
    simp [Skeleton.prodCharge, chain, unitCharge]
  have hcf : ∀ R : Fin 2, chain.prodCharge chain.unitCharge x (R := R) false = 1 := fun R => by
    simp [Skeleton.prodCharge, chain, unitCharge]
  constructor
  · rw [Skeleton.chargedPhiAtShares, chain_sum_production, hc0, hcf, hn, inv_one, mul_one]
  · rw [Skeleton.chargedPhiAtShares, chain_sum_production, hc1, hcf, hn, inv_one, mul_one]

/-- **The three solved charges at `S` on `chain`**: `Γ̄(S)` at the unit charge is `3.996` at
`chainShares₁`, `4.023` at `chainShares₂` and `3.446` at their midpoint, each within `1/2000`. -/
theorem abs_chain_chargedLfp_sub_lt :
    |chain.chargedLfp chain.unitCharge chainShares₁ 0 - 3.996| < 1 / 2000 ∧
    |chain.chargedLfp chain.unitCharge chainShares₂ 0 - 4.023| < 1 / 2000 ∧
    |chain.chargedLfp chain.unitCharge
        (fun R p => (chainShares₁ R p + chainShares₂ R p) / 2) 0 - 3.446| < 1 / 2000 := by
  have hmid : chain.IsShareVector (fun R p => (chainShares₁ R p + chainShares₂ R p) / 2) := by
    convert chain_isShareVector_segment (t := 1 / 2) (by norm_num) (by norm_num) using 3 with R p
    ring
  have h₁ : chain.IsShareVector chainShares₁ := by
    convert chain_isShareVector_segment (t := 1) (by norm_num) (by norm_num) using 3 with R p
    ring
  have h₂ : chain.IsShareVector chainShares₂ := by
    convert chain_isShareVector_segment (t := 0) (by norm_num) (by norm_num) using 3 with R p
    ring
  have hγ : chain.IsPositiveCharge chain.unitCharge := fun _ _ => one_pos
  have hbr : ∀ {m : chain.ProdFun}, chain.IsShareVector m → ∀ {a b c d v : ℝ},
      chain.IsSubsolution chain.unitCharge m ![a, b] →
      chain.IsSupersolution chain.unitCharge m ![c, d] →
      v - 1 / 2000 < a → c < v + 1 / 2000 →
      |chain.chargedLfp chain.unitCharge m 0 - v| < 1 / 2000 := by
    intro m hm a b c d v hsub hsup ha hc
    have h1 := ChargedLfp.chargedLfp_le_of_isSupersolution hγ hm.1 hsup 0
    have h2 := ChargedSolveBracket.le_of_isSubsolution_of_isSupersolution hγ hm.1 hsub
      (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm.1 chain_productive).isSupersolution 0
    simp only [Matrix.cons_val_zero] at h1 h2
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  refine ⟨hbr (a := 3.99552) (b := 10.91586) (c := 3.99565) (d := 10.9163) h₁ ?_ ?_
      (by norm_num) (by norm_num),
    hbr (a := 4.02302) (b := 1.03486) (c := 4.0232) (d := 1.03491) h₂ ?_ ?_
      (by norm_num) (by norm_num),
    hbr (a := 3.44627) (b := 1.618) (c := 3.44641) (d := 1.61807) hmid ?_ ?_
      (by norm_num) (by norm_num)⟩
  all_goals
    refine ⟨Fin.forall_fin_two.2 ⟨by norm_num, by norm_num⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · rw [(chain_phi _ _).1]
      norm_num [chainShares₁, chainShares₂]
    · rw [(chain_phi _ _).2]
      norm_num [chainShares₁, chainShares₂]

/-- **The average of the two fitted laws keeps `Γ̄(S)` at the mean of the ends** on `chain` at unit
charge: the count-system shares of the averaged expected uses from `S` (full arm, base shares `𝟙`)
have `Γ̄(S)` equal to the mean of `Γ̄(S)` at `chainShares₁` and at `chainShares₂`. -/
theorem chain_average_eq :
    chain.chargedLfp chain.unitCharge
        (chain.countSystemShares chain.unitCharge (fun _ _ => 1) (fun R p =>
          (chain.drawnUses false chain.unitCharge chainShares₁ 0 R p +
            chain.drawnUses false chain.unitCharge chainShares₂ 0 R p) / 2)) 0 =
      (chain.chargedLfp chain.unitCharge chainShares₁ 0 +
        chain.chargedLfp chain.unitCharge chainShares₂ 0) / 2 := by
  have hu : chain.IsPositiveCharge chain.unitCharge := fun _ _ => one_pos
  have hadm := chain_admissible hu
  have h₁ : chain.IsShareVector chainShares₁ := by
    convert chain_isShareVector_segment (t := 1) (by norm_num) (by norm_num) using 3 with R p
    ring
  have h₂ : chain.IsShareVector chainShares₂ := by
    convert chain_isShareVector_segment (t := 0) (by norm_num) (by norm_num) using 3 with R p
    ring
  have h1 : chain.IsShareVector (fun _ _ => 1) := by
    refine ⟨fun _ _ => one_pos, fun R => ?_⟩
    rw [chain_sum_production, show chain.n R = 2 from Fintype.card_bool]
    norm_num
  have hms : ∀ k, chain.IsShareVector (![chainShares₁, chainShares₂] k) := fun k => by
    fin_cases k
    exacts [h₁, h₂]
  obtain ⟨hflow, -, -, hrest⟩ := countSystemShares_mixture_theory chain 0 2 ![1 / 2, 1 / 2]
    (fun k => by fin_cases k <;> norm_num) (by simp [Fin.sum_univ_two]; norm_num)
    (fun _ => false) (fun _ => chain.unitCharge) ![chainShares₁, chainShares₂] (fun _ => hadm) hms
  obtain ⟨-, -, hdoor⟩ := hrest false chain.unitCharge (fun _ _ => 1) hadm h1
  have hd := hdoor chain.unitCharge hu
  have hN : (fun R p => ∑ k, ![(1 : ℝ) / 2, 1 / 2] k * chain.drawnUses ((fun _ => false) k)
      ((fun _ => chain.unitCharge) k) (![chainShares₁, chainShares₂] k) 0 R p) =
      (fun R p => (chain.drawnUses false chain.unitCharge chainShares₁ 0 R p +
        chain.drawnUses false chain.unitCharge chainShares₂ 0 R p) / 2) := by
    funext R p
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hN' : (fun R p => ∑ k, ![(1 : ℝ) / 2, 1 / 2] k * chain.drawnUses false chain.unitCharge
      (![chainShares₁, chainShares₂] k) 0 R p) =
      (fun R p => (chain.drawnUses false chain.unitCharge chainShares₁ 0 R p +
        chain.drawnUses false chain.unitCharge chainShares₂ 0 R p) / 2) := hN
  rw [hN] at hflow
  have hd2 : chain.expectedCharge chain.unitCharge (chain.chart chain.unitCharge
      (chain.countSystemShares chain.unitCharge (fun _ _ => 1) (fun R p =>
        ∑ k, ![(1 : ℝ) / 2, 1 / 2] k * chain.drawnUses false chain.unitCharge
          (![chainShares₁, chainShares₂] k) 0 R p))) 0 =
      ∑ k, ![(1 : ℝ) / 2, 1 / 2] k * chain.expectedCharge chain.unitCharge
        (chain.chart chain.unitCharge (![chainShares₁, chainShares₂] k)) 0 := hd
  rw [hN'] at hd2
  have hdu : ∀ (m : chain.ProdFun), chain.IsShareVector m → ∀ R (p : chain.Production R),
      0 < chain.drawnUses false chain.unitCharge m 0 R p := fun m hm R p => by
    have h := lintegral_useCount_shareLaw_pos hadm false hm R p
    rw [lintegral_useCount_shareLaw hadm false hm R p] at h
    exact ENNReal.ofReal_pos.1 h
  have hNpos : ∀ R (p : chain.Production R),
      0 < (chain.drawnUses false chain.unitCharge chainShares₁ 0 R p +
        chain.drawnUses false chain.unitCharge chainShares₂ 0 R p) / 2 := fun R p => by
    have := hdu _ h₁ R p
    have := hdu _ h₂ R p
    positivity
  have hC : chain.IsShareVector (chain.countSystemShares chain.unitCharge (fun _ _ => 1)
      (fun R p => (chain.drawnUses false chain.unitCharge chainShares₁ 0 R p +
        chain.drawnUses false chain.unitCharge chainShares₂ 0 R p) / 2)) :=
    (drawnUses_countSystemShares hadm false h1 hNpos hflow).1
  rw [← expectedCharge_chart chain chain_productive hu hC,
    ← expectedCharge_chart chain chain_productive hu h₁,
    ← expectedCharge_chart chain chain_productive hu h₂]
  rw [hd2]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

end ShareAverageWitness

end PricedGrammars
