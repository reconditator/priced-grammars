/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.CensusPressure
public import PricedGrammars.Witness.Branch2GrammarWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Witness.CensusGapBothSignsWitness

/-!
# The census gap of the witness pricing in closed form

On `CensusGapPositive.branch2`, `A → ⟨A⟩⟨B⟩ | ε`, `B → ⟨B⟩ | ε`, the census equation at an order `β`
is `Q(A → ⟨A⟩⟨B⟩)^β·Q(B → ε)^β·z² + Q(B → ⟨B⟩)^β·z = 1`, and at strictly positive rows `Q` and
`β ≥ 0` the pressure from `A` is `−ln z*` at a positive root `z*` of the equation. At the pricing
output `(4/5, 1/5; 1/2, 1/2)` the equation is `2z²/5 + z/2 = 1` at order one and `4z²/25 + z/4 = 1`
at order two, and the powered matrix has radius `4/5` and `16/25`. The gap `𝒫(β) − ln ρ(M_β)` is
`ln((5 + √185)/16)` at order one and `ln(5(5 + √281)/128)` at order two.

## Main results

* `CensusGapSigns.realPressure_eq_neg_log` — at strictly positive rows and `β ≥ 0`, the real
  pressure from `A` is `−ln z` at a positive root `z` of the census equation.
* `CensusGapSigns.realRadius_branch2_poweredMatrix_eq` — at strictly positive rows the radius of the
  powered matrix is `Q(A → ⟨A⟩⟨B⟩)^β` when `Q(B → ⟨B⟩)^β` does not exceed it.
* `CensusGapSigns.census_gap_values` — the pressures, the radii and the gaps at orders one and two
  at every priced grammar whose output is `(4/5, 1/5; 1/2, 1/2)`.

## Modeling decisions

* The pressure is read in `ℝ` (`PricedGrammar.realPressure`); a cyclic component is reachable, so it
  is the value of the extended pressure.
* The values are stated as logarithms of algebraic numbers; the decimals are not stated.

## Scope

One skeleton, one pricing output and two orders; the signs of the gap are in
`CensusGapSigns.census_gap_both_signs`.

## Tags

witness, pressure, powered matrix, census
-/

@[expose] public section

open Filter Topology

namespace PricedGrammars

namespace CensusGapSigns

open Skeleton BranchingGap CensusGapPositive

/-- **The pressure of `branch2` at a root of the census equation.** At strictly positive rows `Q`
and `β ≥ 0`, if `z > 0` solves `Q(A → ⟨A⟩⟨B⟩)^β·Q(B → ε)^β·z² + Q(B → ⟨B⟩)^β·z = 1`, the real
pressure from `A` is `−ln z`. -/
theorem realPressure_eq_neg_log {Q : branch2.ProdFun} (hQ : ∀ R p, 0 < Q R p) {β : ℝ}
    (hβ : 0 ≤ β) {z : ℝ} (hz : 0 < z)
    (h : Q 0 (branch2E 0 0) ^ β * Q 1 (branch2E 1 1) ^ β * z ^ 2 +
      Q 1 (branch2E 1 0) ^ β * z = 1) :
    branch2.realPressure Q 0 β = -Real.log z := by
  have hA := mul_pos (Real.rpow_pos_of_pos (hQ 0 (branch2E 0 0)) β)
    (Real.rpow_pos_of_pos (hQ 1 (branch2E 1 1)) β)
  have hB := Real.rpow_pos_of_pos (hQ 1 (branch2E 1 0)) β
  have key : ∀ z₀ : ℝ, 0 < z₀ → z₀ < z →
      -Real.log z ≤ branch2.realPressure Q 0 β ∧ branch2.realPressure Q 0 β ≤ -Real.log z₀ :=
    fun z₀ h0 hlt => realPressure_mem hQ hβ h0 (by
      rw [← h]
      have h1 : z₀ ^ 2 < z ^ 2 := pow_lt_pow_left₀ hlt h0.le two_ne_zero
      nlinarith) hz h.ge
  refine le_antisymm ?_ (key (z / 2) (half_pos hz) (half_lt_self hz)).1
  refine ge_of_tendsto
    ((Real.continuousAt_log hz.ne').neg.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio z))) ?_
  filter_upwards [Ioo_mem_nhdsLT hz] with y hy using (key y hy.1 hy.2).2

/-- **The radius of the powered matrix of `branch2`** is `Q(A → ⟨A⟩⟨B⟩)^β` when `Q(B → ⟨B⟩)^β` does
not exceed it, at strictly positive rows `Q`. -/
theorem realRadius_branch2_poweredMatrix_eq {Q : branch2.ProdFun} (hQ : ∀ R p, 0 < Q R p) {β : ℝ}
    (h : Q 1 (branch2E 1 0) ^ β ≤ Q 0 (branch2E 0 0) ^ β) :
    Matrix.realRadius (branch2.poweredMatrix Q β) = Q 0 (branch2E 0 0) ^ β :=
  le_antisymm (le_of_forall_gt_imp_ge_of_dense fun _ hc =>
      realRadius_branch2_poweredMatrix_le hQ β hc (h.trans hc.le))
    (le_realRadius_branch2_poweredMatrix (fun R p => (hQ R p).le) β)

/-- **The census gap in closed form.** At every priced grammar on `A → ⟨A⟩⟨B⟩ | ε`, `B → ⟨B⟩ | ε`
whose output is `(4/5, 1/5; 1/2, 1/2)`: the pressure from `A` is `ln((5 + √185)/20)` at order one
and `ln((5 + √281)/40)` at order two, the powered matrices have radii `4/5` and `16/25`, and the
gaps `𝒫(β) − ln ρ(M_β)` are `ln((5 + √185)/16)` and `ln(5(5 + √281)/128)`. -/
theorem census_gap_values (P : branch2.PricedGrammar) (hA : P.output 0 (branch2E 0 0) = 4 / 5)
    (hB : ∀ p : branch2.Production 1, P.output 1 p = 1 / 2) :
    P.realPressure 0 1 = Real.log ((5 + √185) / 20) ∧
    P.realPressure 0 2 = Real.log ((5 + √281) / 40) ∧
    Matrix.realRadius (P.poweredMatrix 1) = 4 / 5 ∧
    Matrix.realRadius (P.poweredMatrix 2) = 16 / 25 ∧
    P.realPressure 0 1 - Real.log (Matrix.realRadius (P.poweredMatrix 1)) =
      Real.log ((5 + √185) / 16) ∧
    P.realPressure 0 2 - Real.log (Matrix.realRadius (P.poweredMatrix 2)) =
      Real.log (5 * (5 + √281) / 128) := by
  have hQ : ∀ R p, 0 < P.output R p := P.output_pos
  have h185 : √185 * √185 = 185 := Real.mul_self_sqrt (by norm_num)
  have h281 : √281 * √281 = 281 := Real.mul_self_sqrt (by norm_num)
  have p185 : 0 < √185 := by positivity
  have p281 : 0 < √281 := by positivity
  have hP1 : P.realPressure 0 1 = Real.log ((5 + √185) / 20) := by
    rw [PricedGrammar.realPressure_eq, realPressure_eq_neg_log hQ zero_le_one
      (z := 20 / (5 + √185)) (by positivity) (by
        simp only [Real.rpow_one, hA, hB]
        field_simp
        nlinarith), ← Real.log_inv, inv_div]
  have hP2 : P.realPressure 0 2 = Real.log ((5 + √281) / 40) := by
    rw [PricedGrammar.realPressure_eq, realPressure_eq_neg_log hQ zero_le_two
      (z := 40 / (5 + √281)) (by positivity) (by
        simp only [Real.rpow_two, hA, hB]
        field_simp
        nlinarith), ← Real.log_inv, inv_div]
  have hR1 : Matrix.realRadius (P.poweredMatrix 1) = 4 / 5 := by
    rw [PricedGrammar.poweredMatrix_eq, realRadius_branch2_poweredMatrix_eq hQ (by
      simp only [Real.rpow_one, hA, hB]; norm_num), Real.rpow_one, hA]
  have hR2 : Matrix.realRadius (P.poweredMatrix 2) = 16 / 25 := by
    rw [PricedGrammar.poweredMatrix_eq, realRadius_branch2_poweredMatrix_eq hQ (by
      simp only [Real.rpow_two, hA, hB]; norm_num), Real.rpow_two, hA]
    norm_num
  refine ⟨hP1, hP2, hR1, hR2, ?_, ?_⟩
  · rw [hP1, hR1, ← Real.log_div (by positivity) (by norm_num)]
    congr 1
    ring
  · rw [hP2, hR2, ← Real.log_div (by positivity) (by norm_num)]
    congr 1
    ring

end CensusGapSigns

end PricedGrammars
