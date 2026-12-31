/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Estimation.BranchingDivergenceWitness
public import PricedGrammars.Pricing.GeometricMixture
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Complex.ExponentialBounds
import PricedGrammars.ChargedOperator.ChargedSolveDynamics
import PricedGrammars.DerivationLaw.Divergence.TwoLawPoweredSystem
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.StructureChange.LiftBaseLawWitness
import PricedGrammars.Witness.TreeFaceDivergenceWitness

/-!
# A finite critical endpoint of the two-law powered sum

On the one-rule branching skeleton `A → ⟨A⟩⟨A⟩ | ε` (`BranchingDivergence.treeSkeleton`) at the unit
charge, take the two pricings at the shares `(44/25, 6/25)` and `(26/25, 24/25)`. Their solved
charges are `5` and `5/3`, and their outputs are the rows `P = (2/5, 3/5)` and `Q = (1/5, 4/5)`.

At these rows the two-law powered system is the quadratic `Z = w₂·Z² + w₀`, with
`w₂ = (2/5)^α (1/5)^{1−α} = 2^α/5` and `w₀ = (3/5)^α (4/5)^{1−α}`. Its discriminant term is
`4·w₂·w₀ = (16/25)·(3/2)^α`, so a real root exists exactly at the orders
`α ≤ α_c = ln(25/16)/ln(3/2) = 1.10067…`. The two-law sum is finite there, since the smaller root is
a solution and the sum is the least solution. Above `α_c` it is infinite, since a finite sum would
be a real root. At `α_c` the discriminant vanishes and the sum is the double root
`1/(2w₂) = 1.1657…`. The geometric mixture at `α_c` draws the branching production with probability
exactly `1/2`, so its mean is one: it is critical, and no chart at a positive charge reaches it,
because every chart value is subcritical.

## Main results

* `CriticalEndpointWitness.exists_pricedGrammarP`, `CriticalEndpointWitness.exists_pricedGrammarQ`,
  `CriticalEndpointWitness.outputP_eq`, `CriticalEndpointWitness.outputQ_eq`: the two pricings
  at the unit charge exist, and at every such pricing the rows are `(2/5, 3/5)` and
  `(1/5, 4/5)`.
* `CriticalEndpointWitness.twoLawPoweredSum_eq`: at rows `(2/5, 3/5)` and `(1/5, 4/5)` (the
  first nonnegative, the second strictly positive), the two-law powered sum solves the
  quadratic at every real order, in `[0, ∞]`.
* `CriticalEndpointWitness.twoLawPoweredSum_ne_top_of_le`,
  `CriticalEndpointWitness.twoLawPoweredSum_eq_top_of_lt`,
  `CriticalEndpointWitness.twoLawPoweredSum_eq_of_eq_one`: the sum is finite where the
  discriminant is nonnegative, infinite where it is negative, and the double root where it
  vanishes.
* `CriticalEndpointWitness.twoLawDivergenceOrder_eq_criticalOrder`: the two-law divergence order
  is `ln(25/16)/ln(3/2)`.
* `CriticalEndpointWitness.criticalOrder_bounds`,
  `CriticalEndpointWitness.criticalOrder_lt_log_div_log`,
  `CriticalEndpointWitness.criticalRoot_bounds`: `1.10067 < α_c < 1.1007`,
  `α_c < ln(5/2)/ln 2`, and `1.1657 < 1/(2w₂(α_c)) < 1.1658`.
* `CriticalEndpointWitness.geometricMixtureRows_eq_half`,
  `CriticalEndpointWitness.meanMatrix_geometricMixtureRows_eq_one`: where the discriminant
  vanishes, both rows of the geometric mixture are `1/2` and its mean is one.
* `CriticalEndpointWitness.criticalEndpoint_of_pricings`: at every pair of the two pricings, in one
  statement, the stay outputs, the quadratic, the divergence order `α_c` with
  `1.1006 < α_c < 1.1007` and `α_c < ln(5/2)/ln 2`, the sum at `α_c` with its value and its bracket,
  the infinite sum above `α_c`, the geometric mixture at `α_c` with its stay output `1/2`, its mean
  one and its real radius one, and the chart refusal.

## Modeling decisions

* **Pricing coordinates.** Both rows are outputs of pricings at the unit charge and explicit
  share vectors. The solved charges are the unique nonnegative fixed points of the charged
  operator, and no probability is chosen. The geometric mixture is the
  `Skeleton.geometricMixtureRows`, read at the critical order.
* **Rows as hypotheses.** The lemmas about the two-law system take rows `P`, `Q` on the skeleton
  with the four entries as hypotheses, plus `0 ≤ P` and `0 < Q` as the two-law system
  needs. `CriticalEndpointWitness.criticalEndpoint_of_pricings` supplies these from the
  pricings.
* **`ℝ≥0∞` and `ℝ`.** The two-law sum lives in `[0, ∞]`. The quadratic is stated there at every
  real order, `∞` included. The numerical bounds are on its real value `toReal`, at the order
  where the sum is finite.
* **Certified numerics.** The decimal claims are strict rational brackets. They come from the
  logarithm series with explicit remainders: for `ln(5/6)`, `ln(11657/12500)` and `ln(5829/6250)`
  here, for `ln(4/5)` from `BlockLift.log_closedBlock_bounds`, and Mathlib's nine-digit
  bracket for `ln 2`.

## Scope

* This is a witness grammar: one skeleton, one charge and two share vectors. It shows that the
  endpoint of the finiteness interval of a two-law sum can be finite and critical: the bound
  `Skeleton.twoLawDivergenceOrder` is attained, with a finite sum, by a geometric mixture
  that is critical and so lies outside the image of the chart
  (`ChargedChartBijection.chart_mem`, every chart value subcritical). It says nothing about other
  grammars.
* The decimal values are rational brackets of width at most `10⁻⁴`, not exact decimals. Closed
  forms are proved only where stated: `α_c` as a ratio of logarithms, and the critical sum as
  `1/(2w₂(α_c))`.
* The two-law divergence order is read through `Skeleton.twoLawDivergenceOrder`, the
  supremum over orders of at least one. Orders below one are not described here, except that
  the quadratic holds at every order and the sum is finite at every order up to `α_c`.

## Tags

two-law powered sum, geometric mixture, critical law, quadratic, discriminant, witness
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace PricedGrammars

namespace CriticalEndpointWitness

open Skeleton BranchingDivergence

/-! ### The two pricings -/

/-- The shares `(44/25, 6/25)` are a share vector on `treeSkeleton`. -/
theorem isShareVector_sharesP :
    treeSkeleton.IsShareVector
      (fun (_ : Unit) (p : Bool) => if p then (44 / 25 : ℝ) else 6 / 25) := by
  refine ⟨fun _ p => ?_, fun R => ?_⟩
  · cases p <;> norm_num
  · cases R
    change ∑ p : Bool, (if p then _ else _ : ℝ) = ((treeSkeleton.n () : ℕ) : ℝ)
    rw [Fintype.sum_bool, treeSkeleton_n]; norm_num

/-- The shares `(26/25, 24/25)` are a share vector on `treeSkeleton`. -/
theorem isShareVector_sharesQ :
    treeSkeleton.IsShareVector
      (fun (_ : Unit) (p : Bool) => if p then (26 / 25 : ℝ) else 24 / 25) := by
  refine ⟨fun _ p => ?_, fun R => ?_⟩
  · cases p <;> norm_num
  · cases R
    change ∑ p : Bool, (if p then _ else _ : ℝ) = ((treeSkeleton.n () : ℕ) : ℝ)
    rw [Fintype.sum_bool, treeSkeleton_n]; norm_num

/-- At the unit charge and shares `(44/25, 6/25)` the solved charge `5` is a fixed point. Here the
grammar is `treeSkeleton`. -/
theorem isNonnegFixedPoint_five :
    treeSkeleton.IsNonnegFixedPoint treeSkeleton.unitCharge
      (fun (_ : Unit) (p : Bool) => if p then (44 / 25 : ℝ) else 6 / 25) (fun _ => 5) := by
  refine ⟨fun _ => by norm_num, fun R => ?_⟩
  cases R
  refine (chargedPhiAtShares_unitCharge_apply _ _).trans ?_
  norm_num

/-- At the unit charge and shares `(26/25, 24/25)` the solved charge `5/3` is a fixed point. Here
the grammar is `treeSkeleton`. -/
theorem isNonnegFixedPoint_five_thirds :
    treeSkeleton.IsNonnegFixedPoint treeSkeleton.unitCharge
      (fun (_ : Unit) (p : Bool) => if p then (26 / 25 : ℝ) else 24 / 25) (fun _ => 5 / 3) := by
  refine ⟨fun _ => by norm_num, fun R => ?_⟩
  cases R
  refine (chargedPhiAtShares_unitCharge_apply _ _).trans ?_
  norm_num

/-- **The pricing at shares `(44/25, 6/25)` exists** at the unit charge. Here the grammar is
`treeSkeleton`. -/
theorem exists_pricedGrammarP : ∃ P : treeSkeleton.PricedGrammar,
    P.charge = treeSkeleton.unitCharge ∧
      P.shares = fun (_ : Unit) (p : Bool) => if p then (44 / 25 : ℝ) else 6 / 25 :=
  ⟨⟨treeSkeleton.unitCharge, fun (_ : Unit) (p : Bool) => if p then (44 / 25 : ℝ) else 6 / 25,
    fun _ => 5, fun _ _ => one_pos, isShareVector_sharesP, isNonnegFixedPoint_five⟩,
    rfl, rfl⟩

/-- **The pricing at shares `(26/25, 24/25)` exists** at the unit charge. Here the grammar is
`treeSkeleton`. -/
theorem exists_pricedGrammarQ : ∃ Q : treeSkeleton.PricedGrammar,
    Q.charge = treeSkeleton.unitCharge ∧
      Q.shares = fun (_ : Unit) (p : Bool) => if p then (26 / 25 : ℝ) else 24 / 25 :=
  ⟨⟨treeSkeleton.unitCharge, fun (_ : Unit) (p : Bool) => if p then (26 / 25 : ℝ) else 24 / 25,
    fun _ => 5 / 3, fun _ _ => one_pos, isShareVector_sharesQ,
    isNonnegFixedPoint_five_thirds⟩, rfl, rfl⟩

/-- The output of a pricing on `treeSkeleton` at the unit charge with a constant solved charge. -/
theorem output_apply (P : treeSkeleton.PricedGrammar) (hc : P.charge = treeSkeleton.unitCharge)
    {Γ : ℝ} (hΓ : P.solvedCharge = fun _ => Γ) (p : treeSkeleton.Production ()) :
    P.output () p = P.shares () p * Γ /
      (2 * treeSkeleton.prodCharge treeSkeleton.unitCharge (fun _ => Γ) (R := ()) p) := by
  rw [PricedGrammar.output_eq, pricingOutput_apply, hc, hΓ, treeSkeleton_n]
  norm_num

/-- **The pricing at shares `(44/25, 6/25)` has output `(2/5, 3/5)`**: its solved charge is `5`.
Here the grammar is `treeSkeleton` and the charge the unit charge. -/
theorem outputP_eq (P : treeSkeleton.PricedGrammar) (hc : P.charge = treeSkeleton.unitCharge)
    (hs : P.shares = fun (_ : Unit) (p : Bool) => if p then (44 / 25 : ℝ) else 6 / 25) :
    P.output () true = 2 / 5 ∧ P.output () false = 3 / 5 := by
  have h := P.isFixedPoint
  rw [hc, hs] at h
  have hW := ChargedSolveDynamics.isNonnegFixedPoint_unique (fun _ _ => one_pos)
    isShareVector_sharesP.1 h isNonnegFixedPoint_five
  refine ⟨?_, ?_⟩
  · refine (output_apply P hc hW true).trans ?_
    norm_num [hs, prodCharge_eq]
  · refine (output_apply P hc hW false).trans ?_
    norm_num [hs, prodCharge_eq]

/-- **The pricing at shares `(26/25, 24/25)` has output `(1/5, 4/5)`**: its solved charge is `5/3`.
Here the grammar is `treeSkeleton` and the charge the unit charge. -/
theorem outputQ_eq (Q : treeSkeleton.PricedGrammar) (hc : Q.charge = treeSkeleton.unitCharge)
    (hs : Q.shares = fun (_ : Unit) (p : Bool) => if p then (26 / 25 : ℝ) else 24 / 25) :
    Q.output () true = 1 / 5 ∧ Q.output () false = 4 / 5 := by
  have h := Q.isFixedPoint
  rw [hc, hs] at h
  have hW := ChargedSolveDynamics.isNonnegFixedPoint_unique (fun _ _ => one_pos)
    isShareVector_sharesQ.1 h isNonnegFixedPoint_five_thirds
  refine ⟨?_, ?_⟩
  · refine (output_apply Q hc hW true).trans ?_
    norm_num [hs, prodCharge_eq]
  · refine (output_apply Q hc hW false).trans ?_
    norm_num [hs, prodCharge_eq]

/-! ### The critical order and its numerical value -/

/-- The coefficient `(2/5)^α (1/5)^{1−α}` of the branching production, at the stay outputs `2/5` and
`1/5`, is `2^α/5`. -/
theorem stayWeight_eq (α : ℝ) : (2 / 5 : ℝ) ^ α * (1 / 5 : ℝ) ^ (1 - α) = 2 ^ α / 5 := by
  have h : (2 : ℝ) ^ α = (2 / 5 : ℝ) ^ α / (1 / 5 : ℝ) ^ α := by
    rw [← Real.div_rpow (by norm_num) (by norm_num)]
    norm_num
  rw [Real.rpow_sub (by norm_num), Real.rpow_one, h]
  have : 0 < (1 / 5 : ℝ) ^ α := by positivity
  field_simp

/-- **The discriminant term** `4·w₂·w₀ = (16/25)·(3/2)^α`. Here `w₂ = (2/5)^α (1/5)^{1−α}` and
`w₀ = (3/5)^α (4/5)^{1−α}`. -/
theorem four_mul_weights_eq (α : ℝ) :
    4 * ((2 / 5 : ℝ) ^ α * (1 / 5 : ℝ) ^ (1 - α) * ((3 / 5 : ℝ) ^ α * (4 / 5 : ℝ) ^ (1 - α))) =
      16 / 25 * (3 / 2 : ℝ) ^ α := by
  have h1 : (2 / 5 : ℝ) ^ α * (1 / 5 : ℝ) ^ (1 - α) * ((3 / 5 : ℝ) ^ α * (4 / 5 : ℝ) ^ (1 - α))
      = (6 / 25 : ℝ) ^ α * (4 / 25 : ℝ) ^ (1 - α) := by
    rw [show (6 / 25 : ℝ) = 2 / 5 * (3 / 5) by norm_num,
      show (4 / 25 : ℝ) = 1 / 5 * (4 / 5) by norm_num,
      Real.mul_rpow (by norm_num) (by norm_num), Real.mul_rpow (by norm_num) (by norm_num)]
    ring
  have h2 : (3 / 2 : ℝ) ^ α = (6 / 25 : ℝ) ^ α / (4 / 25 : ℝ) ^ α := by
    rw [← Real.div_rpow (by norm_num) (by norm_num)]
    norm_num
  rw [h1, Real.rpow_sub (by norm_num), Real.rpow_one, h2]
  have : 0 < (4 / 25 : ℝ) ^ α := by positivity
  field_simp
  ring

/-- At the critical order `ln(25/16)/ln(3/2)` the power `(3/2)^α` is `25/16`. -/
theorem rpow_criticalOrder :
    (3 / 2 : ℝ) ^ (Real.log (25 / 16) / Real.log (3 / 2)) = 25 / 16 := by
  rw [Real.rpow_def_of_pos (by norm_num),
    mul_div_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 3 / 2)).ne',
    Real.exp_log (by norm_num)]

/-- **The quadratic `Z = w₂·Z² + w₀` has a real root exactly up to the critical order**:
`4·w₂·w₀ ≤ 1` exactly when `α ≤ ln(25/16)/ln(3/2)`. Here `w₂ = (2/5)^α (1/5)^{1−α}` and
`w₀ = (3/5)^α (4/5)^{1−α}`. -/
theorem four_mul_weights_le_one_iff (α : ℝ) :
    4 * ((2 / 5 : ℝ) ^ α * (1 / 5 : ℝ) ^ (1 - α) * ((3 / 5 : ℝ) ^ α * (4 / 5 : ℝ) ^ (1 - α)))
      ≤ 1 ↔ α ≤ Real.log (25 / 16) / Real.log (3 / 2) := by
  rw [four_mul_weights_eq]
  have h := Real.rpow_le_rpow_left_iff (x := 3 / 2) (y := α)
    (z := Real.log (25 / 16) / Real.log (3 / 2)) (by norm_num)
  rw [rpow_criticalOrder] at h
  rw [← h]
  constructor <;> intro h <;> linarith

/-- **The discriminant vanishes at the critical order.** -/
theorem four_mul_weights_criticalOrder :
    4 * ((2 / 5 : ℝ) ^ (Real.log (25 / 16) / Real.log (3 / 2)) *
        (1 / 5 : ℝ) ^ (1 - Real.log (25 / 16) / Real.log (3 / 2)) *
      ((3 / 5 : ℝ) ^ (Real.log (25 / 16) / Real.log (3 / 2)) *
        (4 / 5 : ℝ) ^ (1 - Real.log (25 / 16) / Real.log (3 / 2)))) = 1 := by
  rw [four_mul_weights_eq, rpow_criticalOrder]
  norm_num

/-- A certified bracket of `ln(5/6)`, by the logarithm series. -/
theorem log_five_sixths_bounds :
    (-0.18232156 : ℝ) < Real.log (5 / 6) ∧ Real.log (5 / 6) < -0.18232155 := by
  have h := Real.abs_log_sub_add_sum_range_le (show |(1 / 6 : ℝ)| < 1 by norm_num) 12
  rw [abs_le] at h
  norm_num [Finset.sum_range_succ] at h
  constructor <;> linarith [h.1, h.2]

/-- Certified one-sided bounds of `ln(11657/12500)` and `ln(5829/6250)`, by the logarithm
series. -/
theorem log_mixture_bounds :
    Real.log (11657 / 12500) < -0.06982 ∧ (-0.069737 : ℝ) < Real.log (5829 / 6250) := by
  have h1 := Real.abs_log_sub_add_sum_range_le (show |(843 / 12500 : ℝ)| < 1 by norm_num) 8
  have h2 := Real.abs_log_sub_add_sum_range_le (show |(421 / 6250 : ℝ)| < 1 by norm_num) 8
  rw [abs_le] at h1 h2
  norm_num [Finset.sum_range_succ] at h1 h2
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The two logarithms of the critical order `ln(25/16)/ln(3/2)`, in terms of `ln(4/5)` and
`ln(5/6)`. -/
theorem log_criticalOrder_eq :
    Real.log (25 / 16) = -2 * Real.log (4 / 5) ∧
      Real.log (3 / 2) = -(Real.log (4 / 5) + Real.log (5 / 6)) := by
  constructor
  · rw [show (25 / 16 : ℝ) = ((4 / 5) ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
    push_cast
    ring
  · rw [show (3 / 2 : ℝ) = (4 / 5 * (5 / 6))⁻¹ by norm_num, Real.log_inv,
      Real.log_mul (by norm_num) (by norm_num)]

/-- **The critical order `ln(25/16)/ln(3/2)` is `1.1006…`**: it lies strictly between `1.10067` and
`1.1007`. -/
theorem criticalOrder_bounds :
    11006.7 / 10000 < Real.log (25 / 16) / Real.log (3 / 2) ∧
      Real.log (25 / 16) / Real.log (3 / 2) < 11007 / 10000 := by
  obtain ⟨h1, h2⟩ := log_criticalOrder_eq
  have hA := BlockLift.log_closedBlock_bounds
  have hB := log_five_sixths_bounds
  have hpos : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  rw [h1, h2] at *
  constructor
  · rw [lt_div_iff₀ hpos]; linarith [hA.2.2.2.2.1, hA.2.2.2.2.2, hB.1, hB.2]
  · rw [div_lt_iff₀ hpos]; linarith [hA.2.2.2.2.1, hA.2.2.2.2.2, hB.1, hB.2]

/-- **The critical order `ln(25/16)/ln(3/2)` is below the radius bound** `ln(5/2)/ln 2`. -/
theorem criticalOrder_lt_log_div_log :
    Real.log (25 / 16) / Real.log (3 / 2) < Real.log (5 / 2) / Real.log 2 := by
  have hA := BlockLift.log_closedBlock_bounds
  have h2 : Real.log (5 / 2) = Real.log 2 - Real.log (4 / 5) := by
    rw [show (5 / 2 : ℝ) = 2 / (4 / 5) by norm_num, Real.log_div (by norm_num) (by norm_num)]
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hpos : (0 : ℝ) < Real.log 2 := by linarith
  refine criticalOrder_bounds.2.trans ?_
  rw [h2, lt_div_iff₀ hpos]
  nlinarith [hA.2.2.2.2.1, hA.2.2.2.2.2]

/-- **The double root at the critical order is `1.1657…`**: `1/(2w₂)`, where
`w₂ = (2/5)^α (1/5)^{1−α}` and `α = ln(25/16)/ln(3/2)`, lies strictly between `1.1657` and `1.1658`.
-/
theorem criticalRoot_bounds :
    11657 / 10000 < 1 / (2 * ((2 / 5 : ℝ) ^ (Real.log (25 / 16) / Real.log (3 / 2)) *
        (1 / 5 : ℝ) ^ (1 - Real.log (25 / 16) / Real.log (3 / 2)))) ∧
      1 / (2 * ((2 / 5 : ℝ) ^ (Real.log (25 / 16) / Real.log (3 / 2)) *
        (1 / 5 : ℝ) ^ (1 - Real.log (25 / 16) / Real.log (3 / 2)))) < 11658 / 10000 := by
  rw [stayWeight_eq]
  set c := Real.log (25 / 16) / Real.log (3 / 2) with hc
  obtain ⟨hc1, hc2⟩ := criticalOrder_bounds
  obtain ⟨hm1, hm2⟩ := log_mixture_bounds
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hE : (2 : ℝ) ^ c = Real.exp (Real.log 2 * c) := Real.rpow_def_of_pos (by norm_num) c
  have hup : Real.log 2 * c < Real.log 2 + -Real.log (11657 / 12500) := by
    nlinarith
  have hlo : Real.log 2 + -Real.log (5829 / 6250) < Real.log 2 * c := by
    nlinarith
  have hexp1 : Real.exp (Real.log 2 + -Real.log (11657 / 12500)) = 2 * (12500 / 11657) := by
    rw [Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
    norm_num
  have hexp2 : Real.exp (Real.log 2 + -Real.log (5829 / 6250)) = 2 * (6250 / 5829) := by
    rw [Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
    norm_num
  have hE1 : (2 : ℝ) ^ c < 2 * (12500 / 11657) := by
    rw [hE, ← hexp1]; exact Real.exp_lt_exp.2 hup
  have hE2 : 2 * (6250 / 5829) < (2 : ℝ) ^ c := by
    rw [hE, ← hexp2]; exact Real.exp_lt_exp.2 hlo
  have hpos : 0 < (2 : ℝ) ^ c := by positivity
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

/-! ### The two-law powered system is a quadratic -/

section Rows

variable {P Q : treeSkeleton.ProdFun}
  (hP1 : P () true = 2 / 5) (hP0 : P () false = 3 / 5)
  (hQ1 : Q () true = 1 / 5) (hQ0 : Q () false = 4 / 5)

include hP1 hP0 in
/-- The rows `(2/5, 3/5)` on `treeSkeleton` are nonnegative. -/
theorem nonneg_of_rows (T : Unit) (q : treeSkeleton.Production T) : 0 ≤ P T q := by
  cases T
  cases q
  · rw [hP0]; norm_num
  · rw [hP1]; norm_num

include hQ1 hQ0 in
/-- The rows `(1/5, 4/5)` on `treeSkeleton` are strictly positive. -/
theorem pos_of_rows (T : Unit) (q : treeSkeleton.Production T) : 0 < Q T q := by
  cases T
  cases q
  · rw [hQ0]; norm_num
  · rw [hQ1]; norm_num

include hP1 hP0 hQ1 hQ0 in
/-- The right side of the two-law powered system at the rows `(2/5, 3/5)` and `(1/5, 4/5)` is the
quadratic `w₂·y² + w₀`. Here the grammar is `treeSkeleton`, `y` the value at its rule, and
`w₂ = (2/5)^α (1/5)^{1−α}` and `w₀ = (3/5)^α (4/5)^{1−α}`. -/
theorem sum_twoLawFactor_eq (α : ℝ) (Y : Unit → ℝ≥0∞) :
    ∑ p, treeSkeleton.twoLawFactor P Q α () p * ∏ S, Y S ^ treeSkeleton.mult () p S =
      ENNReal.ofReal ((2 / 5 : ℝ) ^ α * (1 / 5 : ℝ) ^ (1 - α)) * Y () ^ 2 +
        ENNReal.ofReal ((3 / 5 : ℝ) ^ α * (4 / 5 : ℝ) ^ (1 - α)) := by
  change ∑ p : Bool, treeSkeleton.twoLawFactor P Q α () p *
    ∏ S : Unit, Y S ^ treeSkeleton.mult () p S = _
  rw [Fintype.sum_bool]
  erw [twoLawFactor_eq, twoLawFactor_eq]
  rw [hP1, hP0, hQ1, hQ0, if_pos (by norm_num), if_pos (by norm_num),
    ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2 / 5),
    ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 5),
    ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 3 / 5),
    ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 4 / 5),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  simp [Finset.univ_unique]

include hP1 hP0 hQ1 hQ0 in
/-- **The two-law powered sum solves the quadratic** `Z = w₂·Z² + w₀` at every real order, in
`[0, ∞]`. Here the grammar is `treeSkeleton`, `P` and `Q` have the rows `(2/5, 3/5)` and
`(1/5, 4/5)`, and `w₂ = (2/5)^α (1/5)^{1−α}` and `w₀ = (3/5)^α (4/5)^{1−α}`. -/
theorem twoLawPoweredSum_eq (α : ℝ) :
    treeSkeleton.twoLawPoweredSum P Q α () =
      ENNReal.ofReal ((2 / 5 : ℝ) ^ α * (1 / 5 : ℝ) ^ (1 - α)) *
          treeSkeleton.twoLawPoweredSum P Q α () ^ 2 +
        ENNReal.ofReal ((3 / 5 : ℝ) ^ α * (4 / 5 : ℝ) ^ (1 - α)) := by
  conv_lhs => rw [twoLawPoweredSum_recursion (nonneg_of_rows hP1 hP0) (pos_of_rows hQ1 hQ0) α]
  exact sum_twoLawFactor_eq hP1 hP0 hQ1 hQ0 α _

include hP1 hP0 hQ1 hQ0 in
/-- **A finite two-law powered sum is a real root**: its value `z` satisfies
`(2w₂z − 1)² = 1 − 4w₂w₀`. Here the grammar is `treeSkeleton`, `P` and `Q` have the rows
`(2/5, 3/5)` and `(1/5, 4/5)`, and `w₂ = (2/5)^α (1/5)^{1−α}` and `w₀ = (3/5)^α (4/5)^{1−α}`. -/
theorem sq_eq_of_ne_top {α : ℝ} (hne : treeSkeleton.twoLawPoweredSum P Q α () ≠ ⊤) :
    (2 * ((2 / 5 : ℝ) ^ α * (1 / 5 : ℝ) ^ (1 - α)) *
        (treeSkeleton.twoLawPoweredSum P Q α ()).toReal - 1) ^ 2 =
      1 - 4 * ((2 / 5 : ℝ) ^ α * (1 / 5 : ℝ) ^ (1 - α) *
        ((3 / 5 : ℝ) ^ α * (4 / 5 : ℝ) ^ (1 - α))) := by
  have ha : 0 < (2 / 5 : ℝ) ^ α * (1 / 5 : ℝ) ^ (1 - α) := by positivity
  have hb : 0 < (3 / 5 : ℝ) ^ α * (4 / 5 : ℝ) ^ (1 - α) := by positivity
  have h := twoLawPoweredSum_eq hP1 hP0 hQ1 hQ0 α
  have hterm : ENNReal.ofReal ((2 / 5 : ℝ) ^ α * (1 / 5 : ℝ) ^ (1 - α)) *
      treeSkeleton.twoLawPoweredSum P Q α () ^ 2 ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top hne)
  have htoReal := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add hterm ENNReal.ofReal_ne_top, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal ha.le, ENNReal.toReal_ofReal hb.le] at htoReal
  linear_combination (-4 * ((2 / 5 : ℝ) ^ α * (1 / 5 : ℝ) ^ (1 - α))) * htoReal

include hP1 hP0 hQ1 hQ0 in
/-- **Where the quadratic has no real root the two-law powered sum is infinite.** Here the grammar
is `treeSkeleton`, `P` and `Q` have the rows `(2/5, 3/5)` and `(1/5, 4/5)`, and the quadratic at the
order `α` is `Z = w₂·Z² + w₀` with `w₂ = (2/5)^α (1/5)^{1−α}` and `w₀ = (3/5)^α (4/5)^{1−α}`. -/
theorem twoLawPoweredSum_eq_top_of_lt {α : ℝ}
    (hd : 1 < 4 * ((2 / 5 : ℝ) ^ α * (1 / 5 : ℝ) ^ (1 - α) *
      ((3 / 5 : ℝ) ^ α * (4 / 5 : ℝ) ^ (1 - α)))) :
    treeSkeleton.twoLawPoweredSum P Q α () = ⊤ := by
  by_contra hne
  have hk := sq_eq_of_ne_top hP1 hP0 hQ1 hQ0 hne
  nlinarith [sq_nonneg (2 * ((2 / 5 : ℝ) ^ α * (1 / 5 : ℝ) ^ (1 - α)) *
    (treeSkeleton.twoLawPoweredSum P Q α ()).toReal - 1)]

include hP1 hP0 hQ1 hQ0 in
/-- **Where the quadratic has a real root the two-law powered sum is finite**: it is at most the
smaller root, a solution of the system, since the sum is the least solution. Here the grammar is
`treeSkeleton`, `P` and `Q` have the rows `(2/5, 3/5)` and `(1/5, 4/5)`, and the quadratic at the
order `α` is `Z = w₂·Z² + w₀` with `w₂ = (2/5)^α (1/5)^{1−α}` and `w₀ = (3/5)^α (4/5)^{1−α}`. -/
theorem twoLawPoweredSum_ne_top_of_le {α : ℝ}
    (hd : 4 * ((2 / 5 : ℝ) ^ α * (1 / 5 : ℝ) ^ (1 - α) *
      ((3 / 5 : ℝ) ^ α * (4 / 5 : ℝ) ^ (1 - α))) ≤ 1) :
    treeSkeleton.twoLawPoweredSum P Q α () ≠ ⊤ := by
  set a := (2 / 5 : ℝ) ^ α * (1 / 5 : ℝ) ^ (1 - α) with ha_def
  set b := (3 / 5 : ℝ) ^ α * (4 / 5 : ℝ) ^ (1 - α) with hb_def
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hd0 : 0 ≤ 1 - 4 * (a * b) := by linarith
  set r := Real.sqrt (1 - 4 * (a * b)) with hr_def
  have hr2 : r ^ 2 = 1 - 4 * (a * b) := Real.sq_sqrt hd0
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : r ≤ 1 := by nlinarith [mul_pos ha hb]
  have hy0 : 0 ≤ (1 - r) / (2 * a) := div_nonneg (by linarith) (by linarith)
  have hfix : a * ((1 - r) / (2 * a)) ^ 2 + b = (1 - r) / (2 * a) := by
    field_simp
    linear_combination hr2
  have hstep : treeSkeleton.twoLawPoweredStep P Q α (fun _ => ENNReal.ofReal ((1 - r) / (2 * a)))
      ≤ fun _ => ENNReal.ofReal ((1 - r) / (2 * a)) := by
    intro R
    cases R
    rw [twoLawPoweredStep_apply _ _ _ _ _,
      sum_twoLawFactor_eq hP1 hP0 hQ1 hQ0, ← ENNReal.ofReal_pow hy0, ← ENNReal.ofReal_mul ha.le,
      ← ENNReal.ofReal_add (by positivity) hb.le, hfix]
  have hle := twoLawPoweredSum_le_of_step_le (nonneg_of_rows hP1 hP0) (pos_of_rows hQ1 hQ0) α
    hstep ()
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle

include hP1 hP0 hQ1 hQ0 in
/-- **At a vanishing discriminant the two-law powered sum is the double root** `1/(2w₂)`. Here the
grammar is `treeSkeleton`, `P` and `Q` have the rows `(2/5, 3/5)` and `(1/5, 4/5)`, and the
quadratic at the order `α` is `Z = w₂·Z² + w₀` with `w₂ = (2/5)^α (1/5)^{1−α}` and
`w₀ = (3/5)^α (4/5)^{1−α}`. -/
theorem twoLawPoweredSum_eq_of_eq_one {α : ℝ}
    (hd : 4 * ((2 / 5 : ℝ) ^ α * (1 / 5 : ℝ) ^ (1 - α) *
      ((3 / 5 : ℝ) ^ α * (4 / 5 : ℝ) ^ (1 - α))) = 1) :
    treeSkeleton.twoLawPoweredSum P Q α () =
      ENNReal.ofReal (1 / (2 * ((2 / 5 : ℝ) ^ α * (1 / 5 : ℝ) ^ (1 - α)))) := by
  have hne := twoLawPoweredSum_ne_top_of_le hP1 hP0 hQ1 hQ0 hd.le
  have hk := sq_eq_of_ne_top hP1 hP0 hQ1 hQ0 hne
  rw [hd, sub_self, sq_eq_zero_iff, sub_eq_zero] at hk
  have ha : 0 < (2 / 5 : ℝ) ^ α * (1 / 5 : ℝ) ^ (1 - α) := by positivity
  rw [← ENNReal.ofReal_toReal hne]
  congr 1
  field_simp
  linarith

include hP1 hP0 hQ1 hQ0 in
/-- **At a vanishing discriminant the geometric mixture is the critical row** `(1/2, 1/2)`. Here the
grammar is `treeSkeleton`, `P` and `Q` have the rows `(2/5, 3/5)` and `(1/5, 4/5)`, and the mixture
at the order `α` is taken where `Z = w₂·Z² + w₀` has discriminant zero, with
`w₂ = (2/5)^α (1/5)^{1−α}` and `w₀ = (3/5)^α (4/5)^{1−α}`. -/
theorem geometricMixtureRows_eq_half {α : ℝ}
    (hd : 4 * ((2 / 5 : ℝ) ^ α * (1 / 5 : ℝ) ^ (1 - α) *
      ((3 / 5 : ℝ) ^ α * (4 / 5 : ℝ) ^ (1 - α))) = 1) (p : treeSkeleton.Production ()) :
    geometricMixtureRows treeSkeleton P Q α () p = 1 / 2 := by
  have ha : 0 < (2 / 5 : ℝ) ^ α * (1 / 5 : ℝ) ^ (1 - α) := by positivity
  have hZ := twoLawPoweredSum_eq_of_eq_one hP1 hP0 hQ1 hQ0 hd
  have hZr : (treeSkeleton.twoLawPoweredSum P Q α ()).toReal =
      1 / (2 * ((2 / 5 : ℝ) ^ α * (1 / 5 : ℝ) ^ (1 - α))) := by
    rw [hZ, ENNReal.toReal_ofReal (by positivity)]
  rw [geometricMixtureRows_apply, geometricMixtureWeights_apply, Finset.univ_unique,
    Finset.prod_singleton]
  have hu : (default : Unit) = () := rfl
  rw [hu, hZr]
  set a := (2 / 5 : ℝ) ^ α * (1 / 5 : ℝ) ^ (1 - α) with ha_def
  cases p
  · erw [hP0, hQ0]
    rw [if_pos (by norm_num)]
    simp only [treeSkeleton_mult, Bool.false_eq_true, if_false, pow_zero, mul_one]
    rw [div_div_eq_mul_div, div_one]
    linarith
  · erw [hP1, hQ1]
    rw [if_pos (by norm_num)]
    simp only [treeSkeleton_mult, if_true]
    rw [← ha_def]
    field_simp

include hP1 hP0 hQ1 hQ0 in
/-- **At a vanishing discriminant the mean of the geometric mixture is one.** Here the grammar is
`treeSkeleton`, `P` and `Q` have the rows `(2/5, 3/5)` and `(1/5, 4/5)`, and the mixture at the
order `α` is taken where `Z = w₂·Z² + w₀` has discriminant zero, with `w₂ = (2/5)^α (1/5)^{1−α}` and
`w₀ = (3/5)^α (4/5)^{1−α}`. -/
theorem meanMatrix_geometricMixtureRows_eq_one {α : ℝ}
    (hd : 4 * ((2 / 5 : ℝ) ^ α * (1 / 5 : ℝ) ^ (1 - α) *
      ((3 / 5 : ℝ) ^ α * (4 / 5 : ℝ) ^ (1 - α))) = 1) :
    treeSkeleton.meanMatrix (geometricMixtureRows treeSkeleton P Q α) () () = 1 := by
  rw [meanMatrix_apply]
  change ∑ p : Bool, geometricMixtureRows treeSkeleton P Q α () p *
    ((treeSkeleton.mult () p () : ℕ) : ℝ) = 1
  rw [Fintype.sum_bool]
  erw [geometricMixtureRows_eq_half hP1 hP0 hQ1 hQ0 hd true,
    geometricMixtureRows_eq_half hP1 hP0 hQ1 hQ0 hd false]
  simp only [treeSkeleton_mult]
  norm_num

include hP1 hP0 hQ1 hQ0 in
/-- **The two-law divergence order is the critical order** `ln(25/16)/ln(3/2)`: the two-law powered
sum is finite at the orders in `[1, ln(25/16)/ln(3/2)]` and infinite above
(`twoLawPoweredSum_ne_top_of_le`, `twoLawPoweredSum_eq_top_of_lt`, with
`four_mul_weights_le_one_iff`). Here the grammar is `treeSkeleton`, and `P` and `Q` have the rows
`(2/5, 3/5)` and `(1/5, 4/5)`. -/
theorem twoLawDivergenceOrder_eq_criticalOrder :
    treeSkeleton.twoLawDivergenceOrder P Q () =
      ((Real.log (25 / 16) / Real.log (3 / 2) : ℝ) : EReal) := by
  have hone : (1 : ℝ) ≤ Real.log (25 / 16) / Real.log (3 / 2) := by
    linarith [criticalOrder_bounds.1]
  have hset : {α : ℝ | 1 ≤ α ∧ treeSkeleton.twoLawPoweredSum P Q α () ≠ ⊤} =
      Set.Icc 1 (Real.log (25 / 16) / Real.log (3 / 2)) := by
    ext α
    simp only [Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨h1, hne⟩
      refine ⟨h1, le_of_not_gt fun hlt => hne ?_⟩
      exact twoLawPoweredSum_eq_top_of_lt hP1 hP0 hQ1 hQ0
        (lt_of_not_ge fun h => absurd ((four_mul_weights_le_one_iff α).1 h) (not_le.2 hlt))
    · rintro ⟨h1, h2⟩
      exact ⟨h1, twoLawPoweredSum_ne_top_of_le hP1 hP0 hQ1 hQ0
        ((four_mul_weights_le_one_iff α).2 h2)⟩
  rw [twoLawDivergenceOrder_eq, hset]
  apply le_antisymm
  · exact sSup_le (by rintro _ ⟨α, hα, rfl⟩; exact EReal.coe_le_coe_iff.2 hα.2)
  · exact le_sSup ⟨_, ⟨hone, le_rfl⟩, rfl⟩

end Rows

/-! ### The witness at the two pricings -/

/-- **A finite critical endpoint of the two-law sum.** On `treeSkeleton`, `A → ⟨A⟩⟨A⟩ | ε`, at the
unit charge, at every pair of pricings `P`, `Q` at shares `(44/25, 6/25)` and `(26/25, 24/25)`: the
stay outputs are `2/5` and `1/5`; the two-law powered sum solves `Z = w₂Z² + w₀` at every real order
`α`, with `w₂ = (2/5)^α (1/5)^{1−α}` and `w₀ = (3/5)^α (4/5)^{1−α}`; the two-law divergence order is
`α_c = ln(25/16)/ln(3/2) ∈ (1.1006, 1.1007)`, below `ln(5/2)/ln 2`; at `α_c` the sum is finite,
equal to `1/(2w₂(α_c)) ∈ (1.1657, 1.1658)`, and above `α_c` it is infinite; the geometric mixture at
`α_c` has stay output `1/2` and mean one, so real radius one, and no chart at a positive charge and
share vector reaches it. The two pricings exist by `exists_pricedGrammarP` and
`exists_pricedGrammarQ`. -/
theorem criticalEndpoint_of_pricings (P Q : treeSkeleton.PricedGrammar)
    (hcP : P.charge = treeSkeleton.unitCharge)
    (hsP : P.shares = (fun (_ : Unit) (p : Bool) => if p then (44 / 25 : ℝ) else 6 / 25))
    (hcQ : Q.charge = treeSkeleton.unitCharge)
    (hsQ : Q.shares = (fun (_ : Unit) (p : Bool) => if p then (26 / 25 : ℝ) else 24 / 25)) :
    P.output () true = 2 / 5 ∧ Q.output () true = 1 / 5 ∧
    (∀ α : ℝ, treeSkeleton.twoLawPoweredSum P.output Q.output α () =
      ENNReal.ofReal ((2 / 5 : ℝ) ^ α * (1 / 5 : ℝ) ^ (1 - α)) *
          treeSkeleton.twoLawPoweredSum P.output Q.output α () ^ 2 +
        ENNReal.ofReal ((3 / 5 : ℝ) ^ α * (4 / 5 : ℝ) ^ (1 - α))) ∧
    treeSkeleton.twoLawDivergenceOrder P.output Q.output () =
      ((Real.log (25 / 16) / Real.log (3 / 2) : ℝ) : EReal) ∧
    11006 / 10000 < Real.log (25 / 16) / Real.log (3 / 2) ∧
    Real.log (25 / 16) / Real.log (3 / 2) < 11007 / 10000 ∧
    Real.log (25 / 16) / Real.log (3 / 2) < Real.log (5 / 2) / Real.log 2 ∧
    treeSkeleton.twoLawPoweredSum P.output Q.output
        (Real.log (25 / 16) / Real.log (3 / 2)) () =
      ENNReal.ofReal (1 / (2 * ((2 / 5 : ℝ) ^ (Real.log (25 / 16) / Real.log (3 / 2)) *
        (1 / 5 : ℝ) ^ (1 - Real.log (25 / 16) / Real.log (3 / 2))))) ∧
    11657 / 10000 < (treeSkeleton.twoLawPoweredSum P.output Q.output
        (Real.log (25 / 16) / Real.log (3 / 2)) ()).toReal ∧
    (treeSkeleton.twoLawPoweredSum P.output Q.output
        (Real.log (25 / 16) / Real.log (3 / 2)) ()).toReal < 11658 / 10000 ∧
    (∀ α : ℝ, Real.log (25 / 16) / Real.log (3 / 2) < α →
      treeSkeleton.twoLawPoweredSum P.output Q.output α () = ⊤) ∧
    geometricMixtureRows treeSkeleton P.output Q.output
        (Real.log (25 / 16) / Real.log (3 / 2)) () true = 1 / 2 ∧
    treeSkeleton.meanMatrix (geometricMixtureRows treeSkeleton P.output Q.output
        (Real.log (25 / 16) / Real.log (3 / 2))) () () = 1 ∧
    Matrix.realRadius (treeSkeleton.meanMatrix (geometricMixtureRows treeSkeleton P.output
        Q.output (Real.log (25 / 16) / Real.log (3 / 2)))) = 1 ∧
    ∀ γ : treeSkeleton.ProdFun, treeSkeleton.IsPositiveCharge γ →
      ∀ m : treeSkeleton.ProdFun, treeSkeleton.IsShareVector m →
        treeSkeleton.chart γ m ≠ geometricMixtureRows treeSkeleton P.output Q.output
          (Real.log (25 / 16) / Real.log (3 / 2)) := by
  obtain ⟨hP1, hP0⟩ := outputP_eq P hcP hsP
  obtain ⟨hQ1, hQ0⟩ := outputQ_eq Q hcQ hsQ
  have hP : ∀ T q, 0 ≤ P.output T q := P.output_isProperLaw.1
  have hQ : ∀ T q, 0 < Q.output T q := Q.output_pos
  have hd := four_mul_weights_criticalOrder
  have hZ := twoLawPoweredSum_eq_of_eq_one hP1 hP0 hQ1 hQ0 hd
  have hZr : (treeSkeleton.twoLawPoweredSum P.output Q.output
      (Real.log (25 / 16) / Real.log (3 / 2)) ()).toReal =
      1 / (2 * ((2 / 5 : ℝ) ^ (Real.log (25 / 16) / Real.log (3 / 2)) *
        (1 / 5 : ℝ) ^ (1 - Real.log (25 / 16) / Real.log (3 / 2)))) := by
    rw [hZ, ENNReal.toReal_ofReal (by positivity)]
  have hR := meanMatrix_geometricMixtureRows_eq_one hP1 hP0 hQ1 hQ0 hd
  have hrad : Matrix.realRadius (treeSkeleton.meanMatrix (geometricMixtureRows treeSkeleton P.output
      Q.output (Real.log (25 / 16) / Real.log (3 / 2)))) = 1 := by
    rw [Matrix.realRadius_unit (by rw [hR]; norm_num), hR]
  refine ⟨hP1, hQ1, twoLawPoweredSum_eq hP1 hP0 hQ1 hQ0,
    twoLawDivergenceOrder_eq_criticalOrder hP1 hP0 hQ1 hQ0,
    by linarith [criticalOrder_bounds.1], criticalOrder_bounds.2, criticalOrder_lt_log_div_log,
    hZ, by rw [hZr]; exact criticalRoot_bounds.1, by rw [hZr]; exact criticalRoot_bounds.2,
    fun α hα => twoLawPoweredSum_eq_top_of_lt hP1 hP0 hQ1 hQ0
      (lt_of_not_ge fun h => absurd ((four_mul_weights_le_one_iff α).1 h) (not_le.2 hα)),
    geometricMixtureRows_eq_half hP1 hP0 hQ1 hQ0 hd true, hR, hrad, ?_⟩
  intro γ hγ m hm heq
  have hsub :=
    (ChargedChartBijection.chart_mem treeSkeleton_productive hγ hm).2.2
  rw [heq] at hsub
  have hlt := (Matrix.realRadius_lt_one_iff _).2 hsub
  rw [hrad] at hlt
  exact lt_irrefl _ hlt

end CriticalEndpointWitness

end PricedGrammars
