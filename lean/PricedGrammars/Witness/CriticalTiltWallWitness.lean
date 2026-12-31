/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.DoubleStayExitWitness
public import PricedGrammars.Pricing.SizeBiasedShares
public import PricedGrammars.Witness.ChainTruncationWitness
public import PricedGrammars.Witness.WallTwoTablesWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegMatrix.BlockPowerSeries
import PricedGrammars.DerivationLaw.Census.CriticalSizeWall
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.SizeTiltLimitAmplitude
import PricedGrammars.Pricing.WallDirectionLimits
import PricedGrammars.Witness.ThreeSegmentsWitness
import PricedGrammars.Witness.WallTwoTablesLimitWitness

/-!
# Witness: wall points of three small grammars

Three witness grammars for the wall points that the size-biased share vectors define.

* **The binary grammar** `A → ⟨A⟩⟨A⟩ | a` (`DiversityDivergence.doubleStayExitGraph`) at
  `Q = (1/2, 1/2)`: the one rule is a cyclic component and the size-biased share vector is
  `(2, 0)`.
* **A two-rule critical table** on `A → ⟨A⟩⟨B⟩ | ⟨B⟩ | a`, `B → ⟨A⟩ | b`
  (`WallTwoTablesWitness.skeleton`) at `A (2/5, 3/10, 3/10)`, `B (6/7, 1/7)`: proper, strictly
  positive, of spectral radius one, irreducible with right Perron vector `(1, 6/7)`; its
  size-biased share vector is `A (78/35, 27/35, 0)`, `B (2, 0)`, and at the unit charge the share
  vectors read off its size tilts converge to it as `x ↑ 1`.
* **The chain** `S → a⟨S⟩ | b` (`ChainTruncationWitness.skeleton`) at `P = (1/2, 1/2)`: the size
  transform is `(x/2)/(1 − x/2)` with radius of convergence `2`, the size tilt at `x` is the table
  of stay `x/2`, its share vector at the unit charge is `(x(2 − x/2), 2(1 − x/2)²)`, and as `x ↑ 2`
  the tilts tend to the exitless table `(1, 0)` and the share vectors to `(2, 0)`.

## Main results

* `CriticalTiltWallWitness.binary_sizeBiasedShares_half` — the binary grammar.
* `CriticalTiltWallWitness.critical_pair_sizeBiased` — the two-rule critical table, and
  `CriticalTiltWallWitness.critical_pair_sizeTilt_near_one` — its size tilt at `x = 0.9999`: the
  spectral radius and the share vector to four decimals.
* `CriticalTiltWallWitness.chain_sizeTransform_half`, `CriticalTiltWallWitness.chain_exitless_wall`
  — the chain.

## Modeling decisions

* The tables are written as literals on the skeletons named above; the size tilt is
  `Skeleton.sizeTiltRows`, read as the law it names, and its share vector is
  `Skeleton.chartInv` at the unit charge. Nothing here forms or edits a row.

## Scope

* These are witnesses on three grammars; nothing here is general.

## Tags

witness
-/

@[expose] public section

open Filter Topology

open scoped Matrix ENNReal

namespace PricedGrammars

namespace CriticalTiltWallWitness

open Skeleton Condensation

/-- **The binary grammar at `(1/2, 1/2)`.** On `S → ⟨S⟩⟨S⟩ | ε` the one rule is a cyclic
component and the size-biased share vector of `Q = (1/2, 1/2)` is `(2, 0)`. -/
theorem binary_sizeBiasedShares_half :
    (Finset.univ : Finset (Fin 1)) ∈
      cycComponents DiversityDivergence.doubleStayExitGraph ∧
    DiversityDivergence.doubleStayExitGraph.sizeBiasedShares (fun _ _ => (1 / 2 : ℝ))
        Finset.univ = DiversityDivergence.doubleStayShares 0 := by
  set G := DiversityDivergence.doubleStayExitGraph with hG
  have h00 : G.mult 0 0 0 = 2 := rfl
  have h10 : G.mult 0 1 0 = 0 := rfl
  have hC : (Finset.univ : Finset (Fin 1)) ∈ cycComponents G := by
    rw [mem_cycComponents]
    refine ⟨0, fun h => h.2 ⟨0, by rw [h00]; norm_num⟩, ?_⟩
    rw [component_eq_singleton_of_fin_one]
    rfl
  have hQ : G.IsPositiveLaw (fun _ _ => (1 / 2 : ℝ)) := fun _ _ => by norm_num
  have hM : G.meanMatrix (fun _ _ => (1 / 2 : ℝ)) 0 0 = 1 := by
    rw [meanMatrix_apply, Fin.sum_univ_two, h00, h10]
    norm_num
  have hrad : (G.meanMatrix (fun _ _ => (1 / 2 : ℝ))).componentRadius Finset.univ = 1 := by
    rw [show (Finset.univ : Finset (Fin 1)) = {0} from rfl,
      Matrix.componentRadius_singleton (G.meanMatrix_nonneg fun _ _ => by norm_num), hM]
  have hv : G.IsRightPerronVectorOn (fun _ _ => (1 / 2 : ℝ)) Finset.univ (fun _ => 1) := by
    refine ⟨fun _ _ => one_pos, fun R _ => ?_⟩
    rw [hrad, Fin.sum_univ_one, Subsingleton.elim R 0, hM]
  refine ⟨hC, ?_⟩
  funext R p
  rw [sizeBiasedShares, sizeBiasedLaw_eq hQ hC hv (Finset.mem_univ R), hrad,
    Subsingleton.elim R 0]
  have hn : (G.n 0 : ℝ) = 2 := by simp [hG, Skeleton.n]
  rw [hn]
  fin_cases p <;> simp [DiversityDivergence.doubleStayShares, h00]

open WallTwoTablesWitness in
/-- **A two-rule critical table and its size-biased share vector.** On `A → ⟨A⟩⟨B⟩ | ⟨B⟩ | a`,
`B → ⟨A⟩ | b` at `A (2/5, 3/10, 3/10)`, `B (6/7, 1/7)`: the table is proper, strictly positive
and critical, the whole skeleton is one cyclic component with right Perron vector `(1, 6/7)`, its
size-biased share vector is `A (78/35, 27/35, 0)`, `B (2, 0)`, and at the unit charge the share
vectors read off its size tilts converge to it as `x ↑ 1`. -/
theorem critical_pair_sizeBiased :
    skeleton.IsProperLaw (fun R p => if R = 0 then (if p.val = 0 then 2 / 5 else 3 / 10)
      else (if p.val = 0 then 6 / 7 else 1 / 7)) ∧
    skeleton.IsPositiveLaw (fun R p => if R = 0 then (if p.val = 0 then 2 / 5 else 3 / 10)
      else (if p.val = 0 then 6 / 7 else 1 / 7)) ∧
    Matrix.realRadius (skeleton.meanMatrix (fun R p => if R = 0 then
      (if p.val = 0 then 2 / 5 else 3 / 10) else (if p.val = 0 then 6 / 7 else 1 / 7))) = 1 ∧
    (Finset.univ : Finset (Fin 2)) ∈ cycComponents skeleton ∧
    skeleton.IsRightPerronVectorOn (fun R p => if R = 0 then
      (if p.val = 0 then 2 / 5 else 3 / 10) else (if p.val = 0 then 6 / 7 else 1 / 7))
      Finset.univ ![1, 6 / 7] ∧
    skeleton.sizeBiasedShares (fun R p => if R = 0 then (if p.val = 0 then 2 / 5 else 3 / 10)
        else (if p.val = 0 then 6 / 7 else 1 / 7)) Finset.univ =
      (fun R p => if R = 0 then (if p.val = 0 then 78 / 35 else if p.val = 1 then 27 / 35 else 0)
        else (if p.val = 0 then 2 else 0)) ∧
    Tendsto (fun x => skeleton.chartInv skeleton.unitCharge
        (skeleton.sizeTiltRows (fun R p => if R = 0 then (if p.val = 0 then 2 / 5 else 3 / 10)
          else (if p.val = 0 then 6 / 7 else 1 / 7)) x)) (𝓝[<] 1)
      (𝓝 (fun R p => if R = 0 then
        (if p.val = 0 then 78 / 35 else if p.val = 1 then 27 / 35 else 0)
        else (if p.val = 0 then 2 else 0))) := by
  set Q : skeleton.ProdFun := fun R p => if R = 0 then (if p.val = 0 then 2 / 5 else 3 / 10)
      else (if p.val = 0 then 6 / 7 else 1 / 7) with hQdef
  set m : skeleton.ProdFun := fun R p => if R = 0 then
      (if p.val = 0 then 78 / 35 else if p.val = 1 then 27 / 35 else 0)
      else (if p.val = 0 then 2 else 0) with hmdef
  have q1 : Q 0 pAB = 2 / 5 := rfl
  have q2 : Q 0 pB = 3 / 10 := rfl
  have q3 : Q 0 pa = 3 / 10 := rfl
  have q4 : Q 1 qA = 6 / 7 := rfl
  have q5 : Q 1 qb = 1 / 7 := rfl
  have m1 : m 0 pAB = 78 / 35 := rfl
  have m2 : m 0 pB = 27 / 35 := rfl
  have m3 : m 0 pa = 0 := rfl
  have m4 : m 1 qA = 2 := rfl
  have m5 : m 1 qb = 0 := rfl
  obtain ⟨hprop, hpos⟩ := proper_positive_of (Q := Q) (by rw [q1]; norm_num) (by rw [q2]; norm_num)
    (by rw [q3]; norm_num) (by rw [q4]; norm_num) (by rw [q5]; norm_num)
    (by rw [q1, q2, q3]; norm_num) (by rw [q4, q5]; norm_num)
  have hnn : ∀ i j, 0 ≤ skeleton.meanMatrix Q i j := skeleton.meanMatrix_nonneg hprop.1
  -- the mean matrix fixes `(1, 6/7)` and `(7/13, 6/13)`
  have hfix : ∀ c : ℝ, ∀ i, (skeleton.meanMatrix Q *ᵥ ![c, 6 / 7 * c]) i =
      1 * (![c, 6 / 7 * c] : Fin 2 → ℝ) i := fun c i => by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rcases WallTwoTablesWitness.rule_cases i with rfl | rfl
    · rw [meanMatrix_zero_zero, meanMatrix_zero_one, q1, q2]
      simp
      ring
    · rw [meanMatrix_one_zero, meanMatrix_one_one, q4]
      simp
  have hρ : (skeleton.meanMatrix Q).realRadius = 1 :=
    Matrix.realRadius_eq_of_mulVec_eq hnn (v := ![1, 6 / 7 * 1])
      (fun i => by rcases rule_cases i with rfl | rfl <;> norm_num) zero_le_one (hfix 1)
  -- the one cyclic component
  have hC : (Finset.univ : Finset (Fin 2)) ∈ cycComponents skeleton := by
    have h01 : Refs skeleton 0 1 := ⟨pAB, by simp [skeleton, pAB]⟩
    have h10 : Refs skeleton 1 0 := ⟨qA, by simp [skeleton, qA]⟩
    have h00 : Refs skeleton 0 0 := ⟨pAB, by simp [skeleton, pAB]⟩
    rw [mem_cycComponents]
    refine ⟨0, fun h => h.2 h00, ?_⟩
    ext S
    simp only [Finset.mem_univ, iff_true, mem_component_iff]
    rcases rule_cases S with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨Relation.TransGen.single h01, Relation.TransGen.single h10⟩
  have hrad : (skeleton.meanMatrix Q).componentRadius Finset.univ = 1 := by
    rw [Matrix.componentRadius_eq, Finset.coe_univ, Matrix.blockOn_univ, hρ]
  have hv : skeleton.IsRightPerronVectorOn Q Finset.univ ![1, 6 / 7] := by
    refine ⟨fun R _ => by rcases rule_cases R with rfl | rfl <;> norm_num, fun R _ => ?_⟩
    have h := hfix 1 R
    rw [Matrix.mulVec, dotProduct] at h
    rw [hrad]
    simpa using h
  -- the size-biased shares
  have hsb : skeleton.sizeBiasedShares Q Finset.univ = m := by
    funext R p
    rw [sizeBiasedShares, sizeBiasedLaw_eq hpos hC hv (Finset.mem_univ R), hrad]
    obtain ⟨s1, s2, s3, s4, s5⟩ := sum_mult_mul (M := ℝ) ![1, 6 / 7]
    rcases rule_cases R with rfl | rfl
    · rw [show skeleton.n 0 = 3 from rfl]
      rcases production_zero_cases p with rfl | rfl | rfl
      · rw [m1, s1, q1]; norm_num
      · rw [m2, s2, q2]; norm_num
      · rw [m3, s3]; norm_num
    · rw [show skeleton.n 1 = 2 from rfl]
      rcases production_one_cases p with rfl | rfl
      · rw [m4, s4, q4]; norm_num
      · rw [m5, s5]; norm_num
  refine ⟨hprop, hpos, hρ, hC, hv, hsb, ?_⟩
  -- the share vectors of the size tilts
  have hirr := isIrreducible_meanMatrix hprop.1 (hpos 0 pAB) (hpos 1 qA)
  have hP := tendsto_sizeTiltRows_nhdsLT_one productive hprop hpos hρ.le
  have hsafe : ∀ᶠ x in 𝓝[<] (1 : ℝ), skeleton.IsProperLaw (skeleton.sizeTiltRows Q x) ∧
      skeleton.IsPositiveLaw (skeleton.sizeTiltRows Q x) ∧
      skeleton.IsSubcriticalLaw (skeleton.sizeTiltRows Q x) := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
    exact sizeTiltRows_safe_of_realRadius_le_one productive hprop hpos hρ.le hx.1 hx.2
  have hy : ∀ R, 0 < (![7 / 13, 6 / 7 * (7 / 13)] : Fin 2 → ℝ) R := fun R => by
    rcases rule_cases R with rfl | rfl <;> norm_num
  have hy1 : ∑ R, (![7 / 13, 6 / 7 * (7 / 13)] : Fin 2 → ℝ) R = 1 := by
    rw [Fin.sum_univ_two]; norm_num
  have hMy : skeleton.meanMatrix Q *ᵥ ![7 / 13, 6 / 7 * (7 / 13)] =
      ![7 / 13, 6 / 7 * (7 / 13)] := funext fun i => by rw [hfix, one_mul]
  have h := (tendsto_chartInv_and_direction productive (γ := skeleton.unitCharge)
    (fun _ _ => one_pos) hpos hirr hy hy1 hMy hP hsafe).1
  convert h using 2
  funext R p
  obtain ⟨s1, s2, s3, s4, s5⟩ := sum_mult_mul (M := ℝ) ![7 / 13, 6 / 7 * (7 / 13)]
  rcases rule_cases R with rfl | rfl
  · rw [show skeleton.n 0 = 3 from rfl]
    rcases production_zero_cases p with rfl | rfl | rfl
    · rw [m1, s1, q1]; norm_num
    · rw [m2, s2, q2]; norm_num
    · rw [m3, s3]; norm_num
  · rw [show skeleton.n 1 = 2 from rfl]
    rcases production_one_cases p with rfl | rfl
    · rw [m4, s4, q4]; norm_num
    · rw [m5, s5]; norm_num

open WallTwoTablesWitness in
/-- The size tilt at `x = 0.9999` of the table of `critical_pair_sizeBiased`: its rows are proper
and subcritical, and its entries, the product `(P(A → ⟨A⟩⟨B⟩) + P(A → ⟨B⟩))·P(B → ⟨A⟩)` and the
determinant of `1 − M`, with `P` the tilted rows and `M` their mean matrix, lie in short rational
intervals. -/
theorem critical_pair_tilt_bounds {T : skeleton.ProdFun}
    (hT : T = skeleton.sizeTiltRows (fun R p => if R = 0 then (if p.val = 0 then 2 / 5 else 3 / 10)
        else (if p.val = 0 then 6 / 7 else 1 / 7)) 0.9999) :
    skeleton.IsProperLaw T ∧ skeleton.IsSubcriticalLaw T ∧
    ((0.39238575 < T 0 pAB ∧ T 0 pAB < 0.39238576) ∧ (0.30090294 < T 0 pB ∧ T 0 pB < 0.30090296) ∧
      (0.30671129 < T 0 pa ∧ T 0 pa < 0.30671130) ∧ (0.85439983 < T 1 qA ∧ T 1 qA < 0.85439985) ∧
      (0.14560015 < T 1 qb ∧ T 1 qb < 0.14560017)) ∧
    (0.592345 < (T 0 pAB + T 0 pB) * T 1 qA ∧ (T 0 pAB + T 0 pB) * T 1 qA < 0.592347) ∧
    0.01526848 < 1 - T 0 pAB - (T 0 pAB + T 0 pB) * T 1 qA ∧
      1 - T 0 pAB - (T 0 pAB + T 0 pB) * T 1 qA < 0.01526849 := by
  set Q : skeleton.ProdFun := fun R p => if R = 0 then (if p.val = 0 then 2 / 5 else 3 / 10)
      else (if p.val = 0 then 6 / 7 else 1 / 7) with hQdef
  have q1 : Q 0 pAB = 2 / 5 := rfl
  have q2 : Q 0 pB = 3 / 10 := rfl
  have q3 : Q 0 pa = 3 / 10 := rfl
  have q4 : Q 1 qA = 6 / 7 := rfl
  have q5 : Q 1 qb = 1 / 7 := rfl
  obtain ⟨hprop, hpos, hρ, -⟩ := critical_pair_sizeBiased
  change skeleton.IsProperLaw Q at hprop
  change skeleton.IsPositiveLaw Q at hpos
  change (skeleton.meanMatrix Q).realRadius = 1 at hρ
  obtain ⟨hprop', -, hsub'⟩ := sizeTiltRows_safe_of_realRadius_le_one productive hprop hpos
    hρ.le (x := 0.9999) (by norm_num) (by norm_num)
  rw [← hT] at hprop' hsub'
  have hone := sizeTransform_one_eq_one_of_realRadius_le_one productive hprop hpos hρ.le
  have hle : ∀ W, BranchingGap.sizeTransform skeleton Q 0.9999 W ≤ 1 := fun W =>
    (BranchingGap.sizeTransform_mono skeleton Q (by norm_num) W).trans_eq (hone W)
  have hne0 : ∀ W, BranchingGap.sizeTransform skeleton Q 0.9999 W ≠ 0 := fun W =>
    (BranchingGap.sizeTransform_pos productive hpos (by norm_num) W).ne'
  have hnode := toReal_sizeTransform_node_of_le_one hprop.1 (x := 0.9999) (by norm_num) hle
  set a : ℝ := (BranchingGap.sizeTransform skeleton Q 0.9999 0).toReal with ha
  set b : ℝ := (BranchingGap.sizeTransform skeleton Q 0.9999 1).toReal with hb
  have ha0 : 0 < a := ENNReal.toReal_pos (hne0 0) (ne_top_of_le_ne_top ENNReal.one_ne_top (hle 0))
  have ha1 : a ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (hle 0)
  have hprod : ∀ y : Fin 2 → ℝ, ∏ S, y S ^ skeleton.mult 0 pAB S = y 0 * y 1 ∧
      ∏ S, y S ^ skeleton.mult 0 pB S = y 1 ∧ ∏ S, y S ^ skeleton.mult 0 pa S = 1 ∧
      ∏ S, y S ^ skeleton.mult 1 qA S = y 0 ∧ ∏ S, y S ^ skeleton.mult 1 qb S = 1 := fun y => by
    simp [Fin.prod_univ_two, skeleton, pAB, pB, pa, qA, qb]
  obtain ⟨z1, z2, z3, z4, z5⟩ := hprod fun S =>
    (BranchingGap.sizeTransform skeleton Q 0.9999 S).toReal
  have ea : a = 0.9999 * (2 / 5 * (a * b) + 3 / 10 * b + 3 / 10) := by
    have h := hnode 0
    rw [sum_production_zero, z1, z2, z3, q1, q2, q3, mul_one] at h
    exact h
  have eb : b = 0.9999 * (6 / 7 * a + 1 / 7) := by
    have h := hnode 1
    rw [sum_production_one, z4, z5, q4, q5, mul_one] at h
    exact h
  -- the smaller root of the quadratic
  have e : (0.9999 : ℝ) ^ 2 * (12 / 35) * a ^ 2 + (0.9999 ^ 2 * (11 / 35) - 1) * a +
      (0.9999 ^ 2 * (3 / 70) + 0.9999 * (3 / 10)) = 0 := by
    linear_combination -ea - 0.9999 * (2 / 5 * a + 3 / 10) * eb
  have hal : 0.978020716 < a := by
    by_contra h
    rw [not_lt] at h
    have := mul_nonneg (sub_nonneg.2 h) (show (0 : ℝ) ≤ 1 - 0.9999 ^ 2 * (11 / 35) -
      0.9999 ^ 2 * (12 / 35) * (0.978020716 + a) by norm_num; linarith)
    norm_num at e this
    nlinarith
  have hau : a < 0.978020717 := by
    by_contra h
    rw [not_lt] at h
    have := mul_nonneg (sub_nonneg.2 h) (show (0 : ℝ) ≤ 1 - 0.9999 ^ 2 * (11 / 35) -
      0.9999 ^ 2 * (12 / 35) * (0.978020717 + a) by norm_num; linarith)
    norm_num at e this
    nlinarith
  have hb0 : 0 < b := by rw [eb]; positivity
  -- the tilted rows
  have t1 : T 0 pAB = 0.9999 * (2 / 5) * b := by
    rw [hT, sizeTiltRows_apply, z1, q1]
    change _ * (a * b) / a = _
    field_simp
  have t2 : T 0 pB = 0.9999 * (3 / 10) * b / a := by
    rw [hT, sizeTiltRows_apply, z2, q2]
    ring
  have t3 : T 0 pa = 0.9999 * (3 / 10) / a := by
    rw [hT, sizeTiltRows_apply, z3, q3]
    ring
  have t4 : T 1 qA = 0.9999 * (6 / 7) * a / b := by
    rw [hT, sizeTiltRows_apply, z4, q4]
    ring
  have t5 : T 1 qb = 0.9999 * (1 / 7) / b := by
    rw [hT, sizeTiltRows_apply, z5, q5]
    ring
  have hbl : 0.98106249 < b := by rw [eb]; linarith
  have hbu : b < 0.98106250 := by rw [eb]; linarith
  have r1l : 0.39238575 < T 0 pAB := by rw [t1]; linarith
  have r1u : T 0 pAB < 0.39238576 := by rw [t1]; linarith
  have r2l : 0.30090294 < T 0 pB := by rw [t2, lt_div_iff₀ ha0]; linarith
  have r2u : T 0 pB < 0.30090296 := by rw [t2, div_lt_iff₀ ha0]; linarith
  have r3l : 0.30671129 < T 0 pa := by rw [t3, lt_div_iff₀ ha0]; linarith
  have r3u : T 0 pa < 0.30671130 := by rw [t3, div_lt_iff₀ ha0]; linarith
  have s1l : 0.85439983 < T 1 qA := by rw [t4, lt_div_iff₀ hb0]; linarith
  have s1u : T 1 qA < 0.85439985 := by rw [t4, div_lt_iff₀ hb0]; linarith
  have s2l : 0.14560015 < T 1 qb := by rw [t5, lt_div_iff₀ hb0]; linarith
  have s2u : T 1 qb < 0.14560017 := by rw [t5, div_lt_iff₀ hb0]; linarith
  have hk : (T 0 pAB + T 0 pB) * T 1 qA = 0.9999 ^ 2 * (12 / 35 * a + 9 / 35) := by
    rw [t1, t2, t4]
    field_simp
    ring
  refine ⟨hprop', hsub', ⟨⟨r1l, r1u⟩, ⟨r2l, r2u⟩, ⟨r3l, r3u⟩, ⟨s1l, s1u⟩, s2l, s2u⟩, ?_, ?_⟩
  · rw [hk]
    constructor <;> linarith
  · rw [hk, t1, eb]
    constructor <;> linarith

open WallTwoTablesWitness in
/-- The spectral radius of the size tilt at `x = 0.9999` of the table of `critical_pair_sizeBiased`
is `0.9904` within `10⁻⁴`. -/
theorem abs_critical_pair_tilt_radius_sub_lt {T : skeleton.ProdFun}
    (hT : T = skeleton.sizeTiltRows (fun R p => if R = 0 then (if p.val = 0 then 2 / 5 else 3 / 10)
        else (if p.val = 0 then 6 / 7 else 1 / 7)) 0.9999) :
    |Matrix.realRadius (skeleton.meanMatrix T) - 0.9904| < 1 / 10000 := by
  obtain ⟨hprop', hsub', ⟨⟨r1l, r1u⟩, ⟨r2l, r2u⟩, ⟨r3l, r3u⟩, ⟨s1l, s1u⟩, s2l, s2u⟩, ⟨hkl, hku⟩,
      hdl, hdu⟩ :=
    critical_pair_tilt_bounds hT
  set r1 := T 0 pAB with hr1
  set r2 := T 0 pB with hr2
  set r3 := T 0 pa with hr3
  set s1 := T 1 qA with hs1
  set s2 := T 1 qb with hs2
  set k := (r1 + r2) * s1 with hkdef
  have hk0 : 0 < k := by linarith
  set ρ := (r1 + Real.sqrt (r1 ^ 2 + 4 * k)) / 2 with hρdef
  have hD : 0 ≤ r1 ^ 2 + 4 * k := by positivity
  have hsq := Real.sq_sqrt hD
  have hs := Real.sqrt_nonneg (r1 ^ 2 + 4 * k)
  have hρ0 : 0 < ρ := by
    rw [hρdef]
    have : 0 < r1 := by linarith
    positivity
  have hq : ρ ^ 2 = r1 * ρ + k := by
    rw [hρdef]
    linear_combination hsq / 4
  have hrad : (skeleton.meanMatrix T).realRadius = ρ := by
    refine Matrix.realRadius_eq_of_mulVec_eq (skeleton.meanMatrix_nonneg hprop'.1)
      (v := ![ρ, s1]) (fun i => ?_) hρ0.le fun i => ?_
    · rcases rule_cases i with rfl | rfl
      · exact hρ0
      · exact (by norm_num : (0 : ℝ) < 0.85439983).trans s1l
    · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rcases rule_cases i with rfl | rfl
      · rw [meanMatrix_zero_zero, meanMatrix_zero_one]
        change r1 * ρ + (r1 + r2) * s1 = ρ * ρ
        linear_combination -hq
      · rw [meanMatrix_one_zero, meanMatrix_one_one]
        change s1 * ρ + 0 * s1 = ρ * s1
        ring
  rw [hrad, abs_lt]
  constructor
  · by_contra h
    nlinarith
  · by_contra h
    nlinarith

/-- `c·u·w/g` is within `10⁻⁴` of `v` when `u`, `w` and `g` lie in intervals whose extreme quotients
do. Here `c > 0`, `v > 10⁻⁴` and the lower ends of the three intervals are positive. -/
theorem abs_mul_div_sub_lt {c u w g v u₁ u₂ w₁ w₂ g₁ g₂ : ℝ} (hc : 0 < c) (hu : 0 < u₁)
    (hw : 0 < w₁) (hg : 0 < g₁) (h1 : u₁ < u) (h2 : u < u₂) (h3 : w₁ ≤ w) (h4 : w ≤ w₂)
    (h5 : g₁ < g) (h6 : g < g₂) (hv : 1 / 10000 < v)
    (h7 : (v - 1 / 10000) * g₂ < c * (u₁ * w₁)) (h8 : c * (u₂ * w₂) < (v + 1 / 10000) * g₁) :
    |c * u * w / g - v| < 1 / 10000 := by
  have hg' : 0 < g := hg.trans h5
  have hu' : 0 < u := hu.trans h1
  have hw' : 0 < w := hw.trans_le h3
  have hu₂ : 0 < u₂ := hu'.trans h2
  have k1 : c * (u₁ * w₁) ≤ c * (u * w) := by gcongr
  have k2 : c * (u * w) ≤ c * (u₂ * w₂) := by gcongr
  have k3 : (v - 1 / 10000) * g ≤ (v - 1 / 10000) * g₂ :=
    mul_le_mul_of_nonneg_left h6.le (by linarith)
  have k4 : (v + 1 / 10000) * g₁ ≤ (v + 1 / 10000) * g :=
    mul_le_mul_of_nonneg_left h5.le (by linarith)
  rw [mul_assoc, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ hg',
    div_lt_iff₀ hg']
  constructor <;> linarith

open WallTwoTablesWitness in
/-- The share vector read off the size tilt at `x = 0.9999` of the table of
`critical_pair_sizeBiased`, at the unit charge, is `A (2.2041, 0.7876, 0.0083)`,
`B (1.9970, 0.0030)`, each entry within `10⁻⁴`. -/
theorem abs_critical_pair_tilt_chartInv_sub_lt {T : skeleton.ProdFun}
    (hT : T = skeleton.sizeTiltRows (fun R p => if R = 0 then (if p.val = 0 then 2 / 5 else 3 / 10)
        else (if p.val = 0 then 6 / 7 else 1 / 7)) 0.9999) (R : Fin 2) (p : skeleton.Production R) :
    |skeleton.chartInv skeleton.unitCharge T R p -
        (if R = 0 then (if p.val = 0 then 2.2041 else if p.val = 1 then 0.7876 else 0.0083)
          else (if p.val = 0 then 1.9970 else 0.0030))| < 1 / 10000 := by
  obtain ⟨hprop', hsub', ⟨⟨r1l, r1u⟩, ⟨r2l, r2u⟩, ⟨r3l, r3u⟩, ⟨s1l, s1u⟩, s2l, s2u⟩, ⟨hkl, hku⟩,
      hdl, hdu⟩ :=
    critical_pair_tilt_bounds hT
  set r1 := T 0 pAB with hr1
  set r2 := T 0 pB with hr2
  set r3 := T 0 pa with hr3
  set s1 := T 1 qA with hs1
  set s2 := T 1 qb with hs2
  have hrow0 : r1 + r2 + r3 = 1 := (sum_production_zero _).symm.trans (hprop'.2 0)
  have hrow1 : s1 + s2 = 1 := (sum_production_one _).symm.trans (hprop'.2 1)
  have haff := ChargedChartBijection.expectedCharge_eq_affine hsub' skeleton.unitCharge
  set g0 := skeleton.expectedCharge skeleton.unitCharge T 0 with hg0
  set g1 := skeleton.expectedCharge skeleton.unitCharge T 1 with hg1
  have e0 : g0 = 1 + r1 * g0 + (r1 + r2) * g1 := by
    have h := congrFun haff 0
    rw [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, meanMatrix_zero_zero,
      meanMatrix_zero_one, Skeleton.chargePerNode, sum_production_zero] at h
    simp only [unitCharge, mul_one] at h
    linarith
  have e1 : g1 = 1 + s1 * g0 := by
    have h := congrFun haff 1
    rw [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, meanMatrix_one_zero,
      meanMatrix_one_one, Skeleton.chargePerNode, sum_production_one] at h
    simp only [unitCharge, mul_one] at h
    linarith
  have hg0eq : g0 * (1 - r1 - (r1 + r2) * s1) = 1 + r1 + r2 := by
    rw [e1] at e0
    linear_combination e0
  have hg0' : g0 = (1 + r1 + r2) / (1 - r1 - (r1 + r2) * s1) :=
    eq_div_of_mul_eq (by linarith) hg0eq
  have g0l : 110.9008 < g0 := by
    rw [hg0', lt_div_iff₀ (by linarith)]
    linarith
  have g0u : g0 < 110.9010 := by
    rw [hg0', div_lt_iff₀ (by linarith)]
    linarith
  have g1l : 95.7536 < g1 := by
    rw [e1]
    have := mul_lt_mul'' s1l g0l (by norm_num) (by norm_num)
    norm_num at this ⊢
    linarith
  have g1u : g1 < 95.7540 := by
    rw [e1]
    have := mul_lt_mul'' s1u g0u (by linarith) (by linarith)
    norm_num at this ⊢
    linarith
  have hx : ∀ {R : Fin 2} (p : skeleton.Production R),
      skeleton.prodChargeAtExpected skeleton.unitCharge T R p =
        1 + ∑ S, (skeleton.mult R p S : ℝ) * skeleton.expectedCharge skeleton.unitCharge T S :=
    fun {R} p => by rw [prodChargeAtExpected_apply]; rfl
  obtain ⟨c1, c2, c3, c4, c5⟩ :=
    sum_mult_mul (M := ℝ) (skeleton.expectedCharge skeleton.unitCharge T)
  rw [← hg0, ← hg1] at c1
  rw [← hg1] at c2
  rw [← hg0] at c4
  rw [chartInv_apply, hx]
  rcases rule_cases R with rfl | rfl
  · rw [show (skeleton.n 0 : ℝ) = 3 by norm_num [show skeleton.n 0 = 3 from rfl], ← hg0]
    rcases production_zero_cases p with rfl | rfl | rfl
    · rw [c1, ← hr1]
      exact abs_mul_div_sub_lt (v := 2.2041) (w₁ := 207.6544) (w₂ := 207.6550) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) r1l r1u (by linarith) (by linarith) g0l g0u
        (by norm_num) (by norm_num) (by norm_num)
    · rw [c2, ← hr2]
      exact abs_mul_div_sub_lt (v := 0.7876) (w₁ := 96.7536) (w₂ := 96.7540) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) r2l r2u (by linarith) (by linarith) g0l g0u
        (by norm_num) (by norm_num) (by norm_num)
    · rw [c3, ← hr3]
      exact abs_mul_div_sub_lt (v := 0.0083) (w₁ := 1) (w₂ := 1) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) r3l r3u (by linarith) (by linarith) g0l g0u
        (by norm_num) (by norm_num) (by norm_num)
  · rw [show (skeleton.n 1 : ℝ) = 2 by norm_num [show skeleton.n 1 = 2 from rfl], ← hg1]
    rcases production_one_cases p with rfl | rfl
    · rw [c4, ← hs1]
      exact abs_mul_div_sub_lt (v := 1.9970) (w₁ := 111.9008) (w₂ := 111.9010) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) s1l s1u (by linarith) (by linarith) g1l g1u
        (by norm_num) (by norm_num) (by norm_num)
    · rw [c5, ← hs2]
      exact abs_mul_div_sub_lt (v := 0.0030) (w₁ := 1) (w₂ := 1) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) s2l s2u (by linarith) (by linarith) g1l g1u
        (by norm_num) (by norm_num) (by norm_num)

open WallTwoTablesWitness in
/-- **The two-rule critical table just below its radius.** For the table of
`critical_pair_sizeBiased` and its size tilt at `x = 0.9999`: the spectral radius of the tilted
rows is `0.9904`, and at the unit charge the share vector read off them is
`A (2.2041, 0.7876, 0.0083)`, `B (1.9970, 0.0030)`, each entry within `10⁻⁴`. -/
theorem critical_pair_sizeTilt_near_one :
    |Matrix.realRadius (skeleton.meanMatrix (skeleton.sizeTiltRows
        (fun R p => if R = 0 then (if p.val = 0 then 2 / 5 else 3 / 10)
        else (if p.val = 0 then 6 / 7 else 1 / 7)) 0.9999)) - 0.9904| < 1 / 10000 ∧
    ∀ R (p : skeleton.Production R),
      |skeleton.chartInv skeleton.unitCharge (skeleton.sizeTiltRows
          (fun R p => if R = 0 then (if p.val = 0 then 2 / 5 else 3 / 10)
        else (if p.val = 0 then 6 / 7 else 1 / 7)) 0.9999) R p -
        (if R = 0 then (if p.val = 0 then 2.2041 else if p.val = 1 then 0.7876 else 0.0083)
          else (if p.val = 0 then 1.9970 else 0.0030))| < 1 / 10000 :=
  ⟨abs_critical_pair_tilt_radius_sub_lt rfl, abs_critical_pair_tilt_chartInv_sub_lt rfl⟩

open ChainTruncationWitness in
/-- **The size transform of the chain `S → a⟨S⟩ | b` at `(1/2, 1/2)`** as a series: at `x ≥ 0`,
`Z^x_S = Σ_{k ≥ 0} (x/2)^{k+1}`, one derivation of each size. -/
theorem chain_sizeTransform_half (x : ℝ) (hx : 0 ≤ x) :
    BranchingGap.sizeTransform skeleton (fun _ p => if p.val = 0 then (1 / 2 : ℝ) else 1 - 1 / 2)
      x 0 = ∑' k : ℕ, ENNReal.ofReal ((x / 2) ^ (k + 1)) := by
  rw [BranchingGap.sizeTransform, ← Equiv.tsum_eq (Equiv.ofBijective _ bijective_chainDeriv)]
  refine tsum_congr fun k => ?_
  rw [Equiv.ofBijective_apply, nodeCount_chainDeriv, prob_chainDeriv,
    ← ENNReal.ofReal_pow hx, ← ENNReal.ofReal_mul (pow_nonneg hx _)]
  congr 1
  simp only [Fin.val_zero, if_true, Fin.val_one, one_ne_zero, if_false]
  rw [div_pow, div_pow, one_pow, pow_succ, pow_succ]
  ring

open ChainTruncationWitness in
/-- **An exitless wall point on the chain.** On `S → a⟨S⟩ | b` at `P = (1/2, 1/2)`: the radius of
convergence of the size transform is `2`; for `0 < x < 2` the transform is `(x/2)/(1 − x/2)`, the
size tilt is the table of stay `x/2`, and its share vector at the unit charge is
`(x(2 − x/2), 2(1 − x/2)²)`; as `x ↑ 2` the tilts tend to the table of stay `1` and the share
vectors to `(2, 0)`. -/
theorem chain_exitless_wall :
    skeleton.sizeWall (fun _ p => if p.val = 0 then (1 / 2 : ℝ) else 1 - 1 / 2) 0 = 2 ∧
    (∀ x ∈ Set.Ioo (0 : ℝ) 2,
      BranchingGap.sizeTransform skeleton
          (fun _ p => if p.val = 0 then (1 / 2 : ℝ) else 1 - 1 / 2) x 0 =
        ENNReal.ofReal ((x / 2) / (1 - x / 2)) ∧
      skeleton.sizeTiltRows (fun _ p => if p.val = 0 then (1 / 2 : ℝ) else 1 - 1 / 2) x =
        (fun _ p => if p.val = 0 then x / 2 else 1 - x / 2) ∧
      skeleton.chartInv skeleton.unitCharge
          (fun _ p => if p.val = 0 then x / 2 else 1 - x / 2) =
        fun _ p => if p.val = 0 then x * (2 - x / 2) else 2 * (1 - x / 2) ^ 2) ∧
    Tendsto (fun x =>
        skeleton.sizeTiltRows (fun _ p => if p.val = 0 then (1 / 2 : ℝ) else 1 - 1 / 2) x)
      (𝓝[<] 2) (𝓝 (fun _ p => if p.val = 0 then (1 : ℝ) else 1 - 1)) ∧
    Tendsto (fun x => skeleton.chartInv skeleton.unitCharge
        (skeleton.sizeTiltRows (fun _ p => if p.val = 0 then (1 / 2 : ℝ) else 1 - 1 / 2) x))
      (𝓝[<] 2) (𝓝 (fun _ p => if p.val = 0 then 2 else 0)) := by
  set P : skeleton.ProdFun := fun _ p => if p.val = 0 then (1 / 2 : ℝ) else 1 - 1 / 2 with hPdef
  -- the transform below and above the wall
  have hZlt : ∀ x : ℝ, 0 ≤ x → x < 2 →
      BranchingGap.sizeTransform skeleton P x 0 = ENNReal.ofReal ((x / 2) / (1 - x / 2)) := by
    intro x h0 h2
    have hr0 : 0 ≤ x / 2 := by positivity
    have hr1 : x / 2 < 1 := by linarith
    rw [chain_sizeTransform_half x h0, ← ENNReal.ofReal_tsum_of_nonneg
      (fun k => pow_nonneg hr0 _) ((summable_geometric_of_lt_one hr0 hr1).mul_left (x / 2) |>.congr
        fun k => by ring)]
    congr 1
    rw [show (fun k : ℕ => (x / 2) ^ (k + 1)) = fun k => x / 2 * (x / 2) ^ k from
      funext fun k => by ring, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
    ring
  have hZge : ∀ x : ℝ, 2 ≤ x → BranchingGap.sizeTransform skeleton P x 0 = ⊤ := by
    intro x h2
    rw [chain_sizeTransform_half x (by linarith)]
    refine top_le_iff.1 ((ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm.le.trans
      (ENNReal.tsum_le_tsum fun k => ?_))
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_pow₀ (by linarith))
  -- the wall
  have hwall : skeleton.sizeWall P 0 = 2 := by
    refine le_antisymm (iSup₂_le fun x hx => iSup_le fun hZ => ?_) ?_
    · have : x < 2 := by
        by_contra h
        exact hZ (hZge x (not_lt.1 h))
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
      exact ENNReal.ofReal_le_ofReal this.le
    · by_contra hlt
      push Not at hlt
      have hW : skeleton.sizeWall P 0 ≠ ⊤ := ne_top_of_lt hlt
      set w := (skeleton.sizeWall P 0).toReal with hw
      have hw2 : w < 2 := by
        have := (ENNReal.toReal_lt_toReal hW (by norm_num)).2 hlt
        simpa using this
      have hw0 : 0 ≤ w := ENNReal.toReal_nonneg
      have hx0 : 0 < (w + 2) / 2 := by linarith
      have hle := ofReal_le_sizeWall (G := skeleton) (Q := P) (s := 0) hx0
        (by rw [hZlt _ hx0.le (by linarith)]; exact ENNReal.ofReal_ne_top)
      have := (ENNReal.ofReal_le_iff_le_toReal hW).1 hle
      linarith
  -- the tilt and its shares
  have htilt : ∀ x ∈ Set.Ioo (0 : ℝ) 2,
      skeleton.sizeTiltRows P x = (fun _ p => if p.val = 0 then x / 2 else 1 - x / 2) := by
    intro x hx
    have hZ := hZlt x hx.1.le hx.2
    have hpos : 0 < (x / 2) / (1 - x / 2) := div_pos (by linarith [hx.1]) (by linarith [hx.2])
    funext R p
    rw [sizeTiltRows_apply, Fin.prod_univ_one, Subsingleton.elim R 0, hZ,
      ENNReal.toReal_ofReal hpos.le]
    have hne : 1 - x / 2 ≠ 0 := by linarith [hx.2]
    have hx' : x ≠ 0 := hx.1.ne'
    fin_cases p
    · simp [hPdef]
      field_simp
      exact div_self (by linarith [hx.2])
    · simp [hPdef]
      field_simp
      ring
  have hshares : ∀ x ∈ Set.Ioo (0 : ℝ) 2, skeleton.chartInv skeleton.unitCharge
      (fun _ p => if p.val = 0 then x / 2 else 1 - x / 2) =
      fun _ p => if p.val = 0 then x * (2 - x / 2) else 2 * (1 - x / 2) ^ 2 := by
    intro x hx
    rw [ThreeSegmentsWitness.chartInv_stayRows (by linarith [hx.1]) (by linarith [hx.2])]
    funext R p
    split_ifs <;> ring
  refine ⟨hwall, fun x hx => ⟨hZlt x hx.1.le hx.2, htilt x hx, hshares x hx⟩, ?_, ?_⟩
  · have hc : Continuous fun x : ℝ =>
        (fun (_ : Fin 1) (p : Fin 2) => if p.val = 0 then x / 2 else 1 - x / 2) :=
      continuous_pi fun _ => continuous_pi fun p => by
        split_ifs
        · exact continuous_id.div_const 2
        · exact continuous_const.sub (continuous_id.div_const 2)
    have h := (hc.tendsto 2).mono_left (nhdsWithin_le_nhds (s := Set.Iio 2))
    have h2 : (fun (_ : Fin 1) (p : Fin 2) => if p.val = 0 then (2 : ℝ) / 2 else 1 - 2 / 2) =
        (fun _ p => if p.val = 0 then (1 : ℝ) else 1 - 1) := by norm_num
    rw [h2] at h
    refine h.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 2 by norm_num)] with x hx
    exact (htilt x hx).symm
  · have hc : Continuous fun x : ℝ =>
        (fun (_ : Fin 1) (p : Fin 2) => if p.val = 0 then x * (2 - x / 2)
          else 2 * (1 - x / 2) ^ 2) :=
      continuous_pi fun _ => continuous_pi fun p => by
        split_ifs
        · exact continuous_id.mul (continuous_const.sub (continuous_id.div_const 2))
        · exact continuous_const.mul ((continuous_const.sub (continuous_id.div_const 2)).pow 2)
    have h := (hc.tendsto 2).mono_left (nhdsWithin_le_nhds (s := Set.Iio 2))
    have h2 : (fun (_ : Fin 1) (p : Fin 2) => if p.val = 0 then (2 : ℝ) * (2 - 2 / 2)
        else 2 * (1 - 2 / 2) ^ 2) = (fun _ p => if p.val = 0 then 2 else 0) := by norm_num
    rw [h2] at h
    refine h.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 2 by norm_num)] with x hx
    rw [htilt x hx, hshares x hx]

end CriticalTiltWallWitness

end PricedGrammars
