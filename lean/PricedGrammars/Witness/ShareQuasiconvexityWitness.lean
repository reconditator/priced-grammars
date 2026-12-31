/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.ShareMixingWitness
public import PricedGrammars.Witness.WallTwoTablesWitness
import PricedGrammars.ChargedOperator.ChargedLfp

/-!
# Neither the solved charge nor the spectral radius is quasi-convex in shares

Two witness grammars at the unit charge, one for each quantity.

* On `A → ⟨A⟩⟨B⟩ | ⟨B⟩ | a`, `B → ⟨A⟩ | b` (`WallTwoTablesWitness.skeleton`), with share vectors
  `A (0.2, 2.7, 0.1), B (0.1, 1.9)` and `A (1.8, 0.1, 1.1), B (1.9, 0.1)`, the solved charge from
  `A` (the expected size) at the share midpoint is above its values at both ends. So a bound on the
  expected size is not a convex set of share vectors.
* On `R₀ → ⟨R₁,R₁⟩ | ⟨⟩`, `R₁ → ⟨R₀,R₀⟩ | ⟨⟩` (`ShareMixingWitness.graph`), the spectral radius of
  the pricing output is `√0.72` at both ends of a share segment and `(15 − √42)/10` at its midpoint,
  which is larger.

## Main results

* `ShareQuasiconvexityWitness.chargedPhiAtShares_zero`,
  `ShareQuasiconvexityWitness.chargedPhiAtShares_one` — the charged operator at the unit charge
  on the first grammar, written out at each rule.
* `ShareQuasiconvexityWitness.chargedLfp_not_quasiconvex` — the two share vectors of the first
  grammar, with the solved charge from `A` at their midpoint strictly above both ends.
* `ShareQuasiconvexityWitness.radius_not_quasiconvex` — the spectral radii `√0.72`, `√0.72` and
  `(15 − √42)/10` on the second grammar, with `√0.72 < (15 − √42)/10`.

## Modeling decisions

* The solved charge of a share vector is the from-zero solve `chargedLfp`, read at
  `A = 0`; the spectral radius is `Matrix.realRadius` of the mean matrix of the chart.
* The exact values of the solved charge are not computed
  (`ShareQuasiconvexityWitness.abs_chargedLfp_sub_lt` brackets each of the three within `10⁻⁴`): the
  ends are bounded above by explicit supersolutions (`2.04`, `2.1`) and the midpoint below by an
  explicit subsolution (`2.19`).
* The share vectors are written as literal tables.

## Scope

* Witnesses only: two hand-built grammars at the unit charge. One rule is the boundary: on an
  admissible grammar with one rule the solved charge along a share segment stays between its end
  values (`Skeleton.cutIf_chargedLfp_segment_mem_of_unique`).

## Tags

witness, quasi-convexity, share segment, expected size, spectral radius
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace ShareQuasiconvexityWitness

open Skeleton WallTwoTablesWitness

/-- The charged operator at the unit charge on `WallTwoTablesWitness.skeleton`, at `A`:
`Φ(x)(A) = 3 / (m(⟨A⟩⟨B⟩)/(1 + x_A + x_B) + m(⟨B⟩)/(1 + x_B) + m(a))`. -/
theorem chargedPhiAtShares_zero (m : skeleton.ProdFun) (x : Fin 2 → ℝ) :
    skeleton.chargedPhiAtShares skeleton.unitCharge m x 0 =
      3 / (m 0 pAB / (1 + x 0 + x 1) + m 0 pB / (1 + x 1) + m 0 pa) := by
  obtain ⟨h1, h2, h3, -, -⟩ := sum_mult_mul (M := ℝ) x
  have hn : skeleton.n 0 = 3 := rfl
  rw [chargedPhiAtShares, hn, sum_production_zero]
  simp only [prodCharge, unitCharge, h1, h2, h3]
  push_cast
  ring_nf

/-- The charged operator at the unit charge on `WallTwoTablesWitness.skeleton`, at `B`:
`Φ(x)(B) = 2 / (m(⟨A⟩)/(1 + x_A) + m(b))`. -/
theorem chargedPhiAtShares_one (m : skeleton.ProdFun) (x : Fin 2 → ℝ) :
    skeleton.chargedPhiAtShares skeleton.unitCharge m x 1 =
      2 / (m 1 qA / (1 + x 0) + m 1 qb) := by
  obtain ⟨-, -, -, h4, h5⟩ := sum_mult_mul (M := ℝ) x
  have hn : skeleton.n 1 = 2 := rfl
  rw [chargedPhiAtShares, hn, sum_production_one]
  simp only [prodCharge, unitCharge, h4, h5]
  push_cast
  ring_nf

/-- **The solved charge is not quasi-convex in shares.** On `A → ⟨A⟩⟨B⟩ | ⟨B⟩ | a`,
`B → ⟨A⟩ | b` at the unit charge, with the share vectors `A (0.2, 2.7, 0.1), B (0.1, 1.9)` and
`A (1.8, 0.1, 1.1), B (1.9, 0.1)`, the solved charge `Γ̄(A)` at the share midpoint is above its
values at both ends (it is at most `2.04` and `2.1` at the ends and at least `2.19` at the
midpoint, by a supersolution at each end and a subsolution at the midpoint). -/
theorem chargedLfp_not_quasiconvex :
    skeleton.IsShareVector (fun R p =>
      if R = 0 then (if p.val = 0 then 0.2 else if p.val = 1 then 2.7 else 0.1)
      else (if p.val = 0 then 0.1 else 1.9)) ∧
    skeleton.IsShareVector (fun R p =>
      if R = 0 then (if p.val = 0 then 1.8 else if p.val = 1 then 0.1 else 1.1)
      else (if p.val = 0 then 1.9 else 0.1)) ∧
    skeleton.chargedLfp skeleton.unitCharge (fun R p =>
        if R = 0 then (if p.val = 0 then 0.2 else if p.val = 1 then 2.7 else 0.1)
        else (if p.val = 0 then 0.1 else 1.9)) 0 <
      skeleton.chargedLfp skeleton.unitCharge (fun R p =>
        ((if R = 0 then (if p.val = 0 then 0.2 else if p.val = 1 then 2.7 else 0.1)
          else (if p.val = 0 then 0.1 else 1.9)) +
        (if R = 0 then (if p.val = 0 then 1.8 else if p.val = 1 then 0.1 else 1.1)
          else (if p.val = 0 then 1.9 else 0.1))) / 2) 0 ∧
    skeleton.chargedLfp skeleton.unitCharge (fun R p =>
        if R = 0 then (if p.val = 0 then 1.8 else if p.val = 1 then 0.1 else 1.1)
        else (if p.val = 0 then 1.9 else 0.1)) 0 <
      skeleton.chargedLfp skeleton.unitCharge (fun R p =>
        ((if R = 0 then (if p.val = 0 then 0.2 else if p.val = 1 then 2.7 else 0.1)
          else (if p.val = 0 then 0.1 else 1.9)) +
        (if R = 0 then (if p.val = 0 then 1.8 else if p.val = 1 then 0.1 else 1.1)
          else (if p.val = 0 then 1.9 else 0.1))) / 2) 0 := by
  set m₁ : skeleton.ProdFun := fun R p =>
    if R = 0 then (if p.val = 0 then 0.2 else if p.val = 1 then 2.7 else 0.1)
    else (if p.val = 0 then 0.1 else 1.9) with hm₁
  set m₂ : skeleton.ProdFun := fun R p =>
    if R = 0 then (if p.val = 0 then 1.8 else if p.val = 1 then 0.1 else 1.1)
    else (if p.val = 0 then 1.9 else 0.1) with hm₂
  set mid : skeleton.ProdFun := fun R p => (m₁ R p + m₂ R p) / 2 with hmid
  have hγ : skeleton.IsPositiveCharge skeleton.unitCharge := fun _ _ => one_pos
  have key : ∀ (c : Prop) [Decidable c] (a b : ℝ), 0 < a → 0 < b → 0 < if c then a else b :=
    fun c _ a b ha hb => by split_ifs <;> assumption
  have hpos : ∀ (m : skeleton.ProdFun), (∀ R (p : skeleton.Production R), 0 < m R p) →
      (m 0 pAB + m 0 pB + m 0 pa = 3) → (m 1 qA + m 1 qb = 2) → skeleton.IsShareVector m :=
    fun m hm h0 h1 => ⟨hm, fun R => by
      fin_cases R
      · exact (sum_production_zero _).trans h0
      · exact (sum_production_one _).trans h1⟩
  have hS1 : skeleton.IsShareVector m₁ :=
    hpos _ (fun R p => by repeat (first | positivity | apply key)) (by norm_num [m₁, pAB, pB, pa])
      (by norm_num [m₁, qA, qb])
  have hS2 : skeleton.IsShareVector m₂ :=
    hpos _ (fun R p => by repeat (first | positivity | apply key)) (by norm_num [m₂, pAB, pB, pa])
      (by norm_num [m₂, qA, qb])
  have hSm : skeleton.IsShareVector mid :=
    hpos _ (fun R p => by simp only [mid, m₁, m₂]; repeat (first | positivity | apply key))
      (by norm_num [mid, m₁, m₂, pAB, pB, pa]) (by norm_num [mid, m₁, m₂, qA, qb])
  have hsup1 : skeleton.IsSupersolution skeleton.unitCharge m₁ ![2.04, 1.04] := by
    refine ⟨Fin.forall_fin_two.2 ⟨by norm_num, by norm_num⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · rw [chargedPhiAtShares_zero]
      norm_num [m₁, pAB, pB, pa]
    · rw [chargedPhiAtShares_one]
      norm_num [m₁, qA, qb]
  have hsup2 : skeleton.IsSupersolution skeleton.unitCharge m₂ ![2.1, 2.81] := by
    refine ⟨Fin.forall_fin_two.2 ⟨by norm_num, by norm_num⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · rw [chargedPhiAtShares_zero]
      norm_num [m₂, pAB, pB, pa]
    · rw [chargedPhiAtShares_one]
      norm_num [m₂, qA, qb]
  have hsub : skeleton.IsSubsolution skeleton.unitCharge mid ![2.19, 1.52] := by
    refine ⟨Fin.forall_fin_two.2 ⟨by norm_num, by norm_num⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · rw [chargedPhiAtShares_zero]
      norm_num [mid, m₁, m₂, pAB, pB, pa]
    · rw [chargedPhiAtShares_one]
      norm_num [mid, m₁, m₂, qA, qb]
  have h1 := ChargedLfp.chargedLfp_le_of_isSupersolution hγ hS1.1
    hsup1 0
  have h2 := ChargedLfp.chargedLfp_le_of_isSupersolution hγ hS2.1
    hsup2 0
  have h3 := ChargedSolveBracket.le_of_isSubsolution_of_isSupersolution hγ hSm.1 hsub
    (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hSm.1
      productive).isSupersolution 0
  simp only [Matrix.cons_val_zero] at h1 h2 h3
  refine ⟨hS1, hS2, ?_, ?_⟩ <;> linarith

/-- **The three solved charges of the segment.** With the two share vectors of
`chargedLfp_not_quasiconvex`, the solved charge `Γ̄(A)` at the unit charge is `2.0323` at the first,
`2.0957` at the second and `2.1949` at their midpoint, each within `10⁻⁴`: a subsolution and a
supersolution bracket each of them. -/
theorem abs_chargedLfp_sub_lt :
    |skeleton.chargedLfp skeleton.unitCharge (fun R p =>
        if R = 0 then (if p.val = 0 then 0.2 else if p.val = 1 then 2.7 else 0.1)
        else (if p.val = 0 then 0.1 else 1.9)) 0 - 2.0323| < 1 / 10000 ∧
    |skeleton.chargedLfp skeleton.unitCharge (fun R p =>
        if R = 0 then (if p.val = 0 then 1.8 else if p.val = 1 then 0.1 else 1.1)
        else (if p.val = 0 then 1.9 else 0.1)) 0 - 2.0957| < 1 / 10000 ∧
    |skeleton.chargedLfp skeleton.unitCharge (fun R p =>
        ((if R = 0 then (if p.val = 0 then 0.2 else if p.val = 1 then 2.7 else 0.1)
          else (if p.val = 0 then 0.1 else 1.9)) +
        (if R = 0 then (if p.val = 0 then 1.8 else if p.val = 1 then 0.1 else 1.1)
          else (if p.val = 0 then 1.9 else 0.1))) / 2) 0 - 2.1949| < 1 / 10000 := by
  set m₁ : skeleton.ProdFun := fun R p =>
    if R = 0 then (if p.val = 0 then 0.2 else if p.val = 1 then 2.7 else 0.1)
    else (if p.val = 0 then 0.1 else 1.9) with hm₁
  set m₂ : skeleton.ProdFun := fun R p =>
    if R = 0 then (if p.val = 0 then 1.8 else if p.val = 1 then 0.1 else 1.1)
    else (if p.val = 0 then 1.9 else 0.1) with hm₂
  set mid : skeleton.ProdFun := fun R p => (m₁ R p + m₂ R p) / 2 with hmid
  have hγ : skeleton.IsPositiveCharge skeleton.unitCharge := fun _ _ => one_pos
  have key : ∀ (c : Prop) [Decidable c] (a b : ℝ), 0 < a → 0 < b → 0 < if c then a else b :=
    fun c _ a b ha hb => by split_ifs <;> assumption
  have hpos : ∀ (m : skeleton.ProdFun), (∀ R (p : skeleton.Production R), 0 < m R p) →
      (m 0 pAB + m 0 pB + m 0 pa = 3) → (m 1 qA + m 1 qb = 2) → skeleton.IsShareVector m :=
    fun m hm h0 h1 => ⟨hm, fun R => by
      fin_cases R
      · exact (sum_production_zero _).trans h0
      · exact (sum_production_one _).trans h1⟩
  have hS1 : skeleton.IsShareVector m₁ :=
    hpos _ (fun R p => by repeat (first | positivity | apply key)) (by norm_num [m₁, pAB, pB, pa])
      (by norm_num [m₁, qA, qb])
  have hS2 : skeleton.IsShareVector m₂ :=
    hpos _ (fun R p => by repeat (first | positivity | apply key)) (by norm_num [m₂, pAB, pB, pa])
      (by norm_num [m₂, qA, qb])
  have hSm : skeleton.IsShareVector mid :=
    hpos _ (fun R p => by simp only [mid, m₁, m₂]; repeat (first | positivity | apply key))
      (by norm_num [mid, m₁, m₂, pAB, pB, pa]) (by norm_num [mid, m₁, m₂, qA, qb])
  have hbr : ∀ {m : skeleton.ProdFun}, skeleton.IsShareVector m → ∀ {a b c d v : ℝ},
      skeleton.IsSubsolution skeleton.unitCharge m ![a, b] →
      skeleton.IsSupersolution skeleton.unitCharge m ![c, d] →
      v - 1 / 10000 < a → c < v + 1 / 10000 →
      |skeleton.chargedLfp skeleton.unitCharge m 0 - v| < 1 / 10000 := by
    intro m hm a b c d v hsub hsup ha hc
    have h1 := ChargedLfp.chargedLfp_le_of_isSupersolution hγ hm.1 hsup 0
    have h2 := ChargedSolveBracket.le_of_isSubsolution_of_isSupersolution hγ hm.1 hsub
      (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm.1 productive).isSupersolution 0
    simp only [Matrix.cons_val_zero] at h1 h2
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  refine ⟨hbr (a := 2.03226) (b := 1.03466) (c := 2.03231) (d := 1.03469) hS1 ?_ ?_
      (by norm_num) (by norm_num),
    hbr (a := 2.09567) (b := 2.80204) (c := 2.09574) (d := 2.80214) hS2 ?_ ?_
      (by norm_num) (by norm_num),
    hbr (a := 2.19490) (b := 1.52321) (c := 2.19495) (d := 1.52326) hSm ?_ ?_
      (by norm_num) (by norm_num)⟩
  all_goals
    refine ⟨Fin.forall_fin_two.2 ⟨by norm_num, by norm_num⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · rw [chargedPhiAtShares_zero]
      norm_num [mid, m₁, m₂, pAB, pB, pa]
    · rw [chargedPhiAtShares_one]
      norm_num [mid, m₁, m₂, qA, qb]

/-- **The spectral radius is not quasi-convex in shares.** On the two-rule grammar
`R₀ → ⟨R₁,R₁⟩ | ⟨⟩`, `R₁ → ⟨R₀,R₀⟩ | ⟨⟩` at the unit charge, the spectral radius of the
pricing output is `√0.72` at both share vectors `ShareMixingWitness.sharesA`,
`ShareMixingWitness.sharesB` and `(15 − √42)/10` at their share midpoint, which is larger. -/
theorem radius_not_quasiconvex :
    Matrix.realRadius (ShareMixingWitness.graph.meanMatrix (ShareMixingWitness.graph.chart
      ShareMixingWitness.graph.unitCharge ShareMixingWitness.sharesA)) = Real.sqrt 0.72 ∧
    Matrix.realRadius (ShareMixingWitness.graph.meanMatrix (ShareMixingWitness.graph.chart
      ShareMixingWitness.graph.unitCharge ShareMixingWitness.sharesB)) = Real.sqrt 0.72 ∧
    Matrix.realRadius (ShareMixingWitness.graph.meanMatrix (ShareMixingWitness.graph.chart
      ShareMixingWitness.graph.unitCharge (fun R p =>
        (ShareMixingWitness.sharesA R p + ShareMixingWitness.sharesB R p) / 2))) =
      (15 - Real.sqrt 42) / 10 ∧
    Real.sqrt 0.72 < (15 - Real.sqrt 42) / 10 := by
  obtain ⟨h1, h2, -, -, -, -, h7⟩ := ShareMixingWitness.mixing_witness
  have hmid : (fun R p =>
      (ShareMixingWitness.sharesA R p + ShareMixingWitness.sharesB R p) / 2 :
        ShareMixingWitness.graph.ProdFun) =
      fun R p => (1 / 2) * ShareMixingWitness.sharesA R p +
        (1 - 1 / 2) * ShareMixingWitness.sharesB R p := by
    funext R p
    ring
  refine ⟨h1, h2, hmid ▸ h7, ?_⟩
  have ha : Real.sqrt 0.72 < 0.8486 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hb : Real.sqrt 42 < 6.481 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

end ShareQuasiconvexityWitness

end PricedGrammars
