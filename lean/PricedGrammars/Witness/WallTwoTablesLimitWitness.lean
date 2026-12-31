/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.SizeTilt
public import PricedGrammars.Witness.WallTwoTablesWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.DerivationLaw.Census.CriticalSizeWall
import PricedGrammars.Pricing.WallDirectionLimits

/-!
# Witness: two critical tables at one wall point

On the skeleton `A → ⟨A⟩⟨B⟩ | ⟨B⟩ | a`, `B → ⟨A⟩ | b` (`WallTwoTablesWitness.skeleton`), the
closed share vector `A (21/10, 9/10, 0)`, `B (2, 0)` (the wall point) keeps only productions that
reference rules, so its support is not productive. Two different critical tables meet the wall
conditions there: `A (21/50, 9/20, 13/100)`, `B (2/3, 1/3)` with direction `y = (3/5, 2/5)`, and
`A (7/18, 3/8, 17/72)`, `B (4/5, 1/5)` with direction `y = (5/9, 4/9)`. Each satisfies `y ≥ 0`,
`Σ y = 1`, `M_Q y = y`, and `m^cl_p = n_R·Q(p|R)·(Σ_S c_p(S)·y(S))/y(R)` at both rules; the two
tables differ at the exit `a`. Each is reached at every positive charge: along the size tilt
`x ↑ 1` of the table, the share vectors read off the tilt by the chart converge to the wall point
while the pairs (chart at that share vector, direction of its solved charges) converge to the
table and its direction.

## Main definitions

* `WallTwoTablesWitness.wall` — the wall point.
* `WallTwoTablesWitness.table₁`, `WallTwoTablesWitness.table₂` — the two critical tables.

## Main results

* `WallTwoTablesWitness.wall_two_tables_witness` — the wall point is a closed share vector with
  an unproductive support; both tables (with their directions) satisfy the wall conditions; they
  differ at the exit `a`; and at every positive charge the grammar is admissible and the size
  tilts of each table reach the wall point and the pair (table, direction) as `x ↑ 1`.
* `WallTwoTablesWitness.tendsto_sizeTilt_wall` — the convergence statement for any proper,
  strictly positive table on this skeleton whose mean matrix fixes a strictly positive `y` with
  `Σ y = 1` and whose wall share in the direction `y` is the wall point.

## Modeling decisions

* The size tilt is `Skeleton.sizeTiltRows`, read as the law it names; its share vector at the
  charge `γ` is `Skeleton.chartInv γ`, and the pair is read at that share vector through
  `Skeleton.chart` and `Skeleton.chargedLfp` on the full skeleton (the skeleton is one
  component). Nothing here forms or edits a row.
* The direction of the solved charges is written out as `R ↦ Γ(R)/Σ_S Γ(S)`; the vectors `y` are
  written `![3/5, 2/5]` and `![5/9, 4/9]`.

## Scope

* This is a witness on one grammar; it shows that a wall point does not determine the limit
  table, the exit row or the direction, not that any of this is general.
* Convergence is proved along the size tilts of the two tables, as `x ↑ 1`; nothing is said about
  other approaches to the wall point.

## Tags

witness
-/

@[expose] public section

open Filter Topology

open scoped Matrix

namespace PricedGrammars

namespace WallTwoTablesWitness

open Skeleton

/-- The wall point `A (21/10, 9/10, 0)`, `B (2, 0)` of the two-rule witness skeleton. -/
noncomputable def wall : skeleton.ProdFun := fun R p =>
  if R = 0 then (if p.val = 0 then 21 / 10 else if p.val = 1 then 9 / 10 else 0)
  else (if p.val = 0 then 2 else 0)

/-- The first critical table `A (21/50, 9/20, 13/100)`, `B (2/3, 1/3)` of the two-rule witness
skeleton. -/
noncomputable def table₁ : skeleton.ProdFun := fun R p =>
  if R = 0 then (if p.val = 0 then 21 / 50 else if p.val = 1 then 9 / 20 else 13 / 100)
  else (if p.val = 0 then 2 / 3 else 1 / 3)

/-- The second critical table `A (7/18, 3/8, 17/72)`, `B (4/5, 1/5)` of the two-rule witness
skeleton. -/
noncomputable def table₂ : skeleton.ProdFun := fun R p =>
  if R = 0 then (if p.val = 0 then 7 / 18 else if p.val = 1 then 3 / 8 else 17 / 72)
  else (if p.val = 0 then 4 / 5 else 1 / 5)

/-- Every production of `A` in the two-rule witness skeleton is `⟨A⟩⟨B⟩`, `⟨B⟩` or `a`. -/
theorem production_zero_cases (p : skeleton.Production 0) : p = pAB ∨ p = pB ∨ p = pa := by
  obtain ⟨k, hk⟩ := p
  have hk3 : k < 3 := by simpa using hk
  interval_cases k
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- Every production of `B` in the two-rule witness skeleton is `⟨A⟩` or `b`. -/
theorem production_one_cases (p : skeleton.Production 1) : p = qA ∨ p = qb := by
  obtain ⟨k, hk⟩ := p
  have hk2 : k < 2 := by simpa using hk
  interval_cases k
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Every rule of the two-rule witness skeleton is `A` or `B`. -/
theorem rule_cases (R : Fin 2) : R = 0 ∨ R = 1 := by
  fin_cases R
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The entries of the wall point `wall` of the two-rule witness skeleton. -/
theorem wall_values :
    wall 0 pAB = 21 / 10 ∧
    wall 0 pB = 9 / 10 ∧
    wall 0 pa = 0 ∧
    wall 1 qA = 2 ∧
    wall 1 qb = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The entries of `table₁` of the two-rule witness skeleton. -/
theorem table₁_values :
    table₁ 0 pAB = 21 / 50 ∧
    table₁ 0 pB = 9 / 20 ∧
    table₁ 0 pa = 13 / 100 ∧
    table₁ 1 qA = 2 / 3 ∧
    table₁ 1 qb = 1 / 3 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The entries of `table₂` of the two-rule witness skeleton. -/
theorem table₂_values :
    table₂ 0 pAB = 7 / 18 ∧
    table₂ 0 pB = 3 / 8 ∧
    table₂ 0 pa = 17 / 72 ∧
    table₂ 1 qA = 4 / 5 ∧
    table₂ 1 qb = 1 / 5 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **The mean matrix of the two-rule witness skeleton is irreducible** at nonnegative rows with
`Q(⟨A⟩⟨B⟩|A) > 0` and `Q(⟨A⟩|B) > 0`: its square is entrywise positive. -/
theorem isIrreducible_meanMatrix {Q : skeleton.ProdFun} (hQ : ∀ R p, 0 ≤ Q R p)
    (h0 : 0 < Q 0 pAB) (h1 : 0 < Q 1 qA) : (skeleton.meanMatrix Q).IsIrreducible := by
  refine Matrix.IsPrimitive.isIrreducible
    ⟨Skeleton.meanMatrix_nonneg skeleton hQ, 2, two_pos, fun i j => ?_⟩
  have hB : 0 ≤ Q 0 pB := hQ 0 pB
  rw [sq, Matrix.mul_apply, Fin.sum_univ_two]
  rcases rule_cases i with rfl | rfl <;> rcases rule_cases j with rfl | rfl <;>
    simp only [meanMatrix_zero_zero, meanMatrix_zero_one, meanMatrix_one_zero,
      meanMatrix_one_one] <;> nlinarith [mul_pos h0 h1, mul_pos h0 h0, mul_nonneg h1.le hB]

/-- The wall point is a closed share vector of the two-rule witness skeleton. -/
theorem isClosedShare_wall : skeleton.IsClosedShare wall := by
  obtain ⟨w1, w2, w3, w4, w5⟩ := wall_values
  refine ⟨fun R p => ?_, fun R => ?_⟩
  · rcases rule_cases R with rfl | rfl
    · rcases production_zero_cases p with rfl | rfl | rfl <;> norm_num [w1, w2, w3]
    · rcases production_one_cases p with rfl | rfl <;> norm_num [w4, w5]
  · rcases rule_cases R with rfl | rfl
    · rw [sum_production_zero, w1, w2, w3, show skeleton.n 0 = 3 from rfl]
      norm_num
    · rw [sum_production_one, w4, w5, show skeleton.n 1 = 2 from rfl]
      norm_num

/-- The support of the wall point of the two-rule witness skeleton is not productive: it keeps
`⟨A⟩⟨B⟩`, `⟨B⟩` and `⟨A⟩`, each of which references a rule. -/
theorem not_productive_wall : ¬ (skeleton.maskSub isClosedShare_wall.support).Productive := by
  obtain ⟨w1, w2, w3, w4, w5⟩ := wall_values
  intro h
  have key : ∀ R, (skeleton.maskSub isClosedShare_wall.support).IsProductive R → False := by
    intro R hR
    induction hR with
    | @step R p _ ih =>
      obtain ⟨q, hq⟩ := p
      rw [coe_supportOf, mem_supportMask] at hq
      rcases rule_cases R with rfl | rfl
      · refine ih 1 ?_
        change skeleton.mult 0 q 1 ≠ 0
        rcases production_zero_cases q with rfl | rfl | rfl
        · exact one_ne_zero
        · exact one_ne_zero
        · rw [w3] at hq; exact absurd hq (lt_irrefl 0)
      · refine ih 0 ?_
        change skeleton.mult 1 q 0 ≠ 0
        rcases production_one_cases q with rfl | rfl
        · exact one_ne_zero
        · rw [w5] at hq; exact absurd hq (lt_irrefl 0)
  exact key 0 (h 0)

/-- The wall conditions on the two-rule witness skeleton from five numbers: if `M_Q y = y` holds at
both rules and the wall point is the wall share at `⟨A⟩⟨B⟩`, `⟨B⟩` and `⟨A⟩` (it vanishes at the
exits), then `(Q, y)` with `y > 0`, `Σ y = 1` satisfies all wall conditions. -/
theorem wall_conditions_of {Q : skeleton.ProdFun} {y : Fin 2 → ℝ} (hy0 : 0 < y 0)
    (hy1 : 0 < y 1) (hsum : y 0 + y 1 = 1)
    (hM0 : Q 0 pAB * y 0 + (Q 0 pAB + Q 0 pB) * y 1 = y 0) (hM1 : Q 1 qA * y 0 = y 1)
    (hAB : 21 / 10 = 3 * Q 0 pAB * (y 0 + y 1) / y 0) (hB : 9 / 10 = 3 * Q 0 pB * y 1 / y 0)
    (hA : 2 = 2 * Q 1 qA * y 0 / y 1) :
    (∀ R, 0 ≤ y R) ∧ ∑ R, y R = 1 ∧ skeleton.meanMatrix Q *ᵥ y = y ∧
      ∀ R, 0 < y R → ∀ p : skeleton.Production R,
        wall R p = skeleton.n R * Q R p * (∑ S, (skeleton.mult R p S : ℝ) * y S) / y R := by
  obtain ⟨w1, w2, w3, w4, w5⟩ := wall_values
  obtain ⟨s1, s2, s3, s4, s5⟩ := sum_mult_mul (M := ℝ) y
  refine ⟨fun R => ?_, by rw [Fin.sum_univ_two, hsum], ?_, fun R _ p => ?_⟩
  · rcases rule_cases R with rfl | rfl
    · exact hy0.le
    · exact hy1.le
  · funext R
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rcases rule_cases R with rfl | rfl
    · rw [meanMatrix_zero_zero, meanMatrix_zero_one, hM0]
    · rw [meanMatrix_one_zero, meanMatrix_one_one, zero_mul, add_zero, hM1]
  · rcases rule_cases R with rfl | rfl
    · rw [show skeleton.n 0 = 3 from rfl]
      rcases production_zero_cases p with rfl | rfl | rfl
      · rw [w1, s1, hAB]; push_cast; ring
      · rw [w2, s2, hB]; push_cast; ring
      · rw [w3, s3, mul_zero, zero_div]
    · rw [show skeleton.n 1 = 2 from rfl]
      rcases production_one_cases p with rfl | rfl
      · rw [w4, s4, hA]; push_cast; ring
      · rw [w5, s5, mul_zero, zero_div]

/-- A table on the two-rule witness skeleton is proper and strictly positive when its five entries
are positive and each row sums to one. -/
theorem proper_positive_of {Q : skeleton.ProdFun} (h1 : 0 < Q 0 pAB) (h2 : 0 < Q 0 pB)
    (h3 : 0 < Q 0 pa) (h4 : 0 < Q 1 qA) (h5 : 0 < Q 1 qb)
    (hs0 : Q 0 pAB + Q 0 pB + Q 0 pa = 1) (hs1 : Q 1 qA + Q 1 qb = 1) :
    skeleton.IsProperLaw Q ∧ skeleton.IsPositiveLaw Q := by
  have hpos : skeleton.IsPositiveLaw Q := fun R p => by
    rcases rule_cases R with rfl | rfl
    · rcases production_zero_cases p with rfl | rfl | rfl <;> assumption
    · rcases production_one_cases p with rfl | rfl <;> assumption
  refine ⟨⟨fun R p => (hpos R p).le, fun R => ?_⟩, hpos⟩
  rcases rule_cases R with rfl | rfl
  · rw [sum_production_zero, hs0]
  · rw [sum_production_one, hs1]

/-- **The size tilts of a critical table reach the wall point.** Let `Q` be proper and strictly
positive on the two-rule witness skeleton, with `M_Q y = y` for a strictly positive `y` of sum one,
and let the wall point be the wall share of `Q` in the direction `y` at every rule. Then at every
positive charge, as `x ↑ 1`, the share vectors read off the size tilt `sizeTiltRows Q x` converge to
the wall point, and the pairs (chart at that share vector, direction of its solved charges) converge
to `(Q, y)`. -/
theorem tendsto_sizeTilt_wall {Q : skeleton.ProdFun} (hQ : skeleton.IsProperLaw Q)
    (hpos : skeleton.IsPositiveLaw Q) {y : Fin 2 → ℝ} (hy : ∀ R, 0 < y R) (hy1 : ∑ R, y R = 1)
    (hMy : skeleton.meanMatrix Q *ᵥ y = y)
    (hwall : ∀ R (p : skeleton.Production R),
      wall R p = skeleton.n R * Q R p * (∑ S, (skeleton.mult R p S : ℝ) * y S) / y R)
    {γ : skeleton.ProdFun} (hγ : skeleton.IsPositiveCharge γ) :
    Tendsto (fun x => skeleton.chartInv γ (skeleton.sizeTiltRows Q x)) (𝓝[<] 1) (𝓝 wall) ∧
      Tendsto (fun x => (skeleton.chart γ (skeleton.chartInv γ (skeleton.sizeTiltRows Q x)),
          fun R => skeleton.chargedLfp γ (skeleton.chartInv γ (skeleton.sizeTiltRows Q x))
              R / ∑ S, skeleton.chargedLfp γ
                (skeleton.chartInv γ (skeleton.sizeTiltRows Q x)) S))
        (𝓝[<] 1) (𝓝 (Q, y)) := by
  have hρ : (skeleton.meanMatrix Q).realRadius = 1 :=
    Matrix.realRadius_eq_of_mulVec_eq (Skeleton.meanMatrix_nonneg skeleton hQ.1) hy zero_le_one
      (fun i => by rw [hMy, one_mul])
  have hirr := isIrreducible_meanMatrix hQ.1 (hpos 0 pAB) (hpos 1 qA)
  have hP := tendsto_sizeTiltRows_nhdsLT_one productive hQ hpos hρ.le
  have hsafe : ∀ᶠ x in 𝓝[<] (1 : ℝ), skeleton.IsProperLaw (skeleton.sizeTiltRows Q x) ∧
      skeleton.IsPositiveLaw (skeleton.sizeTiltRows Q x) ∧
      skeleton.IsSubcriticalLaw (skeleton.sizeTiltRows Q x) := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
    exact sizeTiltRows_safe_of_realRadius_le_one productive hQ hpos hρ.le hx.1 hx.2
  obtain ⟨h1, h2⟩ := tendsto_chartInv_and_direction productive hγ hpos hirr hy hy1 hMy hP
    hsafe
  refine ⟨?_, h2⟩
  convert h1 using 2
  funext R p
  exact hwall R p

/-- **Two critical tables at one wall point.** On the two-rule witness skeleton
`A → ⟨A⟩⟨B⟩ | ⟨B⟩ | a`, `B → ⟨A⟩ | b`: the wall point `A (21/10, 9/10, 0)`, `B (2, 0)` is a closed
share vector whose support is not productive; the tables `A (21/50, 9/20, 13/100)`, `B (2/3, 1/3)`
with `y = (3/5, 2/5)` and `A (7/18, 3/8, 17/72)`, `B (4/5, 1/5)` with `y = (5/9, 4/9)` both satisfy
the wall conditions (`y ≥ 0`, `Σ y = 1`, `M_Q y = y`, and the wall point is the wall share at both
rules); they differ at the exit `a`; and at every positive charge the grammar is admissible and, as
`x ↑ 1`, the share vectors read off the size tilt of each table converge to the wall point while the
pairs (chart at that share vector, direction of its solved charges) converge to the table and its
direction. -/
theorem wall_two_tables_witness :
    skeleton.IsClosedShare wall ∧
    ¬ (skeleton.maskSub isClosedShare_wall.support).Productive ∧
    ((∀ R, 0 ≤ (![3 / 5, 2 / 5] : Fin 2 → ℝ) R) ∧ ∑ R, (![3 / 5, 2 / 5] : Fin 2 → ℝ) R = 1 ∧
      skeleton.meanMatrix table₁ *ᵥ ![3 / 5, 2 / 5] = ![3 / 5, 2 / 5] ∧
      ∀ R, 0 < (![3 / 5, 2 / 5] : Fin 2 → ℝ) R → ∀ p : skeleton.Production R,
        wall R p = skeleton.n R * table₁ R p *
          (∑ S, (skeleton.mult R p S : ℝ) * (![3 / 5, 2 / 5] : Fin 2 → ℝ) S) /
            (![3 / 5, 2 / 5] : Fin 2 → ℝ) R) ∧
    ((∀ R, 0 ≤ (![5 / 9, 4 / 9] : Fin 2 → ℝ) R) ∧ ∑ R, (![5 / 9, 4 / 9] : Fin 2 → ℝ) R = 1 ∧
      skeleton.meanMatrix table₂ *ᵥ ![5 / 9, 4 / 9] = ![5 / 9, 4 / 9] ∧
      ∀ R, 0 < (![5 / 9, 4 / 9] : Fin 2 → ℝ) R → ∀ p : skeleton.Production R,
        wall R p = skeleton.n R * table₂ R p *
          (∑ S, (skeleton.mult R p S : ℝ) * (![5 / 9, 4 / 9] : Fin 2 → ℝ) S) /
            (![5 / 9, 4 / 9] : Fin 2 → ℝ) R) ∧
    (∀ p : skeleton.Production 0, p.val = 2 → table₁ 0 p ≠ table₂ 0 p) ∧
    ∀ γ : skeleton.ProdFun, skeleton.IsPositiveCharge γ →
      skeleton.IsAdmissibleGrammar 0 γ ∧
      Tendsto (fun x => skeleton.chartInv γ (skeleton.sizeTiltRows table₁ x)) (𝓝[<] 1)
        (𝓝 wall) ∧
      Tendsto (fun x => (skeleton.chart γ (skeleton.chartInv γ (skeleton.sizeTiltRows table₁ x)),
          fun R => skeleton.chargedLfp γ
              (skeleton.chartInv γ (skeleton.sizeTiltRows table₁ x)) R /
            ∑ S, skeleton.chargedLfp γ
              (skeleton.chartInv γ (skeleton.sizeTiltRows table₁ x)) S))
        (𝓝[<] 1) (𝓝 (table₁, ![3 / 5, 2 / 5])) ∧
      Tendsto (fun x => skeleton.chartInv γ (skeleton.sizeTiltRows table₂ x)) (𝓝[<] 1)
        (𝓝 wall) ∧
      Tendsto (fun x => (skeleton.chart γ (skeleton.chartInv γ (skeleton.sizeTiltRows table₂ x)),
          fun R => skeleton.chargedLfp γ
              (skeleton.chartInv γ (skeleton.sizeTiltRows table₂ x)) R /
            ∑ S, skeleton.chargedLfp γ
              (skeleton.chartInv γ (skeleton.sizeTiltRows table₂ x)) S))
        (𝓝[<] 1) (𝓝 (table₂, ![5 / 9, 4 / 9])) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := table₁_values
  obtain ⟨b1, b2, b3, b4, b5⟩ := table₂_values
  have hw1 := wall_conditions_of (Q := table₁) (y := ![3 / 5, 2 / 5]) (by norm_num) (by norm_num)
    (by norm_num) (by simp only [a1, a2]; norm_num) (by simp only [a4]; norm_num)
    (by simp only [a1]; norm_num) (by simp only [a2]; norm_num) (by simp only [a4]; norm_num)
  have hw2 := wall_conditions_of (Q := table₂) (y := ![5 / 9, 4 / 9]) (by norm_num) (by norm_num)
    (by norm_num) (by simp only [b1, b2]; norm_num) (by simp only [b4]; norm_num)
    (by simp only [b1]; norm_num) (by simp only [b2]; norm_num) (by simp only [b4]; norm_num)
  have hQ1 := proper_positive_of (Q := table₁) (by rw [a1]; norm_num) (by rw [a2]; norm_num)
    (by rw [a3]; norm_num) (by rw [a4]; norm_num) (by rw [a5]; norm_num)
    (by rw [a1, a2, a3]; norm_num) (by rw [a4, a5]; norm_num)
  have hQ2 := proper_positive_of (Q := table₂) (by rw [b1]; norm_num) (by rw [b2]; norm_num)
    (by rw [b3]; norm_num) (by rw [b4]; norm_num) (by rw [b5]; norm_num)
    (by rw [b1, b2, b3]; norm_num) (by rw [b4, b5]; norm_num)
  have hy1 : ∀ R, 0 < (![3 / 5, 2 / 5] : Fin 2 → ℝ) R := fun R => by
    rcases rule_cases R with rfl | rfl <;> norm_num
  have hy2 : ∀ R, 0 < (![5 / 9, 4 / 9] : Fin 2 → ℝ) R := fun R => by
    rcases rule_cases R with rfl | rfl <;> norm_num
  refine ⟨isClosedShare_wall, not_productive_wall, hw1, hw2, fun p hp => ?_, fun γ hγ => ?_⟩
  · rcases production_zero_cases p with rfl | rfl | rfl
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · rw [a3, b3]; norm_num
  · obtain ⟨t1, t2⟩ := tendsto_sizeTilt_wall hQ1.1 hQ1.2 hy1 hw1.2.1 hw1.2.2.1
      (fun R p => hw1.2.2.2 R (hy1 R) p) hγ
    obtain ⟨u1, u2⟩ := tendsto_sizeTilt_wall hQ2.1 hQ2.2 hy2 hw2.2.1 hw2.2.2.1
      (fun R p => hw2.2.2.2 R (hy2 R) p) hγ
    exact ⟨isAdmissibleGrammar hγ, t1, t2, u1, u2⟩

end WallTwoTablesWitness

end PricedGrammars
