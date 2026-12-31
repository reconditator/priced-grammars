/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Convex.RowPolytope
public import PricedGrammars.Pricing.PricingOutput
public import PricedGrammars.Witness.TiedRowsWitness
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.MeanMatrixMulVec
import PricedGrammars.Classical.NonnegMatrix.AffineNeumann

/-!
# Witness: what the theorem on a box of shares does not say

Over a box of shares some cheapest member has at most one production strictly between its bounds at
every rule (`Skeleton.exists_vertex_shares_of_box`). That statement compares solved charges: one
charge both prices and is compared, and every rule is priced from its shares. Three small grammars
show what it does not say.

* **Two charges.** `S → ⟨R⟩ | ⟨R⟩⟨R⟩`, `R → a | b`. One charge prices, another is measured by its
  expectation under the pricing output. With equal shares at `S` and the row `(t, 2 − t)` at `R`,
  the measured expected charge is `17/3 − 96t/((5t + 14)(5t + 2))`, and over `1/4 ≤ t ≤ 7/4` it is
  smallest at `t = 2√7/5`, strictly between the two ends, and nowhere else.
* **A row of fixed probabilities.** `A → ⟨B⟩ | a`, `B → a | b`. With equal shares at `B` the
  cheapest row of `A` gives the production `A → ⟨B⟩` the greatest share the box allows. When `B`
  keeps the probabilities `1/2`, `1/2` in place of its shares, the cheapest row of `A` gives it the
  least.
* **Ties.** The grammar of the second example at charges that give both productions of `A` one
  solved charge: every member of the box is cheapest, those strictly inside included.

## Main definitions

* `ShareBoxBoundaryWitness.skeleton`, `ShareBoxBoundaryWitness.priceCharge`,
  `ShareBoxBoundaryWitness.measuredCharge` — the grammar of the first example and its two charges.
* `ShareBoxBoundaryWitness.innerShares`, `ShareBoxBoundaryWitness.innerLower`,
  `ShareBoxBoundaryWitness.innerUpper` — its share vectors and the bounds of its box.
* `ShareBoxBoundaryWitness.IsSolvedWithFixedRow` — a nonnegative solution of the pricing equation at
  every rule but one, which keeps a row of probabilities.
* `ShareBoxBoundaryWitness.leanCharge`, `ShareBoxBoundaryWitness.leanShares`,
  `ShareBoxBoundaryWitness.leanLower`, `ShareBoxBoundaryWitness.leanUpper` — the second example.
* `ShareBoxBoundaryWitness.tieCharge` — the charge of the third example.

## Main results

* `ShareBoxBoundaryWitness.expectedCharge_measured` — the measured expected charge in closed form.
* `ShareBoxBoundaryWitness.exists_inner_cheapest_measured` — over the box the measured expected
  charge is smallest at the member with `t = 2√7/5` only, whose two shares at `R` are strictly
  between their bounds.
* `ShareBoxBoundaryWitness.cheapest_row_changes_with_fixed_row` — the only cheapest row of `A` is
  `(3/2, 1/2)` when `B` is priced at equal shares, and `(1/2, 3/2)` when `B` keeps the probabilities
  `1/2`, `1/2`.
* `ShareBoxBoundaryWitness.inner_cheapest_of_tie` — at `tieCharge` all members of the box have the
  solved charges `2` and `1`, and the equal shares are strictly between the bounds everywhere.

## Modeling decisions

* The measured quantity is `Skeleton.expectedCharge` of the second charge at the pricing output of
  the first. When the two charges agree it is the solved charge
  (`Skeleton.expectedCharge_pricingOutput_of_isClosedShare`).
* A rule whose shares are fixed is a rule whose lower and upper bounds agree, so each box moves one
  row only.
* A rule that keeps its probabilities `q` has the value `Σ_p q_p·(γ_p + Σ_S c_p(S)·x(S))`, the mean
  over its productions; the other rules read this value in their pricing equation. This is a
  comparison: the result is not the solved charge of a charge and a share vector.

## Scope

* Three numerical examples; no family of charges or of fixed rows is treated.
* With a fixed row the cheapest row of `A` again has its shares at their bounds; what the second
  example shows is that it is another such row
  (`ShareBoxBoundaryWitness.cheapest_row_changes_with_fixed_row`).

## Tags

witness, share box, expected charge, pricing output, vertex, ties
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace ShareBoxBoundaryWitness

open Skeleton

/-! ### Two charges -/

/-- The grammar `S → ⟨R⟩ | ⟨R⟩⟨R⟩`, `R → a | b`: the rule `S` is `0`, the rule `R` is `1`. -/
@[reducible] def skeleton : Skeleton (Fin 2) where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p T := if R = 0 ∧ T = 1 then (p : ℕ) + 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The charge that prices: `2` and `1` at `S`, `1` and `6` at `R`. Here the grammar is
`ShareBoxBoundaryWitness.skeleton`. -/
def priceCharge : skeleton.ProdFun := fun R p =>
  if R = 0 then (if (p : ℕ) = 0 then 2 else 1) else (if (p : ℕ) = 0 then 1 else 6)

/-- The charge that is measured: `1` and `6` at `S`, `1` and `2` at `R`. Here the grammar is
`ShareBoxBoundaryWitness.skeleton`. -/
def measuredCharge : skeleton.ProdFun := fun R p =>
  if R = 0 then (if (p : ℕ) = 0 then 1 else 6) else (if (p : ℕ) = 0 then 1 else 2)

/-- The share vectors with equal shares at `S` and the row `(t, 2 − t)` at `R`. Here the grammar is
`ShareBoxBoundaryWitness.skeleton`. -/
def innerShares (t : ℝ) : skeleton.ProdFun := fun R p =>
  if R = 0 then 1 else (if (p : ℕ) = 0 then t else 2 - t)

/-- The lower bounds of the box: `1` at `S` and `1/4` at `R`. Here the grammar is
`ShareBoxBoundaryWitness.skeleton`. -/
noncomputable def innerLower : skeleton.ProdFun := fun R _ => if R = 0 then 1 else 1 / 4

/-- The upper bounds of the box: `1` at `S` and `7/4` at `R`. Here the grammar is
`ShareBoxBoundaryWitness.skeleton`. -/
noncomputable def innerUpper : skeleton.ProdFun := fun R _ => if R = 0 then 1 else 7 / 4

/-- Every rule of `ShareBoxBoundaryWitness.skeleton` has two productions. -/
theorem skeleton_n (R : Fin 2) : (skeleton.n R : ℝ) = 2 := by
  have h : skeleton.n R = 2 := Fintype.card_fin 2
  rw [h]; norm_num

/-- Both rules derive: `R` from a terminal production, `S` through `R`. Here the grammar is
`ShareBoxBoundaryWitness.skeleton`. -/
theorem skeleton_productive : skeleton.Productive := by
  have h1 : skeleton.IsProductive 1 := IsProductive.step (0 : Fin 2) fun T hT => absurd rfl hT
  have h0 : skeleton.IsProductive 0 := IsProductive.step (0 : Fin 2) fun T hT => by
    fin_cases T
    · exact absurd rfl hT
    · exact h1
  intro R
  fin_cases R
  exacts [h0, h1]

/-- The charge that prices is positive. Here the grammar is `ShareBoxBoundaryWitness.skeleton`. -/
theorem isPositiveCharge_priceCharge : skeleton.IsPositiveCharge priceCharge := by
  intro R p
  simp only [priceCharge]
  split_ifs <;> norm_num

/-- The charge that is measured is positive. Here the grammar is `ShareBoxBoundaryWitness.skeleton`.
-/
theorem isPositiveCharge_measuredCharge : skeleton.IsPositiveCharge measuredCharge := by
  intro R p
  simp only [measuredCharge]
  split_ifs <;> norm_num

/-- The rows `(1, 1)` and `(t, 2 − t)` form a share vector for `0 < t < 2`. Here the grammar is
`ShareBoxBoundaryWitness.skeleton`. -/
theorem isShareVector_innerShares {t : ℝ} (h0 : 0 < t) (h2 : t < 2) :
    skeleton.IsShareVector (innerShares t) := by
  refine ⟨fun R p => ?_, fun R => ?_⟩
  · simp only [innerShares]; split_ifs <;> linarith
  · rw [skeleton_n]
    change ∑ p : Fin 2, innerShares t R p = 2
    rw [Fin.sum_univ_two]
    fin_cases R <;> norm_num [innerShares]

/-- The solved charges at the pricing charge: `12/(5t + 2)` at `R`, and
`2(10t + 16)(5t + 26)/((5t + 2)(15t + 42))` at `S`. Here `0 < t < 2`, the grammar is
`ShareBoxBoundaryWitness.skeleton`, the charge is `priceCharge` and the shares are `innerShares t`:
equal at `S`, `(t, 2 − t)` at `R`. -/
theorem chargedLfp_innerShares {t : ℝ} (h0 : 0 < t) (h2 : t < 2) :
    skeleton.chargedLfp priceCharge (innerShares t) =
      ![2 * (10 * t + 16) * (5 * t + 26) / ((5 * t + 2) * (15 * t + 42)), 12 / (5 * t + 2)] := by
  refine ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint isPositiveCharge_priceCharge
    (isShareVector_innerShares h0 h2).1 ⟨fun R => ?_, fun R => ?_⟩
  · fin_cases R
    · change 0 ≤ 2 * (10 * t + 16) * (5 * t + 26) / ((5 * t + 2) * (15 * t + 42))
      positivity
    · change 0 ≤ 12 / (5 * t + 2)
      positivity
  · rw [chargedPhiAtShares_apply, skeleton_n]
    have hsum : ∀ f : Fin 2 → ℝ, ∑ p : skeleton.Production R, f p = f 0 + f 1 := fun f =>
      Fin.sum_univ_two f
    rw [hsum fun p => innerShares t R p * _]
    simp only [prodCharge, Fin.sum_univ_two]
    fin_cases R
    · norm_num [priceCharge, innerShares]
      have e1 : 2 + 12 / (5 * t + 2) = (10 * t + 16) / (5 * t + 2) := by field_simp; ring
      have e2 : 1 + 2 * (12 / (5 * t + 2)) = (5 * t + 26) / (5 * t + 2) := by field_simp; ring
      rw [e1, e2, inv_div, inv_div]
      field_simp
      ring
    · norm_num [priceCharge, innerShares]
      have e1 : t + (2 - t) * (1 / 6) = (5 * t + 2) / 6 := by ring
      rw [e1]
      field_simp
      norm_num

/-- **The measured expected charge from `S`**, under the pricing output of the first charge at the
row `(t, 2 − t)` of `R`: `17/3 − 96t/((5t + 14)(5t + 2))`. Here `0 < t < 2`, the shares at `S` are
equal, the grammar is `ShareBoxBoundaryWitness.skeleton`, the charge that prices is `priceCharge`
and the charge that is measured is `measuredCharge`. -/
theorem expectedCharge_measured {t : ℝ} (h0 : 0 < t) (h2 : t < 2) :
    skeleton.expectedCharge measuredCharge (skeleton.pricingOutput priceCharge (innerShares t)
      (skeleton.chargedLfp priceCharge (innerShares t))) 0 =
        17 / 3 - 96 * t / ((5 * t + 14) * (5 * t + 2)) := by
  set Q := skeleton.pricingOutput priceCharge (innerShares t)
    (skeleton.chargedLfp priceCharge (innerShares t)) with hQ
  have hsum : ∀ (R : Fin 2) (f : Fin 2 → ℝ), ∑ p : skeleton.Production R, f p = f 0 + f 1 :=
    fun R f => Fin.sum_univ_two f
  have hrow : ∀ (R : Fin 2) (p : Fin 2), Q R p = innerShares t R p *
      skeleton.chargedLfp priceCharge (innerShares t) R /
        (2 * skeleton.prodCharge priceCharge
          (skeleton.chargedLfp priceCharge (innerShares t)) (R := R) p) := fun R p => by
    rw [hQ, pricingOutput_apply, skeleton_n]
  have e1 : 2 + 12 / (5 * t + 2) = (10 * t + 16) / (5 * t + 2) := by field_simp; ring
  have e2 : 1 + 2 * (12 / (5 * t + 2)) = (5 * t + 26) / (5 * t + 2) := by field_simp; ring
  have q00 : Q 0 (0 : Fin 2) = (5 * t + 26) / (15 * t + 42) := by
    rw [hrow, chargedLfp_innerShares h0 h2]
    simp only [prodCharge, Fin.sum_univ_two]
    norm_num [priceCharge, innerShares]
    rw [e1]
    field_simp
  have q01 : Q 0 (1 : Fin 2) = (10 * t + 16) / (15 * t + 42) := by
    rw [hrow, chargedLfp_innerShares h0 h2]
    simp only [prodCharge, Fin.sum_univ_two]
    norm_num [priceCharge, innerShares]
    rw [e2]
    field_simp
  have q10 : Q 1 (0 : Fin 2) = 6 * t / (5 * t + 2) := by
    rw [hrow, chargedLfp_innerShares h0 h2]
    simp only [prodCharge, Fin.sum_univ_two]
    norm_num [priceCharge, innerShares]
    field_simp
    norm_num
  have q11 : Q 1 (1 : Fin 2) = (2 - t) / (5 * t + 2) := by
    rw [hrow, chargedLfp_innerShares h0 h2]
    simp only [prodCharge, Fin.sum_univ_two]
    norm_num [priceCharge, innerShares]
    field_simp
  have hM : skeleton.meanMatrix Q * skeleton.meanMatrix Q = 0 := by
    ext R T
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply]
    simp only [meanMatrix_apply]
    fin_cases R <;> simp
  rw [expectedCharge, Matrix.neumannSolve_eq_add_mulVec_of_mul_self_eq_zero hM,
    mulVec_meanMatrix_apply]
  simp only [chargePerNode]
  rw [hsum 0 fun p => Q 0 p * _, hsum 0 fun p => Q 0 p * _]
  simp only [Fin.sum_univ_two]
  rw [q00, q01, q10, q11]
  norm_num [measuredCharge]
  field_simp
  ring

/-- **Priced by one charge, measured by another: the only cheapest member of the box is strictly
inside.** The skeleton is productive, both charges are positive, the box is the one of
`Skeleton.exists_vertex_shares_of_box` with positive lower bounds, and only the row of `R` can move.
The member with the row `(t, 2 − t)` at `R`, `t = 2√7/5`, has a smaller measured expected charge
from `S` than every other member, and at `R` both its shares are strictly between their bounds. Here
the grammar is `ShareBoxBoundaryWitness.skeleton`, the charge that prices is `priceCharge`, the
charge that is measured is `measuredCharge` and the bounds of the box are `innerLower` and
`innerUpper`. -/
theorem exists_inner_cheapest_measured :
    skeleton.Productive ∧ skeleton.IsPositiveCharge priceCharge ∧
      skeleton.IsPositiveCharge measuredCharge ∧ (∀ R p, 0 < innerLower R p) ∧
      innerLower 0 = innerUpper 0 ∧
      ∃ m : skeleton.ProdFun, m = innerShares (2 * √7 / 5) ∧
        (∀ R, m R ∈ RowPolytope.boxRows (innerLower R) (innerUpper R) 2) ∧
        (∀ p, innerLower 1 p < m 1 p ∧ m 1 p < innerUpper 1 p) ∧
        ∀ m' : skeleton.ProdFun, (∀ R, m' R ∈ RowPolytope.boxRows (innerLower R) (innerUpper R) 2) →
            m' ≠ m →
          skeleton.expectedCharge measuredCharge (skeleton.pricingOutput priceCharge m
            (skeleton.chargedLfp priceCharge m)) 0 <
          skeleton.expectedCharge measuredCharge (skeleton.pricingOutput priceCharge m'
            (skeleton.chargedLfp priceCharge m')) 0 := by
  have h7 : √7 ^ 2 = (7 : ℝ) := Real.sq_sqrt (by norm_num)
  have h7a : (2.6 : ℝ) < √7 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h7b : √7 < 2.7 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨skeleton_productive, isPositiveCharge_priceCharge, isPositiveCharge_measuredCharge,
    fun R p => by simp only [innerLower]; split_ifs <;> norm_num, by
      funext p; simp [innerLower, innerUpper],
    innerShares (2 * √7 / 5), rfl, fun R => ⟨fun p => ?_, ?_⟩, fun p => ?_, fun m' hm' hne => ?_⟩
  · simp only [innerLower, innerUpper, innerShares]
    split_ifs <;> constructor <;> linarith
  · change ∑ p : Fin 2, innerShares (2 * √7 / 5) R p = 2
    rw [Fin.sum_univ_two]
    fin_cases R <;> norm_num [innerShares]
  · simp only [innerLower, innerUpper, innerShares, one_ne_zero, if_false]
    split_ifs <;> constructor <;> linarith
  · have hsum : m' 1 (0 : Fin 2) + m' 1 (1 : Fin 2) = 2 := by
      have h : ∑ p : Fin 2, m' 1 p = 2 := (hm' 1).2
      rwa [Fin.sum_univ_two] at h
    have hb := (hm' 1).1 (0 : Fin 2)
    norm_num [innerLower, innerUpper] at hb
    have heq : m' = innerShares (m' 1 (0 : Fin 2)) := by
      funext R p
      have h0 := (hm' 0).1 p
      fin_cases R
      · simp only [innerLower, innerUpper, if_true] at h0
        simpa [innerShares] using le_antisymm h0.2 h0.1
      · fin_cases p
        · simp [innerShares]
        · simpa [innerShares] using eq_sub_of_add_eq' hsum
    set t := m' 1 (0 : Fin 2) with ht
    have htne : t - 2 * √7 / 5 ≠ 0 := fun h => hne (by rw [heq, sub_eq_zero.1 h])
    rw [heq, expectedCharge_measured (by linarith) (by linarith),
      expectedCharge_measured (by linarith) (by linarith)]
    have ht0 : 0 < t := by linarith
    have hs0 : 0 < √7 := by linarith
    refine sub_lt_sub_left ?_ _
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have key : 96 * (2 * √7 / 5) * ((5 * t + 14) * (5 * t + 2)) -
        96 * t * ((5 * (2 * √7 / 5) + 14) * (5 * (2 * √7 / 5) + 2)) =
          96 * 10 * √7 * (t - 2 * √7 / 5) ^ 2 := by
      linear_combination (96 * 4 * t - 96 * 8 / 5 * √7) * h7
    have hpos : 0 < 96 * 10 * √7 * (t - 2 * √7 / 5) ^ 2 := by positivity
    linarith

/-! ### A row of fixed probabilities -/

/-- **The pricing with one row of fixed probabilities**: `x ≥ 0` solves the pricing equation at the
shares `m` at every rule but `T`, and at `T` it is the mean, under the probabilities `q`, of the
charges through the productions. -/
def IsSolvedWithFixedRow {V : Type*} [Fintype V] {G : Skeleton V} (γ m : G.ProdFun) (T : V)
    (q : G.Production T → ℝ) (x : V → ℝ) : Prop :=
  (∀ R, 0 ≤ x R) ∧ (∀ R, R ≠ T → G.chargedPhiAtShares γ m x R = x R) ∧
    x T = ∑ p, q p * G.prodCharge γ x p

/-- The charge of the second example, on `A → ⟨B⟩ | a`, `B → a | b` (`TiedRowsWitness.skeleton`):
`1` and `11/4` at `A`, `1` and `3` at `B`. -/
noncomputable def leanCharge : TiedRowsWitness.skeleton.ProdFun := fun R p =>
  if (p : ℕ) = 0 then 1 else if R = 0 then 11 / 4 else 3

/-- The share vectors with the row `(t, 2 − t)` at `A` and equal shares at `B`. Here the grammar is
`TiedRowsWitness.skeleton`. -/
def leanShares (t : ℝ) : TiedRowsWitness.skeleton.ProdFun := fun R p =>
  if R = 0 then (if (p : ℕ) = 0 then t else 2 - t) else 1

/-- The lower bounds of the box: `1/2` at `A` and `1` at `B`. Here the grammar is
`TiedRowsWitness.skeleton`. -/
noncomputable def leanLower : TiedRowsWitness.skeleton.ProdFun := fun R _ =>
  if R = 0 then 1 / 2 else 1

/-- The upper bounds of the box: `3/2` at `A` and `1` at `B`. Here the grammar is
`TiedRowsWitness.skeleton`. -/
noncomputable def leanUpper : TiedRowsWitness.skeleton.ProdFun := fun R _ =>
  if R = 0 then 3 / 2 else 1

/-- Both rules of `A → ⟨B⟩ | a`, `B → a | b` (`TiedRowsWitness.skeleton`) derive. -/
theorem tiedSkeleton_productive : TiedRowsWitness.skeleton.Productive := fun R =>
  IsProductive.step (1 : Fin 2) fun T hT => absurd (by simp) hT

/-- The charge of the second example is positive. Here the grammar is `TiedRowsWitness.skeleton` and
the charge is `leanCharge`. -/
theorem isPositiveCharge_leanCharge : TiedRowsWitness.skeleton.IsPositiveCharge leanCharge := by
  intro R p
  simp only [leanCharge]
  split_ifs <;> norm_num

/-- The rows `(t, 2 − t)` and `(1, 1)` lie in the box for `1/2 ≤ t ≤ 3/2`. Here the grammar is
`TiedRowsWitness.skeleton` and the bounds of the box are `leanLower` and `leanUpper`. -/
theorem leanShares_mem_box {t : ℝ} (h1 : 1 / 2 ≤ t) (h2 : t ≤ 3 / 2) (R : Fin 2) :
    leanShares t R ∈ RowPolytope.boxRows (leanLower R) (leanUpper R) 2 := by
  refine ⟨fun p => ?_, ?_⟩
  · simp only [leanLower, leanUpper, leanShares]
    split_ifs <;> constructor <;> linarith
  · change ∑ p : Fin 2, leanShares t R p = 2
    rw [Fin.sum_univ_two]
    fin_cases R <;> norm_num [leanShares]

/-- Every member of the box has the row `(t, 2 − t)` at `A`, `1/2 ≤ t ≤ 3/2`, and equal shares at
`B`. Here the grammar is `TiedRowsWitness.skeleton` and the bounds of the box are `leanLower` and
`leanUpper`. -/
theorem exists_eq_leanShares {m : TiedRowsWitness.skeleton.ProdFun}
    (hm : ∀ R, m R ∈ RowPolytope.boxRows (leanLower R) (leanUpper R) 2) :
    ∃ t, 1 / 2 ≤ t ∧ t ≤ 3 / 2 ∧ m = leanShares t := by
  have hsum : m 0 (0 : Fin 2) + m 0 (1 : Fin 2) = 2 := by
    have h : ∑ p : Fin 2, m 0 p = 2 := (hm 0).2
    rwa [Fin.sum_univ_two] at h
  have hb := (hm 0).1 (0 : Fin 2)
  simp only [leanLower, leanUpper, if_true] at hb
  refine ⟨m 0 (0 : Fin 2), hb.1, hb.2, ?_⟩
  funext R p
  have h1 := (hm 1).1 p
  fin_cases R
  · fin_cases p
    · simp [leanShares]
    · simpa [leanShares] using eq_sub_of_add_eq' hsum
  · simp only [leanLower, leanUpper, one_ne_zero, if_false] at h1
    simpa [leanShares] using le_antisymm h1.2 h1.1

/-- The pricing equation of `A` at the row `(t, 2 − t)` reads the value of `B`. Here the grammar is
`TiedRowsWitness.skeleton`, the charge is `leanCharge` and the shares are `leanShares t`. -/
theorem chargedPhiAtShares_leanShares (t : ℝ) (x : Fin 2 → ℝ) :
    TiedRowsWitness.skeleton.chargedPhiAtShares leanCharge (leanShares t) x 0 =
      2 / (t / (1 + x 1) + (2 - t) * (4 / 11)) := by
  rw [chargedPhiAtShares_apply, TiedRowsWitness.skeleton_n]
  change 2 / ∑ p : Fin 2, _ = _
  rw [Fin.sum_univ_two]
  simp only [prodCharge, Fin.sum_univ_two]
  norm_num [leanCharge, leanShares, div_eq_mul_inv]

/-- With equal shares at `B` the solved charge of `B` is `3/2`, and that of `A` is
`2/(2t/5 + 4(2 − t)/11)`. Here `0 < t < 2`, the grammar is `TiedRowsWitness.skeleton`, the charge is
`leanCharge` and the row at `A` is `(t, 2 − t)`. -/
theorem chargedLfp_leanShares {t : ℝ} (h0 : 0 < t) (h2 : t < 2) :
    TiedRowsWitness.skeleton.chargedLfp leanCharge (leanShares t) =
      ![2 / (t / (1 + 3 / 2) + (2 - t) * (4 / 11)), 3 / 2] := by
  have h2' := sub_pos.2 h2
  refine ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint isPositiveCharge_leanCharge
    (fun R p => by simp only [leanShares]; split_ifs <;> linarith) ⟨fun R => ?_, fun R => ?_⟩
  · fin_cases R
    · change 0 ≤ 2 / (t / (1 + 3 / 2) + (2 - t) * (4 / 11))
      positivity
    · change (0 : ℝ) ≤ 3 / 2
      norm_num
  · fin_cases R
    · exact chargedPhiAtShares_leanShares t _
    · rw [chargedPhiAtShares_apply, TiedRowsWitness.skeleton_n]
      change 2 / ∑ p : Fin 2, _ = _
      rw [Fin.sum_univ_two]
      simp only [prodCharge, Fin.sum_univ_two]
      norm_num [leanCharge, leanShares]

/-- When `B` keeps the probabilities `1/2`, `1/2`, the pricing equation has one nonnegative
solution: `2` at `B` and `2/(t/3 + 4(2 − t)/11)` at `A`. Here `0 < t < 2`, the grammar is
`TiedRowsWitness.skeleton`, the charge is `leanCharge` and the row at `A` is `(t, 2 − t)`. -/
theorem isSolvedWithFixedRow_leanShares_iff {t : ℝ} (h0 : 0 < t) (h2 : t < 2) (x : Fin 2 → ℝ) :
    IsSolvedWithFixedRow (G := TiedRowsWitness.skeleton) leanCharge (leanShares t) 1
      (fun _ => 1 / 2) x ↔ x = ![2 / (t / (1 + 2) + (2 - t) * (4 / 11)), 2] := by
  have h2' := sub_pos.2 h2
  have hB : ∀ y : Fin 2 → ℝ, ∑ p : TiedRowsWitness.skeleton.Production 1,
      (1 / 2 : ℝ) * TiedRowsWitness.skeleton.prodCharge leanCharge y p = 2 := fun y => by
    change ∑ p : Fin 2, _ = _
    rw [Fin.sum_univ_two]
    simp only [prodCharge, Fin.sum_univ_two]
    norm_num [leanCharge]
  constructor
  · rintro ⟨-, h3, h4⟩
    rw [hB] at h4
    have h5 := h3 0 (by decide)
    rw [chargedPhiAtShares_leanShares, h4] at h5
    funext R
    fin_cases R
    exacts [h5.symm, h4]
  · rintro rfl
    refine ⟨fun R => ?_, fun R hR => ?_, (hB _).symm⟩
    · fin_cases R
      · change 0 ≤ 2 / (t / (1 + 2) + (2 - t) * (4 / 11))
        positivity
      · change (0 : ℝ) ≤ 2
        norm_num
    · fin_cases R
      · exact chargedPhiAtShares_leanShares t _
      · exact absurd rfl hR

/-- **On `A → ⟨B⟩ | a`, `B → a | b`, fixing the probabilities of `B` changes the best row of `A`.**
The skeleton is productive, the charge positive, the box the one of
`Skeleton.exists_vertex_shares_of_box` with positive lower bounds, and only the row of `A` can move.
When every rule is priced, the row `(3/2, 1/2)` gives `A` a smaller solved charge than every other
member. When `B` keeps the probabilities `1/2`, `1/2`, so that the pricing equation is asked at `A`
only, every member still has exactly one solution, and the row `(1/2, 3/2)` gives `A` a smaller
value than every other member. Here the grammar is `TiedRowsWitness.skeleton`, the charge is
`leanCharge` and the bounds of the box are `leanLower` and `leanUpper`. -/
theorem cheapest_row_changes_with_fixed_row :
    TiedRowsWitness.skeleton.Productive ∧ TiedRowsWitness.skeleton.IsPositiveCharge leanCharge ∧
      (∀ R p, 0 < leanLower R p) ∧ leanLower 1 = leanUpper 1 ∧
      (∀ R, leanShares (3 / 2) R ∈ RowPolytope.boxRows (leanLower R) (leanUpper R) 2) ∧
      (∀ R, leanShares (1 / 2) R ∈ RowPolytope.boxRows (leanLower R) (leanUpper R) 2) ∧
      (∀ m : TiedRowsWitness.skeleton.ProdFun,
        (∀ R, m R ∈ RowPolytope.boxRows (leanLower R) (leanUpper R) 2) → m ≠ leanShares (3 / 2) →
          TiedRowsWitness.skeleton.chargedLfp leanCharge (leanShares (3 / 2)) 0 <
            TiedRowsWitness.skeleton.chargedLfp leanCharge m 0) ∧
      ∀ m : TiedRowsWitness.skeleton.ProdFun,
        (∀ R, m R ∈ RowPolytope.boxRows (leanLower R) (leanUpper R) 2) →
          (∃! x, IsSolvedWithFixedRow leanCharge m 1 (fun _ => 1 / 2) x) ∧
          (m ≠ leanShares (1 / 2) → ∀ x x' : Fin 2 → ℝ,
            IsSolvedWithFixedRow leanCharge (leanShares (1 / 2)) 1 (fun _ => 1 / 2) x →
            IsSolvedWithFixedRow leanCharge m 1 (fun _ => 1 / 2) x' → x 0 < x' 0) := by
  refine ⟨tiedSkeleton_productive, isPositiveCharge_leanCharge,
    fun R p => by simp only [leanLower]; split_ifs <;> norm_num, by
      funext p; simp [leanLower, leanUpper],
    leanShares_mem_box (by norm_num) le_rfl, leanShares_mem_box le_rfl (by norm_num),
    fun m hm hne => ?_, fun m hm => ?_⟩
  · obtain ⟨t, h1, h2, rfl⟩ := exists_eq_leanShares hm
    have h3 : t < 3 / 2 := lt_of_le_of_ne h2 fun h => hne (by rw [h])
    rw [chargedLfp_leanShares (by norm_num) (by norm_num),
      chargedLfp_leanShares (by linarith) (by linarith)]
    have e : ∀ u : ℝ, u / (1 + 3 / 2) = u * (2 / 5) := fun u => by norm_num [div_eq_mul_inv]
    change 2 / _ < 2 / _
    rw [e, e]
    exact div_lt_div_of_pos_left two_pos (by linarith) (by linarith)
  · obtain ⟨t, h1, h2, rfl⟩ := exists_eq_leanShares hm
    have hiff := fun x => isSolvedWithFixedRow_leanShares_iff (t := t) (by linarith) (by linarith) x
    refine ⟨⟨_, (hiff _).2 rfl, fun y hy => (hiff y).1 hy⟩, fun hne x x' hx hx' => ?_⟩
    have h3 : 1 / 2 < t := lt_of_le_of_ne h1 fun h => hne (by rw [h])
    rw [(hiff x').1 hx', (isSolvedWithFixedRow_leanShares_iff (by norm_num) (by norm_num) x).1 hx]
    change 2 / _ < 2 / _
    exact div_lt_div_of_pos_left two_pos (by linarith) (by linarith)

/-! ### Ties -/

/-- The charge of the third example: `2` at `A → a` and `1` elsewhere. Here the grammar is
`TiedRowsWitness.skeleton`. -/
def tieCharge : TiedRowsWitness.skeleton.ProdFun := fun R p => if R = 0 ∧ (p : ℕ) = 1 then 2 else 1

/-- The charge of the third example is positive. Here the grammar is `TiedRowsWitness.skeleton` and
the charge is `tieCharge`. -/
theorem isPositiveCharge_tieCharge : TiedRowsWitness.skeleton.IsPositiveCharge tieCharge :=
  fun R p => by simp only [tieCharge]; split_ifs <;> norm_num

/-- At the charge of the third example every member of the box with the bounds `1/2` and `3/2` has
the solved charge `2` at `A` and `1` at `B`. Here the grammar is `TiedRowsWitness.skeleton` and the
charge is `tieCharge`. -/
theorem chargedLfp_tieCharge {m : TiedRowsWitness.skeleton.ProdFun}
    (hm : ∀ R, m R ∈ RowPolytope.boxRows (fun _ => 1 / 2) (fun _ => 3 / 2) 2) :
    TiedRowsWitness.skeleton.chargedLfp tieCharge m = ![2, 1] := by
  refine ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint isPositiveCharge_tieCharge
    (fun R p => by linarith [((hm R).1 p).1]) ⟨fun R => ?_, fun R => ?_⟩
  · fin_cases R
    · change (0 : ℝ) ≤ 2
      norm_num
    · change (0 : ℝ) ≤ 1
      norm_num
  · have hs : m R (0 : Fin 2) + m R (1 : Fin 2) = 2 := by
      have h : ∑ p : Fin 2, m R p = 2 := (hm R).2
      rwa [Fin.sum_univ_two] at h
    rw [chargedPhiAtShares_apply, TiedRowsWitness.skeleton_n]
    change 2 / ∑ p : Fin 2, _ = _
    rw [Fin.sum_univ_two]
    simp only [prodCharge, Fin.sum_univ_two]
    obtain rfl | rfl : R = 0 ∨ R = 1 := by fin_cases R <;> simp
    · norm_num [tieCharge]
      rw [← add_mul, hs]
      norm_num
    · norm_num [tieCharge]
      rw [hs]
      norm_num

/-- **A cheapest member of a box of shares need not be a vertex.** On `TiedRowsWitness.skeleton`,
that is `A → ⟨B⟩ | a`, `B → a | b` at the charge `2` of `A → a` and `1` elsewhere, over the box of
`Skeleton.exists_vertex_shares_of_box` with the bounds `1/2` and `3/2` at every production, every
member has the solved charge `2` at `A` and `1` at `B`, so each is cheapest; the equal shares are a
member, strictly between the bounds at every production. -/
theorem inner_cheapest_of_tie :
    TiedRowsWitness.skeleton.Productive ∧ TiedRowsWitness.skeleton.IsPositiveCharge tieCharge ∧
      (∀ R, TiedRowsWitness.skeleton.equalShares R ∈ RowPolytope.boxRows (fun _ => 1 / 2)
          (fun _ => 3 / 2) 2) ∧
      (∀ R p, 1 / 2 < TiedRowsWitness.skeleton.equalShares R p ∧
        TiedRowsWitness.skeleton.equalShares R p < 3 / 2) ∧
      ∀ m : TiedRowsWitness.skeleton.ProdFun,
        (∀ R, m R ∈ RowPolytope.boxRows (fun _ => 1 / 2) (fun _ => 3 / 2) 2) →
          TiedRowsWitness.skeleton.chargedLfp tieCharge m = ![2, 1] := by
  refine ⟨tiedSkeleton_productive, isPositiveCharge_tieCharge,
    fun R => ⟨fun _ => by norm_num [equalShares, unitCharge], ?_⟩,
    fun _ _ => by norm_num [equalShares, unitCharge], fun m hm => chargedLfp_tieCharge hm⟩
  change ∑ p : Fin 2, (1 : ℝ) = 2
  rw [Fin.sum_univ_two]
  norm_num

end ShareBoxBoundaryWitness

end PricedGrammars
