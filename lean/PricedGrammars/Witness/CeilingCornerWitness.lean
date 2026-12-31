/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Pricing.ChargeCeiling
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Pricing.ChargeCeilingBound
import PricedGrammars.Pricing.ShareIdentifiability
import PricedGrammars.Skeleton.ReachAcyclicDerivations

/-!
# A charge ceiling strictly above every corner

On `A → ⟨B⟩ | ⟨A⟩⟨A⟩⟨B⟩`, `B → ε | ⟨A⟩⟨B⟩⁸`, at the shares `(11/10, 9/10)` at `A` and `(3/2, 1/2)`
at `B`, the spectral radius of the pricing output's mean matrix is at least `93/200 = 0.465` at one
positive charge, so the charge ceiling is at least `0.465`. At every positive charge at which the
charges of `A → ⟨B⟩` and `B → ε` differ by a factor `100` either way the radius is at most
`23/50 = 0.46`, and so it is where `⟨A⟩⟨A⟩⟨B⟩` is charged at least a hundred times the sum of these
two charges, or `⟨A⟩⟨B⟩⁸` at least a hundred times that of `B → ε`. A limit that sends the charges
to distinct orders of magnitude separates those two charges, so its value is at most `0.46`: the
ceiling is not the largest of the values at such corners.

## Main definitions

* `CeilingCornerWitness.skeleton`, `CeilingCornerWitness.shares` — the skeleton and the share
  vector.
* `CeilingCornerWitness.peak` — the charge at which the radius is at least `93/200`.

## Main results

* `CeilingCornerWitness.le_ceilingConst` — the ceiling is at least `93/200`.
* `CeilingCornerWitness.radius_le_of_separated` — the radius is at most `23/50` at every positive
  charge in one of four regions.
* `CeilingCornerWitness.eventually_radius_le_corner` — the same along every family on which the
  ratio of the charges of `A → ⟨B⟩` and `B → ε` tends to infinity or to zero.
* `CeilingCornerWitness.eventually_radius_le_masked`, `CeilingCornerWitness.le_radius_peakMask` — a
  non-empty set of productions surcharged by one factor: at most `23/50` in the limit when the set
  does not hold both of those productions, and at least `93/200` when it holds exactly them, from
  the charge `peak`.
* `CeilingCornerWitness.radius_line_interior_peak` — moving one charge alone, the radius is higher
  at an interior value than far out on either side.
* `CeilingCornerWitness.isAdmissibleGrammar` — the skeleton is admissible at `A` at every positive
  charge.

## Modeling decisions

* `A = 0`, `B = 1`; production `1` of each rule is the branching one.
* A corner is a limit along which the ratio of any two charges tends to zero or to infinity. A limit
  that sends `A → ⟨B⟩` and `B → ε` to infinity together keeps their ratio, and is not one.

## Scope

One skeleton at one share vector. The value of the ceiling is not computed, and it is not proved
here whether some positive charge attains it.

## Tags

witness, charge ceiling, spectral radius, surcharge
-/

@[expose] public section

open Filter Topology

namespace PricedGrammars

namespace CeilingCornerWitness

open Skeleton

/-- `A → ⟨B⟩ | ⟨A⟩⟨A⟩⟨B⟩`, `B → ε | ⟨A⟩⟨B⟩⁸` (`A = 0`, `B = 1`; production `1` is the branching
one). -/
@[reducible] def skeleton : Skeleton (Fin 2) where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S :=
    if R = 0 then (if p = 0 then (if S = 0 then 0 else 1) else (if S = 0 then 2 else 1))
    else (if p = 0 then 0 else (if S = 0 then 1 else 8))
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The shares `(11/10, 9/10)` at `A` and `(3/2, 1/2)` at `B`. -/
noncomputable def shares : skeleton.ProdFun := fun R p =>
  if R = 0 then (if p = 0 then 11 / 10 else 9 / 10) else (if p = 0 then 3 / 2 else 1 / 2)

/-- **The skeleton is productive**: `B → ε`, then `A → ⟨B⟩`. -/
theorem productive : skeleton.Productive := by
  have hB : skeleton.IsProductive 1 :=
    IsProductive.step (0 : Fin 2) (fun S hS => absurd (by simp) hS)
  have hA : skeleton.IsProductive 0 :=
    IsProductive.step (0 : Fin 2) (fun S hS => by
      rcases Fin.exists_fin_two.1 ⟨S, rfl⟩ with h | h
      · exact absurd (by simp [h]) hS
      · rw [h]; exact hB)
  exact Fin.forall_fin_two.2 ⟨hA, hB⟩

/-- Each of the two rules has two productions. -/
theorem n_eq (R : Fin 2) : (skeleton.n R : ℝ) = 2 := by
  change ((Fintype.card (Fin 2) : ℕ) : ℝ) = 2
  norm_num

/-- The shares are a share vector. Here the shares on `A → ⟨B⟩ | ⟨A⟩⟨A⟩⟨B⟩`, `B → ε | ⟨A⟩⟨B⟩⁸` are
`(11/10, 9/10)` at `A` and `(3/2, 1/2)` at `B`. -/
theorem isShareVector_shares : skeleton.IsShareVector shares := by
  refine ⟨fun R p => ?_, fun R => ?_⟩
  · simp only [shares]; split_ifs <;> norm_num
  · rw [n_eq]
    change ∑ p : Fin 2, shares R p = 2
    rw [Fin.sum_univ_two]
    fin_cases R <;> norm_num [shares]

theorem shares_zero_zero : shares 0 (0 : Fin 2) = 11 / 10 := by norm_num [shares]
theorem shares_zero_one : shares 0 (1 : Fin 2) = 9 / 10 := by norm_num [shares]
theorem shares_one_zero : shares 1 (0 : Fin 2) = 3 / 2 := by norm_num [shares]
theorem shares_one_one : shares 1 (1 : Fin 2) = 1 / 2 := by norm_num [shares]

theorem prodCharge_zero_zero (γ : skeleton.ProdFun) (X : Fin 2 → ℝ) :
    skeleton.prodCharge γ X (R := 0) (0 : Fin 2) = γ 0 0 + X 1 := by
  simp [prodCharge]

theorem prodCharge_zero_one (γ : skeleton.ProdFun) (X : Fin 2 → ℝ) :
    skeleton.prodCharge γ X (R := 0) (1 : Fin 2) = γ 0 1 + 2 * X 0 + X 1 := by
  simp [prodCharge]; ring

theorem prodCharge_one_zero (γ : skeleton.ProdFun) (X : Fin 2 → ℝ) :
    skeleton.prodCharge γ X (R := 1) (0 : Fin 2) = γ 1 0 := by
  simp [prodCharge]

theorem prodCharge_one_one (γ : skeleton.ProdFun) (X : Fin 2 → ℝ) :
    skeleton.prodCharge γ X (R := 1) (1 : Fin 2) = γ 1 1 + X 0 + 8 * X 1 := by
  simp [prodCharge]; ring

/-- The charged operator at `A`. Here the shares on `A → ⟨B⟩ | ⟨A⟩⟨A⟩⟨B⟩`, `B → ε | ⟨A⟩⟨B⟩⁸` are
`(11/10, 9/10)` at `A` and `(3/2, 1/2)` at `B`.
-/
theorem chargedPhiAtShares_zero (γ : skeleton.ProdFun) (X : Fin 2 → ℝ) :
    skeleton.chargedPhiAtShares γ shares X 0 =
      2 / (11 / 10 * (γ 0 0 + X 1)⁻¹ + 9 / 10 * (γ 0 1 + 2 * X 0 + X 1)⁻¹) := by
  simp only [chargedPhiAtShares, n_eq]
  change 2 / ∑ p : Fin 2, _ = _
  rw [Fin.sum_univ_two, prodCharge_zero_zero, prodCharge_zero_one, shares_zero_zero,
    shares_zero_one]

/-- The charged operator at `B`. Here the shares on `A → ⟨B⟩ | ⟨A⟩⟨A⟩⟨B⟩`, `B → ε | ⟨A⟩⟨B⟩⁸` are
`(11/10, 9/10)` at `A` and `(3/2, 1/2)` at `B`.
-/
theorem chargedPhiAtShares_one (γ : skeleton.ProdFun) (X : Fin 2 → ℝ) :
    skeleton.chargedPhiAtShares γ shares X 1 =
      2 / (3 / 2 * (γ 1 0)⁻¹ + 1 / 2 * (γ 1 1 + X 0 + 8 * X 1)⁻¹) := by
  simp only [chargedPhiAtShares, n_eq]
  change 2 / ∑ p : Fin 2, _ = _
  rw [Fin.sum_univ_two, prodCharge_one_zero, prodCharge_one_one, shares_one_zero, shares_one_one]

/-- The mean matrix of the priced law, in the charges `a` of `A → ⟨B⟩`, `u` of `⟨A⟩⟨A⟩⟨B⟩`, `v` of
`⟨A⟩⟨B⟩⁸` and the solved charges `x` of `A`, `y` of `B`. Here, on `A → ⟨B⟩ | ⟨A⟩⟨A⟩⟨B⟩`, `B → ε |
⟨A⟩⟨B⟩⁸`, the shares are `(11/10, 9/10)` at `A` and `(3/2, 1/2)` at `B`. -/
noncomputable def meanMatrixForm (a u v x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![2 * (9 / 20 * (x / (u + 2 * x + y))),
     11 / 20 * (x / (a + y)) + 9 / 20 * (x / (u + 2 * x + y));
     1 / 4 * (y / (v + x + 8 * y)), 8 * (1 / 4 * (y / (v + x + 8 * y)))]

/-- The mean matrix at the solved charges. Here the shares on `A → ⟨B⟩ | ⟨A⟩⟨A⟩⟨B⟩`,
`B → ε | ⟨A⟩⟨B⟩⁸` are `(11/10, 9/10)` at `A` and `(3/2, 1/2)` at `B`. -/
theorem meanMatrix_eq (γ : skeleton.ProdFun) :
    skeleton.ceilingMeanMatrix γ shares =
      meanMatrixForm (γ 0 0) (γ 0 1) (γ 1 1) (skeleton.chargedLfp γ shares 0)
        (skeleton.chargedLfp γ shares 1) := by
  set X := skeleton.chargedLfp γ shares with hX
  have hent : ∀ R S, skeleton.ceilingMeanMatrix γ shares R S =
      shares R (0 : Fin 2) * X R / 2 / skeleton.prodCharge γ X (R := R) (0 : Fin 2) *
          (skeleton.mult R (0 : Fin 2) S : ℝ) +
        shares R (1 : Fin 2) * X R / 2 / skeleton.prodCharge γ X (R := R) (1 : Fin 2) *
          (skeleton.mult R (1 : Fin 2) S : ℝ) := by
    intro R S
    rw [ceilingMeanMatrix_apply]
    change ∑ p : Fin 2, _ = _
    rw [Fin.sum_univ_two]
    simp only [chargedPAtShares, n_eq, ← hX, ← div_div]
  have h00 : skeleton.ceilingMeanMatrix γ shares 0 0 =
      2 * (9 / 20 * (X 0 / (γ 0 1 + 2 * X 0 + X 1))) := by
    rw [hent, prodCharge_zero_zero, prodCharge_zero_one, shares_zero_zero,
    shares_zero_one]; simp; ring
  have h01 : skeleton.ceilingMeanMatrix γ shares 0 1 =
      11 / 20 * (X 0 / (γ 0 0 + X 1)) + 9 / 20 * (X 0 / (γ 0 1 + 2 * X 0 + X 1)) := by
    rw [hent, prodCharge_zero_zero, prodCharge_zero_one, shares_zero_zero,
    shares_zero_one]; simp; ring
  have h10 : skeleton.ceilingMeanMatrix γ shares 1 0 = 1 / 4 * (X 1 / (γ 1 1 + X 0 + 8 * X 1)) := by
    rw [hent, prodCharge_one_zero, prodCharge_one_one, shares_one_zero, shares_one_one]; simp; ring
  have h11 : skeleton.ceilingMeanMatrix γ shares 1 1 =
      8 * (1 / 4 * (X 1 / (γ 1 1 + X 0 + 8 * X 1))) := by
    rw [hent, prodCharge_one_zero, prodCharge_one_one, shares_one_zero, shares_one_one]; simp; ring
  ext R S
  fin_cases R <;> fin_cases S
  · exact h00
  · exact h01
  · exact h10
  · exact h11

/-- At a positive charge the two equations of the solved charges have a positive solution, `x` at
`A` and `y` at `B`, at which the mean matrix is read. Here the shares on `A → ⟨B⟩ | ⟨A⟩⟨A⟩⟨B⟩`,
`B → ε | ⟨A⟩⟨B⟩⁸` are `(11/10, 9/10)` at `A` and `(3/2, 1/2)` at `B`. -/
theorem exists_solvedCharge_meanMatrix_eq {γ : skeleton.ProdFun}
    (hγ : skeleton.IsPositiveCharge γ) :
    ∃ x y : ℝ, 0 < x ∧ 0 < y ∧
      x * (11 / 20 / (γ 0 0 + y) + 9 / 20 / (γ 0 1 + 2 * x + y)) = 1 ∧
      y * (3 / 4 / γ 1 0 + 1 / 4 / (γ 1 1 + x + 8 * y)) = 1 ∧
      skeleton.ceilingMeanMatrix γ shares = meanMatrixForm (γ 0 0) (γ 0 1) (γ 1 1) x y := by
  have hfp := ChargedLfp.isNonnegFixedPoint_chargedLfp hγ isShareVector_shares.1 productive
  have hx := chargedLfp_pos_of_fixedPoint hγ isShareVector_shares.isClosedShare hfp
  set X := skeleton.chargedLfp γ shares with hX
  have h0 := hx 0
  have h1 := hx 1
  have g00 := hγ 0 (0 : Fin 2)
  have g01 := hγ 0 (1 : Fin 2)
  have g10 := hγ 1 (0 : Fin 2)
  have g11 := hγ 1 (1 : Fin 2)
  refine ⟨X 0, X 1, h0, h1, ?_, ?_, meanMatrix_eq γ⟩
  · have h := hfp.2 0
    rw [chargedPhiAtShares_zero, div_eq_iff (by positivity)] at h
    linear_combination (-1 / 2) * h
  · have h := hfp.2 1
    rw [chargedPhiAtShares_one, div_eq_iff (by positivity)] at h
    linear_combination (-1 / 2) * h

/-- At a positive charge the mean matrix is read at any positive solution `x`, `y` of the two
equations of the solved charges. Here the shares on `A → ⟨B⟩ | ⟨A⟩⟨A⟩⟨B⟩`, `B → ε | ⟨A⟩⟨B⟩⁸` are
`(11/10, 9/10)` at `A` and `(3/2, 1/2)` at `B`.
-/
theorem meanMatrix_of_solution {γ : skeleton.ProdFun} (hγ : skeleton.IsPositiveCharge γ) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y)
    (e1 : x * (11 / 20 / (γ 0 0 + y) + 9 / 20 / (γ 0 1 + 2 * x + y)) = 1)
    (e2 : y * (3 / 4 / γ 1 0 + 1 / 4 / (γ 1 1 + x + 8 * y)) = 1) :
    skeleton.ceilingMeanMatrix γ shares = meanMatrixForm (γ 0 0) (γ 0 1) (γ 1 1) x y := by
  have g00 := hγ 0 (0 : Fin 2)
  have g01 := hγ 0 (1 : Fin 2)
  have g10 := hγ 1 (0 : Fin 2)
  have g11 := hγ 1 (1 : Fin 2)
  have hfix : skeleton.IsNonnegFixedPoint γ shares ![x, y] := by
    refine ⟨Fin.forall_fin_two.2 ⟨by simpa using hx.le, by simpa using hy.le⟩,
      Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · rw [chargedPhiAtShares_zero]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [div_eq_iff (by positivity)]
      linear_combination (-2) * e1
    · rw [chargedPhiAtShares_one]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [div_eq_iff (by positivity)]
      linear_combination (-2) * e2
  have hX := ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint hγ isShareVector_shares.1 hfix
  rw [meanMatrix_eq, hX]
  simp

/-! ### The radius of `!![2p, 1; q, 8q]` -/

/-- A radius bound from above, by a test vector: for `p, q ≥ 0` with `2p < c` and
`q ≤ (c − 2p)(c − 8q)`, the radius of `!![2p, 1; q, 8q]` is at most `c`. -/
theorem radius_le {p q c : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpc : 2 * p < c)
    (h : q ≤ (c - 2 * p) * (c - 8 * q)) :
    Matrix.realRadius !![2 * p, 1; q, 8 * q] ≤ c := by
  have hc : 0 < c := by linarith
  refine Matrix.realRadius_le_of_mulVec_le (v := ![1, c - 2 * p]) ?_ ?_ hc.le ?_
  · intro i j; fin_cases i <;> fin_cases j <;> simp [hp, hq]
  · intro i; fin_cases i
    · simp
    · simp [hpc]
  · intro i; fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · have h1 : q + 8 * q * (c - 2 * p) ≤ c * (c - 2 * p) := by nlinarith
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1

/-- A radius bound from below, by a test vector: for `p, q, c ≥ 0` with `2p < c` and
`(c − 2p)(c − 8q) ≤ q`, the radius of `!![2p, 1; q, 8q]` is at least `c`. -/
theorem le_radius {p q c : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hc : 0 ≤ c) (hpc : 2 * p < c)
    (h : (c - 2 * p) * (c - 8 * q) ≤ q) :
    c ≤ Matrix.realRadius !![2 * p, 1; q, 8 * q] := by
  refine Matrix.le_realRadius_of_le_mulVec (v := ![1, c - 2 * p]) ?_ ?_ hc ?_
  · intro i j; fin_cases i <;> fin_cases j <;> simp [hp, hq]
  · intro i; fin_cases i
    · simp
    · simp [hpc]
  · intro i; fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · have h1 : c * (c - 2 * p) ≤ q + 8 * q * (c - 2 * p) := by nlinarith
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1

/-- The criterion of `radius_le` is monotone in the two entries: if it holds at `P ≥ p`, `Q ≥ q`
with `2P < c` and `8Q < c`, it holds at `p`, `q`. -/
theorem criterion_mono {p q P Q c : ℝ} (hpP : p ≤ P) (hqQ : q ≤ Q) (hP : 2 * P < c)
    (hQ : 8 * Q < c) (h : Q ≤ (c - 2 * P) * (c - 8 * Q)) :
    q ≤ (c - 2 * p) * (c - 8 * q) ∧ 2 * p < c := by
  have h1 : c - 2 * P ≤ c - 2 * p := by linarith
  have h2 : c - 8 * Q ≤ c - 8 * q := by linarith
  have := mul_le_mul h1 h2 (by linarith) (by linarith)
  exact ⟨by linarith, by linarith⟩

/-! ### The entries along the solve -/

section Reals
variable {x y a u b v : ℝ} (hx : 0 < x) (hy : 0 < y) (ha : 0 < a) (hu : 0 < u) (hb : 0 < b)
  (hv : 0 < v) (e1 : x * (11 / 20 / (a + y) + 9 / 20 / (u + 2 * x + y)) = 1)
  (e2 : y * (3 / 4 / b + 1 / 4 / (v + x + 8 * y)) = 1)
include hx hy ha hu hb hv e1 e2

/-- The rows sum to one, and the elementary bounds. Here `a`, `u`, `b`, `v`, the charges of
`A → ⟨B⟩`, `⟨A⟩⟨A⟩⟨B⟩`, `B → ε`, `⟨A⟩⟨B⟩⁸`, are positive, and `x`, `y` is a positive solution of the
two solved-charge equations. -/
theorem row_sums_and_bounds :
    11 / 20 * (x / (a + y)) + 9 / 20 * (x / (u + 2 * x + y)) = 1 ∧
    3 / 4 * (y / b) + 1 / 4 * (y / (v + x + 8 * y)) = 1 ∧
    0 < x / (u + 2 * x + y) ∧ x / (u + 2 * x + y) ≤ 1 / 2 ∧
    0 < y / (v + x + 8 * y) ∧ y / (v + x + 8 * y) ≤ 1 / 8 ∧
    0 < x / (a + y) ∧ 0 < y / b := by
  have hA : 0 < u + 2 * x + y := by linarith
  have hB : 0 < v + x + 8 * y := by linarith
  have hD : 0 < a + y := by linarith
  refine ⟨by linear_combination e1, by linear_combination e2, by positivity, ?_, by positivity,
    ?_, by positivity, by positivity⟩
  · rw [div_le_iff₀ hA]; linarith
  · rw [div_le_iff₀ hB]; linarith

/-- The charge of `A → ⟨B⟩` at least `100` times that of `B → ε`: the criterion of `radius_le` holds
at `23/50`. Here `a`, `u`, `b`, `v`, the charges of `A → ⟨B⟩`, `⟨A⟩⟨A⟩⟨B⟩`, `B → ε`, `⟨A⟩⟨B⟩⁸`, are
positive, and `x`, `y` is a positive solution of the two solved-charge equations. -/
theorem criterion_of_le_left (h : 100 * b ≤ a) :
    1 / 4 * (y / (v + x + 8 * y)) ≤
        (23 / 50 - 2 * (9 / 20 * (x / (u + 2 * x + y)))) *
          (23 / 50 - 8 * (1 / 4 * (y / (v + x + 8 * y)))) ∧
      2 * (9 / 20 * (x / (u + 2 * x + y))) < 23 / 50 := by
  obtain ⟨r1, r2, p0, p1, q0, q1, d0, f0⟩ := row_sums_and_bounds hx hy ha hu hb hv e1 e2
  have hB : 0 < v + x + 8 * y := by linarith
  have hD : 0 < a + y := by linarith
  have hxa : 31 / 22 * (a + y) ≤ x := by
    have : 31 / 22 ≤ x / (a + y) := by linarith
    rwa [le_div_iff₀ hD] at this
  have hyb : y ≤ 4 / 3 * b := by
    have : y / b ≤ 4 / 3 := by linarith
    rwa [div_le_iff₀ hb] at this
  have hq : y / (v + x + 8 * y) ≤ 1 / 100 := by
    rw [div_le_iff₀ hB]; linarith
  exact criterion_mono (P := 9 / 40) (Q := 1 / 400) (by linarith) (by linarith) (by norm_num)
    (by norm_num) (by norm_num)

/-- The charge of `B → ε` at least `100` times that of `A → ⟨B⟩`: the criterion of `radius_le` holds
at `23/50`. Here `a`, `u`, `b`, `v`, the charges of `A → ⟨B⟩`, `⟨A⟩⟨A⟩⟨B⟩`, `B → ε`, `⟨A⟩⟨B⟩⁸`, are
positive, and `x`, `y` is a positive solution of the two solved-charge equations. -/
theorem criterion_of_le_right (h : 100 * a ≤ b) :
    1 / 4 * (y / (v + x + 8 * y)) ≤
        (23 / 50 - 2 * (9 / 20 * (x / (u + 2 * x + y)))) *
          (23 / 50 - 8 * (1 / 4 * (y / (v + x + 8 * y)))) ∧
      2 * (9 / 20 * (x / (u + 2 * x + y))) < 23 / 50 := by
  obtain ⟨r1, r2, p0, p1, q0, q1, d0, f0⟩ := row_sums_and_bounds hx hy ha hu hb hv e1 e2
  have hA : 0 < u + 2 * x + y := by linarith
  have hB : 0 < v + x + 8 * y := by linarith
  have hA' : 0 < 2 * x + y := by linarith
  have hB' : 0 < x + 8 * y := by linarith
  have hD : 0 < a + y := by linarith
  have hby : 31 / 24 * b ≤ y := by
    have : 31 / 24 ≤ y / b := by linarith
    rwa [le_div_iff₀ hb] at this
  have hxy : x ≤ 2 * y := by
    have : x / (a + y) ≤ 20 / 11 := by linarith
    rw [div_le_iff₀ hD] at this
    linarith
  have hpP : x / (u + 2 * x + y) ≤ x / (2 * x + y) :=
    div_le_div_of_nonneg_left hx.le hA' (by linarith)
  have hqQ : y / (v + x + 8 * y) ≤ y / (x + 8 * y) :=
    div_le_div_of_nonneg_left hy.le hB' (by linarith)
  have hP2 : x / (2 * x + y) ≤ 1 / 2 := by rw [div_le_iff₀ hA']; linarith
  have hQ8 : y / (x + 8 * y) ≤ 1 / 8 := by rw [div_le_iff₀ hB']; linarith
  have hpoly : 0 ≤ (1 / 50 * x + 23 / 50 * y) * (23 / 50 * x + 42 / 25 * y)
      - 1 / 4 * y * (2 * x + y) := by
    nlinarith [mul_nonneg hy.le (sub_nonneg.2 hxy), sq_nonneg x, sq_nonneg y]
  have hmain : 1 / 4 * (y / (x + 8 * y)) ≤
      (23 / 50 - 2 * (9 / 20 * (x / (2 * x + y)))) *
        (23 / 50 - 8 * (1 / 4 * (y / (x + 8 * y)))) := by
    have e3 : 23 / 50 - 2 * (9 / 20 * (x / (2 * x + y))) =
        (1 / 50 * x + 23 / 50 * y) / (2 * x + y) := by field_simp; ring
    have e4 : 23 / 50 - 8 * (1 / 4 * (y / (x + 8 * y))) =
        (23 / 50 * x + 42 / 25 * y) / (x + 8 * y) := by field_simp; ring
    have e5 : 1 / 4 * (y / (x + 8 * y)) =
        1 / 4 * y * (2 * x + y) / ((2 * x + y) * (x + 8 * y)) := by
      field_simp
    rw [e3, e4, e5, div_mul_div_comm, div_le_div_iff_of_pos_right (mul_pos hA' hB')]
    linarith
  exact criterion_mono (P := 9 / 20 * (x / (2 * x + y))) (Q := 1 / 4 * (y / (x + 8 * y)))
    (by linarith) (by linarith) (by linarith) (by linarith) hmain

/-- The charge of `⟨A⟩⟨A⟩⟨B⟩` at least `100` times the sum of the charges of `A → ⟨B⟩` and `B → ε`:
the criterion of `radius_le` holds at `23/50`. Here `a`, `u`, `b`, `v`, the charges of `A → ⟨B⟩`,
`⟨A⟩⟨A⟩⟨B⟩`, `B → ε`, `⟨A⟩⟨B⟩⁸`, are positive, and `x`, `y` is a positive solution of the two
solved-charge equations. -/
theorem criterion_of_add_le (h : 100 * (a + b) ≤ u) :
    1 / 4 * (y / (v + x + 8 * y)) ≤
        (23 / 50 - 2 * (9 / 20 * (x / (u + 2 * x + y)))) *
          (23 / 50 - 8 * (1 / 4 * (y / (v + x + 8 * y)))) ∧
      2 * (9 / 20 * (x / (u + 2 * x + y))) < 23 / 50 := by
  obtain ⟨r1, r2, p0, p1, q0, q1, d0, f0⟩ := row_sums_and_bounds hx hy ha hu hb hv e1 e2
  have hA : 0 < u + 2 * x + y := by linarith
  have hD : 0 < a + y := by linarith
  have hyb : y ≤ 4 / 3 * b := by
    have : y / b ≤ 4 / 3 := by linarith
    rwa [div_le_iff₀ hb] at this
  have hxa : x ≤ 20 / 11 * (a + y) := by
    have : x / (a + y) ≤ 20 / 11 := by linarith
    rwa [div_le_iff₀ hD] at this
  have hp : x / (u + 2 * x + y) ≤ 1 / 20 := by
    rw [div_le_iff₀ hA]; linarith
  exact criterion_mono (P := 9 / 400) (Q := 1 / 32) (by linarith) (by linarith) (by norm_num)
    (by norm_num) (by norm_num)

/-- The charge of `⟨A⟩⟨B⟩⁸` at least `100` times that of `B → ε`: the criterion of `radius_le` holds
at `23/50`. Here `a`, `u`, `b`, `v`, the charges of `A → ⟨B⟩`, `⟨A⟩⟨A⟩⟨B⟩`, `B → ε`, `⟨A⟩⟨B⟩⁸`, are
positive, and `x`, `y` is a positive solution of the two solved-charge equations. -/
theorem criterion_of_le_branching (h : 100 * b ≤ v) :
    1 / 4 * (y / (v + x + 8 * y)) ≤
        (23 / 50 - 2 * (9 / 20 * (x / (u + 2 * x + y)))) *
          (23 / 50 - 8 * (1 / 4 * (y / (v + x + 8 * y)))) ∧
      2 * (9 / 20 * (x / (u + 2 * x + y))) < 23 / 50 := by
  obtain ⟨r1, r2, p0, p1, q0, q1, d0, f0⟩ := row_sums_and_bounds hx hy ha hu hb hv e1 e2
  have hB : 0 < v + x + 8 * y := by linarith
  have hyb : y ≤ 4 / 3 * b := by
    have : y / b ≤ 4 / 3 := by linarith
    rwa [div_le_iff₀ hb] at this
  have hq : y / (v + x + 8 * y) ≤ 1 / 75 := by
    rw [div_le_iff₀ hB]; linarith
  exact criterion_mono (P := 9 / 40) (Q := 1 / 300) (by linarith) (by linarith) (by norm_num)
    (by norm_num) (by norm_num)

/-- The charges of `A → ⟨B⟩` and `B → ε` at `g` times `157/320` and `783/5120`, the two branching
charges at most `g/100`: the criterion of `le_radius` at `93/200`. Here `a`, `u`, `b`, `v`, the
charges of `A → ⟨B⟩`, `⟨A⟩⟨A⟩⟨B⟩`, `B → ε`, `⟨A⟩⟨B⟩⁸`, are positive, and `x`, `y` is a positive
solution of the two solved-charge equations. -/
theorem le_criterion_of_peakMask {g : ℝ} (haA : a = g * (157 / 320))
    (hbB : b = g * (783 / 5120)) (hug : u ≤ g / 100) (hvg : v ≤ g / 100) :
    (93 / 200 - 2 * (9 / 20 * (x / (u + 2 * x + y)))) *
        (93 / 200 - 8 * (1 / 4 * (y / (v + x + 8 * y)))) ≤ 1 / 4 * (y / (v + x + 8 * y)) ∧
      2 * (9 / 20 * (x / (u + 2 * x + y))) < 93 / 200 := by
  obtain ⟨r1, r2, p0, p1, q0, q1, d0, f0⟩ := row_sums_and_bounds hx hy ha hu hb hv e1 e2
  have hA : 0 < u + 2 * x + y := by linarith
  have hB : 0 < v + x + 8 * y := by linarith
  have hD : 0 < a + y := by linarith
  have hyb : y ≤ 4 / 3 * b := by
    have : y / b ≤ 4 / 3 := by linarith
    rwa [div_le_iff₀ hb] at this
  have hby : 31 / 24 * b ≤ y := by
    have : 31 / 24 ≤ y / b := by linarith
    rwa [le_div_iff₀ hb] at this
  have hxa : 31 / 22 * (a + y) ≤ x := by
    have : 31 / 22 ≤ x / (a + y) := by linarith
    rwa [le_div_iff₀ hD] at this
  have hp : 9 / 20 ≤ x / (u + 2 * x + y) := by
    rw [le_div_iff₀ hA]; linarith
  have hxa2 : x ≤ 29 / 20 * (a + y) := by
    have : x / (a + y) ≤ 29 / 20 := by linarith
    rwa [div_le_iff₀ hD] at this
  have hq : 19 / 250 ≤ y / (v + x + 8 * y) := by
    rw [le_div_iff₀ hB]; linarith
  have h1 : 93 / 200 - 2 * (9 / 20 * (x / (u + 2 * x + y))) ≤ 12 / 200 := by linarith
  have h2 : 93 / 200 - 8 * (1 / 4 * (y / (v + x + 8 * y))) ≤ 313 / 1000 := by linarith
  have := mul_le_mul h1 h2 (by linarith) (by norm_num)
  exact ⟨by linarith, by linarith⟩

end Reals

/-! ### The ceiling and the corners -/

/-- The radius is at most `23/50` at every positive charge in one of four regions: the charge of `A
→ ⟨B⟩` or of `B → ε` at least `100` times the other, that of `⟨A⟩⟨A⟩⟨B⟩` at least `100` times their
sum, or that of `⟨A⟩⟨B⟩⁸` at least `100` times that of `B → ε`. Here, on `A → ⟨B⟩ | ⟨A⟩⟨A⟩⟨B⟩`, `B →
ε | ⟨A⟩⟨B⟩⁸`, the shares are `(11/10, 9/10)` at `A` and `(3/2, 1/2)` at `B`. -/
theorem radius_le_of_separated {γ : skeleton.ProdFun} (hγ : skeleton.IsPositiveCharge γ)
    (h : 100 * γ 1 0 ≤ γ 0 0 ∨ 100 * γ 0 0 ≤ γ 1 0 ∨ 100 * (γ 0 0 + γ 1 0) ≤ γ 0 1 ∨
      100 * γ 1 0 ≤ γ 1 1) :
    (skeleton.ceilingMeanMatrix γ shares).realRadius ≤ 23 / 50 := by
  obtain ⟨x, y, hx, hy, e1, e2, hM⟩ := exists_solvedCharge_meanMatrix_eq hγ
  have g00 := hγ 0 (0 : Fin 2)
  have g01 := hγ 0 (1 : Fin 2)
  have g10 := hγ 1 (0 : Fin 2)
  have g11 := hγ 1 (1 : Fin 2)
  obtain ⟨r1, -, p0, -, q0, -, -, -⟩ := row_sums_and_bounds hx hy g00 g01 g10 g11 e1 e2
  have hcrit : 1 / 4 * (y / (γ 1 1 + x + 8 * y)) ≤
        (23 / 50 - 2 * (9 / 20 * (x / (γ 0 1 + 2 * x + y)))) *
          (23 / 50 - 8 * (1 / 4 * (y / (γ 1 1 + x + 8 * y)))) ∧
      2 * (9 / 20 * (x / (γ 0 1 + 2 * x + y))) < 23 / 50 := by
    rcases h with h | h | h | h
    · exact criterion_of_le_left hx hy g00 g01 g10 g11 e1 e2 h
    · exact criterion_of_le_right hx hy g00 g01 g10 g11 e1 e2 h
    · exact criterion_of_add_le hx hy g00 g01 g10 g11 e1 e2 h
    · exact criterion_of_le_branching hx hy g00 g01 g10 g11 e1 e2 h
  rw [hM, meanMatrixForm, r1]
  exact radius_le (by positivity) (by positivity) hcrit.2 hcrit.1

/-- The charge at which the radius is `≥ 93/200`: `157/320` on `A → ⟨B⟩`, `783/5120` on `B → ε`,
`1/100` on the two branching productions. Its solved charges are `1` at `A` and `1/5` at `B`. -/
noncomputable def peak : skeleton.ProdFun := fun R p =>
  if R = 0 then (if p = 0 then 157 / 320 else 1 / 100) else (if p = 0 then 783 / 5120 else 1 / 100)

/-- The charge `peak` on `A → ⟨B⟩ | ⟨A⟩⟨A⟩⟨B⟩`, `B → ε | ⟨A⟩⟨B⟩⁸` is positive. -/
theorem peak_pos : skeleton.IsPositiveCharge peak := fun R p => by
  simp only [peak]; split_ifs <;> norm_num

/-- **The radius at the charge `peak` is at least `93/200`.** Here the shares on
`A → ⟨B⟩ | ⟨A⟩⟨A⟩⟨B⟩`, `B → ε | ⟨A⟩⟨B⟩⁸` are `(11/10, 9/10)` at `A` and `(3/2, 1/2)` at `B`. -/
theorem peak_radius : (93 : ℝ) / 200 ≤ (skeleton.ceilingMeanMatrix peak shares).realRadius := by
  have k00 : peak 0 (0 : Fin 2) = 157 / 320 := by norm_num [peak]
  have k01 : peak 0 (1 : Fin 2) = 1 / 100 := by norm_num [peak]
  have k10 : peak 1 (0 : Fin 2) = 783 / 5120 := by norm_num [peak]
  have k11 : peak 1 (1 : Fin 2) = 1 / 100 := by norm_num [peak]
  have e1 : (1 : ℝ) * (11 / 20 / (peak 0 0 + 1 / 5) + 9 / 20 / (peak 0 1 + 2 * 1 + 1 / 5)) = 1 := by
    rw [k00, k01]; norm_num
  have e2 : (1 / 5 : ℝ) * (3 / 4 / peak 1 0 + 1 / 4 / (peak 1 1 + 1 + 8 * (1 / 5))) = 1 := by
    rw [k10, k11]; norm_num
  rw [meanMatrix_of_solution peak_pos one_pos (by norm_num) e1 e2, k00, k01, k11]
  have hm : meanMatrixForm (157 / 320) (1 / 100) (1 / 100) 1 (1 / 5) =
      !![2 * (45 / 221), 1; 5 / 261, 8 * (5 / 261)] := by
    unfold meanMatrixForm
    norm_num
  rw [hm]
  exact le_radius (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **The ceiling is at least `93/200`**, on `A → ⟨B⟩ | ⟨A⟩⟨A⟩⟨B⟩`, `B → ε | ⟨A⟩⟨B⟩⁸`. Here the
shares are `(11/10, 9/10)` at `A` and `(3/2, 1/2)` at `B`. -/
theorem le_ceilingConst : (93 : ℝ) / 200 ≤ skeleton.ceilingConst shares :=
  peak_radius.trans
    ((ChargeCeilingBound.chargeCeiling skeleton productive shares isShareVector_shares).1 peak
      peak_pos)

/-- **Every corner is below the ceiling** (`le_ceilingConst`). Along any family of positive charges
on which the ratio of the charges of `A → ⟨B⟩` and `B → ε` tends to infinity or to zero, the radius
is eventually at most `23/50`. Every limit in which the ratio of every two of the four charges tends
to zero or to infinity is of this kind. Here, on `A → ⟨B⟩ | ⟨A⟩⟨A⟩⟨B⟩`, `B → ε | ⟨A⟩⟨B⟩⁸`, the
shares are `(11/10, 9/10)` at `A` and `(3/2, 1/2)` at `B`. -/
theorem eventually_radius_le_corner {ι : Type*} {l : Filter ι} (γ : ι → skeleton.ProdFun)
    (hγ : ∀ i, skeleton.IsPositiveCharge (γ i))
    (h : Tendsto (fun i => γ i 0 0 / γ i 1 0) l atTop ∨
      Tendsto (fun i => γ i 1 0 / γ i 0 0) l atTop) :
    ∀ᶠ i in l, (skeleton.ceilingMeanMatrix (γ i) shares).realRadius ≤ 23 / 50 := by
  rcases h with h | h
  · filter_upwards [h.eventually_ge_atTop 100] with i hi
    refine radius_le_of_separated (hγ i) (Or.inl ?_)
    rwa [le_div_iff₀ (hγ i 1 (0 : Fin 2))] at hi
  · filter_upwards [h.eventually_ge_atTop 100] with i hi
    refine radius_le_of_separated (hγ i) (Or.inr (Or.inl ?_))
    rwa [le_div_iff₀ (hγ i 0 (0 : Fin 2))] at hi

/-- The charge `peak` with the charges of `A → ⟨B⟩` and `B → ε` multiplied by `g`. -/
noncomputable def peakMask (g : ℝ) : skeleton.ProdFun := fun R p =>
  if p = 0 then g * peak R p else peak R p

/-- **Two charges raised together, at the ratio of `peak`**: at the charge `peak` with the charges
of `A → ⟨B⟩` and `B → ε` multiplied by `g`, the radius is at least `93/200`, for every `g ≥ 1`. Here
the shares on `A → ⟨B⟩ | ⟨A⟩⟨A⟩⟨B⟩`, `B → ε | ⟨A⟩⟨B⟩⁸` are `(11/10, 9/10)` at `A` and `(3/2, 1/2)`
at `B`. -/
theorem le_radius_peakMask {g : ℝ} (hg : 1 ≤ g) :
    (93 : ℝ) / 200 ≤ (skeleton.ceilingMeanMatrix (peakMask g) shares).realRadius := by
  have hg0 : 0 < g := by linarith
  have k00 : peakMask g 0 (0 : Fin 2) = g * (157 / 320) := by norm_num [peakMask, peak]
  have k01 : peakMask g 0 (1 : Fin 2) = 1 / 100 := by norm_num [peakMask, peak]
  have k10 : peakMask g 1 (0 : Fin 2) = g * (783 / 5120) := by norm_num [peakMask, peak]
  have k11 : peakMask g 1 (1 : Fin 2) = 1 / 100 := by norm_num [peakMask, peak]
  have hpos : skeleton.IsPositiveCharge (peakMask g) := by
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · rw [k00]; positivity
    · rw [k01]; norm_num
    · rw [k10]; positivity
    · rw [k11]; norm_num
  obtain ⟨x, y, hx, hy, e1, e2, hM⟩ := exists_solvedCharge_meanMatrix_eq hpos
  have g00 := hpos 0 (0 : Fin 2)
  have g01 := hpos 0 (1 : Fin 2)
  have g10 := hpos 1 (0 : Fin 2)
  have g11 := hpos 1 (1 : Fin 2)
  obtain ⟨r1, -, p0, -, q0, -, -, -⟩ := row_sums_and_bounds hx hy g00 g01 g10 g11 e1 e2
  have hc := le_criterion_of_peakMask hx hy g00 g01 g10 g11 e1 e2 k00 k10
    (by rw [k01]; linarith) (by rw [k11]; linarith)
  rw [hM, meanMatrixForm, r1]
  exact le_radius (by positivity) (by positivity) (by norm_num) hc.2 hc.1

/-- **Surcharging a set of productions by one factor.** Fix a positive charge and a non-empty set of
productions that does not contain both `A → ⟨B⟩` and `B → ε`. Multiply the charges on the set by
`g`, the others held: for all large `g` the radius is at most `23/50`. Here, on `A → ⟨B⟩ |
⟨A⟩⟨A⟩⟨B⟩`, `B → ε | ⟨A⟩⟨B⟩⁸`, the shares are `(11/10, 9/10)` at `A` and `(3/2, 1/2)` at `B`. -/
theorem eventually_radius_le_masked {γ : skeleton.ProdFun} (hγ : skeleton.IsPositiveCharge γ)
    (mask : Fin 2 → Fin 2 → Prop) [∀ R p, Decidable (mask R p)] (hne : ∃ R p, mask R p)
    (hnot : ¬(mask 0 0 ∧ mask 1 0)) :
    ∀ᶠ g : ℝ in atTop,
      (skeleton.ceilingMeanMatrix (fun R p => if mask R p then g * γ R p else γ R p)
        shares).realRadius ≤ 23 / 50 := by
  have g00 := hγ 0 (0 : Fin 2)
  have g01 := hγ 0 (1 : Fin 2)
  have g10 := hγ 1 (0 : Fin 2)
  have g11 := hγ 1 (1 : Fin 2)
  filter_upwards [eventually_ge_atTop (100 * γ 1 0 / γ 0 0),
    eventually_ge_atTop (100 * γ 0 0 / γ 1 0),
    eventually_ge_atTop (100 * (γ 0 0 + γ 1 0) / γ 0 1),
    eventually_ge_atTop (100 * γ 1 0 / γ 1 1), eventually_gt_atTop 0] with g h1 h2 h3 h4 hg
  rw [div_le_iff₀ g00] at h1
  rw [div_le_iff₀ g10] at h2
  rw [div_le_iff₀ g01] at h3
  rw [div_le_iff₀ g11] at h4
  have hpos : skeleton.IsPositiveCharge (fun R p => if mask R p then g * γ R p else γ R p) := by
    intro R p
    change 0 < if mask R p then g * γ R p else γ R p
    split_ifs
    · exact mul_pos hg (hγ R p)
    · exact hγ R p
  refine radius_le_of_separated hpos ?_
  by_cases h00 : mask 0 0
  · have h10 : ¬mask 1 0 := fun h => hnot ⟨h00, h⟩
    left
    rw [if_pos h00, if_neg h10]
    exact h1
  · by_cases h10 : mask 1 0
    · right; left
      rw [if_neg h00, if_pos h10]
      exact h2
    · by_cases h01 : mask 0 1
      · right; right; left
        rw [if_neg h00, if_neg h10, if_pos h01]
        exact h3
      · have h11 : mask 1 1 := by
          obtain ⟨R, p, h⟩ := hne
          fin_cases R <;> fin_cases p
          · exact absurd h h00
          · exact absurd h h01
          · exact absurd h h10
          · exact h
        right; right; right
        rw [if_neg h10, if_pos h11]
        exact h4

/-- The skeleton `A → ⟨B⟩ | ⟨A⟩⟨A⟩⟨B⟩`, `B → ε | ⟨A⟩⟨B⟩⁸` is an admissible grammar at `A`, at every
positive charge. -/
theorem isAdmissibleGrammar {γ : skeleton.ProdFun} (hγ : skeleton.IsPositiveCharge γ) :
    skeleton.IsAdmissibleGrammar 0 γ where
  preconditioned := Fin.forall_fin_two.2
    ⟨(reach_iff_eq_or_reach skeleton).2 (Or.inl rfl),
     (reach_iff_eq_or_reach skeleton).2
        (Or.inr (Relation.TransGen.single ⟨(0 : Fin 2), by decide⟩))⟩
  productive := productive
  activeCharge := fun R _ p => hγ R p

/-- The charge with `a` on `A → ⟨B⟩`, `783/5120` on `B → ε`, `u`, `v` on the branching ones. -/
noncomputable def line (a u v : ℝ) : skeleton.ProdFun := fun R p =>
  if R = 0 then (if p = 0 then a else u) else (if p = 0 then 783 / 5120 else v)

/-- The charge `line a u v` on `A → ⟨B⟩ | ⟨A⟩⟨A⟩⟨B⟩`, `B → ε | ⟨A⟩⟨B⟩⁸` is positive at positive `a`,
`u`, `v`. -/
theorem line_pos {a u v : ℝ} (ha : 0 < a) (hu : 0 < u) (hv : 0 < v) :
    skeleton.IsPositiveCharge (line a u v) := fun R p => by
  simp only [line]; split_ifs <;> first | assumption | norm_num

/-- **An interior peak.** Hold `783/5120` on `B → ε` and any positive charges at most `1/100` on the
two branching productions, and move the charge `a` of `A → ⟨B⟩` alone. The radius is at least
`93/200` at `a = 157/320`, and at most `23/50` at every `a > 0` at least `100` times, or at most a
hundredth of, the charge of `B → ε`. Here the shares on `A → ⟨B⟩ | ⟨A⟩⟨A⟩⟨B⟩`, `B → ε | ⟨A⟩⟨B⟩⁸` are
`(11/10, 9/10)` at `A` and `(3/2, 1/2)` at `B`. -/
theorem radius_line_interior_peak {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hu1 : u ≤ 1 / 100)
    (hv1 : v ≤ 1 / 100) :
    (93 : ℝ) / 200 ≤ (skeleton.ceilingMeanMatrix (line (157 / 320) u v) shares).realRadius ∧
    ∀ a : ℝ, 0 < a → (100 * (783 / 5120) ≤ a ∨ 100 * a ≤ 783 / 5120) →
      (skeleton.ceilingMeanMatrix (line a u v) shares).realRadius ≤ 23 / 50 := by
  constructor
  · have hpos := line_pos (a := 157 / 320) (by norm_num) hu hv
    have k00 : line (157 / 320) u v 0 (0 : Fin 2) = 1 * (157 / 320) := by simp [line]
    have k01 : line (157 / 320) u v 0 (1 : Fin 2) = u := by simp [line]
    have k10 : line (157 / 320) u v 1 (0 : Fin 2) = 1 * (783 / 5120) := by simp [line]
    have k11 : line (157 / 320) u v 1 (1 : Fin 2) = v := by simp [line]
    obtain ⟨x, y, hx, hy, e1, e2, hM⟩ := exists_solvedCharge_meanMatrix_eq hpos
    have g00 := hpos 0 (0 : Fin 2)
    have g01 := hpos 0 (1 : Fin 2)
    have g10 := hpos 1 (0 : Fin 2)
    have g11 := hpos 1 (1 : Fin 2)
    obtain ⟨r1, -, p0, -, q0, -, -, -⟩ := row_sums_and_bounds hx hy g00 g01 g10 g11 e1 e2
    have hc := le_criterion_of_peakMask hx hy g00 g01 g10 g11 e1 e2 k00 k10
      (by rw [k01]; linarith) (by rw [k11]; linarith)
    rw [hM, meanMatrixForm, r1]
    exact le_radius (by positivity) (by positivity) (by norm_num) hc.2 hc.1
  · intro a ha h
    have k00 : line a u v 0 (0 : Fin 2) = a := by simp [line]
    have k10 : line a u v 1 (0 : Fin 2) = 783 / 5120 := by simp [line]
    refine radius_le_of_separated (line_pos ha hu hv) ?_
    rw [k00, k10]
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

end CeilingCornerWitness

end PricedGrammars
