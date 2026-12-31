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
# A charge ceiling that no single ray of charges approaches

On `A → ⟨A⟩⟨B⟩ | ε`, `B → ⟨A⟩ | ε`, at the shares `(3/4, 5/4)` at `A` and `(8/5, 2/5)` at `B`, the
charge ceiling is `1/2`. Raise the charges steadily, along `γ + g·d` with `γ` a positive charge, `d`
nonnegative and `g ≥ 0`: the spectral radius of the pricing output's mean matrix stays below `1/2`
by an amount that depends on the ray only. With the two referencing productions charged `1`, raise
the charge of `A → ε` to `t > 4` and that of `B → ε` to `t²` or more: the radius is at least
`1/2 − 2/t`.

## Main definitions

* `CeilingRayWitness.skeleton`, `CeilingRayWitness.shares` — the skeleton and the share vector.

## Main results

* `CeilingRayWitness.ceilingConst_eq` — the ceiling is `1/2`.
* `CeilingRayWitness.exists_radius_le_along_ray` — along every ray the radius is at most `1/2 − ε`
  for some `ε > 0` that depends on the ray.
* `CeilingRayWitness.le_radius_of_sq_le` — with both referencing productions charged `1`, the charge
  of `A → ε` equal to `t > 4` and that of `B → ε` at least `t²`, the radius is at least `1/2 − 2/t`.
* `CeilingRayWitness.le_realRadius_referenceMatrix` — the radius of the reference matrix is at least
  `3/4`, so, with a production that references two rules, the ceiling need not be that radius.
* `CeilingRayWitness.selectionBound_eq`, `CeilingRayWitness.ceilingConst_lt_selectionBound` — the
  selection bound is `√(3/10) = 0.547…`, strictly above the ceiling.
* `CeilingRayWitness.isAdmissibleGrammar` — the skeleton is admissible at `A` at every positive
  charge.

## Modeling decisions

* `A = 0`, `B = 1`; at each rule production `0` references and production `1` is `ε`.
* A ray is `g ↦ γ + g·d`, `g ≥ 0`, with `d ≥ 0` in every production; `d = 0` is allowed, and so is a
  common surcharge on any set of productions.
* The proof reads the radius through the defect `1/2 − α(1 + 2δ)`, `α` and `δ` the entries of the
  mean matrix `!![α, α; δ, 0]`.

## Scope

One skeleton at one share vector. No ray with a direction negative at some production is treated,
and it is not proved here whether some positive charge attains the ceiling.

## Tags

witness, charge ceiling, selection bound, spectral radius, surcharge
-/

@[expose] public section

open Filter Topology

namespace PricedGrammars

namespace CeilingRayWitness

open Skeleton

/-- `A → ⟨A⟩⟨B⟩ | ε`, `B → ⟨A⟩ | ε` (`A = 0`, `B = 1`, the referencing production is `0`). -/
@[reducible] def skeleton : Skeleton (Fin 2) where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if p = 0 then (if R = 0 then 1 else if S = 0 then 1 else 0) else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The shares `(3/4, 5/4)` at `A` and `(8/5, 2/5)` at `B`. -/
noncomputable def shares : skeleton.ProdFun := fun R p =>
  if R = 0 then (if p = 0 then 3 / 4 else 5 / 4) else (if p = 0 then 8 / 5 else 2 / 5)

/-- **The skeleton `A → ⟨A⟩⟨B⟩ | ε`, `B → ⟨A⟩ | ε` is productive**: every rule has the production
`ε`. -/
theorem productive : skeleton.Productive := fun _ =>
  IsProductive.step (1 : Fin 2) (fun S hS => absurd (by simp) hS)

/-- Each of the two rules has two productions. -/
theorem n_eq (R : Fin 2) : (skeleton.n R : ℝ) = 2 := by
  change ((Fintype.card (Fin 2) : ℕ) : ℝ) = 2
  norm_num

/-- The shares are a share vector. Here the shares on `A → ⟨A⟩⟨B⟩ | ε`, `B → ⟨A⟩ | ε` are
`(3/4, 5/4)` at `A` and `(8/5, 2/5)` at `B`.
-/
theorem isShareVector_shares : skeleton.IsShareVector shares := by
  refine ⟨fun R p => ?_, fun R => ?_⟩
  · simp only [shares]; split_ifs <;> norm_num
  · rw [n_eq]
    change ∑ p : Fin 2, shares R p = 2
    rw [Fin.sum_univ_two]
    fin_cases R <;> norm_num [shares]

/-- At a positive charge the two equations of the solved charges have a positive solution, `x` at
`A` and `y` at `B`, at which the mean matrix is read. Here the shares on `A → ⟨A⟩⟨B⟩ | ε`,
`B → ⟨A⟩ | ε` are `(3/4, 5/4)` at `A` and `(8/5, 2/5)` at `B`. -/
theorem exists_solvedCharge_meanMatrix_eq {γ : skeleton.ProdFun}
    (hγ : skeleton.IsPositiveCharge γ) :
    ∃ x y : ℝ, 0 < x ∧ 0 < y ∧
      x * (3 / 8 / (γ 0 0 + x + y) + 5 / 8 / γ 0 1) = 1 ∧
      y * (4 / 5 / (γ 1 0 + x) + 1 / 5 / γ 1 1) = 1 ∧
      skeleton.ceilingMeanMatrix γ shares =
        !![3 / 8 * x / (γ 0 0 + x + y), 3 / 8 * x / (γ 0 0 + x + y);
           4 / 5 * y / (γ 1 0 + x), 0] := by
  have hfp := ChargedLfp.isNonnegFixedPoint_chargedLfp hγ isShareVector_shares.1
    productive
  have hx := chargedLfp_pos_of_fixedPoint hγ isShareVector_shares.isClosedShare hfp
  set X := skeleton.chargedLfp γ shares with hX
  have c00 : skeleton.prodCharge γ X (R := 0) (0 : Fin 2) = γ 0 0 + X 0 + X 1 := by
    simp [prodCharge, Fin.sum_univ_two]; ring
  have c01 : skeleton.prodCharge γ X (R := 0) (1 : Fin 2) = γ 0 1 := by
    simp [prodCharge]
  have c10 : skeleton.prodCharge γ X (R := 1) (0 : Fin 2) = γ 1 0 + X 0 := by
    simp [prodCharge]
  have c11 : skeleton.prodCharge γ X (R := 1) (1 : Fin 2) = γ 1 1 := by
    simp [prodCharge]
  have s00 : shares 0 (0 : Fin 2) = 3 / 4 := by norm_num [shares]
  have s01 : shares 0 (1 : Fin 2) = 5 / 4 := by norm_num [shares]
  have s10 : shares 1 (0 : Fin 2) = 8 / 5 := by norm_num [shares]
  have s11 : shares 1 (1 : Fin 2) = 2 / 5 := by norm_num [shares]
  have h0 := hx 0
  have h1 := hx 1
  have g00 := hγ 0 (0 : Fin 2)
  have g01 := hγ 0 (1 : Fin 2)
  have g10 := hγ 1 (0 : Fin 2)
  have g11 := hγ 1 (1 : Fin 2)
  have hD : 0 < γ 0 0 + X 0 + X 1 := by linarith
  have hs : 0 < γ 1 0 + X 0 := by linarith
  refine ⟨X 0, X 1, h0, h1, ?_, ?_, ?_⟩
  · have h := hfp.2 0
    simp only [chargedPhiAtShares, n_eq] at h
    change 2 / ∑ p : Fin 2, _ = _ at h
    rw [Fin.sum_univ_two, c00, c01, s00, s01, div_eq_iff (by positivity)] at h
    linear_combination (-1 / 2) * h
  · have h := hfp.2 1
    simp only [chargedPhiAtShares, n_eq] at h
    change 2 / ∑ p : Fin 2, _ = _ at h
    rw [Fin.sum_univ_two, c10, c11, s10, s11, div_eq_iff (by positivity)] at h
    linear_combination (-1 / 2) * h
  · have hent : ∀ R S, skeleton.ceilingMeanMatrix γ shares R S =
        shares R (0 : Fin 2) * X R / (2 * skeleton.prodCharge γ X (R := R) (0 : Fin 2)) *
          (skeleton.mult R (0 : Fin 2) S : ℝ) := by
      intro R S
      rw [ceilingMeanMatrix_apply]
      change ∑ p : Fin 2, _ = _
      rw [Fin.sum_univ_two]
      have : (skeleton.mult R (1 : Fin 2) S : ℝ) = 0 := by simp
      rw [this, mul_zero, add_zero]
      simp only [chargedPAtShares, n_eq, ← hX]
    ext R S
    rw [hent]
    fin_cases R <;> fin_cases S
    · change shares 0 (0 : Fin 2) * X 0 / (2 * skeleton.prodCharge γ X (R := 0) (0 : Fin 2)) *
          (skeleton.mult 0 (0 : Fin 2) 0 : ℝ) = 3 / 8 * X 0 / (γ 0 0 + X 0 + X 1)
      rw [c00, s00]; simp; field_simp; norm_num
    · change shares 0 (0 : Fin 2) * X 0 / (2 * skeleton.prodCharge γ X (R := 0) (0 : Fin 2)) *
          (skeleton.mult 0 (0 : Fin 2) 1 : ℝ) = 3 / 8 * X 0 / (γ 0 0 + X 0 + X 1)
      rw [c00, s00]; simp; field_simp; norm_num
    · change shares 1 (0 : Fin 2) * X 1 / (2 * skeleton.prodCharge γ X (R := 1) (0 : Fin 2)) *
          (skeleton.mult 1 (0 : Fin 2) 0 : ℝ) = 4 / 5 * X 1 / (γ 1 0 + X 0)
      rw [c10, s10]; simp; field_simp; norm_num
    · change shares 1 (0 : Fin 2) * X 1 / (2 * skeleton.prodCharge γ X (R := 1) (0 : Fin 2)) *
          (skeleton.mult 1 (0 : Fin 2) 1 : ℝ) = 0
      simp

/-! ### The radius of `!![α, α; δ, 0]` against `1/2` -/

/-- A radius bound from above, by a test vector: for `0 < α ≤ 3/8`, `δ > 0` and `0 < e ≤ 1/8` with
`α(1 + 2δ) ≤ 1/2 − 4e`, the radius of `!![α, α; δ, 0]` is at most `1/2 − e`. -/
theorem radius_le {α δ e : ℝ} (hα : 0 < α) (hα1 : α ≤ 3 / 8) (hδ : 0 < δ)
    (he0 : 0 < e) (he1 : e ≤ 1 / 8) (h : α * (1 + 2 * δ) ≤ 1 / 2 - 4 * e) :
    Matrix.realRadius !![α, α; δ, 0] ≤ 1 / 2 - e := by
  have hc : 0 < 1 / 2 - e := by linarith
  have hαδ : α * δ ≤ 3 / 8 := by nlinarith
  refine Matrix.realRadius_le_of_mulVec_le (v := ![1, δ / (1 / 2 - e)]) ?_ ?_ hc.le ?_
  · intro i j; fin_cases i <;> fin_cases j <;> simp [hα.le, hδ.le]
  · intro i; fin_cases i
    · simp
    · simpa using div_pos hδ hc
  · intro i; fin_cases i
    · have h1 : α * (1 + δ / (1 / 2 - e)) ≤ 1 / 2 - e := by
        have h3 : ∀ c : ℝ, 0 < c → α * (1 + δ / c) = (α * c + α * δ) / c := by
          intro c hc; field_simp
        rw [h3 _ hc, div_le_iff₀ hc]
        nlinarith
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_add] using h1
    · have h1 : δ ≤ (1 / 2 - e) * (δ / (1 / 2 - e)) := by rw [mul_div_cancel₀ _ hc.ne']
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1

/-- A radius bound from below, by a test vector: for `α, δ > 0` and `0 < c ≤ 1/2` with
`c ≤ α(1 + 2δ)`, the radius of `!![α, α; δ, 0]` is at least `c`. -/
theorem le_radius {α δ c : ℝ} (hα : 0 < α) (hδ : 0 < δ) (hc : 0 < c) (hc1 : c ≤ 1 / 2)
    (h : c ≤ α * (1 + 2 * δ)) : c ≤ Matrix.realRadius !![α, α; δ, 0] := by
  refine Matrix.le_realRadius_of_le_mulVec (v := ![1, δ / c]) ?_ ?_ hc.le ?_
  · intro i j; fin_cases i <;> fin_cases j <;> simp [hα.le, hδ.le]
  · intro i; fin_cases i
    · simp
    · simpa using div_pos hδ hc
  · intro i; fin_cases i
    · have h0 : 2 * δ ≤ δ / c := by rw [le_div_iff₀ hc]; nlinarith
      have h1 : c ≤ α * (1 + δ / c) := h.trans (by nlinarith)
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_add] using h1
    · have h1 : c * (δ / c) ≤ δ := by rw [mul_div_cancel₀ _ hc.ne']
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1

/-! ### The defect `1/2 − α(1 + 2δ)` along the solve -/

section Reals
variable {x y a b u v : ℝ} (hx : 0 < x) (hy : 0 < y) (ha : 0 < a) (hb : 0 < b) (hu : 0 < u)
  (hv : 0 < v) (e1 : x * (3 / 8 / (u + x + y) + 5 / 8 / a) = 1)
  (e2 : y * (4 / 5 / (v + x) + 1 / 5 / b) = 1)
include hx hy ha hb hu hv e1 e2

/-- `δ = 4y/(5(v + x))` is `1 − θ` with `θ = y/(5b)`, `0 < δ < 1`, and the exact defect. Here `u`,
`a`, `v`, `b`, the charges of `A → ⟨A⟩⟨B⟩`, `A → ε`, `B → ⟨A⟩`, `B → ε`, are positive, and `x`, `y`
is a positive solution of the two solved-charge equations. -/
theorem solvedCharge_bounds : a ≤ x ∧ x ≤ 8 / 5 * a ∧
    ∃ θ δ : ℝ, 4 / 5 * y / (v + x) = δ ∧ θ = y / (5 * b) ∧ δ = 1 - θ ∧ 0 < θ ∧ 0 < δ ∧
      y = 5 / 4 * δ * (v + x) ∧
      (u + x + y) * (1 / 2 - 3 / 8 * x / (u + x + y) * (1 + 2 * δ)) =
        u / 2 + 5 / 8 * δ * v + θ * x / 8 := by
  have hD : 0 < u + x + y := by linarith
  have hs : 0 < v + x := by linarith
  have e1' : 3 / 8 * (x / (u + x + y)) + 5 / 8 * (x / a) = 1 := by rw [← e1]; ring
  have p1 : 0 < x / (u + x + y) := by positivity
  have p2 : x / (u + x + y) < 1 := (div_lt_one hD).2 (by linarith)
  refine ⟨?_, ?_, y / (5 * b), 4 / 5 * y / (v + x), rfl, rfl, ?_, by positivity, by positivity,
    ?_, ?_⟩
  · by_contra h
    have : x / a < 1 := (div_lt_one ha).2 (not_le.1 h)
    linarith
  · have : x / a ≤ 8 / 5 := by linarith
    rwa [div_le_iff₀ ha] at this
  · rw [← e2]; field_simp; ring
  · field_simp
  · have hθ : y / (5 * b) = 1 - 4 / 5 * y / (v + x) := by rw [← e2]; field_simp; ring
    rw [hθ]
    field_simp
    ring

/-- If `b ≤ K·a` with `K ≥ 1`, the defect `1/2 − α(1 + 2δ)`, with `α = 3x/(8(u + x + y))` and
`δ = 4y/(5(v + x))`, is at least `1/(90K)`. Here `u`, `a`, `v`, `b`, the charges of `A → ⟨A⟩⟨B⟩`,
`A → ε`, `B → ⟨A⟩`, `B → ε`, are positive, and `x`, `y` is a positive solution of the two
solved-charge equations. -/
theorem defect_of_le {K : ℝ} (hK : 1 ≤ K) (hba : b ≤ K * a) :
    3 / 8 * x / (u + x + y) * (1 + 2 * (4 / 5 * y / (v + x))) ≤ 1 / 2 - 1 / (90 * K) := by
  obtain ⟨hax, -, θ, δ, hδ, hθ, hδθ, hθ0, hδ0, hyd, hdef⟩ :=
    solvedCharge_bounds hx hy ha hb hu hv e1 e2
  have hD : 0 < u + x + y := by linarith
  have hs : 0 < v + x := by linarith
  have hK0 : 0 < K := by linarith
  rw [hδ]
  have hθK : 1 / (5 * K) ≤ θ := by
    rw [hθ, div_le_div_iff₀ (by positivity) (by positivity)]
    have : b ≤ K * y := by
      by_contra hlt
      rw [not_le] at hlt
      have hyb : y < b := lt_of_le_of_lt (by nlinarith) hlt
      have hys : y < v + x := by nlinarith
      have q1 : y / (v + x) < 1 := (div_lt_one hs).2 hys
      have q2 : y / b < 1 := (div_lt_one hb).2 hyb
      have e2' : 4 / 5 * (y / (v + x)) + 1 / 5 * (y / b) = 1 := by linear_combination e2
      linarith
    linarith
  have hθ1 : θ ≤ 1 := by linarith
  have hlow : 1 / (90 * K) * (u + x + y) ≤ u / 2 + 5 / 8 * δ * v + θ * x / 8 := by
    have h90 : 1 / (90 * K) = 1 / (5 * K) / 18 := by field_simp; norm_num
    rw [h90]
    set t := 1 / (5 * K) with ht
    have ht0 : 0 < t := by positivity
    have ht1 : t ≤ 1 := hθK.trans hθ1
    have hδ1 : δ ≤ 1 := by linarith
    have hyv : y ≤ 5 / 4 * (δ * v) + 5 / 4 * x := by rw [hyd]; nlinarith
    have hδv : 0 ≤ δ * v := by positivity
    have w1 : t * u ≤ u := by nlinarith
    have w2 : t * (δ * v) ≤ δ * v := by nlinarith
    have w3 : t * x ≤ θ * x := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hyv ht0.le]
  rw [← hdef, mul_comm] at hlow
  have := le_of_mul_le_mul_left hlow hD
  linarith

/-- If `a ≤ K·u` with `K > 0`, the defect `1/2 − α(1 + 2δ)`, with `α = 3x/(8(u + x + y))` and
`δ = 4y/(5(v + x))`, is at least `1/(2(1 + 4K))`. Here `u`, `a`, `v`, `b`, the charges of
`A → ⟨A⟩⟨B⟩`, `A → ε`, `B → ⟨A⟩`, `B → ε`, are positive, and `x`, `y` is a positive solution of the
two solved-charge equations. -/
theorem defect_of_const {K : ℝ} (hK : 0 < K) (hau : a ≤ K * u) :
    3 / 8 * x / (u + x + y) * (1 + 2 * (4 / 5 * y / (v + x))) ≤
      1 / 2 - 1 / (2 * (1 + 4 * K)) := by
  obtain ⟨hax, hxa, θ, δ, hδ, hθ, hδθ, hθ0, hδ0, hyd, hdef⟩ :=
    solvedCharge_bounds hx hy ha hb hu hv e1 e2
  have hD : 0 < u + x + y := by linarith
  rw [hδ]
  have hlow : 1 / (2 * (1 + 4 * K)) * (u + x + y) ≤ u / 2 + 5 / 8 * δ * v + θ * x / 8 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    have hδ1 : δ ≤ 1 := by linarith
    have hyv : y ≤ 5 / 4 * (δ * v) + 5 / 4 * x := by rw [hyd]; nlinarith
    have hδv : 0 ≤ δ * v := by positivity
    have hθx : 0 ≤ θ * x := by positivity
    have w1 : 0 ≤ K * (δ * v) := by positivity
    have w2 : 0 ≤ K * (θ * x) := by positivity
    nlinarith
  rw [← hdef, mul_comm] at hlow
  have := le_of_mul_le_mul_left hlow hD
  linarith

/-- At `u = v = 1`, `a = t`, `b ≥ t²`, `t ≥ 1`, the defect `1/2 − α(1 + 2δ)`, with
`α = 3x/(8(u + x + y))` and `δ = 4y/(5(v + x))`, is at most `2/t`. Here `u`, `a`, `v`, `b`, the
charges of `A → ⟨A⟩⟨B⟩`, `A → ε`, `B → ⟨A⟩`, `B → ε`, are positive, and `x`, `y` is a positive
solution of the two solved-charge equations. -/
theorem defect_le {t : ℝ} (ht : 1 ≤ t) (hu1 : u = 1) (hv1 : v = 1) (hat : a = t)
    (hbt : t ^ 2 ≤ b) :
    1 / 2 - 2 / t ≤ 3 / 8 * x / (u + x + y) * (1 + 2 * (4 / 5 * y / (v + x))) := by
  obtain ⟨hax, hxa, θ, δ, hδ, hθ, hδθ, hθ0, hδ0, hyd, hdef⟩ :=
    solvedCharge_bounds hx hy ha hb hu hv e1 e2
  have hD : 0 < u + x + y := by linarith
  have ht0 : 0 < t := by linarith
  subst hu1 hv1 hat
  rw [hδ]
  have hδ1 : δ ≤ 1 := by linarith
  have hθt : θ * a ≤ 1 := by
    rw [hθ, div_mul_eq_mul_div, div_le_one (by positivity)]
    have : y ≤ 5 / 4 * (1 + x) := by rw [hyd]; nlinarith
    nlinarith
  have hup : 1 / 2 + 5 / 8 * δ * 1 + θ * x / 8 ≤ 2 / a * (1 + x + y) := by
    rw [show 2 / a * (1 + x + y) = 2 * (1 + x + y) / a by ring, le_div_iff₀ ht0]
    nlinarith [mul_le_mul_of_nonneg_right hθt hx.le, mul_le_mul_of_nonneg_right hδ1 ht0.le]
  rw [← hdef, mul_comm (2 / a)] at hup
  have := le_of_mul_le_mul_left hup hD
  linarith

end Reals

/-! ### The ceiling, the rays and the two speeds -/

/-- At a positive charge, if every positive solution `x`, `y` of the two solved-charge equations has
defect `1/2 − α(1 + 2δ)` at least `4e`, where `α = 3x/(8(u + x + y))`, `δ = 4y/(5(v + x))`, `u`, `v`
are the charges of `A → ⟨A⟩⟨B⟩` and `B → ⟨A⟩`, and `0 < e ≤ 1/8`, then the radius is at most `1/2 −
e`. Here, on `A → ⟨A⟩⟨B⟩ | ε`, `B → ⟨A⟩ | ε`, the shares are `(3/4, 5/4)` at `A` and `(8/5, 2/5)` at
`B`. -/
theorem radius_le_of_defect {γ : skeleton.ProdFun} (hγ : skeleton.IsPositiveCharge γ) {e : ℝ}
    (he0 : 0 < e) (he1 : e ≤ 1 / 8)
    (h : ∀ x y : ℝ, 0 < x → 0 < y → x * (3 / 8 / (γ 0 0 + x + y) + 5 / 8 / γ 0 1) = 1 →
      y * (4 / 5 / (γ 1 0 + x) + 1 / 5 / γ 1 1) = 1 →
      3 / 8 * x / (γ 0 0 + x + y) * (1 + 2 * (4 / 5 * y / (γ 1 0 + x))) ≤ 1 / 2 - 4 * e) :
    (skeleton.ceilingMeanMatrix γ shares).realRadius ≤ 1 / 2 - e := by
  obtain ⟨x, y, hx, hy, e1, e2, hM⟩ := exists_solvedCharge_meanMatrix_eq hγ
  have g00 := hγ 0 (0 : Fin 2)
  have g01 := hγ 0 (1 : Fin 2)
  have g10 := hγ 1 (0 : Fin 2)
  have g11 := hγ 1 (1 : Fin 2)
  obtain ⟨-, -, θ, δ, hδ, -, hδθ, hθ0, hδ0, -, -⟩ := solvedCharge_bounds hx hy g01 g11 g00 g10 e1 e2
  rw [hM]
  refine radius_le (by positivity) ?_ (by positivity) he0 he1
    (h x y hx hy e1 e2)
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- **Along every ray of charges `γ + g·d`, `g ≥ 0`, the radius stays below `1/2` by a fixed
amount**, for a positive charge `γ` and a nonnegative `d`. Here the shares on `A → ⟨A⟩⟨B⟩ | ε`,
`B → ⟨A⟩ | ε` are `(3/4, 5/4)` at `A` and `(8/5, 2/5)` at `B`. -/
theorem exists_radius_le_along_ray {γ : skeleton.ProdFun} (hγ : skeleton.IsPositiveCharge γ)
    {d : skeleton.ProdFun} (hd : ∀ R p, 0 ≤ d R p) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ g : ℝ, 0 ≤ g →
      (skeleton.ceilingMeanMatrix (fun R p => γ R p + g * d R p) shares).realRadius
        ≤ 1 / 2 - ε := by
  have g00 := hγ 0 (0 : Fin 2)
  have g01 := hγ 0 (1 : Fin 2)
  have g10 := hγ 1 (0 : Fin 2)
  have g11 := hγ 1 (1 : Fin 2)
  have hpos : ∀ g : ℝ, 0 ≤ g → skeleton.IsPositiveCharge fun R p => γ R p + g * d R p :=
    fun g hg R p => add_pos_of_pos_of_nonneg (hγ R p) (mul_nonneg hg (hd R p))
  rcases (hd 0 (1 : Fin 2)).eq_or_lt with h0 | h0
  · -- the exit of `A` keeps its charge
    set K : ℝ := γ 0 1 / γ 0 0 with hKdef
    have hK : 0 < K := by positivity
    refine ⟨1 / (2 * (1 + 4 * K)) / 4, by positivity, fun g hg => ?_⟩
    refine radius_le_of_defect (hpos g hg) (by positivity) ?_ fun x y hx hy e1 e2 => ?_
    · rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    · refine (defect_of_const hx hy (hpos g hg 0 1) (hpos g hg 1 1) (hpos g hg 0 0)
        (hpos g hg 1 0) e1 e2 hK ?_).trans (by linarith)
      have hK1 : K * γ 0 0 = γ 0 1 := div_mul_cancel₀ _ g00.ne'
      change γ 0 1 + g * d 0 1 ≤ K * (γ 0 0 + g * d 0 0)
      rw [← h0]
      nlinarith [mul_nonneg hK.le (mul_nonneg hg (hd 0 (0 : Fin 2)))]
  · -- the exit of `A` grows at least as fast as a multiple of the exit of `B`
    set K : ℝ := 1 + γ 1 1 / γ 0 1 + d 1 1 / d 0 1 with hKdef
    have hd1 := hd 1 (1 : Fin 2)
    have k1 : 0 ≤ γ 1 1 / γ 0 1 := by positivity
    have k2 : 0 ≤ d 1 1 / d 0 1 := by positivity
    have hK : 1 ≤ K := by linarith
    refine ⟨1 / (90 * K) / 4, by positivity, fun g hg => ?_⟩
    refine radius_le_of_defect (hpos g hg) (by positivity) ?_ fun x y hx hy e1 e2 => ?_
    · rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    · refine (defect_of_le hx hy (hpos g hg 0 1) (hpos g hg 1 1) (hpos g hg 0 0)
        (hpos g hg 1 0) e1 e2 hK ?_).trans (by linarith)
      have m1 : γ 1 1 / γ 0 1 * γ 0 1 = γ 1 1 := div_mul_cancel₀ _ g01.ne'
      have m2 : d 1 1 / d 0 1 * d 0 1 = d 1 1 := div_mul_cancel₀ _ h0.ne'
      have q1 : γ 1 1 ≤ K * γ 0 1 := by rw [hKdef]; nlinarith [mul_nonneg k2 g01.le]
      have q2 : d 1 1 ≤ K * d 0 1 := by rw [hKdef]; nlinarith [mul_nonneg k1 h0.le]
      nlinarith [mul_le_mul_of_nonneg_left q2 hg]

/-- **Two surcharges at different speeds approach `1/2`**: `1` on the two referencing productions,
`t > 4` on `A → ε` and any `b ≥ t²` on `B → ε`. The radius is then at least `1/2 − 2/t`. Here, on `A
→ ⟨A⟩⟨B⟩ | ε`, `B → ⟨A⟩ | ε`, the shares are `(3/4, 5/4)` at `A` and `(8/5, 2/5)` at `B`. -/
theorem le_radius_of_sq_le {t b : ℝ} (ht : 4 < t) (hb : t ^ 2 ≤ b) :
    1 / 2 - 2 / t ≤ (skeleton.ceilingMeanMatrix
      (fun R p => if p = 0 then 1 else if R = 0 then t else b) shares).realRadius := by
  have ht0 : 0 < t := by linarith
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hb
  let γ : skeleton.ProdFun := fun R p => if p = 0 then 1 else if R = 0 then t else b
  have hγ : skeleton.IsPositiveCharge γ := fun R p => by
    simp only [γ]; split_ifs <;> positivity
  obtain ⟨x, y, hx, hy, e1, e2, hM⟩ := exists_solvedCharge_meanMatrix_eq hγ
  have r00 : γ 0 0 = 1 := by simp [γ]
  have r01 : γ 0 1 = t := by simp [γ]
  have r10 : γ 1 0 = 1 := by simp [γ]
  have r11 : γ 1 1 = b := by simp [γ]
  have hd := defect_le hx hy (hγ 0 1) (hγ 1 1) (hγ 0 0) (hγ 1 0) e1 e2 (by linarith) r00 r10
    r01 (by rw [r11]; exact hb)
  have h2t : 2 / t < 1 / 2 := by rw [div_lt_div_iff₀ ht0 (by norm_num)]; linarith
  have g00 := hγ 0 0
  have g10 := hγ 1 0
  change _ ≤ (skeleton.ceilingMeanMatrix γ shares).realRadius
  rw [hM]
  exact le_radius (by positivity) (by positivity) (by linarith)
    (by have : 0 < 2 / t := by positivity
        linarith) hd

/-- **The ceiling is `1/2`**, on `A → ⟨A⟩⟨B⟩ | ε`, `B → ⟨A⟩ | ε`. Here the shares are `(3/4, 5/4)`
at `A` and `(8/5, 2/5)` at `B`. -/
theorem ceilingConst_eq : skeleton.ceilingConst shares = 1 / 2 := by
  refine le_antisymm ?_ ?_
  · have : Nonempty {γ : skeleton.ProdFun // skeleton.IsPositiveCharge γ} :=
      ⟨⟨skeleton.unitCharge, fun _ _ => one_pos⟩⟩
    refine ciSup_le fun γ => ?_
    obtain ⟨ε, hε, h⟩ := exists_radius_le_along_ray γ.2 (d := 0) fun _ _ => le_rfl
    have h' := h 0 le_rfl
    simp only [Pi.zero_apply, mul_zero, add_zero] at h'
    exact h'.trans (by linarith)
  · have hlow : ∀ t : ℝ, 4 < t → 1 / 2 - 2 / t ≤ skeleton.ceilingConst shares := by
      intro t ht
      refine (le_radius_of_sq_le ht le_rfl).trans
        ((ChargeCeilingBound.chargeCeiling skeleton productive shares isShareVector_shares).1 _
          fun R p => ?_)
      have : 0 < t := by linarith
      split_ifs <;> positivity
    have hlim : Tendsto (fun t : ℝ => 1 / 2 - 2 / t) atTop (𝓝 (1 / 2 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
    rw [sub_zero] at hlim
    exact le_of_tendsto hlim ((eventually_gt_atTop 4).mono hlow)

/-- **The radius of the reference matrix is at least `3/4`**, above the ceiling `1/2`
(`ceilingConst_eq`): the production `⟨A⟩⟨B⟩` references two rules. Here the shares on
`A → ⟨A⟩⟨B⟩ | ε`, `B → ⟨A⟩ | ε` are `(3/4, 5/4)` at `A` and `(8/5, 2/5)` at `B`. -/
theorem le_realRadius_referenceMatrix :
    (3 : ℝ) / 4 ≤ (skeleton.referenceMatrix shares).realRadius := by
  have hE : skeleton.referenceMatrix shares = !![3 / 8, 3 / 8; 4 / 5, 0] := by
    ext R S
    rw [referenceMatrix_apply, refSet, Finset.sum_filter, n_eq]
    change ∑ p : Fin 2, (if skeleton.mult R p S ≠ 0 then shares R p / 2 else 0) = _
    rw [Fin.sum_univ_two]
    fin_cases R <;> fin_cases S <;> norm_num [shares, skeleton]
  rw [hE]
  refine Matrix.le_realRadius_of_le_mulVec (v := ![1, 16 / 15]) ?_ ?_ (by norm_num) ?_
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- **The selection bound is `√(3/10)`.** The selection that takes `B` in `⟨A⟩⟨B⟩` has the matrix
`!![0, 3/8; 4/5, 0]`, whose radius is `√(3/8 · 4/5)`; the one that takes `A` has radius `3/8`. Here
the shares on `A → ⟨A⟩⟨B⟩ | ε`, `B → ⟨A⟩ | ε` are `(3/4, 5/4)` at `A` and `(8/5, 2/5)` at `B`. -/
theorem selectionBound_eq : skeleton.selectionBound shares = √(3 / 10) := by
  classical
  have hent : ∀ σ : (R : Fin 2) → skeleton.Production R → Fin 2, ∀ R S,
      skeleton.selMatrixAt σ shares R S =
        if σ R (0 : Fin 2) = S ∧ skeleton.mult R (0 : Fin 2) S ≠ 0 then
          shares R (0 : Fin 2) / 2 else 0 := by
    intro σ R S
    rw [selMatrixAt_apply, ReferenceSelection.selSet, Finset.sum_filter, n_eq]
    change ∑ p : Fin 2, _ = _
    rw [Fin.sum_univ_two]
    simp
  have hs2 : √(3 / 10) * √(3 / 10) = 3 / 10 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 < √(3 / 10 : ℝ) := by positivity
  have hsl : (3 : ℝ) / 8 ≤ √(3 / 10) := Real.le_sqrt_of_sq_le (by norm_num)
  let σ : (R : Fin 2) → skeleton.Production R → Fin 2 := fun R _ => if R = 0 then 1 else 0
  have hσ : ReferenceSelection.IsSel skeleton σ := by
    intro R p
    revert R p
    change ∀ R p : Fin 2, _
    simp only [σ]
    decide
  have hE : skeleton.selMatrixAt σ shares = !![0, 3 / 8; 4 / 5, 0] := by
    ext R S
    rw [hent]
    fin_cases R <;> fin_cases S <;> norm_num [shares, skeleton, σ]
  have hr : (skeleton.selMatrixAt σ shares).realRadius = √(3 / 10) := by
    rw [hE, Matrix.realRadius_antidiag _ rfl rfl (by norm_num) (by norm_num)]
    norm_num
  have hle : ∀ σ : {σ : (R : Fin 2) → skeleton.Production R → Fin 2 //
      ReferenceSelection.IsSel skeleton σ},
      (skeleton.selMatrixAt σ.1 shares).realRadius ≤ √(3 / 10) := by
    rintro ⟨τ, -⟩
    refine Matrix.realRadius_le_of_mulVec_le (v := ![1, 8 / 3 * √(3 / 10)]) ?_ ?_ hs0.le ?_
    · intro R S
      rw [hent]
      split_ifs
      · exact div_nonneg (isShareVector_shares.1 R _).le two_pos.le
      · exact le_rfl
    · intro i
      fin_cases i
      · exact one_pos
      · change 0 < 8 / 3 * √(3 / 10)
        positivity
    · intro i
      generalize √(3 / 10 : ℝ) = s at hs2 hs0 hsl ⊢
      rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two, hent, hent]
      fin_cases i
      · rcases (Fin.exists_fin_two.1 ⟨τ 0 (0 : Fin 2), rfl⟩) with h | h <;>
          simp [h, shares] <;> nlinarith
      · rcases (Fin.exists_fin_two.1 ⟨τ 1 (0 : Fin 2), rfl⟩) with h | h <;>
          simp [h, shares] <;> nlinarith
  rw [Skeleton.selectionBound_eq]
  have : Nonempty {σ : (R : Fin 2) → skeleton.Production R → Fin 2 //
      ReferenceSelection.IsSel skeleton σ} := ⟨⟨σ, hσ⟩⟩
  exact le_antisymm (ciSup_le hle)
    (hr.symm.le.trans (le_ciSup (f := fun σ : {σ : (R : Fin 2) → skeleton.Production R → Fin 2 //
      ReferenceSelection.IsSel skeleton σ} => (skeleton.selMatrixAt σ.1 shares).realRadius)
      ⟨_, Set.forall_mem_range.2 hle⟩ ⟨σ, hσ⟩))

/-- **The ceiling `1/2` lies strictly below the selection bound `√(3/10)`.** Here the shares on
`A → ⟨A⟩⟨B⟩ | ε`, `B → ⟨A⟩ | ε` are `(3/4, 5/4)` at `A` and `(8/5, 2/5)` at `B`. -/
theorem ceilingConst_lt_selectionBound :
    skeleton.ceilingConst shares < skeleton.selectionBound shares := by
  rw [ceilingConst_eq, selectionBound_eq]
  exact Real.lt_sqrt_of_sq_lt (by norm_num)

/-- The skeleton `A → ⟨A⟩⟨B⟩ | ε`, `B → ⟨A⟩ | ε` is an admissible grammar at `A`, at every positive
charge. -/
theorem isAdmissibleGrammar {γ : skeleton.ProdFun} (hγ : skeleton.IsPositiveCharge γ) :
    skeleton.IsAdmissibleGrammar 0 γ where
  preconditioned := Fin.forall_fin_two.2
    ⟨(reach_iff_eq_or_reach skeleton).2 (Or.inl rfl),
     (reach_iff_eq_or_reach skeleton).2
        (Or.inr (Relation.TransGen.single ⟨(0 : Fin 2), by decide⟩))⟩
  productive := productive
  activeCharge := fun R _ p => hγ R p

end CeilingRayWitness

end PricedGrammars
