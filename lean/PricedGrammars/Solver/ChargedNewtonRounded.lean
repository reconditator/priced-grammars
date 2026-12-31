/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Solver.SolverCalculus
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedSolveDynamics
import PricedGrammars.ChargedOperator.ProductionChargePositive
import PricedGrammars.Solver.ChargedNewton
import PricedGrammars.Solver.ChargedOneBitEnvelope
import PricedGrammars.Solver.TangentSpectralMargin

/-!
# The rounded Newton solve

Newton's method from a supersolution of the charged operator, with each iterate scaled by
`1 + δ` and rounded up inside a relative window whose width follows the slack
`κ(y) = min_p γ(p)/γ_y(p)`, stays a supersolution and contracts the relative error `ξ` by
`½ + δ` up to `2δ` per step, with `δ = 2^{-k-3}`.

## Main results

* `Skeleton.isSupersolution_round` — a supersolution `y`, scaled by `1 + δ` and rounded up by a
  relative `ε` with `ε·γ_y(p) ≤ (δ/2)·γ(p)` at every production, is again a supersolution.
* `Skeleton.errorNorm_round_le` — one rounded step: `ξ(z⁺) ≤ (½ + δ)·ξ(z) + 2δ`.
* `Skeleton.roundedNewton_of_window`, `Skeleton.roundedNewton` — the iteration `y_n = N(z_n)`,
  `z_{n+1}` any vector in the window: every `z_n` and `y_n` is a supersolution with
  `Γ ≤ y_n ≤ z_n`, the error recursion, `ξ(z_n) ≤ max(ξ(x₀), 1)`, and `ξ(z_n) ≤ 2^{-k}` after
  `(k + 2 + log₂ max(ξ(x₀), 1))/log₂(16/9)` steps (for `k ≥ 1`).
* `Skeleton.chargeSlack_newtonStep_ge` — along the iteration `κ(y_n) ≥ κ((1 + max(ξ(x₀),1))·x₀)`.

## Modeling decisions

* Charges are real and positive, shares are real unnormalised and positive (normalised rational
  shares are the special case); the reference `Γ` is a hypothesised nonnegative fixed point, any
  one: the bounds `Γ ≤ y_n` hold for every nonnegative fixed point.
* `Skeleton.chargeSlack` is the infimum over the finitely many productions of `γ(p)/γ_y(p)`.
* "Rounding" is the window itself: any vector between `(1+δ)·y_n` and `(1+ε_n)(1+δ)·y_n`.

## Scope

The step-count clause is proved here for `k ≥ 1` only; `k = 0` is not treated here. Dyadic
rounding, bit sizes and the cost of one exact Newton step are not treated here.

## Tags

Newton step, supersolution, rounding, relative error, certified iteration
-/

@[expose] public section

open scoped BigOperators Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V} {γ m : G.ProdFun}

/-- A bound on production charges transfers to the operator: if every production charge at `z` is at
most `c > 0` times that at `y`, and all of them are positive, then `Φ_{γ,m}(z) ≤ c·Φ_{γ,m}(y)` at
every rule. Here `m` is a vector of unnormalised shares. -/
lemma chargedPhiAtShares_le_mul_of_prodCharge_le (hm : G.IsUnnormalizedShares m) {y z : V → ℝ}
    {c : ℝ} (hc : 0 < c) (hy : ∀ R (p : G.Production R), 0 < G.prodCharge γ y p)
    (hz : ∀ R (p : G.Production R), 0 < G.prodCharge γ z p)
    (hzy : ∀ R (p : G.Production R), G.prodCharge γ z p ≤ c * G.prodCharge γ y p) (R : V) :
    G.chargedPhiAtShares γ m z R ≤ c * G.chargedPhiAtShares γ m y R := by
  rw [chargedPhiAtShares_apply, chargedPhiAtShares_apply]
  have hSy := sum_mul_inv_prodCharge_pos (m := m) hm (x := y) (fun p => hy R p)
  have hle : c⁻¹ * ∑ p : G.Production R, m R p * (G.prodCharge γ y p)⁻¹
      ≤ ∑ p : G.Production R, m R p * (G.prodCharge γ z p)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    have : c⁻¹ * (m R p * (G.prodCharge γ y p)⁻¹) = m R p * (c * G.prodCharge γ y p)⁻¹ := by
      rw [mul_inv]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (hz R p) (hzy R p)) (hm R p).le
  calc (G.n R : ℝ) / ∑ p : G.Production R, m R p * (G.prodCharge γ z p)⁻¹
      ≤ (G.n R : ℝ) / (c⁻¹ * ∑ p : G.Production R, m R p * (G.prodCharge γ y p)⁻¹) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hle
    _ = c * ((G.n R : ℝ) / ∑ p : G.Production R, m R p * (G.prodCharge γ y p)⁻¹) := by
        field_simp

/-- **Scaling and rounding up keeps a supersolution.** Here `γ` is a positive charge, `m`
unnormalised shares, `0 ≤ δ ≤ 1`, and `z` lies between `(1 + δ)·y` and `(1 + ε)(1 + δ)·y`. The
number `ε` is nonnegative, and `ε` times the charge of any production priced at `y` is at most `δ/2`
times its charge under `γ`. -/
theorem isSupersolution_round (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    {y z : V → ℝ} (hy : G.IsSupersolution γ m y) {δ ε : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hε0 : 0 ≤ ε) (hε : ∀ R (p : G.Production R), ε * G.prodCharge γ y p ≤ δ / 2 * γ R p)
    (hz1 : ∀ S, (1 + δ) * y S ≤ z S) (hz2 : ∀ S, z S ≤ (1 + ε) * ((1 + δ) * y S)) :
    G.IsSupersolution γ m z := by
  have hz0 : ∀ S, 0 ≤ z S := fun S =>
    (mul_nonneg (by linarith) (hy.1 S)).trans (hz1 S)
  have hpy : ∀ R (p : G.Production R), 0 < G.prodCharge γ y p := fun R p =>
    prodCharge_pos_of_pos_charge hγ hy.1 p
  have hpz : ∀ R (p : G.Production R), 0 < G.prodCharge γ z p := fun R p =>
    prodCharge_pos_of_pos_charge hγ hz0 p
  have hkey : ∀ R (p : G.Production R),
      G.prodCharge γ z p ≤ (1 + δ) * G.prodCharge γ y p := by
    intro R p
    have hsum : ∑ S, (G.mult R p S : ℝ) * z S
        ≤ (1 + ε) * ((1 + δ) * ∑ S, (G.mult R p S : ℝ) * y S) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun S _ => ?_
      have := mul_le_mul_of_nonneg_left (hz2 S) (Nat.cast_nonneg (G.mult R p S) : (0 : ℝ) ≤ _)
      linarith
    have hs : 0 ≤ ∑ S, (G.mult R p S : ℝ) * y S :=
      Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hy.1 S)
    have h := hε R p
    have ha := hγ R p
    simp only [prodCharge] at h ⊢
    set s := ∑ S, (G.mult R p S : ℝ) * y S
    set a := γ R p
    have h1 : ε * s ≤ δ / 2 * a := by nlinarith [mul_nonneg hε0 ha.le]
    have h2 : (1 + δ) * (ε * s) ≤ (1 + δ) * (δ / 2 * a) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    have h3 : (1 + δ) * (δ / 2 * a) ≤ δ * a := by nlinarith [mul_nonneg hδ0 ha.le]
    nlinarith
  refine ⟨hz0, fun R => ?_⟩
  have hc : (0 : ℝ) < 1 + δ := by linarith
  calc G.chargedPhiAtShares γ m z R ≤ (1 + δ) * G.chargedPhiAtShares γ m y R :=
        chargedPhiAtShares_le_mul_of_prodCharge_le hm hc hpy hpz hkey R
    _ ≤ (1 + δ) * y R := mul_le_mul_of_nonneg_left (hy.2 R) hc.le
    _ ≤ z R := hz1 R

/-! ### The error recursion -/

section Newton

variable [DecidableEq V]

/-- **One rounded step**: the relative error recursion `ξ(z⁺) ≤ (½ + δ)ξ(x) + 2δ`. Here `Γ` is a
nonnegative fixed point of the charged operator at `γ` and `m`, `γ` is a positive charge, `m`
unnormalised shares, `x` a supersolution and `0 ≤ δ ≤ 1`. The vector `z⁺` lies between `(1+δ)` and
`(1+ε)(1+δ)` times the Newton step from `x`, where `ε` times the charge of each production at that
step is at most `δ/2` times its charge `γ`. -/
theorem errorNorm_round_le (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ) {x z : V → ℝ} (hx : G.IsSupersolution γ m x)
    {δ ε : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hε : ∀ R (p : G.Production R),
      ε * G.prodCharge γ (G.newtonStep γ m x) p ≤ δ / 2 * γ R p)
    (hz1 : ∀ S, (1 + δ) * G.newtonStep γ m x S ≤ z S)
    (hz2 : ∀ S, z S ≤ (1 + ε) * ((1 + δ) * G.newtonStep γ m x S)) :
    errorNorm Γ z ≤ (1 / 2 + δ) * errorNorm Γ x + 2 * δ := by
  have hρ := realRadius_tangentMap_lt_one_of_isSupersolution hγ hm hx
  have hysup := isSupersolution_newtonStep hγ hm hΓ hx.1 hρ
  have hΓy := le_newtonStep hγ hm hΓ hx.1 hρ
  have hpos := UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm hΓ
  have hone := errorNorm_newtonStep_le_and_le_min hγ hm hΓ hx
  have hyx : errorNorm Γ (G.newtonStep γ m x) ≤ errorNorm Γ x / 2 :=
    hone.1.trans (hone.2.1.trans (min_le_left _ _))
  have hξ0 : 0 ≤ errorNorm Γ x := Matrix.weightedSupNorm_nonneg _ _
  have hΓz : ∀ S, Γ S ≤ z S := fun S => by
    have h1 := hΓy S
    have h2 := hysup.1 S
    nlinarith [hz1 S]
  change Matrix.weightedSupNorm Γ (z - Γ) ≤ _
  rw [Matrix.weightedSupNorm_sub_le_iff hpos (by positivity) hΓz]
  intro S
  have hεS : ε ≤ δ / 2 := by
    have := G.nonempty S
    obtain ⟨p⟩ := this
    have h1 := hε S p
    have h2 : γ S p ≤ G.prodCharge γ (G.newtonStep γ m x) p :=
      charge_le_prodCharge hysup.1 p
    have h3 : 0 < G.prodCharge γ (G.newtonStep γ m x) p :=
      prodCharge_pos_of_pos_charge hγ hysup.1 p
    by_contra hcon
    have hcon := not_le.mp hcon
    have := mul_lt_mul_of_pos_right hcon h3
    nlinarith [hγ S p]
  have hg := hpos S
  have hyS : G.newtonStep γ m x S ≤ (1 + errorNorm Γ x / 2) * Γ S := by
    have h1 := Matrix.abs_le_weightedSupNorm_mul Γ (errorVec Γ (G.newtonStep γ m x)) hg
    have h2 : |G.newtonStep γ m x S - Γ S| ≤ errorNorm Γ (G.newtonStep γ m x) * Γ S := by
      simp only [errorVec_apply] at h1
      exact h1
    have h3 := le_abs_self (G.newtonStep γ m x S - Γ S)
    have h4 := mul_le_mul_of_nonneg_right hyx hg.le
    nlinarith
  have hy0 := hysup.1 S
  have h5 : z S ≤ (1 + δ / 2) * ((1 + δ) * G.newtonStep γ m x S) := by
    refine (hz2 S).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have h6 : (1 + δ / 2) * ((1 + δ) * G.newtonStep γ m x S)
      ≤ (1 + δ / 2) * ((1 + δ) * ((1 + errorNorm Γ x / 2) * Γ S)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hyS (by linarith)) (by positivity)
  have h7 : 0 ≤ δ * errorNorm Γ x * Γ S := by positivity
  have h8 : 0 ≤ δ * δ * Γ S := by positivity
  have h9 : 0 ≤ δ * δ * errorNorm Γ x * Γ S := by positivity
  have h10 : δ * δ * Γ S ≤ δ * Γ S := by
    nlinarith [mul_nonneg (mul_nonneg hδ0 (sub_nonneg.2 hδ1)) hg.le]
  have h11 : δ * δ * errorNorm Γ x * Γ S ≤ δ * errorNorm Γ x * Γ S := by
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hδ0 (sub_nonneg.2 hδ1)) hξ0) hg.le]
  nlinarith

end Newton

/-! ### The window and the iteration -/

/-- **The relative slack** `κ(y) = min_p γ(p)/γ_y(p)` of a state `y`, as the infimum over the
finitely many productions (`0` on a skeleton without rules), with `γ_y(p)` the production charge at
`y`. JUNK VALUE: a production with `γ_y(p) = 0` enters as `0`. -/
noncomputable def chargeSlack (G : Skeleton V) (γ : G.ProdFun) (y : V → ℝ) : ℝ :=
  sInf (Set.range fun q : (Σ R : V, G.Production R) => γ q.1 q.2 / G.prodCharge γ y q.2)

/-- The relative slack `κ(y)` is nonnegative, at a positive charge and a nonnegative state `y`. -/
lemma chargeSlack_nonneg (hγ : G.IsPositiveCharge γ) {y : V → ℝ} (hy : ∀ S, 0 ≤ y S) :
    0 ≤ chargeSlack G γ y := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨q, rfl⟩
  exact div_nonneg (hγ q.1 q.2).le (prodCharge_pos_of_pos_charge hγ hy q.2).le

/-- The relative slack has `κ(y)·γ_y(p) ≤ γ(p)` at every production, at a positive charge `γ` and a
nonnegative state `y`, with `γ_y(p)` the production charge at `y`. -/
lemma chargeSlack_mul_le (hγ : G.IsPositiveCharge γ) {y : V → ℝ} (hy : ∀ S, 0 ≤ y S) (R : V)
    (p : G.Production R) : chargeSlack G γ y * G.prodCharge γ y p ≤ γ R p := by
  have h : chargeSlack G γ y ≤ γ R p / G.prodCharge γ y p :=
    csInf_le (Set.finite_range _).bddBelow ⟨⟨R, p⟩, rfl⟩
  exact (le_div_iff₀ (prodCharge_pos_of_pos_charge hγ hy p)).mp h

section RoundedNewton

variable [DecidableEq V]

/-- **The rounded Newton iteration, with the window width as data.** Here `y_n = N(z_n)`, and
`z_{n+1}` is any vector in `[(1+δ)·y_n, (1+ε_n)(1+δ)·y_n]` with `ε_n·γ_{y_n}(p) ≤ (δ/2)·γ(p)`. Here
`Γ` is a nonnegative fixed point of the charged operator at `γ` and `m`, `γ` is a positive charge,
`m` unnormalised shares and each `ε_n` nonnegative. The start `z_0 = x₀` is a supersolution and `δ =
(1/2)^(k+3)`. -/
theorem roundedNewton_of_window (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ) {x₀ : V → ℝ} (hx₀ : G.IsSupersolution γ m x₀)
    {δ : ℝ} (k : ℕ) (hδ : δ = (1 / 2) ^ (k + 3)) {ε : ℕ → ℝ} {z : ℕ → V → ℝ} (hz0 : z 0 = x₀)
    (hε0 : ∀ n, G.IsSupersolution γ m (z n) → 0 ≤ ε n)
    (hε : ∀ n, G.IsSupersolution γ m (z n) → ∀ R (p : G.Production R),
      ε n * G.prodCharge γ (G.newtonStep γ m (z n)) p ≤ δ / 2 * γ R p)
    (hz1 : ∀ n S, (1 + δ) * G.newtonStep γ m (z n) S ≤ z (n + 1) S)
    (hz2 : ∀ n S, z (n + 1) S ≤ (1 + ε n) * ((1 + δ) * G.newtonStep γ m (z n) S)) :
    (∀ n, G.IsSupersolution γ m (z n) ∧ G.IsSupersolution γ m (G.newtonStep γ m (z n)) ∧
      (∀ S, Γ S ≤ G.newtonStep γ m (z n) S) ∧ (∀ S, G.newtonStep γ m (z n) S ≤ z n S)) ∧
    (∀ n, errorNorm Γ (z (n + 1)) ≤ (1 / 2 + δ) * errorNorm Γ (z n) + 2 * δ) ∧
    (∀ n, errorNorm Γ (z n) ≤ max (errorNorm Γ x₀) 1) ∧
    (1 ≤ k → ∀ n : ℕ,
      (k + 2 + Real.logb 2 (max (errorNorm Γ x₀) 1)) / Real.logb 2 (16 / 9) ≤ n →
        errorNorm Γ (z n) ≤ (1 / 2) ^ k) := by
  have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
  have hδ8 : δ ≤ 1 / 8 := by
    rw [hδ]
    calc ((1 : ℝ) / 2) ^ (k + 3) ≤ (1 / 2) ^ 3 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 8 := by norm_num
  have hδ1 : δ ≤ 1 := by linarith
  have hsup : ∀ n, G.IsSupersolution γ m (z n) := by
    intro n
    induction n with
    | zero => rw [hz0]; exact hx₀
    | succ n ih =>
        have hρ := realRadius_tangentMap_lt_one_of_isSupersolution hγ hm ih
        have hy := isSupersolution_newtonStep hγ hm hΓ ih.1 hρ
        exact isSupersolution_round hγ hm hy hδ0 hδ1 (hε0 n ih) (hε n ih) (hz1 n) (hz2 n)
  have hrec : ∀ n, errorNorm Γ (z (n + 1)) ≤ (1 / 2 + δ) * errorNorm Γ (z n) + 2 * δ :=
    fun n => errorNorm_round_le hγ hm hΓ (hsup n) hδ0 hδ1 (hε n (hsup n)) (hz1 n) (hz2 n)
  have hξ0 : ∀ n, 0 ≤ errorNorm Γ (z n) := fun n => Matrix.weightedSupNorm_nonneg _ _
  have hM : ∀ n, errorNorm Γ (z n) ≤ max (errorNorm Γ x₀) 1 := by
    intro n
    induction n with
    | zero => rw [hz0]; exact le_max_left _ _
    | succ n ih =>
        refine (hrec n).trans ?_
        have h1 := le_max_right (errorNorm Γ x₀) 1
        rcases le_total 1 (errorNorm Γ (z n)) with h | h
        · nlinarith [hξ0 n]
        · nlinarith [hξ0 n]
  refine ⟨fun n => ?_, hrec, hM, fun hk n hn => ?_⟩
  · have hρ := realRadius_tangentMap_lt_one_of_isSupersolution hγ hm (hsup n)
    exact ⟨hsup n, isSupersolution_newtonStep hγ hm hΓ (hsup n).1 hρ,
      le_newtonStep hγ hm hΓ (hsup n).1 hρ, newtonStep_le_self hm (hsup n) hρ⟩
  · have hδ16 : δ ≤ 1 / 16 := by
      rw [hδ]
      calc ((1 : ℝ) / 2) ^ (k + 3) ≤ (1 / 2) ^ 4 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1 / 16 := by norm_num
    set M := max (errorNorm Γ x₀) 1 with hMdef
    have hM1 : 1 ≤ M := le_max_right _ _
    have hMpos : 0 < M := by linarith
    set c : ℝ := 32 * δ / 7 with hc
    have hgeo : ∀ n, errorNorm Γ (z n) ≤ c + (9 / 16) ^ n * M := by
      intro n
      induction n with
      | zero =>
          have := hM 0
          simp only [pow_zero, one_mul]
          have : 0 ≤ c := by rw [hc]; positivity
          linarith
      | succ n ih =>
          have h1 := hrec n
          have h2 : (1 / 2 + δ) * errorNorm Γ (z n) ≤ 9 / 16 * errorNorm Γ (z n) :=
            mul_le_mul_of_nonneg_right (by linarith) (hξ0 n)
          have h3 : 9 / 16 * errorNorm Γ (z n) ≤ 9 / 16 * (c + (9 / 16) ^ n * M) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
          have h4 : (9 / 16 : ℝ) ^ (n + 1) * M = 9 / 16 * ((9 / 16) ^ n * M) := by ring
          rw [h4]
          rw [hc] at h3 ⊢
          linarith
    have hL : 0 < Real.logb 2 (16 / 9 : ℝ) :=
      Real.logb_pos (by norm_num) (by norm_num)
    have hn' : (k + 2 + Real.logb 2 M) ≤ n * Real.logb 2 (16 / 9) :=
      (div_le_iff₀ hL).mp hn
    have hP : (2 : ℝ) ^ (k + 2) * M ≤ (16 / 9) ^ n := by
      have h1 : Real.logb 2 ((2 : ℝ) ^ (k + 2) * M) ≤ Real.logb 2 ((16 / 9 : ℝ) ^ n) := by
        rw [Real.logb_mul (by positivity) hMpos.ne', Real.logb_pow, Real.logb_pow,
          Real.logb_self_eq_one (by norm_num)]
        push_cast
        linarith
      exact (Real.logb_le_logb (by norm_num) (by positivity) (by positivity)).mp h1
    have hQ : (9 / 16 : ℝ) ^ n * M ≤ (1 / 2) ^ (k + 2) := by
      have hPQ : (9 / 16 : ℝ) ^ n * (16 / 9) ^ n = 1 := by
        rw [← mul_pow]; norm_num
      have hQpos : 0 < (9 / 16 : ℝ) ^ n := by positivity
      have h2 : (9 / 16 : ℝ) ^ n * ((2 : ℝ) ^ (k + 2) * M) ≤ 1 := by
        calc _ ≤ (9 / 16 : ℝ) ^ n * (16 / 9) ^ n := mul_le_mul_of_nonneg_left hP hQpos.le
          _ = 1 := hPQ
      have h3 : (2 : ℝ) ^ (k + 2) * ((9 / 16 : ℝ) ^ n * M) ≤ 1 := by linarith
      have h4 : (1 / 2 : ℝ) ^ (k + 2) * (2 : ℝ) ^ (k + 2) = 1 := by
        rw [← mul_pow]; norm_num
      have h5 : 0 < (1 / 2 : ℝ) ^ (k + 2) := by positivity
      nlinarith [mul_nonneg h5.le (sub_nonneg.2 h3)]
    have hcδ : c ≤ 4 / 7 * (1 / 2 : ℝ) ^ k := by
      rw [hc, hδ]
      have : ((1 : ℝ) / 2) ^ (k + 3) = (1 / 2) ^ k * (1 / 8) := by
        rw [pow_add]; norm_num
      rw [this]; nlinarith
    have hk2 : (1 / 2 : ℝ) ^ (k + 2) = (1 / 2) ^ k * (1 / 4) := by rw [pow_add]; norm_num
    have hpos : 0 < (1 / 2 : ℝ) ^ k := by positivity
    have := hgeo n
    rw [hk2] at hQ
    nlinarith

omit [DecidableEq V] in
/-- `κ` is antitone in the state, on nonnegative states at a positive charge. -/
lemma chargeSlack_anti (hγ : G.IsPositiveCharge γ) {y y' : V → ℝ} (hy : ∀ S, 0 ≤ y S)
    (hyy : ∀ S, y S ≤ y' S) : chargeSlack G γ y' ≤ chargeSlack G γ y := by
  rcases isEmpty_or_nonempty (Σ R : V, G.Production R) with hE | hN
  · simp [chargeSlack, Set.range_eq_empty]
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨q, rfl⟩
    have h : chargeSlack G γ y' ≤ γ q.1 q.2 / G.prodCharge γ y' q.2 :=
      csInf_le (Set.finite_range _).bddBelow ⟨q, rfl⟩
    refine h.trans ?_
    exact div_le_div_of_nonneg_left (hγ q.1 q.2).le (prodCharge_pos_of_pos_charge hγ hy q.2)
      (prodCharge_mono hyy q.2)

/-- **The rounded Newton solve**: the window is `ε_n = δ·κ(y_n)/2` with `κ(y) = min_p γ(p)/γ_y(p)`.
Here `Γ` is a nonnegative fixed point of the charged operator at `γ` and `m`, `γ` is a positive
charge, `m` unnormalised shares and `x₀` a supersolution. Also `δ = 2^(−k−3)`, `z_0 = x₀` and, with
`y_n = N(z_n)`, each `z_{n+1}` lies between `(1+δ)·y_n` and `(1+ε_n)(1+δ)·y_n`. -/
theorem roundedNewton (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ) {x₀ : V → ℝ} (hx₀ : G.IsSupersolution γ m x₀)
    {δ : ℝ} (k : ℕ) (hδ : δ = (1 / 2) ^ (k + 3)) {z : ℕ → V → ℝ} (hz0 : z 0 = x₀)
    (hz1 : ∀ n S, (1 + δ) * G.newtonStep γ m (z n) S ≤ z (n + 1) S)
    (hz2 : ∀ n S, z (n + 1) S ≤
      (1 + δ * chargeSlack G γ (G.newtonStep γ m (z n)) / 2) *
        ((1 + δ) * G.newtonStep γ m (z n) S)) :
    (∀ n, G.IsSupersolution γ m (z n) ∧ G.IsSupersolution γ m (G.newtonStep γ m (z n)) ∧
      (∀ S, Γ S ≤ G.newtonStep γ m (z n) S) ∧ (∀ S, G.newtonStep γ m (z n) S ≤ z n S)) ∧
    (∀ n, errorNorm Γ (z (n + 1)) ≤ (1 / 2 + δ) * errorNorm Γ (z n) + 2 * δ) ∧
    (∀ n, errorNorm Γ (z n) ≤ max (errorNorm Γ x₀) 1) ∧
    (1 ≤ k → ∀ n : ℕ,
      (k + 2 + Real.logb 2 (max (errorNorm Γ x₀) 1)) / Real.logb 2 (16 / 9) ≤ n →
        errorNorm Γ (z n) ≤ (1 / 2) ^ k) := by
  have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
  have hy : ∀ n, G.IsSupersolution γ m (z n) → ∀ S, 0 ≤ G.newtonStep γ m (z n) S := fun n h =>
    (isSupersolution_newtonStep hγ hm hΓ h.1
      (realRadius_tangentMap_lt_one_of_isSupersolution hγ hm h)).1
  refine roundedNewton_of_window hγ hm hΓ hx₀ k hδ (ε := fun n =>
    δ * chargeSlack G γ (G.newtonStep γ m (z n)) / 2) hz0 (fun n h => ?_)
    (fun n h R p => ?_) hz1 hz2
  · have := chargeSlack_nonneg hγ (hy n h)
    positivity
  · have h1 := chargeSlack_mul_le hγ (hy n h) R p
    have : δ * chargeSlack G γ (G.newtonStep γ m (z n)) / 2 *
        G.prodCharge γ (G.newtonStep γ m (z n)) p
        = δ / 2 * (chargeSlack G γ (G.newtonStep γ m (z n)) *
          G.prodCharge γ (G.newtonStep γ m (z n)) p) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)

/-- **The window never closes** (the load-bearing step of the bit bound): along the iteration,
`κ(y_n) ≥ κ₀ := κ((1 + max(ξ(x₀), 1))·x₀)`. Here `Γ` is a nonnegative fixed point of the charged
operator at `γ` and `m`, `γ` is a positive charge, `m` unnormalised shares and `x₀` a supersolution.
Also `δ = 2^(−k−3)`, `z_0 = x₀` and, with `y_n = N(z_n)`, each `z_{n+1}` lies between `(1+δ)·y_n`
and `(1+δ·κ(y_n)/2)(1+δ)·y_n`. -/
theorem chargeSlack_newtonStep_ge (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ) {x₀ : V → ℝ} (hx₀ : G.IsSupersolution γ m x₀)
    {δ : ℝ} (k : ℕ) (hδ : δ = (1 / 2) ^ (k + 3)) {z : ℕ → V → ℝ} (hz0 : z 0 = x₀)
    (hz1 : ∀ n S, (1 + δ) * G.newtonStep γ m (z n) S ≤ z (n + 1) S)
    (hz2 : ∀ n S, z (n + 1) S ≤
      (1 + δ * chargeSlack G γ (G.newtonStep γ m (z n)) / 2) *
        ((1 + δ) * G.newtonStep γ m (z n) S))
    (n : ℕ) :
    chargeSlack G γ (fun S => (1 + max (errorNorm Γ x₀) 1) * x₀ S) ≤
      chargeSlack G γ (G.newtonStep γ m (z n)) := by
  obtain ⟨hsup, -, hM, -⟩ := roundedNewton hγ hm hΓ hx₀ k hδ hz0 hz1 hz2
  obtain ⟨hs, hys, hΓy, hyz⟩ := hsup n
  have hpos := UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm hΓ
  have hΓx : ∀ S, Γ S ≤ x₀ S :=
    ChargedSolveBracket.le_of_isSubsolution_of_isSupersolution hγ hm hΓ.isSubsolution hx₀
  have hM1 : 1 ≤ max (errorNorm Γ x₀) 1 := le_max_right _ _
  refine chargeSlack_anti hγ (fun S => hys.1 S) (fun S => ?_)
  have h1 : z n S ≤ (1 + errorNorm Γ (z n)) * Γ S := by
    have h2 : |z n S - Γ S| ≤ errorNorm Γ (z n) * Γ S := by
      have h := Matrix.abs_le_weightedSupNorm_mul Γ (errorVec Γ (z n)) (hpos S)
      simp only [errorVec_apply] at h
      exact h
    have := le_abs_self (z n S - Γ S)
    nlinarith
  have h3 : (1 + errorNorm Γ (z n)) * Γ S ≤ (1 + max (errorNorm Γ x₀) 1) * x₀ S :=
    mul_le_mul (by linarith [hM n]) (hΓx S) (hpos S).le (by linarith)
  exact (hyz S).trans (h1.trans h3)

end RoundedNewton

end Skeleton

end PricedGrammars

end

