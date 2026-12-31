/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.RechargedSetWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.ProductionChargePositive
import PricedGrammars.Pricing.ChargeRescale

/-!
# A set re-charge whose log-sum never falls below its start

On the four-rule grammar of `RechargedSetWitness`, at equal shares, the four productions of the
cheapened set are multiplied by `e^{−z}`. The sum `L(z)` of the logarithms of their probabilities
is not monotone in `z`; here it is shown that `L(0) ≤ L(z)` at every `z ≥ 0`.

## Main results

* `RechargedSetWitness.logSum_chart_zero_le` — `L(0) ≤ L(z)` for every `z ≥ 0`.

## Modeling decisions

* With the solved charges `a, b, c, d` of the four rules at the factor `e = e^{−z}`, the product of
  the four probabilities is `a b c d` over `135 e (5.97 e + a + b)(0.52 e + d)(0.51 e + a + b)`.
* For `0.31 ≤ e ≤ 1` the comparison with `e = 1` uses that the solved charges at `e` are at least
  `e` times those at `1`. For `e ≤ 0.31` the solved charges are bracketed on four intervals of
  `e`, the last of them reaching `0`, by rational sub- and supersolutions.

## Scope

One grammar, one charge, one set of productions and equal shares. That the sum is not monotone is
`RechargedSetWitness.logSum_chart_not_monotone`; nothing is claimed of other sets or grammars.

## Tags

witness, re-charge, solved charge, bracket
-/

@[expose] public section

namespace PricedGrammars

namespace RechargedSetWitness

open Skeleton ChargeRescale

/-- The solved charges of the witness at the factor `e`, at equal shares. -/
noncomputable def solved (e : ℝ) : Fin 4 → ℝ :=
  skeleton.chargedLfp (chargeAt e) skeleton.equalShares

/-- At a positive factor and equal shares the solved charges of the witness are a nonnegative fixed
point. -/
theorem isNonnegFixedPoint_solved {e : ℝ} (he : 0 < e) :
    skeleton.IsNonnegFixedPoint (chargeAt e) skeleton.equalShares (solved e) :=
  ChargedLfp.isNonnegFixedPoint_chargedLfp (chargeAt_pos he) isShareVector_equalShares.1 productive

/-- At a positive factor every solved charge of the witness is positive. -/
theorem solved_pos {e : ℝ} (he : 0 < e) (R : Fin 4) : 0 < solved e R := by
  rw [← (isNonnegFixedPoint_solved he).2 R]
  exact chargedPhiAtShares_pos isShareVector_equalShares.1
    (fun p => prodCharge_pos_of_pos_charge (chargeAt_pos he) (isNonnegFixedPoint_solved he).1 p)

/-- At a positive factor and equal shares, the four cheapened rows of the chart of the witness,
written in the solved charges. -/
theorem chart_rows_eq {e : ℝ} (he : 0 < e) :
    skeleton.chart (chargeAt e) skeleton.equalShares 0 (1 : Fin 3) =
        solved e 0 / (3 * (e * (597 / 100) + solved e 0 + solved e 1)) ∧
      skeleton.chart (chargeAt e) skeleton.equalShares 1 (2 : Fin 3) =
        solved e 1 / (3 * (e * (125 / 100))) ∧
      skeleton.chart (chargeAt e) skeleton.equalShares 2 (1 : Fin 4) =
        solved e 2 / (4 * (e * (52 / 100) + solved e 3)) ∧
      skeleton.chart (chargeAt e) skeleton.equalShares 3 (0 : Fin 3) =
        solved e 3 / (3 * (e * (51 / 100) + solved e 0 + solved e 1)) := by
  have h := ChargedLfp.chart_eq_pricingOutput (chargeAt_pos he) isShareVector_equalShares.1
    (isNonnegFixedPoint_solved he)
  rw [h]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [pricingOutput_apply, prodCharge_zero_one, prodCharge_one_two, prodCharge_two_one,
      prodCharge_three_zero, equalShares, unitCharge, show skeleton.n 0 = 3 from rfl,
      show skeleton.n 1 = 3 from rfl, show skeleton.n 2 = 4 from rfl,
      show skeleton.n 3 = 3 from rfl]

/-- At a positive factor, the pricing equation of the witness at `R1`, read as the probability of
`R1 → ⟨⟩`. -/
theorem solved_one_div {e : ℝ} (he : 0 < e) :
    solved e 1 / (3 * (e * (125 / 100))) =
      1 - solved e 1 / (3 * (301 / 100 + solved e 0)) -
        solved e 1 / (3 * (453 / 100 + solved e 2 + solved e 1)) := by
  have ha := solved_pos he 0
  have hb := solved_pos he 1
  have hc := solved_pos he 2
  have h := (isNonnegFixedPoint_solved he).2 1
  rw [chargedPhiAtShares_rule_one] at h
  have hs : 0 < (301 / 100 + solved e 0)⁻¹ + (453 / 100 + solved e 2 + solved e 1)⁻¹ +
      (e * (125 / 100))⁻¹ := by positivity
  rw [div_eq_iff hs.ne'] at h
  have h3 : ∀ x : ℝ, solved e 1 / (3 * x) = solved e 1 * x⁻¹ / 3 := fun x => by
    rw [div_eq_mul_inv, mul_inv]; ring
  rw [h3, h3, h3]
  linarith

/-- On the witness at equal shares, a subsolution at a positive factor `e` lies below the solved
charges at `e`. -/
theorem le_solved {e : ℝ} (he : 0 < e) {Γ : Fin 4 → ℝ}
    (h : skeleton.IsSubsolution (chargeAt e) skeleton.equalShares Γ) (R : Fin 4) :
    Γ R ≤ solved e R :=
  ChargedSolveBracket.le_of_isSubsolution_of_isSupersolution (chargeAt_pos he)
    isShareVector_equalShares.1 h (isNonnegFixedPoint_solved he).isSupersolution R

/-- On the witness at equal shares, a supersolution at a positive factor `e` lies above the solved
charges at `e`. -/
theorem solved_le {e : ℝ} (he : 0 < e) {Γ : Fin 4 → ℝ}
    (h : skeleton.IsSupersolution (chargeAt e) skeleton.equalShares Γ) (R : Fin 4) :
    solved e R ≤ Γ R :=
  ChargedSolveBracket.le_of_isSubsolution_of_isSupersolution (chargeAt_pos he)
    isShareVector_equalShares.1 (isNonnegFixedPoint_solved he).isSubsolution h R

/-- The solved charges of the witness are nondecreasing in the positive factor. -/
theorem solved_mono {e e' : ℝ} (he : 0 < e) (h : e ≤ e') (R : Fin 4) :
    solved e R ≤ solved e' R :=
  SolveSensitivity.chargedLfp_mono_charge productive (chargeAt_pos he)
    (chargeAt_pos (he.trans_le h)) isShareVector_equalShares.1 (fun R p => chargeAt_mono h R p) R

/-- For `0 < e ≤ 1` the solved charges of the witness at `e` are at least `e` times those at `1`. -/
theorem mul_solved_one_le {e : ℝ} (he : 0 < e) (h1 : e ≤ 1) (R : Fin 4) :
    e * solved 1 R ≤ solved e R := by
  have hpos : skeleton.IsPositiveCharge (e • chargeAt 1) := fun R p =>
    mul_pos he (chargeAt_pos one_pos R p)
  have h := SolveSensitivity.chargedLfp_mono_charge productive hpos (chargeAt_pos he)
    isShareVector_equalShares.1 (fun R p => ?_) R
  · rw [chargedLfp_smul _ _ _ he.le] at h
    exact h
  · change e * chargeAt 1 R p ≤ chargeAt e R p
    unfold chargeAt
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by split <;> norm_num)
    split_ifs
    · exact (mul_one e).le
    · exact (mul_one e).trans_le h1

/-- The product of the four cheapened rows of the witness, at the factor `e` and equal shares. -/
noncomputable def rowProduct (e : ℝ) : ℝ :=
  solved e 0 / (3 * (e * (597 / 100) + solved e 0 + solved e 1)) *
    (solved e 1 / (3 * (e * (125 / 100)))) * (solved e 2 / (4 * (e * (52 / 100) + solved e 3))) *
    (solved e 3 / (3 * (e * (51 / 100) + solved e 0 + solved e 1)))

/-- On the witness, an upper bound of the product of the four cheapened rows at `e = 1`, and bounds
of the first two solved charges there. -/
theorem rowProduct_one_le :
    rowProduct 1 ≤ 0.00447 ∧ 2.7726 ≤ solved 1 0 ∧ solved 1 0 ≤ 2.7727 ∧ 2.8619 ≤ solved 1 1 ∧
      solved 1 1 ≤ 2.862 := by
  have hsub := isSubsolution_vec (e := 1)
    (a := 2.77266919) (b := 2.86194849)
    (c := 5.88730207) (d := 6.05876132) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hsup := isSupersolution_vec (e := 1)
    (a := 2.77267475) (b := 2.86195423)
    (c := 5.88731385) (d := 6.05877345) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l0 := le_solved one_pos hsub 0
  have l1 := le_solved one_pos hsub 1
  have u0 := solved_le one_pos hsup 0
  have u1 := solved_le one_pos hsup 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at l0 l1 u0 u1
  refine ⟨?_, by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨-, b₁, -, b₂, -, b₃, -, b₄⟩ := chart_rows_zero
  rw [show Real.exp (-0) = 1 by simp] at b₁ b₂ b₃ b₄
  obtain ⟨h₁, h₂, h₃, h₄⟩ := chart_rows_eq one_pos
  rw [h₁] at b₁
  rw [h₂] at b₂
  rw [h₃] at b₃
  rw [h₄] at b₄
  have p0 := solved_pos one_pos 0
  have p1 := solved_pos one_pos 1
  have p2 := solved_pos one_pos 2
  have p3 := solved_pos one_pos 3
  calc rowProduct 1 ≤ 0.07964286 * 0.7631878 * 0.2237243 * 0.3286765 := by
        unfold rowProduct
        gcongr
    _ ≤ 0.00447 := by norm_num

/-- **Near the start**: on the witness, for `0.31 ≤ e ≤ 1` the product of the four cheapened rows at
`e` is at least the product at `1`. -/
theorem rowProduct_one_le_of_le {e : ℝ} (h0 : 0.31 ≤ e) (h1 : e ≤ 1) :
    rowProduct 1 ≤ rowProduct e := by
  have he : 0 < e := lt_of_lt_of_le (by norm_num) h0
  obtain ⟨-, la, ua, lb, ub⟩ := rowProduct_one_le
  have a0 := solved_pos one_pos 0
  have b0 := solved_pos one_pos 1
  have c0 := solved_pos one_pos 2
  have d0 := solved_pos one_pos 3
  have hmA := solved_mono he h1 0
  have hmB := solved_mono he h1 1
  have hA := mul_solved_one_le he h1 0
  have hB := mul_solved_one_le he h1 1
  have hC := mul_solved_one_le he h1 2
  have hD := mul_solved_one_le he h1 3
  have hd := solved_pos he 3
  unfold rowProduct
  generalize solved 1 0 = a₀ at *
  generalize solved 1 1 = b₀ at *
  generalize solved 1 2 = c₀ at *
  generalize solved 1 3 = d₀ at *
  generalize solved e 2 = c at *
  generalize solved e 3 = d at *
  -- the growth of the first two solved charges after rescaling by `1 / e`
  obtain ⟨x, hx⟩ : ∃ x, solved e 0 = e * a₀ * (1 + x) :=
    ⟨solved e 0 / (e * a₀) - 1, by field_simp; ring⟩
  obtain ⟨y, hy⟩ : ∃ y, solved e 1 = e * b₀ * (1 + y) :=
    ⟨solved e 1 / (e * b₀) - 1, by field_simp; ring⟩
  rw [hx] at hA hmA ⊢
  rw [hy] at hB hmB ⊢
  have hea : 0 < e * a₀ := mul_pos he a0
  have heb : 0 < e * b₀ := mul_pos he b0
  have hx0 : 0 ≤ x := by nlinarith
  have hy0 : 0 ≤ y := by nlinarith
  have hx2 : x ≤ 2.3 := by
    have : e * (1 + x) ≤ 1 := by
      refine le_of_mul_le_mul_right ?_ a0
      linarith
    nlinarith
  have hy2 : y ≤ 2.3 := by
    have : e * (1 + y) ≤ 1 := by
      refine le_of_mul_le_mul_right ?_ b0
      linarith
    nlinarith
  set A := 597 / 100 + a₀ + b₀ with hAdef
  set B := 51 / 100 + a₀ + b₀ with hBdef
  have hApos : 0 < A := by positivity
  have hBpos : 0 < B := by positivity
  have hAB : 71.3 ≤ A * B := by
    have h1 : (11.6045 : ℝ) ≤ A := by linarith
    have h2 : (6.1445 : ℝ) ≤ B := by linarith
    calc (71.3 : ℝ) ≤ 11.6045 * 6.1445 := by norm_num
      _ ≤ A * B := mul_le_mul h1 h2 (by norm_num) hApos.le
  have hABu : A + B ≤ 17.7494 := by linarith
  -- the comparison of the two sums
  have key : (A + a₀ * x + b₀ * y) * (B + a₀ * x + b₀ * y) ≤ (1 + x) * (1 + y) * (A * B) := by
    have k1 : (A + B) * a₀ + a₀ ^ 2 * x ≤ 71.3 := by
      have h1 : (A + B) * a₀ ≤ 17.7494 * 2.7727 :=
        mul_le_mul hABu ua a0.le (by norm_num)
      have h2 : a₀ ^ 2 * x ≤ 2.7727 ^ 2 * 2.3 :=
        mul_le_mul (pow_le_pow_left₀ a0.le ua 2) hx2 hx0 (by norm_num)
      linarith [show (17.7494 : ℝ) * 2.7727 + 2.7727 ^ 2 * 2.3 ≤ 71.3 by norm_num]
    have k2 : (A + B) * b₀ + b₀ ^ 2 * y ≤ 71.3 := by
      have h1 : (A + B) * b₀ ≤ 17.7494 * 2.862 :=
        mul_le_mul hABu ub b0.le (by norm_num)
      have h2 : b₀ ^ 2 * y ≤ 2.862 ^ 2 * 2.3 :=
        mul_le_mul (pow_le_pow_left₀ b0.le ub 2) hy2 hy0 (by norm_num)
      linarith [show (17.7494 : ℝ) * 2.862 + 2.862 ^ 2 * 2.3 ≤ 71.3 by norm_num]
    have k3 : 2 * (a₀ * b₀) ≤ 71.3 := by nlinarith
    nlinarith [mul_nonneg hx0 (sub_nonneg.2 (k1.trans hAB)),
      mul_nonneg hy0 (sub_nonneg.2 (k2.trans hAB)),
      mul_nonneg (mul_nonneg hx0 hy0) (sub_nonneg.2 (k3.trans hAB))]
  have e1 : e * (597 / 100) + e * a₀ * (1 + x) + e * b₀ * (1 + y) =
      e * (A + a₀ * x + b₀ * y) := by rw [hAdef]; ring
  have e2 : e * (51 / 100) + e * a₀ * (1 + x) + e * b₀ * (1 + y) =
      e * (B + a₀ * x + b₀ * y) := by rw [hBdef]; ring
  have hU : 0 < A + a₀ * x + b₀ * y := by positivity
  have hW : 0 < B + a₀ * x + b₀ * y := by positivity
  rw [e1, e2, one_mul, one_mul, one_mul, one_mul, ← hAdef, ← hBdef]
  have hc : 0 < c := lt_of_lt_of_le (mul_pos he c0) hC
  -- the factors of `c` and `d`, then the two products
  have f1 : c₀ * d₀ / (52 / 100 + d₀) ≤ c * d / (e * (e * (52 / 100) + d)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have g1 : d₀ * (e * (52 / 100) + d) ≤ d * (52 / 100 + d₀) := by nlinarith
    calc c₀ * d₀ * (e * (e * (52 / 100) + d)) = e * c₀ * (d₀ * (e * (52 / 100) + d)) := by ring
      _ ≤ c * (d * (52 / 100 + d₀)) := mul_le_mul hC g1 (by positivity) hc.le
      _ = c * d * (52 / 100 + d₀) := by ring
  have f2 : a₀ * b₀ / (A * B) ≤
      a₀ * b₀ * ((1 + x) * (1 + y)) / ((A + a₀ * x + b₀ * y) * (B + a₀ * x + b₀ * y)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc a₀ * b₀ * ((A + a₀ * x + b₀ * y) * (B + a₀ * x + b₀ * y)) ≤
        a₀ * b₀ * ((1 + x) * (1 + y) * (A * B)) := mul_le_mul_of_nonneg_left key (by positivity)
      _ = a₀ * b₀ * ((1 + x) * (1 + y)) * (A * B) := by ring
  calc _ = a₀ * b₀ / (A * B) * (c₀ * d₀ / (52 / 100 + d₀)) / 135 := by
        field_simp
        ring
    _ ≤ a₀ * b₀ * ((1 + x) * (1 + y)) / ((A + a₀ * x + b₀ * y) * (B + a₀ * x + b₀ * y)) *
          (c * d / (e * (e * (52 / 100) + d))) / 135 :=
        div_le_div_of_nonneg_right (mul_le_mul f2 f1 (by positivity) (by positivity)) (by norm_num)
    _ = _ := by
        field_simp
        ring

/-- **Away from the start**: for `0 < e ≤ h` on the witness, the product of the four cheapened rows
at `e` is at least `0.00447` if the lower bound of it that bounds of the solved charges at `e` give,
with `h` in place of `e` in the denominators, is at least `0.00447`. Here the lower bounds of the
solved charges are positive, and the lower bound of the row of `R1 → ⟨⟩` is nonnegative. -/
theorem le_rowProduct {e h al cl dl ah bh dh : ℝ} (he : 0 < e) (heh : e ≤ h)
    (hal : 0 < al) (hcl : 0 < cl) (hdl : 0 < dl) (la : al ≤ solved e 0) (lc : cl ≤ solved e 2)
    (ld : dl ≤ solved e 3) (ua : solved e 0 ≤ ah) (ub : solved e 1 ≤ bh) (ud : solved e 3 ≤ dh)
    (hpos : 0 ≤ 1 - bh / (3 * (301 / 100 + al)) - bh / (3 * (453 / 100 + cl)))
    (hnum : 0.00447 ≤ al / (3 * (h * (597 / 100) + ah + bh)) *
      (1 - bh / (3 * (301 / 100 + al)) - bh / (3 * (453 / 100 + cl))) *
      (cl / (4 * (h * (52 / 100) + dh))) * (dl / (3 * (h * (51 / 100) + ah + bh)))) :
    0.00447 ≤ rowProduct e := by
  have pa := solved_pos he 0
  have pb := solved_pos he 1
  have pc := solved_pos he 2
  have pd := solved_pos he 3
  have r1 : 1 - bh / (3 * (301 / 100 + al)) - bh / (3 * (453 / 100 + cl)) ≤
      solved e 1 / (3 * (e * (125 / 100))) := by
    rw [solved_one_div he]
    have hbh : 0 ≤ bh := pb.le.trans ub
    have q1 : solved e 1 / (3 * (301 / 100 + solved e 0)) ≤ bh / (3 * (301 / 100 + al)) := by
      gcongr
    have q2 : solved e 1 / (3 * (453 / 100 + solved e 2 + solved e 1)) ≤
        bh / (3 * (453 / 100 + cl)) := by
      refine div_le_div₀ hbh ub (by positivity) ?_
      linarith
    linarith
  have ph := he.trans_le heh
  have pah := pa.trans_le ua
  have pbh := pb.trans_le ub
  have pdh := pd.trans_le ud
  refine hnum.trans ?_
  unfold rowProduct
  gcongr

/-- **On the witness, the product of the four cheapened rows at every factor in `(0, 1]` is at least
that at `1`.** -/
theorem rowProduct_one_le_rowProduct {e : ℝ} (he : 0 < e) (h1 : e ≤ 1) :
    rowProduct 1 ≤ rowProduct e := by
  rcases le_total 0.31 e with h | h
  · exact rowProduct_one_le_of_le h h1
  refine rowProduct_one_le.1.trans ?_
  -- the solved charges between two bracket vectors
  have hbr : ∀ {lo hi : ℝ} {Γlo Γhi : Fin 4 → ℝ}, 0 < lo → lo ≤ e → e ≤ hi →
      skeleton.IsSubsolution (chargeAt lo) skeleton.equalShares Γlo →
      skeleton.IsSupersolution (chargeAt hi) skeleton.equalShares Γhi →
      ∀ R, Γlo R ≤ solved e R ∧ solved e R ≤ Γhi R := fun hlo h2 h3 hs hS R =>
    ⟨(le_solved hlo hs R).trans (solved_mono hlo h2 R),
      (solved_mono he h3 R).trans (solved_le (he.trans_le h3) hS R)⟩
  rcases le_total 0.172 e with h2 | h2
  · have hb := hbr (by norm_num) h2 h
      (isSubsolution_vec (a := 2.2478) (b := 0.6018) (c := 2.0508) (d := 2.8357) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num))
      (isSupersolution_vec (a := 2.4277) (b := 1.0416) (c := 2.9043) (d := 3.4929) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num))
    exact le_rowProduct (al := 2.2478) (cl := 2.0508) (dl := 2.8357) (ah := 2.4277) (bh := 1.0416)
      (dh := 3.4929) he h (by norm_num) (by norm_num) (by norm_num) (hb 0).1 (hb 2).1 (hb 3).1
      (hb 0).2 (hb 1).2 (hb 3).2 (by norm_num) (by norm_num)
  rcases le_total 0.07 e with h3 | h3
  · have hb := hbr (by norm_num) h3 h2
      (isSubsolution_vec (a := 2.0257) (b := 0.2542) (c := 1.2777) (d := 2.2835) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num))
      (isSupersolution_vec (a := 2.2515) (b := 0.6029) (c := 2.0542) (d := 2.8404) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num))
    exact le_rowProduct (al := 2.0257) (cl := 1.2777) (dl := 2.2835) (ah := 2.2515) (bh := 0.6029)
      (dh := 2.8404) he h2 (by norm_num) (by norm_num) (by norm_num) (hb 0).1 (hb 2).1 (hb 3).1
      (hb 0).2 (hb 1).2 (hb 3).2 (by norm_num) (by norm_num)
  rcases le_total 0.012 e with h4 | h4
  · have hb := hbr (by norm_num) h4 h3
      (isSubsolution_vec (a := 1.8033) (b := 0.0446) (c := 0.7282) (d := 1.9078) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num))
      (isSupersolution_vec (a := 2.029) (b := 0.2547) (c := 1.2799) (d := 2.2872) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num))
    exact le_rowProduct (al := 1.8033) (cl := 0.7282) (dl := 1.9078) (ah := 2.029) (bh := 0.2547)
      (dh := 2.2872) he h3 (by norm_num) (by norm_num) (by norm_num) (hb 0).1 (hb 2).1 (hb 3).1
      (hb 0).2 (hb 1).2 (hb 3).2 (by norm_num) (by norm_num)
  -- the last interval reaches `0`: one vector is a subsolution at every positive factor
  have hsub : skeleton.IsSubsolution (chargeAt e) skeleton.equalShares
      ![1.735, 0, 0.596, 1.816] := by
    refine isSubsolution_vec (by norm_num) le_rfl (by norm_num) (by norm_num) ?_ (by positivity)
      ?_ ?_
    · refine le_trans (by norm_num : (1.735 : ℝ) ≤
        3 / ((109 / 100)⁻¹ + (0 * (597 / 100) + 1.735 + 0)⁻¹ + (64 / 100 + 2 * 1.816)⁻¹)) ?_
      gcongr
    · refine le_trans (by norm_num : (0.596 : ℝ) ≤
        4 / ((175 / 1000 + 0)⁻¹ + (0 * (52 / 100) + 1.816)⁻¹ + (17 / 100 + 1.735 + 1.816)⁻¹ +
          (56 / 10 + 0.596)⁻¹)) ?_
      gcongr
    · refine le_trans (by norm_num : (1.816 : ℝ) ≤
        3 / ((0 * (51 / 100) + 1.735 + 0)⁻¹ + (49 / 100 + 1.816 + 0)⁻¹ + (156 / 100 + 0)⁻¹)) ?_
      gcongr
  have hS := isSupersolution_vec (e := 0.012) (a := 1.8063) (b := 0.0448) (c := 0.7294) (d := 1.911)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hl := le_solved he hsub
  have hu : ∀ R, solved e R ≤ ![1.8063, 0.0448, 0.7294, 1.911] R := fun R =>
    (solved_mono he h4 R).trans (solved_le (by norm_num) hS R)
  exact le_rowProduct (al := 1.735) (cl := 0.596) (dl := 1.816) (ah := 1.8063) (bh := 0.0448)
      (dh := 1.911) he h4 (by norm_num) (by norm_num) (by norm_num) (hl 0) (hl 2) (hl 3)
    (hu 0) (hu 1) (hu 3) (by norm_num) (by norm_num)

/-- **The log-sum never falls below its start.** On the witness at equal shares, with `P_z` the
chart at the re-charge `z` and `L(z) = Σ_q ln P_z(q)` over the four cheapened productions,
`L(0) ≤ L(z)` at every `z ≥ 0`. -/
theorem logSum_chart_zero_le :
    let L : ℝ → ℝ := fun z =>
      Real.log (skeleton.chart (chargeAt (Real.exp (-z))) skeleton.equalShares 0 (1 : Fin 3)) +
        Real.log (skeleton.chart (chargeAt (Real.exp (-z))) skeleton.equalShares 1 (2 : Fin 3)) +
        Real.log (skeleton.chart (chargeAt (Real.exp (-z))) skeleton.equalShares 2 (1 : Fin 4)) +
        Real.log (skeleton.chart (chargeAt (Real.exp (-z))) skeleton.equalShares 3 (0 : Fin 3))
    ∀ z, 0 ≤ z → L 0 ≤ L z := by
  intro L z hz
  have hL : ∀ z, L z = Real.log (rowProduct (Real.exp (-z))) := fun z => by
    have he := Real.exp_pos (-z)
    obtain ⟨h₁, h₂, h₃, h₄⟩ := chart_rows_eq he
    have p0 := solved_pos he 0
    have p1 := solved_pos he 1
    have p2 := solved_pos he 2
    have p3 := solved_pos he 3
    simp only [L, h₁, h₂, h₃, h₄, rowProduct]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
  have hpos : 0 < rowProduct 1 := by
    have p0 := solved_pos one_pos 0
    have p1 := solved_pos one_pos 1
    have p2 := solved_pos one_pos 2
    have p3 := solved_pos one_pos 3
    unfold rowProduct
    positivity
  rw [hL, hL, neg_zero, Real.exp_zero]
  exact Real.log_le_log hpos
    (rowProduct_one_le_rowProduct (Real.exp_pos _) (Real.exp_le_one_iff.2 (by linarith)))

end RechargedSetWitness

end PricedGrammars
