/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.DerivationLaw.Census.CensusPressure
public import PricedGrammars.Witness.PathRuleSpreadWitness
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import PricedGrammars.DerivationLaw.Census.BranchingRulePressure
import PricedGrammars.Pricing.ChargeDepthTail

/-!
# The census gap of one branching rule changes sign at every pricing

On the one-rule skeleton `A → ⟨A⟩^k | ε` with `k ≥ 2` the gap `𝒫(β) − log ρ(M_β)` between the
pressure and the logarithm of the radius of the powered matrix has a closed form at any strictly
positive rows `Q` and every real order `β`:
`((k − 1)/k)·(β·log(Q(ε)/Q(⟨A⟩^k)) − log(k − 1))`. It is affine in the order.

At a pricing output the slope is positive, because the mean matrix `k·Q(⟨A⟩^k)` is below one. So at
every positive charge and every share vector the gap is negative below one order, zero there and
positive above it, and that order lies in `[0, 1)`. At order zero the gap is
`−((k − 1)/k)·log(k − 1)`, whatever the pricing; with ten references it is `−(9/10)·log 9`, below
`−1.9`.

The reason is the tangent point: the pressure is `log(k·Q(⟨A⟩^k)^β·y^(k−1))` at the point `y` where
the tangent to the polynomial of the rule passes through the origin, and `log ρ(M_β)` is
`log(k·Q(⟨A⟩^k)^β)`. The gap is `(k − 1)·log y`.

## Main results

* `CensusGapOneRule.pressure_eq` — the radius of the powered matrix and the pressure, at any
  strictly positive rows and every real order.
* `CensusGapOneRule.exists_gap_sign_change` — at every pricing the gap changes sign exactly once, at
  an order in `[0, 1)`.
* `CensusGapOneRule.gap_ten` — ten references: the gap is at most `−1.9` at order zero and positive
  at order one, at every pricing.

## Modeling decisions

* The skeleton is `PathRuleSpreadWitness.stayRule k`: production `true` references the rule `k`
  times and production `false` references nothing.
* `CensusGapOneRule.pressure_eq` states the pressure in the extended reals, so that the real
  pressure read in the other two statements is its value.
* A pricing is a `Skeleton.PricedGrammar`: a positive charge on each production, any share vector
  and the solved charge.

## Scope

One rule with two productions. The gap at a rule with several branching productions is not computed.
A grammar whose gap is positive at every order `β ≥ 0` at the unit charge and equal shares is in
`CensusGapSigns.gap_pos_of_equalShares`.

## Tags

witness, pressure, powered matrix, census, tangent point
-/

@[expose] public section

open Polynomial

namespace PricedGrammars

namespace CensusGapOneRule

open Skeleton PathRuleSpreadWitness

/-- **`A → ⟨A⟩^k | ε` is admissible** at every positive charge. -/
theorem isAdmissibleGrammar_stayRule (k : ℕ) {γ : (stayRule k).ProdFun}
    (hγ : (stayRule k).IsPositiveCharge γ) : (stayRule k).IsAdmissibleGrammar () γ :=
  ⟨fun _ => CountFlow.UsedReaches.refl, stayRule_productive k, hγ.isActiveCharge ()⟩

/-- **The powered matrix of `A → ⟨A⟩^k | ε`** has the radius `k·Q(⟨A⟩^k)^β` at strictly positive
rows `Q`. -/
theorem realRadius_poweredMatrix_eq (k : ℕ) {Q : (stayRule k).ProdFun} (hQ : ∀ R p, 0 < Q R p)
    (β : ℝ) : ((stayRule k).poweredMatrix Q β).realRadius = k * Q () true ^ β := by
  have hM : (stayRule k).poweredMatrix Q β () () = k * Q () true ^ β := by
    rw [poweredMatrix_apply]
    change ∑ p : Bool, _ = _
    rw [Fintype.sum_bool]
    simp [mul_comm]
  rw [Matrix.realRadius_unit (by
    rw [hM]; exact mul_nonneg (Nat.cast_nonneg k) (Real.rpow_nonneg (hQ () true).le β)), hM]

/-- **The pressure of `A → ⟨A⟩^k | ε` beside the radius of its powered matrix.** For `k ≥ 2`, at any
strictly positive rows `Q` and every real `β`, the radius is `ρ = k·Q(⟨A⟩^k)^β`, positive, and the
pressure is `log ρ + ((k − 1)/k)·(β·log(Q(ε)/Q(⟨A⟩^k)) − log(k − 1))`. -/
theorem pressure_eq {k : ℕ} (hk : 2 ≤ k) {Q : (stayRule k).ProdFun} (hQ : ∀ R p, 0 < Q R p)
    (β : ℝ) :
    ((stayRule k).poweredMatrix Q β).realRadius = k * Q () true ^ β ∧
    0 < ((stayRule k).poweredMatrix Q β).realRadius ∧
    (stayRule k).pressure Q () β = ((Real.log ((stayRule k).poweredMatrix Q β).realRadius +
      ((k : ℝ) - 1) / k * (β * Real.log (Q () false / Q () true) - Real.log ((k : ℝ) - 1)) : ℝ) :
        EReal) := by
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hk0 : (0 : ℝ) < k := by linarith
  have ha := Real.rpow_pos_of_pos (hQ () true) β
  have he := Real.rpow_pos_of_pos (hQ () false) β
  have hrad := realRadius_poweredMatrix_eq k hQ β
  have hrpos : 0 < ((stayRule k).poweredMatrix Q β).realRadius := by rw [hrad]; positivity
  refine ⟨hrad, hrpos, ?_⟩
  obtain ⟨y, hy⟩ := exists_tangentPoint_pressure_eq_log (G := stayRule k) hQ (R := ())
    (fun _ T hT => absurd (Subsingleton.elim T ()) hT) ⟨false, rfl⟩ ⟨true, hk⟩
  obtain ⟨⟨hy0, huniq⟩, hp, -⟩ := hy β
  have hpoly : (stayRule k).selfReferencePolynomial Q β () =
      C (Q () true ^ β) * X ^ k + C (Q () false ^ β) := by
    rw [selfReferencePolynomial]
    change ∑ p : Bool, _ = _
    rw [Fintype.sum_bool]
    simp
  have hd : (derivative ((stayRule k).selfReferencePolynomial Q β ())).eval (y β) =
      k * Q () true ^ β * y β ^ (k - 1) := by
    rw [hpoly]
    simp only [derivative_add, derivative_mul, derivative_C, derivative_X_pow, eval_mul, eval_C,
      eval_pow, eval_X, zero_mul, zero_add, add_zero]
    ring
  have hroot := (huniq (y β) hy0).2 rfl
  rw [hd, hpoly] at hroot
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X] at hroot
  have hpow : y β * y β ^ (k - 1) = y β ^ k := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have hyk : y β ^ k = Q () false ^ β / (Q () true ^ β * ((k : ℝ) - 1)) := by
    rw [eq_div_iff (by positivity)]
    linear_combination -hroot - (k : ℝ) * Q () true ^ β * hpow
  have hlog : (k : ℝ) * Real.log (y β) =
      β * Real.log (Q () false / Q () true) - Real.log ((k : ℝ) - 1) := by
    rw [← Real.log_pow, hyk, Real.log_div he.ne' (by positivity), Real.log_mul ha.ne' hk1.ne',
      Real.log_rpow (hQ () false), Real.log_rpow (hQ () true),
      Real.log_div (hQ () false).ne' (hQ () true).ne']
    ring
  rw [hp, hd, hrad, Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one, ← hlog]
  congr 2
  field_simp

/-- **The gap of `A → ⟨A⟩^k | ε` between the pressure and the logarithm of the powered transfer
radius, in closed form**, read in the reals: for `k ≥ 2`, at strictly positive rows and every real
`β`, `𝒫(β) − log ρ(M_β) = ((k − 1)/k)·(β·log(Q(ε)/Q(⟨A⟩^k)) − log(k − 1))`. -/
theorem gap_eq {k : ℕ} (hk : 2 ≤ k) {Q : (stayRule k).ProdFun} (hQ : ∀ R p, 0 < Q R p) (β : ℝ) :
    (stayRule k).realPressure Q () β - Real.log ((stayRule k).poweredMatrix Q β).realRadius =
      ((k : ℝ) - 1) / k * (β * Real.log (Q () false / Q () true) - Real.log ((k : ℝ) - 1)) := by
  have h : (stayRule k).realPressure Q () β = _ :=
    congrArg EReal.toReal (pressure_eq hk hQ β).2.2
  rw [h, EReal.toReal_coe]
  ring

/-- **The exit outweighs `k − 1` stays**: at every pricing of `A → ⟨A⟩^k | ε` with `k ≥ 1`, the
output satisfies `(k − 1)·P(⟨A⟩^k) < P(ε)`. -/
theorem sub_one_mul_output_lt {k : ℕ} (hk : 1 ≤ k) (P : (stayRule k).PricedGrammar) :
    ((k : ℝ) - 1) * P.output () true < P.output () false := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hsum : P.output () true + P.output () false = 1 := by
    have := P.output_isProperLaw.2 ()
    simpa [Fintype.sum_bool] using this
  have hx := P.solvedCharge_pos ()
  have hc := P.charge_pos () true
  have hm : P.shares () true + P.shares () false = 2 := by
    have := P.isShareVector.2 ()
    simpa [Skeleton.n] using this
  have hm0 := P.isShareVector.1 () false
  have hq : P.prodSolvedCharge () true = P.charge () true + k * P.solvedCharge () := by
    simp [PricedGrammar.prodSolvedCharge]
  have hn : ((stayRule k).n () : ℝ) = 2 := by
    change ((Fintype.card Bool : ℕ) : ℝ) = 2
    norm_num
  have hlt : (k : ℝ) * P.output () true < 1 := by
    rw [P.output_eq_div, hn, hq, ← mul_div_assoc, div_lt_one (by positivity)]
    nlinarith [mul_pos hk0 hx]
  linarith

/-- **At every pricing the gap of `A → ⟨A⟩^k | ε` changes sign exactly once.** For `k ≥ 2`, at
every positive charge and every share vector there is an order `β₀` in `[0, 1)`, positive when
`k ≥ 3`, with the gap `𝒫(β) − log ρ(M_β)` negative at every real `β < β₀`, zero at `β₀` and positive
at every `β > β₀`. At order zero the gap is `−((k − 1)/k)·log(k − 1)`. -/
theorem exists_gap_sign_change {k : ℕ} (hk : 2 ≤ k) (P : (stayRule k).PricedGrammar) :
    (∃ β₀ : ℝ, 0 ≤ β₀ ∧ β₀ < 1 ∧ (3 ≤ k → 0 < β₀) ∧
      (∀ β < β₀, P.realPressure () β - Real.log (P.poweredMatrix β).realRadius < 0) ∧
      P.realPressure () β₀ - Real.log (P.poweredMatrix β₀).realRadius = 0 ∧
      ∀ β > β₀, 0 < P.realPressure () β - Real.log (P.poweredMatrix β).realRadius) ∧
    P.realPressure () 0 - Real.log (P.poweredMatrix 0).realRadius =
      -(((k : ℝ) - 1) / k * Real.log ((k : ℝ) - 1)) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hc : (0 : ℝ) < ((k : ℝ) - 1) / k := div_pos hk1 (by linarith)
  have hgap : ∀ β, P.realPressure () β - Real.log (P.poweredMatrix β).realRadius =
      ((k : ℝ) - 1) / k * (β * Real.log (P.output () false / P.output () true) -
        Real.log ((k : ℝ) - 1)) := fun β => gap_eq hk P.output_pos β
  have ht := P.output_pos () true
  have hratio : (k : ℝ) - 1 < P.output () false / P.output () true := by
    rw [lt_div_iff₀ ht]
    exact sub_one_mul_output_lt (by omega) P
  set L := Real.log (P.output () false / P.output () true)
  have hL : Real.log ((k : ℝ) - 1) < L := Real.log_lt_log hk1 hratio
  have hl0 : 0 ≤ Real.log ((k : ℝ) - 1) := Real.log_nonneg (by linarith)
  have hL0 : 0 < L := hl0.trans_lt hL
  refine ⟨⟨Real.log ((k : ℝ) - 1) / L, div_nonneg hl0 hL0.le, (div_lt_one hL0).2 hL,
    fun h3 => div_pos (Real.log_pos ?_) hL0, fun β hβ => ?_, ?_, fun β hβ => ?_⟩, ?_⟩
  · have : (3 : ℝ) ≤ k := by exact_mod_cast h3
    linarith
  · rw [hgap]
    exact mul_neg_of_pos_of_neg hc (sub_neg.2 ((lt_div_iff₀ hL0).1 hβ))
  · rw [hgap, div_mul_cancel₀ _ hL0.ne', sub_self, mul_zero]
  · rw [hgap]
    exact mul_pos hc (sub_pos.2 ((div_lt_iff₀ hL0).1 hβ))
  · rw [hgap, zero_mul, zero_sub, mul_neg]

/-- **Ten references.** At every positive charge and every share vector of `A → ⟨A⟩^10 | ε` the gap
is `−(9/10)·log 9` at order zero, which is at most `−1.9`, and it is positive at order one. -/
theorem gap_ten (P : (stayRule 10).PricedGrammar) :
    P.realPressure () 0 - Real.log (P.poweredMatrix 0).realRadius = -(9 / 10 * Real.log 9) ∧
    P.realPressure () 0 - Real.log (P.poweredMatrix 0).realRadius ≤ -1.9 ∧
    0 < P.realPressure () 1 - Real.log (P.poweredMatrix 1).realRadius := by
  obtain ⟨⟨β₀, -, h1, -, -, -, hpos⟩, h0⟩ := exists_gap_sign_change (k := 10) (by norm_num) P
  have h0' : P.realPressure () 0 - Real.log (P.poweredMatrix 0).realRadius =
      -(9 / 10 * Real.log 9) := by
    rw [h0]
    norm_num
  refine ⟨h0', ?_, hpos 1 h1⟩
  have hlog : (19 : ℝ) ≤ 9 * Real.log 9 := by
    have h9 : (9 : ℝ) * Real.log 9 = Real.log (9 ^ 9) := by rw [Real.log_pow]; norm_num
    rw [h9, Real.le_log_iff_exp_le (by positivity)]
    calc Real.exp 19 = Real.exp 1 ^ 19 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 2.7182818286 ^ 19 := by gcongr; exact Real.exp_one_lt_d9.le
      _ ≤ 9 ^ 9 := by norm_num
  rw [h0']
  norm_num
  linarith

end CensusGapOneRule

end PricedGrammars
