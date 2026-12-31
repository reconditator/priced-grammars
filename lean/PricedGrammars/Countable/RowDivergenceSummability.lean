/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.RowReadings
import PricedGrammars.Countable.RowRenyiLadder

/-!
# The divergence of a priced row from its shares, under one convergent sum

The priced row at a rule and the shares there differ by the factor `x(R)/γ_x(p)`. So their
divergence is `ln x(R)` minus the mean logarithm of the solved charge through a production, as soon
as that one mean converges; the mean logarithm of the shares need not. The entropy of the row is at
most the mean of `-ln sp`, both read in `[0, ∞]` with no hypothesis on the sums.

## Main results

* `CountableSkeleton.rowDivergence_of_summable_log_prodCharge` — the divergence, that it is
  nonnegative, and when it is zero.
* `CountableSkeleton.rowEntropy_le_tsum_neg_log_shares` — the bound on the entropy, in `[0, ∞]`.

## Modeling decisions

* `x` is a finite positive solved charge at a share profile `sp`, and the row is
  `CountableSkeleton.pricingOutput`. The divergence is the series of `P ln(P/sp)`.

## Scope

* A rule may have infinitely many productions; the entropy of its row may be infinite, and then so
  is the bound.

## Tags

row entropy, divergence, pricing output, shares
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {sp : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞}

/-- **The divergence of a priced row from its shares**: where the mean of `ln γ_x(p)` converges,
`Σ P ln(P/sp) = ln x(R) - Σ P ln γ_x(p)`. It is nonnegative, and zero exactly when every production
of the rule has the solved charge of the rule. Here `x` is a solved charge at the share profile `sp`
and `P` the pricing output at `x`. -/
theorem rowDivergence_of_summable_log_prodCharge (hx : G.IsSolvedCharge γ sp x)
    (hsp : G.IsShareProfile sp) (R : V)
    (hs : Summable fun p : G.Production R =>
      (G.pricingOutput γ sp x R p).toReal * Real.log (G.prodCharge γ x p).toReal) :
    ∑' p, (G.pricingOutput γ sp x R p).toReal *
        Real.log ((G.pricingOutput γ sp x R p).toReal / (sp R p).toReal) =
      Real.log (x R).toReal - G.pricedAvg (G.pricingOutput γ sp x) R
        (fun p => Real.log (G.prodCharge γ x p).toReal) ∧
      0 ≤ ∑' p, (G.pricingOutput γ sp x R p).toReal *
        Real.log ((G.pricingOutput γ sp x R p).toReal / (sp R p).toReal) ∧
      (∑' p, (G.pricingOutput γ sp x R p).toReal *
          Real.log ((G.pricingOutput γ sp x R p).toReal / (sp R p).toReal) = 0 ↔
        ∀ p : G.Production R, G.prodCharge γ x p = x R) := by
  set P : G.Production R → ℝ := fun p => (G.pricingOutput γ sp x R p).toReal
  have hP0 : ∀ p, 0 < P p := fun p => hx.toReal_pricingOutput_pos hsp p
  have hP1 : HasSum P 1 := hx.hasSum_toReal_pricingOutput R
  have hsp0 : ∀ p, 0 < (sp R p).toReal := fun p =>
    ENNReal.toReal_pos (hsp.1 R p).1.ne' (hsp.1 R p).2
  have hsp1 : HasSum (fun p => (sp R p).toReal) 1 := by
    have h1 : ∑' p, sp R p = 1 := hsp.2 R
    have h2 := ENNReal.hasSum_toReal (f := sp R) (by rw [h1]; exact ENNReal.one_ne_top)
    rwa [← ENNReal.tsum_toReal_eq fun p => (hsp.1 R p).2, h1, ENNReal.toReal_one] at h2
  have hxR : 0 < (x R).toReal := ENNReal.toReal_pos (hx.pos R).ne' (hx.ne_top R)
  have hid : ∀ p, P p * (G.prodCharge γ x p).toReal = (sp R p).toReal * (x R).toReal := fun p => by
    have := congrArg ENNReal.toReal ((rowIdentities hx hsp R).1.1 p)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_mul] at this
  have hγ0 : ∀ p, 0 < (G.prodCharge γ x p).toReal := fun p => by
    have := mul_pos (hsp0 p) hxR
    rw [← hid p] at this
    exact (mul_pos_iff_of_pos_left (hP0 p)).mp this
  have hratio : ∀ p, P p / (sp R p).toReal = (x R).toReal / (G.prodCharge γ x p).toReal :=
      fun p => by
    rw [div_eq_div_iff (hsp0 p).ne' (hγ0 p).ne', hid p, mul_comm]
  have hterm : ∀ p, P p * Real.log (P p / (sp R p).toReal) =
      P p * Real.log (x R).toReal - P p * Real.log (G.prodCharge γ x p).toReal := fun p => by
    rw [hratio, Real.log_div hxR.ne' (hγ0 p).ne', mul_sub]
  have hsum : HasSum (fun p => P p * Real.log (P p / (sp R p).toReal))
      (Real.log (x R).toReal - G.pricedAvg (G.pricingOutput γ sp x) R
        (fun p => Real.log (G.prodCharge γ x p).toReal)) := by
    simp only [hterm]
    have := (hP1.mul_right (Real.log (x R).toReal)).sub hs.hasSum
    rwa [one_mul] at this
  have hgap : ∀ p, 0 ≤ P p * Real.log (P p / (sp R p).toReal) - (P p - (sp R p).toReal) :=
      fun p => by
    have h1 := Real.add_one_le_exp (Real.log ((sp R p).toReal / P p))
    rw [Real.exp_log (div_pos (hsp0 p) (hP0 p))] at h1
    have h2 : Real.log (P p / (sp R p).toReal) = -Real.log ((sp R p).toReal / P p) := by
      rw [← Real.log_inv, inv_div]
    rw [h2]
    have h3 := mul_le_mul_of_nonneg_left h1 (hP0 p).le
    rw [mul_div_cancel₀ _ (hP0 p).ne'] at h3
    linarith
  have hgs : HasSum (fun p => P p * Real.log (P p / (sp R p).toReal) - (P p - (sp R p).toReal))
      (Real.log (x R).toReal - G.pricedAvg (G.pricingOutput γ sp x) R
        (fun p => Real.log (G.prodCharge γ x p).toReal)) := by
    simpa using hsum.sub (hP1.sub hsp1)
  refine ⟨hsum.tsum_eq, hsum.tsum_eq ▸ hgs.nonneg hgap, ?_⟩
  rw [hsum.tsum_eq]
  constructor
  · intro h0 p
    have h1 := congrFun ((hasSum_zero_iff_of_nonneg hgap).mp (h0 ▸ hgs)) p
    simp only [Pi.zero_apply] at h1
    by_contra hne
    have hne' : (sp R p).toReal / P p ≠ 1 := fun h => hne (by
      have h2 : P p = (sp R p).toReal := ((div_eq_one_iff_eq (hP0 p).ne').mp h).symm
      have h3 := hid p
      rw [h2] at h3
      have h4 := mul_left_cancel₀ (hsp0 p).ne' h3
      have ht : G.prodCharge γ x p ≠ ⊤ := fun h => by
        have := hγ0 p
        rw [h, ENNReal.toReal_top] at this
        exact lt_irrefl _ this
      exact (ENNReal.toReal_eq_toReal_iff' ht (hx.ne_top R)).mp h4)
    have h2 := Real.log_lt_sub_one_of_pos (div_pos (hsp0 p) (hP0 p)) hne'
    have h3 : Real.log (P p / (sp R p).toReal) = -Real.log ((sp R p).toReal / P p) := by
      rw [← Real.log_inv, inv_div]
    have h4 := mul_lt_mul_of_pos_left h2 (hP0 p)
    rw [mul_sub, mul_div_cancel₀ _ (hP0 p).ne'] at h4
    rw [h3] at h1
    linarith
  · intro h
    refine HasSum.unique hsum ?_
    simp only [hratio, h, div_self hxR.ne', Real.log_one, mul_zero]
    exact hasSum_zero

/-- **The entropy of a priced row is at most the mean of `-ln sp`**, both in `[0, ∞]`. Here `x` is a
solved charge at the share profile `sp` and the row is the pricing output at `x`. -/
theorem rowEntropy_le_tsum_neg_log_shares (hx : G.IsSolvedCharge γ sp x)
    (hsp : G.IsShareProfile sp) (R : V) :
    G.rowEntropy (G.pricingOutput γ sp x) R ≤
      ∑' p, G.pricingOutput γ sp x R p * ENNReal.ofReal (-Real.log (sp R p).toReal) := by
  set P : G.Production R → ℝ := fun p => (G.pricingOutput γ sp x R p).toReal
  have hP0 : ∀ p, 0 < P p := fun p => hx.toReal_pricingOutput_pos hsp p
  have hP1 : HasSum P 1 := hx.hasSum_toReal_pricingOutput R
  have hPt : ∀ p, G.pricingOutput γ sp x R p ≠ ⊤ := fun p h => by
    have := hP0 p
    simp only [P, h, ENNReal.toReal_top, lt_irrefl] at this
  have hsp0 : ∀ p, 0 < (sp R p).toReal := fun p =>
    ENNReal.toReal_pos (hsp.1 R p).1.ne' (hsp.1 R p).2
  have hsple : ∀ p, (sp R p).toReal ≤ 1 := fun p => by
    have := ENNReal.toReal_mono ENNReal.one_ne_top ((ENNReal.le_tsum p).trans (hsp.2 R).le)
    rwa [ENNReal.toReal_one] at this
  have hsp1 : HasSum (fun p => (sp R p).toReal) 1 := by
    have h1 : ∑' p, sp R p = 1 := hsp.2 R
    have h2 := ENNReal.hasSum_toReal (f := sp R) (by rw [h1]; exact ENNReal.one_ne_top)
    rwa [← ENNReal.tsum_toReal_eq fun p => (hsp.1 R p).2, h1, ENNReal.toReal_one] at h2
  by_cases ht : ∑' p, G.pricingOutput γ sp x R p * ENNReal.ofReal (-Real.log (sp R p).toReal) = ⊤
  · rw [ht]; exact le_top
  have hl0 : ∀ p, 0 ≤ -Real.log (sp R p).toReal := fun p =>
    neg_nonneg.mpr (Real.log_nonpos (hsp0 p).le (hsple p))
  have hterm : ∀ p, (G.pricingOutput γ sp x R p * ENNReal.ofReal (-Real.log (sp R p).toReal)) =
      ENNReal.ofReal (P p * -Real.log (sp R p).toReal) := fun p => by
    rw [ENNReal.ofReal_mul (hP0 p).le, ENNReal.ofReal_toReal (hPt p)]
  have hS : Summable fun p => P p * -Real.log (sp R p).toReal := by
    have := ENNReal.summable_toReal ht
    refine this.congr fun p => ?_
    rw [hterm, ENNReal.toReal_ofReal (mul_nonneg (hP0 p).le (hl0 p))]
  have hle : ∀ p, Real.negMulLog (P p) ≤
      P p * -Real.log (sp R p).toReal - (P p - (sp R p).toReal) := fun p => by
    have h1 := Real.add_one_le_exp (Real.log ((sp R p).toReal / P p))
    rw [Real.exp_log (div_pos (hsp0 p) (hP0 p)), Real.log_div (hsp0 p).ne' (hP0 p).ne'] at h1
    have h3 := mul_le_mul_of_nonneg_left h1 (hP0 p).le
    rw [mul_div_cancel₀ _ (hP0 p).ne'] at h3
    simp only [Real.negMulLog]
    linarith
  have hP1' : ∀ p, P p ≤ 1 := fun p => le_hasSum hP1 p fun q _ => (hP0 q).le
  have hn0 : ∀ p, 0 ≤ Real.negMulLog (P p) := fun p => Real.negMulLog_nonneg (hP0 p).le (hP1' p)
  have hS' := hS.hasSum.sub (hP1.sub hsp1)
  rw [sub_self, sub_zero] at hS'
  have hN : Summable fun p => Real.negMulLog (P p) := hS'.summable.of_nonneg_of_le hn0 hle
  change ∑' p, ENNReal.ofReal (Real.negMulLog (P p)) ≤ _
  simp only [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg hn0 hN,
    ← ENNReal.ofReal_tsum_of_nonneg (fun p => mul_nonneg (hP0 p).le (hl0 p)) hS]
  exact ENNReal.ofReal_le_ofReal (hasSum_le hle hN.hasSum hS')

end CountableSkeleton

end PricedGrammars
