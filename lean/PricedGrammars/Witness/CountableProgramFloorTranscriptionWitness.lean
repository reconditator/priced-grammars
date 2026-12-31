/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableProgramFloorFamilyWitness
import PricedGrammars.Countable.PricingMap

/-!
# The one-outlet program is the pass/stop chain: transcription, bounds and the weaker pass charge

The program of `CountableProgramFloorWitness` at the base `c`, read at its least fixed point, is
the pass/stop chain: the least fixed points agree at every `R_n`, and the two pricing output
rows at `R_n` (and the outlet's row) are the chain's rows. So the bounds proved for the chain
(`qq_ge`, `tendsto_four`) are the program's. The file also gives `0 < X_n < 2`, the least fixed
point as the supremum of the iterates from zero, the explicit decay bound for `c > 2`, the floor
`X_n ≥ 1` at every fixed point for `c ≤ 2`, and the finishing-ratio bound with a pass charge that
may be zero.

## Main results

* `FloorlessProgram.transcription` — least fixed point and output rows of the program are the
  chain's.
* `FloorlessProgram.qq_ge_program`, `FloorlessProgram.tendsto_four_program` — the lower bound and
  the limit at `c = 4`, stated for the program's least fixed point.
* `FloorlessProgram.qc_pos_lt_two`, `FloorlessProgram.lfp_eq_iSup_iterate` — `0 < X_n < 2`, and
  `X = sup_k Φ^k(0)` for the chain and the program.
* `FloorlessProgram.qc_le_decay` — `X_n ≤ (2c/(c-2)) c^{-n}` for `c > 2`.
* `FloorlessProgram.one_le_fixedPoint` — `X_n ≥ 1` at every fixed point for `c ≤ 2`.
* `FloorlessProgram.finish_le_ratio_zero_pass` — the finishing-ratio bound with pass charge `γ n
  true ≥ 0`.

## Modeling decisions

* The transcription is stated at every `c : ℝ≥0` (the equalities hold at `c = 0` too); the
  results that need a solved charge ask `c ≠ 0`.
* "Fixed point" in `one_le_fixedPoint` is a fixed point of the chain's charged operator on
  `ℕ → ℝ≥0∞`, not only a solved charge.
* In the finishing-ratio bound only the stop charge is asked positive; the pass charge is any `ℝ≥0`.

## Scope

The base `c` is any positive number; one reference in the pass production, shares `1/2, 1/2`.
The finishing-ratio bound is the finishing form (no converse); the shares of the chain stay
positive and finite.

## Tags

witness, recursive Markov chain, transcription, outlet, pass charge, pass/stop chain
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace RecursiveMarkovChain

open CountableSkeleton

namespace FloorlessProgram

open SolvedChargeContinuumWitness

/-! ### The transcription -/

/-- **The program is the pass/stop chain.** At every `c`: the least fixed point is `1/2` at the
outlet and
the chain's least fixed point at `R_n`; the program's pricing output at it is, at `R_n`, the chain's
pricing output at its least fixed point (stop row `X_n/2`, pass row `X_n/(2(c^{-n} + X_{n+1}))`),
and `1` at the outlet. -/
theorem transcription (c : ℝ≥0) :
    G.chargedLfp (charge c) shares none = 2⁻¹ ∧
    (∀ n, G.chargedLfp (charge c) shares (some n) =
      (passChain 1).chargedLfp (passCharge c) halfShares n) ∧
    (∀ n, G.pricingOutput (charge c) shares (G.chargedLfp (charge c) shares) (some n) (stopP n) =
      (passChain 1).pricingOutput (passCharge c) halfShares
        ((passChain 1).chargedLfp (passCharge c) halfShares) n false) ∧
    (∀ n, G.pricingOutput (charge c) shares (G.chargedLfp (charge c) shares) (some n) (passP n) =
      (passChain 1).pricingOutput (passCharge c) halfShares
        ((passChain 1).chargedLfp (passCharge c) halfShares) n true) ∧
    (∀ n, G.pricingOutput (charge c) shares (G.chargedLfp (charge c) shares) (some n) (stopP n) =
      2⁻¹ * (passChain 1).chargedLfp (passCharge c) halfShares n) ∧
    (∀ n, G.pricingOutput (charge c) shares (G.chargedLfp (charge c) shares) (some n) (passP n) =
      2⁻¹ * (passChain 1).chargedLfp (passCharge c) halfShares n /
        ((c⁻¹ ^ n : ℝ≥0) + (passChain 1).chargedLfp (passCharge c) halfShares (n + 1))) ∧
    G.pricingOutput (charge c) shares (G.chargedLfp (charge c) shares) none outP = 1 := by
  obtain ⟨hn, hX⟩ := chargedLfp_eq c
  have hstop : ∀ n, G.pricingOutput (charge c) shares (G.chargedLfp (charge c) shares) (some n)
      (stopP n) = 2⁻¹ * (passChain 1).chargedLfp (passCharge c) halfShares n := by
    intro n
    rw [pricingOutput_apply, prodCharge_stop, hn, hX n, ENNReal.inv_two_add_inv_two, div_one]
    rfl
  have hpass : ∀ n, G.pricingOutput (charge c) shares (G.chargedLfp (charge c) shares) (some n)
      (passP n) = 2⁻¹ * (passChain 1).chargedLfp (passCharge c) halfShares n /
        ((c⁻¹ ^ n : ℝ≥0) + (passChain 1).chargedLfp (passCharge c) halfShares (n + 1)) := by
    intro n
    rw [pricingOutput_apply, prodCharge_pass, hX n, hX (n + 1)]
    rfl
  refine ⟨hn, hX, fun n => ?_, fun n => ?_, hstop, hpass, ?_⟩
  · rw [hstop n, chain_pricingOutput_apply]
    simp [passCharge, halfShares]
  · rw [hpass n, chain_pricingOutput_apply]
    simp [passCharge, halfShares]
  · rw [pricingOutput_apply, prodCharge_out, hn]
    have h1 : shares none outP = 1 := rfl
    rw [h1, one_mul]
    exact ENNReal.div_self (by simp) (by simp)

/-- The transcription at a nonzero base, in the real form: `X_n/2` and `X_n/(2(c^{-n}+X_{n+1}))`
as `ofReal`. -/
theorem transcription_rows_real {c : ℝ≥0} (hc : c ≠ 0) (n : ℕ) :
    G.pricingOutput (charge c) shares (G.chargedLfp (charge c) shares) (some n) (stopP n) =
      ENNReal.ofReal (qc c n / 2) ∧
    G.pricingOutput (charge c) shares (G.chargedLfp (charge c) shares) (some n) (passP n) =
      ENNReal.ofReal (qc c n / (2 * (((c : ℝ)⁻¹) ^ n + qc c (n + 1)))) := by
  have hr : G.pricingOutput (charge c) shares (G.chargedLfp (charge c) shares) =
      (Qc hc).rows := ((solvedC hc).pricedLaw_rows).symm
  rw [hr]
  refine ⟨rowsC_stop hc n, ?_⟩
  have h1 := rowsC_pass hc n
  rw [h1]
  have h0 : (0 : ℝ) < ((c : ℝ)⁻¹) ^ n := by
    have : (0 : ℝ) < c := by positivity
    positivity
  have h2 := qc_nonneg c (n + 1)
  have hq := qc_rec hc n
  congr 1
  have hD : 0 < ((c : ℝ)⁻¹) ^ n + qc c (n + 1) := by linarith
  have hqn : 0 < qc c n := by
    rw [hq]; positivity
  rw [eq_div_iff (by positivity)]
  rw [hq]
  field_simp
  ring

/-- The lower bound `4 - (64/7) 4^{-n} ≤ 4^n X_n` at `c = 4`, for the program's least fixed point
`X_n` at `R_n`. -/
theorem qq_ge_program (n : ℕ) :
    4 - 64 / 7 * (1 / 4 : ℝ) ^ n ≤
      (4 : ℝ) ^ n * (G.chargedLfp (charge 4) shares (some n)).toReal := by
  rw [(transcription 4).2.1 n]
  exact qq_ge n

/-- `4^n X_n → 4` for the program's least fixed point at `c = 4`. -/
theorem tendsto_four_program : Filter.Tendsto
    (fun n : ℕ => (4 : ℝ) ^ n * (G.chargedLfp (charge 4) shares (some n)).toReal)
    Filter.atTop (nhds 4) := by
  simp only [(transcription 4).2.1]
  exact tendsto_four

/-! ### `0 < X_n < 2` and `X = sup_k Φ^k(0)` -/

/-- `0 < X_n < 2` at a nonzero base `c`, with `X_n` the least fixed point of the pass/stop chain at
`R_n`. -/
theorem qc_pos_lt_two {c : ℝ≥0} (hc : c ≠ 0) (n : ℕ) : 0 < qc c n ∧ qc c n < 2 := by
  refine ⟨?_, qc_lt_two hc n⟩
  have h := isSolvedCharge_least (c := c) (bs := 1) hc
  exact ENNReal.toReal_pos (h.pos n).ne' (h.ne_top n)

/-- **The least fixed point is the supremum of the iterates from zero**, for the pass/stop chain
and for
the program, at every `c ≠ 0`; and it is below every fixed point. -/
theorem lfp_eq_iSup_iterate {c : ℝ≥0} (hc : c ≠ 0) :
    (passChain 1).chargedLfp (passCharge c) halfShares =
      ⨆ k, ((passChain 1).chargedPhiAtShares (passCharge c) halfShares)^[k] 0 ∧
    G.chargedLfp (charge c) shares =
      ⨆ k, (G.chargedPhiAtShares (charge c) shares)^[k] 0 ∧
    (∀ y, (passChain 1).chargedPhiAtShares (passCharge c) halfShares y = y →
      (passChain 1).chargedLfp (passCharge c) halfShares ≤ y) ∧
    (∀ y, G.chargedPhiAtShares (charge c) shares y = y →
      G.chargedLfp (charge c) shares ≤ y) :=
  ⟨chargedLfp_eq_iSup_iterate (SolvedChargeContinuumWitness.hasPositiveRuleFloor hc),
    chargedLfp_eq_iSup_iterate (FloorlessProgram.hasPositiveRuleFloor hc),
    fun _ hy => OrderHom.lfp_le_fixed _ hy, fun _ hy => OrderHom.lfp_le_fixed _ hy⟩

/-! ### The explicit decay bound and the floor -/

/-- **`c > 2`: `X_n ≤ (2c/(c-2)) c^{-n}`.** -/
theorem qc_le_decay {c : ℝ≥0} (hc2 : 2 < c) (n : ℕ) :
    qc c n ≤ 2 * c / (c - 2) * ((c : ℝ)⁻¹) ^ n := by
  have hc : 2 * ((1 : ℕ) : ℝ≥0) < c := by simpa using hc2
  have h := chargedLfp_le (c := c) (bs := 1) hc n
  have h2 : (2 * 1 : ℝ) < c := by exact_mod_cast hc
  have h3 : (0 : ℝ) < c - 2 * 1 := by linarith
  have h4 : (0 : ℝ) < c := by linarith
  have := ENNReal.toReal_le_of_le_ofReal (mul_nonneg (div_nonneg (by positivity) (by simpa using
    h3.le)) (by positivity)) h
  unfold qc
  simpa using this

/-- **`0 < c ≤ 2`: `X_n ≥ 1` at every fixed point** of the chain's charged operator (a nonnegative
fixed point on `ℕ → ℝ≥0∞`), and so at every solved charge. -/
theorem one_le_fixedPoint {c : ℝ≥0} (hc : c ≠ 0) (hc2 : c ≤ 2)
    {y : ℕ → ℝ≥0∞} (hy : (passChain 1).chargedPhiAtShares (passCharge c) halfShares y = y)
    (n : ℕ) : 1 ≤ y n := by
  have h := (lfp_eq_iSup_iterate hc).2.2.1 y hy n
  have h1 : ENNReal.ofReal 1 ≤ (passChain 1).chargedLfp (passCharge c) halfShares n :=
    (ENNReal.ofReal_le_iff_le_toReal ((isSolvedCharge_least (c := c) (bs := 1) hc).ne_top n)).2
      (qc_ge_one hc hc2 n)
  simpa using h1.trans h

/-! ### The finishing-ratio bound with a pass charge that may be zero -/

section Chain

variable {γ : ℕ → Bool → ℝ≥0} {m : ℕ → Bool → ℝ≥0∞}

/-- A solved charge of the pass/stop chain solves the real backward recurrence, with a pass charge
that may be zero (only the stop charge is positive), at positive finite shares. -/
theorem toReal_rec_zero_pass (hγ : ∀ n, 0 < γ n false) (hm : ∀ n b, 0 < m n b ∧ m n b ≠ ⊤)
    {x : ℕ → ℝ≥0∞} (hx : (passChain 1).IsSolvedCharge (fun n b => γ n b) m x) (n : ℕ) :
    (x n).toReal = ((m n false).toReal / γ n false +
      (m n true).toReal / (γ n true + (x (n + 1)).toReal))⁻¹ := by
  have h := congrFun hx.fixed n
  rw [chain_chargedPhiAtShares_apply, chainPricingStep, tsum_bool] at h
  have hu0 : 0 < x (n + 1) := hx.pos _
  have hut : x (n + 1) ≠ ⊤ := hx.ne_top _
  have hf : ((γ n false : ℝ≥0) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (hγ n).ne'
  have hD : ((γ n true : ℝ≥0) : ℝ≥0∞) + x (n + 1) ≠ 0 := by
    intro h0
    have : x (n + 1) = 0 := le_antisymm (h0 ▸ le_add_self) bot_le
    exact hu0.ne' this
  simp only [Bool.toNat_false, Bool.toNat_true, mul_zero, mul_one, Nat.cast_zero, Nat.cast_one,
    zero_mul, one_mul, add_zero] at h
  rw [← h, ENNReal.toReal_inv, ENNReal.toReal_add, ENNReal.toReal_div, ENNReal.toReal_div,
    ENNReal.toReal_add ENNReal.coe_ne_top hut]
  · simp
  · exact ENNReal.div_ne_top (hm n false).2 hf
  · exact ENNReal.div_ne_top (hm n true).2 hD

/-- The pricing output of the pass/stop chain at a positive finite vector, as `ofReal`, with a pass
charge that may be zero; the stop charges are positive and the shares `m` positive and finite. -/
theorem output_eq_ofReal_zero_pass (hγ : ∀ n, 0 < γ n false)
    (hm : ∀ n b, 0 < m n b ∧ m n b ≠ ⊤)
    {x : ℕ → ℝ≥0∞} (hx : ∀ n, 0 < x n ∧ x n ≠ ⊤) (n : ℕ) :
    (passChain 1).pricingOutput γ m x n false =
        ENNReal.ofReal ((m n false).toReal * (x n).toReal / γ n false) ∧
    (passChain 1).pricingOutput γ m x n true =
        ENNReal.ofReal ((m n true).toReal * (x n).toReal / (γ n true + (x (n + 1)).toReal)) := by
  have hf : (0 : ℝ) < γ n false := hγ n
  have ht : (0 : ℝ) ≤ γ n true := NNReal.coe_nonneg _
  have hx1 : 0 < (x (n + 1)).toReal := ENNReal.toReal_pos (hx _).1.ne' (hx _).2
  constructor
  · rw [chain_pricingOutput_apply]
    simp only [Bool.toNat_false, mul_zero, Nat.cast_zero, zero_mul, add_zero]
    rw [ENNReal.ofReal_div_of_pos hf, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (hm n false).2, ENNReal.ofReal_toReal (hx n).2,
      ENNReal.ofReal_coe_nnreal]
  · rw [chain_pricingOutput_apply]
    simp only [Bool.toNat_true, mul_one, Nat.cast_one, one_mul]
    rw [ENNReal.ofReal_div_of_pos (add_pos_of_nonneg_of_pos ht hx1),
      ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (hm n true).2, ENNReal.ofReal_toReal (hx n).2,
      ENNReal.ofReal_add ht hx1.le, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_toReal (hx (n + 1)).2]

/-- **The finishing-ratio bound with a zero pass charge allowed**: on a linear pass/stop chain with
a positive stop charge and a pass charge that may be zero, at positive finite shares, if `x ≤ x'`
are two solved charges, the law priced at `x` finishes from `R_n` with probability at most
`x(n)/x'(n)`. -/
theorem finish_le_ratio_zero_pass (hγ : ∀ n, 0 < γ n false)
    (hm : ∀ n b, 0 < m n b ∧ m n b ≠ ⊤)
    {x x' : ℕ → ℝ≥0∞} (hx : (passChain 1).IsSolvedCharge (fun n b => γ n b) m x)
    (hx' : (passChain 1).IsSolvedCharge (fun n b => γ n b) m x') (hle : ∀ n, x n ≤ x' n)
    (n : ℕ) :
    (passChain 1).extinctionVector ((passChain 1).pricingOutput γ m x) n ≤
      ENNReal.ofReal ((x n).toReal / (x' n).toReal) := by
  have hxp : ∀ n, 0 < x n ∧ x n ≠ ⊤ := fun n => ⟨hx.pos n, hx.ne_top n⟩
  have hxp' : ∀ n, 0 < x' n ∧ x' n ≠ ⊤ := fun n => ⟨hx'.pos n, hx'.ne_top n⟩
  have hr : ∀ n, 0 < (x n).toReal := fun n => ENNReal.toReal_pos (hxp n).1.ne' (hxp n).2
  have hr' : ∀ n, 0 < (x' n).toReal := fun n => ENNReal.toReal_pos (hxp' n).1.ne' (hxp' n).2
  have hrle : ∀ n, (x n).toReal ≤ (x' n).toReal := fun n =>
    ENNReal.toReal_mono (hxp' n).2 (hle n)
  refine extinctionVector_le_of_generatingMap_le
    (s := fun n => ENNReal.ofReal ((x n).toReal / (x' n).toReal)) (fun n => ?_) n
  rw [chain_generatingMap_apply, tsum_bool, (output_eq_ofReal_zero_pass hγ hm hxp n).1,
    (output_eq_ofReal_zero_pass hγ hm hxp n).2]
  simp only [Bool.toNat_false, Bool.toNat_true, mul_zero, mul_one, pow_zero, pow_one]
  have hx'n : (x' n).toReal = ((m n false).toReal / γ n false + (m n true).toReal /
      (γ n true + (x' (n + 1)).toReal))⁻¹ := toReal_rec_zero_pass hγ hm hx' n
  have hk : (x n).toReal / (x' n).toReal = (x n).toReal * ((m n false).toReal / γ n false +
      (m n true).toReal / (γ n true + (x' (n + 1)).toReal)) := by
    rw [hx'n, div_inv_eq_mul]
  have hf : (0 : ℝ) < γ n false := hγ n
  have ht : (0 : ℝ) ≤ γ n true := NNReal.coe_nonneg _
  have hmt : 0 < (m n true).toReal := ENNReal.toReal_pos (hm n true).1.ne' (hm n true).2
  have hmf : 0 < (m n false).toReal := ENNReal.toReal_pos (hm n false).1.ne' (hm n false).2
  have hDx : 0 < (γ n true : ℝ) + (x (n + 1)).toReal := by have := hr (n + 1); linarith
  have hDx' : 0 < (γ n true : ℝ) + (x' (n + 1)).toReal := by have := hr' (n + 1); linarith
  rw [← ENNReal.ofReal_mul (by have := hr (n + 1); have := hr' (n + 1); positivity),
    ← ENNReal.ofReal_add (by have := hr n; positivity)
      (by have := hr n; have := hr (n + 1); have := hr' (n + 1); positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hk]
  have h1 := hr n
  have h2 := hr (n + 1)
  have h3 := hr' (n + 1)
  have h4 := hrle (n + 1)
  have key : (m n true).toReal * (x n).toReal / (γ n true + (x (n + 1)).toReal) *
      ((x (n + 1)).toReal / (x' (n + 1)).toReal) ≤
      (x n).toReal * ((m n true).toReal / (γ n true + (x' (n + 1)).toReal)) := by
    rw [div_mul_div_comm, mul_div_assoc', mul_comm (x n).toReal, mul_assoc,
      div_le_div_iff₀ (by positivity) (by positivity)]
    · nlinarith [mul_nonneg (mul_nonneg hmt.le h1.le) (mul_nonneg ht (sub_nonneg.2 h4)),
        mul_pos hmt h1, mul_pos hmt h1]
  have : (m n false).toReal * (x n).toReal / γ n false =
      (x n).toReal * ((m n false).toReal / γ n false) := by ring
  rw [this, mul_add]
  linarith

end Chain

end FloorlessProgram

end RecursiveMarkovChain

end PricedGrammars

end
