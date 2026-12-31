/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableShareScaleAboveOneHaltingWitness
import Mathlib.Algebra.Order.Star.Real

/-!
# Witness: share scale at most one cannot be dropped even at bounded charges

On an enumerated presentation, under a charge floor, at unnormalised shares of share scale at most
one, with the charge and the shares computable rows, the solved charge is upper semicomputable
(`CountableSkeleton.EnumeratedPresentation.isUpperSemicomputable_chargedLfp`). The bound on the
share scale cannot be dropped even when the charges are bounded, uniformly over the family. Over
the codes `e` of partial recursive functions, the pass/stop chain `R_n → a | ⟨R_{n+1}⟩` carries
the floor form of the continuum at `c = 4` (share scale `2`) at every level at which `e` has not
yet halted on input `0`; from the first level at which it has, both productions are charged `1`
and the shares at `R_n` are `16^{−(n+1)}` on the stop and `1 − 16^{−(n+1)}` on the pass (share
scale `1`). Every charge of the family lies in `[min q 1, 3]` for one `q > 0`. Where `e` never
halts the least fixed point at `R_0` is the least fixed point `L` of the pass/stop chain at equal
shares with the pass of `R_n` charged `4^{−n}`; where it halts at step `T` the least fixed point
at `R_T` is at least `2·4^T`, which exceeds the floor form's bound `2κ_T` there, and the least
fixed point at `R_0` is at least that chain's greatest fixed point `U`, with `L < U`.

## Main definitions

All in the witness namespace
`PricedGrammars.CountableSkeleton.ShareScaleAboveOneBoundedChargeWitness`.

* `haltStopShare` — the stop share `16^{−(n+1)}` after the halt.
* `boundedHaltCharge`, `boundedHaltShares` — the charge and the shares read from a code.
* `haltStopShareCode`, `boundedHaltShareCode`, `boundedHaltChargeCode` — their fraction codes.

## Main results

* `boundedHaltCharge_le_three` — every charge of the family is at most `3`.
* `shareScale_boundedHaltShares` — the share scale at `R_n` is `1` once the code has halted
  within `n` steps and `2` before.
* `le_chargedLfp_boundedHalt` — at a level `n ≥ T`, where `T` is a step within which the code has
  halted, the least fixed point at `R_n` is at least `k/4` for every `k ≤ 8·4^T`.
* `gfp_zero_le_chargedLfp_boundedHalt` — at a code that halts on `0`, the least fixed point at
  `R_0` is at least `U`.
* `not_isUpperSemicomputable_chargedLfp_boundedHalt_zero` — the least fixed point at `R_0` is not
  upper semicomputable as a family over the codes.
* `enumerated_not_isUpperSemicomputable_chargedLfp_boundedHalt` — on the enumerated presentation,
  the charge and the shares are computable rows, the shares are unnormalised with share scale `1`
  or `2` at every rule, every charge is at most `3` and has a floor, and the least fixed point is
  not upper semicomputable as a family over the code and the rule.

## Modeling decisions

* **The skeleton** is `SolvedChargeContinuumWitness.passChain 1` at every code, presented by
  `ShareScaleAboveOneHaltingWitness.presentation`; its enumerated form is
  `CountableSkeleton.ComputablePresentation.toEnumeratedPresentation`.
* **Before the halt** the charge and the shares are `SolvedChargeContinuumWitness.floorCharge 4`
  and `SolvedChargeContinuumWitness.floorShares 4`, as in
  `ShareScaleAboveOneHaltingWitness`; only the rows after the halt differ. Both the charge and the
  shares depend on the code.
* **After the halt** the tail is at the unit charge and share scale one; its stop share falls with
  the level, so the least fixed point there is large while every charge stays at most `3`.
* **Halting** is `HaltingChainWitness.halted e 0 n`, monotone in `n`.

## Scope

This module is a witness: one hand-built chain grammar, one family of charges and of shares over
the codes; nothing here is a result about every admissible grammar. It shows that the share scale
bound cannot be dropped from the upper semicomputability of the solved charge on an enumerated
presentation, even under a charge floor and a uniform charge bound
(`enumerated_not_isUpperSemicomputable_chargedLfp_boundedHalt`).
The share scale exceeds one only at the levels before the halt (it is `2` there and `1`
after). At a code that halts only the
lower bounds above are stated: neither the exact value at `R_0`, nor its finiteness, nor that it
is a solved charge.

## Tags

witness, countable skeleton, enumerated presentation, share scale, bounded charge, charge floor,
upper semicomputable, halting problem
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

open Nat.Partrec

namespace PricedGrammars

namespace CountableSkeleton

namespace ShareScaleAboveOneBoundedChargeWitness

open SolvedChargeContinuumWitness HaltingChainWitness ShareScaleAboveOneHaltingWitness

/-- **The stop share after the halt** at `R_n`: `16^{−(n+1)}`. -/
def haltStopShare (n : ℕ) : ℝ≥0∞ := 1 / 16 ^ (n + 1)

/-- **The shares read from a code** `e`, on the pass/stop chain: at `R_n` the floor form's at
`c = 4` while `e` has not halted on input `0` within `n` steps, and `16^{−(n+1)}` on the stop,
`1 − 16^{−(n+1)}` on the pass once it has. -/
def boundedHaltShares (e : Code) : ℕ → Bool → ℝ≥0∞ := fun n b =>
  bif halted e 0 n then (bif b then 1 - haltStopShare n else haltStopShare n)
  else floorShares 4 n b

/-- **The charge read from a code** `e`, on the pass/stop chain: at `R_n` the floor form's at
`c = 4` while `e` has not halted on input `0` within `n` steps, and `1` on both productions once
it has. -/
def boundedHaltCharge (e : Code) : ℕ → Bool → ℝ≥0 := fun n b =>
  bif halted e 0 n then 1 else floorCharge 4 n b

/-- The stop share after the halt as a real. -/
theorem haltStopShare_eq_ofReal (n : ℕ) :
    haltStopShare n = ENNReal.ofReal (1 / 16 ^ (n + 1)) := by
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
  simp [haltStopShare]

/-- The pass share after the halt as a real. -/
theorem one_sub_haltStopShare_eq_ofReal (n : ℕ) :
    1 - haltStopShare n = ENNReal.ofReal (1 - 1 / 16 ^ (n + 1)) := by
  rw [ENNReal.ofReal_sub _ (by positivity), haltStopShare_eq_ofReal, ENNReal.ofReal_one]

/-- The stop share after the halt is below one. -/
theorem haltStopShare_lt_one (n : ℕ) : haltStopShare n < 1 := by
  rw [haltStopShare_eq_ofReal, ENNReal.ofReal_lt_one]
  rw [div_lt_one (by positivity)]
  exact one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero n)

/-- **The real inequality behind the growth of the tail**: at a stop share `ε` with `16εq² ≤ 1`,
`q ≥ 1`, and `0 ≤ y ≤ 2q`, the pricing step at the unit charge is at least `y + 1/4`. -/
theorem stop_add_pass_le_inv {ε y q : ℝ} (hε0 : 0 ≤ ε) (hε : ε * (16 * q ^ 2) ≤ 1)
    (hq : 1 ≤ q) (hy0 : 0 ≤ y) (hy : y ≤ 2 * q) :
    ε + (1 - ε) / (1 + y) ≤ 1 / (y + 1 / 4) := by
  rw [show ε + (1 - ε) / (1 + y) = (1 + ε * y) / (1 + y) by field_simp; ring,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : ε * y ^ 2 ≤ ε * (4 * q ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ hε0
    nlinarith
  have h2 : ε * y ≤ ε * (2 * q ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ hε0
    nlinarith
  nlinarith

/-- **At a level `n` by which `e` has halted on `0`, the pricing step at `R_n` takes a value of at
least `y` to a value of at least `y + 1/4`**, for `0 ≤ y ≤ 2·4^n`. Here, on the
pass/stop chain, the charge and the shares are those read from `e`. -/
theorem le_chainPricingStep_boundedHalt {e : Code} {n : ℕ}
    (h : halted e 0 n = true) {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 2 * 4 ^ n) {u : ℝ≥0∞}
    (hu : ENNReal.ofReal y ≤ u) :
    ENNReal.ofReal (y + 1 / 4) ≤
      chainPricingStep (fun _ b ↦ 1 * b.toNat) (boundedHaltCharge e) (boundedHaltShares e) n u := by
  rw [chainPricingStep, ENNReal.le_inv_iff_le_inv, tsum_bool]
  simp only [boundedHaltShares, boundedHaltCharge, h, cond_true, cond_false, Bool.toNat_false,
    Bool.toNat_true, mul_zero, mul_one, Nat.cast_zero, Nat.cast_one, zero_mul, add_zero,
    ENNReal.coe_one, one_mul]
  have hε0 : (0 : ℝ) ≤ 1 / 16 ^ (n + 1) := by positivity
  have hε1 : (1 : ℝ) / 16 ^ (n + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by norm_num)
  have hε : 1 / 16 ^ (n + 1) * (16 * ((4 : ℝ) ^ n) ^ 2) ≤ 1 := by
    rw [← pow_mul, show (4 : ℝ) ^ (n * 2) = 16 ^ n by rw [pow_mul']; norm_num,
      div_mul_eq_mul_div, one_mul, div_le_one (by positivity), ← pow_succ']
  calc haltStopShare n / 1 + (1 - haltStopShare n) / (1 + u)
      ≤ haltStopShare n / 1 + (1 - haltStopShare n) / (1 + ENNReal.ofReal y) := by
        gcongr
    _ = ENNReal.ofReal (1 / 16 ^ (n + 1) + (1 - 1 / 16 ^ (n + 1)) / (1 + y)) := by
        rw [one_sub_haltStopShare_eq_ofReal, haltStopShare_eq_ofReal, div_one,
          ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hy0,
          ← ENNReal.ofReal_div_of_pos (by positivity),
          ← ENNReal.ofReal_add hε0 (div_nonneg (sub_nonneg.2 hε1) (by positivity))]
    _ ≤ ENNReal.ofReal (1 / (y + 1 / 4)) :=
        ENNReal.ofReal_le_ofReal (stop_add_pass_le_inv hε0 hε (one_le_pow₀ (by norm_num))
          hy0 hy)
    _ = (ENNReal.ofReal (y + 1 / 4))⁻¹ := by
        rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity)]

/-- **From a halting step on the least fixed point is large**: if the code has halted on `0` within
`T` steps, then at every level `n ≥ T` the least fixed point at `R_n` is at least `k/4` for every
`k ≤ 8·4^T`. Here, on the pass/stop chain, the charge and the shares are those read from `e`. -/
theorem le_chargedLfp_boundedHalt {e : Code} {T : ℕ} (hT : halted e 0 T = true) (k : ℕ)
    (hk : k ≤ 8 * 4 ^ T) (n : ℕ) (hn : T ≤ n) :
    ENNReal.ofReal ((k : ℝ) / 4) ≤
      (passChain 1).chargedLfp (boundedHaltCharge e) (boundedHaltShares e) n := by
  set z := (passChain 1).chargedLfp (boundedHaltCharge e) (boundedHaltShares e) with hzdef
  have hz : (passChain 1).chargedPhiAtShares (boundedHaltCharge e) (boundedHaltShares e) z = z :=
    OrderHom.map_lfp _
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    have hk' : (k : ℝ) ≤ 8 * 4 ^ T := by exact_mod_cast (Nat.le_succ k).trans hk
    rw [← congrFun hz n, chain_chargedPhiAtShares_apply,
      show ((k + 1 : ℕ) : ℝ) / 4 = (k : ℝ) / 4 + 1 / 4 by push_cast; ring]
    have h4 : (4 : ℝ) ^ T ≤ 4 ^ n := pow_le_pow_right₀ (by norm_num) hn
    exact le_chainPricingStep_boundedHalt (halted_mono hn hT) (by positivity) (by linarith)
      (ih ((Nat.le_succ k).trans hk) (n + 1) (by omega))

/-- **At a halting step the least fixed point is at least the floor form's bound** `2κ_T` at `R_T`.
Here, on the pass/stop chain, the charge and the shares are those read from `e`.
-/
theorem kappa_le_chargedLfp_boundedHalt {e : Code} {T : ℕ} (hT : halted e 0 T = true) :
    ENNReal.ofReal (2 * kappa 4 T) ≤
      (passChain 1).chargedLfp (boundedHaltCharge e) (boundedHaltShares e) T := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (le_chargedLfp_boundedHalt hT (8 * 4 ^ T) le_rfl T
    le_rfl)
  rw [kappa_four]
  push_cast
  have : (1 : ℝ) ≤ 4 ^ T := one_le_pow₀ (by norm_num)
  linarith

/-- **At a code that halts on `0` the least fixed point at `R_0` is at least the greatest fixed
point of the pass/stop chain at `c = 4` and equal shares** at `R_0`: a solved charge of the floor
form taking that value at `R_0` lies below the least fixed point down to the first level at which
the code has halted, by the bound there and the monotone backward recurrence above it. Here the
charge and the shares are those read from `e`. -/
theorem gfp_zero_le_chargedLfp_boundedHalt {e : Code} (h : (e.eval 0).Dom) :
    ((passChain 1).chargedPhiAtShares (passCharge 4) halfShares).gfp 0 ≤
      (passChain 1).chargedLfp (boundedHaltCharge e) (boundedHaltShares e) 0 := by
  classical
  have hc : (2 : ℝ≥0) < 4 := by norm_num
  have hlt := chargedLfp_zero_lt_gfp_zero (bs := 1) (c := 4) (by norm_num) one_ne_zero
  obtain ⟨y, hy, hy0⟩ : _ ∈ {v | ∃ y, (passChain 1).IsSolvedCharge (floorCharge 4)
      (floorShares 4) y ∧ y 0 = v} :=
    (setOf_apply_zero_floor_eq_Icc hc) ▸ Set.right_mem_Icc.mpr hlt.le
  rw [← hy0]
  have hex := (exists_halted_iff e 0).2 h
  set T := Nat.find hex with hT
  have hTh : halted e 0 T = true := Nat.find_spec hex
  have hbefore : ∀ n < T, halted e 0 n = false := fun n hn => by
    simpa using Nat.find_min hex hn
  set z := (passChain 1).chargedLfp (boundedHaltCharge e) (boundedHaltShares e) with hzdef
  have hz : (passChain 1).chargedPhiAtShares (boundedHaltCharge e) (boundedHaltShares e) z = z :=
    OrderHom.map_lfp _
  have key : ∀ d, d ≤ T → y (T - d) ≤ z (T - d) := by
    intro d
    induction d with
    | zero =>
      intro _
      rw [Nat.sub_zero, ← congrFun hy.fixed T]
      exact (chargedPhiAtShares_floorCharge_four_le y T).trans
        (kappa_le_chargedLfp_boundedHalt hTh)
    | succ d ih =>
      intro hd
      have hn : T - (d + 1) + 1 = T - d := by omega
      have hb := hbefore _ (by omega : T - (d + 1) < T)
      have hrow : boundedHaltCharge e (T - (d + 1)) = floorCharge 4 (T - (d + 1)) := by
        funext b
        simp [boundedHaltCharge, hb]
      have hsh : boundedHaltShares e (T - (d + 1)) = floorShares 4 (T - (d + 1)) := by
        funext b
        simp [boundedHaltShares, hb]
      rw [← congrFun hy.fixed, ← congrFun hz, chain_chargedPhiAtShares_apply,
        chain_chargedPhiAtShares_apply, hn]
      calc chainPricingStep _ (floorCharge 4) (floorShares 4) (T - (d + 1)) (y (T - d))
          ≤ chainPricingStep _ (floorCharge 4) (floorShares 4) (T - (d + 1)) (z (T - d)) :=
            chainPricingStep_mono _ _ _ (ih (by omega))
        _ = chainPricingStep _ (boundedHaltCharge e) (boundedHaltShares e) (T - (d + 1))
              (z (T - d)) := by
            simp only [chainPricingStep, hrow, hsh]
  simpa using key T le_rfl

/-- **At a code that never halts on `0` the least fixed point at `R_0` is the least fixed point of
the pass/stop chain at `c = 4` and equal shares** at `R_0`. Here the charge and the shares are those
read from `e`. -/
theorem chargedLfp_boundedHalt_zero_of_not_dom {e : Code} (h : ¬ (e.eval 0).Dom) :
    (passChain 1).chargedLfp (boundedHaltCharge e) (boundedHaltShares e) 0 =
      (passChain 1).chargedLfp (passCharge 4) halfShares 0 := by
  have hn : ∀ n, halted e 0 n = false := fun n => by
    by_contra h'
    exact h ((exists_halted_iff e 0).1 ⟨n, by simpa using h'⟩)
  have hγ : boundedHaltCharge e = floorCharge 4 := by
    funext n b
    simp [boundedHaltCharge, hn]
  have hm : boundedHaltShares e = floorShares 4 := by
    funext n b
    simp [boundedHaltShares, hn]
  rw [hγ, hm, chargedLfp_floorCharge_four_zero]

/-- **The least fixed point at `R_0` is not upper semicomputable** as a family over the codes `e`.
Here, on the pass/stop chain, the charge and the shares are those read from `e`. -/
theorem not_isUpperSemicomputable_chargedLfp_boundedHalt_zero :
    ¬ ENNReal.IsUpperSemicomputable fun e : Code ↦
      (passChain 1).chargedLfp (boundedHaltCharge e) (boundedHaltShares e) 0 :=
  not_isUpperSemicomputable_of_dom_ge_of_not_dom_le (n := 0)
    (chargedLfp_zero_lt_gfp_zero (bs := 1) (c := 4) (by norm_num) one_ne_zero)
    (fun _ h ↦ gfp_zero_le_chargedLfp_boundedHalt h)
    fun _ h ↦ (chargedLfp_boundedHalt_zero_of_not_dom h).le

/-- **Every charge read from a code is at most `3`.** -/
theorem boundedHaltCharge_le_three (e : Code) (n : ℕ) (b : Bool) : boundedHaltCharge e n b ≤ 3 := by
  cases h : halted e 0 n
  · cases b
    · simp [boundedHaltCharge, h, floorCharge]
    · simp only [boundedHaltCharge, h, cond_false, floorCharge, if_true, NNReal.coe_ofNat]
      rw [Real.toNNReal_le_iff_le_coe, kappa_four, inv_pow, ← div_eq_inv_mul,
        div_le_iff₀ (by positivity), pow_succ]
      have : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
      norm_num
      linarith
  · simp [boundedHaltCharge, h]

/-- **Every charge read from a code has a floor** on the pass/stop chain. -/
theorem hasChargeFloor_boundedHaltCharge (e : Code) :
    (passChain 1).HasChargeFloor (boundedHaltCharge e) := by
  obtain ⟨q, hq, hle⟩ := hasChargeFloor_floorCharge (c := 4) (by norm_num)
  refine ⟨min q 1, lt_min hq one_pos, fun n b ↦ ?_⟩
  cases h : halted e 0 n
  · simpa [boundedHaltCharge, h] using (min_le_left _ _).trans (hle n b)
  · simp [boundedHaltCharge, h]

/-- **The shares read from a code are unnormalised shares** of the pass/stop chain. -/
theorem isUnnormalizedShares_boundedHaltShares (e : Code) :
    (passChain 1).IsUnnormalizedShares (boundedHaltShares e) := fun n b ↦ by
  cases h : halted e 0 n
  · simpa [boundedHaltShares, h] using floorShares_pos_ne_top (c := 4) (by norm_num) n b
  · cases b
    · simp only [boundedHaltShares, h, cond_true, cond_false, haltStopShare_eq_ofReal]
      exact ⟨ENNReal.ofReal_pos.mpr (by positivity), ENNReal.ofReal_ne_top⟩
    · simp only [boundedHaltShares, h, cond_true]
      exact ⟨tsub_pos_of_lt (haltStopShare_lt_one n),
        ENNReal.sub_ne_top ENNReal.one_ne_top⟩

/-- **The share scale at `R_n` of the shares read from a code is `1` once the code has halted on `0`
within `n` steps, `2` before**, on the pass/stop chain. -/
theorem shareScale_boundedHaltShares (e : Code) (n : ℕ) :
    (passChain 1).shareScale (boundedHaltShares e) n = bif halted e 0 n then 1 else 2 := by
  cases h : halted e 0 n
  · rw [← shareScale_floorShares_four n]
    change ∑' b : Bool, boundedHaltShares e n b = ∑' b : Bool, floorShares 4 n b
    simp [boundedHaltShares, h]
  · change ∑' b : Bool, boundedHaltShares e n b = _
    rw [tsum_bool]
    simp only [boundedHaltShares, h, cond_true, cond_false]
    exact add_tsub_cancel_of_le (haltStopShare_lt_one n).le

/-- The fraction code of the stop share after the halt at `R_n`. -/
def haltStopShareCode (n : ℕ) : FracCode :=
  FracCode.div (FracCode.ofNat 1) (FracCode.pow (FracCode.ofNat 16) (n + 1))

/-- The fraction codes of `boundedHaltShares`, by code, level and position. -/
def boundedHaltShareCode (e : Code) (q : ℕ × ℕ) : FracCode :=
  bif halted e 0 q.1 then
    (bif decide (q.2 = 0) then haltStopShareCode q.1
    else FracCode.sub (FracCode.ofNat 1) (haltStopShareCode q.1))
  else shareCode q

/-- The fraction codes of `boundedHaltCharge`, by code, level and position. -/
def boundedHaltChargeCode (e : Code) (q : ℕ × ℕ) : FracCode :=
  bif halted e 0 q.1 then FracCode.ofNat 1 else chargeCode e q

/-- The stop-share codes are primitive recursive. -/
theorem primrec_haltStopShareCode : Primrec haltStopShareCode :=
  FracCode.primrec₂_div.comp (Primrec.const _)
    (FracCode.primrec₂_pow.comp (Primrec.const _) Primrec.succ)

/-- The share codes are primitive recursive in the code and the pair of level and position. -/
theorem primrec₂_boundedHaltShareCode : Primrec₂ boundedHaltShareCode :=
  Primrec.cond (primrec_halted.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd)))
    (Primrec.cond (Primrec.eq.decide.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 0))
      (primrec_haltStopShareCode.comp (Primrec.fst.comp Primrec.snd))
      (FracCode.primrec₂_sub.comp (Primrec.const _)
        (primrec_haltStopShareCode.comp (Primrec.fst.comp Primrec.snd))))
    (primrec_shareCode.comp Primrec.snd)

/-- The charge codes are primitive recursive in the code and the pair of level and position. -/
theorem primrec₂_boundedHaltChargeCode : Primrec₂ boundedHaltChargeCode :=
  Primrec.cond (primrec_halted.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd)))
    (Primrec.const _) primrec₂_chargeCode

/-- The stop-share code names the stop share after the halt. -/
theorem ofFracCode_haltStopShareCode (n : ℕ) :
    ENNReal.ofFracCode (haltStopShareCode n) = haltStopShare n := by
  simp [haltStopShareCode, haltStopShare]

/-- **The shares read from a code are a computable row** of the presentation. -/
theorem isComputableRow_boundedHaltShares :
    presentation.IsComputableRow boundedHaltShares := by
  refine ⟨boundedHaltShareCode, primrec₂_boundedHaltShareCode.to_comp, fun e n b ↦ ?_⟩
  cases b
  · change boundedHaltShares e n false = ENNReal.ofFracCode (boundedHaltShareCode e (n, 0))
    cases h : halted e 0 n
    · simp only [boundedHaltShares, boundedHaltShareCode, h, cond_false]
      rw [floorShares_four_false]
      simp [shareCode, ofFracCode_affineCode]
    · simp [boundedHaltShares, boundedHaltShareCode, h, ofFracCode_haltStopShareCode]
  · change boundedHaltShares e n true = ENNReal.ofFracCode (boundedHaltShareCode e (n, 1))
    cases h : halted e 0 n
    · simp only [boundedHaltShares, boundedHaltShareCode, h, cond_false]
      rw [floorShares_four_true]
      simp [shareCode, ofFracCode_affineCode]
    · simp [boundedHaltShares, boundedHaltShareCode, h, ofFracCode_haltStopShareCode]

/-- **The charge read from a code is a computable row** of the presentation. -/
theorem isComputableRow_boundedHaltCharge :
    presentation.IsComputableRow fun e n b ↦ (boundedHaltCharge e n b : ℝ≥0∞) := by
  refine ⟨boundedHaltChargeCode, primrec₂_boundedHaltChargeCode.to_comp, fun e n b ↦ ?_⟩
  cases b
  · change (boundedHaltCharge e n false : ℝ≥0∞) =
      ENNReal.ofFracCode (boundedHaltChargeCode e (n, 0))
    cases h : halted e 0 n <;> simp [boundedHaltCharge, boundedHaltChargeCode, chargeCode, h,
      floorCharge]
  · change (boundedHaltCharge e n true : ℝ≥0∞) =
      ENNReal.ofFracCode (boundedHaltChargeCode e (n, 1))
    cases h : halted e 0 n
    · simp only [boundedHaltCharge, boundedHaltChargeCode, chargeCode, h, cond_false]
      rw [floorCharge_four_true]
      simp [ofFracCode_affineCode]
    · simp [boundedHaltCharge, boundedHaltChargeCode, h]

/-- **Under a charge floor and a uniform charge bound, share scale at most one cannot be dropped
from the upper semicomputability of the solved charge**: on the enumerated presentation of the
presented pass/stop chain over the codes, the charge `boundedHaltCharge e` and the shares
`boundedHaltShares e` are computable rows, the shares are unnormalised of share scale `1` at the
levels where the code has halted and `2` at the others, every charge is at most `3` and has a
floor, and the least fixed point is not upper semicomputable as a family over the code and the
rule. -/
theorem enumerated_not_isUpperSemicomputable_chargedLfp_boundedHalt :
    presentation.toEnumeratedPresentation.IsComputableRow
        (fun e n b ↦ (boundedHaltCharge e n b : ℝ≥0∞)) ∧
      presentation.toEnumeratedPresentation.IsComputableRow boundedHaltShares ∧
      (∀ e, (passChain 1).IsUnnormalizedShares (boundedHaltShares e)) ∧
      (∀ e n, (passChain 1).shareScale (boundedHaltShares e) n =
        bif halted e 0 n then 1 else 2) ∧
      (∀ e n b, boundedHaltCharge e n b ≤ 3) ∧
      (∀ e, (passChain 1).HasChargeFloor (boundedHaltCharge e)) ∧
      ¬ ENNReal.IsUpperSemicomputable fun q : Code × ℕ ↦
        (passChain 1).chargedLfp (boundedHaltCharge q.1) (boundedHaltShares q.1) q.2 :=
  ⟨isComputableRow_boundedHaltCharge.toEnumeratedPresentation,
    isComputableRow_boundedHaltShares.toEnumeratedPresentation,
    isUnnormalizedShares_boundedHaltShares, shareScale_boundedHaltShares,
    boundedHaltCharge_le_three, hasChargeFloor_boundedHaltCharge,
    fun h ↦ not_isUpperSemicomputable_chargedLfp_boundedHalt_zero
      (h.comp (f := fun e : Code ↦ (e, 0)) (Computable.id.pair (Computable.const 0)))⟩

end ShareScaleAboveOneBoundedChargeWitness

end CountableSkeleton

end PricedGrammars
