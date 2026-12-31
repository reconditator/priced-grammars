/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.EnumeratedOfComputablePresentation
public import PricedGrammars.Witness.CountableComputablePresentationWitness
public import PricedGrammars.Witness.CountableHaltingChainWitness
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Computability.Halting
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.LeastFixedPoint

/-!
# Witness: under a charge floor the share scale bound cannot be dropped from above

On an enumerated presentation, under a charge floor, at unnormalised shares of share scale at most
one, with the charge and the shares computable rows, the solved charge is upper semicomputable
(`CountableSkeleton.EnumeratedPresentation.isUpperSemicomputable_chargedLfp`). The bound on the
share scale cannot be dropped, even under a charge floor and already on a computable presentation
read as an enumerated one. Over the codes `e` of partial recursive functions, the pass/stop chain
`R_n → a | ⟨R_{n+1}⟩` carries the floor form of the continuum at `c = 4` (stop share
`1/(2κ_n)`, pass share `κ_{n+1}/(2κ_n)`, share scale `2` at every rule, stop charged `1`, pass
charged `4^{−n}κ_{n+1}`, `κ_n = (2·4^n + 1)/3`) at every level at which `e` has not yet halted on
input `0`, and both productions charged `4^{n+1}` from the first level at which it has. Where `e`
never halts the least fixed point at `R_0` is the least fixed point `L` of the pass/stop chain at
equal shares with the pass of `R_n` charged `4^{−n}`; where it halts the least fixed point at `R_0`
is at least that chain's greatest fixed point `U` at `R_0`, and `L < U`. An approximation from
above would separate the two cases, so it would decide that a code never halts.

## Main definitions

All in the witness namespace `PricedGrammars.CountableSkeleton.ShareScaleAboveOneHaltingWitness`.

* `haltCharge` — the charge read from a code.
* `presentation` — the pass/stop chain presented over the codes.
* `affineCode`, `shareCode`, `chargeCode` — the fraction codes of the rows.

## Main results

* `chargedLfp_haltCharge_zero_of_not_dom` — at a code that never halts on `0`, the least fixed
  point at `R_0` equals `L`.
* `gfp_zero_le_chargedLfp_haltCharge` — at a code that halts on `0`, it is at least `U`.
* `not_isUpperSemicomputable_of_dom_ge_of_not_dom_le` — a family over the codes that is at least
  `b` where the code halts on an input and at most `a < b` elsewhere is not upper semicomputable.
* `not_isUpperSemicomputable_chargedLfp_haltCharge_zero` — the least fixed point at `R_0` is not
  upper semicomputable as a family over the codes.
* `enumerated_not_isUpperSemicomputable_chargedLfp_haltCharge` — on the enumerated presentation,
  the charge and the shares are computable rows, the shares are unnormalised of share scale `2`
  at every rule, every charge has a floor, and the least fixed point is not upper
  semicomputable as a family over the code and the rule.

## Modeling decisions

* **The skeleton** is `SolvedChargeContinuumWitness.passChain 1` at every code; only the charge
  depends on the code. The presentation is
  `ComputablePresentationWitness.passChainComputablePresentation` read at one reference, and its
  enumerated form is `CountableSkeleton.ComputablePresentation.toEnumeratedPresentation`.
* **The shares** are `SolvedChargeContinuumWitness.floorShares 4`, the same at every code, and the
  charge before halting is `SolvedChargeContinuumWitness.floorCharge 4`; at `c = 4` all their
  values are rationals, named by fraction codes. The values `L` and `U` are those of
  `SolvedChargeContinuumWitness.endpoints_four` (`1.2419 < L < 1.2420`, `1.3598 < U < 1.3600`).
* **The value read** is the least fixed point `chargedLfp`, the object of the upper
  semicomputability statement.
* **Halting** is `HaltingChainWitness.halted e 0 n`, the evaluation of `e` on `0` within `n`
  steps, monotone in `n`.

## Scope

This module is a witness: one hand-built chain grammar at one family of charges and one share
vector of share scale `2`; nothing here is a result about every admissible grammar. It shows that
the share scale bound cannot be dropped from the upper semicomputability of the solved charge on
an enumerated presentation under a charge floor
(`enumerated_not_isUpperSemicomputable_chargedLfp_haltCharge`). At a code that halts only the
lower bound `U` at `R_0` is stated: neither the exact value, nor its finiteness, nor that it is a
solved charge. The floor holds at every code
(`hasChargeFloor_haltCharge`) but is not given as a code (the floor of a halting member is the
floor form's).

## Tags

witness, countable skeleton, enumerated presentation, computable presentation, share scale,
charge floor, upper semicomputable, halting problem
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

open Nat.Partrec

namespace PricedGrammars

namespace CountableSkeleton

namespace ShareScaleAboveOneHaltingWitness

open SolvedChargeContinuumWitness HaltingChainWitness

/-- The rule scale of the floor form at `c = 4`: `κ_n = (2·4^n + 1)/3`. -/
theorem kappa_four (n : ℕ) : kappa 4 n = (4 ^ n * 2 + 1) / 3 := by
  unfold kappa
  norm_num

/-- **The charge read from a code** `e`, on the pass/stop chain: at `R_n` it is the floor form's
charge at `c = 4` (`1` on the stop, `(8 + 4^{−n})/3` on the pass) while `e` has not halted on
input `0` within `n` steps, and `4^{n+1}` on both productions once it has. -/
def haltCharge (e : Code) : ℕ → Bool → ℝ≥0 := fun n b =>
  bif halted e 0 n then 4 ^ (n + 1) else floorCharge 4 n b

/-- A real affine expression in `4^n`, read in `[0, ∞]`. -/
theorem ofReal_affine_four_pow (a b : ℕ) (n : ℕ) :
    ENNReal.ofReal ((a : ℝ) * 4 ^ n + b) = (a : ℝ≥0∞) * 4 ^ n + b := by
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by norm_num)]
  simp

/-- The stop share of the floor form at `c = 4`: `3/(4·4^n + 2)`. -/
theorem floorShares_four_false (n : ℕ) :
    floorShares 4 n false = 3 / ((4 : ℕ) * 4 ^ n + (2 : ℕ)) := by
  simp only [floorShares, Bool.false_eq_true, if_false, NNReal.coe_ofNat, kappa_four]
  rw [show (1 : ℝ) / (2 * ((4 ^ n * 2 + 1) / 3)) = 3 / ((4 : ℕ) * 4 ^ n + (2 : ℕ)) by
    push_cast; field_simp; ring, ENNReal.ofReal_div_of_pos (by positivity),
    ofReal_affine_four_pow]
  simp

/-- The pass share of the floor form at `c = 4`: `(8·4^n + 1)/(4·4^n + 2)`. -/
theorem floorShares_four_true (n : ℕ) :
    floorShares 4 n true = ((8 : ℕ) * 4 ^ n + (1 : ℕ)) / ((4 : ℕ) * 4 ^ n + (2 : ℕ)) := by
  simp only [floorShares, if_true, NNReal.coe_ofNat, kappa_four]
  rw [show ((4 : ℝ) ^ (n + 1) * 2 + 1) / 3 / (2 * ((4 ^ n * 2 + 1) / 3)) =
      ((8 : ℕ) * 4 ^ n + (1 : ℕ)) / ((4 : ℕ) * 4 ^ n + (2 : ℕ)) by
    push_cast; rw [pow_succ]; field_simp; ring, ENNReal.ofReal_div_of_pos (by positivity),
    ofReal_affine_four_pow, ofReal_affine_four_pow]

/-- The pass charge of the floor form at `c = 4`: `(8·4^n + 1)/(3·4^n)`. -/
theorem floorCharge_four_true (n : ℕ) :
    (floorCharge 4 n true : ℝ≥0∞) = ((8 : ℕ) * 4 ^ n + (1 : ℕ)) / ((3 : ℕ) * 4 ^ n + (0 : ℕ)) := by
  simp only [floorCharge, if_true, NNReal.coe_ofNat, kappa_four]
  rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by positivity)]
  rw [show ((4 : ℝ)⁻¹ ^ n * ((4 ^ (n + 1) * 2 + 1) / 3)) =
      ((8 : ℕ) * 4 ^ n + (1 : ℕ)) / ((3 : ℕ) * 4 ^ n + (0 : ℕ)) by
    push_cast; rw [pow_succ, inv_pow]; field_simp; ring, ENNReal.ofReal_div_of_pos (by positivity),
    ofReal_affine_four_pow, ofReal_affine_four_pow]

/-- **The presentation** of the family: the pass/stop chain `R_n → a | ⟨R_{n+1}⟩`, the same
skeleton at every code, `a` at position `0` and the pass at position `1`. -/
def presentation : ComputablePresentation fun _ : Code ↦ passChain 1 :=
  ComputablePresentationWitness.passChainComputablePresentation.comp (Computable.const 1)

/-- The fraction code of `a·4^n + b`. -/
def affineCode (a b n : ℕ) : FracCode :=
  FracCode.add (FracCode.natMul a (FracCode.pow (FracCode.ofNat 4) n)) (FracCode.ofNat b)

/-- The fraction code `affineCode a b n` names `a·4^n + b`. -/
theorem ofFracCode_affineCode (a b n : ℕ) :
    ENNReal.ofFracCode (affineCode a b n) = (a : ℝ≥0∞) * 4 ^ n + b := by
  simp [affineCode]

/-- `affineCode a b` is primitive recursive in `n`. -/
theorem primrec_affineCode (a b : ℕ) : Primrec (affineCode a b) :=
  FracCode.primrec₂_add.comp (FracCode.primrec₂_natMul.comp (Primrec.const a)
    (FracCode.primrec₂_pow.comp (Primrec.const _) Primrec.id)) (Primrec.const _)

/-- The fraction codes of the floor form's shares at `c = 4`, by level and position. -/
def shareCode (q : ℕ × ℕ) : FracCode :=
  bif decide (q.2 = 0) then FracCode.div (FracCode.ofNat 3) (affineCode 4 2 q.1)
  else FracCode.div (affineCode 8 1 q.1) (affineCode 4 2 q.1)

/-- The fraction codes of `haltCharge`, by code, level and position. -/
def chargeCode (e : Code) (q : ℕ × ℕ) : FracCode :=
  bif halted e 0 q.1 then FracCode.pow (FracCode.ofNat 4) (q.1 + 1)
  else bif decide (q.2 = 0) then FracCode.ofNat 1
  else FracCode.div (affineCode 8 1 q.1) (affineCode 3 0 q.1)

/-- Halting within `k` steps on input `0` is primitive recursive in the code and `k`. -/
theorem primrec_halted : Primrec fun a : Code × ℕ ↦ halted a.1 0 a.2 :=
  Primrec.option_isSome.comp (Code.primrec_evaln.comp
    ((Primrec.pair Primrec.snd Primrec.fst).pair (Primrec.const 0)))

/-- The share codes are primitive recursive. -/
theorem primrec_shareCode : Primrec shareCode :=
  Primrec.cond (Primrec.eq.decide.comp Primrec.snd (Primrec.const 0))
    (FracCode.primrec₂_div.comp (Primrec.const _) ((primrec_affineCode 4 2).comp Primrec.fst))
    (FracCode.primrec₂_div.comp ((primrec_affineCode 8 1).comp Primrec.fst)
      ((primrec_affineCode 4 2).comp Primrec.fst))

/-- The charge codes are primitive recursive in the code and the pair of level and position. -/
theorem primrec₂_chargeCode : Primrec₂ chargeCode :=
  Primrec.cond (primrec_halted.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd)))
    (FracCode.primrec₂_pow.comp (Primrec.const _)
      (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)))
    (Primrec.cond (Primrec.eq.decide.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 0))
      (Primrec.const _)
      (FracCode.primrec₂_div.comp ((primrec_affineCode 8 1).comp (Primrec.fst.comp Primrec.snd))
        ((primrec_affineCode 3 0).comp (Primrec.fst.comp Primrec.snd))))

/-- **The floor form's shares at `c = 4` are a computable row** of the presentation. -/
theorem isComputableRow_floorShares :
    presentation.IsComputableRow fun _ ↦ floorShares 4 := by
  refine ⟨fun _ q ↦ shareCode q, (primrec_shareCode.to_comp.comp Computable.snd).to₂,
    fun e n b ↦ ?_⟩
  cases b
  · change floorShares 4 n false = ENNReal.ofFracCode (shareCode (n, 0))
    rw [floorShares_four_false]
    simp [shareCode, ofFracCode_affineCode]
  · change floorShares 4 n true = ENNReal.ofFracCode (shareCode (n, 1))
    rw [floorShares_four_true]
    simp [shareCode, ofFracCode_affineCode]

/-- **The charge read from a code is a computable row** of the presentation. -/
theorem isComputableRow_haltCharge :
    presentation.IsComputableRow fun e n b ↦ (haltCharge e n b : ℝ≥0∞) := by
  refine ⟨chargeCode, primrec₂_chargeCode.to_comp, fun e n b ↦ ?_⟩
  cases b
  · change (haltCharge e n false : ℝ≥0∞) = ENNReal.ofFracCode (chargeCode e (n, 0))
    cases h : halted e 0 n <;> simp [haltCharge, chargeCode, h, floorCharge]
  · change (haltCharge e n true : ℝ≥0∞) = ENNReal.ofFracCode (chargeCode e (n, 1))
    cases h : halted e 0 n
    · simp only [haltCharge, chargeCode, h, cond_false]
      rw [floorCharge_four_true]
      simp [ofFracCode_affineCode]
    · simp [haltCharge, chargeCode, h]

/-- **At the floor form at `c = 4`, the charged operator at `R_n` is at most `2κ_n`**, whatever the
vector: the stop production alone, of share `1/(2κ_n)` and charge `1`, bounds it. Here the floor
form is on the pass/stop chain, and `κ_n` is its rule scale. -/
theorem chargedPhiAtShares_floorCharge_four_le (x : ℕ → ℝ≥0∞) (n : ℕ) :
    (passChain 1).chargedPhiAtShares (floorCharge 4) (floorShares 4) x n ≤
      ENNReal.ofReal (2 * kappa 4 n) := by
  rw [chain_chargedPhiAtShares_apply, chainPricingStep, ENNReal.inv_le_iff_inv_le]
  refine le_trans ?_ (ENNReal.le_tsum false)
  have hk : 0 < kappa 4 n := by simpa using kappa_pos (c := 4) (by norm_num) n
  simp only [floorShares, floorCharge, Bool.false_eq_true, if_false, ENNReal.coe_one,
    Bool.toNat_false, mul_zero, Nat.cast_zero, zero_mul, add_zero, div_one, NNReal.coe_ofNat]
  rw [← ENNReal.ofReal_inv_of_pos (by positivity)]
  apply le_of_eq
  congr 1
  field_simp

/-- **Once the code has halted, the charged operator at `R_n` is at least `2κ_n`**, whatever the
vector: both productions are charged `4^{n+1}` and the share scale is `2`. Here, on the pass/stop
chain, the charge is the one read from `e`, and the shares and `κ_n` are the floor form's at
`c = 4`. -/
theorem le_chargedPhiAtShares_haltCharge {e : Code} {n : ℕ} (h : halted e 0 n = true)
    (x : ℕ → ℝ≥0∞) :
    ENNReal.ofReal (2 * kappa 4 n) ≤
      (passChain 1).chargedPhiAtShares (haltCharge e) (floorShares 4) x n := by
  rw [chain_chargedPhiAtShares_apply, chainPricingStep, ENNReal.le_inv_iff_le_inv]
  have hk : 0 < kappa 4 n := by simpa using kappa_pos (c := 4) (by norm_num) n
  have hs : ∑' b : Bool, floorShares 4 n b = ENNReal.ofReal 2 := by
    have := shareScale_floorShares (c := 4) (by norm_num) n
    change ∑' b : Bool, floorShares 4 n b = _ at this
    rw [this]
    norm_num
  calc ∑' b : Bool, floorShares 4 n b / ((haltCharge e n b : ℝ≥0∞) + (1 * b.toNat : ℕ) * x (n + 1))
      ≤ ∑' b : Bool, floorShares 4 n b / ((4 : ℝ≥0∞) ^ (n + 1)) := by
        refine ENNReal.tsum_le_tsum fun b => ENNReal.div_le_div_left ?_ _
        simp [haltCharge, h]
    _ = ENNReal.ofReal 2 / ((4 : ℝ≥0∞) ^ (n + 1)) := by
        simp only [div_eq_mul_inv]
        rw [ENNReal.tsum_mul_right, hs]
    _ ≤ (ENNReal.ofReal (2 * kappa 4 n))⁻¹ := by
        rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_ofNat 4,
          ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_div_of_pos (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [kappa_four, div_le_iff₀ (by positivity), pow_succ]
        have : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
        field_simp
        nlinarith

/-- **At a code that never halts on `0` the charge is the floor form's at `c = 4`.** -/
theorem haltCharge_of_not_dom {e : Code} (h : ¬ (e.eval 0).Dom) :
    haltCharge e = floorCharge 4 := by
  funext n b
  have hn : halted e 0 n = false := by
    by_contra h'
    exact h ((exists_halted_iff e 0).1 ⟨n, by simpa using h'⟩)
  simp [haltCharge, hn]

/-- **The floor form's least fixed point at `R_0` is the least of the pass/stop chain at `c = 4`**,
equal shares and the pass of `R_n` charged `4^{−n}`. -/
theorem chargedLfp_floorCharge_four_zero :
    (passChain 1).chargedLfp (floorCharge 4) (floorShares 4) 0 =
      (passChain 1).chargedLfp (passCharge 4) halfShares 0 := by
  have hc : (2 : ℝ≥0) < 4 := by norm_num
  have hlt := chargedLfp_zero_lt_gfp_zero (bs := 1) (c := 4) (by norm_num) one_ne_zero
  have hset := setOf_apply_zero_floor_eq_Icc hc
  obtain ⟨y, hy, hy0⟩ : _ ∈ {v | ∃ y, (passChain 1).IsSolvedCharge (floorCharge 4)
      (floorShares 4) y ∧ y 0 = v} := hset ▸ Set.left_mem_Icc.mpr hlt.le
  have hm : (passChain 1).IsUnnormalizedShares (floorShares 4) :=
    fun n b => floorShares_pos_ne_top hc n b
  have hRF : (passChain 1).HasPositiveRuleFloor (floorCharge 4) (floorShares 4) :=
    hasPositiveRuleFloor_of_hasFiniteProductions (G := passChain 1)
      (fun _ => (inferInstance : Finite Bool)) (fun n b => floorCharge_pos hc n b)
      fun n b => (floorShares_pos_ne_top hc n b).2
  have hl := isSolvedCharge_chargedLfp productive_passChain hm hRF
  refine le_antisymm (hy0 ▸ OrderHom.lfp_le _ hy.fixed.le 0) ?_
  have hmem : (passChain 1).chargedLfp (floorCharge 4) (floorShares 4) 0 ∈ Set.Icc
      ((passChain 1).chargedLfp (passCharge 4) halfShares 0)
      (((passChain 1).chargedPhiAtShares (passCharge 4) halfShares).gfp 0) :=
    hset ▸ ⟨_, hl, rfl⟩
  exact hmem.1

/-- **At a code that halts on `0` the least fixed point at `R_0` is at least the greatest fixed
point of the pass/stop chain at `c = 4` and equal shares** at `R_0`: a solved charge of the floor
form taking that value at `R_0` lies below the least fixed point down to the first level at which
the code has halted, by the bound there and the monotone backward recurrence above it. Here the
charge is the one read from `e` and the shares are the floor form's at `c = 4`. -/
theorem gfp_zero_le_chargedLfp_haltCharge {e : Code} (h : (e.eval 0).Dom) :
    ((passChain 1).chargedPhiAtShares (passCharge 4) halfShares).gfp 0 ≤
      (passChain 1).chargedLfp (haltCharge e) (floorShares 4) 0 := by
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
  set z := (passChain 1).chargedLfp (haltCharge e) (floorShares 4) with hzdef
  have hz : (passChain 1).chargedPhiAtShares (haltCharge e) (floorShares 4) z = z :=
    OrderHom.map_lfp _
  have key : ∀ d, d ≤ T → y (T - d) ≤ z (T - d) := by
    intro d
    induction d with
    | zero =>
      intro _
      rw [Nat.sub_zero, ← congrFun hy.fixed T, ← congrFun hz T]
      exact (chargedPhiAtShares_floorCharge_four_le y T).trans
        (le_chargedPhiAtShares_haltCharge hTh z)
    | succ d ih =>
      intro hd
      have hn : T - (d + 1) + 1 = T - d := by omega
      have hrow : haltCharge e (T - (d + 1)) = floorCharge 4 (T - (d + 1)) := by
        funext b
        simp [haltCharge, hbefore _ (by omega : T - (d + 1) < T)]
      rw [← congrFun hy.fixed, ← congrFun hz, chain_chargedPhiAtShares_apply,
        chain_chargedPhiAtShares_apply, hn]
      calc chainPricingStep _ (floorCharge 4) (floorShares 4) (T - (d + 1)) (y (T - d))
          ≤ chainPricingStep _ (floorCharge 4) (floorShares 4) (T - (d + 1)) (z (T - d)) :=
            chainPricingStep_mono _ _ _ (ih (by omega))
        _ = chainPricingStep _ (haltCharge e) (floorShares 4) (T - (d + 1)) (z (T - d)) := by
            simp only [chainPricingStep, hrow]
  simpa using key T le_rfl

/-- **At a code that never halts on `0` the least fixed point at `R_0` is the least fixed point of
the pass/stop chain at `c = 4` and equal shares** at `R_0`. Here the charge is the one read from `e`
and the shares are the floor form's at `c = 4`. -/
theorem chargedLfp_haltCharge_zero_of_not_dom {e : Code} (h : ¬ (e.eval 0).Dom) :
    (passChain 1).chargedLfp (haltCharge e) (floorShares 4) 0 =
      (passChain 1).chargedLfp (passCharge 4) halfShares 0 := by
  rw [haltCharge_of_not_dom h, chargedLfp_floorCharge_four_zero]

/-- **A family over the codes separated by halting is not upper semicomputable**: if it is at least
`b` at every code that halts on `n` and at most `a < b` at every other code, it is not upper
semicomputable. -/
theorem not_isUpperSemicomputable_of_dom_ge_of_not_dom_le {n : ℕ} {f : Code → ℝ≥0∞} {a b : ℝ≥0∞}
    (hab : a < b) (h1 : ∀ c, (c.eval n).Dom → b ≤ f c) (h0 : ∀ c, ¬ (c.eval n).Dom → f c ≤ a) :
    ¬ ENNReal.IsUpperSemicomputable f := by
  intro hU
  obtain ⟨p, hap, hpb⟩ := ENNReal.exists_ofFracCode_some_btwn hab
  have hre := ENNReal.isUpperSemicomputable_iff_rePred.1 hU
  have hg : Computable fun c : Code ↦ (c, p) := Computable.pair Computable.id (Computable.const _)
  have hc : REPred fun c : Code ↦ f c < ENNReal.ofFracCode (some p) := by
    unfold REPred at hre ⊢
    exact Partrec.comp hre hg
  refine ComputablePred.halting_problem_not_re n (hc.of_eq fun c ↦ ?_)
  by_cases h : (c.eval n).Dom
  · exact iff_of_false (not_lt.2 (hpb.le.trans (h1 c h))) (not_not.2 h)
  · exact iff_of_true ((h0 c h).trans_lt hap) h

/-- **Every charge read from a code has a floor** on the pass/stop chain. -/
theorem hasChargeFloor_haltCharge (e : Code) : (passChain 1).HasChargeFloor (haltCharge e) := by
  obtain ⟨q, hq, hle⟩ := hasChargeFloor_floorCharge (c := 4) (by norm_num)
  refine ⟨min q 1, lt_min hq one_pos, fun n b ↦ ?_⟩
  cases h : halted e 0 n
  · simpa [haltCharge, h] using (min_le_left _ _).trans (hle n b)
  · simp only [haltCharge, h, cond_true]
    exact (min_le_right _ _).trans (one_le_pow₀ (by norm_num))

/-- **Share scale two at every rule** for the floor form's shares at `c = 4` on the pass/stop chain.
-/
theorem shareScale_floorShares_four (n : ℕ) : (passChain 1).shareScale (floorShares 4) n = 2 := by
  rw [shareScale_floorShares (c := 4) (by norm_num) n]
  norm_num

/-- **The solved charge at `R_0` is not upper semicomputable** as a family over the codes. Here, on
the pass/stop chain, the charge is the one read from `e` and the shares are the floor form's at
`c = 4`. -/
theorem not_isUpperSemicomputable_chargedLfp_haltCharge_zero :
    ¬ ENNReal.IsUpperSemicomputable fun e : Code ↦
      (passChain 1).chargedLfp (haltCharge e) (floorShares 4) 0 :=
  not_isUpperSemicomputable_of_dom_ge_of_not_dom_le (n := 0)
    (chargedLfp_zero_lt_gfp_zero (bs := 1) (c := 4) (by norm_num) one_ne_zero)
    (fun _ h ↦ gfp_zero_le_chargedLfp_haltCharge h)
    fun _ h ↦ (chargedLfp_haltCharge_zero_of_not_dom h).le

/-- **Under a charge floor, share scale at most one cannot be dropped from the upper
semicomputability of the solved charge**: on the enumerated presentation of the presented pass/stop
chain over the codes, the charge `haltCharge e` and the shares `floorShares 4` are computable rows,
the shares are unnormalised of share scale `2` at every rule, every charge has a floor, and the
least fixed point is not upper semicomputable as a family over the code and the rule. -/
theorem enumerated_not_isUpperSemicomputable_chargedLfp_haltCharge :
    presentation.toEnumeratedPresentation.IsComputableRow
        (fun e n b ↦ (haltCharge e n b : ℝ≥0∞)) ∧
      presentation.toEnumeratedPresentation.IsComputableRow (fun _ ↦ floorShares 4) ∧
      (passChain 1).IsUnnormalizedShares (floorShares 4) ∧
      (∀ n, (passChain 1).shareScale (floorShares 4) n = 2) ∧
      (∀ e, (passChain 1).HasChargeFloor (haltCharge e)) ∧
      ¬ ENNReal.IsUpperSemicomputable fun q : Code × ℕ ↦
        (passChain 1).chargedLfp (haltCharge q.1) (floorShares 4) q.2 :=
  ⟨isComputableRow_haltCharge.toEnumeratedPresentation,
    isComputableRow_floorShares.toEnumeratedPresentation,
    fun n b ↦ floorShares_pos_ne_top (c := 4) (by norm_num) n b, shareScale_floorShares_four,
    hasChargeFloor_haltCharge, fun h ↦ not_isUpperSemicomputable_chargedLfp_haltCharge_zero
      (h.comp (f := fun e : Code ↦ (e, 0)) (Computable.id.pair (Computable.const 0)))⟩

end ShareScaleAboveOneHaltingWitness

end CountableSkeleton

end PricedGrammars
