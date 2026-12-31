/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.RuleCutLowerEnd
public import PricedGrammars.Countable.SolverObjects
public import PricedGrammars.Witness.CountableProductiveSkeletonNeededWitness
public import PricedGrammars.Witness.CountableSolvedChargeContinuumWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.RuleCutJointBracket
import PricedGrammars.Countable.RuleCutReadings
import PricedGrammars.Countable.RuleTruncationGreatestFixedPoint
import PricedGrammars.Countable.SolvedChargeUniqueness
import PricedGrammars.Witness.CountableLoopPricingReadingsWitness

/-!
# The joint bracket and the uniqueness of the solved charge: two hypotheses are needed

On a productive skeleton, at a charge with a positive lower bound at each rule, under the positive
rule floor and at unnormalised shares of share scale at most one, the gap between the two ends of
the joint bracket tends to `0` at every rule exactly when the solved charge is unique. Here the gap
tends to `0` and the solved charge is not unique, or there is none.

*Share scale at most one.* On `R_n → a | ⟨R_{n+1}⟩` let `R_n` have both charges `4·2^{n(n+1)}` and
the shares `2` (stop) and `2·4^n` (pass). This is the pass/stop chain at the charges `1` and
`4^{−n}` and the shares `1/2` with the value of `R_n` multiplied by `2^{n(n+1)}`, so it has two
solved charges. The charge `4·2^{n(n+1)}`, held at the late rules of the lower end, is at least the
greatest fixed point there, so both ends tend to the greatest fixed point.

*A productive skeleton.* On the loop `o → ⟨o⟩` at the unit charge and the share `1`, with every
production kept, both ends are `∞` at every stage, and there is no solved charge.

## Main results

* `CountableSkeleton.JointBracketHypothesesWitness.two_solvedCharges` — the chain has two.
* `CountableSkeleton.JointBracketHypothesesWitness.gfp_le_lowerEnd` — the lower end lies above the
  greatest fixed point.
* `CountableSkeleton.JointBracketHypothesesWitness.witness_steepChain_bracket_closes`,
  `CountableSkeleton.JointBracketHypothesesWitness.witness_loop_bracket_closes` — the gap tends to
  `0`, with two solved charges on the chain and none on the loop.

## Modeling decisions

* The chain is `CountableSkeleton.SolvedChargeContinuumWitness.passChain 1`: production `true` of
  `R_n` passes to `R_{n+1}`, production `false` stops. Every production is kept at every stage, and
  `R_n` has the index `n`. The gap is a truncated subtraction in `[0, ∞]`.

## Scope

* The share scales of the chain are finite at every rule and unbounded over the rules; at bounded
  share scales above one nothing is said.
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace JointBracketHypothesesWitness

open SolvedChargeContinuumWitness

/-- The multiplier `2^{n(n+1)}` of the value of `R_n`. -/
def scale (n : ℕ) : ℝ≥0 := 2 ^ (n * (n + 1))

theorem scale_pos (n : ℕ) : 0 < scale n := pow_pos two_pos _

theorem scale_succ (n : ℕ) : scale (n + 1) = 4 * 4 ^ n * scale n := by
  rw [scale, scale, show (4 : ℝ≥0) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add, ← pow_add]
  congr 1
  ring

/-- Both charges of `R_n` are `4·2^{n(n+1)}`. -/
def steepCharge : ℕ → Bool → ℝ≥0 := fun n _ => 4 * scale n

/-- The shares of `R_n`: `2` for the stop and `2·4^n` for the pass. -/
def steepShares : ℕ → Bool → ℝ≥0∞ := fun n b => if b then 2 * 4 ^ n else 2

/-- The charged operator on the pass/stop chain at `R_n`, for any charge and any shares. -/
theorem chargedPhiAtShares_passChain_one_apply (γ : ℕ → Bool → ℝ≥0) (m : ℕ → Bool → ℝ≥0∞)
    (x : ℕ → ℝ≥0∞) (n : ℕ) :
    (passChain 1).chargedPhiAtShares γ m x n =
      (m n false / γ n false + m n true / (γ n true + x (n + 1)))⁻¹ := by
  rw [chargedPhiAtShares_apply]
  refine congrArg _ ((tsum_bool _).trans ?_)
  congr 1
  · simp [prodCharge]
  · simp [prodCharge]

/-- **The steep chain is the pass/stop chain, rescaled**: its charged operator at `2^{n(n+1)}·x_n`
is `2^{n(n+1)}` times that of the pass/stop chain at `x`. Here the pass/stop chain is at the shares
`1/2`, the stop charged `1` and the pass of `R_n` charged `4^{−n}`. -/
theorem chargedPhiAtShares_steep (x : ℕ → ℝ≥0∞) :
    (passChain 1).chargedPhiAtShares steepCharge steepShares (fun n => scale n * x n) =
      fun n => scale n * (passChain 1).chargedPhiAtShares (passCharge 4) halfShares x n := by
  funext n
  have h0 : (scale n : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 (scale_pos n).ne'
  have hs : ((scale n : ℝ≥0) : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  have h4 : (4 : ℝ≥0∞) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  have h4t : (4 : ℝ≥0∞) ^ n ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  have h44 : (4 : ℝ≥0∞) ^ n * 4⁻¹ ^ n = 1 := by
    rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
  have hinv : ∀ a : ℝ≥0∞, (scale n : ℝ≥0∞) * a⁻¹ = ((scale n : ℝ≥0∞)⁻¹ * a)⁻¹ := fun a => by
    rw [ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.2 hs)) (Or.inl (ENNReal.inv_ne_top.2 h0)),
      inv_inv]
  have h2s : (2 * (scale n : ℝ≥0∞))⁻¹ = (scale n : ℝ≥0∞)⁻¹ * 2⁻¹ := by
    rw [ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_comm]
  have hstop : 2 / (4 * (scale n : ℝ≥0∞)) = (scale n : ℝ≥0∞)⁻¹ * 2⁻¹ := by
    have h := ENNReal.mul_div_mul_left (c := 2) 1 (2 * (scale n : ℝ≥0∞)) two_ne_zero
      ENNReal.ofNat_ne_top
    rw [mul_one, ← mul_assoc, one_div, h2s] at h
    rw [← h]
    norm_num
  have hpass : ∀ B : ℝ≥0∞, 2 * 4 ^ n / (4 * 4 ^ n * scale n * B) =
      (scale n : ℝ≥0∞)⁻¹ * (2⁻¹ / B) := fun B => by
    have h := ENNReal.mul_div_mul_left (c := 2 * 4 ^ n) 1 (2 * (scale n : ℝ≥0∞) * B)
      (mul_ne_zero two_ne_zero h4) (ENNReal.mul_ne_top ENNReal.ofNat_ne_top h4t)
    rw [mul_one, one_div, ENNReal.mul_inv (Or.inl (mul_ne_zero two_ne_zero h0))
      (Or.inl (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hs)), h2s, mul_assoc] at h
    rw [div_eq_mul_inv 2⁻¹ B, ← mul_assoc, ← h]
    congr 1
    ring
  have harg : (4 * (scale n : ℝ≥0∞) + 4 * 4 ^ n * scale n * x (n + 1)) =
      4 * 4 ^ n * scale n * (4⁻¹ ^ n + x (n + 1)) := by
    rw [mul_add]
    congr 1
    calc 4 * (scale n : ℝ≥0∞) = 4 * scale n * (4 ^ n * 4⁻¹ ^ n) := by rw [h44, mul_one]
      _ = 4 * 4 ^ n * scale n * 4⁻¹ ^ n := by ring
  rw [chargedPhiAtShares_passChain_one_apply, chargedPhiAtShares_passChain_one_apply, scale_succ]
  simp only [steepCharge, steepShares, halfShares, passCharge, if_true, Bool.false_eq_true,
    if_false]
  push_cast
  rw [harg, hstop, hpass, hinv, mul_add, div_one]

/-- **The steep chain has two solved charges.** Here the steep chain is the pass/stop chain at the
charge `steepCharge` and the shares `steepShares`. -/
theorem two_solvedCharges : ∃ x y : ℕ → ℝ≥0∞, x ≠ y ∧
    (passChain 1).IsSolvedCharge steepCharge steepShares x ∧
      (passChain 1).IsSolvedCharge steepCharge steepShares y := by
  have hc : (4 : ℝ≥0) ≠ 0 := by norm_num
  have hmap : ∀ x, (passChain 1).IsSolvedCharge (passCharge 4) halfShares x →
      (passChain 1).IsSolvedCharge steepCharge steepShares fun n => scale n * x n := fun x hx =>
    ⟨fun n => ENNReal.mul_pos (ENNReal.coe_ne_zero.2 (scale_pos n).ne') (hx.pos n).ne',
      fun n => ENNReal.mul_ne_top ENNReal.coe_ne_top (hx.ne_top n), by
        rw [chargedPhiAtShares_steep, hx.fixed]⟩
  refine ⟨_, _, fun h => ?_, hmap _ (isSolvedCharge_least hc), hmap _ (isSolvedCharge_greatest hc)⟩
  have hlt := chargedLfp_zero_lt_gfp_zero (bs := 1) (c := 4) (by norm_num) one_ne_zero
  have h0 := congrFun h 0
  simp only [scale, zero_mul, pow_zero, ENNReal.coe_one, one_mul] at h0
  exact hlt.ne h0

/-- The greatest fixed point of the steep chain is at most the charge `4·2^{n(n+1)}` of `R_n`. Here
the steep chain is the pass/stop chain at the charge `steepCharge` and the shares `steepShares`. -/
theorem gfp_steep_le (n : ℕ) :
    ((passChain 1).chargedPhiAtShares steepCharge steepShares).gfp n ≤ (4 * scale n : ℝ≥0) := by
  rw [← congrFun (OrderHom.map_gfp ((passChain 1).chargedPhiAtShares steepCharge steepShares)) n,
    chargedPhiAtShares_passChain_one_apply]
  refine ENNReal.inv_le_iff_inv_le.2 (le_trans ?_ le_self_add)
  simp only [steepCharge, steepShares, Bool.false_eq_true, if_false, div_eq_mul_inv]
  exact le_mul_of_one_le_left zero_le one_le_two

theorem steepShares_pos_ne_top (n : ℕ) (b : Bool) : 0 < steepShares n b ∧ steepShares n b ≠ ⊤ := by
  cases b
  · exact ⟨two_pos, ENNReal.ofNat_ne_top⟩
  · exact ⟨ENNReal.mul_pos two_ne_zero (pow_ne_zero _ (by norm_num)),
      ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.pow_ne_top (by norm_num))⟩

/-- **The lower end lies above the greatest fixed point** of the steep chain, at every stage. Here
the steep chain is the pass/stop chain at the charge `steepCharge` and the shares `steepShares`,
every production is kept, and the floor at a rule is its charge. -/
theorem gfp_le_lowerEnd (N : ℕ) :
    ((passChain 1).chargedPhiAtShares steepCharge steepShares).gfp ≤
      OrderHom.lfp ((passChain 1).withTailStop.layerPhiAtShares
        ((passChain 1).tailStopCharge steepCharge fun n => 4 * scale n)
        ((passChain 1).tailStopShares steepShares fun _ => Set.univ) {n | N < n}
        fun n => ((4 * scale n : ℝ≥0) : ℝ≥0∞)) := by
  classical
  set T := ((passChain 1).chargedPhiAtShares steepCharge steepShares).gfp with hT
  have hTfix : (passChain 1).chargedPhiAtShares steepCharge steepShares T = T := OrderHom.map_gfp _
  set Lo := (passChain 1).withTailStop.layerPhiAtShares
        ((passChain 1).tailStopCharge steepCharge fun n => 4 * scale n)
        ((passChain 1).tailStopShares steepShares fun _ => Set.univ) {n | N < n}
        fun n => ((4 * scale n : ℝ≥0) : ℝ≥0∞) with hLo
  have hfix : Lo Lo.lfp = Lo.lfp := OrderHom.map_lfp Lo
  have hheld : ∀ n, N < n → T n ≤ Lo.lfp n := fun n hn => by
    have hmem : n ∈ {n | N < n} := hn
    rw [← congrFun hfix n, hLo, layerPhiAtShares_apply]
    simp only [Set.piecewise, hmem, ↓reduceIte]
    exact gfp_steep_le n
  have key : ∀ j n, N < n + j → T n ≤ Lo.lfp n := fun j => by
    induction j with
    | zero => exact fun n hn => hheld n hn
    | succ j ih =>
      intro n hn
      by_cases h : N < n
      · exact hheld n h
      have hmem : n ∉ {n | N < n} := h
      rw [← congrFun hfix n, hLo, layerPhiAtShares_apply, ← hLo]
      simp only [Set.piecewise, hmem, ↓reduceIte]
      rw [withTailStop_chargedPhiAtShares_univ, ← congrFun hTfix n,
        chargedPhiAtShares_passChain_one_apply, chargedPhiAtShares_passChain_one_apply]
      have hnext : T (n + 1) ≤ if N < n + 1 then ((4 * scale (n + 1) : ℝ≥0) : ℝ≥0∞)
          else Lo.lfp (n + 1) := by
        split_ifs
        exacts [gfp_steep_le (n + 1), ih (n + 1) (by omega)]
      refine ENNReal.inv_le_inv.2 (add_le_add le_rfl (ENNReal.div_le_div_left
        (add_le_add le_rfl (hnext.trans_eq ?_)) _))
      simp only [Set.piecewise, Set.mem_ofPred_eq]
  exact fun n => key (N + 1) n (by omega)

/-- **Share scale at most one is needed**: on the productive steep chain, at a positive charge that
is its own per-rule floor, with every production kept and the indexing `n`, the gap of the joint
bracket tends to `0` at every rule, and there are two solved charges. Here the steep chain is the
pass/stop chain at the charge `steepCharge` and the positive, finite shares `steepShares`. -/
theorem witness_steepChain_bracket_closes :
    (passChain 1).Productive ∧ (passChain 1).IsPositiveCharge steepCharge ∧
      (passChain 1).IsUnnormalizedShares steepShares ∧
      (∀ n, 0 < 4 * scale n ∧ ∀ b, 4 * scale n ≤ steepCharge n b) ∧
      (∀ n, Tendsto (fun k : ℕ × ℕ =>
        OrderHom.lfp ((passChain 1).layerPhiAtShares steepCharge
          ((passChain 1).keptShares steepShares fun _ => Set.univ) {n | k.2 < n} fun _ => ⊤) n -
        OrderHom.lfp ((passChain 1).withTailStop.layerPhiAtShares
          ((passChain 1).tailStopCharge steepCharge fun n => 4 * scale n)
          ((passChain 1).tailStopShares steepShares fun _ => Set.univ) {n | k.2 < n}
          fun n => ((4 * scale n : ℝ≥0) : ℝ≥0∞)) n) atTop (𝓝 0)) ∧
      ∃ x y : ℕ → ℝ≥0∞, x ≠ y ∧ (passChain 1).IsSolvedCharge steepCharge steepShares x ∧
        (passChain 1).IsSolvedCharge steepCharge steepShares y := by
  have hpos : ∀ n, 0 < 4 * scale n := fun n => mul_pos (by norm_num) (scale_pos n)
  refine ⟨productive_passChain, fun n _ => hpos n, steepShares_pos_ne_top,
    fun n => ⟨hpos n, fun _ => le_rfl⟩, fun n => ?_, ?_⟩
  · set hi : ℕ × ℕ → ℕ → ℝ≥0∞ := fun k => OrderHom.lfp ((passChain 1).layerPhiAtShares steepCharge
      ((passChain 1).keptShares steepShares fun _ => Set.univ) {n | k.2 < n} fun _ => ⊤) with hhi
    set T := ((passChain 1).chargedPhiAtShares steepCharge steepShares).gfp with hT
    have hA : ∀ N N', N ≤ N' → ∀ R, (fun (_ : ℕ) (_ : ℕ) => (Set.univ : Set Bool)) N R ⊆
        (fun (_ : ℕ) (_ : ℕ) => (Set.univ : Set Bool)) N' R := fun _ _ _ _ => subset_rfl
    have hanti : Antitone hi := (antitone_lfp_layerPhiAtShares_keptShares (G := passChain 1)
      steepCharge steepShares hA fun n => n).2
    have hinf : (⨅ k, hi k) ≤ T := OrderHom.le_gfp _
      (chargedPhiAtShares_iInf_lfp_layerPhiAtShares_keptShares (G := passChain 1) steepCharge
        steepShares hA (fun _ _ => ⟨0, trivial⟩) fun n => n).ge
    have hTfin : T n ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top (gfp_steep_le n)
    have hlim : Tendsto (fun k => hi k n - T n) atTop (𝓝 0) := by
      have h := ENNReal.Tendsto.sub (tendsto_atTop_iInf fun _ _ h => hanti h n)
        (tendsto_const_nhds (x := T n)) (Or.inr hTfin)
      rwa [tsub_eq_zero_of_le ((iInf_apply (f := hi) (a := n)).symm.trans_le (hinf n))] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
      fun k => tsub_le_tsub_left (gfp_le_lowerEnd k.2 n) _
  · exact two_solvedCharges

open LocalExtinctionCertificateWitness ProductiveSkeletonNeededWitness
  LoopPricingReadingsWitness in
/-- **A productive skeleton is needed**: on the loop at the unit charge and the share profile `1`,
with every production kept, the gap of the joint bracket is `0` at every stage, and there is no
solved charge. -/
theorem witness_loop_bracket_closes :
    ¬ loop.Productive ∧ loop.IsShareProfile loopShares ∧
      (∀ R, Tendsto (fun k : ℕ × ℕ =>
        OrderHom.lfp (loop.layerPhiAtShares loop.unitCharge
          (loop.keptShares loopShares fun _ => Set.univ) {_R | k.2 < 0} fun _ => ⊤) R -
        OrderHom.lfp (loop.withTailStop.layerPhiAtShares
          (loop.tailStopCharge loop.unitCharge fun _ => 1)
          (loop.tailStopShares loopShares fun _ => Set.univ) {_R | k.2 < 0}
          fun _ => ((1 : ℝ≥0) : ℝ≥0∞)) R) atTop (𝓝 0)) ∧
      ¬ ∃ x : Unit → ℝ≥0∞, loop.IsSolvedCharge loop.unitCharge loopShares x := by
  classical
  refine ⟨not_productive_loop, isShareProfile_loopShares, fun R => ?_,
    fun ⟨x, hx⟩ => ?_⟩
  swap
  · have h := eq_chargedLfp_of_hasChargeFloor hasChargeFloor_unitCharge
      (fun R => (isShareProfile_loopShares.2 R).le) hx
    exact hx.ne_top () (by rw [h, chargedLfp_loop]; rfl)
  refine tendsto_const_nhds.congr fun k => ?_
  have h : loop.layerPhiAtShares loop.unitCharge (loop.keptShares loopShares fun _ => Set.univ)
      {_R | k.2 < 0} (fun _ => ⊤) = loop.withTailStop.layerPhiAtShares
        (loop.tailStopCharge loop.unitCharge fun _ => 1)
        (loop.tailStopShares loopShares fun _ => Set.univ) {_R | k.2 < 0}
        fun _ => ((1 : ℝ≥0) : ℝ≥0∞) := by
    refine OrderHom.ext _ _ (funext fun x => funext fun S => ?_)
    have hS : S ∉ {_R : Unit | k.2 < 0} := Nat.not_lt_zero _
    have hS' : ∀ u v : Unit → ℝ≥0∞, @Set.piecewise Unit (fun _ => ℝ≥0∞) {_R | k.2 < 0} u v
        (fun j => Classical.propDecidable _) = v := fun u v => funext fun T => by
      simp only [Set.piecewise, hS, ↓reduceIte]
    rw [layerPhiAtShares_apply, layerPhiAtShares_apply, hS', hS', hS', hS',
      withTailStop_chargedPhiAtShares_univ, keptShares_univ_eq]
  rw [h, tsub_self]

end JointBracketHypothesesWitness

end CountableSkeleton

end PricedGrammars
