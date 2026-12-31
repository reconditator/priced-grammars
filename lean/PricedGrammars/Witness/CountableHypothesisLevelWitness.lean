/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Computability.ArithmeticalHierarchy
public import PricedGrammars.Countable.EnumeratedCodedHypothesisRefutation
public import PricedGrammars.Witness.CountableEnumeratedReadOffWitness
public import PricedGrammars.Witness.CountableHaltingFloorChainWitness
public import PricedGrammars.Witness.CountableShareScaleNeverConfirmedWitness
import Mathlib.Data.Nat.Nth
import PricedGrammars.Classical.Computability.EventSequence
import PricedGrammars.Classical.Computability.HaltingLevel
import PricedGrammars.Countable.PassStopHarmonicRay
import PricedGrammars.Witness.CountableEnumeratedStageModulusWitness
import PricedGrammars.Witness.CountableEventChainPresentationWitness
import PricedGrammars.Witness.CountableExactnessHaltingWitness
import PricedGrammars.Witness.CountablePositivityLevelWitness

/-!
# Hypotheses on shares and charges at the first and second level

Share scale at most one, a share profile, a given floor of the charge and a given modulus of the
expected charge fail, on the families below, exactly when a given program halts; each is
`Π⁰₁`-complete. At a rule with infinitely many productions the sum of the shares is a limit: the
shares of an event sequence halve the mass left at every event, so they sum to one exactly when
there are infinitely many events, and "the shares are a share profile" is `Π⁰₂`-complete.

## Main definitions

* `CountableSkeleton.HypothesisLevelWitness.leftShares` — the shares of an event sequence.

## Main results

* `HypothesisLevelWitness.isPiComplete_hypotheses` — share scale at most one, a share profile, and
  the floor `1/2`, on chains.
* `HypothesisLevelWitness.isPiComplete_isExpectedChargeStageModulus` — a modulus of the expected
  charge.
* `HypothesisLevelWitness.shareScale_leftShares_eq_one_iff` — the shares sum to one exactly when
  there are infinitely many events.
* `HypothesisLevelWitness.exists_isPiComplete_isShareProfile` — a share profile, and a code of the
  share scale, on enumerated productions.

## Modeling decisions

* **The mass left** after `k` productions is `2^{-e} (1/2 + 2^{-(k+1)})`, `e` the number of events
  before `k`; the second factor keeps every share positive.

## Scope

* The levels attained; the upper bounds are in `PricedGrammars.Countable.HypothesisLevels`, in
  `PricedGrammars.Countable.CodedHypothesisRefutation` and in
  `PricedGrammars.Countable.EnumeratedCodedHypothesisRefutation`.

## Tags

witness, countable skeleton, share profile, share scale, charge floor, arithmetical hierarchy
-/

@[expose] public section

open Nat.Partrec ArithmeticalHierarchy
open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace HypothesisLevelWitness

open SolvedChargeContinuumWitness ShareScaleNeverConfirmedWitness
open HaltingFloorChainWitness ComputablePresentationWitness
open EventChainWitness (reach_passStop)
open PositivityLevelWitness (reach_passChain_one)
open EnumeratedShareScaleWitness (manyTerminals)

/-- What is left of the mass one after `k` productions, for an event sequence:
`2^{-e}(1/2 + 2^{-(k+1)})`, `e` the number of events before `k`. -/
noncomputable def leftMass (ev : ℕ → Bool) (k : ℕ) : ℝ≥0∞ :=
  2⁻¹ ^ Nat.count (fun t ↦ ev t = true) k * (2⁻¹ + 2⁻¹ ^ (k + 1))

/-- **The shares of an event sequence** on one rule with infinitely many terminal productions: what
the `k`-th production takes off the mass left. -/
noncomputable def leftShares (ev : ℕ → Bool) : ∀ R, manyTerminals.Production R → ℝ≥0∞ :=
  fun _ (k : ℕ) ↦ leftMass ev k - leftMass ev (k + 1)

/-- At the start the whole mass is left. -/
theorem leftMass_zero (ev : ℕ → Bool) : leftMass ev 0 = 1 := by
  simp [leftMass, ENNReal.inv_two_add_inv_two]

/-- The powers of one half decrease. -/
theorem half_pow_le {a b : ℕ} (h : a ≤ b) : (2⁻¹ : ℝ≥0∞) ^ b ≤ 2⁻¹ ^ a :=
  pow_le_pow_right_of_le_one' (ENNReal.inv_le_one.2 one_le_two) h

/-- The powers of one half are finite. -/
theorem half_pow_ne_top (a : ℕ) : (2⁻¹ : ℝ≥0∞) ^ a ≠ ⊤ := ENNReal.pow_ne_top (by simp)

/-- The powers of one half are positive. -/
theorem half_pow_pos (a : ℕ) : 0 < (2⁻¹ : ℝ≥0∞) ^ a := ENNReal.pow_pos (by simp) a

/-- The mass left is finite. -/
theorem leftMass_ne_top (ev : ℕ → Bool) (k : ℕ) : leftMass ev k ≠ ⊤ :=
  ENNReal.mul_ne_top (half_pow_ne_top _) (ENNReal.add_ne_top.2 ⟨by simp, half_pow_ne_top _⟩)

/-- Every production takes some mass. -/
theorem leftMass_succ_lt (ev : ℕ → Bool) (k : ℕ) : leftMass ev (k + 1) < leftMass ev k := by
  have h1 : (2⁻¹ : ℝ≥0∞) + 2⁻¹ ^ (k + 1 + 1) < 2⁻¹ + 2⁻¹ ^ (k + 1) :=
    ENNReal.add_lt_add_left (by simp) (by
      rw [pow_succ _ (k + 1)]
      calc (2⁻¹ : ℝ≥0∞) ^ (k + 1) * 2⁻¹ < 2⁻¹ ^ (k + 1) * 1 :=
            (ENNReal.mul_lt_mul_iff_right (half_pow_pos _).ne' (half_pow_ne_top _)).2
              ENNReal.one_half_lt_one
        _ = _ := mul_one _)
  refine lt_of_le_of_lt (mul_le_mul_left (half_pow_le (Nat.count_monotone _ k.le_succ)) _) ?_
  exact (ENNReal.mul_lt_mul_iff_right (half_pow_pos _).ne' (half_pow_ne_top _)).2 h1

/-- The shares of an event sequence are positive and finite. Here the shares are on one rule with
infinitely many terminal productions. -/
theorem isUnnormalizedShares_leftShares (ev : ℕ → Bool) :
    manyTerminals.IsUnnormalizedShares (leftShares ev) := fun _ k ↦
  ⟨tsub_pos_of_lt (leftMass_succ_lt ev k), ENNReal.sub_ne_top (leftMass_ne_top ev _)⟩

/-- The first shares and the mass left sum to one. -/
theorem sum_leftShares (ev : ℕ → Bool) (N : ℕ) :
    ∑ k ∈ Finset.range N, (leftMass ev k - leftMass ev (k + 1)) + leftMass ev N = 1 := by
  induction N with
  | zero => simp [leftMass_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ, add_assoc, tsub_add_cancel_of_le (leftMass_succ_lt ev N).le, ih]

/-- **The shares of an event sequence sum to one exactly when there are infinitely many events.**
Here the shares are on one rule with infinitely many terminal productions. -/
theorem shareScale_leftShares_eq_one_iff (ev : ℕ → Bool) (R : Unit) :
    manyTerminals.shareScale (leftShares ev) R = 1 ↔ {t | ev t = true}.Infinite := by
  have hs : manyTerminals.shareScale (leftShares ev) R =
      ⨆ N, ∑ k ∈ Finset.range N, (leftMass ev k - leftMass ev (k + 1)) := ENNReal.tsum_eq_iSup_nat
  constructor
  · intro h1
    by_contra hfin
    rw [Set.not_infinite] at hfin
    let J := hfin.toFinset.card
    have hJ : ∀ N, Nat.count (fun t ↦ ev t = true) N ≤ J := fun N ↦ by
      rw [Nat.count_eq_card_filter_range]
      exact Finset.card_le_card fun t ht ↦ by simpa using (Finset.mem_filter.1 ht).2
    have hlow : ∀ N, 2⁻¹ ^ J * 2⁻¹ ≤ leftMass ev N := fun N ↦
      mul_le_mul' (half_pow_le (hJ N)) le_self_add
    have h2 : manyTerminals.shareScale (leftShares ev) R + 2⁻¹ ^ J * 2⁻¹ ≤ 1 := by
      rw [hs, ENNReal.iSup_add]
      exact iSup_le fun N ↦ (add_le_add_right (hlow N) _).trans (sum_leftShares ev N).le
    rw [h1] at h2
    have h3 : (0 : ℝ≥0∞) < 2⁻¹ ^ J * 2⁻¹ := ENNReal.mul_pos (half_pow_pos _).ne' (by simp)
    exact absurd h2 (not_le.2 (ENNReal.lt_add_right (by simp) h3.ne'))
  · intro hinf
    refine le_antisymm ?_ ?_
    · rw [hs]
      exact iSup_le fun N ↦ le_self_add.trans (sum_leftShares ev N).le
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_two_pow_lt (ENNReal.coe_pos.2 hε).ne'
      let N := Nat.nth (fun t ↦ ev t = true) n
      have hN : Nat.count (fun t ↦ ev t = true) N = n := Nat.count_nth_of_infinite hinf n
      have hle : leftMass ev N ≤ ε := by
        refine le_trans ?_ hn.le
        rw [leftMass, hN]
        refine mul_le_of_le_one_right' ?_
        calc (2⁻¹ : ℝ≥0∞) + 2⁻¹ ^ (N + 1) ≤ 2⁻¹ + 2⁻¹ ^ 1 :=
              add_le_add_right (half_pow_le (by omega)) _
          _ = 1 := by rw [pow_one, ENNReal.inv_two_add_inv_two]
      rw [← sum_leftShares ev N, hs]
      exact add_le_add (le_iSup (fun N ↦ ∑ k ∈ Finset.range N,
        (leftMass ev k - leftMass ev (k + 1))) N) hle

/-- The shares are computable, for a computable family of event sequences. -/
theorem isComputableRow_leftShares {ev : Code → ℕ → Bool} (hev : Computable₂ ev) :
    EnumeratedFloorCodeWitness.presentation.IsComputableRow fun c ↦ leftShares (ev c) := by
  have hcount : Computable₂ fun (c : Code) k ↦ Nat.count (fun t ↦ ev c t = true) k := by
    refine (Computable.nat_rec (f := fun x : Code × ℕ ↦ x.2) (g := fun _ ↦ 0)
      (h := fun (x : Code × ℕ) (y : ℕ × ℕ) ↦ bif ev x.1 y.1 then y.2 + 1 else y.2)
      Computable.snd (Computable.const 0)
      (Computable.cond (hev.comp (Computable.fst.comp Computable.fst)
        (Computable.fst.comp Computable.snd))
        (Computable.succ.comp (Computable.snd.comp Computable.snd))
        (Computable.snd.comp Computable.snd)).to₂).of_eq fun x ↦ ?_
    obtain ⟨c, k⟩ := x
    induction k with
    | zero => simp
    | succ k ih =>
      simp only at ih ⊢
      rw [ih, Nat.count_succ]
      cases ev c k <;> simp
  let d : Code → ℕ → FracCode := fun c k ↦ FracCode.mul
    (FracCode.pow (some (1, 1)) (Nat.count (fun t ↦ ev c t = true) k))
    (FracCode.add (FracCode.pow (some (1, 1)) 1) (FracCode.pow (some (1, 1)) (k + 1)))
  have hd : Computable₂ d := (FracCode.primrec₂_mul.to_comp.comp
    (FracCode.primrec₂_pow.to_comp.comp (Computable.const _) hcount)
    (FracCode.primrec₂_add.to_comp.comp (Computable.const _)
      (FracCode.primrec₂_pow.to_comp.comp (Computable.const _)
        (Computable.succ.comp Computable.snd)))).to₂
  have hdv : ∀ c k, ENNReal.ofFracCode (d c k) = leftMass (ev c) k := fun c k ↦ by
    simp only [d, ENNReal.ofFracCode_mul, ENNReal.ofFracCode_add, ENNReal.ofFracCode_pow_half,
      pow_one, leftMass]
  refine ⟨fun c y ↦ FracCode.sub (d c y.2) (d c (y.2 + 1)), ?_, fun c R k ↦ ?_⟩
  · exact (FracCode.primrec₂_sub.to_comp.comp
      (hd.comp Computable.fst (Computable.snd.comp Computable.snd))
      (hd.comp Computable.fst (Computable.succ.comp (Computable.snd.comp Computable.snd)))).to₂
  · change leftMass (ev c) k - leftMass (ev c) (k + 1) =
      ENNReal.ofFracCode (FracCode.sub (d c k) (d c (k + 1)))
    rw [ENNReal.ofFracCode_sub, hdv, hdv]

/-- **Hypotheses at the first level, with the start reaching every rule.** On computably presented
chains, with positive entries: "the share scale is at most one at every rule" and "the shares are a
share profile" for one family of shares, and "`1/2` is a floor of the charge" for one family of
charges, are each `Π⁰₁`-complete. -/
theorem isPiComplete_hypotheses :
    ((∀ n, (passChain 1).Reach 0 n) ∧ (passChain 1).Productive ∧ (∀ n, passStop.Reach 0 n) ∧
      passStop.Productive) ∧
    ((∀ e, (passChain 1).IsUnnormalizedShares (raisedShares e)) ∧
      ShareScaleAboveOneHaltingWitness.presentation.IsComputableRow raisedShares) ∧
    ((∀ e, passStop.IsPositiveCharge (dropCharge 0 e)) ∧
      (passStopComputablePresentation Code).IsComputableRow
        fun e k p ↦ (dropCharge 0 e k p : ℝ≥0∞)) ∧
    IsPiComplete 1 (fun e : Code ↦ ∀ n, (passChain 1).shareScale (raisedShares e) n ≤ 1) ∧
    IsPiComplete 1 (fun e : Code ↦ (passChain 1).IsShareProfile (raisedShares e)) ∧
    IsPiComplete 1 (fun e : Code ↦ passStop.IsChargeFloorCode (dropCharge 0 e) (some (1, 1))) := by
  have hp := isPiComplete_not_eval_dom 0
  refine ⟨⟨reach_passChain_one, productive_passChain, reach_passStop,
    passStop_productive⟩, ⟨isUnnormalizedShares_raisedShares,
    isComputableRow_raisedShares⟩, ⟨fun e ↦ isPositiveCharge_halfPowCharge _,
    isComputableRow_halfPowCharge (ExactnessHaltingWitness.computable₂_halted 0)⟩,
    hp.of_eq fun e ↦ (forall_shareScale_raisedShares_le_one_iff e).symm, hp.of_eq fun e ↦ ?_,
    hp.of_eq fun e ↦ (isChargeFloorCode_dropCharge_iff 0 e).symm⟩
  rw [← forall_shareScale_raisedShares_le_one_iff e]
  refine ⟨fun h ↦ ⟨isUnnormalizedShares_raisedShares e, fun n ↦ ?_⟩, fun h n ↦ (h.2 n).le⟩
  have := h n
  rw [shareScale_raisedShares] at this ⊢
  cases h' : HaltingChainWitness.halted e 0 n
  · rfl
  · rw [h'] at this; norm_num at this

/-- **"This stage function is a modulus of the expected charge" is `Π⁰₁`-complete**, at one rule
with infinitely many terminal productions, for the stage function `k ↦ k`, positive charges and one
strictly positive proper law, with computable entries. -/
theorem isPiComplete_isExpectedChargeStageModulus :
    (∀ c, manyTerminals.IsPositiveCharge (EnumeratedReadOffWitness.charge c)) ∧
    IsPositiveLaw EnumeratedReadOffWitness.law ∧
    (EnumeratedFloorCodeWitness.presentation.IsComputableRow
        fun c R p ↦ (EnumeratedReadOffWitness.charge c R p : ℝ≥0∞)) ∧
    (EnumeratedFloorCodeWitness.presentation.IsComputableRow
        fun _ ↦ EnumeratedReadOffWitness.law.rows) ∧
    IsPiComplete 1 (fun e : Code ↦
      EnumeratedFloorCodeWitness.presentation.IsExpectedChargeStageModulus
        EnumeratedReadOffWitness.charge (fun _ ↦ EnumeratedReadOffWitness.law.rows) e
          fun _ k ↦ k) :=
  ⟨EnumeratedReadOffWitness.isPositiveCharge, EnumeratedReadOffWitness.isPositiveLaw,
    EnumeratedReadOffWitness.isComputableRow_charge, EnumeratedReadOffWitness.isComputableRow_law,
    (isPiComplete_not_eval_dom 0).of_eq fun e ↦
      (EnumeratedStageModulusWitness.isExpectedChargeStageModulus_iff e).symm⟩

/-- **"The shares are a share profile" is `Π⁰₂`-complete on enumerated productions**, and so is "the
constant code `1` gives the share scale from above", at one rule with infinitely many terminal
productions, for positive finite shares with computable entries. -/
theorem exists_isPiComplete_isShareProfile :
    ∃ m : Code → ∀ R, manyTerminals.Production R → ℝ≥0∞,
      (∀ c, manyTerminals.IsUnnormalizedShares (m c)) ∧
      EnumeratedFloorCodeWitness.presentation.IsComputableRow m ∧
      IsPiComplete 2 (fun c ↦ manyTerminals.IsShareProfile (m c)) ∧
      IsPiComplete 2 (fun c ↦ ∀ R, manyTerminals.shareScale (m c) R =
        ⨅ _ : ℕ, ENNReal.ofFracCode (FracCode.ofNat 1)) := by
  obtain ⟨ev, hev, he⟩ := exists_events_infinite_iff_forall_eval_dom
  refine ⟨fun c ↦ leftShares (ev c), fun c ↦ isUnnormalizedShares_leftShares _,
    isComputableRow_leftShares hev, isPiComplete_of_iff_infinite he fun c ↦ ?_,
    isPiComplete_of_iff_infinite he fun c ↦ ?_⟩
  · refine (and_iff_right (isUnnormalizedShares_leftShares _)).trans ?_
    simp only [shareScale_leftShares_eq_one_iff, forall_const]
  · simp only [iInf_const, ENNReal.ofFracCode_ofNat, Nat.cast_one,
      shareScale_leftShares_eq_one_iff, forall_const]

end HypothesisLevelWitness

end CountableSkeleton

end PricedGrammars
