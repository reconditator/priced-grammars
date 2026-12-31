/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableChainWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.FamilyOfALaw
import PricedGrammars.Countable.PricedLawUnderFloor
import PricedGrammars.Countable.SolvedChargeUniqueness
import PricedGrammars.Witness.CountableInexactChainSpineWitness

/-!
# Targets on the inexact chain: the interval form names the profile, the count form the law

On the chain `R_n → a | ⟨R_{n+1}⟩` at the unit charge, the target `T(R_n) = 2 + 2^n` passes the
per-rule interval check `γ_T(a) < T(R_n) < γ_T(⟨R_{n+1}⟩)` (`1 < 2 + 2^n < 3 + 2·2^n`), and its
slice — the share profiles whose solved charge is `T` — is exactly the chain's inexact profile
`sp(a at R_n) = 1/(2(2 + 2^n))`, whose law `(1/2, 1/2)` has expected charge `2`, not `T`. The
count equalities `Σ_p Q(p|R)·γ_T(p) = T(R)` hold for that law `Q = (1/2, 1/2)` at `T`, as they
hold at its expected charge `2`; the exact profile of the law, `(1/4, 3/4)`, has solved charge `2`,
and the profile with solved charge `T` is the read-off of the law at the target, the inexact one.

## Main results

* `CountableSkeleton.InexactChainWitness.target_slice` — the target passes the interval check at
  every rule, its slice is the one profile `shares`, and that profile's solved charge is the
  target while its law's expected charge is `2`.
* `CountableSkeleton.InexactChainWitness.target_count` — the count equalities hold for the law
  `(1/2, 1/2)` at the target; the target minus `2` is harmonic; the exact profile `(1/4, 3/4)` has
  solved charge `2 ≠ T`; and the read-off of the law at the target is `shares`.

## Modeling decisions

* The slice of a target `T` is read as the set of share profiles `m` with `T` a solved charge of
  `m` (`CountableSkeleton.IsSolvedCharge`); under the unit charge's floor a solved charge is the
  least one (`CountableSkeleton.eq_chargedLfp_of_hasChargeFloor`).
* `γ_T(p)` is `CountableSkeleton.prodCharge` at `T`; the read-off of a law at a vector is
  `CountableSkeleton.lawFamily`.

## Scope

A witness at the unit charge and one target. The general interval and count statements are not
restated here.

## Tags

witness, inexact chain, target, slice, count equalities
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace InexactChainWitness

theorem tsum_bool_passStop {f : ∀ n, passStop.Production n → ℝ≥0∞} (n : ℕ) :
    ∑' b : passStop.Production n, f n b = f n false + f n true := by
  rw [tsum_fintype, Fintype.sum_bool, add_comm]

/-- The pricing output at the target `T(R_n) = 2 + 2^n` of any share profile solved there is
`(1/2, 1/2)`. Here, on the pass/stop chain, the charge is the unit charge. -/
theorem pricedLaw_eq_halfLaw_of_isSolvedCharge {m : ∀ n, passStop.Production n → ℝ≥0∞}
    (hm : passStop.IsShareProfile m) (h : passStop.IsSolvedCharge passStop.unitCharge m
      solvedCharge) : h.pricedLaw = halfLaw := by
  have hrow : ∀ n (b : passStop.Production n), h.pricedLaw.rows n b = 2⁻¹ := by
    intro n
    have hsum := h.pricedLaw.tsum_rows n
    have hcount := h.tsum_pricingOutput_mul_prodCharge n
    rw [← h.pricedLaw_rows, hm.2 n, one_mul] at hcount
    rw [tsum_bool_passStop (f := h.pricedLaw.rows)] at hsum
    rw [tsum_bool_passStop (f := fun n b => h.pricedLaw.rows n b *
      passStop.prodCharge passStop.unitCharge solvedCharge b), prodCharge_false,
      prodCharge_solvedCharge_true, mul_one] at hcount
    have ha : h.pricedLaw.rows n false ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (hsum ▸ le_self_add)
    have hb : h.pricedLaw.rows n true ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (hsum ▸ le_add_self)
    have hs := congrArg ENNReal.toReal hsum
    have hc := congrArg ENNReal.toReal hcount
    rw [ENNReal.toReal_add ha hb, ENNReal.toReal_one] at hs
    rw [ENNReal.toReal_add ha (ENNReal.mul_ne_top hb (by finiteness)), ENNReal.toReal_mul,
      toReal_three_add, toReal_solvedCharge] at hc
    have hk : (0 : ℝ) < 2 ^ n := by positivity
    have hbt : (h.pricedLaw.rows n true).toReal = 1 / 2 := by nlinarith
    have hat : (h.pricedLaw.rows n false).toReal = 1 / 2 := by linarith
    intro b
    cases b
    · rw [← ENNReal.ofReal_toReal ha, hat, one_div, ENNReal.ofReal_inv_of_pos two_pos,
        ENNReal.ofReal_ofNat]
    · rw [← ENNReal.ofReal_toReal hb, hbt, one_div, ENNReal.ofReal_inv_of_pos two_pos,
        ENNReal.ofReal_ofNat]
  ext n b
  exact (hrow n b).trans (halfLaw_productionLaw n b).symm

/-- **The slice of the target `2 + 2^n`**: at every rule the target lies strictly between the
production charges at `T` of the two productions,
`γ_T(a) = 1 < T(R_n) < 3 + 2·2^n = γ_T(⟨R_{n+1}⟩)`; a share profile has `T` as a solved charge iff
it is the chain's profile `shares`; `T` is that profile's solved charge; and the expected charge `2`
of its law is not `T`. Here the charge is the unit charge. -/
theorem target_slice :
    (∀ n, passStop.prodCharge passStop.unitCharge solvedCharge (R := n) false < solvedCharge n ∧
      solvedCharge n < passStop.prodCharge passStop.unitCharge solvedCharge (R := n) true) ∧
    (∀ m, passStop.IsShareProfile m →
      (passStop.IsSolvedCharge passStop.unitCharge m solvedCharge ↔ m = shares)) ∧
    passStop.chargedLfp passStop.unitCharge shares = solvedCharge ∧
    passStop.expectedCharge passStop.unitCharge halfLaw.rows 0 ≠ solvedCharge 0 := by
  refine ⟨fun n => ⟨?_, ?_⟩, fun m hm => ⟨fun h => ?_, fun h => h ▸ isSolvedCharge_solvedCharge⟩,
    chargedLfp_eq, ?_⟩
  · rw [prodCharge_false, solvedCharge]
    exact lt_of_lt_of_le (by norm_num) le_self_add
  · rw [prodCharge_solvedCharge_true, solvedCharge]
    have h1 : (2 : ℝ≥0∞) < 3 := by norm_num
    have h2 : (2 : ℝ≥0∞) ^ n < 2 * 2 ^ n := by
      rw [two_mul]
      exact ENNReal.lt_add_right (by finiteness) (pow_ne_zero n two_ne_zero)
    exact ENNReal.add_lt_add h1 h2
  · have hQ := pricedLaw_eq_halfLaw_of_isSolvedCharge hm h
    have h1 := h.lawFamily_pricedLaw isPositiveCharge_unitCharge
    have h2 := isSolvedCharge_solvedCharge.lawFamily_pricedLaw isPositiveCharge_unitCharge
    rw [hQ] at h1
    rw [pricedLaw_eq] at h2
    exact h1.symm.trans h2
  · rw [expectedCharge_halfLaw, solvedCharge]
    norm_num

/-- **The count form names the law**: the count equalities `Σ_p Q(p|R_n)·γ_T(p) = T(R_n)` hold for
the law `(1/2, 1/2)` at the target `T = 2 + 2^n`, and `T − 2 = 2^n` is harmonic for it; the exact
profile `(1/4, 3/4)` of that law has solved charge `2` at every rule, not `T`; the read-off of the
law at the target is the inexact profile `shares`, whose solved charge is `T`. Here the charge is
the unit charge. -/
theorem target_count :
    (∀ n, ∑' b : passStop.Production n,
        halfLaw.rows n b * passStop.prodCharge passStop.unitCharge solvedCharge b =
      solvedCharge n) ∧
    (passStop.meanMatrix halfLaw.rows).IsHarmonic (fun n => 1 * 2 ^ n) ∧
    passStop.IsSolvedCharge passStop.unitCharge
      (passStop.chartInv passStop.unitCharge halfLaw) (fun _ => 2) ∧
    passStop.chargedLfp passStop.unitCharge
      (passStop.chartInv passStop.unitCharge halfLaw) = (fun _ => 2) ∧
    (fun _ => (2 : ℝ≥0∞)) ≠ solvedCharge ∧
    passStop.lawFamily passStop.unitCharge halfLaw solvedCharge = shares := by
  have hcI : passStop.IsSolvedCharge passStop.unitCharge
      (passStop.chartInv passStop.unitCharge halfLaw) (fun _ => 2) := by
    refine (chain_isSolvedCharge_iff _ _ _).2 ⟨fun _ => by norm_num, fun _ => by norm_num,
      fun n => ?_⟩
    rw [chainPricingStep, tsum_bool_passStop (f := fun n b =>
      passStop.chartInv passStop.unitCharge halfLaw n b /
        ((passStop.unitCharge n b : ℝ≥0∞) + (b.toNat : ℝ≥0∞) * 2)),
      (InexactChainSpineWitness.chartInv_halfLaw n).1,
      (InexactChainSpineWitness.chartInv_halfLaw n).2]
    simp only [unitCharge, ENNReal.coe_one, Bool.toNat_false, Bool.toNat_true, Nat.cast_zero,
      Nat.cast_one, zero_mul, add_zero, one_mul, div_one]
    have h : (4 : ℝ≥0∞)⁻¹ + 3 / 4 / (1 + 2) = 2⁻¹ := by
      rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
        ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_div,
        ENNReal.toReal_div]
      norm_num
    rw [h, inv_inv]
  have hscale : ∀ n, passStop.shareScale (passStop.chartInv passStop.unitCharge halfLaw) n ≤ 1 := by
    intro n
    rw [shareScale, tsum_bool_passStop (f := passStop.chartInv passStop.unitCharge halfLaw),
      (InexactChainSpineWitness.chartInv_halfLaw n).1,
      (InexactChainSpineWitness.chartInv_halfLaw n).2]
    refine le_of_eq ?_
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_div]
    norm_num
  have hfam := isSolvedCharge_solvedCharge.lawFamily_pricedLaw isPositiveCharge_unitCharge
  rw [pricedLaw_eq] at hfam
  refine ⟨fun n => ?_, InexactChainSpineWitness.isHarmonic_two_pow_mul 1, hcI,
    (eq_chargedLfp_of_hasChargeFloor hasChargeFloor_unitCharge hscale hcI).symm,
    fun h => ?_, hfam⟩
  · rw [tsum_bool_passStop (f := fun n b =>
      halfLaw.rows n b * passStop.prodCharge passStop.unitCharge solvedCharge b),
      halfLaw_rows, halfLaw_rows, prodCharge_false, prodCharge_solvedCharge_true, ← mul_add,
      show (1 : ℝ≥0∞) + (3 + 2 * 2 ^ n) = 2 * (2 + 2 ^ n) by ring, ← mul_assoc,
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    rfl
  · have h0 := congrFun h 0
    simp only [solvedCharge, pow_zero] at h0
    norm_num at h0

end InexactChainWitness

end CountableSkeleton

end PricedGrammars
