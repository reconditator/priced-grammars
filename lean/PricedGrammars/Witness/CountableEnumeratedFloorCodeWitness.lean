/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableEnumeratedShareScaleWitness
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Computability.Halting
import PricedGrammars.Classical.Analysis.ENNRealSeries
import PricedGrammars.Countable.EnumeratedComputablePricing
import PricedGrammars.Witness.CountableExactnessHaltingWitness

/-!
# Witness: on an enumerated presentation the lower half needs the floor as a code

One rule with infinitely many terminal productions, `R → a_0 | a_1 | a_2 | …`, presented by
enumeration over the codes `c` of partial recursive functions. The shares are `m_k = 2^{-(k+1)}`,
a share profile, so the share scale is the constant one and is known from above. The charge at
`c` is `2^{-(k+2)}` on `a_k` at the first step `k` by which `c` has halted on input `0`, and `1`
on every other production. Every member has a charge floor, but its value depends on the halting
time: the solved charge is `1` where the code never halts and at most `1/2` where it halts, so it
is not lower semicomputable uniformly in the code. Every hypothesis of
`EnumeratedPresentation.isComputable_chargedLfp_of_isShareProfile` holds except the floor given
as a computable code, and no such code exists.

## Main definitions

All in the witness namespace `PricedGrammars.CountableSkeleton.EnumeratedFloorCodeWitness`.

* `firstHalt` — the first step by which a code has halted on input `0`.
* `charge`, `shares` — the charge and the shares on `R → a_0 | a_1 | …`.
* `presentation` — the enumerated presentation over the codes.

## Main results

* `floorCode_chargedLfp_not_isLowerSemicomputable` — the charge and the shares are computable rows;
  the shares are a share profile and the share scale is upper semicomputable; every member has a
  charge floor (`2^{-(t+2)}` for a halting step `t`, and every charge is `1` at a code that never
  halts); the solved charge is `1` where the code never halts and at most `1/2` where it halts; it
  is not lower semicomputable uniformly in the code and the rule; and no computable, positive,
  finite fraction code is at most every charge at every code.
* `not_exists_floorCode` — the last clause, read off from
  `EnumeratedPresentation.isLowerSemicomputable_chargedLfp`.

## Modeling decisions

* **A family over the codes.** Uniformity is in the code: the reduction is to the complement of
  the halting problem on input `0`, which is not recursively enumerable.
* **One small charge.** Only the production at the first halting step carries the small charge
  `2^{-(k+2)}`, so its term `m_k/γ_k = 2` alone lifts the series of shares over charges to at
  least `2`; the floor of each member is positive but not bounded below uniformly.

## Scope

This module is a witness: one hand-built rule with infinitely many productions; nothing here is a
result about every admissible grammar. It shows that on an enumerated presentation a charge floor
in every member, with the share scale known from above, does not make the solved charge lower
semicomputable uniformly in the parameter; the floor must be given as a computable code.

## Tags

witness, countable skeleton, enumerated presentation, infinitely many productions, charge floor,
halting problem, lower semicomputable, solved charge
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace EnumeratedFloorCodeWitness

open Nat.Partrec

open HaltingChainWitness (halted)

open EnumeratedShareScaleWitness (manyTerminals)

/-- **The first halting step**: the code `c` has halted on input `0` by step `k` and not by step
`k − 1` (at `k = 0`: it has halted by step `0`). -/
def firstHalt (c : Code) (k : ℕ) : Bool :=
  bif decide (k = 0) then halted c 0 0 else halted c 0 k && !halted c 0 (k - 1)

theorem computable₂_firstHalt : Computable₂ firstHalt := by
  have hh := ExactnessHaltingWitness.computable₂_halted 0
  refine (Computable.cond (Primrec.eq.decide.to_comp.comp Computable.snd (Computable.const 0))
    (hh.comp Computable.fst (Computable.const 0))
    (Primrec.and.to_comp.comp (hh.comp Computable.fst Computable.snd)
      (Primrec.not.to_comp.comp (hh.comp Computable.fst
        (Primrec.nat_sub.to_comp.comp Computable.snd (Computable.const 1)))))).to₂

/-- **The charge** on `R → a_0 | a_1 | …` at the code `c`: `2^{-(k+2)}` on `a_k` at the first
halting step `k` of `c` on input `0`, and `1` elsewhere. -/
def charge (c : Code) : ∀ R, manyTerminals.Production R → ℝ≥0 := fun _ k ↦
  if firstHalt c k then (2⁻¹ : ℝ≥0) ^ (k + 2) else 1

/-- **The shares** `m_k = 2^{-(k+1)}` on `R → a_0 | a_1 | …`, the same at every code. -/
def shares : ∀ R, manyTerminals.Production R → ℝ≥0∞ := fun _ k ↦ 2⁻¹ ^ (k + 1)

/-- The enumerated presentation of `R → a_0 | a_1 | …` over the codes: every number names a
production with no references. -/
def presentation : EnumeratedPresentation fun _ : Code ↦ manyTerminals where
  enum _ _ := some []
  computable_enum := (Computable.const _).to₂
  prodEquiv _ _ := (Equiv.subtypeUnivEquiv fun _ ↦ rfl).symm
  mult_eq _ _ _ := by simp

theorem coe_charge (c : Code) (R : Unit) (k : ℕ) :
    (charge c R k : ℝ≥0∞) = if firstHalt c k then 2⁻¹ ^ (k + 2) else 1 := by
  unfold charge
  split_ifs
  · simp [ENNReal.inv_pow]
  · simp

theorem isComputableRow_charge :
    presentation.IsComputableRow fun c R p ↦ (charge c R p : ℝ≥0∞) := by
  refine ⟨fun c Rk ↦ bif firstHalt c Rk.2 then FracCode.pow (some (1, 1)) (Rk.2 + 2)
    else FracCode.ofNat 1, ?_, fun c R k ↦ ?_⟩
  · exact (Computable.cond (computable₂_firstHalt.comp Computable.fst
      (Computable.snd.comp Computable.snd))
      (FracCode.primrec₂_pow.to_comp.comp (Computable.const _)
        (Computable.succ.comp (Computable.succ.comp (Computable.snd.comp Computable.snd))))
      (Computable.const _)).to₂
  · change (charge c R k : ℝ≥0∞) = ENNReal.ofFracCode (bif firstHalt c k then
      FracCode.pow (some (1, 1)) (k + 2) else FracCode.ofNat 1)
    rw [coe_charge]
    cases firstHalt c k
    · simp [ENNReal.ofFracCode_ofNat]
    · rw [cond_true, ENNReal.ofFracCode_pow_half, if_pos rfl]

theorem isComputableRow_shares : presentation.IsComputableRow fun _ ↦ shares := by
  refine ⟨fun _ Rk ↦ FracCode.pow (some (1, 1)) (Rk.2 + 1), ?_, fun c R k ↦ ?_⟩
  · exact (FracCode.primrec₂_pow.to_comp.comp (Computable.const _)
      (Computable.succ.comp (Computable.snd.comp Computable.snd))).to₂
  · change shares R k = ENNReal.ofFracCode (FracCode.pow (some (1, 1)) (k + 1))
    rw [ENNReal.ofFracCode_pow_half]
    rfl

theorem tsum_shares (R : Unit) : ∑' k : ℕ, shares R k = 1 :=
  ENNReal.tsum_inv_two_pow_add_one

theorem isShareProfile : manyTerminals.IsShareProfile shares :=
  ⟨fun _ k ↦ ⟨ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) _, by simp [shares]⟩,
    fun R ↦ tsum_shares R⟩

/-- On `R → a_0 | a_1 | …`, at the charge of a code and the shares `2^{-(k+1)}`, the solved charge
is the reciprocal of the series of the shares over the charges. -/
theorem chargedLfp_eq (c : Code) (R : Unit) :
    manyTerminals.chargedLfp (charge c) shares R =
      (∑' k : ℕ, shares R k / charge c R k)⁻¹ := by
  conv_lhs => rw [← chargedPhiAtShares_chargedLfp (charge c) shares]
  rw [chargedPhiAtShares_apply]
  simp [prodCharge]

theorem firstHalt_eq_false {c : Code} (hc : ¬ (c.eval 0).Dom) (k : ℕ) :
    firstHalt c k = false := by
  have hk : ∀ j, halted c 0 j = false := fun j ↦ by
    by_contra h
    exact hc ((HaltingChainWitness.exists_halted_iff c 0).1 ⟨j, by simpa using h⟩)
  unfold firstHalt
  cases k <;> simp [hk]

theorem chargedLfp_eq_one {c : Code} (hc : ¬ (c.eval 0).Dom) (R : Unit) :
    manyTerminals.chargedLfp (charge c) shares R = 1 := by
  rw [chargedLfp_eq]
  simp [charge, firstHalt_eq_false hc, tsum_shares]

theorem exists_firstHalt {c : Code} (hc : (c.eval 0).Dom) : ∃ k, firstHalt c k = true := by
  classical
  have hex : ∃ k, halted c 0 k = true := (HaltingChainWitness.exists_halted_iff c 0).2 hc
  refine ⟨Nat.find hex, ?_⟩
  have h1 := Nat.find_spec hex
  unfold firstHalt
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0] at h1
    simp only [h0, decide_true, cond_true]
    exact h1
  · have h2 : halted c 0 (Nat.find hex - 1) = false := by
      have := Nat.find_min hex (Nat.sub_lt hpos one_pos)
      simpa using this
    simp [hpos.ne', h1, h2]

theorem chargedLfp_le_half {c : Code} (hc : (c.eval 0).Dom) (R : Unit) :
    manyTerminals.chargedLfp (charge c) shares R ≤ 2⁻¹ := by
  obtain ⟨t, ht⟩ := exists_firstHalt hc
  rw [chargedLfp_eq, ENNReal.inv_le_iff_inv_le, inv_inv]
  refine le_trans ?_ (ENNReal.le_tsum t)
  rw [coe_charge, ht, if_pos rfl]
  have hx : (2⁻¹ : ℝ≥0∞) ^ (t + 1) ≠ 0 := pow_ne_zero _ (by simp)
  have hx' : (2⁻¹ : ℝ≥0∞) ^ (t + 1) ≠ ⊤ := ENNReal.pow_ne_top (by simp)
  change (2 : ℝ≥0∞) ≤ 2⁻¹ ^ (t + 1) / 2⁻¹ ^ (t + 1 + 1)
  rw [pow_succ _ (t + 1), ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl hx) (Or.inl hx'),
    inv_inv, mul_comm _ (2 : ℝ≥0∞), mul_assoc, ENNReal.inv_mul_cancel hx hx', mul_one]

theorem le_of_firstHalt {c : Code} {t k : ℕ} (ht : halted c 0 t = true)
    (hk : firstHalt c k = true) : k ≤ t := by
  by_contra h
  rw [not_le] at h
  have hk0 : k ≠ 0 := by omega
  have hmono := HaltingChainWitness.halted_mono (show t ≤ k - 1 by omega) ht
  unfold firstHalt at hk
  simp [hk0, hmono] at hk

/-- **The floor at a halting code**: if `c` has halted on input `0` by step `t`, every charge is
at least `2^{-(t+2)}`. -/
theorem pow_le_charge {c : Code} {t : ℕ} (ht : halted c 0 t = true) (R : Unit) (k : ℕ) :
    (2⁻¹ : ℝ≥0) ^ (t + 2) ≤ charge c R k := by
  unfold charge
  split_ifs with hk
  · exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ one_le_two)
      (by have := le_of_firstHalt ht hk; omega)
  · exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ one_le_two)

/-- **The floor at a code that never halts**: every charge is `1`. -/
theorem charge_eq_one {c : Code} (hc : ¬ (c.eval 0).Dom) (R : Unit) (k : ℕ) :
    charge c R k = 1 := by
  simp [charge, firstHalt_eq_false hc]

theorem hasChargeFloor (c : Code) : manyTerminals.HasChargeFloor (charge c) := by
  by_cases hc : (c.eval 0).Dom
  · obtain ⟨t, ht⟩ := (HaltingChainWitness.exists_halted_iff c 0).2 hc
    exact ⟨(2⁻¹ : ℝ≥0) ^ (t + 2), by positivity, pow_le_charge ht⟩
  · exact ⟨1, one_pos, fun R k ↦ (charge_eq_one hc R k).ge⟩

theorem isUpperSemicomputable_shareScale :
    ENNReal.IsUpperSemicomputable fun q : Code × Unit ↦ manyTerminals.shareScale shares q.2 := by
  have hone : (fun q : Code × Unit ↦ manyTerminals.shareScale shares q.2) =
      fun _ ↦ ENNReal.ofFracCode (FracCode.ofNat 1) := by
    funext q
    rw [isShareProfile.2 q.2, ENNReal.ofFracCode_ofNat, Nat.cast_one]
  rw [hone]
  exact (ENNReal.isComputable_ofFracCode (Computable.const _)).2

theorem not_isLowerSemicomputable_chargedLfp :
    ¬ ENNReal.IsLowerSemicomputable fun q : Code × Unit ↦
      manyTerminals.chargedLfp (charge q.1) shares q.2 := by
  intro h
  have h0 : ENNReal.IsLowerSemicomputable fun c : Code ↦
      manyTerminals.chargedLfp (charge c) shares () :=
    h.comp (f := fun c : Code ↦ (c, ())) (Computable.id.pair (Computable.const ()))
  rw [ENNReal.isLowerSemicomputable_iff_rePred] at h0
  have h1 : REPred fun c : Code ↦
      ENNReal.ofFracCode (some (1, 1)) < manyTerminals.chargedLfp (charge c) shares () :=
    Partrec.comp h0 (g := fun c : Code ↦ (c, ((1, 1) : ℕ × ℕ)))
      (Computable.id.pair (Computable.const _))
  have h2 : ENNReal.ofFracCode (some (1, 1)) = 2⁻¹ := by
    rw [ENNReal.ofFracCode_some]
    simp [one_add_one_eq_two]
  refine ComputablePred.halting_problem_not_re 0 (h1.of_eq fun c ↦ ?_)
  rw [h2]
  by_cases hc : (c.eval 0).Dom
  · exact ⟨fun hlt ↦ absurd (chargedLfp_le_half hc ()) (not_le.2 hlt), fun h' ↦ absurd hc h'⟩
  · simp only [hc, not_false_eq_true, iff_true, chargedLfp_eq_one hc]
    exact ENNReal.inv_lt_one.2 ENNReal.one_lt_two

/-- **No computable floor code** on `R → a_0 | a_1 | …`: no fraction code computable in the code,
positive and finite, is at most every charge at every code; otherwise the solved charge would be
lower semicomputable (`EnumeratedPresentation.isLowerSemicomputable_chargedLfp`). -/
theorem not_exists_floorCode :
    ¬ ∃ cf : Code → FracCode, Computable cf ∧ (∀ c, ENNReal.ofFracCode (cf c) ≠ 0) ∧
      (∀ c, ENNReal.ofFracCode (cf c) ≠ ⊤) ∧
      ∀ c R p, ENNReal.ofFracCode (cf c) ≤ charge c R p := by
  rintro ⟨cf, hcf, hc0, hct, hc⟩
  have hms : ∀ (c : Code) R, manyTerminals.shareScale shares R ≠ ⊤ := fun _ R ↦ by
    rw [isShareProfile.2 R]
    exact ENNReal.one_ne_top
  exact not_isLowerSemicomputable_chargedLfp
    (EnumeratedPresentation.isLowerSemicomputable_chargedLfp (G := fun _ : Code ↦ manyTerminals)
      presentation (γ := charge) (m := fun _ ↦ shares) isComputableRow_charge
      isComputableRow_shares hcf hc0 hct hc hms isUpperSemicomputable_shareScale)

/-- **The floor as a code is needed for the lower half**: on `R → a_0 | a_1 | …`, presented by
enumeration over the codes of partial recursive functions, the charge and the shares are computable
rows; the shares `2^{-(k+1)}` are a share profile, so the share scale is upper semicomputable; every
member has a charge floor, `2^{-(t+2)}` when the code has halted on input `0` by step `t` and `1`
when it never halts (every charge is then `1`); the solved charge is `1` where the code never halts
and at most `1/2` where it halts; the solved charge is not lower semicomputable, uniformly in the
code and the rule; and no computable, positive, finite fraction code is at most every charge at
every code. -/
theorem floorCode_chargedLfp_not_isLowerSemicomputable :
    presentation.IsComputableRow (fun c R p ↦ (charge c R p : ℝ≥0∞)) ∧
      presentation.IsComputableRow (fun _ ↦ shares) ∧
      (∀ _ : Code, manyTerminals.IsShareProfile shares) ∧
      ENNReal.IsUpperSemicomputable (fun q : Code × Unit ↦ manyTerminals.shareScale shares q.2) ∧
      (∀ c, manyTerminals.HasChargeFloor (charge c)) ∧
      (∀ c t, halted c 0 t = true → ∀ R k, (2⁻¹ : ℝ≥0) ^ (t + 2) ≤ charge c R k) ∧
      (∀ c, ¬ (c.eval 0).Dom → ∀ R k, charge c R k = 1) ∧
      (∀ c, ¬ (c.eval 0).Dom → ∀ R, manyTerminals.chargedLfp (charge c) shares R = 1) ∧
      (∀ c, (c.eval 0).Dom → ∀ R, manyTerminals.chargedLfp (charge c) shares R ≤ 2⁻¹) ∧
      ¬ ENNReal.IsLowerSemicomputable (fun q : Code × Unit ↦
        manyTerminals.chargedLfp (charge q.1) shares q.2) ∧
      ¬ ∃ cf : Code → FracCode, Computable cf ∧ (∀ c, ENNReal.ofFracCode (cf c) ≠ 0) ∧
        (∀ c, ENNReal.ofFracCode (cf c) ≠ ⊤) ∧
        ∀ c R p, ENNReal.ofFracCode (cf c) ≤ charge c R p :=
  ⟨isComputableRow_charge, isComputableRow_shares, fun _ ↦ isShareProfile,
    isUpperSemicomputable_shareScale, hasChargeFloor, fun _ _ ht ↦ pow_le_charge ht,
    fun _ hc ↦ charge_eq_one hc, fun _ hc ↦ chargedLfp_eq_one hc,
    fun _ hc ↦ chargedLfp_le_half hc, not_isLowerSemicomputable_chargedLfp,
    not_exists_floorCode⟩

end EnumeratedFloorCodeWitness

end CountableSkeleton

end PricedGrammars
