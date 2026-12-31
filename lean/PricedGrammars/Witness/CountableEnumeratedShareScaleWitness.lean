/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.EnumeratedPresentation
public import PricedGrammars.Witness.CountableNonComputableDataWitness
import PricedGrammars.Countable.ComputablePricing
import PricedGrammars.Countable.PricingMap

/-!
# Witness: on an enumerated presentation the solved charge need not be lower semicomputable

One rule with infinitely many terminal productions, `R → a_0 | a_1 | a_2 | …`, presented by
enumeration, at the unit charge (a charge floor). The share of `a_k` is
`m_k = (a_{k+1} − a_k) + 2^{-(k+2)}`, where `a_s` are the iterates from zero, at `R_0`, of the
pass/stop chain whose solved charge `haltValue` is not a computable real
(`ComputablePresentationWitness.haltValue`). The shares are positive rationals named by computable
fraction codes, and they sum to `haltValue + 1/2 ≤ 1`, a share scale that is lower semicomputable
and not upper semicomputable. The solved charge is `1/(haltValue + 1/2)`: upper semicomputable
(`EnumeratedPresentation.isUpperSemicomputable_chargedLfp`) and not lower semicomputable. So on an
enumerated presentation under a charge floor at share scale at most one, the solved charge is not
computable in general without an upper approximation of the share scale.

## Main definitions

All in the witness namespace `PricedGrammars.CountableSkeleton.EnumeratedShareScaleWitness`.

* `manyTerminals`, `manyTerminalsPresentation` — the rule `R → a_0 | a_1 | …` and its enumerated
  presentation.
* `haltIter`, `haltShares`, `shares` — the iterates `a_s` and the shares `m_k`.

## Main results

* `manyTerminals_chargedLfp_not_isLowerSemicomputable` — the charge and the shares are
  computable rows, the shares are unnormalised with share scale at most one, the unit charge has a
  floor; the share scale is lower semicomputable and not upper semicomputable; the solved charge
  is upper semicomputable and not lower semicomputable.
* `chargedLfp_eq` — the solved charge is `(haltValue + 1/2)⁻¹`; `shareScale_eq` — the share scale
  is `haltValue + 1/2`.
* `exists_floorCode_unitCharge` — the floor of the unit charge is given as a fraction code.

## Modeling decisions

* **One number as a family over `Unit`**, as in the module of `haltValue`: "not lower
  semicomputable" is stated of the family over the pairs of the one parameter and the one rule.
* **Shares from the iterates.** The increments of the iterates from zero telescope to
  `haltValue`; the added `2^{-(k+2)}` makes every share positive and adds `1/2`.

## Scope

This module is a witness: one hand-built rule with infinitely many productions; nothing here is a
result about every admissible grammar. It shows that the lower half of computability on an
enumerated presentation needs more than a charge floor and share scale at most one; it does not
state that an upper approximation of the share scale suffices.

## Tags

witness, countable skeleton, enumerated presentation, infinitely many productions, share scale,
lower semicomputable, solved charge
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace EnumeratedShareScaleWitness

open ComputablePresentationWitness


/-- **One rule with infinitely many terminal productions**: `R → a_0 | a_1 | a_2 | …`. -/
abbrev manyTerminals : CountableSkeleton Unit where
  Production _ := ℕ
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult _ _ := 0

/-- The enumerated presentation of `R → a_0 | a_1 | …`: every number names a production with no
references. -/
def manyTerminalsPresentation : EnumeratedPresentation fun _ : Unit ↦ manyTerminals where
  enum _ _ := some []
  computable_enum := (Computable.const _).to₂
  prodEquiv _ _ := (Equiv.subtypeUnivEquiv fun _ ↦ rfl).symm
  mult_eq _ _ _ := by simp

/-- The iterates from zero, at `R_0`, of the pass/stop chain whose solved charge at `R_0` is
`haltValue`. -/
def haltIter (s : ℕ) : ℝ≥0∞ :=
  (passStop.chargedPhiAtShares (enumCharge haltEnum) enumShares)^[s] 0 0

/-- **The shares** `m_k = (a_{k+1} − a_k) + 2^{-(k+2)}` of `a_k`, with `a_s = haltIter s`. -/
def haltShares (k : ℕ) : ℝ≥0∞ := (haltIter (k + 1) - haltIter k) + 2⁻¹ ^ (k + 2)

theorem monotone_haltIter : Monotone haltIter := fun _ _ h ↦
  (passStop.chargedPhiAtShares (enumCharge haltEnum)
    enumShares).monotone.monotone_iterate_of_le_map zero_le h 0

theorem haltIter_zero : haltIter 0 = 0 := rfl

theorem iSup_haltIter : ⨆ s, haltIter s = haltValue := by
  rw [haltValue, chargedLfp_eq_iSup_iterate (hasPositiveRuleFloor_enum haltEnum), iSup_apply]
  rfl

theorem haltIter_le_half (s : ℕ) : haltIter s ≤ 2⁻¹ := by
  rw [haltIter, iterate_enum]
  calc ENNReal.ofReal (enumIter haltEnum s 0) ≤ ENNReal.ofReal (1 / 2) :=
        ENNReal.ofReal_le_ofReal (enumIter_le_half injective_haltEnum s 0)
    _ = 2⁻¹ := by rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

theorem haltValue_le_half : haltValue ≤ 2⁻¹ :=
  iSup_haltIter ▸ iSup_le haltIter_le_half

theorem tsum_haltShares : ∑' k, haltShares k = haltValue + 2⁻¹ := by
  rw [show (fun k ↦ haltShares k) = fun k ↦ (haltIter (k + 1) - haltIter k) + 2⁻¹ ^ (k + 2)
    from rfl, ENNReal.tsum_add]
  congr 1
  · rw [ENNReal.tsum_eq_iSup_nat, ← iSup_haltIter]
    refine iSup_congr fun n ↦ ?_
    induction n with
    | zero => simp [haltIter_zero]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, add_tsub_cancel_of_le (monotone_haltIter n.le_succ)]
  · simp_rw [pow_add, ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two,
      inv_inv]
    rw [pow_two, ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

/-- The shares `m_k` on `R → a_0 | a_1 | …`. -/
def shares : ∀ R, manyTerminals.Production R → ℝ≥0∞ := fun _ k ↦ haltShares k

theorem haltIter_ne_top (s : ℕ) : haltIter s ≠ ⊤ :=
  ne_top_of_le_ne_top (by simp) (haltIter_le_half s)

theorem isUnnormalizedShares : manyTerminals.IsUnnormalizedShares shares := fun _ k ↦
  ⟨(ENNReal.pow_pos (by simp) _ : (0 : ℝ≥0∞) < 2⁻¹ ^ (k + 2)).trans_le le_add_self,
    ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top (haltIter_ne_top _) tsub_le_self, by simp⟩⟩

/-- **The share scale of the shares `m_k = haltShares k` on `R → a_0 | a_1 | …` is
`haltValue + 1/2`.** -/
theorem shareScale_eq (R : Unit) : manyTerminals.shareScale shares R = haltValue + 2⁻¹ :=
  tsum_haltShares

theorem shareScale_le_one (R : Unit) : manyTerminals.shareScale shares R ≤ 1 := by
  rw [shareScale_eq]
  calc haltValue + 2⁻¹ ≤ 2⁻¹ + 2⁻¹ := by gcongr; exact haltValue_le_half
    _ = 1 := ENNReal.inv_two_add_inv_two

/-- **The solved charge is the inverse of the share scale**: `Γ̄ = 1/(haltValue + 1/2)` at the unit
charge. Here `a_k` has the share `m_k = haltShares k` on `R → a_0 | a_1 | …`. -/
theorem chargedLfp_eq (R : Unit) :
    manyTerminals.chargedLfp manyTerminals.unitCharge shares R = (haltValue + 2⁻¹)⁻¹ := by
  have hΦ : ∀ x, manyTerminals.chargedPhiAtShares manyTerminals.unitCharge shares x =
      fun _ ↦ (haltValue + 2⁻¹)⁻¹ := fun x ↦ by
    funext R
    rw [chargedPhiAtShares_apply, ← tsum_haltShares]
    congr 1
    refine tsum_congr fun k ↦ ?_
    simp [prodCharge, unitCharge, shares]
  have h : manyTerminals.chargedLfp manyTerminals.unitCharge shares =
      fun _ ↦ (haltValue + 2⁻¹)⁻¹ := by
    rw [chargedLfp]
    refine le_antisymm (OrderHom.lfp_le _ (hΦ _).le) (OrderHom.le_lfp _ fun b hb ↦ ?_)
    exact (hΦ b).symm.le.trans hb
  rw [h]

/-- The charge `1` is a computable row of the presentation. -/
theorem isComputableRow_unitCharge :
    manyTerminalsPresentation.IsComputableRow
      fun _ R p ↦ (manyTerminals.unitCharge R p : ℝ≥0∞) :=
  ⟨fun _ _ ↦ FracCode.ofNat 1, (Computable.const _).to₂, fun _ _ _ ↦ by simp [unitCharge]⟩

/-- The shares are a computable row of the presentation. Here `a_k` has the share
`m_k = haltShares k` on `R → a_0 | a_1 | …`. -/
theorem isComputableRow_shares : manyTerminalsPresentation.IsComputableRow fun _ ↦ shares := by
  obtain ⟨l, hl, hval⟩ := (passStopComputablePresentation Unit).exists_computable_iterate_zero
    (isComputableRow_enumCharge primrec_haltEnum.to_comp) isComputableRow_enumShares
  refine ⟨fun _ Rk ↦ FracCode.add (FracCode.sub (l () (Rk.2 + 1, 0)) (l () (Rk.2, 0)))
    (FracCode.pow (some (1, 1)) (Rk.2 + 2)), ?_, fun _ _ k ↦ ?_⟩
  · have h2 : Computable fun x : Unit × Unit × ℕ ↦ x.2.2 := Computable.snd.comp Computable.snd
    exact (FracCode.primrec₂_add.to_comp.comp
      (FracCode.primrec₂_sub.to_comp.comp
        (hl.comp (Computable.const ()) ((Computable.succ.comp h2).pair (Computable.const 0)))
        (hl.comp (Computable.const ()) (h2.pair (Computable.const 0))))
      (FracCode.primrec₂_pow.to_comp.comp (Computable.const _)
        (Primrec.nat_add.to_comp.comp h2 (Computable.const 2)))).to₂
  · change haltShares k = ENNReal.ofFracCode (FracCode.add (FracCode.sub (l () (k + 1, 0))
      (l () (k, 0))) (FracCode.pow (some (1, 1)) (k + 2)))
    rw [ENNReal.ofFracCode_add, ENNReal.ofFracCode_sub, ENNReal.ofFracCode_pow_half, hval, hval]
    rfl

/-- **The share scale is lower semicomputable** (a constant family). Here `a_k` has the share
`m_k = haltShares k` on `R → a_0 | a_1 | …`. -/
theorem isLowerSemicomputable_shareScale :
    ENNReal.IsLowerSemicomputable fun _ : Unit ↦ manyTerminals.shareScale shares () := by
  simp_rw [shareScale_eq]
  have h2 : ENNReal.ofFracCode (some (1, 1)) = 2⁻¹ := by
    rw [ENNReal.ofFracCode_some]
    norm_num
  exact (isLowerSemicomputable_chargedLfp_enum primrec_haltEnum.to_comp).add
    (h2 ▸ (ENNReal.isComputable_ofFracCode (ι := Unit)
    (Computable.const (some (1, 1)))).1)

/-- **The share scale is not upper semicomputable.** Here `a_k` has the share `m_k = haltShares k`
on `R → a_0 | a_1 | …`. -/
theorem not_isUpperSemicomputable_shareScale :
    ¬ ENNReal.IsUpperSemicomputable fun _ : Unit ↦ manyTerminals.shareScale shares () := by
  intro h
  simp_rw [shareScale_eq] at h
  have h2 : ENNReal.ofFracCode (some (1, 1)) = 2⁻¹ := by
    rw [ENNReal.ofFracCode_some]
    norm_num
  have hsub := h.sub (h2 ▸ (ENNReal.isComputable_ofFracCode (ι := Unit)
    (Computable.const (some (1, 1)))).1)
    fun _ ↦ Or.inr (by simp)
  simp_rw [ENNReal.add_sub_cancel_right (by simp : (2⁻¹ : ℝ≥0∞) ≠ ⊤)] at hsub
  exact not_isComputable_haltValue
    ⟨isLowerSemicomputable_chargedLfp_enum primrec_haltEnum.to_comp, hsub⟩

/-- The solved charge at the unit charge is upper semicomputable (the enumerated presentation's
upper half). Here `a_k` has the share `m_k = haltShares k` on `R → a_0 | a_1 | …`. -/
theorem isUpperSemicomputable_chargedLfp :
    ENNReal.IsUpperSemicomputable (fun q : Unit × Unit ↦
      manyTerminals.chargedLfp manyTerminals.unitCharge shares q.2) := by
  have := manyTerminalsPresentation.isUpperSemicomputable_chargedLfp
    (γ := fun _ ↦ manyTerminals.unitCharge) (m := fun _ ↦ shares) isComputableRow_unitCharge
    isComputableRow_shares (fun _ ↦ isUnnormalizedShares) (fun _ ↦ hasChargeFloor_unitCharge)
    (fun _ R ↦ shareScale_le_one R)
  exact this

/-- **With the share scale only lower semicomputable, the solved charge is only upper
semicomputable**: on `R → a_0 | a_1 | …` presented by enumeration, at the unit charge (a charge
floor) and the shares `m_k = haltShares k`, both computable rows, unnormalised with share scale at
most one, the share scale is lower semicomputable and not upper semicomputable, and the solved
charge is upper semicomputable and not lower semicomputable. -/
theorem manyTerminals_chargedLfp_not_isLowerSemicomputable :
    manyTerminalsPresentation.IsComputableRow
        (fun _ R p ↦ (manyTerminals.unitCharge R p : ℝ≥0∞)) ∧
      manyTerminalsPresentation.IsComputableRow (fun _ ↦ shares) ∧
      manyTerminals.IsUnnormalizedShares shares ∧
      manyTerminals.HasChargeFloor manyTerminals.unitCharge ∧
      (∀ R, manyTerminals.shareScale shares R ≤ 1) ∧
      ENNReal.IsLowerSemicomputable (fun _ : Unit ↦ manyTerminals.shareScale shares ()) ∧
      ¬ ENNReal.IsUpperSemicomputable (fun _ : Unit ↦ manyTerminals.shareScale shares ()) ∧
      ENNReal.IsUpperSemicomputable (fun q : Unit × Unit ↦
        manyTerminals.chargedLfp manyTerminals.unitCharge shares q.2) ∧
      ¬ ENNReal.IsLowerSemicomputable (fun q : Unit × Unit ↦
        manyTerminals.chargedLfp manyTerminals.unitCharge shares q.2) := by
  refine ⟨isComputableRow_unitCharge, isComputableRow_shares, isUnnormalizedShares,
    hasChargeFloor_unitCharge, shareScale_le_one, isLowerSemicomputable_shareScale,
    not_isUpperSemicomputable_shareScale,
    isUpperSemicomputable_chargedLfp, fun h ↦ ?_⟩
  have h0 : ENNReal.IsLowerSemicomputable fun _ : Unit ↦
      manyTerminals.chargedLfp manyTerminals.unitCharge shares () := by
    have := h.comp (f := fun _ : Unit ↦ ((), ())) (Computable.const _)
    exact this
  simp_rw [chargedLfp_eq] at h0
  have h1 := h0.inv
  simp only [inv_inv] at h1
  refine not_isUpperSemicomputable_shareScale ?_
  simp_rw [shareScale_eq]
  exact h1

/-- **The unit charge has its floor as a fraction code**: the code of `1` is computable, positive
and finite, and is at most every charge of the rule. -/
theorem exists_floorCode_unitCharge :
    ∃ cf : Unit → FracCode, Computable cf ∧ (∀ a, ENNReal.ofFracCode (cf a) ≠ 0) ∧
      (∀ a, ENNReal.ofFracCode (cf a) ≠ ⊤) ∧
      ∀ a R p, ENNReal.ofFracCode (cf a) ≤ (manyTerminals.unitCharge R p : ℝ≥0∞) :=
  ⟨fun _ ↦ FracCode.ofNat 1, Computable.const _, fun _ ↦ by simp [ENNReal.ofFracCode_ofNat],
    fun _ ↦ by simp [ENNReal.ofFracCode_ofNat],
    fun _ _ _ ↦ by simp [ENNReal.ofFracCode_ofNat, unitCharge]⟩

end EnumeratedShareScaleWitness

end CountableSkeleton

end PricedGrammars
