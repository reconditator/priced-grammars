/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ComputablePricingOutput
public import PricedGrammars.Countable.EnumeratedPricingOutput
public import PricedGrammars.Witness.CountableEnumeratedFloorCodeWitness
public import PricedGrammars.Witness.CountableEnumeratedShareScaleWitness
public import PricedGrammars.Witness.CountableNonComputableSolvedChargeWitness
public import PricedGrammars.Witness.CountableShareScaleAboveOneHaltingWitness
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Countable.FiniteGrammarCodeCertificates

/-!
# Pricing outputs that are not lower semicomputable

The row of the pricing output at the least fixed point is lower semicomputable, uniformly in the
parameter, the rule and the production, under a charge floor at share scale at most one at every
rule, on a computable presentation, and on an enumerated one where the floor is given as a code and
the share scale is upper semicomputable. Four witness grammars show that none of the four hypotheses
can be dropped, one at a time. At a rule with one stop and one pass the stop production's entry is a
computable multiple of the least fixed point and the two entries sum to one, so an upper
approximation of the least fixed point that does not exist rules out a lower approximation of the
pass's entry; at a rule of terminal productions every entry is a computable multiple of the least
fixed point.

## Main results

* `CountableSkeleton.ComputablePresentationWitness.pricingOutputRow_not_isLowerSemicomputable`
  — without a charge floor: a productive pass/stop chain, a share profile, a positive charge.
* `CountableSkeleton.ShareScaleAboveOneHaltingWitness.pricingOutputRow_not_isLowerSemicomputable`
  — at share scale two: the pass/stop chain, a charge floor at every member.
* `CountableSkeleton.EnumeratedFloorCodeWitness.pricingOutputRow_not_isLowerSemicomputable` — with
  no computable code for the floor: one rule with countably many terminal productions.
* `CountableSkeleton.EnumeratedShareScaleWitness.pricingOutputRow_not_isLowerSemicomputable` — at a
  share scale that is not upper semicomputable: one rule with countably many terminal productions.

## Modeling decisions

* **The row** is the family over the parameter, the rule and the position of the production,
  `ComputablePresentation.pricingOutputRow` and `EnumeratedPresentation.pricingOutputRow`.

## Scope

* Each witness decides one hypothesis, by one entry of the row or by the whole row.

## Tags

countable skeleton, computable presentation, pricing output, semicomputable, witness grammar
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

open Nat.Partrec

namespace ENNReal

/-- **An upper approximation from the complementary entry**: where a family `x` scaled by a
computable family of codes, each positive and finite, sums to one with a lower semicomputable
family, `x` is upper semicomputable. -/
theorem isUpperSemicomputable_of_ofFracCode_mul_add_eq_one {ι : Type*} [Primcodable ι]
    {x y : ι → ℝ≥0∞} {q : ι → FracCode} (hq : Computable q) (h0 : ∀ i, ofFracCode (q i) ≠ 0)
    (ht : ∀ i, ofFracCode (q i) ≠ ⊤) (hy : IsLowerSemicomputable y)
    (h1 : ∀ i, ofFracCode (q i) * x i + y i = 1) : IsUpperSemicomputable x := by
  have hone : IsUpperSemicomputable fun _ : ι => (1 : ℝ≥0∞) := by
    have h := (isComputable_ofFracCode (ι := ι) (Computable.const (FracCode.ofNat 1))).2
    simpa only [ofFracCode_ofNat, Nat.cast_one] using h
  have hsub := (hone.sub hy fun _ => Or.inl ENNReal.one_ne_top).ofFracCode_mul
    (q := fun i => FracCode.inv (q i)) (FracCode.primrec_inv.to_comp.comp hq) fun i h => h0 i (by
      have h2 := ofFracCode_inv (q i)
      rw [h, ofFracCode_none] at h2
      exact ENNReal.inv_eq_top.mp h2.symm)
  refine (congrArg IsUpperSemicomputable (funext fun i => ?_)).mp hsub
  have hyt : y i ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (h1 i ▸ le_add_self)
  rw [ofFracCode_inv, ← h1 i, ENNReal.add_sub_cancel_right hyt, ← mul_assoc,
    ENNReal.inv_mul_cancel (h0 i) (ht i), one_mul]

/-- **A lower approximation from a scaled entry**: a family whose multiple by a computable family of
codes, each positive and finite, is lower semicomputable is lower semicomputable. -/
theorem isLowerSemicomputable_of_ofFracCode_mul {ι : Type*} [Primcodable ι]
    {x : ι → ℝ≥0∞} {q : ι → FracCode} (hq : Computable q) (h0 : ∀ i, ofFracCode (q i) ≠ 0)
    (ht : ∀ i, ofFracCode (q i) ≠ ⊤)
    (h : IsLowerSemicomputable fun i => ofFracCode (q i) * x i) : IsLowerSemicomputable x := by
  have h2 := h.ofFracCode_mul (q := fun i => FracCode.inv (q i))
    (FracCode.primrec_inv.to_comp.comp hq)
  refine (congrArg IsLowerSemicomputable (funext fun i => ?_)).mp h2
  rw [ofFracCode_inv, ← mul_assoc, ENNReal.inv_mul_cancel (h0 i) (ht i), one_mul]

end ENNReal

namespace PricedGrammars

namespace CountableSkeleton

/-- At a rule whose productions are the two Booleans, the two entries of the pricing output at the
least fixed point sum to one where it is finite, at unnormalised shares with the positive rule floor
(RF). -/
theorem pricingOutput_false_add_true {V : Type*} {G : CountableSkeleton V}
    {γ : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞}
    (hm : G.IsUnnormalizedShares m) (hRF : G.HasPositiveRuleFloor γ m) {R : V}
    (e : Bool ≃ G.Production R) (hx : G.chargedLfp γ m R ≠ ⊤) :
    G.pricingOutput γ m (G.chargedLfp γ m) R (e false) +
      G.pricingOutput γ m (G.chargedLfp γ m) R (e true) = 1 := by
  have h := tsum_pricingOutput_chargedLfp hm hRF R
  rwa [if_neg hx, ← e.tsum_eq, tsum_bool] at h

namespace ComputablePresentationWitness


/-- **Without a charge floor the pricing output's row need not be lower semicomputable.** On the
pass/stop chain `R_n → a | ⟨R_{n+1}⟩` with `a` charged `1` and the pass of `R_n` charged
`2^{-(haltEnum n + 3)}`, a productive skeleton with a positive charge that has no floor, a share
profile, the positive rule floor, and the least fixed point finite at `R_0`
(`chargedLfp_enum_ne_top`): the row of the pricing output, over the rule and the position, is not
lower semicomputable, and its entry at the pass of `R_0` alone is not. -/
theorem pricingOutputRow_not_isLowerSemicomputable :
    passStop.Productive ∧ passStop.IsPositiveCharge (enumCharge haltEnum) ∧
      ¬ passStop.HasChargeFloor (enumCharge haltEnum) ∧ passStop.IsShareProfile enumShares ∧
      passStop.HasPositiveRuleFloor (enumCharge haltEnum) enumShares ∧
      (¬ ENNReal.IsLowerSemicomputable fun _ : Unit =>
        passStop.pricingOutput (enumCharge haltEnum) enumShares
          (passStop.chargedLfp (enumCharge haltEnum) enumShares) 0 true) ∧
      ¬ ENNReal.IsLowerSemicomputable ((passStopComputablePresentation Unit).pricingOutputRow
        (fun _ => enumCharge haltEnum) fun _ => enumShares) := by
  obtain ⟨hprod, -, -, hpos, hfl, hsp, hfin, -, -⟩ := chargedLfp_haltEnum_not_isComputable
  have hRF := hasPositiveRuleFloor_enum haltEnum
  have key : ¬ ENNReal.IsLowerSemicomputable fun _ : Unit =>
      passStop.pricingOutput (enumCharge haltEnum) enumShares
        (passStop.chargedLfp (enumCharge haltEnum) enumShares) 0 true := fun h => by
    refine not_isUpperSemicomputable_chargedLfp_haltEnum
      (ENNReal.isUpperSemicomputable_of_ofFracCode_mul_add_eq_one
        (q := fun _ => FracCode.inv (FracCode.ofNat 4)) (Computable.const _) (fun _ => ?_)
        (fun _ => ?_) h fun _ => ?_)
    · simp [ENNReal.ofFracCode_inv]
    · simp [ENNReal.ofFracCode_inv]
    · rw [← pricingOutput_false_add_true hsp.1 hRF (Equiv.refl Bool) hfin]
      refine congrArg₂ _ ?_ rfl
      have hpc : passStop.prodCharge (enumCharge haltEnum)
          (passStop.chargedLfp (enumCharge haltEnum) enumShares) (R := 0) false = 1 := by
        simp [prodCharge, enumCharge]
      have hsh : enumShares 0 false = 4⁻¹ := by
        rw [enumShares, if_neg (by simp), ENNReal.ofReal_div_of_pos (by positivity)]
        norm_num
      change _ = passStop.pricingOutput (enumCharge haltEnum) enumShares
        (passStop.chargedLfp (enumCharge haltEnum) enumShares) 0 false
      rw [pricingOutput_apply, hpc, div_one, hsh, ENNReal.ofFracCode_inv, ENNReal.ofFracCode_ofNat]
      norm_num
  refine ⟨hprod, hpos, hfl, hsp, hRF, key, fun h => key ?_⟩
  have h2 := h.comp (f := fun _ : Unit =>
    ((), (0 : ℕ), (((passStopComputablePresentation Unit).prodEquiv () 0 true : _) : ℕ)))
    (Computable.const _)
  refine (congrArg ENNReal.IsLowerSemicomputable (funext fun _ => ?_)).mp h2
  exact (passStopComputablePresentation Unit).pricingOutputRow_prodEquiv () 0 true

end ComputablePresentationWitness

namespace ShareScaleAboveOneHaltingWitness

open SolvedChargeContinuumWitness HaltingChainWitness

/-- The entry of the pricing output at the stop of `R_0`, over the code, on the pass/stop chain at
the charge `haltCharge e` and the shares `floorShares 4`. -/
def stopEntry (e : Code) : ℝ≥0∞ :=
  (passChain 1).pricingOutput (haltCharge e) (floorShares 4)
    ((passChain 1).chargedLfp (haltCharge e) (floorShares 4)) 0 false

/-- The entry of the pricing output at the pass of `R_0`, over the code, on the pass/stop chain at
the charge `haltCharge e` and the shares `floorShares 4`. -/
def passEntry (e : Code) : ℝ≥0∞ :=
  (passChain 1).pricingOutput (haltCharge e) (floorShares 4)
    ((passChain 1).chargedLfp (haltCharge e) (floorShares 4)) 0 true

/-- The shares `floorShares 4` on the pass/stop chain are unnormalised. -/
theorem isUnnormalizedShares_floorShares_four :
    (passChain 1).IsUnnormalizedShares (floorShares 4) :=
  fun n b ↦ floorShares_pos_ne_top (c := 4) (by norm_num) n b

/-- The least fixed point at `R_0` on the pass/stop chain is finite at every code `e`, at the charge
`haltCharge e` and the shares `floorShares 4`. -/
theorem chargedLfp_haltCharge_zero_ne_top (e : Code) :
    (passChain 1).chargedLfp (haltCharge e) (floorShares 4) 0 ≠ ⊤ := by
  have h1 := chargedLfp_le_structuralBound (haltCharge e) isUnnormalizedShares_floorShares_four 0
  have h2 := structuralBound_lt_top (haltCharge e) isUnnormalizedShares_floorShares_four
    (productive_passChain (bs := 1) 0)
  exact (h1.trans_lt h2).ne

/-- The entries `stopEntry` and `passEntry` of the pricing output at `R_0` sum to one at every code.
-/
theorem stopEntry_add_passEntry (e : Code) : stopEntry e + passEntry e = 1 := by
  have hRF : (passChain 1).HasPositiveRuleFloor (haltCharge e) (floorShares 4) :=
    (hasChargeFloor_haltCharge e).hasPerRuleChargeFloor.hasPositiveRuleFloor fun n => by
      rw [shareScale_floorShares_four]
      exact ENNReal.ofNat_ne_top
  have h := tsum_pricingOutput_chargedLfp isUnnormalizedShares_floorShares_four hRF 0
  rw [if_neg (chargedLfp_haltCharge_zero_ne_top e)] at h
  exact (tsum_bool _).symm.trans h

/-- The code of the stop's charge at `R_0` names it. -/
theorem ofFracCode_chargeCode_zero (e : Code) :
    ENNReal.ofFracCode (chargeCode e (0, 0)) = (haltCharge e 0 false : ℝ≥0∞) := by
  unfold chargeCode haltCharge
  cases halted e 0 0 <;> simp [ENNReal.ofFracCode_pow, floorCharge]

/-- The stop's charge at `R_0` is not zero. -/
theorem haltCharge_zero_ne_zero (e : Code) : (haltCharge e 0 false : ℝ≥0∞) ≠ 0 := by
  obtain ⟨c, hc, hle⟩ := hasChargeFloor_haltCharge e
  exact ENNReal.coe_ne_zero.mpr (hc.trans_le (hle 0 false)).ne'

/-- The stop's share at `R_0` under `floorShares 4` is `1/2`. -/
theorem floorShares_four_zero_false : floorShares 4 0 false = 2⁻¹ := by
  rw [floorShares_four_false, pow_zero, mul_one, ← ENNReal.toReal_eq_toReal_iff']
  · norm_num [ENNReal.toReal_div]
  · exact ENNReal.div_ne_top (by simp) (by simp)
  · simp

/-- The stop's entry `stopEntry e` of the pricing output at `R_0` is the least fixed point there
over twice the stop's charge, at every code `e`. Here, on the pass/stop chain, the charge is
`haltCharge e` and the shares are `floorShares 4`. -/
theorem stopEntry_eq (e : Code) :
    stopEntry e = ENNReal.ofFracCode
      (FracCode.inv (FracCode.mul (FracCode.ofNat 2) (chargeCode e (0, 0)))) *
        (passChain 1).chargedLfp (haltCharge e) (floorShares 4) 0 := by
  have hpc : (passChain 1).prodCharge (haltCharge e)
      ((passChain 1).chargedLfp (haltCharge e) (floorShares 4)) (R := 0) false =
        haltCharge e 0 false := by
    simp [prodCharge]
  rw [stopEntry, pricingOutput_apply, hpc, floorShares_four_zero_false, ENNReal.ofFracCode_inv,
    ENNReal.ofFracCode_mul, ofFracCode_chargeCode_zero, ENNReal.ofFracCode_ofNat,
    ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), div_eq_mul_inv, mul_right_comm]
  norm_num

/-- **Above share scale one the pass's entry is not lower semicomputable.** On the pass/stop chain
over the codes at the charge `haltCharge e`, with a floor at every code
(`hasChargeFloor_haltCharge`), and the shares `floorShares 4`, unnormalised
(`isUnnormalizedShares_floorShares_four`) of share scale `2` at every rule
(`shareScale_floorShares_four`): the entry of the pricing output at the pass of `R_0`, over the
code, is not lower semicomputable. -/
theorem not_isLowerSemicomputable_passEntry : ¬ ENNReal.IsLowerSemicomputable passEntry := by
  intro h
  refine not_isUpperSemicomputable_chargedLfp_haltCharge_zero
    (ENNReal.isUpperSemicomputable_of_ofFracCode_mul_add_eq_one
      (q := fun e => FracCode.inv (FracCode.mul (FracCode.ofNat 2) (chargeCode e (0, 0))))
      (FracCode.primrec_inv.comp (FracCode.primrec₂_mul.comp (Primrec.const _)
        (primrec₂_chargeCode.comp Primrec.id (Primrec.const _)))).to_comp
      (fun e => ?_) (fun e => ?_) h fun e => ?_)
  · rw [ENNReal.ofFracCode_inv, ENNReal.ofFracCode_mul, ofFracCode_chargeCode_zero,
      ENNReal.ofFracCode_ofNat]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.mul_ne_top (by simp) ENNReal.coe_ne_top)
  · rw [ENNReal.ofFracCode_inv, ENNReal.ofFracCode_mul, ofFracCode_chargeCode_zero,
      ENNReal.ofFracCode_ofNat]
    exact ENNReal.inv_ne_top.mpr (mul_ne_zero (by simp) (haltCharge_zero_ne_zero e))
  · rw [← stopEntry_eq, stopEntry_add_passEntry]

/-- **Above share scale one the pricing output's row need not be lower semicomputable**: on the
pass/stop chain over the codes at the charge `haltCharge e` and the shares `floorShares 4`, the row
over the code, the rule and the position is not lower semicomputable. -/
theorem pricingOutputRow_not_isLowerSemicomputable :
    ¬ ENNReal.IsLowerSemicomputable
      (presentation.pricingOutputRow haltCharge fun _ => floorShares 4) := by
  intro h
  have h2 := h.comp (f := fun e : Code =>
    (e, (0 : ℕ), ((ComputablePresentationWitness.passChainComputablePresentation.prodEquiv
      1 0 true : _) : ℕ))) (Computable.id.pair (Computable.const _))
  exact not_isLowerSemicomputable_passEntry
    ((congrArg ENNReal.IsLowerSemicomputable (funext fun e =>
      presentation.pricingOutputRow_prodEquiv e 0 true)).mp h2)

end ShareScaleAboveOneHaltingWitness

/-- At a terminal production the pricing output is `m_p·x(R)/γ_p`. -/
theorem pricingOutput_of_mult_eq_zero {V : Type*} {G : CountableSkeleton V}
    (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞) (x : V → ℝ≥0∞) {R : V}
    {p : G.Production R} (hp : G.mult R p = 0) :
    G.pricingOutput γ m x R p = m R p * (γ R p : ℝ≥0∞)⁻¹ * x R := by
  have h : G.prodCharge γ x p = γ R p := by
    simp only [prodCharge, hp, Finsupp.support_zero, Finset.sum_empty, add_zero]
  rw [pricingOutput_apply, h, div_eq_mul_inv, mul_right_comm]

namespace EnumeratedFloorCodeWitness

open HaltingChainWitness (halted)

open EnumeratedShareScaleWitness (manyTerminals)

/-- **With no computable code for the floor the pricing output's row need not be lower
semicomputable.** On `R → a_0 | a_1 | …` presented by enumeration over the codes `c`, at the charge
`charge c`, with a floor at every member and no floor computable in the code
(`not_exists_floorCode`), and one share profile, `shares`, at every member: the row of the pricing
output, over the code, the rule and the number of the production, is not lower semicomputable. -/
theorem pricingOutputRow_not_isLowerSemicomputable :
    manyTerminals.IsShareProfile shares ∧ (∀ c, manyTerminals.HasChargeFloor (charge c)) ∧
      ¬ ENNReal.IsLowerSemicomputable (presentation.pricingOutputRow charge fun _ => shares) := by
  refine ⟨isShareProfile, hasChargeFloor, fun h => not_isLowerSemicomputable_chargedLfp ?_⟩
  obtain ⟨cg, hcg, hg⟩ := isComputableRow_charge
  obtain ⟨cm, hcm, hm⟩ := isComputableRow_shares
  have h2 := h.comp (f := fun q : Code × Unit => (q.1, (), 0))
    (Computable.fst.pair (Computable.const _))
  refine ENNReal.isLowerSemicomputable_of_ofFracCode_mul
    (q := fun q : Code × Unit => FracCode.div (cm q.1 ((), 0)) (cg q.1 ((), 0)))
    (FracCode.primrec₂_div.to_comp.comp
      (hcm.comp Computable.fst (Computable.const _))
      (hcg.comp Computable.fst (Computable.const _))) (fun q => ?_) (fun q => ?_)
    ((congrArg ENNReal.IsLowerSemicomputable (funext fun q => ?_)).mp h2)
  all_goals
    have e1 : ENNReal.ofFracCode (cm q.1 ((), 0)) = shares () 0 := (hm q.1 () (0 : ℕ)).symm
    have e2 : ENNReal.ofFracCode (cg q.1 ((), 0)) = charge q.1 () 0 := (hg q.1 () (0 : ℕ)).symm
    have h3 := (isShareProfile.1 () (0 : ℕ))
    have h4 : (charge q.1 () 0 : ℝ≥0∞) ≠ 0 := by
      obtain ⟨c, hc, hle⟩ := hasChargeFloor q.1
      exact ENNReal.coe_ne_zero.mpr (hc.trans_le (hle () (0 : ℕ))).ne'
  · rw [ENNReal.ofFracCode_div, e1, e2]
    exact (ENNReal.div_pos h3.1.ne' ENNReal.coe_ne_top).ne'
  · rw [ENNReal.ofFracCode_div, e1, e2]
    exact ENNReal.div_ne_top h3.2 h4
  · rw [ENNReal.ofFracCode_div, e1, e2, div_eq_mul_inv]
    exact (presentation.pricingOutputRow_prodEquiv q.1 () (0 : ℕ)).trans
      (pricingOutput_of_mult_eq_zero _ _ _ rfl)

end EnumeratedFloorCodeWitness

namespace EnumeratedShareScaleWitness

/-- **At a share scale that is not upper semicomputable the pricing output's row need not be lower
semicomputable.** On `R → a_0 | a_1 | …` presented by enumeration, at the unit charge and the
unnormalised shares `m_k`, of share scale at most one: the share scale is not upper semicomputable,
and the row of the pricing output, over the rule and the number of the production, is not lower
semicomputable. -/
theorem pricingOutputRow_not_isLowerSemicomputable :
    manyTerminals.IsUnnormalizedShares shares ∧ (∀ R, manyTerminals.shareScale shares R ≤ 1) ∧
      (¬ ENNReal.IsUpperSemicomputable fun _ : Unit => manyTerminals.shareScale shares ()) ∧
      ¬ ENNReal.IsLowerSemicomputable (manyTerminalsPresentation.pricingOutputRow
        (fun _ => manyTerminals.unitCharge) fun _ => shares) := by
  refine ⟨isUnnormalizedShares, shareScale_le_one, not_isUpperSemicomputable_shareScale,
    fun h => manyTerminals_chargedLfp_not_isLowerSemicomputable.2.2.2.2.2.2.2.2 ?_⟩
  obtain ⟨cm, hcm, hm⟩ := isComputableRow_shares
  have h2 := h.comp (f := fun q : Unit × Unit => ((), (), 0)) (Computable.const _)
  refine ENNReal.isLowerSemicomputable_of_ofFracCode_mul
    (q := fun q : Unit × Unit => cm q.1 ((), 0))
    (hcm.comp Computable.fst (Computable.const _)) (fun q => ?_) (fun q => ?_)
    ((congrArg ENNReal.IsLowerSemicomputable (funext fun q => ?_)).mp h2)
  all_goals
    have e1 : ENNReal.ofFracCode (cm q.1 ((), 0)) = shares () 0 := (hm q.1 () (0 : ℕ)).symm
    have h3 := (isUnnormalizedShares () (0 : ℕ))
  · exact e1 ▸ h3.1.ne'
  · exact e1 ▸ h3.2
  · rw [e1]
    refine (manyTerminalsPresentation.pricingOutputRow_prodEquiv () () (0 : ℕ)).trans
      ((pricingOutput_of_mult_eq_zero _ _ _ rfl).trans ?_)
    simp [unitCharge]

end EnumeratedShareScaleWitness

end CountableSkeleton

end PricedGrammars

end

end
