/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.RuleCutSolvedChargeCorrespondence
public import PricedGrammars.Countable.SecantWalk
public import PricedGrammars.Witness.CountableDoublingOnlyWitness
public import PricedGrammars.Witness.CountableLeastFixedPointNotSolvedWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.SecantWalkOnReach
import PricedGrammars.Witness.CountableZeroChargeComparisonWitness

/-!
# Witnesses: four hypotheses of the comparisons of solved charges are needed

Four small grammars, each for one hypothesis of the statements that compare two solved charges.

* One rule with countably many loops, priced so that the least fixed point is `0`: the gap from the
  least fixed point is not the probability that the secant walk never stops.
* The rule that only doubles, at the zero charge: the bracket test says nothing, and every positive
  number is a solved charge (`ZeroChargeComparisonWitness.isSolvedCharge_const`).
* One rule `S → a | ⟨S⟩⟨S⟩` with a charge on `a` alone and a share on the other production alone: a
  subsolution lies above a supersolution, though the rule has a production of positive charge.
* Countably many rules `R_i → a | b` that share nothing: a cut that drops `b` everywhere has bounds
  that do not tend to one, and no solved charge of the cut agrees at infinity with that of the
  grammar.

## Main results

* `ComparisonHypothesesWitness.gap_ne_neverStops` — the first grammar.
* `ComparisonHypothesesWitness.bracket_two_solvedCharges` — the second.
* `ComparisonHypothesesWitness.stopOrDouble_no_comparison` — the third.
* `ComparisonHypothesesWitness.pairRules_no_partner_agrees` — the fourth.

## Modeling decisions

* "Outside a finite set" is `∀ᶠ R in Filter.cofinite`; on finitely many rules it asks nothing.

## Scope

* Hand-built grammars with explicit data. The second and the third have a zero charge at a
  production, and the shares of the third a zero.

## Tags

countable skeleton, solved charge, secant walk, comparison at infinity, witness
-/

@[expose] public section

noncomputable section

open Filter Topology Set

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace ComparisonHypothesesWitness

open FixedPointUniquenessWitness LeastFixedPointNotSolvedWitness DoublingOnlyWitness

/-- **Where the least fixed point is not a solved charge the walk does not measure the gap**: on
one rule with the loops `⟨R⟩_k` at the charges and the shares `2^{−k}`, a positive charge and
unnormalised shares, the least fixed point is `0`, there is a solved charge `x'`, the harmonic part
of `x'` under the secant map of the pair is `0`, and the secant walk of the pair never stops with
probability `0`, while `1 − Γ̄/x' = 1`. -/
theorem gap_ne_neverStops :
    manyLoops.IsPositiveCharge halvingCharge ∧ manyLoops.IsUnnormalizedShares halvingShares ∧
      manyLoops.chargedLfp halvingCharge halvingShares = 0 ∧
      ∃ x', manyLoops.IsSolvedCharge halvingCharge halvingShares x' ∧
        (manyLoops.secantMap halvingCharge halvingShares
          (manyLoops.chargedLfp halvingCharge halvingShares) x').harmonicPart x' = 0 ∧
        manyLoops.secantWalkLaw halvingCharge halvingShares
          (manyLoops.chargedLfp halvingCharge halvingShares) x' () {ω | ∀ n, ω n ≠ none} = 0 ∧
        1 - manyLoops.chargedLfp halvingCharge halvingShares () / x' () = 1 := by
  obtain ⟨h1, h2, -, -, -, -, ⟨x', hx', -⟩, -⟩ := leastFixedPoint_hypothesis_needed
  have h0 := chargedLfp_eq_zero
  have hmap : manyLoops.secantMap halvingCharge halvingShares
      (manyLoops.chargedLfp halvingCharge halvingShares) x' = 0 := by
    funext R S
    rw [h0, secantMap, meanMatrix_apply]
    simp [secantRow]
  refine ⟨h1, h2, h0, x', hx', ?_, ?_, by rw [h0]; simp⟩
  · funext R
    refine nonpos_iff_eq_zero.mp ((NonnegKernel.harmonicPart_le_pow_smul _ x' 1 R).trans ?_)
    rw [hmap, pow_one, NonnegKernel.smul_apply]
    simp
  · rw [secantWalkLaw_of_isSubstochastic (isSubstochastic_secantWalkKernel_of_fixed
      (chargedPhiAtShares_chargedLfp halvingCharge halvingShares) x'),
      NonnegKernel.pathLaw_dirac_some_survives]
    refine nonpos_iff_eq_zero.mp ((NonnegKernel.harmonicPart_le_pow_smul _ 1 1 ()).trans ?_)
    rw [pow_one, NonnegKernel.smul_apply]
    simp [secantWalkKernel, NonnegKernel.doobTransform_apply, hmap]

/-- **The bracket test needs a positive charge**: on the rule that only doubles at the zero charge
and the share `2`, the bracket holds at every number of steps and every factor, and `1` and `2` are
two solved charges. -/
theorem bracket_two_solvedCharges :
    ¬ doublingOnly.IsPositiveCharge (fun _ _ => 0) ∧
      doublingOnly.IsUnnormalizedShares (fun _ _ => 2) ∧
      (∀ (k : ℕ) (c : ℝ≥0∞), ∀ᶠ R in cofinite,
        (⇑(doublingOnly.chargedPhiAtShares (fun _ _ => 0) fun _ _ => 2))^[k] ⊤ R ≤
          c * (⇑(doublingOnly.chargedPhiAtShares (fun _ _ => 0) fun _ _ => 2))^[k] 0 R) ∧
      doublingOnly.IsSolvedCharge (fun _ _ => 0) (fun _ _ => 2) (fun _ => 1) ∧
      doublingOnly.IsSolvedCharge (fun _ _ => 0) (fun _ _ => 2) (fun _ => 2) ∧
      (fun _ : Unit => (1 : ℝ≥0∞)) ≠ fun _ => 2 := by
  refine ⟨fun h => lt_irrefl _ (h () ()), fun _ _ => ⟨by simp, by simp⟩, fun k c => ?_,
    ZeroChargeComparisonWitness.isSolvedCharge_const one_pos ENNReal.one_ne_top,
    ZeroChargeComparisonWitness.isSolvedCharge_const two_pos ENNReal.ofNat_ne_top,
    fun h => by simpa using congrFun h ()⟩
  simp

/-- **One rule** `S → a | ⟨S⟩⟨S⟩`. -/
abbrev stopOrDouble : CountableSkeleton Unit where
  Production _ := Bool
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult _ b := if b then Finsupp.single () 2 else 0

/-- The charge `1` on `a` and `0` on `⟨S⟩⟨S⟩`. -/
def stopCharge : ∀ R, stopOrDouble.Production R → ℝ≥0 := fun _ b => if b then 0 else 1

/-- The share `0` on `a` and `2` on `⟨S⟩⟨S⟩`. -/
def doubleShare : ∀ R, stopOrDouble.Production R → ℝ≥0∞ := fun _ b => if b then 2 else 0

/-- The pricing map of the rule `S → a | ⟨S⟩⟨S⟩` at `stopCharge` and `doubleShare` is the identity
on the positive finite constants. -/
theorem chargedPhiAtShares_stopOrDouble {t : ℝ≥0∞} (h0 : t ≠ 0) (ht : t ≠ ⊤) :
    stopOrDouble.chargedPhiAtShares stopCharge doubleShare (fun _ => t) = fun _ => t := by
  have hs : (Finsupp.single () 2 : Unit →₀ ℕ).support = {()} := by ext ⟨⟩; simp
  funext R
  rw [chargedPhiAtShares_apply, tsum_bool]
  simp only [doubleShare, prodCharge, stopCharge, Bool.false_eq_true, if_false, if_true,
    ENNReal.zero_div, zero_add, ENNReal.coe_zero]
  rw [hs, Finset.sum_singleton, Finsupp.single_eq_same,
    Nat.cast_ofNat, ENNReal.inv_div (Or.inl (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ht))
      (Or.inl (mul_ne_zero two_ne_zero h0)), mul_comm,
    ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]

/-- **The charge and the share must sit on one production**: on `S → a | ⟨S⟩⟨S⟩` at the charges
`1, 0` and the shares `0, 2` the rule has a production of positive charge and one of positive
finite share, and none with both; `2` is a subsolution and `1` a supersolution, `2 ≤ 1` holds
outside a finite set and not at the rule, and `1` and `2` are solved charges that agree at
infinity and differ. -/
theorem stopOrDouble_no_comparison :
    (∀ R, ∃ q, 0 < stopCharge R q) ∧ (∀ R, ∃ q, 0 < doubleShare R q ∧ doubleShare R q ≠ ⊤) ∧
      (¬ ∀ R, ∃ q, 0 < stopCharge R q ∧ 0 < doubleShare R q ∧ doubleShare R q ≠ ⊤) ∧
      stopOrDouble.IsSubsolution stopCharge doubleShare (fun _ => 2) ∧
      stopOrDouble.IsSupersolution stopCharge doubleShare (fun _ => 1) ∧
      (∀ᶠ R : Unit in cofinite, (1 : ℝ≥0∞) * (fun _ => (2 : ℝ≥0∞)) R ≤ (fun _ => 1) R) ∧
      (¬ ∀ R : Unit, (1 : ℝ≥0∞) * (fun _ => (2 : ℝ≥0∞)) R ≤ (fun _ => 1) R) ∧
      stopOrDouble.IsSolvedCharge stopCharge doubleShare (fun _ => 1) ∧
      stopOrDouble.IsSolvedCharge stopCharge doubleShare (fun _ => 2) ∧
      AgreeAtInfinity (fun _ : Unit => (1 : ℝ≥0∞)) (fun _ => 2) := by
  have h1 := chargedPhiAtShares_stopOrDouble one_ne_zero ENNReal.one_ne_top
  have h2 := chargedPhiAtShares_stopOrDouble two_ne_zero ENNReal.ofNat_ne_top
  refine ⟨fun _ => ⟨false, by simp [stopCharge]⟩, fun _ => ⟨true, by simp [doubleShare]⟩,
    fun h => ?_, h2.ge, h1.le, by simp, fun h => ?_, ⟨fun _ => one_pos, fun _ =>
      ENNReal.one_ne_top, h1⟩, ⟨fun _ => two_pos, fun _ => ENNReal.ofNat_ne_top, h2⟩, ?_⟩
  · obtain ⟨q, hq, hs, -⟩ := h ()
    cases q <;> simp [stopCharge, doubleShare] at hq hs
  · have := h ()
    norm_num at this
  · intro a _
    simp

/-- **Countably many rules** `R_i → a | b`, no rule referencing another. -/
abbrev pairRules : CountableSkeleton ℕ where
  Production _ := Bool
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult _ _ := 0

/-- The kept family: `a` at every rule. -/
def keepFirst (R : ℕ) : Set (pairRules.Production R) := {false}

/-- At the unit charge the pricing map of the rules `R_i → a | b` is the inverse of the share scale
at every vector. -/
theorem chargedPhiAtShares_pairRules (m : ∀ R, pairRules.Production R → ℝ≥0∞) (x : ℕ → ℝ≥0∞)
    (R : ℕ) : pairRules.chargedPhiAtShares (fun _ _ => 1) m x R = (m R false + m R true)⁻¹ := by
  rw [chargedPhiAtShares_apply, tsum_bool]
  simp [prodCharge]

/-- **Bounds that do not tend to one**: on `R_i → a | b` at the unit charge and the shares `1, 1`,
cutting `b` at every rule, the grammar has the solved charge `1/2` and the rule cut the solved
charge `1`, each the only one since the pricing map reads the shares alone
(`ComparisonHypothesesWitness.chargedPhiAtShares_pairRules`); the constant `2`, finite and not
tending to one, is an upper cut-output bound at `1/2` and a lower one at `1`; and no solved charge
of the rule cut agrees at infinity with `1/2`, nor any solved charge of the grammar with `1`. -/
theorem pairRules_no_partner_agrees :
    pairRules.IsPositiveCharge (fun _ _ => 1) ∧ pairRules.IsUnnormalizedShares (fun _ _ => 1) ∧
      pairRules.IsSolvedCharge (fun _ _ => 1) (fun _ _ => 1) (fun _ => 2⁻¹) ∧
      pairRules.IsSolvedCharge (fun _ _ => 1) (pairRules.keptShares (fun _ _ => 1) keepFirst)
        (fun _ => 1) ∧
      pairRules.IsUpperCutOutputBound (fun _ _ => 1) (fun _ _ => 1) keepFirst (fun _ => 2⁻¹)
        (fun _ => 2) ∧
      pairRules.IsLowerCutOutputBound (fun _ _ => 1) (fun _ _ => 1) keepFirst (fun _ => 1)
        (fun _ => 2) ∧
      ¬ Tendsto (fun _ : ℕ => (2 : ℝ≥0∞)) cofinite (𝓝 1) ∧
      (∀ y, pairRules.IsSolvedCharge (fun _ _ => 1)
        (pairRules.keptShares (fun _ _ => 1) keepFirst) y →
          ¬ AgreeAtInfinity y (fun _ => 2⁻¹)) ∧
      ∀ x, pairRules.IsSolvedCharge (fun _ _ => 1) (fun _ _ => 1) x →
        ¬ AgreeAtInfinity x (fun _ => 1) := by
  have hG : ∀ x, pairRules.chargedPhiAtShares (fun _ _ => 1) (fun _ _ => 1) x = fun _ => 2⁻¹ :=
    fun x => funext fun R => by rw [chargedPhiAtShares_pairRules, one_add_one_eq_two]
  have hC : ∀ x, pairRules.chargedPhiAtShares (fun _ _ => 1)
      (pairRules.keptShares (fun _ _ => 1) keepFirst) x = fun _ => 1 := fun x => funext fun R => by
    rw [chargedPhiAtShares_pairRules]
    simp [keptShares_apply, keepFirst]
  have hsum : ∀ (t : ℝ≥0∞) (R : ℕ), ∑' p, (keepFirst R)ᶜ.indicator
      (pairRules.pricingOutput (fun _ _ => 1) (fun _ _ => 1) (fun _ => t) R) p = t := fun t R => by
    rw [tsum_bool]
    simp [keepFirst, pricingOutput_apply, prodCharge]
  have hrefs : ∀ R S, ¬ pairRules.Refs R S := by
    rintro R S ⟨p, hp⟩
    simp at hp
  have hno : ∀ x y : ℕ → ℝ≥0∞, x = (fun _ => 1) → y = (fun _ => 2⁻¹) →
      (∃ a : ℝ≥0∞, a < 1 ∧ ¬ ∀ᶠ R in cofinite, a * x R ≤ y R) := by
    rintro _ _ rfl rfl
    refine ⟨3 / 4, by
      rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num, fun h => ?_⟩
    obtain ⟨R, hR⟩ := h.exists
    rw [mul_one, ENNReal.div_le_iff (by norm_num) (by norm_num)] at hR
    have : (2⁻¹ : ℝ≥0∞) * 4 = 2 := by
      rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ← mul_assoc,
        ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    rw [this] at hR
    norm_num at hR
  refine ⟨fun _ _ => one_pos, fun _ _ => ⟨by simp, by simp⟩,
    ⟨fun _ => by simp, fun _ => by simp, hG _⟩, ⟨fun _ => one_pos, fun _ => ENNReal.one_ne_top,
      hC _⟩, fun R => ⟨?_, fun S h => absurd h (hrefs R S)⟩,
    fun R => ⟨?_, fun S h => absurd h (hrefs R S)⟩, fun h => ?_, fun y hy h => ?_, fun x hx h => ?_⟩
  · rw [hsum, ENNReal.one_sub_inv_two, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
  · rw [hsum, one_add_one_eq_two]
  · have := tendsto_nhds_unique h tendsto_const_nhds
    norm_num at this
  · obtain ⟨a, ha, hn⟩ := hno y _ (hy.fixed.symm.trans (hC y)) rfl
    exact hn ((h a ha).mono fun _ h => h.1)
  · obtain ⟨a, ha, hn⟩ := hno _ x rfl (hx.fixed.symm.trans (hG x))
    exact hn ((h a ha).mono fun _ h => h.2)

end ComparisonHypothesesWitness

end CountableSkeleton

end PricedGrammars
