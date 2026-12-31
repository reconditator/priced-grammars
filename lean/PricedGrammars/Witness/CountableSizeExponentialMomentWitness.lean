/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ReadOff
public import PricedGrammars.Witness.CountableNonGenericRuleWitness
public import PricedGrammars.Witness.CountablePassStopChainsWitness
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.Chart
import PricedGrammars.Countable.ExactDepthLimitShares
import PricedGrammars.Countable.FamilyOfALaw
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.SizeExponentialMoment

/-!
# Exponential moments of the size: finitely many rules and exponential tails are both needed

Over finitely many rules, at a positive charge, a share profile with exponential tails in the
number of references and a solved charge, the size of a derivation has an exponential moment under
the pricing output (`CountableSkeleton.exists_exponentialMoment_pricingOutput_perRule`). Two
witnesses at the unit charge show that neither finiteness of the rule set nor the exponential tails
can be dropped.

## Main results

* `CountableSkeleton.PassStopChainsWitness.no_exponentialMoment_exactShares` — a chain of
  countably many rules, at most one reference in every production.
* `CountableSkeleton.NonGenericRuleWitness.no_exponentialMoment_chartInv_cubeTailLaw` — one rule
  with infinitely many productions.

## Modeling decisions

* **The size** of a derivation is its node count, its accumulated charge at the unit charge.

## Scope

* Both witnesses are at the unit charge.

## Tags

countable skeleton, exponential moment, size of a derivation, witness
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace PassStopChainsWitness


/-- **The depth tail of the exact law**: the derivations from `R_0` of height above `j` carry mass
`2/((j+1)(j+2))`. -/
theorem tsum_ite_lt_height_derivMass_exactLaw (j : ℕ) :
    ∑' τ : passStop.Derivation 0, (if j < τ.height then passStop.derivMass exactLaw.rows τ else 0) =
      ENNReal.ofReal (2 / ((j + 1) * (j + 2))) := by
  have hfin : passStop.IsFinishing exactLaw.rows := by
    refine isFinishing_of_hasFiniteExpectedSize _ fun R => ?_
    rw [← expectedCharge_unitCharge, expectedCharge_exactLaw]
    exact ENNReal.ofReal_ne_top
  have h1 : ∑' τ : passStop.Derivation 0, passStop.derivMass exactLaw.rows τ = 1 := by
    rw [tsum_derivMass]
    rw [show passStop.extinctionVector exactLaw.rows = 1 from hfin, Pi.one_apply]
  have hsplit : (∑' τ : passStop.Derivation 0,
        (if τ.height ≤ j then passStop.derivMass exactLaw.rows τ else 0)) +
      ∑' τ : passStop.Derivation 0,
        (if j < τ.height then passStop.derivMass exactLaw.rows τ else 0) = 1 := by
    rw [← ENNReal.tsum_add, ← h1]
    refine tsum_congr fun τ => ?_
    by_cases h : τ.height ≤ j
    · simp [h, h.not_gt]
    · simp [h, not_le.mp h]
  have ha : ENNReal.ofReal (2 / (((j : ℝ) + 1) * (j + 2))) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ((div_le_one (by positivity)).mpr ?_)
    nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  rw [tsum_ite_height_le_derivMass_exactLaw] at hsplit
  refine (ENNReal.add_right_inj (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)).mp
    (hsplit.trans (tsub_add_cancel_of_le ha).symm)

/-- **The size of the exact law has no exponential moment from `R_0`**: `Σ_τ Q(τ)·t^{|τ|} = ∞` at
every `t > 1`. -/
theorem tsum_derivMass_exactLaw_mul_pow_eq_top {t : ℝ≥0∞} (ht : 1 < t) :
    ∑' τ : passStop.Derivation 0, passStop.derivMass exactLaw.rows τ * t ^ τ.nodeCount = ⊤ := by
  obtain ⟨u, hu1, hut⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp ht
  have hu1' : (1 : ℝ) < u := by exact_mod_cast hu1
  have hbound : ∀ j : ℕ, ENNReal.ofReal (2 / ((j + 1) * (j + 2)) * (u : ℝ) ^ j) ≤
      ∑' τ : passStop.Derivation 0, passStop.derivMass exactLaw.rows τ * t ^ τ.nodeCount := by
    intro j
    rw [ENNReal.ofReal_mul (by positivity), ← tsum_ite_lt_height_derivMass_exactLaw,
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_coe_nnreal, ← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun τ => ?_
    split_ifs with h
    · refine mul_le_mul_right ?_ _
      calc (u : ℝ≥0∞) ^ j ≤ t ^ j := pow_le_pow_left' hut.le j
        _ ≤ t ^ τ.nodeCount := pow_le_pow_right' ht.le (h.le.trans τ.height_le_nodeCount)
    · simp
  have hlim : Tendsto (fun j : ℕ => 2 / (((j : ℝ) + 1) * (j + 2)) * (u : ℝ) ^ j) atTop atTop := by
    have h0 : Tendsto (fun j : ℕ => ((j : ℝ) + 2) ^ 2 / (u : ℝ) ^ (j + 2)) atTop (𝓝 0) := by
      have := (tendsto_pow_const_div_const_pow_of_one_lt 2 hu1').comp (tendsto_add_atTop_nat 2)
      refine this.congr fun j => ?_
      simp [Function.comp]
    have h1 : Tendsto (fun j : ℕ => ((j : ℝ) + 2) ^ 2 / (u : ℝ) ^ j) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun j => ?_⟩
      · have := h0.mul_const ((u : ℝ) ^ 2)
        rw [zero_mul] at this
        refine this.congr fun j => ?_
        have : (u : ℝ) ≠ 0 := by positivity
        rw [pow_add]
        field_simp
      · exact Set.mem_Ioi.mpr (by positivity)
    refine tendsto_atTop_mono (fun j => ?_) h1.inv_tendsto_nhdsGT_zero
    rw [Pi.inv_apply, inv_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hp : (0 : ℝ) < (u : ℝ) ^ j := by positivity
    nlinarith [mul_nonneg hp.le hj, mul_nonneg hp.le (mul_nonneg hj hj)]
  refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
  obtain ⟨j, hj⟩ := (hlim.eventually_ge_atTop (r : ℝ)).exists
  refine le_trans ?_ (hbound j)
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal hj

/-- **Finitely many rules are needed for the exponential moment of the size.** On the pass/stop
chain, countably many rules `R_n → a | ⟨R_{n+1}⟩`, at the unit charge and the exact share profile:
every production has at most one reference, so `Σ_p sp_p t^{|p|} ≤ t` at every rule and every
`t ≥ 1`; `n + 2` is a solved charge; its pricing output finishes with finite expected size; and
`Σ_τ P(τ)·t^{|τ|} = ∞` from `R_0` at every `t > 1`. -/
theorem no_exponentialMoment_exactShares :
    passStop.IsShareProfile exactShares ∧
      passStop.IsSolvedCharge passStop.unitCharge exactShares linearCharge ∧
      (∀ (n : ℕ) (t : ℝ≥0∞), 1 ≤ t →
        ∑' p, exactShares n p * t ^ passStop.refCount p ≤ t) ∧
      passStop.IsFinishing
        (passStop.pricingOutput passStop.unitCharge exactShares linearCharge) ∧
      passStop.HasFiniteExpectedSize
        (passStop.pricingOutput passStop.unitCharge exactShares linearCharge) ∧
      ∀ t : ℝ≥0∞, 1 < t → ∑' τ : passStop.Derivation 0,
        passStop.derivMass (passStop.pricingOutput passStop.unitCharge exactShares linearCharge) τ *
          t ^ τ.nodeCount = ⊤ := by
  have hsize : passStop.HasFiniteExpectedSize exactLaw.rows := fun R => by
    rw [← expectedCharge_unitCharge, expectedCharge_exactLaw]
    exact ENNReal.ofReal_ne_top
  rw [pricingOutput_eq]
  refine ⟨isShareProfile_exactShares, isSolvedCharge_linearCharge, fun n t ht => ?_,
    isFinishing_of_hasFiniteExpectedSize _ hsize, hsize,
    fun t ht => tsum_derivMass_exactLaw_mul_pow_eq_top ht⟩
  have hle : ∀ p : passStop.Production n, passStop.refCount p ≤ 1 := by
    intro p
    change (Finsupp.single (n + 1) _ : ℕ →₀ ℕ).degree ≤ 1
    rw [Finsupp.degree_single]
    exact Bool.toNat_le p
  calc ∑' p, exactShares n p * t ^ passStop.refCount p ≤ ∑' p, exactShares n p * t := by
        refine ENNReal.tsum_le_tsum fun p => mul_le_mul_right ?_ _
        simpa using pow_le_pow_right' ht (hle p)
    _ = t := by
        rw [ENNReal.tsum_mul_right]
        have h1 : ∑' p, exactShares n p = 1 := isShareProfile_exactShares.2 n
        rw [h1, one_mul]

end PassStopChainsWitness

namespace NonGenericRuleWitness

open FamilyOfALawWitness

/-- **Exponential tails are needed for the exponential moment of the size.** On the one rule
`R → ε | ⟨R⟩^k` (`k ≥ 1`), at the unit charge and the exact read-off `sp` of the law with row
`(k+1)^{−3}` at `⟨R⟩^k`: `sp` is a share profile; the law's expected size is a solved charge; the
pricing output is the law, which finishes with finite expected size; `Σ_τ P(τ)·t^{|τ|} = ∞` at
every `t > 1`; and `sp` has no exponential tail, `Σ_k sp_k t^k = ∞` at every `t > 1`. -/
theorem no_exponentialMoment_chartInv_cubeTailLaw :
    powerSkeleton.IsShareProfile (powerSkeleton.chartInv powerSkeleton.unitCharge cubeTailLaw) ∧
      powerSkeleton.IsSolvedCharge powerSkeleton.unitCharge
        (powerSkeleton.chartInv powerSkeleton.unitCharge cubeTailLaw)
        (powerSkeleton.expectedSize cubeTailLaw.rows) ∧
      powerSkeleton.pricingOutput powerSkeleton.unitCharge
          (powerSkeleton.chartInv powerSkeleton.unitCharge cubeTailLaw)
          (powerSkeleton.expectedSize cubeTailLaw.rows) = cubeTailLaw.rows ∧
      powerSkeleton.IsFinishing cubeTailLaw.rows ∧
      powerSkeleton.HasFiniteExpectedSize cubeTailLaw.rows ∧
      (∀ (R : Unit) (t : ℝ≥0∞), 1 < t → ∑' τ : powerSkeleton.Derivation R,
        powerSkeleton.derivMass cubeTailLaw.rows τ * t ^ τ.nodeCount = ⊤) ∧
      ∀ (R : Unit) (t : ℝ), 1 < t → ∑' p : powerSkeleton.Production R,
        powerSkeleton.chartInv powerSkeleton.unitCharge cubeTailLaw R p *
          ENNReal.ofReal t ^ powerSkeleton.refCount p = ⊤ := by
  have hγ := isPositiveCharge_unitCharge (G := powerSkeleton)
  have hsize : powerSkeleton.HasFiniteExpectedSize cubeTailLaw.rows := isSafeLaw_cubeTailLaw.2
  have hfin : powerSkeleton.HasFiniteExpectedCharge powerSkeleton.unitCharge cubeTailLaw.rows :=
    fun R => by rw [expectedCharge_unitCharge]; exact hsize R
  have hsh := isShareProfile_chartInv hγ isPositiveLaw_cubeTailLaw hfin
  have hsol := isSolvedCharge_chartInv hγ hfin
  have hout : powerSkeleton.pricingOutput powerSkeleton.unitCharge
      (powerSkeleton.chartInv powerSkeleton.unitCharge cubeTailLaw)
      (powerSkeleton.expectedCharge powerSkeleton.unitCharge cubeTailLaw.rows) = cubeTailLaw.rows :=
    pricingOutput_lawFamily hγ _ hsol.pos hsol.ne_top
  have htop : ∀ (R : Unit) (t : ℝ≥0∞), 1 < t → ∑' τ : powerSkeleton.Derivation R,
      powerSkeleton.derivMass cubeTailLaw.rows τ * t ^ τ.nodeCount = ⊤ := by
    intro R t ht
    rw [← chargeTransform_cubeTailLaw_eq_top ht R, chargeTransform_apply]
    refine tsum_congr fun τ => ?_
    rw [Derivation.accumulatedCharge_unitCharge, ENNReal.toReal_natCast, ENNReal.rpow_natCast]
  rw [expectedCharge_unitCharge] at hsol hout
  refine ⟨hsh, hsol, hout, isFinishing_of_hasFiniteExpectedSize _ hsize, hsize, htop, ?_⟩
  intro R t ht
  by_contra hne
  have : Finite Unit := inferInstance
  obtain ⟨-, -, -, ε, δ, hε, -, hle⟩ := exists_exponentialMoment_pricingOutput_perRule hγ hsh hsol
    fun S => ⟨t, ht, by cases S; cases R; exact hne⟩
  rw [hout] at hle
  have h1 := hle ()
  rw [htop () _ (ENNReal.lt_add_right ENNReal.one_ne_top (ENNReal.coe_ne_zero.mpr hε.ne'))] at h1
  exact (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,
    ENNReal.mul_ne_top ENNReal.coe_ne_top (hsize ())⟩) (top_le_iff.mp h1)

end NonGenericRuleWitness

end CountableSkeleton

end PricedGrammars

end

end
