/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableChainWitness

/-!
# The spine on the pass/stop chain with an inexact least fixed point

On the chain `R_n → a | ⟨R_{n+1}⟩` of `passStop`, at the unit charge, the law `(1/2, 1/2)` is priced
by every profile of its fibre, the family of the law at `x_n = 2 + t·2^n` (`t ≥ 0` finite). At such
an `x` the harmonic part is `t·2^n`, so the spine escapes from `R_n` with probability
`t·2^n/(2 + t·2^n)`; its root choice given that it stops is the exact read-off of the law,
`(1/4, 3/4)` at every rule, whatever `t`; and its root choice given that it escapes is `(0, 1)`. At
`t = 1` the profile at `R_0` is `(1/6, 5/6)`, not its spine's stopped root choice `(1/4, 3/4)`: off
the exact profiles the share vector is not the root choice of the stopped spine.

## Main results

* `CountableSkeleton.InexactChainSpineWitness.harmonicPart_fibrePoint` — `𝔥(R_n) = t·2^n` at the
  fibre point.
* `CountableSkeleton.InexactChainSpineWitness.escapeProbability_fibrePoint` — the spine escapes
  from `R_n` with probability `t·2^n/(2 + t·2^n)`.
* `CountableSkeleton.InexactChainSpineWitness.readOffPricedLaw_fibre`,
  `CountableSkeleton.InexactChainSpineWitness.readOffPricedLaw_solvedCharge`,
  `CountableSkeleton.InexactChainSpineWitness.chartInv_halfLaw` — the read-off of the priced law
  at every fibre point, and at the profile's solved charge, is the exact read-off of `(1/2, 1/2)`,
  which is `(1/4, 3/4)` at every rule.
* `CountableSkeleton.InexactChainSpineWitness.shares_zero` — the profile at `R_0` is `(1/6, 5/6)`.
* `CountableSkeleton.InexactChainSpineWitness.sizeBiased_halfLaw` — the size-biased row of
  `(1/2, 1/2)` at the harmonic vector `2^n` is `(0, 1)` at every rule.

## Modeling decisions

* The fibre points, the law and the profile are those defined in the namespace
  `InexactChainWitness`, on the chain `passStop`; the fibre point `t` is read where `t ≠ ⊤`.
* The size-biased row is written out, `Q(p|R)·Σ_S c_p(S)h(S)/h(R)`, at `h(n) = 2^n`.

## Scope

This module is a witness on one hand-built chain grammar; nothing here is a statement about every
admissible grammar. It does not treat the survival of the root-choice law.

## Tags

witness, countable skeleton, chain grammar, spine, escape probability, root choice
-/

@[expose] public section

noncomputable section

open Finset

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace InexactChainSpineWitness

open InexactChainWitness

/-- Every multiple `t·2^n` of the vector `2^n` is harmonic for the mean matrix of the law
`(1/2, 1/2)`. -/
theorem isHarmonic_two_pow_mul (t : ℝ≥0∞) :
    (passStop.meanMatrix halfLaw.rows).IsHarmonic (fun n => t * 2 ^ n) := by
  refine (chain_isHarmonic_iff _ _).mpr fun n => ?_
  rw [chainMean_halfLaw, pow_succ]
  calc (2⁻¹ : ℝ≥0∞) * (t * (2 ^ n * 2)) = t * 2 ^ n * (2⁻¹ * 2) := by ring
    _ = t * 2 ^ n := by rw [ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]

/-- **The harmonic part at the fibre point** `2 + t·2^n` is `t·2^n`, at the unit charge and the law
`(1/2, 1/2)`, for `t` finite. -/
theorem harmonicPart_fibrePoint {t : ℝ≥0∞} (ht : t ≠ ⊤) :
    passStop.harmonicPart passStop.unitCharge
        (passStop.lawFamily passStop.unitCharge halfLaw (fibrePoint t)) (fibrePoint t) =
      fun n => t * 2 ^ n := by
  obtain ⟨-, -, hout⟩ := fibre ht
  have hG : ∀ n, (passStop.meanMatrix halfLaw.rows).potential
      (passStop.chargePerNode passStop.unitCharge halfLaw.rows) n ≠ ⊤ := fun n => by
    change passStop.expectedCharge passStop.unitCharge halfLaw.rows n ≠ ⊤
    rw [expectedCharge_halfLaw]
    exact ENNReal.ofNat_ne_top
  have hsplit : fibrePoint t = (passStop.meanMatrix halfLaw.rows).potential
      (passStop.chargePerNode passStop.unitCharge halfLaw.rows) + fun n => t * 2 ^ n := by
    funext n
    change _ = passStop.expectedCharge passStop.unitCharge halfLaw.rows n + _
    rw [expectedCharge_halfLaw]
    rfl
  unfold CountableSkeleton.harmonicPart
  rw [hout, hsplit, NonnegKernel.harmonicPart_potential_add hG (isHarmonic_two_pow_mul t)]

/-- **The spine at the fibre point escapes from `R_n`** with probability `t·2^n/(2 + t·2^n)`. Here
the charge is the unit charge and the fibre point is `x_n = 2 + t·2^n` with `t` finite. -/
theorem escapeProbability_fibrePoint {t : ℝ≥0∞} (ht : t ≠ ⊤) (n : ℕ) :
    passStop.escapeProbability passStop.unitCharge
        (passStop.lawFamily passStop.unitCharge halfLaw (fibrePoint t)) (fibrePoint t) n =
      t * 2 ^ n / (2 + t * 2 ^ n) := by
  rw [escapeProbability_apply, harmonicPart_fibrePoint ht]
  rfl

/-- The law priced at a fibre point `x_n = 2 + t·2^n` (`t` finite), at the unit charge, is
`(1/2, 1/2)`. -/
theorem pricedLaw_fibre {t : ℝ≥0∞} (ht : t ≠ ⊤) : (fibre ht).2.1.pricedLaw = halfLaw := by
  ext n b
  rw [IsSolvedCharge.pricedLaw_productionLaw, (fibre ht).2.2]
  rfl

/-- **The root choice of the stopped spine at every fibre point** is the exact read-off of the law
`(1/2, 1/2)`. Here the charge is the unit charge and the fibre point is `x_n = 2 + t·2^n` with `t`
finite. -/
theorem readOffPricedLaw_fibre {t : ℝ≥0∞} (ht : t ≠ ⊤) :
    (fibre ht).2.1.readOffPricedLaw = passStop.chartInv passStop.unitCharge halfLaw := by
  rw [IsSolvedCharge.readOffPricedLaw, pricedLaw_fibre ht]

/-- **The read-off of the law priced at the profile's solved charge**, `2 + 2^n` at `R_n`, is the
exact read-off of the law `(1/2, 1/2)`. Here, on the pass/stop chain, the charge is the unit charge
and the profile is `shares`. -/
theorem readOffPricedLaw_solvedCharge :
    isSolvedCharge_solvedCharge.readOffPricedLaw =
      passStop.chartInv passStop.unitCharge halfLaw := by
  rw [IsSolvedCharge.readOffPricedLaw, pricedLaw_eq]

/-- **The exact read-off of `(1/2, 1/2)`** is `(1/4, 3/4)` at every rule. Here the charge is the
unit charge. -/
theorem chartInv_halfLaw (n : ℕ) :
    passStop.chartInv passStop.unitCharge halfLaw n false = 4⁻¹ ∧
      passStop.chartInv passStop.unitCharge halfLaw n true = 3 / 4 := by
  have hΓ : passStop.expectedCharge passStop.unitCharge halfLaw.rows = fun _ => 2 :=
    funext expectedCharge_halfLaw
  have h2 : (2⁻¹ : ℝ≥0∞) * 2⁻¹ = 4⁻¹ := by
    rw [← ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
    norm_num
  constructor
  · rw [chartInv_apply, prodChargeAtExpected_apply, chain_prodCharge, hΓ]
    simp only [unitCharge, Bool.toNat_false, Nat.cast_zero, zero_mul, add_zero, ENNReal.coe_one,
      mul_one, div_eq_mul_inv]
    exact h2
  · rw [chartInv_apply, prodChargeAtExpected_apply, chain_prodCharge, hΓ]
    simp only [unitCharge, Bool.toNat_true, Nat.cast_one, one_mul, ENNReal.coe_one,
      div_eq_mul_inv]
    change (2⁻¹ : ℝ≥0∞) * (1 + 2) * 2⁻¹ = 3 * 4⁻¹
    rw [show (1 : ℝ≥0∞) + 2 = 3 by norm_num, mul_comm (2⁻¹ : ℝ≥0∞) 3, mul_assoc, h2]

/-- **The profile `shares` at `R_0` is `(1/6, 5/6)`**, against the stopped spine's root choice
`(1/4, 3/4)` (`readOffPricedLaw_solvedCharge`, `chartInv_halfLaw`). -/
theorem shares_zero : shares 0 false = 6⁻¹ ∧ shares 0 true = 5 / 6 := by
  constructor
  · simp only [shares, Bool.false_eq_true, if_false, pow_zero]
    norm_num
  · simp only [shares, if_true, pow_zero]
    norm_num

/-- **The size-biased row of `(1/2, 1/2)` at the harmonic vector `2^n`** is `(0, 1)` at every
rule: `Q(b|R_n)·Σ_S c_b(S)2^S/2^n`. -/
theorem sizeBiased_halfLaw (n : ℕ) (b : passStop.Production n) :
    halfLaw.rows n b * (∑ S ∈ (passStop.mult n b).support,
        (passStop.mult n b S : ℝ≥0∞) * 2 ^ S) / 2 ^ n = if b then 1 else 0 := by
  have hsum : ∑ S ∈ (passStop.mult n b).support, (passStop.mult n b S : ℝ≥0∞) * 2 ^ S =
      (b.toNat : ℝ≥0∞) * 2 ^ (n + 1) := by
    have h := chain_prodCharge (P := fun _ => Bool) (k := fun _ b => b.toNat)
      passStop.unitCharge (fun S => (2 : ℝ≥0∞) ^ S) (n := n) b
    rw [prodCharge] at h
    exact (ENNReal.add_right_inj ENNReal.coe_ne_top).mp h
  rw [hsum, halfLaw_rows]
  cases b
  · simp
  · simp only [Bool.toNat_true, Nat.cast_one, one_mul, if_true, pow_succ]
    rw [ENNReal.div_eq_one_iff (by simp) (by simp)]
    rw [mul_comm, mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]

end InexactChainSpineWitness

end CountableSkeleton

end PricedGrammars

end
