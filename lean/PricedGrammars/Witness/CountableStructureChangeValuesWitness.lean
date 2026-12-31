/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.PassStopKeepShares
public import PricedGrammars.Witness.CountableChainWitness
public import PricedGrammars.Witness.CountableDoublingLimitWitness
public import PricedGrammars.Witness.CountableTwoStaysWitness
import PricedGrammars.Countable.PassStopHarmonicRay
import PricedGrammars.Countable.SolvedChargeUniqueness
import PricedGrammars.Witness.CountableInexactChainSpineWitness

/-!
# Witness values for structure changes on countable skeletons: two stays, KEEP's chain shares on the
halving row, and the one solved charge of `R → ⟨R⟩ | a`

The skeleton with two stays is not productive (its rule `1` only stays). KEEP's chain shares of
the halving row `q_k = 2^{−(k+1)}` give every pass the share `1/2`, so the passes along the first
`n` rules carry `2^{−n}`. On `R → ⟨R⟩ | a` at the shares `(σ, 1 − σ)`, `0 < σ < 1`, and the unit
charge, `1/√(1 − σ)` is the one solved charge. On the pass/stop chain the read-off of the law
`(1/2, 1/2)` at `x_n = 2 + t·2^n` is exact only at `t = 0`.

## Main results

* `PricedGrammars.CountableSkeleton.TwoStaysWitness.not_productive` — not productive.
* `PricedGrammars.CountableSkeleton.prod_keepChainShares_halving` — the product of the pass shares
  is `2^{−n}`.
* `PricedGrammars.CountableSkeleton.DoublingLimitWitness.isSolvedCharge_staySkeleton_iff` — the
  solved charge is unique.
* `PricedGrammars.CountableSkeleton.InexactChainWitness.isExactProfile_lawFamily_fibrePoint_iff` —
  the read-offs of `(1/2, 1/2)` on the pass/stop chain are exact only at `t = 0`.

## Modeling decisions

* The pass shares are `keepChainShares` at the production `true` of the chain.

## Scope

* Witness facts only.

## Tags

witness, two stays, KEEP, solved charge
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace TwoStaysWitness

/-- **The skeleton with two stays is not productive**: every production of its rule `1` is `⟨1⟩`. -/
theorem not_productive : ¬ twoStays.Productive := by
  have key : ∀ R, twoStays.IsProductive R → R ≠ 1 := by
    intro R hR
    induction hR with
    | @step R p _ ih =>
      rintro rfl
      exact ih 1 (by simp) rfl
  exact fun h => key 1 (h 1) rfl

end TwoStaysWitness

/-- **KEEP's pass shares on the halving row**: on the row `q_k = 2^{−(k+1)}` every pass share is
`1/2`, so the first `n` passes carry `2^{−n}`. -/
theorem prod_keepChainShares_halving (n : ℕ) :
    ∏ i ∈ Finset.range n, keepChainShares (fun k => (2⁻¹ : ℝ≥0∞) ^ (k + 1)) i true =
      (2⁻¹ : ℝ≥0∞) ^ n := by
  have hgeo : ∀ a : ℕ, ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ (a + j + 1) = 2⁻¹ ^ a := fun a => by
    calc ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ (a + j + 1)
        = 2⁻¹ ^ (a + 1) * ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ j := by
          rw [← ENNReal.tsum_mul_left]
          exact tsum_congr fun j => by ring
      _ = 2⁻¹ ^ a := by
          rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv, pow_succ, mul_assoc,
            ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
  have hstep : ∀ i, keepChainShares (fun k => (2⁻¹ : ℝ≥0∞) ^ (k + 1)) i true = 2⁻¹ := fun i => by
    change (∑' j, (2⁻¹ : ℝ≥0∞) ^ (i + 1 + j + 1)) / ∑' j, (2⁻¹ : ℝ≥0∞) ^ (i + j + 1) = 2⁻¹
    rw [hgeo, hgeo, pow_succ, mul_comm, mul_div_assoc,
      ENNReal.div_self (by simp) (by simp), mul_one]
  rw [Finset.prod_congr rfl fun i _ => hstep i, Finset.prod_const, Finset.card_range]

namespace DoublingLimitWitness

/-- **The one solved charge of `R → ⟨R⟩ | a`**: at the shares `(σ, 1 − σ)`, `0 < σ < 1`, and the
unit charge, a vector is a solved charge iff it is `1/√(1 − σ)`. -/
theorem isSolvedCharge_staySkeleton_iff {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) (y : Unit → ℝ≥0∞) :
    staySkeleton.IsSolvedCharge staySkeleton.unitCharge (doublingShares σ) y ↔
      y = fun _ => ENNReal.ofReal (1 / √(1 - σ)) := by
  have hprod : staySkeleton.Productive := fun _ =>
    .step (R := ()) false fun S hS => absurd rfl hS
  have hun : staySkeleton.IsUnnormalizedShares (doublingShares σ) := fun _ b => by
    cases b <;> simp [doublingShares, h0, h1]
  have hscale : ∀ R, staySkeleton.shareScale (doublingShares σ) R ≤ 1 := fun _ => by
    rw [shareScale, tsum_fintype, Fintype.sum_bool]
    simp only [doublingShares, if_true, Bool.false_eq_true, if_false]
    rw [← ENNReal.ofReal_add h0.le (by linarith), add_sub_cancel, ENNReal.ofReal_one]
  have key := fun z => isSolvedCharge_iff_eq_chargedLfp_of_hasChargeFloor (y := z) hprod
    hun hasChargeFloor_unitCharge hscale
  rw [key, ← (key _).1 (isSolvedCharge_staySkeleton h0 h1)]

end DoublingLimitWitness

namespace InexactChainWitness

/-- **The read-offs on the chain are exact only at `t = 0`**: on the pass/stop chain at the unit
charge, the profile reading the law `(1/2, 1/2)` at `x_n = 2 + t·2^n`, `t` finite, is exact iff
`t = 0`. -/
theorem isExactProfile_lawFamily_fibrePoint_iff {t : ℝ≥0∞} (ht : t ≠ ⊤) :
    passStop.IsExactProfile passStop.unitCharge
        (passStop.lawFamily passStop.unitCharge halfLaw (fibrePoint t)) ↔ t = 0 := by
  obtain ⟨hsp, hx, -⟩ := fibre ht
  have hsolve : passStop.chargedLfp passStop.unitCharge
      (passStop.lawFamily passStop.unitCharge halfLaw (fibrePoint t)) = fibrePoint t :=
    ((isSolvedCharge_iff_eq_chargedLfp_of_hasChargeFloor passStop_productive hsp.1
      hasChargeFloor_unitCharge fun R => (hsp.2 R).le).1 hx).symm
  rw [IsExactProfile, IsExactAt, hsolve, InexactChainSpineWitness.harmonicPart_fibrePoint ht]
  constructor
  · intro h
    simpa using congrFun h 0
  · rintro rfl
    funext n
    simp

end InexactChainWitness

end CountableSkeleton

end PricedGrammars
