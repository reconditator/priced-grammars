/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountablePassStopChainsWitness
import PricedGrammars.Classical.Analysis.InvSqrtGeometricSeries

/-!
# Pass/stop chains of a given depth tail: a non-integer order of the discounted expected charge

On the pass/stop chain `R_n → ⟨R_{n+1}⟩ | a`, a positive nonincreasing sequence `Tl` defines the
law passing at `R_n` with probability `Tl_{n+1}/Tl_n`; the products of its pass probabilities
telescope, `Π_{i<k} p_i = Tl_k/Tl_0`, so at the unit charge its discounted expected charge at
share scale `𝔰` from `R_0` is `Σ_k 𝔰^{−(k+1)} Tl_k/Tl_0`. At `Tl_k = (k+1)^{−1/2}` (pass
probabilities `√((n+1)/(n+2))`) it is `Σ_{n≥1} 𝔰^{−n} n^{−1/2}`, which on `1 < 𝔰 ≤ 2` lies between
`(1/8)(𝔰 − 1)^{−1/2}` and `4(𝔰 − 1)^{−1/2}`: its order at `𝔰 = 1` is `1/2`, not an integer.

## Main definitions

* `tailLaw` — the law of a positive nonincreasing tail `Tl`, passing with probability
  `Tl_{n+1}/Tl_n`.
* `sqrtTail` — the tail `Tl_k = (k+1)^{−1/2}`.

## Main results

* `prod_chainMean_tailLaw` — `Π_{i<k} p_i = Tl_k/Tl_0`.
* `discountedExpectedCharge_tailLaw` — at the unit charge and any share scale `𝔰`,
  `Γ̄^{γ_u,𝔰}(R_0) = Σ_k 𝔰^{−(k+1)} Tl_k/Tl_0`.
* `discountedExpectedCharge_sqrtTail` — at the unit charge, `Tl_k = (k+1)^{−1/2}` and a real
  `𝔰 > 1`, the discounted expected charge from `R_0` is the real series
  `Σ_k 𝔰^{−(k+1)}(k+1)^{−1/2}`.
* `discountedExpectedCharge_sqrtTail_bracket` — `1 < 𝔰 ≤ 2`:
  `(1/8)/√(𝔰 − 1) ≤ Γ̄^{γ_u,𝔰}(R_0) ≤ 4/√(𝔰 − 1)`.
(All names are in this module's witness namespace.)

## Modeling decisions

* **The law** is the pass law `CountableSkeleton.PassStopChainsWitness.passLaw` at the
  pass probabilities `Tl_{n+1}/Tl_n`; the share scale `𝔰` is a real number read in `[0, ∞]`.
* **The order** is stated by two explicit constants on `(1, 2]`, from
  `Real.tsum_inv_pow_mul_inv_sqrt_le` and `Real.inv_eight_div_sqrt_le_tsum_inv_pow_mul_inv_sqrt`.

## Scope

This module is a witness: a family of laws on one chain grammar with infinitely many rules;
nothing here is a result about every admissible grammar. The exact asymptotic constant is not
proved.

## Tags

witness, countable skeleton, chain grammar, discounted expected charge, share scale, order
-/

@[expose] public section

noncomputable section

open Finset

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace TailChainWitness

open PassStopChainsWitness

/-- **The law of a tail** `Tl > 0`, nonincreasing: it passes at `R_n` with probability
`Tl_{n+1}/Tl_n`. -/
def tailLaw (Tl : ℕ → ℝ) (hpos : ∀ n, 0 < Tl n) (hanti : Antitone Tl) : passStop.ProperLaw :=
  passLaw (fun n => Tl (n + 1) / Tl n) (fun n => div_nonneg (hpos (n + 1)).le (hpos n).le)
    (fun n => (div_le_one (hpos n)).mpr (hanti (Nat.le_succ n)))

/-- **The pass products telescope**: `Π_{i<k} p_i = Tl_k/Tl_0`. Here `p_i` is the pass probability
at `R_i` of the tail law of `Tl`, and `Tl` is positive and nonincreasing. -/
theorem prod_chainMean_tailLaw (Tl : ℕ → ℝ) (hpos : ∀ n, 0 < Tl n) (hanti : Antitone Tl)
    (k : ℕ) :
    ∏ i ∈ range k, chainMean (fun _ b => b.toNat) (tailLaw Tl hpos hanti).rows i =
      ENNReal.ofReal (Tl k / Tl 0) := by
  induction k with
  | zero => simp [div_self (hpos 0).ne']
  | succ k ih =>
    rw [prod_range_succ, ih, tailLaw, chainMean_passLaw,
      ← ENNReal.ofReal_mul (div_nonneg (hpos _).le (hpos _).le)]
    congr 1
    field_simp [(hpos k).ne', (hpos 0).ne']

/-- **The discounted expected charge of a tail law** at the unit charge from `R_0`:
`Γ̄^{γ_u,𝔰}(R_0) = Σ_k 𝔰^{−(k+1)} Tl_k/Tl_0`. Here `Tl` is positive and nonincreasing. -/
theorem discountedExpectedCharge_tailLaw (Tl : ℕ → ℝ) (hpos : ∀ n, 0 < Tl n)
    (hanti : Antitone Tl) (s : ℝ≥0∞) :
    passStop.discountedExpectedCharge passStop.unitCharge (tailLaw Tl hpos hanti).rows s 0 =
      ∑' k, s⁻¹ ^ (k + 1) * ENNReal.ofReal (Tl k / Tl 0) := by
  rw [discountedExpectedCharge_apply]
  refine tsum_congr fun k => ?_
  rw [chain_meanMatrix_pow_smul_apply, chargePerNode_unitCharge]
  simp only [zero_add, Pi.one_apply, mul_one, prod_chainMean_tailLaw]

/-- **The tail** `Tl_k = (k+1)^{−1/2}`. -/
def sqrtTail : ℕ → ℝ := fun k => (√((k : ℝ) + 1))⁻¹

theorem sqrtTail_pos (k : ℕ) : 0 < sqrtTail k :=
  inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))

theorem sqrtTail_antitone : Antitone sqrtTail := fun a b hab =>
  inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
    (Real.sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_right hab 1))

/-- **At `Tl_k = (k+1)^{−1/2}`** and a real share scale `𝔰 > 1`, the discounted expected charge from
`R_0` is the real series `Σ_k 𝔰^{−(k+1)}(k+1)^{−1/2}`. Here the law is the tail law of `Tl` and the
charge is the unit charge. -/
theorem discountedExpectedCharge_sqrtTail {s : ℝ} (hs : 1 < s) :
    passStop.discountedExpectedCharge passStop.unitCharge
        (tailLaw sqrtTail sqrtTail_pos sqrtTail_antitone).rows (ENNReal.ofReal s) 0 =
      ENNReal.ofReal (∑' k : ℕ, (s ^ (k + 1))⁻¹ * (√((k : ℝ) + 1))⁻¹) := by
  have hs0 : 0 < s := by linarith
  rw [discountedExpectedCharge_tailLaw, ENNReal.ofReal_tsum_of_nonneg
    (fun k => by positivity) (Real.summable_inv_pow_mul_inv_sqrt hs)]
  refine tsum_congr fun k => ?_
  have h0 : sqrtTail 0 = 1 := by simp [sqrtTail]
  rw [h0, div_one, ← ENNReal.ofReal_inv_of_pos hs0, ← ENNReal.ofReal_pow (inv_nonneg.mpr hs0.le),
    ← ENNReal.ofReal_mul (by positivity), inv_pow]
  rfl

/-- **The order `1/2`** at share scale one: at `Tl_k = (k+1)^{−1/2}` and `1 < 𝔰 ≤ 2`,
`(1/8)(𝔰 − 1)^{−1/2} ≤ Γ̄^{γ_u,𝔰}(R_0) ≤ 4(𝔰 − 1)^{−1/2}`. Here the law is the tail law of `Tl` and
the charge is the unit charge. -/
theorem discountedExpectedCharge_sqrtTail_bracket {s : ℝ} (hs : 1 < s) (hs2 : s ≤ 2) :
    ENNReal.ofReal (1 / 8 / √(s - 1)) ≤
        passStop.discountedExpectedCharge passStop.unitCharge
          (tailLaw sqrtTail sqrtTail_pos sqrtTail_antitone).rows (ENNReal.ofReal s) 0 ∧
      passStop.discountedExpectedCharge passStop.unitCharge
          (tailLaw sqrtTail sqrtTail_pos sqrtTail_antitone).rows (ENNReal.ofReal s) 0 ≤
        ENNReal.ofReal (4 / √(s - 1)) := by
  rw [discountedExpectedCharge_sqrtTail hs]
  exact ⟨ENNReal.ofReal_le_ofReal (Real.inv_eight_div_sqrt_le_tsum_inv_pow_mul_inv_sqrt hs hs2),
    ENNReal.ofReal_le_ofReal (Real.tsum_inv_pow_mul_inv_sqrt_le hs hs2)⟩

end TailChainWitness

end CountableSkeleton

end PricedGrammars

end
