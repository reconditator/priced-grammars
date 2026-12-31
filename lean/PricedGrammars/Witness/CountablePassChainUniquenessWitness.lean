/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.PassStopChainUniqueness
public import PricedGrammars.Witness.CountableSolvedChargeContinuumWitness
import Mathlib.Algebra.Order.Ring.Star

/-!
# The pass/stop chain without a floor: one solved charge exactly up to `c = 2bs`

The pass/stop chain `R_n → a | ⟨R_{n+1}⟩^{bs}` (`bs ≥ 1`) at the equal shares `sp ≡ 1/2`, with
`γ(a) = 1` and the pass production of `R_n` charged `c^{−n}` (`c > 0`), has pass resistances
`ρ_n = 2·(2bs/c)^n` in the chain's units. When `c ≤ 2bs` every `ρ_n` is at least `2`, the sum of
pass resistances diverges, and the solved charge is unique; when `c > 2bs` the least and the
greatest fixed points are two different solved charges
(`CountableSkeleton.SolvedChargeContinuumWitness.chargedLfp_ne_gfp`). So, on this one family, the
solved charge is unique exactly when `c ≤ 2bs`.

## Main results

* `CountableSkeleton.SolvedChargeContinuumWitness.passStopPassResistance_passChain` — the pass
  resistances are `2·(2bs/c)^n` (`c ≠ 0`).
* `CountableSkeleton.SolvedChargeContinuumWitness.eq_of_isSolvedCharge_of_le` — `c ≠ 0`,
  `bs ≥ 1`, `c ≤ 2bs`: any two solved charges are equal.
* `CountableSkeleton.SolvedChargeContinuumWitness.chargedLfp_eq_gfp_iff` — `c ≠ 0`, `bs ≥ 1`: the
  least and the greatest fixed points agree if and only if `c ≤ 2bs`.

## Modeling decisions

* The grammar, charge and shares are `passChain bs`, `passCharge c` and `halfShares` of
  `PricedGrammars.Witness.CountableSolvedChargeContinuumWitness`; the uniqueness is read off the
  general chain bound `CountableSkeleton.IsSolvedCharge.eq_of_not_summable_passStopPassResistance`.
* "Unique" is stated two ways: any two solved charges are equal, and the least fixed point equals
  the greatest.

## Scope

This module is a witness: one hand-built family of chain grammars, with no charge floor; nothing
here is a result about every admissible grammar. Non-uniqueness above the threshold is read from
`CountableSkeleton.SolvedChargeContinuumWitness.chargedLfp_ne_gfp`.

## Tags

witness, countable skeleton, chain grammar, solved charge, uniqueness, threshold
-/

@[expose] public section

noncomputable section

open Finset

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace SolvedChargeContinuumWitness

variable {c : ℝ≥0} {bs : ℕ}

/-- **The pass resistances of the chain**: `ρ_n = 2·(2bs/c)^n`, for `c ≠ 0`. Here the pass of `R_n`
references `R_{n+1}` `bs` times and is charged `c^{−n}`, the stop is charged `1`, and the shares are
equal. -/
theorem passStopPassResistance_passChain (hc : c ≠ 0) (n : ℕ) :
    passStopPassResistance (fun _ b => bs * b.toNat) (passCharge c) halfShares n =
      2 * (2 * bs / (c : ℝ)) ^ n := by
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  unfold passStopPassResistance passStopShareProduct
  simp only [passCharge, halfShares, if_true, Bool.toNat_true, mul_one, Finset.prod_const,
    Finset.card_range, ENNReal.toReal_inv, ENNReal.toReal_ofNat, NNReal.coe_pow,
    NNReal.coe_inv]
  rcases Nat.eq_zero_or_pos bs with rfl | hbs
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · simp [zero_pow hn.ne']
  · have hb : (bs : ℝ) ≠ 0 := by exact_mod_cast hbs.ne'
    field_simp
    rw [← mul_pow]
    congr 1
    field_simp

/-- **One solved charge up to `c = 2bs`**: when `0 < c ≤ 2bs` (`bs ≥ 1`), any two solved charges of
the chain are equal. Here the pass of `R_n` references `R_{n+1}` `bs` times and is charged `c^{−n}`,
the stop is charged `1`, and the shares are equal. -/
theorem eq_of_isSolvedCharge_of_le (hc : c ≠ 0) (hbs : bs ≠ 0) (hcb : c ≤ 2 * bs)
    {x x' : ℕ → ℝ≥0∞} (hx : (passChain bs).IsSolvedCharge (passCharge c) halfShares x)
    (hx' : (passChain bs).IsSolvedCharge (passCharge c) halfShares x') : x = x' := by
  have hcpos : (0 : ℝ) < c := by exact_mod_cast pos_iff_ne_zero.mpr hc
  have hcr : (c : ℝ) ≤ 2 * bs := by exact_mod_cast hcb
  have hge : ∀ n, 2 ≤ passStopPassResistance (fun _ b => bs * b.toNat) (passCharge c)
      halfShares n := fun n => by
    rw [passStopPassResistance_passChain hc n]
    have : 1 ≤ 2 * bs / (c : ℝ) := by rw [le_div_iff₀ hcpos]; linarith
    nlinarith [one_le_pow₀ (n := n) this]
  have hs : ¬ Summable (passStopPassResistance (fun _ b => bs * b.toNat) (passCharge c)
      halfShares) := fun h => by
    obtain ⟨n, hn⟩ := (h.tendsto_atTop_zero.eventually (gt_mem_nhds two_pos)).exists
    linarith [hge n]
  exact IsSolvedCharge.eq_of_not_summable_passStopPassResistance (by simp) (by simp [hbs])
    (passCharge_pos hc) halfShares_pos_ne_top hs hx hx'

/-- **Unique exactly up to `c = 2bs`**: for `c > 0` and `bs ≥ 1`, the least fixed point of the chain
equals its greatest fixed point if and only if `c ≤ 2bs`. Here the pass of `R_n` references
`R_{n+1}` `bs` times and is charged `c^{−n}`, the stop is charged `1`, and the shares are equal. -/
theorem chargedLfp_eq_gfp_iff (hc : c ≠ 0) (hbs : bs ≠ 0) :
    (passChain bs).chargedLfp (passCharge c) halfShares =
        ((passChain bs).chargedPhiAtShares (passCharge c) halfShares).gfp ↔ c ≤ 2 * bs := by
  constructor
  · intro h
    by_contra hlt
    exact chargedLfp_ne_gfp (not_le.mp hlt) hbs h
  · intro hcb
    exact eq_of_isSolvedCharge_of_le hc hbs hcb (isSolvedCharge_least hc)
      (isSolvedCharge_greatest hc)

end SolvedChargeContinuumWitness

end CountableSkeleton

end PricedGrammars
