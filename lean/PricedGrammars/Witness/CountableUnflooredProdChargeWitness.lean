/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableLeastFixedPointWitness
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.ShareWithoutProbability
import PricedGrammars.Witness.CountableLostRowMassWitness

/-!
# Without a charge floor, share without probability at a bounded production charge

On the one-rule skeleton `R → a_1 | a_2 | …` with every production terminal
(`CountableSkeleton.LeastFixedPointWitness.terminalSkeleton`, production `k` is `a_{k+1}`), the
charge `γ(k) = 1` at even `k` and `γ(k) = 1/(k + 1)` at odd `k` is positive and has no floor. The
closed share profiles `sp_t` with share `1/2` at `k = 2t` and `1/2` at `k = 2t + 1` have solved
charges `x_t(R) = (1/2 + (t + 1))⁻¹ → 0`, so the output probability `x_t(R)/2` of the production
`2t` tends to zero while its share stays `1/2` and its production charge stays `1`. So the floor of
`CountableSkeleton.tendsto_prodCharge_atTop_of_tendsto_pricingOutput_zero` cannot be dropped.

## Main definitions

* `CountableSkeleton.LeastFixedPointWitness.vanishingCharge` — the charge, `1` at even indices
  and `1/(k + 1)` at odd ones.
* `CountableSkeleton.LeastFixedPointWitness.evenOddShares` — the shares `sp_t`.

## Main results

* `CountableSkeleton.LeastFixedPointWitness.unflooredProdCharge_witness` — the charge is positive
  and has no floor; every `sp_t` is a closed share profile and `chargedLfp` at it is a
  solved charge; the share of the production `2t` is `1/2`; its output probability tends to `0`;
  its production charge is `1` at every `t`.

## Modeling decisions

* The sequence of productions is `p_t = 2t`; the productions `2t + 1` carry the vanishing
  charge.
* The absence of a floor is derived from the floored statement: a floor would force the production
  charges to infinity.

## Scope

This module is a witness: one hand-built skeleton; nothing here is a result about every
admissible grammar.

## Tags

witness, countable skeleton, infinitely many productions, charge floor, share without probability
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace LeastFixedPointWitness

/-- **The vanishing charge**: `1` at even indices and `1/(k + 1)` at an odd index `k`, on the
productions of `R → a_1 | a_2 | …`. -/
def vanishingCharge : ∀ R, terminalSkeleton.Production R → ℝ≥0 := fun _ (k : ℕ) =>
  if Even k then 1 else ((k : ℝ≥0) + 1)⁻¹

/-- **The shares `sp_t`**: `1/2` at the index `2t` and `1/2` at the index `2t + 1`, on the
productions of `R → a_1 | a_2 | …`. -/
def evenOddShares (t : ℕ) : ∀ R, terminalSkeleton.Production R → ℝ≥0∞ := fun _ (k : ℕ) =>
  if k = 2 * t then 2⁻¹ else if k = 2 * t + 1 then 2⁻¹ else 0

theorem tsum_evenOddShares_div (t : ℕ) (γ : ∀ R, terminalSkeleton.Production R → ℝ≥0) :
    ∑' k, evenOddShares t () k / (γ () k : ℝ≥0∞) =
      2⁻¹ / (γ () (2 * t : ℕ) : ℝ≥0∞) + 2⁻¹ / (γ () (2 * t + 1 : ℕ) : ℝ≥0∞) := by
  rw [tsum_eq_sum (s := {2 * t, 2 * t + 1}) fun k hk => ?_]
  · rw [Finset.sum_pair (Nat.lt_succ_self _).ne]
    simp [evenOddShares]
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [evenOddShares, hk.1, hk.2]

/-- The solved charge of `sp_t` at the vanishing charge: `(1/2 + (t + 1))⁻¹`. Here the grammar is
`R → a_1 | a_2 | …`, every production terminal. -/
theorem chargedLfp_vanishing_evenOddShares (t : ℕ) :
    terminalSkeleton.chargedLfp vanishingCharge (evenOddShares t) () =
      (2⁻¹ + ((t : ℝ≥0∞) + 1))⁻¹ := by
  have heven : ((vanishingCharge () (2 * t : ℕ) : ℝ≥0) : ℝ≥0∞) = 1 := by
    simp [vanishingCharge]
  have hodd : ((vanishingCharge () (2 * t + 1 : ℕ) : ℝ≥0) : ℝ≥0∞) = (2 * ((t : ℝ≥0∞) + 1))⁻¹ := by
    simp only [vanishingCharge, Nat.not_even_two_mul_add_one, if_false]
    rw [ENNReal.coe_inv (by positivity)]
    congr 1
    push_cast
    ring
  rw [chargedLfp_terminalSkeleton, tsum_evenOddShares_div, heven, hodd, div_one,
    div_eq_mul_inv, inv_inv, ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
    one_mul]

/-- **The witness that the floor is needed**: the vanishing charge is positive and has no floor;
every `sp_t` is a closed share profile with a solved charge; the production `2t` has share `1/2`,
output probability tending to `0`, and production charge `1` at every `t`. Here the grammar is
`R → a_1 | a_2 | …`, every production terminal. -/
theorem unflooredProdCharge_witness :
    (∀ k, 0 < vanishingCharge () k) ∧ ¬ terminalSkeleton.HasChargeFloor vanishingCharge ∧
      (∀ t, terminalSkeleton.IsClosedShareProfile (evenOddShares t)) ∧
      (∀ t, terminalSkeleton.IsSolvedCharge vanishingCharge (evenOddShares t)
        (terminalSkeleton.chargedLfp vanishingCharge (evenOddShares t))) ∧
      (∀ t, evenOddShares t () (2 * t : ℕ) = 2⁻¹) ∧
      Tendsto (fun t => terminalSkeleton.pricingOutput vanishingCharge (evenOddShares t)
        (terminalSkeleton.chargedLfp vanishingCharge (evenOddShares t)) () (2 * t : ℕ))
        atTop (𝓝 0) ∧
      ∀ t, terminalSkeleton.prodCharge (R := ()) vanishingCharge
        (terminalSkeleton.chargedLfp vanishingCharge (evenOddShares t)) (2 * t : ℕ) = 1 := by
  set x := fun t => terminalSkeleton.chargedLfp vanishingCharge (evenOddShares t)
  have hx : ∀ t, x t () = (2⁻¹ + ((t : ℝ≥0∞) + 1))⁻¹ := chargedLfp_vanishing_evenOddShares
  have hpos : ∀ k, 0 < vanishingCharge () k := fun k => by
    unfold vanishingCharge; split_ifs <;> positivity
  have hclosed : ∀ t, terminalSkeleton.IsClosedShareProfile (evenOddShares t) := fun t R => by
    have h := tsum_evenOddShares_div t terminalSkeleton.unitCharge
    simp only [unitCharge, ENNReal.coe_one, div_one] at h
    rw [shareScale_apply]
    exact h.trans ENNReal.inv_two_add_inv_two
  have hsolved : ∀ t, terminalSkeleton.IsSolvedCharge vanishingCharge (evenOddShares t) (x t) :=
    fun t => ⟨fun _ => by simp [hx], fun _ => by simp [hx],
      chargedPhiAtShares_chargedLfp _ _⟩
  have hprice : ∀ t, terminalSkeleton.prodCharge (R := ()) vanishingCharge (x t) (2 * t : ℕ) = 1 :=
      fun t => by
    rw [prodCharge_terminalSkeleton]
    simp [vanishingCharge]
  have hshare : ∀ t, evenOddShares t () (2 * t : ℕ) = 2⁻¹ := fun t => by simp [evenOddShares]
  have hP : Tendsto (fun t => terminalSkeleton.pricingOutput vanishingCharge (evenOddShares t) (x t)
      ()
      (2 * t : ℕ)) atTop (𝓝 0) := by
    have hden : Tendsto (fun t : ℕ => 2⁻¹ + ((t : ℝ≥0∞) + 1)) atTop (𝓝 ⊤) := by
      refine tendsto_nhds_top_mono ?_ (Eventually.of_forall fun t => le_add_self)
      exact (ENNReal.tendsto_nat_nhds_top.comp (tendsto_add_atTop_nat 1)).congr fun t => by simp
    have h := ENNReal.Tendsto.const_mul (tendsto_inv_iff.2 hden)
      (a := 2⁻¹) (Or.inr (by simp))
    rw [ENNReal.inv_top, mul_zero] at h
    refine h.congr fun t => ?_
    rw [pricingOutput_apply, hprice, hshare, hx, div_one]
  refine ⟨hpos, fun ⟨c, hc0, hc⟩ => ?_, hclosed, hsolved, hshare, hP, hprice⟩
  have htop := tendsto_prodCharge_atTop_of_tendsto_pricingOutput_zero (G := terminalSkeleton)
    (R := ()) (p := fun t => (2 * t : ℕ)) (a := 2⁻¹) hc0 (by norm_num) (fun _ q => hc () q)
    (fun t => congrFun (hsolved t).fixed ()) (fun t => (hclosed t ()).le)
    (fun t => by simp [hshare]) hP
  simp only [hprice] at htop
  exact ENNReal.one_ne_top (tendsto_nhds_unique tendsto_const_nhds htop)

end LeastFixedPointWitness

end CountableSkeleton

end PricedGrammars
