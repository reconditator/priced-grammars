/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ChainCoreRuleSet
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Analysis.ENNRealTail
import PricedGrammars.Classical.NonnegKernel.RPositivity
import PricedGrammars.Countable.Chart
import PricedGrammars.Countable.FamilyOfALaw
import PricedGrammars.Countable.PassStopKeepShares
import PricedGrammars.Countable.PassStopRowProfiles

/-!
# Every proper row profile is the row profile of an exact chain profile

The pass/stop chain `R_n → a | ⟨R_{n+1}⟩` at the unit charge is the choice chain of the one rule
`R → t_k` (`k ≥ 0`) with the charge `k + 1` on `t_k`: inlined onto `{R_0}` its blocks are the paths
`t_k`, and a chain profile is read on the rule as its reduced profile at `{R_0}`. Here every proper
row profile, a strictly positive share vector `r` on the productions `t_k` with total one, is the
row profile of an exact chain profile: the exact read-off of the chain law whose pass rows are the
tail ratios of the priced law at `R`. With the converse direction
(`CountableSkeleton.isExactAt_iff_coreShareScale_passStop_eq_one`), among the chain profiles whose
priced law has row mass one at `{R_0}`, the exact ones are exactly those with a proper row profile.

## Main results

* `CountableSkeleton.exists_isExactProfile_reducedProfile_passStop_eq` — for every strictly
  positive share vector `r` on `ℕ` with total one there is an exact share profile of the chain at
  the unit charge whose reduced profile at `{R_0}`, read at its solved charge, is `r` on the
  blocks `t_k`.
* `CountableSkeleton.exact_chain_profiles_eq_proper_row_profiles` — the two directions together.

## Modeling decisions

* The row profile of a chain profile `m` at a solved charge `x` is the reduced profile
  `CountableSkeleton.reducedProfile` at `{R_0}`, read along
  `CountableSkeleton.passStopBlockEquiv`; the solved charge used is the least one,
  `CountableSkeleton.chargedLfp`.
* The exact chain profile is built as the exact read-off (`CountableSkeleton.chartInv`) of a
  given chain law: the law whose pass row at `R_n` is the ratio of consecutive tails of the priced
  law `Q(t_k) = r_k·X/(k+1)` at `R`, `X = (Σ_k r_k/(k+1))⁻¹`. Nothing is formed from a law by
  editing it: the share profile is the read-off the chart inverts.

## Scope

Only strictly positive row profiles are treated. The correspondence of chain profiles with pairs
(law, harmonic ray) is not stated here.

## Tags

countable skeleton, chain grammar, choice chain, reduced profile, exact profile, chart
-/

@[expose] public section

noncomputable section

open Finset

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

open ENNReal (tsum_nat_add_ne_zero_of_pos tsum_nat_add_ne_top) in
/-- **Every proper row profile is the row profile of an exact chain profile.** For a strictly
positive share vector `r` on `ℕ` with total one there is an exact share profile of the pass/stop
chain at the unit charge whose reduced profile at `{R_0}`, at its solved charge, is `r` on the
blocks `t_k`. -/
theorem exists_isExactProfile_reducedProfile_passStop_eq (r : ℕ → ℝ≥0∞) (hr : ∀ k, 0 < r k)
    (hsum : ∑' k, r k = 1) :
    ∃ m, passStop.IsShareProfile m ∧
      passStop.IsExactProfile passStop.unitCharge m ∧
      ∀ j, passStop.reducedProfile passStop.unitCharge m (passStop.chargedLfp passStop.unitCharge m)
        {0} ⟨0, Set.mem_singleton 0⟩ (passStopBlockEquiv 0 j) = r j := by
  classical
  set C := chain (fun _ : ℕ => Bool) fun _ b => b.toNat with hC
  set s := ∑' k : ℕ, r k / (k + 1) with hs_def
  have hk0 : ∀ k : ℕ, (k + 1 : ℝ≥0∞) ≠ 0 := fun k => by positivity
  have hktop : ∀ k : ℕ, (k + 1 : ℝ≥0∞) ≠ ⊤ := fun k => by simp
  have hs0 : s ≠ 0 :=
    (lt_of_lt_of_le (ENNReal.div_pos (hr 0).ne' (hktop 0)) (ENNReal.le_tsum 0)).ne'
  have hs1 : s ≤ 1 := hsum ▸ ENNReal.tsum_le_tsum fun k =>
    ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' (by simp))
  have hstop : s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hs1
  set X := s⁻¹ with hX
  have hX0 : X ≠ 0 := ENNReal.inv_ne_zero.mpr hstop
  have hXtop : X ≠ ⊤ := ENNReal.inv_ne_top.mpr hs0
  set q : ℕ → ℝ≥0∞ := fun k => r k * X / (k + 1) with hq_def
  have hq : ∀ k, 0 < q k := fun k => ENNReal.div_pos (mul_ne_zero (hr k).ne' hX0) (hktop k)
  have hqsum : ∑' k, q k = 1 := by
    have : ∀ k : ℕ, q k = X * (r k / (k + 1)) := fun k => by
      simp only [hq_def]
      rw [mul_comm, mul_div_assoc]
    simp_rw [this]
    rw [ENNReal.tsum_mul_left, ← hs_def, hX, ENNReal.inv_mul_cancel hs0 hstop]
  have hqtop : ∑' k, q k ≠ ⊤ := by rw [hqsum]; exact ENNReal.one_ne_top
  have hmom : ∑' k : ℕ, (k + 1 : ℝ≥0∞) * q k = X := by
    have : ∀ k : ℕ, (k + 1 : ℝ≥0∞) * q k = r k * X := fun k =>
      ENNReal.mul_div_cancel (hk0 k) (hktop k)
    simp_rw [this]
    rw [ENNReal.tsum_mul_right, hsum, one_mul]
  have hsp := isShareProfile_keepChainShares hq hqtop
  let Q : C.ProperLaw := ⟨hsp.isClosedShareProfile.toPMF⟩
  have hQ : Q.rows = keepChainShares q := rfl
  have hpos : IsPositiveLaw Q := fun n b => (hsp.1 n b).1
  have hmean : ∀ n, chainMean (fun _ b => b.toNat) Q.rows n = keepChainShares q n true := by
    intro n
    change ∑' b : Bool, Q.rows n b * (b.toNat : ℝ≥0∞) = _
    rw [tsum_bool]
    simp only [Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero, mul_one, mul_zero,
      zero_add]
    rfl
  have hdoor0 : C.expectedCharge C.unitCharge Q.rows 0 = X := by
    rw [expectedCharge_unitCharge, chain_expectedSize_apply]
    simp only [zero_add]
    refine (tsum_congr fun j => prod_congr rfl fun i _ => hmean i).trans ?_
    simp only [prod_keepChainShares_true hq hqtop, hqsum, div_one]
    rw [ENNReal.tsum_tsum_add, hmom]
  have hfin : C.HasFiniteExpectedCharge C.unitCharge Q.rows := by
    intro n
    induction n with
    | zero => rw [hdoor0]; exact hXtop
    | succ n ih =>
      intro h
      apply ih
      rw [chain_expectedCharge_eq, h, hmean, ENNReal.mul_top (hsp.1 n true).1.ne']
      exact add_top _
  have hfloor : C.HasChargeFloor C.unitCharge := ⟨1, one_pos, fun _ _ => le_rfl⟩
  refine ⟨C.chartInv C.unitCharge Q, isShareProfile_chartInv (fun _ _ => one_pos) hpos hfin,
    isExactProfile_chartInv hfloor hfin, fun j => ?_⟩
  have hpo : C.pricingOutput C.unitCharge (C.chartInv C.unitCharge Q)
      (C.chargedLfp C.unitCharge (C.chartInv C.unitCharge Q)) = keepChainShares q :=
    chart_chartInv hfloor hfin
  rw [reducedProfile_passStopBlockEquiv, hpo, chargedLfp_chartInv hfloor hfin, hdoor0,
    prod_keepChainShares_true hq hqtop, hqsum, div_one]
  have hT0 := tsum_nat_add_ne_zero_of_pos hq j
  have hTtop := tsum_nat_add_ne_top hqtop j
  simp only [keepChainShares, cond_false, unitCharge, ENNReal.coe_one, sum_const, card_range,
    nsmul_eq_mul, mul_one]
  rw [ENNReal.mul_div_cancel hT0 hTtop, mul_comm (q j), ENNReal.mul_div_cancel (hk0 j) (hktop j),
    ENNReal.mul_div_cancel_right hX0 hXtop]

/-- **The exact chain profiles are exactly the proper row profiles.** On the pass/stop chain: at a
positive charge, a share profile with positive pass shares and a solved charge whose priced law has
row mass one at `{R_0}`, the chain profile is exact iff its row profile is proper (share scale
one); and at the unit charge every strictly positive row profile of total one is the row profile
of an exact chain profile at its solved charge. -/
theorem exact_chain_profiles_eq_proper_row_profiles :
    (∀ {γ : ∀ n, passStop.Production n → ℝ≥0} {m : ∀ n, passStop.Production n → ℝ≥0∞}
      {x : ℕ → ℝ≥0∞},
      passStop.IsPositiveCharge γ →
      passStop.IsShareProfile m → (∀ n, 0 < m n true) →
      passStop.IsSolvedCharge γ m x →
      (∀ R : ({0} : Set ℕ), passStop.rowMass (passStop.pricingOutput γ m x) {0} R = 1) →
      (passStop.IsExactAt γ m x ↔ passStop.coreShareScale γ m x {0} ⟨0, Set.mem_singleton 0⟩ = 1)) ∧
    (∀ r : ℕ → ℝ≥0∞, (∀ k, 0 < r k) → ∑' k, r k = 1 →
      ∃ m, passStop.IsShareProfile m ∧
        passStop.IsExactProfile passStop.unitCharge m ∧
        ∀ j, passStop.reducedProfile passStop.unitCharge m
          (passStop.chargedLfp passStop.unitCharge m)
          {0} ⟨0, Set.mem_singleton 0⟩ (passStopBlockEquiv 0 j) = r j) :=
  ⟨fun hγ hm hpass hx hrm => isExactAt_iff_coreShareScale_passStop_eq_one hγ hm hpass hx hrm,
    exists_isExactProfile_reducedProfile_passStop_eq⟩

end CountableSkeleton

end PricedGrammars

end
