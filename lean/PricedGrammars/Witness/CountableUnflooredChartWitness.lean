/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Chart
public import PricedGrammars.Witness.CountableSolvedChargeContinuumWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.EscapeEquation
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.LeastFixedPoint
import PricedGrammars.Witness.CountableFloorPackageWitness
import PricedGrammars.Witness.CountableSolvedChargeContinuumFloorWitness

/-!
# The chart without a charge floor misses a law of finite expected charge

The pass/stop chain `R_n → a | ⟨R_{n+1}⟩` with `γ(a) = 1` and the passing production of `R_n`
charged `c^{−n}`, `c > 2`: every rule has two productions, both of positive charge, so there is a
charge floor within each rule and none over the rules. The law `P` priced from the equal shares at
their greatest fixed point `x^⊤` has finite expected charge at every rule, and it is the pricing
output of no share profile at its least fixed point.

The reason is that such a profile would have to stop with share at most `1/2` at every rule, since
its least fixed point is at least the expected charge `x^⊤` of `P`. Its passing shares are then at
least `1/2`, and its least fixed point decays like `c^{−n}`, while `x^⊤ ≥ 1`.

## Main results

* `gfpLaw_not_mem_image_chart` — `c > 2`: the law at the greatest fixed point has finite expected
  charge and is the chart of no share profile, exact or not.
* `image_chart_ne_and_not_surjOn` — `c > 2`: the image of the chart, the bijection on the exact
  profiles and the widened chart all fail on this chain, by surjectivity.

## Modeling decisions

* The chain, the charge and the greatest fixed point are those of
  `PricedGrammars.Witness.CountableSolvedChargeContinuumWitness`, in its namespace.
* A law of finite expected charge enters the image through its rows, as in
  `CountableSkeleton.image_chart`.

## Scope

This module is a witness: one hand-built chain at a charge without a floor. It shows that a charge
floor cannot be dropped from `CountableSkeleton.image_chart`, `CountableSkeleton.bijOn_chart` and
`CountableSkeleton.bijOn_chart_harmonicPart`, nor replaced there by a floor within each rule. Which
laws of finite expected charge are pricing outputs without a floor is not determined here.

## Tags

witness, countable skeleton, chain grammar, chart, charge floor, greatest fixed point
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace SolvedChargeContinuumWitness

/-- **A law of finite expected charge that no share profile prices** (`c > 2`, one reference in the
pass production): the law priced at the greatest fixed point of the equal shares is strictly
positive, of finite expected charge at every rule, and its rows are the chart of no share profile.
Here the grammar is the pass/stop chain, with `γ(a) = 1` and the passing production of `R_n` charged
`c^{−n}`. -/
theorem gfpLaw_not_mem_image_chart {c : ℝ≥0} (hc : 2 < c) :
    (isSolvedCharge_greatest (bs := 1) (lt_trans two_pos hc).ne').pricedLaw ∈
        (passChain 1).lawsOfFiniteExpectedCharge (passCharge c) ∧
      (isSolvedCharge_greatest (bs := 1) (lt_trans two_pos hc).ne').pricedLaw.rows ∉
        (passChain 1).chart (passCharge c) '' {m | (passChain 1).IsShareProfile m} := by
  have hc0 : c ≠ 0 := (lt_trans two_pos hc).ne'
  have hcr : (2 : ℝ) < c := by exact_mod_cast hc
  have hg := isSolvedCharge_greatest (bs := 1) hc0
  refine ⟨hg.pricedLaw_mem_lawsOfFiniteExpectedCharge isShareProfile_halfShares.1
    fun R => (isShareProfile_halfShares.2 R).le, ?_⟩
  rintro ⟨m, hm, hmQ⟩
  rw [IsSolvedCharge.pricedLaw_rows] at hmQ
  have hx : (passChain 1).IsSolvedCharge (passCharge c) m
      ((passChain 1).chargedLfp (passCharge c) m) :=
    isSolvedCharge_chargedLfp productive_passChain hm.1
      (hasPositiveRuleFloor_of_hasFiniteProductions (G := passChain 1)
        (fun _ => (inferInstance : Finite Bool)) (γ := passCharge c)
        (fun n b => passCharge_pos hc0 n b) fun n b => (hm.1 n b).2)
  -- the least fixed point of `m` lies above the expected charge of the law, the greatest fixed
  -- point of the equal shares
  have hge : ((passChain 1).chargedPhiAtShares (passCharge c) halfShares).gfp ≤
      (passChain 1).chargedLfp (passCharge c) m := by
    have h := hx.expectedCharge_add_harmonicPart hm.isClosedShareProfile
    change (passChain 1).expectedCharge (passCharge c)
      ((passChain 1).chart (passCharge c) m) + _ = _ at h
    rw [hmQ, expectedCharge_pricingOutput hg] at h
    exact fun n => (le_self_add).trans_eq (congrFun h n)
  -- so its stopping shares are at most `1/2`, its passing shares at least `1/2`
  have hf : ∀ n, m n false ≤ 2⁻¹ := fun n => by
    have h := congrFun (congrFun hmQ n) false
    rw [pricingOutput_false, chart_apply, chain_pricingOutput_apply] at h
    simp only [passCharge, Bool.false_eq_true, if_false, Bool.toNat_false, mul_zero,
      Nat.cast_zero, zero_mul, add_zero, ENNReal.coe_one, div_one] at h
    have h2 : m n false * (passChain 1).chargedLfp (passCharge c) m n ≤
        2⁻¹ * (passChain 1).chargedLfp (passCharge c) m n :=
      h.trans_le (by gcongr; exact hge n)
    exact (ENNReal.mul_le_mul_iff_left (hx.pos n).ne' (hx.ne_top n)).mp h2
  have ht : ∀ n, 2⁻¹ ≤ m n true := fun n => by
    by_contra hlt
    have h1 : ∑' b : Bool, m n b = 1 := hm.2 n
    rw [tsum_bool] at h1
    have := ENNReal.add_lt_add_of_le_of_lt
      (ne_top_of_le_ne_top (by simp) (hf n)) (hf n) (not_le.mp hlt)
    rw [h1, ENNReal.inv_two_add_inv_two] at this
    exact lt_irrefl _ this
  -- hence the least fixed point decays like `c^{-n}`
  set K : ℝ := 2 * c / (c - 2) with hK
  have hK0 : 0 < K := div_pos (by positivity) (by linarith)
  have hle : ∀ n, (passChain 1).chargedLfp (passCharge c) m n ≤
      ENNReal.ofReal (K * ((c : ℝ)⁻¹) ^ n) := by
    refine OrderHom.lfp_le (a := fun k => ENNReal.ofReal (K * ((c : ℝ)⁻¹) ^ k)) _ (fun n => ?_)
    rw [chain_chargedPhiAtShares_apply, chainPricingStep]
    have hD : ((passCharge c n true : ℝ≥0) : ℝ≥0∞) + ((1 * true.toNat : ℕ) : ℝ≥0∞) *
        ENNReal.ofReal (K * ((c : ℝ)⁻¹) ^ (n + 1)) =
        ENNReal.ofReal (((c : ℝ)⁻¹) ^ n + K * ((c : ℝ)⁻¹) ^ (n + 1)) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      · rw [← ENNReal.ofReal_coe_nnreal]
        simp [passCharge]
      · simp
    have hstep : 2⁻¹ / ENNReal.ofReal (((c : ℝ)⁻¹) ^ n + K * ((c : ℝ)⁻¹) ^ (n + 1)) ≤
        ∑' b : Bool, m n b / ((passCharge c n b : ℝ≥0∞) + ((1 * b.toNat : ℕ) : ℝ≥0∞) *
          ENNReal.ofReal (K * ((c : ℝ)⁻¹) ^ (n + 1))) := by
      refine le_trans ?_ (ENNReal.le_tsum true)
      rw [hD]
      exact ENNReal.div_le_div_right (ht n) _
    refine (ENNReal.inv_le_inv.mpr hstep).trans_eq ?_
    rw [ENNReal.inv_div (Or.inl ENNReal.ofReal_ne_top) (Or.inr (by simp)), div_eq_mul_inv, inv_inv,
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h2 : (c : ℝ) - 2 ≠ 0 := by linarith
    have h3 : (c : ℝ) ≠ 0 := by positivity
    rw [pow_succ, hK]
    field_simp
    ring
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos one_pos hK0)
    (inv_lt_one_of_one_lt₀ (by linarith : (1 : ℝ) < c))
  have h1 := ((le_gfp (bs := 1) hc0 one_ne_zero n).trans (hge n)).trans (hle n)
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  rw [lt_div_iff₀ hK0] at hn
  norm_num at h1
  norm_num at hn
  linarith [mul_comm K ((c : ℝ) ^ n)⁻¹]

/-- **A charge floor is needed for the chart, over the rules and not only within each** (`c > 2`,
one reference in the pass production): on the pass/stop chain, productive, at a positive charge with
a floor within each rule and none over the rules, the image of the share profiles is not the set of
the laws of finite expected charge, and neither the chart on the exact profiles nor the widened
chart reaches every law it should. Here `γ(a) = 1` and the passing production of `R_n` is charged
`c^{−n}`. -/
theorem image_chart_ne_and_not_surjOn {c : ℝ≥0} (hc : 2 < c) :
    (passChain 1).Productive ∧ (passChain 1).HasPerRuleChargeFloor (passCharge c) ∧
    ¬ (passChain 1).HasChargeFloor (passCharge c) ∧
    (passChain 1).chart (passCharge c) '' {m | (passChain 1).IsShareProfile m} ≠
      ProperLaw.rows '' (passChain 1).lawsOfFiniteExpectedCharge (passCharge c) ∧
    ¬ Set.SurjOn ((passChain 1).chart (passCharge c))
      {m | (passChain 1).IsShareProfile m ∧ (passChain 1).IsExactProfile (passCharge c) m}
      (ProperLaw.rows '' (passChain 1).lawsOfFiniteExpectedCharge (passCharge c)) ∧
    ¬ Set.SurjOn (fun m => ((passChain 1).chart (passCharge c) m,
        (passChain 1).harmonicPart (passCharge c) m ((passChain 1).chargedLfp (passCharge c) m)))
      {m | (passChain 1).IsShareProfile m}
      {Ph | (∃ Q ∈ (passChain 1).lawsOfFiniteExpectedCharge (passCharge c), Q.rows = Ph.1) ∧
        (∀ R, Ph.2 R ≠ ⊤) ∧ ((passChain 1).meanMatrix Ph.1).IsHarmonic Ph.2} := by
  obtain ⟨hmem, hnot⟩ := gfpLaw_not_mem_image_chart hc
  refine ⟨productive_passChain, hasPerRuleChargeFloor_passCharge c (lt_trans two_pos hc).ne',
    not_hasChargeFloor (one_lt_two.trans hc) 1, fun h => hnot (h ▸ ⟨_, hmem, rfl⟩), fun h => ?_,
    fun h => ?_⟩
  · obtain ⟨m, hm, hmQ⟩ := h ⟨_, hmem, rfl⟩
    exact hnot ⟨m, hm.1, hmQ⟩
  · obtain ⟨m, hm, hmQ⟩ := h (a := (_, 0)) ⟨⟨_, hmem, rfl⟩, by simp, by
      funext R
      simp [NonnegKernel.smul_apply]⟩
    exact hnot ⟨m, hm, congrArg Prod.fst hmQ⟩

end SolvedChargeContinuumWitness

end CountableSkeleton

end PricedGrammars
