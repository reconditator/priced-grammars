/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Chart
public import PricedGrammars.Witness.CountableChainWitness
import PricedGrammars.Countable.FamilyOfALaw
import PricedGrammars.Witness.CountableInexactChainSpineWitness

/-!
# The profiles that price one law need not form a convex set

On the pass/stop chain `R_n → a | ⟨R_{n+1}⟩` at the unit charge two profiles price the law
`(1/2, 1/2)`: its exact read-off, with the share `1/4` on `a` at every rule, and the inexact profile
with the share `1/(2(2 + 2^n))` on `a` at `R_n`. Their average has the shares `5/24` and `3/16` on
`a` at `R_0` and `R_1`. If it priced the law, the solved charge would be `12/5` at `R_0`, so `14/5`
at `R_1` by the pass production of `R_0`, and `8/3` at `R_1` by the terminal one. So the fibre of
the widened chart over a law, a cone in the harmonic coordinate, is not convex in the shares.

## Main results

* `CountableSkeleton.WidenedFibreConvexityWitness.chart_average_ne` — the average of the two
  profiles does not price the law `(1/2, 1/2)`.
* `CountableSkeleton.WidenedFibreConvexityWitness.not_convex_fibre` — the profiles that price that
  law are not a convex set.

## Modeling decisions

* The chain, the inexact profile and the law are `CountableSkeleton.passStop`,
  `CountableSkeleton.InexactChainWitness.shares` and
  `CountableSkeleton.InexactChainWitness.halfLaw`; "price" is `CountableSkeleton.chart` at the unit
  charge, the pricing output at the least fixed point. Convexity is `Convex` over `[0, ∞]` in the
  functions on productions.

## Scope

* A witness: one chain, one law, one pair of profiles. In the coordinate `𝔥` of the widened chart
  the fibre is the cone of finite nonnegative harmonic functions of the law
  (`CountableSkeleton.harmonicPart_fibre_eq_of_hasChargeFloor`), which is convex.

## Tags

witness, countable skeleton, widened chart, fibre, convexity
-/

@[expose] public section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace WidenedFibreConvexityWitness

open InexactChainWitness InexactChainSpineWitness

/-- The average of the exact read-off of the law `(1/2, 1/2)` at the unit charge and the inexact
profile, on the pass/stop chain. -/
noncomputable def average : ∀ n, passStop.Production n → ℝ≥0∞ :=
  (2⁻¹ : ℝ≥0∞) • passStop.chartInv passStop.unitCharge halfLaw + (2⁻¹ : ℝ≥0∞) • shares

/-- Both profiles price the law `(1/2, 1/2)`. Here the grammar is the pass/stop chain, the charge
the unit charge, and the two profiles are the exact read-off of the law and the inexact profile. -/
theorem chart_eq :
    passStop.chart passStop.unitCharge (passStop.chartInv passStop.unitCharge halfLaw) =
      halfLaw.rows ∧ passStop.chart passStop.unitCharge shares = halfLaw.rows :=
  ⟨chart_chartInv passStop.hasChargeFloor_unitCharge fun n => by
    rw [expectedCharge_halfLaw]
    exact ENNReal.ofNat_ne_top, pricingOutput_chargedLfp⟩

/-- The shares of the average of the exact read-off of the law `(1/2, 1/2)` at the unit charge and
the inexact profile, on the pass/stop chain: `5/24` on `a` and `19/24` on the pass at `R_0`, `3/16`
on `a` at `R_1`. -/
theorem toReal_average : (average 0 false).toReal = 5 / 24 ∧ (average 0 true).toReal = 19 / 24 ∧
    (average 1 false).toReal = 3 / 16 := by
  have hs1 : shares 1 false = 8⁻¹ := by
    simp only [shares, Bool.false_eq_true, if_false, pow_one]
    norm_num
  simp only [average, Pi.add_apply, Pi.smul_apply, smul_eq_mul, (chartInv_halfLaw 0).1,
    (chartInv_halfLaw 0).2, (chartInv_halfLaw 1).1, shares_zero.1, shares_zero.2, hs1]
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_div, ENNReal.toReal_ofNat]
    norm_num

/-- **The average of the exact read-off of the law `(1/2, 1/2)` and the inexact profile does not
price the law**, on the pass/stop chain at the unit charge. -/
theorem chart_average_ne : passStop.chart passStop.unitCharge average ≠ halfLaw.rows := by
  intro h
  set x := passStop.chargedLfp passStop.unitCharge average with hx
  have hrow : ∀ n b, average n b * x n / (1 + (b.toNat : ℝ≥0∞) * x (n + 1)) = 2⁻¹ := fun n b => by
    have hb := congrFun (congrFun h n) b
    rw [chart, chain_pricingOutput_apply, halfLaw_rows] at hb
    simpa [unitCharge] using hb
  have hreal : ∀ n b, (average n b).toReal * (x n).toReal =
      2⁻¹ * (1 + (b.toNat : ℝ≥0∞) * x (n + 1)).toReal := fun n b => by
    have hb := congrArg ENNReal.toReal (hrow n b)
    rw [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat] at hb
    have hne : (1 + (b.toNat : ℝ≥0∞) * x (n + 1)).toReal ≠ 0 := fun h0 => by
      rw [h0, div_zero] at hb
      norm_num at hb
    rwa [div_eq_iff hne] at hb
  obtain ⟨h1, h2, h3⟩ := toReal_average
  have e1 := hreal 0 false
  have e2 := hreal 0 true
  have e3 := hreal 1 false
  have hxt : x 1 ≠ ⊤ := fun ht => by
    have h0 := hrow 0 true
    simp only [Bool.toNat_true, Nat.cast_one, one_mul, zero_add, ht, add_top, ENNReal.div_top] at h0
    exact ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top h0.symm
  rw [h1] at e1
  rw [h2] at e2
  rw [h3] at e3
  simp only [Bool.toNat_true, Nat.cast_one, one_mul, zero_add] at e2
  rw [ENNReal.toReal_add ENNReal.one_ne_top hxt] at e2
  simp at e1 e2 e3
  linarith

/-- **The fibre over the law `(1/2, 1/2)` is not convex in the shares**: on the pass/stop chain at
the unit charge the share profiles that price it are not a convex set. -/
theorem not_convex_fibre :
    ¬ Convex ℝ≥0∞ {sp : ∀ n, passStop.Production n → ℝ≥0∞ |
      passStop.IsShareProfile sp ∧ passStop.chart passStop.unitCharge sp = halfLaw.rows} := by
  intro h
  have hinv : passStop.IsShareProfile (passStop.chartInv passStop.unitCharge halfLaw) :=
    isShareProfile_chartInv passStop.isPositiveCharge_unitCharge
      isPositiveLaw_halfLaw fun n => by
        rw [expectedCharge_halfLaw]
        exact ENNReal.ofNat_ne_top
  exact chart_average_ne (h ⟨hinv, chart_eq.1⟩ ⟨isShareProfile_shares, chart_eq.2⟩
    (zero_le : (0 : ℝ≥0∞) ≤ 2⁻¹) (zero_le : (0 : ℝ≥0∞) ≤ 2⁻¹) ENNReal.inv_two_add_inv_two).2

end WidenedFibreConvexityWitness

end CountableSkeleton

end PricedGrammars
