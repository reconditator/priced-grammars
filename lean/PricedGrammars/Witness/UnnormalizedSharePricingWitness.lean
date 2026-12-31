/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.PricingOutput
import PricedGrammars.ChargedOperator.ChargedSolveDynamics
import PricedGrammars.Classical.NonnegMatrix.SpectralRadius

/-!
# Two skeletons where the unnormalised shares sum above the out-degree

The charged operator at shares `Φ_{γ,m}(x)(R) = n_R / Σ_p m_p·γ_x(p)⁻¹` has, at a positive charge
and a share vector (`Σ_p m_p = n_R`), a nonnegative fixed point exactly on productive skeletons
(`ChargedSolveDynamics.exists_isNonnegFixedPoint_iff_and_unique`), and its pricing output at that
point is subcritical (`UnnormalizedSharePricing.isSubcriticalLaw_pricingOutput`). Neither survives
once the unnormalised shares sum above the out-degree. Two one-rule skeletons show it: they guard
the hypothesis `hsub` (unnormalised shares summing to at most the out-degree) of
`UnnormalizedSharePricing.isSubcriticalLaw_pricingOutput`.

* `UnnormalizedSharePricingWitness.selfLoop`, the rule `R → ⟨R⟩` (a self-loop of the dependency
  graph) with the unnormalised share `2`: the skeleton is not productive, yet `Φ(x) = (γ + x)/2` has
  the fixed point `γ` (the charge of the single production) and every fair iteration from `0`
  converges to it.
* `UnnormalizedSharePricingWitness.overweight`, the rule `R → ε | ⟨R⟩⟨R⟩` with unnormalised shares
  `(1, 4)` and the unit charge: the skeleton is productive, the fixed point is `(√17 − 1)/4` (the
  positive root of `2x² + x − 2`), and the mean matrix of the pricing output, a single entry `4Γ̄/(1
  + 2Γ̄) ≈ 1.219`, exceeds one, so the output is not subcritical.

## Main results

* `UnnormalizedSharePricingWitness.selfLoop_not_productive`,
  `UnnormalizedSharePricingWitness.selfLoop_isUnnormalizedShares_two`,
  `UnnormalizedSharePricingWitness.selfLoop_not_isShareVector_two`,
  `UnnormalizedSharePricingWitness.selfLoop_isNonnegFixedPoint`,
  `UnnormalizedSharePricingWitness.selfLoop_tendsto_chargedIter` — the first skeleton: not
  productive, unnormalised shares `2` that are not a share vector, fixed point `γ`, convergence of
  every fair iteration.
* `UnnormalizedSharePricingWitness.overweight_productive`,
  `UnnormalizedSharePricingWitness.overweight_isNonnegFixedPoint`,
  `UnnormalizedSharePricingWitness.overweight_meanMat`,
  `UnnormalizedSharePricingWitness.overweight_isUnnormalizedShares`,
  `UnnormalizedSharePricingWitness.overweight_not_isShareVector`,
  `UnnormalizedSharePricingWitness.overweight_not_isSubcriticalLaw` — the second skeleton:
  productive, unnormalised shares `(1, 4)` that are not a share vector, fixed point `(√17 − 1)/4`,
  mean offspring above one, output not subcritical.

## Modeling decisions

* **Skeletons on `Unit`.** Each has one rule; productions are indexed by `Fin 1` and `Fin 2`
  (in `overweight`, production `0` references nothing and production `1` references the rule
  twice). The `cost` field is identically `0` and is never read: the charge is an argument.
* **Convergence is the general theorem.** The iteration of `selfLoop` converges by
  `ChargedSolveDynamics.tendsto_chargedIter`, which needs only a positive charge, unnormalised
  shares (`Skeleton.IsUnnormalizedShares`, positive), a nonnegative fixed point and a nonnegative
  start; no contraction estimate is computed.
* **Supercriticality through a diagonal entry.** For an entrywise nonnegative matrix the spectral
  radius is at least every diagonal entry (`Matrix.le_spectralRadius_apply_diag`); the single entry
  of the mean matrix exceeds one.

## Scope

Facts about two concrete skeletons only, at the stated unnormalised shares (and, for `overweight`,
the unit charge). They serve as witnesses that the share normalisation cannot be dropped from the
existence criterion or from subcriticality of the output. Nothing general is claimed here.

## Tags

witness, unnormalised shares, share vector, productivity, subcriticality, fixed point
-/

@[expose] public section

open Filter Topology Matrix
open scoped BigOperators

namespace PricedGrammars

namespace UnnormalizedSharePricingWitness

open Skeleton

/-! ### One rule referencing itself -/

/-- The skeleton with one rule and one production referencing the rule once. -/
@[reducible] def selfLoop : Skeleton Unit where
  Production _ := Fin 1
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ _ _ := 1
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **`selfLoop` is not productive**: its only production references the rule itself. -/
theorem selfLoop_not_isProductive (R : Unit) : ¬ selfLoop.IsProductive R := by
  intro h
  induction h with
  | step _ _ ih => exact ih () one_ne_zero

/-- **The fixed point of `selfLoop` at the unnormalised share `2`** is the charge of its production:
`Φ(x) = (γ + x)/2` fixes `γ`. Here `γ` is a positive charge. -/
theorem selfLoop_isNonnegFixedPoint (γ : selfLoop.ProdFun) (hγ :
    selfLoop.IsPositiveCharge γ) :
    selfLoop.IsNonnegFixedPoint γ (fun _ _ => 2) (fun _ => γ () 0) := by
  refine ⟨fun _ => (hγ () 0).le, fun R => ?_⟩
  rw [chargedPhiAtShares_apply]
  simp only [n, Fintype.card_unique, Nat.cast_one, Finset.univ_unique, Fin.default_eq_zero,
    Fin.isValue, prodCharge, PUnit.default_eq_unit, one_mul, Finset.sum_const,
        Finset.card_singleton,
    one_smul, Finset.sum_singleton, one_div, _root_.mul_inv_rev, inv_inv]
  cases R
  ring

/-- **`selfLoop` is not productive** as a skeleton: its one rule is not productive. -/
theorem selfLoop_not_productive : ¬ selfLoop.Productive := fun h =>
  selfLoop_not_isProductive () (h ())

/-- The constant `2` is a vector of unnormalised shares on `selfLoop`
(`Skeleton.IsUnnormalizedShares`: it is positive). -/
theorem selfLoop_isUnnormalizedShares_two : selfLoop.IsUnnormalizedShares (fun _ _ => 2) := fun _ _
    => two_pos

/-- **The constant `2` is not a share vector on `selfLoop`**: it sums to `2`, above the out-degree
`1`. -/
theorem selfLoop_not_isShareVector_two : ¬ selfLoop.IsShareVector (fun _ _ => 2) := fun h => by
  have := h.2 ()
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_const,
    Finset.card_singleton, one_smul, n, Fintype.card_unique, Nat.cast_one,
    OfNat.ofNat_ne_one] at this

/-- **Every fair iteration on `selfLoop` converges to the charge** at the unnormalised share `2` and
every positive charge: started from `0`, the iterates tend to the fixed point `γ`. -/
theorem selfLoop_tendsto_chargedIter (γ : selfLoop.ProdFun) (hγ : selfLoop.IsPositiveCharge γ)
    (U : ℕ → Finset Unit) (hU : Skeleton.IsFair U) :
    Tendsto (selfLoop.chargedIter γ (fun _ _ => 2) U 0) atTop (𝓝 (fun _ => γ () 0)) :=
  ChargedSolveDynamics.tendsto_chargedIter hγ (fun _ _ => two_pos)
    (selfLoop_isNonnegFixedPoint γ hγ) hU fun _ => le_rfl

/-! ### One rule with a terminal and a doubling production -/

/-- The skeleton with one rule, a production referencing nothing (production `0`) and a
production referencing the rule twice (production `1`). -/
@[reducible] def overweight : Skeleton Unit where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ p _ := if (p : ℕ) = 0 then 0 else 2
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **`overweight` is productive**: production `0` references nothing. -/
theorem overweight_productive : overweight.Productive := fun _ =>
  IsProductive.step (0 : Fin 2) fun _ hS => absurd (by simp) hS

/-- The unnormalised shares `(1, 4)` of `overweight` are positive. -/
theorem overweight_isUnnormalizedShares :
    overweight.IsUnnormalizedShares (fun _ p => if (p : ℕ) = 0 then 1 else 4) := fun _ p => by
  change 0 < if (p : ℕ) = 0 then (1 : ℝ) else 4
  split_ifs <;> norm_num

/-- The unnormalised shares `(1, 4)` of `overweight` sum to `5`, not to the out-degree `2`. -/
theorem overweight_not_isShareVector :
    ¬ overweight.IsShareVector (fun _ p => if (p : ℕ) = 0 then 1 else 4) := fun h => by
  have := h.2 ()
  simp only [Fin.val_eq_zero_iff, Fin.isValue, Fin.sum_univ_two, ↓reduceIte, one_ne_zero, n,
    Fintype.card_fin, Nat.cast_ofNat] at this
  norm_num at this

/-- **The fixed point of `overweight`** at unnormalised shares `(1, 4)` and the unit charge is
`(√17 − 1)/4`: the production charges are `1` and `1 + 2Γ̄`, and `Γ̄ = 2/(1 + 4/(1 + 2Γ̄))` reduces
to `2Γ̄² + Γ̄ − 2 = 0`. -/
theorem overweight_isNonnegFixedPoint :
    overweight.IsNonnegFixedPoint overweight.unitCharge
      (fun _ p => if (p : ℕ) = 0 then 1 else 4) (fun _ => (Real.sqrt 17 - 1) / 4) := by
  have h17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have h1 : 1 ≤ Real.sqrt 17 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  refine ⟨fun _ => by linarith, fun R => ?_⟩
  rw [chargedPhiAtShares_apply]
  simp only [n, Fintype.card_fin, Nat.cast_ofNat, Fin.val_eq_zero_iff, Fin.isValue, prodCharge,
    unitCharge, Finset.univ_unique, PUnit.default_eq_unit, Nat.cast_ite, CharP.cast_eq_zero,
    ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_const,
    Finset.card_singleton, one_smul, one_mul, Fin.sum_univ_two, ↓reduceIte, add_zero, inv_one,
    one_ne_zero]
  have ha : 1 + 2 * ((Real.sqrt 17 - 1) / 4) = (Real.sqrt 17 + 1) / 2 := by ring
  have hb : 0 < Real.sqrt 17 + 1 := by linarith
  have hc : 0 < Real.sqrt 17 + 9 := by linarith
  rw [ha, div_eq_iff (by positivity)]
  field_simp
  nlinarith

/-- **Mean offspring above one**: the single entry of the mean matrix of the pricing output of
`overweight` at its fixed point is `4Γ̄/(1 + 2Γ̄) > 1`, since `Γ̄ = (√17 − 1)/4 > 1/2`. Here the
charge is the unit charge and the shares are `(1, 4)`, of sum `5` at two productions. -/
theorem overweight_meanMat :
    1 < overweight.meanMat overweight.unitCharge
      (fun _ p => if (p : ℕ) = 0 then 1 else 4) (fun _ => (Real.sqrt 17 - 1) / 4) () () := by
  rw [meanMat_apply]
  simp only [Fin.val_eq_zero_iff, Fin.isValue, pricingOutput_apply, ite_mul, one_mul, n,
    Fintype.card_fin, Nat.cast_ofNat, prodCharge, unitCharge, Finset.univ_unique,
    PUnit.default_eq_unit, Nat.cast_ite, CharP.cast_eq_zero, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_const, Finset.card_singleton, one_smul, mul_ite, mul_zero,
    Fin.sum_univ_two, ↓reduceIte, one_ne_zero, zero_add]
  have h17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have h3 : 3 < Real.sqrt 17 := by
    rw [show (3 : ℝ) = Real.sqrt (3 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have ha : 1 + 2 * ((Real.sqrt 17 - 1) / 4) = (Real.sqrt 17 + 1) / 2 := by ring
  rw [ha]
  have hb : 0 < Real.sqrt 17 + 1 := by linarith
  rw [div_mul_eq_mul_div, one_lt_div (by positivity)]
  nlinarith

/-- **The output of `overweight` is not subcritical**: the spectral radius of its mean matrix is at
least the diagonal entry, which exceeds one. Here the charge is the unit charge, the shares are
`(1, 4)`, of sum `5` at two productions, and the output is read at the fixed point `(√17 − 1)/4`. -/
theorem overweight_not_isSubcriticalLaw :
    ¬ overweight.IsSubcriticalLaw (overweight.pricingOutput overweight.unitCharge
      (fun _ p => if (p : ℕ) = 0 then 1 else 4) (fun _ => (Real.sqrt 17 - 1) / 4)) := fun h => by
  have hdiag := Matrix.le_spectralRadius_apply_diag (overweight.meanMatrix_nonneg
    (UnnormalizedSharePricing.isProperLaw_pricingOutput (fun _ _ => one_pos)
        overweight_isUnnormalizedShares
      overweight_isNonnegFixedPoint).1) ()
  have hlt := ENNReal.ofReal_lt_one.1 (hdiag.trans_lt h)
  exact absurd overweight_meanMat (not_lt.2 hlt.le)

end UnnormalizedSharePricingWitness

end PricedGrammars
