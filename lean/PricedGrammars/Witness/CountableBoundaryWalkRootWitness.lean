/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableBoundaryWalkWitness
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Field.Basic

/-!
# The boundary walk: the growth root and the read-off of the conditioned law

Two facts about the boundary walk `R_0 → a | ⟨R_1⟩ | ⟨R_2⟩`,
`R_n → ⟨R_{n−1}⟩ | ⟨R_{n+1}⟩ | ⟨R_{n+2}⟩` at the equal shares and the unit charge, built in
`PricedGrammars.Witness.CountableBoundaryWalkWitness`.

* The growth rate `1 + √2` is the largest real root of `(1/𝔷 + 1/𝔷² + 𝔷)/3 = 1`: clearing
  denominators gives `𝔷³ − 3𝔷² + 𝔷 + 1 = (𝔷 − 1)(𝔷² − 2𝔷 − 1) = 0`, with roots `1` and `1 ± √2`.
* The law whose rows are the equal shares finishes from every rule with positive probability, so
  its conditioned law is defined; at an interior level its exact read-off is
  `(1 + √2)^{−j}·(1 + y(R_{n+j}))/(3·y(R_n))` on the step `j`, with `y` the conditioned law's
  expected charge.

## Main definitions

* `CountableSkeleton.BoundaryWalkRootWitness.conditionedLaw` — the conditioned law of the
  root-choice law of the equal shares.

## Main results

* `CountableSkeleton.BoundaryWalkRootWitness.isGreatest_root` — `1 + √2` is the greatest real
  `𝔷 ≠ 0` with `(1/𝔷 + 1/𝔷² + 𝔷)/3 = 1`.
* `CountableSkeleton.BoundaryWalkRootWitness.chartInv_conditionedLaw_succ` — the exact read-off of
  the conditioned law at an interior level, production by production.

## Modeling decisions

* Productions keep the order of `PricedGrammars.Witness.CountableBoundaryWalkWitness`: (step down,
  step up one, step up two) at `n ≥ 1`.
* The equation of the root is the real equation as written, read for `𝔷 ≠ 0`.

## Scope

This module is a witness. That the conditioned law's read-off depends on the level (its expected
charge is not constant over the interior levels), and that the priced rows tend to the conditioned
rows as the level grows, are not proved here; the second needs the ratio asymptotics
`Γ̄(R_{n+1})/Γ̄(R_n) → 1 + √2` of the solved charge, which the bounds proved for this witness do not
give.

## Tags

witness, countable skeleton, one-counter pattern, conditioned law, read-off
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace BoundaryWalkRootWitness

open BoundaryWalkWitness

/-- **`1 + √2` is the largest root** of `(1/𝔷 + 1/𝔷² + 𝔷)/3 = 1` among the nonzero reals. -/
theorem isGreatest_root :
    IsGreatest {z : ℝ | z ≠ 0 ∧ (1 / z + 1 / z ^ 2 + z) / 3 = 1} (1 + Real.sqrt 2) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  refine ⟨⟨by positivity, ?_⟩, fun z ⟨hz, hzr⟩ => ?_⟩
  · have hne : (1 + Real.sqrt 2) ≠ 0 := by positivity
    field_simp
    nlinarith [h2]
  · have hcub : (z - 1) * (z ^ 2 - 2 * z - 1) = 0 := by
      field_simp at hzr
      nlinarith [hzr]
    rcases mul_eq_zero.mp hcub with h | h
    · linarith
    · by_contra hlt
      push Not at hlt
      have : Real.sqrt 2 < z - 1 := by linarith
      nlinarith [mul_self_lt_mul_self hs this]

/-- The root-choice law of the equal shares on the boundary walk finishes from every rule with
positive probability. -/
theorem extinctionVector_rootChoiceLaw_pos (n : ℕ) :
    0 < boundaryWalk.extinctionVector isShareProfile_third.rootChoiceLaw.rows n := by
  change 0 < boundaryWalk.extinctionVector third n
  rw [extinctionVector_third]
  exact ENNReal.pow_pos (ENNReal.inv_pos.mpr growth_ne_top) _

/-- **The conditioned law** of the root-choice law of the equal shares. -/
def conditionedLaw : boundaryWalk.ProperLaw :=
  isShareProfile_third.rootChoiceLaw.conditionedLaw extinctionVector_rootChoiceLaw_pos

/-- **The read-off of the conditioned law at an interior level**: on the step down, up one and up
two it is `(1 + √2)^{−j}·(1 + y(R_{n+j}))/(3·y(R_n))` with `j = −1, +1, +2` and `y` the conditioned
law's expected charge at the unit charge. Here the conditioned law is that of the boundary walk at
the equal shares. -/
theorem chartInv_conditionedLaw_succ (k : ℕ) :
    let y := boundaryWalk.expectedCharge boundaryWalk.unitCharge conditionedLaw.rows
    boundaryWalk.chartInv boundaryWalk.unitCharge conditionedLaw (k + 1) 0 =
        3⁻¹ * growth * (1 + y k) / y (k + 1) ∧
      boundaryWalk.chartInv boundaryWalk.unitCharge conditionedLaw (k + 1) 1 =
        3⁻¹ * growth⁻¹ * (1 + y (k + 2)) / y (k + 1) ∧
      boundaryWalk.chartInv boundaryWalk.unitCharge conditionedLaw (k + 1) 2 =
        3⁻¹ * growth⁻¹ ^ 2 * (1 + y (k + 3)) / y (k + 1) := by
  intro y
  have h : ∀ q : Fin 3, ¬ (k + 1 = 0 ∧ q = 0) := fun q h => Nat.succ_ne_zero k h.1
  have hrows := extinctionDualRows_third_succ k
  have hc : ∀ q : Fin 3, boundaryWalk.chartInv boundaryWalk.unitCharge conditionedLaw (k + 1) q =
      boundaryWalk.extinctionDualRows third (k + 1) q * (1 + y (dest (k + 1) q)) / y (k + 1) :=
    fun q => by
      rw [chartInv_apply, prodChargeAtExpected, prodCharge_of_ne _ _ (h q), unitCharge_apply]
      rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hc, hrows.1, show dest (k + 1) 0 = k by simp [dest]]
  · rw [hc, hrows.2.1, show dest (k + 1) 1 = k + 2 by simp [dest]]
  · rw [hc, hrows.2.2, show dest (k + 1) 2 = k + 3 by simp [dest]]

end BoundaryWalkRootWitness

end CountableSkeleton

end PricedGrammars

end
