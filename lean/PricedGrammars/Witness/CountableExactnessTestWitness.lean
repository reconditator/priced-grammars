/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import PricedGrammars.Countable.HarmonicPart
public import PricedGrammars.Countable.TreeSystem
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Logic.Equiv.PartialEquiv
import PricedGrammars.Countable.EscapeEquation
import PricedGrammars.Countable.SolvedChargeUniqueness

/-!
# One rule, exact, with a surviving root-choice law

The one-rule skeleton `R → a | ⟨R⟩⟨R⟩` at the profile `(1/4, 3/4)` and the unit charge. The
pricing equation `1/x = 1/4 + (3/4)/(1 + 2x)` has the positive root `x = 1 + √3`, which is the
least fixed point (a unit charge is a charge floor). The charge per node is one, so the spine's
least killing is `𝔨_x = 1/(1 + √3) > 0` and the profile is exact. Yet the root-choice law, which
reads the shares as a law, has mean `3/2` and survives: its finishing probabilities are `1/3`, the
least root of `q = 1/4 + (3/4)q²`. So a positive least killing gives exactness where the
root-choice test does not apply: the test is not necessary for exactness.

## Main definitions

* `CountableSkeleton.ExactnessTestWitness.binarySkeleton` — one rule with a terminal production and
  a production referencing the rule twice.
* `CountableSkeleton.ExactnessTestWitness.quarterShares` — the profile `(1/4, 3/4)`.
* `CountableSkeleton.ExactnessTestWitness.solvedCharge` — the vector `1 + √3`.

## Main results

* `CountableSkeleton.ExactnessTestWitness.isShareProfile_quarterShares` — a share profile.
* `CountableSkeleton.ExactnessTestWitness.isSolvedCharge_solvedCharge`,
  `CountableSkeleton.ExactnessTestWitness.chargedLfp_eq` — `1 + √3` is a solved charge at
  the unit charge, and it is the least fixed point.
* `CountableSkeleton.ExactnessTestWitness.leastSpineKilling_eq`,
  `CountableSkeleton.ExactnessTestWitness.isExactProfile` — `𝔨_x = 1/(1 + √3)`, so the profile is
  exact.
* `CountableSkeleton.ExactnessTestWitness.meanMatrix_quarterShares` — the root-choice law has
  mean `3/2`.
* `CountableSkeleton.ExactnessTestWitness.extinctionVector_quarterShares`,
  `CountableSkeleton.ExactnessTestWitness.not_isFinishing` — its finishing probability is `1/3`: it
  does not finish.

## Modeling decisions

* **Productions are `Bool`.** `false` is the terminal production `a`, `true` is `⟨R⟩⟨R⟩`; the
  rule type is `Unit`.

## Scope

This module is a witness: one hand-built skeleton; nothing here is a result about every
admissible grammar. It shows that the root-choice test is not necessary for exactness, already
with one rule.

## Tags

witness, countable skeleton, exact profile, root-choice law, finishing probabilities, least
killing
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace ExactnessTestWitness

/-- **One rule** `R → a | ⟨R⟩⟨R⟩`: the rule is `()`, the production `false` is the terminal `a`
and the production `true` references the rule twice. -/
abbrev binarySkeleton : CountableSkeleton Unit where
  Production _ := Bool
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult _ b := if b then Finsupp.single () 2 else 0

/-- **The profile** `(1/4, 3/4)`: share `1/4` at `a` and `3/4` at `⟨R⟩⟨R⟩`. -/
def quarterShares : ∀ R, binarySkeleton.Production R → ℝ≥0∞ := fun _ b => if b then 3 / 4 else 1 / 4

/-- **The vector** `1 + √3`, the solved charge of the profile `(1/4, 3/4)` at the unit charge. -/
def solvedCharge : Unit → ℝ≥0∞ := fun _ => ENNReal.ofReal (1 + √3)

/-- The sum over the two productions. -/
theorem tsum_bool (f : binarySkeleton.Production () → ℝ≥0∞) : ∑' b, f b = f true + f false := by
  rw [tsum_fintype]
  exact Fintype.sum_bool f

/-- The production charge at the unit charge: `1` at `a` and `1 + 2y` at
`⟨R⟩⟨R⟩`. -/
theorem prodCharge_unitCharge (y : Unit → ℝ≥0∞) (b : binarySkeleton.Production ()) :
    binarySkeleton.prodCharge binarySkeleton.unitCharge y b = if b then 1 + 2 * y () else 1 := by
  cases b <;> simp [prodCharge, unitCharge]

/-- **The shares `(1/4, 3/4)` are a share profile**. -/
theorem isShareProfile_quarterShares : binarySkeleton.IsShareProfile quarterShares := by
  refine ⟨fun R b => ?_, fun R => ?_⟩
  · cases b <;> simp [quarterShares, ENNReal.div_pos_iff, ENNReal.div_eq_top]
  · rcases R
    rw [shareScale_apply, tsum_bool]
    simp only [quarterShares, if_true, Bool.false_eq_true, if_false]
    rw [← ENNReal.add_div]
    norm_num
    exact ENNReal.div_self (by norm_num) (by norm_num)

/-- **The pricing equation at `1 + √3`**: `1/4 + (3/4)/(1 + 2(1 + √3)) = 1/(1 + √3)`. -/
theorem pricing_equation :
    (3 / 4 : ℝ≥0∞) / (1 + 2 * ENNReal.ofReal (1 + √3)) + 1 / 4 =
      (ENNReal.ofReal (1 + √3))⁻¹ := by
  have hs : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 ≤ √3 := Real.sqrt_nonneg 3
  have h1 : (1 : ℝ≥0∞) + 2 * ENNReal.ofReal (1 + √3) = ENNReal.ofReal (3 + 2 * √3) := by
    rw [show (3 : ℝ) + 2 * √3 = 1 + 2 * (1 + √3) by ring,
      ENNReal.ofReal_add (p := 1) (q := 2 * (1 + √3)) zero_le_one (by positivity),
      ENNReal.ofReal_mul (p := 2) (q := 1 + √3) zero_le_two]
    simp
  have h34 : (3 / 4 : ℝ≥0∞) = ENNReal.ofReal (3 / 4) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  have h14 : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  rw [h1, h34, h14, ← ENNReal.ofReal_div_of_pos (by positivity), ← ENNReal.ofReal_add
    (by positivity) (by norm_num), ← ENNReal.ofReal_inv_of_pos (by positivity)]
  congr 1
  field_simp
  nlinarith [hs]

/-- **`1 + √3` is a solved charge** of the profile `(1/4, 3/4)` at the unit charge: finite, positive
and fixed. -/
theorem isSolvedCharge_solvedCharge :
    binarySkeleton.IsSolvedCharge binarySkeleton.unitCharge quarterShares solvedCharge := by
  refine ⟨fun _ => ENNReal.ofReal_pos.mpr (by positivity), fun _ => ENNReal.ofReal_ne_top, ?_⟩
  funext R
  rcases R
  rw [chargedPhiAtShares_apply, tsum_bool, prodCharge_unitCharge, prodCharge_unitCharge]
  simp only [quarterShares, if_true, Bool.false_eq_true, if_false, div_one, solvedCharge]
  rw [pricing_equation, inv_inv]

/-- **`1 + √3` is the least fixed point** of the charged operator: the unit charge is a charge
floor, so the solved charge is unique (`CountableSkeleton.eq_chargedLfp_of_hasChargeFloor`). Here
the shares are `(1/4, 3/4)` on `R → a | ⟨R⟩⟨R⟩`. -/
theorem chargedLfp_eq :
    binarySkeleton.chargedLfp binarySkeleton.unitCharge quarterShares = solvedCharge :=
  (eq_chargedLfp_of_hasChargeFloor ⟨1, one_pos, fun _ _ => le_rfl⟩
    (fun R => (isShareProfile_quarterShares.2 R).le) isSolvedCharge_solvedCharge).symm

/-- **The least killing is `1/(1 + √3)`**: the charge per node at the unit charge is one. Here the
profile is `(1/4, 3/4)` and the spine is read at the solved charge `1 + √3`. -/
theorem leastSpineKilling_eq :
    binarySkeleton.leastSpineKilling binarySkeleton.unitCharge quarterShares solvedCharge =
      (ENNReal.ofReal (1 + √3))⁻¹ := by
  have h1 := chargePerNode_unitCharge isSolvedCharge_solvedCharge.pricedLaw
  rw [isSolvedCharge_solvedCharge.pricedLaw_rows] at h1
  rw [leastSpineKilling, iInf_unique, spineKilling_apply, h1]
  simp [solvedCharge]

/-- **The profile `(1/4, 3/4)` is exact at the unit charge**: its least killing is positive. -/
theorem isExactProfile : binarySkeleton.IsExactProfile binarySkeleton.unitCharge quarterShares := by
  rw [IsExactProfile, chargedLfp_eq]
  refine isSolvedCharge_solvedCharge.isExactAt_of_leastSpineKilling_pos
    isShareProfile_quarterShares.isClosedShareProfile ?_
  rw [leastSpineKilling_eq]
  exact ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top

/-- **The root-choice law has mean `3/2`**: two references with share `3/4`. Here the shares are
`(1/4, 3/4)` on `R → a | ⟨R⟩⟨R⟩`. -/
theorem meanMatrix_quarterShares : binarySkeleton.meanMatrix quarterShares () () = 3 / 2 := by
  rw [meanMatrix_apply, tsum_bool]
  simp only [quarterShares, if_true, Bool.false_eq_true, if_false]
  norm_num
  rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top (ENNReal.div_ne_top (by simp) (by simp))
    (by simp)) (ENNReal.div_ne_top (by simp) (by simp))]
  simp [ENNReal.toReal_div]
  norm_num

/-- The tree system of the root-choice law: `T(s) = 1/4 + (3/4)·s²`. Here the shares are
`(1/4, 3/4)` on `R → a | ⟨R⟩⟨R⟩`. -/
theorem generatingMap_quarterShares (s : Unit → ℝ≥0∞) :
    binarySkeleton.generatingMap quarterShares s () = 3 / 4 * s () ^ 2 + 1 / 4 := by
  rw [generatingMap_apply, tsum_bool]
  simp [quarterShares]

/-- **The root-choice law survives**: its finishing probabilities are `1/3`, the least root of
`q = 1/4 + (3/4)q²`. Here the shares are `(1/4, 3/4)` on `R → a | ⟨R⟩⟨R⟩`. -/
theorem extinctionVector_quarterShares : binarySkeleton.extinctionVector quarterShares () = 1 / 3
    := by
  set q := binarySkeleton.extinctionVector quarterShares
  have hfix : q () = 3 / 4 * q () ^ 2 + 1 / 4 := by
    have h := congrFun (generatingMap_extinctionVector quarterShares) ()
    rw [generatingMap_quarterShares] at h
    exact h.symm
  have hthird : (3 / 4 : ℝ≥0∞) * (1 / 3) ^ 2 + 1 / 4 = 1 / 3 := by
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    simp [ENNReal.toReal_div]
    norm_num
  have hle : q () ≤ 1 / 3 := extinctionVector_le_of_generatingMap_le (s := fun _ => 1 / 3)
    (fun R => by rcases R; rw [generatingMap_quarterShares, hthird]) ()
  have hne : q () ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.div_ne_top (by simp) (by simp)) hle
  have hr := congrArg ENNReal.toReal hfix
  simp [ENNReal.toReal_div, ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.mul_eq_top,
    ENNReal.div_eq_top, hne] at hr
  have hle' : (q ()).toReal ≤ 1 / 3 := by
    have := ENNReal.toReal_mono (ENNReal.div_ne_top (by simp) (by simp)) hle
    simpa [ENNReal.toReal_div] using this
  have h3 : (q ()).toReal = 1 / 3 := by nlinarith [ENNReal.toReal_nonneg (a := q ())]
  rw [← ENNReal.ofReal_toReal hne, h3, ENNReal.ofReal_div_of_pos (by norm_num)]
  simp

/-- **The root-choice law does not finish**, so the test does not apply to the exact profile
`(1/4, 3/4)`. -/
theorem not_isFinishing : ¬ binarySkeleton.IsFinishing quarterShares := by
  intro h
  have := congrFun h ()
  rw [extinctionVector_quarterShares, Pi.one_apply] at this
  norm_num at this

end ExactnessTestWitness

end CountableSkeleton

end PricedGrammars

end
