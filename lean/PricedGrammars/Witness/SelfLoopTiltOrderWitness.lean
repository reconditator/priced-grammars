/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import PricedGrammars.DerivationLaw.Census.SizeTilt
public import PricedGrammars.DerivationLaw.Collision.InferenceLawWitness
import PricedGrammars.ChargedOperator.MeanMatrixMulVec
import PricedGrammars.DerivationLaw.Collision.SelfLoopPoweredSumsWitness
import PricedGrammars.DerivationLaw.Enumeration.DerivationCount
import PricedGrammars.DerivationLaw.Moments.ChargeCensus
import PricedGrammars.DerivationLaw.Moments.UnitChargeExpectedSize
import PricedGrammars.Pricing.NamedLawDoor

/-!
# Witness: a size target above the law's own size, and the order zero, on a self-loop

The skeleton is `S → ⟨S⟩ | a` (`RigidSelfLoopWitness.skeleton`) with the row `(q, 1 - q)`. Tilting
by the size at the parameter `x` gives the row `(xq, 1 - xq)`, of expected size `1/(1 - xq)`: the
production `S → ⟨S⟩` is turned down where `x < 1` and up where `x > 1`. At `q = 1/2`, whose own
expected size is `2`, the target `3` is met at `x = 4/3` and the row `(2/3, 1/3)`. At order zero
every derivation has power one, the powered sum over the infinitely many derivations is infinite,
and no law gives all derivations one mass, although the discovery exponent is zero and every
positive order has a finite powered sum.

## Main results

* `SelfLoopTiltOrderWitness.sizeTransform_law`, `SelfLoopTiltOrderWitness.sizeTiltRows_law`,
  `SelfLoopTiltOrderWitness.sizeTiltExpectedSize_law`: the tilt in closed form.
* `SelfLoopTiltOrderWitness.lt_sizeTiltRows_iff`: the self-loop is turned up exactly where the
  parameter is above one.
* `SelfLoopTiltOrderWitness.sizeTarget_three`: the target `3` at the row `(1/2, 1/2)`.
* `SelfLoopTiltOrderWitness.poweredSum_zero_eq_top`: the order zero.

## Modeling decisions

* **The parameter** ranges over all `x > 0` with `xq < 1`, the range where the tilt is a law.

## Scope

One skeleton, at every row with both productions charged. The order zero is the end of the range of
orders where the escort of these rows exists; negative orders are not treated.

## Tags

size tilt, size target, powered sum, escort, order zero, self-loop, witness
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal BigOperators Matrix

namespace PricedGrammars

namespace SelfLoopTiltOrderWitness

open Skeleton DerivationLaw BranchingGap StayExitInference

variable {q x : ℝ}

/-- The entries of the row `(q, 1 - q)` are nonnegative. Here `0 < q < 1` and the grammar is
`RigidSelfLoopWitness.skeleton`. -/
theorem law_nonneg (hq0 : 0 < q) (hq1 : q < 1) (R : Unit)
    (p : RigidSelfLoopWitness.skeleton.Production R) : 0 ≤ law q R p :=
  (law_isProperLaw hq0 hq1).1 R p

/-- The size transform of the row `(q, 1 - q)` is `x(1 - q)/(1 - xq)`. Here `0 < q < 1`, `x > 0`,
`xq < 1` and the grammar is `RigidSelfLoopWitness.skeleton`. -/
theorem sizeTransform_law (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 < x) (hxq : x * q < 1) :
    sizeTransform RigidSelfLoopWitness.skeleton (law q) x () =
      ENNReal.ofReal (x * (1 - q) / (1 - x * q)) := by
  rw [← NamedLaw.treeTotal_mul_eq_sizeTransform _ (law_nonneg hq0 hq1) hx.le,
    NamedLaw.treeTotal_eq_sizeTransform _
      (fun T p => mul_nonneg hx.le (law_nonneg hq0 hq1 T p)), sizeTransform]
  simp only [ENNReal.ofReal_one, one_pow, one_mul]
  exact RigidSelfLoopWitness.tsum_ofReal_prob_eq_geometric _
    (fun p => mul_nonneg hx.le (law_nonneg hq0 hq1 () p)) hxq

/-- **The tilted row** is `(xq, 1 - xq)`. Here the row is `(q, 1 - q)`, `0 < q < 1`, the parameter
of the tilt is `x > 0` with `xq < 1`, and the grammar is `RigidSelfLoopWitness.skeleton`. -/
theorem sizeTiltRows_law (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 < x) (hxq : x * q < 1) :
    RigidSelfLoopWitness.skeleton.sizeTiltRows (law q) x = law (x * q) := by
  have h1 : (0 : ℝ) < 1 - x * q := sub_pos.2 hxq
  have h2 : (0 : ℝ) < 1 - q := sub_pos.2 hq1
  have hZ : ∀ R : Unit, (sizeTransform RigidSelfLoopWitness.skeleton (law q) x R).toReal =
      x * (1 - q) / (1 - x * q) := fun R => by
    rw [sizeTransform_law hq0 hq1 hx hxq, ENNReal.toReal_ofReal (by positivity)]
  funext R p
  change law q R p * x * (∏ S, (sizeTransform RigidSelfLoopWitness.skeleton (law q) x S).toReal ^
    RigidSelfLoopWitness.skeleton.mult R p S) /
      (sizeTransform RigidSelfLoopWitness.skeleton (law q) x R).toReal = _
  simp only [hZ]
  cases p with
  | false =>
    simp [law]
    field_simp
  | true =>
    have h3 : (0 : ℝ) < x * (1 - q) / (1 - x * q) := by positivity
    simp only [law, if_true, Finset.univ_unique, Finset.prod_singleton, pow_one]
    rw [mul_div_assoc, div_self h3.ne', mul_one, mul_comm]

/-- **The expected size at the parameter `x`** is `1/(1 - xq)`. Here the row is `(q, 1 - q)`,
`0 < q < 1`, the parameter of the tilt is `x > 0` with `xq < 1`, and the grammar is
`RigidSelfLoopWitness.skeleton`. -/
theorem sizeTiltExpectedSize_law (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 < x) (hxq : x * q < 1) :
    RigidSelfLoopWitness.skeleton.sizeTiltExpectedSize (law q) x () =
      ENNReal.ofReal (1 / (1 - x * q)) := by
  have hy0 : 0 < x * q := mul_pos hx hq0
  have hP := law_isProperLaw hy0 hxq
  have hsub := law_isSubcriticalLaw hy0 hxq
  have h2 : (0 : ℝ) < 1 - q := sub_pos.2 hq1
  have h3 : (0 : ℝ) < 1 - x * q := sub_pos.2 hxq
  rw [sizeTiltExpectedSize_eq_tsum hx.le
    (fun S => by rw [sizeTransform_law hq0 hq1 hx hxq]; exact ENNReal.ofReal_ne_top)
    (fun S => by
      rw [sizeTransform_law hq0 hq1 hx hxq]
      exact (ENNReal.ofReal_pos.2 (by positivity)).ne'),
    sizeTiltRows_law hq0 hq1 hx hxq, tsum_nodeCount_mul_ofReal_prob_eq_expectedCharge hP hsub ()]
  congr 1
  refine (congrFun (eq_expectedCharge_of_affine _ hsub (y := fun _ => 1 / (1 - x * q)) ?_) ()).symm
  funext R
  rw [Pi.add_apply, chargePerNode_apply, Skeleton.mulVec_meanMatrix_apply]
  simp [unitCharge, law]
  field_simp
  ring

/-- **The self-loop is turned up exactly where the parameter is above one.** Here the row is
`(q, 1 - q)`, `0 < q < 1`, the parameter of the tilt is `x > 0` with `xq < 1`, and the grammar is
`RigidSelfLoopWitness.skeleton`. -/
theorem lt_sizeTiltRows_iff (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 < x) (hxq : x * q < 1) :
    (law q () true < RigidSelfLoopWitness.skeleton.sizeTiltRows (law q) x () true ↔ 1 < x) ∧
      (RigidSelfLoopWitness.skeleton.sizeTiltRows (law q) x () true < law q () true ↔ x < 1) := by
  rw [sizeTiltRows_law hq0 hq1 hx hxq]
  change (q < x * q ↔ _) ∧ (x * q < q ↔ _)
  constructor
  · exact lt_mul_iff_one_lt_left hq0
  · exact mul_lt_iff_lt_one_left hq0

/-- **The target `3`, above the row's own expected size `2`, turns the self-loop up.** At the row
`(1/2, 1/2)` the expected size is `2`; the parameter `4/3` meets the target `3`, and the entry of
the self-loop goes from `1/2` to `2/3`. Here the grammar is `RigidSelfLoopWitness.skeleton`. -/
theorem sizeTarget_three :
    RigidSelfLoopWitness.skeleton.sizeTiltExpectedSize (law (1 / 2)) 1 () = 2 ∧
      RigidSelfLoopWitness.skeleton.sizeTiltExpectedSize (law (1 / 2)) (4 / 3) () = 3 ∧
      law (1 / 2) () true = 1 / 2 ∧
      RigidSelfLoopWitness.skeleton.sizeTiltRows (law (1 / 2)) (4 / 3) () true = 2 / 3 := by
  refine ⟨?_, ?_, rfl, ?_⟩
  · rw [sizeTiltExpectedSize_law (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · rw [sizeTiltExpectedSize_law (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · rw [sizeTiltRows_law (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    change (4 / 3 * (1 / 2) : ℝ) = 2 / 3
    norm_num

/-- There are infinitely many derivations of `RigidSelfLoopWitness.skeleton`. -/
theorem infinite_derivation : Infinite (RigidSelfLoopWitness.skeleton.Derivation ()) := by
  have h : Condensation.ReachByStep RigidSelfLoopWitness.skeleton () () :=
    Relation.TransGen.single ⟨(true : Bool), one_ne_zero⟩
  exact DerivationCount.infinite_derivation_of_cyclic
    ((absorbing_iff_productive _).2 RigidSelfLoopWitness.skeleton_productive) ⟨(), h, h⟩

/-- **No escort at order zero.** On `RigidSelfLoopWitness.skeleton`, that is `S → ⟨S⟩ | a`, at every
pricing output, the discovery exponent is `0`, the powered sum is finite at every positive order and
infinite at order zero, and no probability law on the derivations gives all of them one mass. So on
this grammar tempering is read at orders above the discovery exponent, and not at the exponent
itself. -/
theorem poweredSum_zero_eq_top (P : RigidSelfLoopWitness.skeleton.PricedGrammar) :
    P.discoveryExponent () = 0 ∧
      (∀ β : ℝ, 0 < β → RigidSelfLoopWitness.skeleton.poweredSum P.output β () ≠ ⊤) ∧
      RigidSelfLoopWitness.skeleton.poweredSum P.output 0 () = ⊤ ∧
      ¬ ∃ μ : ProbabilityMeasure (RigidSelfLoopWitness.skeleton.Derivation ()),
        ∀ τ τ', (μ : Measure (RigidSelfLoopWitness.skeleton.Derivation ())) {τ} =
          (μ : Measure (RigidSelfLoopWitness.skeleton.Derivation ())) {τ'} := by
  have := infinite_derivation
  have hsum : P.output () (true : Bool) + P.output () (false : Bool) = 1 := by
    have h := P.output_isProperLaw.2 ()
    exact (Fintype.sum_bool _).symm.trans h
  have hpos : (0 : ℝ) < P.output () (false : Bool) := P.output_pos () _
  refine ⟨RigidSelfLoopWitness.discoveryExponent_eq_zero P, fun β hβ => ?_, ?_, ?_⟩
  · rw [RigidSelfLoopWitness.poweredSum_eq_geometric P.output
      (fun p => (P.output_pos () p).le) (by linarith) hβ]
    exact ENNReal.ofReal_ne_top
  · rw [poweredSum]
    simp
  · rintro ⟨μ, hμ⟩
    obtain ⟨τ₀⟩ : Nonempty (RigidSelfLoopWitness.skeleton.Derivation ()) := inferInstance
    have h1 : ∑' τ, (μ : Measure (RigidSelfLoopWitness.skeleton.Derivation ())) {τ} = 1 := by
      have := Measure.tsum_indicator_apply_singleton
        (μ : Measure (RigidSelfLoopWitness.skeleton.Derivation ())) Set.univ MeasurableSet.univ
      simpa using this
    simp_rw [fun τ => hμ τ τ₀] at h1
    by_cases h0 : (μ : Measure (RigidSelfLoopWitness.skeleton.Derivation ())) {τ₀} = 0
    · simp [h0] at h1
    · rw [ENNReal.tsum_const_eq_top_of_ne_zero h0] at h1
      exact ENNReal.top_ne_one h1

end SelfLoopTiltOrderWitness

end PricedGrammars
