/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.GenFun
public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.ManyToOne
public import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.CountableTypeSurvival
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.KolmogorovExpansion
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.ZeroOne -- shake: keep (example)
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.ConditionedJacobian

/-!
# The tangent bounds of a multitype generating map: rows and laws joined

Two forms of the first-order tangent bounds of a multitype tree system at `𝟙` stand in the Classical
layer. On ROWS (`MultitypeGaltonWatson.markGenFun`, `MultitypeGaltonWatson.markMeanKernel`: masses
`w R p` on arbitrary marks, `[0, ∞]`-valued, any set of types; rows of mass one, `y ≤ 1`, and for
the second bound count vectors of degree at most `bd`) they are
`MultitypeGaltonWatson.one_sub_markGenFun_one_sub_le` (`1 − f(1 − y) ≤ M y`) and
`MultitypeGaltonWatson.markMeanKernel_smul_le_mul_one_sub_markGenFun_one_sub`
(`M y ≤ bd (1 − f(1 − y))`). On LAWS (probability measures `μ R` on measurable marks, countably many
types, real `y ∈ [0, 1]^V`) they are `MarkedGaltonWatson.one_sub_integral_prod_le_realAction` and
`MarkedGaltonWatson.realAction_le_mul_one_sub_integral_prod`. This module joins them: a row `w R` is
read as the measure `Σ_p w R p δ_p` on discrete marks, and through that reading the mean kernel of
the rows is the mean kernel of the offspring law and the generating map of the rows is the tree
system of the law; the two row bounds at a real `y` are then the two law bounds, as the two examples
at the end of the module show.

## Main results

* `MeasureTheory.Measure.lintegral_sum_smul_dirac` — `∫⁻ f d(Σ_a w_a δ_a) = Σ_a w_a f a`
  (measurable singletons).
* `MultitypeGaltonWatson.measurableChildren_of_discrete` — on discrete marks the count vectors are
  measurable.
* `MultitypeGaltonWatson.markMeanKernel_eq_meanKernel_offspringLaw` — `markMeanKernel w c` is the
  mean kernel of the offspring law at `μ R = Σ_p w R p δ_p` (discrete marks, no other hypothesis).
* `MultitypeGaltonWatson.markGenFun_eq_weightedGenFun` — `markGenFun w c` is the tree system
  `MarkedGaltonWatson.weightedGenFun` at weight one, at the same measures.
* `MultitypeGaltonWatson.markGenFun_ofReal_eq_ofReal_integral` — countably many types, rows of
  mass one, `z ∈ [0, 1]^V`: `f(z)(R) = ∫ Π_S z_S ^ c_S dμ_R`.
* `MultitypeGaltonWatson.one_sub_ofReal_eq` — `1 − ofReal y = ofReal (1 − y)` for `y ≥ 0`.

## Modeling decisions

* A row is read as the measure `Σ_p w R p δ_p` on its marks with a discrete σ-algebra (any
  `DiscreteMeasurableSpace`); the marks are not assumed countable. No probability row is formed
  or changed: the measure has the row's masses at the marks.
* The joins are stated where both forms speak: the bounds on laws assume probability measures,
  countably many types and bounded degrees, the bounds on rows assume rows of mass one and (for the
  second) bounded degrees, on any set of types; the two instances are therefore stated at real
  `y ∈ [0, 1]^V`, countably many types, rows of mass one and degrees at most `bd`.

## Scope

* The row forms say more than the joins: no countability of the types, no degree bound for
  `1 − f(1 − y) ≤ M y`, and `[0, ∞]`-valued `y ≤ 1`. The law forms say more as well: any
  probability measures on measurable marks, not only sums of point masses.
* The second-order row bound
  `MultitypeGaltonWatson.markMeanKernel_smul_le_one_sub_markGenFun_one_sub_add`
  (`M y ≤ (1 − f(1 − y)) + bd η M y`) is not joined: it is stated for rows of mass AT MOST one
  (defective rows), where the row is not a probability measure and the law form
  `MarkedGaltonWatson.mul_realAction_le_one_sub_integral_prod` (`(1 − bd σ / 2) M y ≤
  1 − T(𝟙 − y)`) is stated for probability measures. Its reading at rows of mass one is not
  stated here, and both proofs stand.
* Both proofs of each bound stand; the instances are examples, not new theorems. The first adds
  to its row form countably many types, degrees at most `bd` and a real `y ∈ [0, 1]^V`; the
  second adds countably many types and a real `y ∈ [0, 1]^V`.

## Tags

multitype branching process, generating function, tangent bound, point masses, bridge
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory.Measure

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]

/-- **An integral against a sum of weighted point masses** is the weighted sum:
`∫⁻ f d(Σ_a w_a δ_a) = Σ_a w_a f(a)`. -/
theorem lintegral_sum_smul_dirac (w : α → ℝ≥0∞) (f : α → ℝ≥0∞) :
    ∫⁻ x, f x ∂(Measure.sum fun a => w a • Measure.dirac a) = ∑' a, w a * f a := by
  rw [lintegral_sum_measure]
  refine tsum_congr fun a => ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

end MeasureTheory.Measure

namespace MultitypeGaltonWatson

variable {V : Type*} {P : V → Type*} [∀ R, MeasurableSpace (P R)]
  [∀ R, DiscreteMeasurableSpace (P R)] {w : ∀ R, P R → ℝ≥0∞} {c : ∀ R, P R → V →₀ ℕ}

/-- On discrete mark spaces every count vector is a measurable function of the mark. -/
theorem measurableChildren_of_discrete : MarkedGaltonWatson.MeasurableChildren c :=
  fun _ _ => Measurable.of_discrete

/-- **The mean kernel of marked rows is the mean kernel of their offspring law**: with the row
`w R` read as the measure `Σ_p w R p δ_p` on the (discrete) marks, `markMeanKernel w c` is
`MultitypeGaltonWatson.meanKernel` of the offspring law of the marked process. -/
theorem markMeanKernel_eq_meanKernel_offspringLaw :
    markMeanKernel w c = MultitypeGaltonWatson.meanKernel (MarkedGaltonWatson.offspringLaw c
      fun R => Measure.sum fun p => w R p • Measure.dirac p) := by
  funext R S
  rw [MarkedGaltonWatson.meanKernel_offspringLaw_apply _ measurableChildren_of_discrete R S,
    Measure.lintegral_sum_smul_dirac]
  rfl

/-- **The generating map of marked rows is the tree system of their law**: with the row `w R`
read as the measure `Σ_p w R p δ_p`, `markGenFun w c` is the tree system
`MarkedGaltonWatson.weightedGenFun` at weight one. -/
theorem markGenFun_eq_weightedGenFun :
    markGenFun w c = MarkedGaltonWatson.weightedGenFun c
      (fun R => Measure.sum fun p => w R p • Measure.dirac p) 1 := by
  ext s R
  rw [MarkedGaltonWatson.weightedGenFun_apply, Measure.lintegral_sum_smul_dirac, markGenFun_apply]
  simp only [Pi.one_apply, one_mul]

/-- **The generating map of probability rows as a real integral**: with countably many types and
`w R` of mass one, read as the probability measure `Σ_p w R p δ_p`, for `z ∈ [0, 1]^V`,
`f(z)(R) = ∫ Π_S z_S ^ c_S dμ_R`. -/
theorem markGenFun_ofReal_eq_ofReal_integral [Countable V] (hw : ∀ R, ∑' p, w R p = 1)
    {z : V → ℝ} (hz0 : ∀ S, 0 ≤ z S) (hz1 : ∀ S, z S ≤ 1) (R : V) :
    markGenFun w c (fun S => ENNReal.ofReal (z S)) R = ENNReal.ofReal (∫ x,
      (c R x).prod (fun S k => z S ^ k) ∂(Measure.sum fun p => w R p • Measure.dirac p)) := by
  have : ∀ R, IsProbabilityMeasure (Measure.sum fun p => w R p • Measure.dirac p) := fun R =>
    HasSum.isProbabilityMeasure_sum_dirac_ennreal (d := id) (by
      rw [← hw R]; exact ENNReal.summable.hasSum)
  rw [MarkedGaltonWatson.integral_prod_pow_eq_toReal_weightedGenFun
    (μ := fun R => Measure.sum fun p => w R p • Measure.dirac p) measurableChildren_of_discrete
    hz0 hz1 R, ← markGenFun_eq_weightedGenFun, ENNReal.ofReal_toReal]
  refine ne_top_of_le_ne_top ENNReal.one_ne_top (((markGenFun w c).monotone (fun S => ?_) R).trans
    (markGenFun_one_le (fun R => (hw R).le) R))
  exact ENNReal.ofReal_le_one.mpr (hz1 S)

/-- At a real `y ≥ 0`, `1 − ofReal y = ofReal (1 − y)` coordinatewise. -/
theorem one_sub_ofReal_eq {y : V → ℝ} (hy0 : ∀ S, 0 ≤ y S) :
    (1 - fun S => ENNReal.ofReal (y S)) = fun S => ENNReal.ofReal (1 - y S) := by
  funext S
  rw [Pi.sub_apply, Pi.one_apply, ENNReal.ofReal_sub _ (hy0 S), ENNReal.ofReal_one]

/-! ### The tangent bounds of rows as instances of the tangent bounds of laws

The first two tangent bounds of the module
`PricedGrammars.Classical.Probability.GaltonWatson.Multitype.SubcriticalSurvivalRate`, at a real
`y ∈ [0, 1]^V`, countably many types, discrete marks and bounded degrees, are the integral tangent
bounds of `MarkedGaltonWatson.one_sub_integral_prod_le_realAction` and
`MarkedGaltonWatson.realAction_le_mul_one_sub_integral_prod` read through the adapters above: the
two routes below are kept as examples beside the proofs of the rows. -/

/-- The row tangent bound `1 − f(1 − y) ≤ M y`
(`MultitypeGaltonWatson.one_sub_markGenFun_one_sub_le`) from the law form
`MarkedGaltonWatson.one_sub_integral_prod_le_realAction`, adding countably many types, degrees at
most `bd` and a real `y ∈ [0, 1]^V`. -/
example [Countable V] (hw : ∀ R, ∑' p, w R p = 1) {bd : ℕ} (hbd : ∀ R p, (c R p).degree ≤ bd)
    {y : V → ℝ} (hy0 : ∀ S, 0 ≤ y S) (hy1 : ∀ S, y S ≤ 1) (R : V) :
    1 - markGenFun w c (1 - fun S => ENNReal.ofReal (y S)) R ≤
      (markMeanKernel w c • fun S => ENNReal.ofReal (y S)) R := by
  have : ∀ R, IsProbabilityMeasure (Measure.sum fun p => w R p • Measure.dirac p) := fun R =>
    HasSum.isProbabilityMeasure_sum_dirac_ennreal (d := id) (by
      rw [← hw R]; exact ENNReal.summable.hasSum)
  have hz0 : ∀ S, 0 ≤ 1 - y S := fun S => by linarith [hy1 S]
  have hz1 : ∀ S, 1 - y S ≤ 1 := fun S => by linarith [hy0 S]
  rw [one_sub_ofReal_eq hy0, markGenFun_ofReal_eq_ofReal_integral hw hz0 hz1 R,
    markMeanKernel_eq_meanKernel_offspringLaw,
    MarkedGaltonWatson.meanKernel_smul_ofReal_apply measurableChildren_of_discrete hbd hy0 hy1 R,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (integral_nonneg fun x =>
      (MarkedGaltonWatson.finsuppProd_pow_mem_Icc hz0 hz1 (c R x)).1)]
  have h := MarkedGaltonWatson.one_sub_integral_prod_le_realAction
    (μ := fun R => Measure.sum fun p => w R p • Measure.dirac p) measurableChildren_of_discrete
    hbd hy0 hy1 R
  rw [MarkedGaltonWatson.realAction_meanKernel_eq_integral measurableChildren_of_discrete hbd hy0
    hy1 R] at h
  exact ENNReal.ofReal_le_ofReal h

/-- The row tangent bound `M y ≤ bd (1 − f(1 − y))`
(`MultitypeGaltonWatson.markMeanKernel_smul_le_mul_one_sub_markGenFun_one_sub`) from the law form
`MarkedGaltonWatson.realAction_le_mul_one_sub_integral_prod`, adding countably many types and a
real `y ∈ [0, 1]^V`. -/
example [Countable V] (hw : ∀ R, ∑' p, w R p = 1) {bd : ℕ} (hbd : ∀ R p, (c R p).degree ≤ bd)
    {y : V → ℝ} (hy0 : ∀ S, 0 ≤ y S) (hy1 : ∀ S, y S ≤ 1) (R : V) :
    (markMeanKernel w c • fun S => ENNReal.ofReal (y S)) R ≤
      bd * (1 - markGenFun w c (1 - fun S => ENNReal.ofReal (y S)) R) := by
  have : ∀ R, IsProbabilityMeasure (Measure.sum fun p => w R p • Measure.dirac p) := fun R =>
    HasSum.isProbabilityMeasure_sum_dirac_ennreal (d := id) (by
      rw [← hw R]; exact ENNReal.summable.hasSum)
  have hz0 : ∀ S, 0 ≤ 1 - y S := fun S => by linarith [hy1 S]
  have hz1 : ∀ S, 1 - y S ≤ 1 := fun S => by linarith [hy0 S]
  rw [one_sub_ofReal_eq hy0, markGenFun_ofReal_eq_ofReal_integral hw hz0 hz1 R,
    markMeanKernel_eq_meanKernel_offspringLaw,
    MarkedGaltonWatson.meanKernel_smul_ofReal_apply measurableChildren_of_discrete hbd hy0 hy1 R,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (integral_nonneg fun x =>
      (MarkedGaltonWatson.finsuppProd_pow_mem_Icc hz0 hz1 (c R x)).1), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have h := MarkedGaltonWatson.realAction_le_mul_one_sub_integral_prod
    (μ := fun R => Measure.sum fun p => w R p • Measure.dirac p) measurableChildren_of_discrete
    hbd hy0 hy1 R
  rw [MarkedGaltonWatson.realAction_meanKernel_eq_integral measurableChildren_of_discrete hbd hy0
    hy1 R] at h
  exact ENNReal.ofReal_le_ofReal h

end MultitypeGaltonWatson

end
