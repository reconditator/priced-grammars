/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
public import PricedGrammars.DerivationLaw.Collision.PoweredSums
import PricedGrammars.Classical.Probability.CollisionImage
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment

/-!
# Images of two independent derivations collide at least as often as the derivations

For proper subcritical rows `Q` and the derivation law `P = G.derivationMeasure Q hQp s` from a
start `s`, let `φ` map the derivations from `s` into any type. Two independent draws from `P` have
the same image with probability `∑' y, P(φ = y)²`; this is at least the collision probability
`G.collisionProbability Q s` of the rows, with equality exactly when `φ` is injective on the
support of `P`. This restates, at the derivation law and against the collision probability, the
general facts `MeasureTheory.Measure.prod_setOf_comp_eq`,
`MeasureTheory.tsum_measure_singleton_mul_le_tsum_fiber_mul` and
`MeasureTheory.tsum_measure_singleton_mul_eq_tsum_fiber_mul_iff`
(`PricedGrammars.Classical.Probability.CollisionImage`); the yield is the case read in
`PricedGrammars.StructureChange.YieldCollision`.

## Main results

* `Skeleton.collisionProbability_le_tsum_fiber_mul` — proper subcritical rows, any map `φ`: the
  same-image identity under `P.prod P`, the inequality against `G.collisionProbability Q s`, and
  its equality case.

## Modeling decisions

* The collision probability `G.collisionProbability Q s` is the sum of the squared derivation
  probabilities under `Q`; under proper subcritical rows it is the coincidence probability of two
  draws from `P`, since `P {τ}` is the probability of `τ`
  (`RootConditioning.derivationMeasure_singleton`).
* No measure is formed on the image type: its law is read through the fibres `{τ | φ τ = y}`.

## Scope

* Proper subcritical rows only; the derivation law of other rows is not treated here.

## Tags

collision probability, image law, derivation law
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

/-- **Images collide at least as often as derivations.** For proper subcritical rows `Q` and any
map `φ` of the derivations from `s`, under `P = G.derivationMeasure Q hQp s`: two independent draws
have the same image with probability `∑' y, P(φ = y)²`, which is at least the collision probability
of `Q` from `s`, with equality exactly when `φ` is injective on the support of `P`. -/
theorem collisionProbability_le_tsum_fiber_mul {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (Q : G.ProdFun)
    (hQp : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) (s : V) {Y : Type*}
    (φ : G.Derivation s → Y) :
    ((G.derivationMeasure Q hQp s).prod (G.derivationMeasure Q hQp s)) {p | φ p.1 = φ p.2} =
        ∑' y, G.derivationMeasure Q hQp s {τ | φ τ = y} *
          G.derivationMeasure Q hQp s {τ | φ τ = y} ∧
      G.collisionProbability Q s ≤ ∑' y, G.derivationMeasure Q hQp s {τ | φ τ = y} *
          G.derivationMeasure Q hQp s {τ | φ τ = y} ∧
      (G.collisionProbability Q s = ∑' y, G.derivationMeasure Q hQp s {τ | φ τ = y} *
          G.derivationMeasure Q hQp s {τ | φ τ = y} ↔
        Set.InjOn φ {τ | 0 < G.derivationMeasure Q hQp s {τ}}) := by
  have : IsProbabilityMeasure (G.derivationMeasure Q hQp s) :=
    isProbabilityMeasure_derivationMeasure hQp hsub s
  have hcol : G.collisionProbability Q s =
      ∑' τ, G.derivationMeasure Q hQp s {τ} * G.derivationMeasure Q hQp s {τ} := by
    rw [collisionProbability_eq, poweredSum_eq]
    refine tsum_congr fun τ => ?_
    rw [RootConditioning.derivationMeasure_singleton G hQp hsub, ENNReal.rpow_two, sq]
  refine ⟨Measure.prod_setOf_comp_eq _ _ φ, ?_, ?_⟩
  · rw [hcol]
    exact tsum_measure_singleton_mul_le_tsum_fiber_mul _ _ φ
  · rw [hcol]
    exact tsum_measure_singleton_mul_eq_tsum_fiber_mul_iff _ φ

end Skeleton

end PricedGrammars
