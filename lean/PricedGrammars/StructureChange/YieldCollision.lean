/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.DerivationLaw.Collision.PoweredSums
public import PricedGrammars.Estimation.ShareScore
public import PricedGrammars.Pricing.GatedShare
public import PricedGrammars.StructureChange.YieldImages
import PricedGrammars.Classical.Probability.CollisionImage
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.Estimation.ShareLocalAsymptoticNormality
import PricedGrammars.Pricing.ShareIdentifiability

/-!
# Two draws print the same sentence at least as often as they are the same derivation

Let `G` be a grammar with start `s` and bodies `β`, and `P = G.shareLaw cut γ m s` a priced law. Two
independent draws from `P` are the same derivation with probability `∑' τ, P {τ} * P {τ}` (the
collision probability of `P`) and print the same sentence with probability
`∑' w, P(β.stringObs s w) * P(β.stringObs s w)`. The second is at least the first. For a priced law
of an admissible grammar at a closed share vector with productive support the two are equal exactly
when the bodies are unambiguous on the support of `P`; at a share vector, exactly when the bodies
are unambiguous from `s`.

## Main results

* `Skeleton.BodyAssignment.tsum_singleton_mul_le_tsum_stringObs_mul` — the sentence collision
  probability is at least the derivation collision probability (no hypothesis).
* `Skeleton.BodyAssignment.tsum_singleton_mul_eq_tsum_stringObs_mul_iff` — admissible charge, closed
  share vector with productive support, either arm: equality exactly when the bodies are unambiguous
  on `{τ | 0 < P {τ}}`.
* `Skeleton.BodyAssignment.tsum_singleton_mul_eq_tsum_stringObs_mul_iff_unambiguous` —
  admissible charge, share vector, either arm: equality exactly when the bodies are unambiguous
  from `s`.
* `Skeleton.BodyAssignment.tsum_singleton_mul_eq_collisionProbability` — proper subcritical drawn
  rows `Q = G.drawnChart cut γ m`: the derivation collision sum of `P` is
  `G.collisionProbability Q s`.
* `Skeleton.BodyAssignment.collisionProbability_le_prod_yield_eq`,
  `Skeleton.BodyAssignment.collisionProbability_eq_prod_yield_eq_iff` — under the same hypotheses,
  the probability under `P.prod P` of `{yield τ₁ = yield τ₂}` is at least
  `G.collisionProbability Q s`, with equality exactly when the bodies are unambiguous on
  `{τ | 0 < P {τ}}`.

## Modeling decisions

* No measure on words is formed: the chance that two draws print the same sentence is the sum of
  the squared masses `P(β.stringObs s w)` of the string observations, which is the probability of
  the same-yield pairs under `P.prod P` (`MeasureTheory.Measure.prod_setOf_comp_eq`).
* Both chances are read in `ℝ≥0∞`; the derivation collision sum is the probability of the diagonal
  under `P.prod P` (`MeasureTheory.Measure.prod_setOf_fst_eq_snd`).
* `G.collisionProbability Q s` is defined for any rows `Q` as the sum `∑' τ, Q(τ)^2` of the rows'
  derivation probabilities; it is the collision sum of `P` when `Q` is the drawn rows of the same
  arm `cut` and those rows are proper and subcritical (so that `P {τ}` is the rows' probability of
  `τ`). An admissible charge and a closed share vector with productive support supply both
  (`Skeleton.drawnChart_gated_safe`).
* The equality cases read only that `P` is a probability law
  (`Skeleton.isProbabilityMeasure_shareLaw_of_gated`) and, at a share vector, that every
  derivation from `s` has positive mass (`Skeleton.shareLaw_singleton`).

## Scope

* The point-mass inequality holds for every share family and charge; its equality cases ask an
  admissible charge (the general charge) and a closed share vector with productive support (resp. a
  share vector). The statements through `G.collisionProbability` ask proper subcritical drawn rows.
* Nothing is said about how far apart the two chances are when the bodies are ambiguous.

## Tags

collision probability, yield, string law, unambiguous grammar
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

namespace BodyAssignment

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} (s : V) {T : Type*}
  (β : G.BodyAssignment T)

/-- **Sentences collide at least as often as derivations.** For the priced law `P` at any charge and
shares, on either arm, two independent draws print the same sentence at least as often as they are
the same derivation; where the drawn rows are not proper or not subcritical, `P` is the zero measure
and both sides are `0`. -/
theorem tsum_singleton_mul_le_tsum_stringObs_mul (cut : Bool) (γ m : G.ProdFun) :
    ∑' τ : G.Derivation s, G.shareLaw cut γ m s {τ} * G.shareLaw cut γ m s {τ} ≤
      ∑' w : List T, G.shareLaw cut γ m s (β.stringObs s w) *
        G.shareLaw cut γ m s (β.stringObs s w) :=
  tsum_measure_singleton_mul_le_tsum_fiber_mul _ _ β.yield

/-- **Equal collision chances exactly on an unambiguous support.** For a priced law `P` of an
admissible grammar at a closed share vector with productive support, on either arm, two draws print
the same sentence exactly as often as they are the same derivation iff the bodies are unambiguous on
the support of `P`. -/
theorem tsum_singleton_mul_eq_tsum_stringObs_mul_iff {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m : G.ProdFun}
    (hm : (G.cutIf cut).IsGatedClosedShare m) :
    ∑' τ : G.Derivation s, G.shareLaw cut γ m s {τ} * G.shareLaw cut γ m s {τ} =
        ∑' w : List T, G.shareLaw cut γ m s (β.stringObs s w) *
          G.shareLaw cut γ m s (β.stringObs s w) ↔
      β.UnambiguousOn s {τ | 0 < G.shareLaw cut γ m s {τ}} := by
  have := isProbabilityMeasure_shareLaw_of_gated G s hadm cut hm
  exact tsum_measure_singleton_mul_eq_tsum_fiber_mul_iff _ β.yield

/-- **At a share vector, equal collision chances exactly for unambiguous bodies.** For the priced
law of an admissible grammar at a share vector, on either arm, two draws print the same sentence
exactly as often as they are the same derivation iff the bodies are unambiguous from `s`. -/
theorem tsum_singleton_mul_eq_tsum_stringObs_mul_iff_unambiguous {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m : G.ProdFun} (hm : G.IsShareVector m) :
    ∑' τ : G.Derivation s, G.shareLaw cut γ m s {τ} * G.shareLaw cut γ m s {τ} =
        ∑' w : List T, G.shareLaw cut γ m s (β.stringObs s w) *
          G.shareLaw cut γ m s (β.stringObs s w) ↔
      β.Unambiguous s := by
  have hg : (G.cutIf cut).IsGatedClosedShare m :=
    IsGatedClosedShare.of_pos (cutIf_productive G cut hadm.productive) hm.1 hm.2
  have hsupp : {τ : G.Derivation s | 0 < G.shareLaw cut γ m s {τ}} = Set.univ :=
    Set.eq_univ_of_forall fun τ => by
      rw [Set.mem_ofPred_eq, shareLaw_singleton hadm cut hm]
      exact ENNReal.ofReal_pos.2 (Real.exp_pos _)
  rw [β.tsum_singleton_mul_eq_tsum_stringObs_mul_iff s hadm cut hg, hsupp,
    unambiguousOn_univ_iff]

/-- **The derivation collision sum is the collision probability of the drawn rows.** When the
drawn rows `Q = G.drawnChart cut γ m` are proper and subcritical, the chance
`∑' τ, P {τ} * P {τ}` that two independent draws from `P = G.shareLaw cut γ m s` are the same
derivation is `G.collisionProbability Q s`. -/
theorem tsum_singleton_mul_eq_collisionProbability {cut : Bool} {γ m : G.ProdFun}
    (hP : G.IsProperLaw (G.drawnChart cut γ m)) (hsub : G.IsSubcriticalLaw (G.drawnChart cut γ m)) :
    ∑' τ : G.Derivation s, G.shareLaw cut γ m s {τ} * G.shareLaw cut γ m s {τ} =
      G.collisionProbability (G.drawnChart cut γ m) s := by
  rw [collisionProbability_eq, poweredSum_eq, shareLaw_of_isProperLaw _ cut γ m s hP]
  refine tsum_congr fun τ => ?_
  rw [RootConditioning.derivationMeasure_singleton G hP hsub, ENNReal.rpow_two, sq]

/-- **Two draws print the same sentence at least as often as the collision probability.** When the
drawn rows `Q = G.drawnChart cut γ m` are proper and subcritical, the probability under
`P.prod P`, `P = G.shareLaw cut γ m s`, that two independent draws print the same sentence is at
least `G.collisionProbability Q s`. -/
theorem collisionProbability_le_prod_yield_eq {cut : Bool} {γ m : G.ProdFun}
    (hP : G.IsProperLaw (G.drawnChart cut γ m)) (hsub : G.IsSubcriticalLaw (G.drawnChart cut γ m)) :
    G.collisionProbability (G.drawnChart cut γ m) s ≤
      ((G.shareLaw cut γ m s).prod (G.shareLaw cut γ m s))
        {p | β.yield p.1 = β.yield p.2} := by
  rw [← tsum_singleton_mul_eq_collisionProbability s hP hsub, Measure.prod_setOf_comp_eq]
  exact β.tsum_singleton_mul_le_tsum_stringObs_mul s cut γ m

/-- **Equality with the collision probability exactly on an unambiguous support.** When the drawn
rows `Q = G.drawnChart cut γ m` are proper and subcritical, the probability that two independent
draws from `P = G.shareLaw cut γ m s` print the same sentence equals `G.collisionProbability Q s`
iff the bodies are unambiguous on the support of `P`. -/
theorem collisionProbability_eq_prod_yield_eq_iff {cut : Bool} {γ m : G.ProdFun}
    (hP : G.IsProperLaw (G.drawnChart cut γ m)) (hsub : G.IsSubcriticalLaw (G.drawnChart cut γ m)) :
    G.collisionProbability (G.drawnChart cut γ m) s =
        ((G.shareLaw cut γ m s).prod (G.shareLaw cut γ m s))
          {p | β.yield p.1 = β.yield p.2} ↔
      β.UnambiguousOn s {τ | 0 < G.shareLaw cut γ m s {τ}} := by
  have : IsProbabilityMeasure (G.shareLaw cut γ m s) := by
    rw [shareLaw_of_isProperLaw _ cut γ m s hP]
    exact isProbabilityMeasure_derivationMeasure hP hsub s
  rw [← tsum_singleton_mul_eq_collisionProbability s hP hsub, Measure.prod_setOf_comp_eq]
  exact tsum_measure_singleton_mul_eq_tsum_fiber_mul_iff _ β.yield

end BodyAssignment

end Skeleton

end PricedGrammars
