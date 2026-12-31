/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Estimation.BranchingDivergenceWitness
public import PricedGrammars.Pricing.PricingOutput
public import PricedGrammars.Solver.ExpectedChargeCertificates
public import PricedGrammars.Witness.UnnormalizedSharePricingWitness
import Mathlib.Tactic.NormNum.RealSqrt
import PricedGrammars.Witness.DoublingFinishingChartWitness

/-!
# Witness: the laws of spectral radius one on two one-rule finite skeletons

* **The self-loop** `o → ⟨o⟩` (`UnnormalizedSharePricingWitness.selfLoop`, a finite skeleton
  that is not productive). Its only proper law gives the one production
  probability `1`; that law is strictly positive, its mean matrix has spectral radius `1`, and its
  finishing probability is `0`. So among the strictly positive laws the finishing laws are not
  the laws with `ρ(M_Q) ≤ 1`: the productive skeleton of
  `Skeleton.finishing_positiveLaws_frontier` cannot be dropped.
* **The doubling rule** `R → a | ⟨R⟩⟨R⟩` (`BranchingDivergence.treeSkeleton`). The closed form
  `P(a) = (1 + √(1 + 8s))/4` of the pricing at the profile `(s, 1 − s)`
  (`DoublingFinishingWitness.chart_eq`, at the unit charge, `0 < s < 1`) has the value `1/2` at the
  closed end `s = 0`, and the law `(1/2, 1/2)` has spectral radius `1`.

## Main results

* `UnnormalizedSharePricingWitness.selfLoop_finishing_ne_radius_le_one` — the self-loop facts.
* `DoublingFinishingWitness.closedForm_zero_halfLaw` — `φ(0) = 1/2`, and `ρ = 1` at `(1/2, 1/2)`.

## Modeling decisions

* Laws are row functions `G.ProdFun` with `Skeleton.IsProperLaw`; the strictly positive laws form
  the subtype used by `Skeleton.finishing_positiveLaws_frontier`. On the doubling rule the
  production `true` is `⟨R⟩⟨R⟩`, `false` is `a`; the law `(1/2, 1/2)` is the constant row `1/2`.

## Scope

* Witnesses only.

## Tags

witness, finite skeleton, spectral radius, finishing, productive, wall
-/

@[expose] public section

noncomputable section

namespace PricedGrammars

namespace UnnormalizedSharePricingWitness

open Skeleton

/-- **A productive skeleton is needed for the finishing laws to be `{ρ(M_Q) ≤ 1}`**: the
self-loop `o → ⟨o⟩` is not productive; every proper law gives its production
probability `1`, is strictly positive, has spectral radius `1` and finishes with probability `0`;
so among the strictly positive laws the finishing set differs from `{ρ(M_Q) ≤ 1}`. -/
theorem selfLoop_finishing_ne_radius_le_one :
    ¬ selfLoop.Productive ∧
      (∀ Q : selfLoop.ProdFun, selfLoop.IsProperLaw Q →
        selfLoop.IsPositiveLaw Q ∧ Q () 0 = 1 ∧ (selfLoop.meanMatrix Q).realRadius = 1 ∧
          selfLoop.extinctionVector Q () = 0) ∧
      {Q : {Q : selfLoop.ProdFun // selfLoop.IsProperLaw Q ∧ selfLoop.IsPositiveLaw Q} |
          ∀ R, selfLoop.extinctionVector Q.1 R = 1} ≠
        {Q | (selfLoop.meanMatrix Q.1).realRadius ≤ 1} := by
  have hlaw : ∀ Q : selfLoop.ProdFun, selfLoop.IsProperLaw Q →
      selfLoop.IsPositiveLaw Q ∧ Q () 0 = 1 ∧ (selfLoop.meanMatrix Q).realRadius = 1 ∧
        selfLoop.extinctionVector Q () = 0 := by
    intro Q hQ
    have h1 : Q () 0 = 1 := by simpa using hQ.2 ()
    have hgen : ∀ s : Unit → ℝ, selfLoop.generatingMap Q s = s := fun s => by
      funext R
      simp [generatingMap, h1]
    have hit : ∀ k, (selfLoop.generatingMap Q)^[k] 0 = 0 := fun k => by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, hgen]
    have hM : selfLoop.meanMatrix Q () () = 1 := by
      simp [meanMatrix_apply, h1]
    refine ⟨fun R p => ?_, h1, ?_, ?_⟩
    · rw [Subsingleton.elim p 0, Subsingleton.elim R (), h1]
      exact one_pos
    · rw [Matrix.realRadius_unit (by rw [hM]; exact zero_le_one), hM]
    · rw [extinctionVector_apply]
      simp [hit]
  refine ⟨fun hG => selfLoop_not_isProductive () (hG ()), hlaw, fun h => ?_⟩
  have hQ₀ : selfLoop.IsProperLaw (fun _ _ => 1) := ⟨fun _ _ => zero_le_one, fun _ => by simp⟩
  set Q₀ : {Q : selfLoop.ProdFun // selfLoop.IsProperLaw Q ∧ selfLoop.IsPositiveLaw Q} :=
    ⟨fun _ _ => 1, hQ₀, (hlaw _ hQ₀).1⟩
  have hmem : Q₀ ∈ {Q : {Q : selfLoop.ProdFun // selfLoop.IsProperLaw Q ∧
      selfLoop.IsPositiveLaw Q} | (selfLoop.meanMatrix Q.1).realRadius ≤ 1} :=
    (hlaw _ hQ₀).2.2.1.le
  rw [← h] at hmem
  have := (hlaw _ hQ₀).2.2.2
  rw [hmem ()] at this
  exact one_ne_zero this

end UnnormalizedSharePricingWitness

namespace DoublingFinishingWitness

open BranchingDivergence

/-- **The closed end of the coordinate**: the closed form `(1 + √(1 + 8s))/4` is `1/2` at `s = 0`,
and the law `(1/2, 1/2)` on `R → a | ⟨R⟩⟨R⟩` has spectral radius `1`. -/
theorem closedForm_zero_halfLaw :
    (1 + √(1 + 8 * 0)) / 4 = (1 / 2 : ℝ) ∧
      (treeSkeleton.meanMatrix fun _ _ => 1 / 2).realRadius = 1 := by
  have h0 : (1 + √(1 + 8 * 0)) / 4 = (1 / 2 : ℝ) := by norm_num
  refine ⟨h0, ?_⟩
  have h := finishingLaws_image.2.2.2.1
  have hlaw : (fun (_ : Unit) (p : treeSkeleton.Production ()) =>
      cond p (1 - (1 + √(1 + 8 * 0)) / 4) ((1 + √(1 + 8 * 0)) / 4)) = fun _ _ => 1 / 2 := by
    funext _ p
    rw [h0]
    cases p <;> norm_num
  rwa [hlaw] at h

end DoublingFinishingWitness

end PricedGrammars
