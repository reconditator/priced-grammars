/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
public import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
public import PricedGrammars.Sweep.Ramp.RampBudgetStages
import PricedGrammars.ChargedOperator.MeanMatrixMulVec
import PricedGrammars.Pricing.ExpectedChargeSupersolutions
import PricedGrammars.Sweep.Ramp.RampFlatBaseObjective

/-!
# Witness: at a base not uniform within a size the ramp is not the law of greatest entropy

On `S → a | b` with the base law `(9/10, 1/10)` the two derivations have the same size and different
masses. The ramp keeps their ratio at the first stage, and the law of greatest entropy under a price
per node and a price per expected repeat gives them equal masses
(`Ramp.classUniform_of_forall_lagrangian_le`). So at every strength some law on the two derivations
has a smaller penalised objective than the ramp, against every reference law that charges both and
is uniform within their size.

## Main definitions

* `RampBaseUniformWitness.twoWordSkeleton`, `RampBaseUniformWitness.skewLaw`,
  `RampBaseUniformWitness.skewBase` — the skeleton, its law `(9/10, 1/10)` and the base.

## Main results

* `RampBaseUniformWitness.exists_lagrangian_lt` — at the first stage of any checkpoints with slack,
  for every repeat measure, every strength and every reference law that charges both derivations and
  is uniform within their size, some law has a smaller penalised objective than the ramp.

## Modeling decisions

* The penalised objective is `Ramp.lagrangian` at a reference law uniform within every size: less
  the entropy, plus a price that depends on the size alone, plus the strength times the repeats.

## Scope

* One grammar, at the first stage. The general statement is
  `Skeleton.exists_lagrangian_lt_truncatedProjection`.

## Tags

witness, ramp, entropy, penalised objective, flat law
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace PricedGrammars

namespace RampBaseUniformWitness

open Skeleton DerivationLaw Ramp

/-- The skeleton `S → a | b`: one rule with two productions and no reference. -/
def twoWordSkeleton : Skeleton Unit where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ _ _ := 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The law `(9/10, 1/10)` on `S → a | b`. -/
noncomputable def skewLaw : twoWordSkeleton.ProdFun :=
  fun _ (p : Bool) => if p = true then 9 / 10 else 1 / 10

/-- The law `(9/10, 1/10)` on `S → a | b` is proper. -/
theorem skewLaw_isProperLaw : twoWordSkeleton.IsProperLaw skewLaw := by
  refine ⟨fun _ p => ?_, fun _ => ?_⟩
  · cases p
    · change (0 : ℝ) ≤ 1 / 10
      norm_num
    · change (0 : ℝ) ≤ 9 / 10
      norm_num
  · change ∑ p : Bool, (if p = true then (9 / 10 : ℝ) else 1 / 10) = 1
    rw [Fintype.sum_bool]
    norm_num

/-- The law `(9/10, 1/10)` on `S → a | b` is subcritical: nothing is referenced. -/
theorem skewLaw_isSubcriticalLaw : twoWordSkeleton.IsSubcriticalLaw skewLaw := by
  refine (twoWordSkeleton.isSubcriticalLaw_iff_exists_one_add_mulVec_le skewLaw_isProperLaw.1).2
    ⟨fun _ => 1, fun _ => zero_le_one, fun R => ?_⟩
  rw [Skeleton.mulVec_meanMatrix_apply]
  have h : ∀ (p : twoWordSkeleton.Production R) (S : Unit),
      (twoWordSkeleton.mult R p S : ℝ) = 0 := fun _ _ => Nat.cast_zero
  simp [h]

/-- The derivation of `S → a | b` with the one node `p`. -/
def word (p : Bool) : twoWordSkeleton.Derivation () :=
  .node (show twoWordSkeleton.Production () from p) fun _ i => Fin.elim0 i

/-- The base law of the witness: the derivation law of `(9/10, 1/10)` on `S → a | b`. -/
noncomputable def skewBase : ProbabilityMeasure (twoWordSkeleton.Derivation ()) :=
  ⟨twoWordSkeleton.derivationMeasure skewLaw skewLaw_isProperLaw (),
    isProbabilityMeasure_derivationMeasure skewLaw_isProperLaw skewLaw_isSubcriticalLaw ()⟩

/-- Under the base law of the witness on `S → a | b`, the mass of the derivation `p` is its
probability in the law `(9/10, 1/10)`. -/
theorem skewBase_word (p : Bool) :
    (skewBase : Measure (twoWordSkeleton.Derivation ())) {word p} =
      ENNReal.ofReal (if p = true then 9 / 10 else 1 / 10) := by
  refine (RootConditioning.derivationMeasure_singleton _ skewLaw_isProperLaw
    skewLaw_isSubcriticalLaw (word p)).trans ?_
  congr 1
  refine (Derivation.prob_node skewLaw _ _).trans ?_
  have : IsEmpty (Σ S : Unit, Fin (twoWordSkeleton.mult () p S)) := ⟨fun c => Fin.elim0 c.2⟩
  rw [Fintype.prod_empty, mul_one]
  rfl

/-- **The ramp at the base `(9/10, 1/10)` on `S → a | b` is not the most varied law.** At the first
stage of any checkpoints with slack, for every repeat measure, every strength `λ` and every
reference law `P₀` that charges both derivations and is uniform within their size, some law on the
two derivations has a smaller penalised objective against `P₀` than the ramp. -/
theorem exists_lagrangian_lt (P₀ : ProbabilityMeasure (twoWordSkeleton.Derivation ()))
    (hP0 : ∀ τ, (P₀ : Measure (twoWordSkeleton.Derivation ())) {τ} ≠ 0)
    (hPu : ∀ τ τ' : twoWordSkeleton.Derivation (), nodeCount τ = nodeCount τ' →
      (P₀ : Measure (twoWordSkeleton.Derivation ())) {τ} =
        (P₀ : Measure (twoWordSkeleton.Derivation ())) {τ'})
    (R : RepeatMeasure (twoWordSkeleton.Derivation ())) {N : ℕ → ℕ} {σ : ℝ}
    (hN : StageClock.IsSlackCheckpoints N σ)
    (law : ℕ → ProbabilityMeasure (twoWordSkeleton.Derivation ())) (lam : ℝ≥0) :
    ∃ Q : ProbabilityMeasure (twoWordSkeleton.Derivation ()),
      lagrangian (P₀ : Measure (twoWordSkeleton.Derivation ())) R
          (StageClock.earlierStages N law 0) (StageClock.stageDrawCount N (N 1) 0) lam
          (Q : Measure (twoWordSkeleton.Derivation ())) <
        lagrangian (P₀ : Measure (twoWordSkeleton.Derivation ())) R
          (StageClock.earlierStages N law 0) (StageClock.stageDrawCount N (N 1) 0) lam
          (truncatedProjection skewBase nodeCount ⊤ R (StageClock.earlierStages N law 0)
            (StageClock.stageDrawCount N (N 1) 0) lam :
              Measure (twoWordSkeleton.Derivation ())) := by
  refine exists_lagrangian_lt_truncatedProjection twoWordSkeleton () skewBase P₀
    (τ₁ := word true) (τ₂ := word false) ?_ ?_ hP0 hPu R hN law 0
    (fun i hi => absurd hi (Nat.not_lt_zero i)) lam
  · rfl
  · rw [skewBase_word, skewBase_word]
    intro h
    have := (ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)).1 h
    norm_num at this

end RampBaseUniformWitness

end PricedGrammars
