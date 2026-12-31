/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Classical.NonnegMatrix.RealRadius
public import PricedGrammars.DerivationLaw.Census.TangentInterceptWitnesses
public import PricedGrammars.Estimation.CorpusCounts

/-!
# Witness: anchoring cannot be dropped

On the one-rule grammar `S → ⟨S⟩ | ε` (`RigidSelfLoopWitness.skeleton`, a rigid cyclic component of
one rule: a self-loop of the dependency graph), the count
vector carrying one use of the self-reference and none of the terminal production describes a
cycle that receives neither root mass nor inflow from outside. It conserves flow with root mass
zero, it is not anchored, and its count matrix is the `1 × 1` matrix `(1)`, of spectral radius
exactly one. The grammar is admissible at some charge. So the conclusion "the count matrix of a
flow-conserving count vector has radius below one" needs the anchoring hypothesis.

## Main results

* `AnchoringWitness.anchoring_needed` — the four facts together.

## Modeling decisions

* The grammar is `RigidSelfLoopWitness.skeleton`: one rule, a production `true` referencing the rule
  once and a terminal production `false`. The count vector is written as the literal
  `fun _ p => cond p 1 0`.
* The radius is `Matrix.realRadius`, the real part of the complex spectral radius of the matrix.

## Scope

This is a single witness grammar; it shows that the anchoring hypothesis cannot be
dropped, and claims nothing about other grammars.

## Tags

witness
-/

@[expose] public section

namespace PricedGrammars

namespace AnchoringWitness

open Skeleton RigidSelfLoopWitness

/-- **Anchoring is needed.** On `S → ⟨S⟩ | ε`, the count vector with one use of the self-reference
and none of the terminal production conserves flow with root mass zero, is not anchored, has a
count matrix of radius one, and the grammar is admissible at some charge. -/
theorem anchoring_needed :
    skeleton.ConservesFlow (fun _ p => cond (show Bool from p) (1 : ℝ) 0) 0 ∧
    ¬ skeleton.IsAnchored (fun _ p => cond (show Bool from p) (1 : ℝ) 0) 0 ∧
    Matrix.realRadius (skeleton.countMatrix (fun _ p => cond (show Bool from p) (1 : ℝ) 0)) = 1 ∧
    ∃ γ, skeleton.IsAdmissibleGrammar () γ := by
  have hmass : skeleton.ruleMass (fun _ p => cond (show Bool from p) (1 : ℝ) 0) () = 1 := by
    rw [ruleMass_apply]
    exact (Fintype.sum_bool _).trans (by norm_num)
  refine ⟨⟨fun _ p => ?_, fun _ => le_rfl, fun R => ?_⟩, fun h => ?_, ?_, ?_⟩
  · cases (show Bool from p) <;> norm_num
  · rw [countInflow_apply, Fintype.sum_unique, Fintype.sum_bool]
    cases R
    rw [hmass]
    norm_num
  · obtain ⟨T, hT, -⟩ := h () (by rw [hmass]; exact one_pos)
    exact lt_irrefl 0 hT
  · rw [Matrix.realRadius_unit] <;>
      rw [countMatrix_apply, hmass, Fintype.sum_bool] <;> norm_num
  · refine ⟨fun _ _ => 1, fun R => ?_, skeleton_productive,
      IsPositiveCharge.isActiveCharge (fun _ _ => one_pos) ()⟩
    cases R
    exact .refl

end AnchoringWitness

end PricedGrammars
