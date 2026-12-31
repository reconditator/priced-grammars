/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.TangentInterceptWitnesses
import PricedGrammars.Pricing.ExpectedChargeSupersolutions

/-!
# The stay-and-exit law on the one-rule grammar `S → ⟨S⟩ | a`

On the one-rule grammar `RigidSelfLoopWitness.skeleton` (the stay `true` refers to the rule once,
the exit `false` refers to nothing), the law `(q, 1 − q)` on the stay and the exit, and the three
facts that make it readable for `0 < q < 1`: it is proper, strictly positive and subcritical.

These facts are read by `PricedGrammars.Witness.ChargeInferenceWitness`, which shows
that such a law need not be priced at equal shares by any positive charge.

## Main definitions

* `StayExitInference.law` — the law `(q, 1 − q)` on the stay and the exit.

## Main results

* `StayExitInference.law_isPositiveLaw`, `StayExitInference.law_isProperLaw`,
  `StayExitInference.law_isSubcriticalLaw` — for `0 < q < 1` the law is strictly positive, proper
  and subcritical (its mean matrix is the one entry `q`).

## Modeling decisions

* The law is named by its two rows on a fixed skeleton; it is the input of the questions asked
  about it (`StayExitInference.stayExit_inference_witness`, whether a positive charge prices it at
  equal shares, and `RigidSelfLoopWitness.escort_not_rowwise_witness`, the escort of its powers),
  not the pricing output of a charge and a share vector.

## Scope

* One skeleton and one one-parameter family of laws; `q` outside `(0, 1)` is not covered.
* This is witness data: it guards `StayExitInference.stayExit_inference_witness` (at `q ≥ 1/2` the
  law is proper and subcritical yet no positive charge prices it at equal shares) and
  `RigidSelfLoopWitness.escort_not_rowwise_witness` (the escort is not the row raised to a power and
  renormalised).

## Tags

witness, one-rule grammar, rigid component, derivation law
-/

@[expose] public section

namespace PricedGrammars.StayExitInference

open Matrix PricedGrammars.Skeleton PricedGrammars.RigidSelfLoopWitness in
/-- **The stay-and-exit law `(q, 1 − q)` on the one-rule grammar**: the stay `true` gets `q`, the
exit `false` gets `1 − q`. -/
noncomputable def law (q : ℝ) : PricedGrammars.RigidSelfLoopWitness.skeleton.ProdFun :=
  fun (_ : Unit) (p : Bool) => if p then q else 1 - q

open Matrix PricedGrammars.Skeleton PricedGrammars.RigidSelfLoopWitness in
/-- **The stay-and-exit law `(q, 1 − q)` on the one-rule grammar is strictly positive** for
`0 < q < 1`. -/
theorem law_isPositiveLaw {q : ℝ} (hq0 : (0 : ℝ) < q) (hq1 : q < (1 : ℝ)) :
    PricedGrammars.RigidSelfLoopWitness.skeleton.IsPositiveLaw
    (PricedGrammars.StayExitInference.law q) := by
  intro R p
  cases p
  · rw [show law q R false = 1 - q from rfl]
    linarith
  · rw [show law q R true = q from rfl]
    exact hq0

open Matrix PricedGrammars.Skeleton PricedGrammars.RigidSelfLoopWitness in
/-- **The stay-and-exit law `(q, 1 − q)` on the one-rule grammar is proper** for `0 < q < 1`. -/
theorem law_isProperLaw {q : ℝ} (hq0 : (0 : ℝ) < q) (hq1 : q < (1 : ℝ)) :
    PricedGrammars.RigidSelfLoopWitness.skeleton.IsProperLaw
    (PricedGrammars.StayExitInference.law q) := by
  refine ⟨fun R p => (law_isPositiveLaw hq0 hq1 R p).le, fun R => ?_⟩
  rw [Fintype.sum_bool, show law q R true = q from rfl, show law q R false = 1 - q from rfl]
  ring

open Matrix PricedGrammars.Skeleton PricedGrammars.RigidSelfLoopWitness in
/-- **The stay-and-exit law `(q, 1 − q)` on the one-rule grammar is subcritical** for `0 < q < 1`:
its mean matrix is the one entry `q`. -/
theorem law_isSubcriticalLaw {q : ℝ} (hq0 : (0 : ℝ) < q) (hq1 : q < (1 : ℝ)) :
    PricedGrammars.RigidSelfLoopWitness.skeleton.IsSubcriticalLaw
    (PricedGrammars.StayExitInference.law q) := by
  refine isSubcriticalLaw_of_meanMatrix_mulVec_lt
    (fun R p => (law_isPositiveLaw hq0 hq1 R p).le) (d := fun _ => 1) (fun _ => one_pos)
    fun R => ?_
  have hentry : (skeleton.meanMatrix (law q)).mulVec (fun _ => 1) R = q := by
    rw [Matrix.mulVec]
    simp only [dotProduct, Skeleton.meanMatrix_apply, Finset.univ_unique,
      Finset.sum_singleton, mul_one]
    rw [Fintype.sum_bool, show law q R true = q from rfl, show law q R false = 1 - q from rfl,
      show ((skeleton.mult R true () : ℕ) : ℝ) = 1 by norm_num,
      show ((skeleton.mult R false () : ℕ) : ℝ) = 0 by norm_num]
    ring
  rw [hentry]
  exact hq1

end PricedGrammars.StayExitInference
