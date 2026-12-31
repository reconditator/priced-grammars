/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.RealRadius
public import PricedGrammars.Solver.ExpectedChargeCertificates
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegMatrix.BlockPowerSeries
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingProbability
import PricedGrammars.Pricing.ConditionedImport

/-!
# A witness: a start that finishes almost surely beside an unreached supercritical rule

The grammar `s → a`, `B → ⟨B⟩⟨B⟩ | b` (rules `s = 0`, `B = 1`) at the law `1` on `s → a`,
`3/5` on `B → ⟨B⟩⟨B⟩`, `2/5` on `B → b` is productive, the law is proper and
strictly positive, and a derivation from `s` finishes with probability one, yet the mean matrix
has spectral radius `6/5`: the rule `B`, which `s` does not reach, finishes with probability
`2/3` (the least root of `q = 2/5 + (3/5)q²`) and carries the radius. The skeleton is not
preconditioned at `s`, and the finishing criterion `q_s = 1 ⇔ ρ(M_Q) ≤ 1` of
`Skeleton.finishing_criterion` fails here: preconditioning cannot be dropped from it.

## Main definitions

* `UnreachedRuleWitness.graph` — the skeleton, on `Fin 2`.
* `UnreachedRuleWitness.law` — the law.

## Main results

* `UnreachedRuleWitness.productive`, `UnreachedRuleWitness.isProperLaw`,
  `UnreachedRuleWitness.isPositiveLaw` — the hypotheses of the criterion other than
  preconditioning hold.
* `UnreachedRuleWitness.not_isPreconditioned` — `B` is not reached from `s`.
* `UnreachedRuleWitness.extinctionVector_zero`, `UnreachedRuleWitness.extinctionVector_one` —
  `q_s = 1` and `q_B = 2/3`.
* `UnreachedRuleWitness.realRadius_meanMatrix` — `ρ(M_Q) = 6/5`.

## Modeling decisions

* The productions of `s` are indexed by `Fin 1` (`0 = a`), those of `B` by `Fin 2`
  (`0 = ⟨B⟩⟨B⟩`, `1 = b`). The skeleton carries no traversal cost.
* The finishing probabilities are `Skeleton.extinctionVector`; `q_B` is identified by the
  finishing equation and the leastness of `q` among nonnegative solutions.
* The law is an external law read on the skeleton, not a pricing output.

## Scope

One labelled witness grammar at one law. It shows that the finishing criterion needs every rule
reached from the start; it says nothing about other grammars or laws.

## Tags

witness
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace UnreachedRuleWitness

open Skeleton

/-- The skeleton `s → a`, `B → ⟨B⟩⟨B⟩ | b` on `Fin 2` (`s = 0`, `B = 1`; the one production of
`s` is `0 = a`, the productions of `B` are `0 = ⟨B⟩⟨B⟩` and `1 = b`), with no traversal cost. -/
abbrev graph : Skeleton (Fin 2) where
  Production := fun R => Fin (R.val + 1)
  eFin := fun _ => inferInstance
  nonempty := fun _ => inferInstance
  mult := fun R p S => if R = 1 ∧ p.val = 0 ∧ S = 1 then 2 else 0
  cost := fun _ _ => 0
  cost_nonneg := fun _ _ => le_refl 0

/-- The law `1` on `s → a`, `3/5` on `B → ⟨B⟩⟨B⟩` and `2/5` on `B → b`, on the skeleton `graph`. -/
noncomputable abbrev law : graph.ProdFun :=
  fun R p => if R = 0 then 1 else if p.val = 0 then 3 / 5 else 2 / 5

/-- Every rule of the skeleton `graph` derives a terminal string. -/
theorem productive : graph.Productive := by
  intro R
  refine IsProductive.step (Fin.last R.val) fun S hS => ?_
  exfalso
  fin_cases R <;> simp_all [Fin.last]

/-- The law `law` is proper on the skeleton `graph`. -/
theorem isProperLaw : graph.IsProperLaw law := by
  refine ⟨fun R p => ?_, fun R => ?_⟩
  · simp only [law]
    split_ifs <;> norm_num
  · fin_cases R
    · simp [law]
    · simp [law, Fin.sum_univ_succ]
      norm_num

/-- The law `law` is strictly positive on the skeleton `graph`. -/
theorem isPositiveLaw : graph.IsPositiveLaw law := by
  intro R p
  simp only [law]
  split_ifs <;> norm_num

/-- The skeleton `graph` is not preconditioned at `s`: the rule `B` is not reached. -/
theorem not_isPreconditioned : ¬ graph.IsPreconditioned 0 := by
  intro h
  have key : ∀ R, graph.Reach 0 R → R = 0 := by
    intro R hR
    induction hR with
    | refl => rfl
    | step _ p _ hm ih =>
      subst ih
      simp at hm
  exact absurd (key 1 (h 1)) (by decide)

/-- At the law `law` on the skeleton `graph`, a derivation from `s` finishes with probability one.
-/
theorem extinctionVector_zero : graph.extinctionVector law 0 = 1 := by
  rw [extinctionVector_eq_sum isProperLaw]
  simp [law]

/-- At the law `law` on the skeleton `graph`, a derivation from `B` finishes with probability `2/3`.
-/
theorem extinctionVector_one : graph.extinctionVector law 1 = 2 / 3 := by
  set q := graph.extinctionVector law 1 with hq
  have heq := extinctionVector_eq_sum isProperLaw 1
  simp [law, Fin.sum_univ_succ, Fin.prod_univ_succ] at heq
  have hle : q ≤ 2 / 3 := by
    refine extinctionVector_le_of_eq_sum isProperLaw.1 (x := ![1, 2 / 3])
      (fun R => by fin_cases R <;> norm_num) (fun R => ?_) 1
    fin_cases R
    · simp [law]
    · simp [law, Fin.sum_univ_succ, Fin.prod_univ_succ]
      norm_num
  nlinarith

/-- The mean matrix of the law `law` on the skeleton `graph` has spectral radius `6/5`. -/
theorem realRadius_meanMatrix : (graph.meanMatrix law).realRadius = 6 / 5 := by
  have hnn := graph.meanMatrix_nonneg isProperLaw.1
  refine le_antisymm ?_ ?_
  · refine Matrix.realRadius_le_of_mulVec_le hnn (v := fun _ => 1) (fun _ => one_pos)
      (by norm_num) fun i => ?_
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, meanMatrix_apply, law, Fin.sum_univ_succ]
      <;> norm_num
  · have h := Matrix.componentRadius_le_realRadius hnn {1}
    rw [Matrix.componentRadius_singleton hnn] at h
    refine le_trans (le_of_eq ?_) h
    simp [meanMatrix_apply, law]
    norm_num

end UnreachedRuleWitness

end PricedGrammars
