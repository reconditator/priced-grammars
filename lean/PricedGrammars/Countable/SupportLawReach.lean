/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ComponentFinishing
public import PricedGrammars.Countable.SupportSkeleton
import PricedGrammars.Countable.EveryRuleCanFinish
import PricedGrammars.Countable.LocalSurvival
import PricedGrammars.Countable.RowEntropy
import PricedGrammars.Countable.SecantWalkPreconditionAgreement

/-!
# A law read on its support and on what a start reaches there

A proper law may give a production probability zero. Its support is the skeleton of the productions
of positive probability, and a start reaches only some of the rules there. The law read on those
rules is strictly positive, has the finishing probabilities and the expected charges of the law
itself, and its skeleton is productive exactly when every rule reached can finish.

## Main results

* `CountableSkeleton.supportLaw_reach_readings` — the readings of a law on the part of its support
  that a start reaches.
* `CountableSkeleton.expectedCharge_restrictTo_of_closed` — the expected charge of a law read on a
  closed set of rules.

## Modeling decisions

* The support is `CountableSkeleton.ProperLaw.supportSkeleton`, the rules reached there are
  `CountableSkeleton.reachSet`, and the law on a set of rules is
  `CountableSkeleton.ProperLaw.restrictTo`.
* The charge is any function `γ ≥ 0`, so the expected size is the case of the unit charge.

## Scope

* The start is any rule. Nothing is said of a rule that the start does not reach.

## Tags

support, reachable rules, strictly positive law, expected charge, finishing
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **The expected charge on a closed set of rules**: on a set of rules that no reference leaves,
the law read there has the expected charge of the law, at every charge and every rule of the set. -/
theorem expectedCharge_restrictTo_of_closed (γ : ∀ R, G.Production R → ℝ≥0) (Q : G.ProperLaw)
    {A : Set V} (hA : ∀ R ∈ A, ∀ S, G.Refs R S → S ∈ A) (R : A) :
    (G.componentSkeleton A).expectedCharge (fun R p => γ R.1 p) (Q.restrictTo A).rows R =
      G.expectedCharge γ Q.rows R.1 := by
  have hC : ∀ a b, a ∈ A → b ∉ A → G.meanMatrix Q.rows a b = 0 := fun a b ha hb => by
    rw [meanMatrix_apply, ENNReal.tsum_eq_zero]
    intro p
    have hm : G.mult a p b = 0 := by
      by_contra hm
      exact hb (hA a ha b ⟨p, hm⟩)
    rw [hm, Nat.cast_zero, mul_zero]
  change (NonnegKernel.potential _ _) _ = (NonnegKernel.potential _ _) _
  rw [NonnegKernel.potential_apply, NonnegKernel.potential_apply]
  refine tsum_congr fun n => ?_
  rw [show (G.componentSkeleton A).meanMatrix (Q.restrictTo A).rows =
      (G.meanMatrix Q.rows).restrict A from meanMatrix_componentSkeleton Q.rows A,
    NonnegKernel.pow_smul_apply_eq_restrict_of_noExit hC]
  rfl

/-- **A law read on its support and on what a start reaches there**: the law is strictly positive on
that part, its finishing probabilities and its expected charge are those of the whole law at every
rule reached, and the part is productive exactly when every rule reached can finish. -/
theorem supportLaw_reach_readings (Q : G.ProperLaw) (γ : ∀ R, G.Production R → ℝ≥0) (s : V) :
    let S := Q.supportSkeleton
    let A := S.reachSet s
    IsPositiveLaw (Q.supportLaw.restrictTo A) ∧
      (∀ R : A, (S.componentSkeleton A).extinctionVector (Q.supportLaw.restrictTo A).rows R =
        G.extinctionVector Q.rows R.1) ∧
      (∀ R : A, (S.componentSkeleton A).expectedCharge (fun R p => γ R.1 p.1)
        (Q.supportLaw.restrictTo A).rows R = G.expectedCharge γ Q.rows R.1) ∧
      ((S.componentSkeleton A).Productive ↔ ∀ R ∈ A, 0 < G.extinctionVector Q.rows R) := by
  intro S A
  obtain ⟨hp, -, hq, -, -, hγ, -⟩ := Q.supportLaw_readings γ
  have hcl : ∀ R ∈ A, ∀ T, S.Refs R T → T ∈ A := reachSet_closed s
  have hpos : IsPositiveLaw (Q.supportLaw.restrictTo A) := ProperLaw.isPositiveLaw_restrictTo hp A
  have hq' : ∀ R : A, (S.componentSkeleton A).extinctionVector (Q.supportLaw.restrictTo A).rows R =
      G.extinctionVector Q.rows R.1 := fun R =>
    (extinctionVector_restrictTo_of_closed Q.supportLaw hcl R).trans (congrFun hq R.1)
  refine ⟨hpos, hq', fun R => ?_, ?_⟩
  · exact (expectedCharge_restrictTo_of_closed (fun R (p : S.Production R) => γ R p.1)
      Q.supportLaw hcl R).trans (congrFun hγ R.1)
  · rw [hpos.productive_iff_forall_extinctionVector_pos]
    exact ⟨fun h R hR => hq' ⟨R, hR⟩ ▸ h ⟨R, hR⟩, fun h R => (hq' R).symm ▸ h R.1 R.2⟩

end CountableSkeleton

end PricedGrammars
