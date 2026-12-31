/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.Corpus

/-!
# The joint index of the fully-observed corpus statistics

The two pooled estimators a fully-observed corpus supplies — the production frequencies
`P̂(p ∣ R)` and the subtree sizes `Ê(S)` — are ratios of sample totals of per-tree statistics.
This file reads them as **one** family indexed by

`Idx G = (Σ T : V, G.Production T) ⊕ V`

and names its numerator and denominator statistics: the production count or the subtree total
over the visit count of the coordinate's rule. The flow-conservation bound that dominates a
production count by its rule's visit count, `JointEstimator.derivProductionCount_le_derivVisits`,
is in `PricedGrammars.DerivationLaw.Visitation.CountFlow`.

## Main definitions

* `Idx` — the joint coordinate index `(Σ T, G.Production T) ⊕ V`.
* `ruleOf` — the rule a joint coordinate reads its denominator at.
* `jointNum`, `jointDen` — the numerator and denominator statistics of the
  joint family.

## Main results

* `JointEstimator.jointNum_apply_inl`, `JointEstimator.jointNum_apply_inr`,
  `JointEstimator.jointDen_apply`, `JointEstimator.ruleOf_apply_inl`,
  `JointEstimator.ruleOf_apply_inr` — the statistics coordinate by coordinate.

## Modeling decisions

* **Objects.** A grammar is a `Skeleton` on a finite type with a start `R`; the statistics
  are functions of a complete derivation from `R`: `ℝ≥0∞` counts read as reals.
* **Fully observed.** Every tree is seen with its productions; the denominator at every
  coordinate is the visit count of the coordinate's rule.

## Scope

Only the index and the statistics are here. No estimator, no true value,
no moment bound, no influence function or covariance, and no central limit theorem is stated in
this file.

## Tags

branching process, ratio estimator, production count, visit count, subtree size
-/

@[expose] public section

open scoped ENNReal Matrix
open PricedGrammars MeasureTheory
open PricedGrammars.DerivationLaw

namespace PricedGrammars

namespace JointEstimator

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### The joint index -/

/-- The joint coordinate index: one coordinate per production for the frequency
block, one per rule for the moment block. -/
abbrev Idx (G : Skeleton V) : Type _ := (Σ T : V, G.Production T) ⊕ V

/-- The rule a joint coordinate reads its denominator at. -/
def ruleOf : Idx G → V := Sum.elim (fun e => e.1) id

omit [DecidableEq V] in
/-- A frequency coordinate reads its denominator at the production's rule. -/
@[simp] theorem ruleOf_apply_inl (e : Σ T : V, G.Production T) : ruleOf (Sum.inl e) = e.1 := rfl

omit [DecidableEq V] in
/-- A moment coordinate reads its denominator at the rule itself. -/
@[simp] theorem ruleOf_apply_inr (S : V) : ruleOf (Sum.inr S : Idx G) = S := rfl

/-- The numerator statistics of the joint family: production counts on the
frequency block, subtree totals on the moment block. -/
noncomputable def jointNum (G : Skeleton V) (R : V) :
    Idx G → G.Derivation R → ℝ :=
  Sum.elim (fun e w => (derivProductionCount G e.2 w).toReal)
    (fun S w => (derivSubtreeTotal G S w).toReal)

/-- The denominator statistic of the joint family: at every coordinate, the
number of visits to the coordinate's rule. -/
noncomputable def jointDen (G : Skeleton V) (R : V) :
    Idx G → G.Derivation R → ℝ :=
  fun i w => (derivVisits G w (ruleOf i)).toReal

/-- The numerator at a frequency coordinate is the production count. -/
@[simp] theorem jointNum_apply_inl (R : V) (e : Σ T : V, G.Production T) :
    jointNum G R (Sum.inl e) = fun w => (derivProductionCount G e.2 w).toReal := rfl

/-- The numerator at a moment coordinate is the subtree total. -/
@[simp] theorem jointNum_apply_inr (R S : V) :
    jointNum G R (Sum.inr S) = fun w => (derivSubtreeTotal G S w).toReal := rfl

/-- The denominator at every coordinate is the visit count of its rule. -/
@[simp] theorem jointDen_apply (R : V) (i : Idx G) :
    jointDen G R i = fun w => (derivVisits G w (ruleOf i)).toReal := rfl

variable (L : ProperLaw G) (hsub : IsSubcritical L)

variable {L hsub}

variable {R : V}

end JointEstimator

end PricedGrammars
