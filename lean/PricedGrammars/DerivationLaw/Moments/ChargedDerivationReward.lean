/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.ProductionCharge
public import PricedGrammars.DerivationLaw.BranchingProcess.DerivationMoment
public import PricedGrammars.DerivationLaw.BranchingProcess.RealTransfer

/-!
# A charge read as a derivation reward: the mean reward per node

A charge `γ` on the productions can be read as a reward collected at every node of a random complete
derivation. This file names that reading and computes its one-step mean: under the offspring law of
a nonnegative, row-normalized assignment `Q`, the mean reward at a rule `R` is the charge per node
`Σ_p Q(p|R)·γ_p` (`chargePerNode γ Q R`). At the unit charge that charge per node is one at every
rule.

## Main definitions

* `chargeStat` — the charge read as an `ℝ≥0∞`-valued derivation reward.

## Main results

* `statRowMean_ofAssignment` — the mean reward of a nonnegative function `γ` in place of the
  charge under the law of an arbitrary nonnegative, row-normalized assignment is the charge
  per node.
* `Skeleton.chargePerNode_one` — at the unit charge that charge
  per node is one at every rule.

## Modeling decisions

* The charge is read as a reward in `ℝ≥0∞` (`chargeStat`, via `ENNReal.ofReal`), so the mean reward
  is an extended nonnegative number and the identity is stated as
  `statRowMean … = ENNReal.ofReal (chargePerNode γ Q R)`; with `0 ≤ γ` nothing is lost in the cast.
* The assignment `Q` is an arbitrary row family that is nonnegative and sums to one at every
  rule; the law is `ofAssignment Q`. Nothing ties `Q` to a particular charge or share
  vector.

## Scope

* Only the one-step mean reward is computed; no statement about the expected
  charge of a whole derivation, subcriticality, variance, tail or concentration is made here.
* `statRowMean_ofAssignment` needs `γ` to be a nonnegative function in place of the charge; a
  function with a negative value is not covered.

## Tags

skeleton, charge, offspring law, expected reward
-/

@[expose] public section

open scoped BigOperators Topology ENNReal NNReal

open Matrix Filter

namespace PricedGrammars.DerivationLaw

open PricedGrammars PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}
variable {γ : ∀ R, G.Production R → ℝ}
variable {Q : ∀ R, G.Production R → ℝ}

/-- The charge as an `ℝ≥0∞` reward on the productions. A negative value is read as zero. -/
noncomputable def chargeStat (γ : ∀ R, G.Production R → ℝ) :
    ∀ T : V, G.Production T → ℝ≥0∞ := fun T p => ENNReal.ofReal (γ T p)

omit [DecidableEq V] in
/-- The mean reward of the charge under the law of an assignment is the charge per node. Here the
charge is nonnegative, and the assignment is nonnegative with rows summing to one. -/
lemma statRowMean_ofAssignment (hγ : ∀ R (p : G.Production R), 0 ≤ γ R p)
    (hQ0 : ∀ R (p : G.Production R), 0 ≤ Q R p)
    (hQnorm : ∀ R : V, ∑ p : G.Production R, Q R p = 1) (R : V) :
    statRowMean (ofAssignment Q hQ0 hQnorm) (chargeStat γ) R
      = ENNReal.ofReal (G.chargePerNode γ Q R) := by
  have hew : ∀ p : G.Production R,
      (ofAssignment Q hQ0 hQnorm).productionLaw R p = ENNReal.ofReal (Q R p) := by
    intro p
    exact productionLaw_ofAssignment p
  have hterm : ∀ p : G.Production R,
      (ofAssignment Q hQ0 hQnorm).productionLaw R p * chargeStat γ R p
        = ENNReal.ofReal (Q R p * γ R p) := by
    intro p
    rw [hew p, chargeStat, ← ENNReal.ofReal_mul (hQ0 R p)]
  rw [PricedGrammars.DerivationLaw.statRowMean,
    Finset.sum_congr rfl fun p _ => hterm p,
    ← ENNReal.ofReal_sum_of_nonneg fun p _ => mul_nonneg (hQ0 R p) (hγ R p)]
  rfl

end PricedGrammars.DerivationLaw

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)
variable {Q : ∀ R, G.Production R → ℝ}

/-- At the unit charge the charge per node is one at every rule: one unit per expansion. Here the
rows of the assignment sum to one. -/
lemma chargePerNode_one
    (hQnorm : ∀ R : V, ∑ p : G.Production R, Q R p = 1) :
    G.chargePerNode (fun _ _ => (1 : ℝ)) Q = fun _ => (1 : ℝ) := by
  funext R
  simp [chargePerNode, hQnorm R]

end PricedGrammars.Skeleton
