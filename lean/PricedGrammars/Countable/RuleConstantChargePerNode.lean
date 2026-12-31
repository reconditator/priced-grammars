/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Law

/-!
# The charge per node of a rule-constant charge

A charge is *rule-constant* when it takes one value on all the productions of each rule
(`γ R p = γ R q`). For a law the charge per node `d^γ_Q(R) = Σ_p Q(p|R) γ(p)` of such a charge is
that value, whatever the law: every law has the same charge per node at every rule-constant charge.

## Main results

* `CountableSkeleton.chargePerNode_eq_of_ruleConstant` — for a law and a rule-constant charge,
  `d^γ_Q(R) = γ(p)` for every production `p` of `R`.
* `CountableSkeleton.chargePerNode_eq_chargePerNode_of_ruleConstant` — two laws on one skeleton
  have the same charge per node at every rule-constant charge.

## Modeling decisions

* Rule-constancy is the hypothesis `∀ R (p q : G.Production R), γ R p = γ R q`, as in
  `CountableSkeleton.exists_isDialVector_eq_of_treeLawVisitation_ne_top`; no positivity is needed.
* The rows are a law (`CountableSkeleton.ProperLaw`): they sum to one at every rule.

## Scope

Only rule-constant charges and laws; for a charge that varies over the productions of a rule the
charge per node depends on the law, and for rows that do not sum to one the charge per node is the
constant times the row mass, not stated here.

## Tags

countable skeleton, charge, charge per node, rule-constant charge, law
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **The charge per node of a rule-constant charge is the constant**: for a law, if the charge
takes one value on the productions of each rule, then `d^γ_Q(R) = γ(p)` for every production `p` of
`R`. -/
theorem chargePerNode_eq_of_ruleConstant (Q : G.ProperLaw) {γ : ∀ R, G.Production R → ℝ≥0}
    (hγ : ∀ R (p q : G.Production R), γ R p = γ R q) (R : V) (p : G.Production R) :
    G.chargePerNode γ Q.rows R = γ R p := by
  rw [chargePerNode_apply, ← mul_one ((γ R p : ℝ≥0) : ℝ≥0∞), ← Q.tsum_rows R,
    ← ENNReal.tsum_mul_left]
  exact tsum_congr fun q => by rw [hγ R q p, mul_comm]

/-- **One charge per node at every rule-constant charge**: two laws on one skeleton have the same
charge per node at every charge that takes one value on the productions of each rule. -/
theorem chargePerNode_eq_chargePerNode_of_ruleConstant (Q Q' : G.ProperLaw)
    {γ : ∀ R, G.Production R → ℝ≥0} (hγ : ∀ R (p q : G.Production R), γ R p = γ R q) :
    G.chargePerNode γ Q.rows = G.chargePerNode γ Q'.rows := by
  funext R
  obtain ⟨p⟩ := G.nonempty R
  rw [chargePerNode_eq_of_ruleConstant Q hγ R p, chargePerNode_eq_of_ruleConstant Q' hγ R p]

end CountableSkeleton

end PricedGrammars
