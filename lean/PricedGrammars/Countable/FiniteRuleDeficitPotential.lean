/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Law
import PricedGrammars.Countable.FiniteRuleUniqueness
import PricedGrammars.Countable.SolverObjects

/-!
# With finitely many rules, a share scale below one gives a potential of its deficit

On a skeleton with finitely many rules (and countably many productions at each rule), at a charge
positive on every production and shares of share scale at most one at every rule, a solved charge
`x` exceeds the expected charge `y = Γ̄^γ_{P_x}` of its priced law by the potential of the deficit:
`x − y = Σ_n M_{P_x}^n ((1 − ms) ⊙ x)`. Every solved charge is exact there, so no harmonic part
appears; on countable skeletons the excess may be harmonic instead, and at a core rule set it
appears as a deficit of the core rule's share scale.

## Main results

* `CountableSkeleton.expectedCharge_add_potential_eq_of_finite` — finitely many rules,
  positive charge, a solved charge of shares of share scale at most one:
  `Γ̄^γ_{P_x} + Σ_n M_{P_x}^n ((1 − ms) ⊙ x) = x`.

## Modeling decisions

* **Finitely many rules, countably many productions at each rule.** The statement is on a countable
  skeleton with `[Finite V]`; a finite grammar is the case of finitely many productions at each
  rule. The shares need not be strictly positive.
* **Additive form.** `x − y = …` is stated as `y + … = x`, with no truncated subtraction.

## Scope

Nothing is said with infinitely many rules, where a harmonic part may remain
(`CountableSkeleton.expectedCharge_add_potential_add_harmonicPart`).

## Tags

countable skeleton, finitely many rules, share scale, deficit, potential
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **With finitely many rules, the excess of a solved charge over its law's expected charge is the
potential of the deficit**: at a positive charge and a solved charge `x` of shares of share
scale at most one, `Γ̄^γ_{P_x} + Σ_n M_{P_x}^n ((1 − ms) ⊙ x) = x`. -/
theorem expectedCharge_add_potential_eq_of_finite [Finite V]
    {γ : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞}
    (hγ : G.IsPositiveCharge γ) (hx : G.IsSolvedCharge γ m x)
    (hms : ∀ R, G.shareScale m R ≤ 1) :
    G.expectedCharge γ (G.pricingOutput γ m x) +
        (G.meanMatrix (G.pricingOutput γ m x)).potential
          (fun R => (1 - G.shareScale m R) * x R) = x := by
  have h := expectedCharge_add_potential_add_harmonicPart hγ hms hx.ne_top
  have h0 : G.harmonicPart γ m x = 0 := hx.isExactAt_of_finite hγ hms
  rwa [h0, add_zero] at h

end CountableSkeleton

end PricedGrammars

end
