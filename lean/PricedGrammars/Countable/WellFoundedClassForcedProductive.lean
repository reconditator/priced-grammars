/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ComponentSystem
public import PricedGrammars.Countable.Components
public import PricedGrammars.Countable.TreeSystem
import PricedGrammars.Countable.ComponentFinishing
import PricedGrammars.Countable.LeastFixedPoint
import PricedGrammars.Countable.WellFoundedClass

/-!
# At share scale at most one a solved charge on the well-founded class forces a productive skeleton

On a countable skeleton in the well-founded class (every component finite, no infinite descending
chain of components), at a positive charge and unnormalised shares of share scale at most one at
every rule, a solved charge exists only if the skeleton is productive. Component by component, from
the bottom: the restriction of the solved charge to a component is a solved charge of the
component's system at the effective charges, a skeleton with finitely many rules, which is therefore
productive; its derivations, completed by the derivations of the lower components it references,
are derivations of the skeleton.

## Main results

* `CountableSkeleton.IsProductive.of_componentSkeleton` — a rule productive in the system on a set
  `A` of rules is productive in the skeleton, when every rule outside `A` referenced from `A` is.
* `CountableSkeleton.IsSolvedCharge.productive_of_isClassWF` — the well-founded class, a positive
  charge, unnormalised shares of share scale at most one, a solved charge: the skeleton is
  productive.
* `CountableSkeleton.IsSolvedCharge.isFinishing_pricingOutput_of_isClassWF_of_isPositiveCharge` — so
  on the well-founded class, at a positive charge, the pricing output of every solved pair at
  unnormalised shares of share scale at most one finishes, with no productive skeleton asked.

## Modeling decisions

* The last theorem differs from
  `CountableSkeleton.IsSolvedCharge.isFinishing_pricingOutput_of_isClassWF` by the productive
  skeleton replaced with a positive charge; the positive charge cannot be dropped as well (at the
  zero charge the one-rule loop has a solved charge whose output never finishes,
  `CountableSkeleton.LoopComponentReadOffWitness.loop_zeroCharge_not_isFinishing`).

## Scope

* Only the existence of a solved charge is read; nothing is said about the least fixed point of a
  skeleton of the well-founded class that is not productive.

## Tags

countable skeleton, well-founded class, component, solved charge, productive skeleton, finishing
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **Productive in a system on a set of rules is productive in the skeleton**, when every rule
outside the set referenced from inside it is productive. -/
theorem IsProductive.of_componentSkeleton {A : Set V}
    (hout : ∀ R ∈ A, ∀ S, G.Refs R S → S ∉ A → G.IsProductive S) {R : A}
    (hR : (G.componentSkeleton A).IsProductive R) : G.IsProductive R.1 := by
  induction hR with
  | @step R p _ ih =>
    refine IsProductive.step p fun S hS => ?_
    by_cases hSA : S ∈ A
    · refine ih ⟨S, hSA⟩ ?_
      rw [Finsupp.subtypeDomain_apply]
      exact hS
    · exact hout R.1 R.2 S ⟨p, hS⟩ hSA

/-- **A solved charge on the well-founded class forces a productive skeleton**: at a positive
charge and unnormalised shares of share scale at most one at every rule; by well-founded induction
over the components, each component's system having finitely many rules. -/
theorem IsSolvedCharge.productive_of_isClassWF {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞} (hWF : G.IsClassWF)
    (hx : G.IsSolvedCharge γ m x) (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hms : ∀ R, G.shareScale m R ≤ 1) : G.Productive := by
  have := hWF.2
  have key : ∀ C : G.Component, ∀ R ∈ C.rules, G.IsProductive R := by
    intro C
    induction C using WellFoundedLT.induction with
    | _ C ih =>
      have : Finite C.rules := (hWF.finite_rules C).to_subtype
      have hH : (G.componentSkeleton C.rules).Productive :=
        (hx.componentSkeleton C.rules).productive_of_finite (hγ.componentSkeleton _ x)
          (fun R p => hm R.1 p)
          (fun R => (shareScale_componentSkeleton m R).trans_le (hms R.1))
      exact fun R hR => IsProductive.of_componentSkeleton
        (fun R' hR' S hRS hS => ih _ (toComponent_lt_of_refs hR' hRS hS) S rfl)
        (hH ⟨R, hR⟩)
  exact fun R => key _ R rfl

/-- **Every pricing output on the well-founded class finishes, at a positive charge**: the pricing
output of every solved pair at unnormalised shares of share scale at most one at every rule finishes
almost surely, with no productive skeleton asked (the solved charge forces one). The productive
form, at any charge, is `CountableSkeleton.IsSolvedCharge.isFinishing_pricingOutput_of_isClassWF`.
-/
theorem IsSolvedCharge.isFinishing_pricingOutput_of_isClassWF_of_isPositiveCharge
    {γ : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞}
    (hWF : G.IsClassWF) (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hx : G.IsSolvedCharge γ m x) (hms : ∀ R, G.shareScale m R ≤ 1) :
    G.IsFinishing (G.pricingOutput γ m x) :=
  hx.isFinishing_pricingOutput_of_isClassWF hWF (hx.productive_of_isClassWF hWF hγ hm hms) hm hms

end CountableSkeleton

end PricedGrammars

end
