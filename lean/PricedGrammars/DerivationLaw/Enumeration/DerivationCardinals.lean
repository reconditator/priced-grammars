/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Skeleton.Derivations
import PricedGrammars.DerivationLaw.BranchingProcess.DerivationMass

/-!
# Counting complete derivations

The number of complete derivations from a rule satisfies the root-split recursion over the
offspring: the derivations whose root applies a production `p` number `∏_S N(S)^{mult R p S}`, and
when every rule has finitely many derivations the count at a rule is the sum of these over the
productions.

## Main results

* `Skeleton.natCard_rootedDeriv` — the derivations from `R` whose root applies `p` number
  `∏_S N(S)^{mult R p S}`.
* `Skeleton.natCard_derivation` — when every rule has finitely many derivations,
  at a rule `R`, `N(R) = Σ_p ∏_S N(S)^{mult R p S}`.

## Modeling decisions

* `N(S)` is the cardinal Nat.card of the derivations from `S` (`0` when they are infinite in
  number).

## Scope

* The sum recursion assumes finitely many derivations from every rule; for infinite derivation sets
  only the rooted count, read through the cardinal Nat.card, is stated.

## Tags

derivation count, enumeration, offspring
-/

@[expose] public section

namespace PricedGrammars.Skeleton

/-- **The derivation count recursion**: at a rule, the number of complete derivations is the sum
over its productions of `∏_S N(S) ^ mult R p S`. Here every rule has finitely many derivations. -/
theorem natCard_derivation {V : Type*} [Fintype V]
    (G : PricedGrammars.Skeleton V) [∀ (S : V), Finite (G.Derivation S)] {R : V}
    : Nat.card (G.Derivation R) = ∑ p, ∏ S, Nat.card (G.Derivation S) ^ G.mult R p
    S := by
  rw [Nat.card_congr (DerivationLaw.derivationEquiv R), Nat.card_sigma]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Nat.card_pi]
  exact Finset.prod_congr rfl fun S _ => by rw [Nat.card_fun, Nat.card_fin]

/-- **Derivations rooted at a production**: the complete derivations from `R` whose root applies
`p` number `∏_S N(S) ^ mult R p S`, `N(S)` the number of derivations from `S`. -/
theorem natCard_rootedDeriv {V : Type*} [Fintype V] (G : PricedGrammars.Skeleton V)
    {R : V} (p : G.Production R) : Nat.card { τ // ∃ ch, τ =
    PricedGrammars.Skeleton.Derivation.node p ch } = ∏ S, Nat.card (G.Derivation S) ^
    G.mult R p S := by
  have e : {τ : G.Derivation R // ∃ ch, τ = Derivation.node p ch} ≃
      (∀ S, Fin (G.mult R p S) → G.Derivation S) :=
    { toFun := fun τ => τ.2.choose
      invFun := fun ch => ⟨Derivation.node p ch, ch, rfl⟩
      left_inv := fun τ => Subtype.ext τ.2.choose_spec.symm
      right_inv := fun ch => by
        have h := (⟨Derivation.node p ch, ch, rfl⟩ :
          {τ : G.Derivation R // ∃ ch, τ = Derivation.node p ch}).2.choose_spec
        exact (eq_of_heq (Derivation.node.inj h).2).symm }
  rw [Nat.card_congr e, Nat.card_pi]
  exact Finset.prod_congr rfl fun S _ => by rw [Nat.card_fun, Nat.card_fin]

end PricedGrammars.Skeleton
