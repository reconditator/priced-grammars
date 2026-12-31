/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Skeleton.GrammarIso

/-!
# The preconditioned skeleton is an admissible grammar

Preconditioning a skeleton at a start rule `s` keeps the rules reachable from `s`
(`Skeleton.precondition`). The result passes the admissibility clauses that preconditioning
is meant to establish: every rule of the preconditioned skeleton is reachable from its start rule,
a rule reachable from `s` that is productive in the original skeleton stays productive, and a
charge positive on the active productions stays positive on the active productions. The
clause-by-clause lemmas are proved in `PricedGrammars.Skeleton.GrammarSkeleton`; this file
assembles them into an admissible grammar, as soon as the reachable part of the original
skeleton is productive and positively charged.

## Main definitions

* `Skeleton.preconditionAgreement` — from every rule reachable from `s`, the skeleton and
  its preconditioning agree: the same reachable rules, productions, multiplicities and surcharges.

## Main results

* `Skeleton.isAdmissibleGrammar_precondition` — the three admissibility clauses together: the
  preconditioned skeleton is an admissible grammar at its start rule and the restricted charge,
  as soon as the rules reachable from `s` are productive and the charge is positive
  on the active productions at `s`.

The clauses it assembles are proved in `PricedGrammars.Skeleton.GrammarSkeleton`:
reachability lifts (`Skeleton.reach_precondition_of_reach`,
`Skeleton.reach_precondition_of_reach_from`, and back,
`Skeleton.reach_of_reach_precondition`); the preconditioned skeleton is preconditioned
(`Skeleton.isPreconditioned_precondition`); productivity lifts and descends
(`Skeleton.isProductive_precondition`, `Skeleton.productive_precondition`,
`Skeleton.isProductive_of_isProductive_precondition`,
`Skeleton.not_isProductive_precondition_of_not_isProductive`); the charge clause
lifts (`Skeleton.isActiveCharge_precondition`).

## Modeling decisions

* **Hypotheses on the reach only.** Every statement asks for its property only at the rules
  reachable from `s`; nothing is required of the rules that preconditioning removes.
* **The restricted charge** is the `restrictProdFun`, the charge read at the ambient rule.

## Scope

Only the assembled admissibility statement and the structural agreement
`Skeleton.preconditionAgreement` are proved here. No pricing object of the
preconditioned skeleton is compared here with that of the original. No
probability row is formed.
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- **The preconditioned skeleton is an admissible grammar** at its start rule and the restricted
charge, as soon as the rules reachable from `s` are productive and the charge is
positive on the active productions at `s`. -/
theorem isAdmissibleGrammar_precondition (s : V) {γ : G.ProdFun}
    (hG : ∀ R, G.Reach s R → G.IsProductive R)
    (hγ : G.IsActiveCharge s γ) :
    (G.precondition s).IsAdmissibleGrammar (G.reachStart s) (G.restrictProdFun s γ) :=
  ⟨G.isPreconditioned_precondition s,
    G.productive_precondition s hG, G.isActiveCharge_precondition s hγ⟩

open scoped BigOperators in
/-- **A skeleton agrees with its preconditioning** at a start `s`, from every rule `R` reachable
from `s` and its copy in the preconditioned skeleton: the rules reachable from `R` are rules of
the preconditioned skeleton, with the same productions, multiplicities and surcharges. -/
noncomputable def preconditionAgreement {V : Type*} [Fintype V]
    (G : PricedGrammars.Skeleton V) (s : V) (R : ↥(G.reachSet s)) : G.ReachAgreement
    (G.precondition s) (↑R : V) R where
  ruleEquiv :=
    { toFun := fun S => ⟨_, G.reach_precondition_of_reach_from s R S.2⟩
      invFun := fun S' => ⟨S'.1.1, G.reach_of_reach_precondition s S'.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  ruleEquiv_root := rfl
  productionEquiv _ := Equiv.refl _
  mult_eq _ _ _ := rfl
  cost_eq _ _ := rfl

end Skeleton

end PricedGrammars
