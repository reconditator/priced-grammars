/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Skeleton.ComponentStructure
public import PricedGrammars.Witness.UnreachedRuleWitness
import PricedGrammars.Skeleton.ReachAcyclicDerivations

/-!
# A witness: the path class from the start beside an unreached branching rule

The grammar `s → a`, `B → ⟨B⟩⟨B⟩ | b` of `UnreachedRuleWitness` (rules `s = 0`, `B = 1`) is in the
path class from `s`: the only rule `s` reaches is `s` itself, whose one production carries no
reference. Yet its law `1` on `s → a`, `3/5` on `B → ⟨B⟩⟨B⟩`, `2/5` on `B → b`, which is proper
and strictly positive on a productive skeleton, is not subcritical. So "every rule
reachable from the start" cannot be dropped from
`Skeleton.isSubcriticalLaw_of_isPathClassFrom`.

## Main results

* `UnreachedRuleWitness.isPathClassFrom_zero` — the reach of `s` is in the path class.
* `UnreachedRuleWitness.not_isSubcriticalLaw` — the law is not subcritical.

## Modeling decisions

* The skeleton and the law are `UnreachedRuleWitness.graph` and `UnreachedRuleWitness.law`; its
  productivity, properness, strict positivity and the failure of preconditioning
  at `s` are `UnreachedRuleWitness.productive`,
  `UnreachedRuleWitness.isProperLaw`, `UnreachedRuleWitness.isPositiveLaw` and
  `UnreachedRuleWitness.not_isPreconditioned`.
* The law is an external law read on the skeleton, not a pricing output.

## Scope

One labelled witness grammar at one law; nothing is said about other grammars or laws.

## Tags

witness, path class, subcritical law
-/

@[expose] public section

namespace PricedGrammars

namespace UnreachedRuleWitness

open Skeleton

/-- The reach of `s` in `s → a`, `B → ⟨B⟩⟨B⟩ | b` is in the path class. -/
theorem isPathClassFrom_zero : Condensation.IsPathClassFrom graph 0 := by
  intro R hR p
  have key : ∀ R, graph.Reach 0 R → R = 0 := by
    intro R hR
    induction hR with
    | refl => rfl
    | step _ p _ hm ih =>
      subst ih
      simp at hm
  obtain rfl := key R
    ((graph.reach_iff_eq_or_reach).2 ((Condensation.mem_downClosure graph 0 R).1 hR))
  simp

/-- The law `1` on `s → a`, `3/5` on `B → ⟨B⟩⟨B⟩`, `2/5` on `B → b` is not subcritical. -/
theorem not_isSubcriticalLaw : ¬ graph.IsSubcriticalLaw law := by
  intro h
  have h' := (Matrix.realRadius_lt_one_iff _).2 h
  rw [realRadius_meanMatrix] at h'
  norm_num at h'

end UnreachedRuleWitness

end PricedGrammars
