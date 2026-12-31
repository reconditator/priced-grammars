/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Derivations
public import PricedGrammars.Countable.Shares
import PricedGrammars.Classical.Probability.NoUniformLaw

/-!
# A rule with infinitely many productions: no equal shares, infinitely many derivations of one size

On a rule with infinitely many productions no share profile gives every production the same
share, closed profiles included: the equal-share centre does not exist there. A rule with
infinitely many terminal productions has infinitely many derivations of size one, so the
derivations of a given size need not be finitely many: there is no counting sequence of finite
numbers, and enumeration by size does not terminate at size one.

## Main results

* `CountableSkeleton.IsClosedShareProfile.not_forall_eq`,
  `CountableSkeleton.IsShareProfile.not_forall_eq` — at a rule with infinitely many productions a
  (closed) share profile is not constant on the row.
* `CountableSkeleton.infinite_setOf_nodeCount_eq_one` — a rule with infinitely many terminal
  productions has infinitely many derivations of size one.

## Modeling decisions

* **Size is the node count** (`CountableSkeleton.Derivation.nodeCount`); a derivation of size one
  is a single node carrying a terminal production.

## Scope

No counting function, flat law or pressure is defined here; about sizes, what is proved is that a
rule with infinitely many terminal productions has infinitely many derivations of size one
(`CountableSkeleton.infinite_setOf_nodeCount_eq_one`).

## Tags

countable skeleton, infinitely many productions, share profile, equal shares, derivations of size
one
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **No equal shares on a rule with infinitely many productions**: at a rule with infinitely many
productions a closed share profile is not constant on the row. -/
theorem IsClosedShareProfile.not_forall_eq {m : ∀ R, G.Production R → ℝ≥0∞}
    (h : G.IsClosedShareProfile m) (R : V) [Infinite (G.Production R)] (c : ℝ≥0∞) :
    ¬ ∀ p, m R p = c :=
  fun hc => ENNReal.tsum_ne_one_of_forall_eq hc (h R)

/-- **No equal shares on a rule with infinitely many productions**: at a rule with infinitely many
productions a share profile is not constant on the row. -/
theorem IsShareProfile.not_forall_eq {m : ∀ R, G.Production R → ℝ≥0∞}
    (h : G.IsShareProfile m) (R : V) [Infinite (G.Production R)] (c : ℝ≥0∞) :
    ¬ ∀ p, m R p = c :=
  h.isClosedShareProfile.not_forall_eq R c

/-- **Infinitely many derivations of size one**: a rule with infinitely many terminal productions
has infinitely many derivations whose node count is one. -/
theorem infinite_setOf_nodeCount_eq_one {R : V}
    (h : {p : G.Production R | G.IsTerminal p}.Infinite) :
    {τ : G.Derivation R | τ.nodeCount = 1}.Infinite := by
  have := h.to_subtype
  let f : {p : G.Production R | G.IsTerminal p} → G.Derivation R := fun p =>
    .node p.1 fun S i => absurd i.2 (by simp [show G.mult R p.1 = 0 from p.2])
  refine Set.infinite_of_injective_forall_mem (f := f) (fun p q hpq => ?_) fun p => ?_
  · exact Subtype.ext (Derivation.node.inj hpq).1
  · simp [f, Derivation.nodeCount_node, show G.mult R p.1 = 0 from p.2]

end CountableSkeleton

end PricedGrammars

end
