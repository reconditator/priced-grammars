/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Skeleton

/-!
# Productivity at one production per rule: the run from a rule ends

On a countable skeleton a rule is productive when some production references only productive
rules. When every rule has exactly one production the skeleton is deterministic: from a rule
there is one way to continue, and the references from it form a tree with no choice in it. Then a
rule is productive exactly when every path of references from it ends, that is, when no infinite
path of references starts at it; on a skeleton with at most one reference per production, the path
is the run of the rule, and the rule is productive iff the run reaches a terminal production.

## Main results

* `CountableSkeleton.isProductive_of_acc_refs` — on every countable skeleton, a rule from which
  every path of references ends (accessibility for the converse of the dependency relation) is
  productive; no hypothesis.
* `CountableSkeleton.acc_refs_of_isProductive`, `CountableSkeleton.isProductive_iff_acc_refs` —
  with one production per rule (`Subsingleton` productions), a productive rule is accessible, so
  productive iff accessible.
* `CountableSkeleton.isProductive_iff_not_exists_refs_path` — with one production per rule, a rule
  is productive iff no infinite path of references starts at it.

## Modeling decisions

* **One production per rule** is `∀ R, Subsingleton (G.Production R)`; with the field
  `nonempty` of the skeleton this is exactly one production at every rule.
* **Paths of references** are sequences `f : ℕ → V` with `f 0 = R` and `G.Refs (f i) (f (i + 1))`
  at every step; accessibility is Mathlib's `Acc` for the relation `fun S T => G.Refs T S`.

## Scope

The direction "productive implies every path ends" needs one production per rule: on the one-rule
skeleton `R → a | ⟨R⟩` the rule is productive and the path `R, R, …` is infinite
(`CountableSkeleton.OneProductionWitness.passRule_isProductive_and_exists_refs_path`). Nothing here
decides productivity or says how the run is computed.

## Tags

countable skeleton, productive, deterministic, accessible, run
-/

@[expose] public section

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **A rule from which every path of references ends is productive**, on every countable
skeleton. -/
theorem isProductive_of_acc_refs {R : V} (h : Acc (fun S T => G.Refs T S) R) :
    G.IsProductive R := by
  induction h with
  | intro R _ ih =>
    obtain ⟨p⟩ := G.nonempty R
    exact .step p fun S hS => ih S ⟨p, hS⟩

/-- **With one production per rule a productive rule is accessible**: every path of references
from it ends. -/
theorem acc_refs_of_isProductive [∀ R, Subsingleton (G.Production R)] {R : V}
    (h : G.IsProductive R) : Acc (fun S T => G.Refs T S) R := by
  induction h with
  | @step R p _ ih =>
    refine .intro R fun S ⟨p', hS⟩ => ?_
    rw [Subsingleton.elim p' p] at hS
    exact ih S hS

/-- **Productive iff accessible** at one production per rule. -/
theorem isProductive_iff_acc_refs [∀ R, Subsingleton (G.Production R)] {R : V} :
    G.IsProductive R ↔ Acc (fun S T => G.Refs T S) R :=
  ⟨acc_refs_of_isProductive, isProductive_of_acc_refs⟩

/-- **The run from a rule ends iff the rule is productive** at one production per rule: a rule is
productive iff no infinite path of references starts at it. -/
theorem isProductive_iff_not_exists_refs_path [∀ R, Subsingleton (G.Production R)] {R : V} :
    G.IsProductive R ↔ ¬ ∃ f : ℕ → V, f 0 = R ∧ ∀ i, G.Refs (f i) (f (i + 1)) := by
  rw [isProductive_iff_acc_refs]
  exact (not_not.symm.trans (not_congr not_acc_iff_exists_descending_chain))

end CountableSkeleton

end PricedGrammars
