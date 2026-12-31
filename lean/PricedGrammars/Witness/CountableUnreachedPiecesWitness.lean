/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Components

/-!
# A witness: infinitely many unreached finite pieces

A skeleton with finitely many productions at every rule in class WF whose rules one start all
reaches has finitely many rules (`CountableSkeleton.IsClassWF.finite_of_reach`). The reachability
hypothesis cannot be dropped. The skeleton `terminalRules` has the rules `ℕ`, one production at
every rule, and an empty reference multiset for that production. It has finitely many productions at
every rule and is in class WF (every component is a single rule and no component lies strictly below
another), yet it has infinitely many rules, and no rule reaches another.

## Main definitions

* `CountableSkeleton.UnreachedPiecesWitness.terminalRules` — rules `ℕ`, each with one terminal
  production.

## Main results

* `CountableSkeleton.UnreachedPiecesWitness.reach_iff` — in `terminalRules` a rule reaches only
  itself.
* `CountableSkeleton.UnreachedPiecesWitness.hasFiniteProductions`,
  `CountableSkeleton.UnreachedPiecesWitness.isClassWF`,
  `CountableSkeleton.UnreachedPiecesWitness.not_isPreconditioned` — finitely many productions at
  every rule, class WF, and no rule reaching every rule.
* `CountableSkeleton.UnreachedPiecesWitness.reach_needed` — these three facts with infinitely many
  rules (`¬ Finite ℕ`).
* `CountableSkeleton.UnreachedPiecesWitness.exists_isClassWF_not_finite` — some skeleton
  with finitely many productions at every rule in class WF has infinitely many rules and no start
  reaching all of them.

## Modeling decisions

* The production type at every rule is `Unit` and every reference multiset is `0`, so the dependency
  relation is empty and every rule is productive.

## Scope

* A single witness. It shows only that the start's reach is needed for finiteness. It says
  nothing about skeletons whose rules one start all reaches.

## Tags

witness, countable skeleton, class WF, reach, finitely many productions
-/

@[expose] public section

noncomputable section

namespace PricedGrammars

namespace CountableSkeleton

namespace UnreachedPiecesWitness

/-- **The terminal rules**: the rules `ℕ`, each with one production, whose reference multiset is
empty. -/
def terminalRules : CountableSkeleton ℕ where
  Production _ := Unit
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult _ _ := 0

/-- No rule of `terminalRules` references a rule. -/
theorem not_refs (R S : ℕ) : ¬ terminalRules.Refs R S := fun ⟨_, h⟩ => h rfl

/-- In `terminalRules` a rule reaches only itself. -/
theorem reach_iff {R S : ℕ} : terminalRules.Reach R S ↔ S = R := by
  refine ⟨fun h => ?_, fun h => h ▸ Relation.ReflTransGen.refl⟩
  induction h with
  | refl => rfl
  | tail _ hbc _ => exact absurd hbc (not_refs _ _)

/-- `terminalRules` has finitely many productions at every rule. -/
theorem hasFiniteProductions : terminalRules.HasFiniteProductions := fun _ => inferInstanceAs
    (Finite Unit)

/-- `terminalRules` is in class WF: every component is one rule, and no component lies strictly
below another. -/
theorem isClassWF : terminalRules.IsClassWF := by
  refine ⟨fun R => (Set.finite_singleton R).subset fun S hS => reach_iff.mp hS.1, ?_⟩
  have hle : ∀ C D : terminalRules.Component, C ≤ D → C = D := by
    intro C D
    induction C using Quotient.inductionOn with
    | h R =>
      induction D using Quotient.inductionOn with
      | h S =>
        intro h
        have hRS : R = S := reach_iff.mp (toComponent_le_toComponent_iff.mp h)
        rw [hRS]
  exact ⟨⟨fun C => Acc.intro C fun D hD => absurd (hle D C hD.le) hD.ne⟩⟩

/-- No rule of `terminalRules` reaches every rule. -/
theorem not_isPreconditioned (s : ℕ) : ¬ terminalRules.IsPreconditioned s := fun h =>
  Nat.succ_ne_self s (reach_iff.mp (h (s + 1)))

/-- **Reachability is needed**: `terminalRules` has finitely many productions at every rule and is
in class WF, has infinitely many rules, and no rule reaches every rule. -/
theorem reach_needed :
    terminalRules.HasFiniteProductions ∧ terminalRules.IsClassWF ∧ ¬ Finite ℕ ∧
      ∀ s, ¬ terminalRules.IsPreconditioned s :=
  ⟨hasFiniteProductions, isClassWF, not_finite_iff_infinite.mpr inferInstance, not_isPreconditioned⟩

/-- **Some skeleton with finitely many productions at every rule in class WF has infinitely many
rules** and no rule reaching every rule. -/
theorem exists_isClassWF_not_finite :
    ∃ (V : Type) (G : CountableSkeleton.{0, 0} V), G.HasFiniteProductions ∧ G.IsClassWF ∧ ¬ Finite V
        ∧
      ∀ s, ¬ G.IsPreconditioned s :=
  ⟨ℕ, terminalRules, reach_needed⟩

end UnreachedPiecesWitness

end CountableSkeleton

end PricedGrammars

end
