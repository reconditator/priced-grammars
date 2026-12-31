/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.SizeLaw.CriticalHeights
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingProbability

/-!
# The critical height of a rule as the length of a longest chain

The critical height of a rule is the greatest number of critical classes on a chain going down from
the rule, each class reaching the next, and zero when the rule reaches no critical class. At a law
whose derivations all finish, the critical height over the classes that finish surely and that a
derivation passes through is this number.

## Main results

* `PricedGrammars.DepthTail.isGreatest_ruleHeight` — the critical height is the greatest length of
  a chain of critical classes whose first class the rule reaches.
* `PricedGrammars.DepthTail.ruleHeight_eq_zero_iff_forall_not_reachesClass` — it is zero exactly
  when the rule reaches no critical class.
* `PricedGrammars.Skeleton.criticalHeight_eq_ruleHeight_of_finish` — the two readings of the
  critical height agree when every derivation finishes.

## Modeling decisions

* A chain of length `0` is allowed, so that the greatest length exists at every rule; at a positive
  length the first class of the chain is a critical class that the rule reaches.

## Scope

* Finite nonnegative matrices; proper laws on finite skeletons.
-/

@[expose] public section

open Matrix

namespace PricedGrammars.DepthTail

variable {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}

/-- **The critical height of a rule is the greatest number of critical classes on a chain going down
from it.** A chain of length `ℓ` consists of critical classes `c 0, …, c (ℓ - 1)`, the rule reaching
the first and each class reaching the next, a different one. Here the matrix is nonnegative. -/
theorem isGreatest_ruleHeight (hM : ∀ i j, 0 ≤ M i j) (R : V) :
    IsGreatest {ℓ | ℓ = 0 ∨ ∃ (C : Set V) (c : ℕ → Set V), ReachesClass M R C ∧
      IsClassChain M C ℓ c} (ruleHeight M R) := by
  refine ⟨?_, ?_⟩
  · rcases Nat.eq_zero_or_pos (ruleHeight M R) with h | h
    · exact Or.inl h
    · obtain ⟨C, -, hR, hh⟩ := exists_classHeight_eq_ruleHeight h
      obtain ⟨c, hc⟩ := exists_isClassChain hM C
      exact Or.inr ⟨C, c, hR, hh ▸ hc⟩
  · rintro ℓ (rfl | ⟨C, c, hR, hc⟩)
    · exact Nat.zero_le _
    · rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
      · exact Nat.zero_le _
      · exact (hc.le_classHeight hM).trans (classHeight_le_ruleHeight (hc.1 ▸ hc.2.1 0 hℓ) hR)

/-- The critical height is zero exactly at the rules that reach no critical class. Here the matrix
is nonnegative. -/
theorem ruleHeight_eq_zero_iff_forall_not_reachesClass (hM : ∀ i j, 0 ≤ M i j) {R : V} :
    ruleHeight M R = 0 ↔ ∀ C, IsCriticalClass M C → ¬ ReachesClass M R C :=
  ⟨fun h _ hC hR => absurd ((one_le_classHeight hM hC).trans (classHeight_le_ruleHeight hC hR))
    (by omega), ruleHeight_eq_zero_of_forall_not_reachesClass⟩

end PricedGrammars.DepthTail

namespace PricedGrammars.Skeleton

open PricedGrammars.DepthTail

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : G.ProdFun}

/-- **When every derivation finishes the two readings of the critical height agree**: over the
critical classes that finish surely and that a derivation of positive probability passes through,
and over all critical classes that the rule reaches. Here `Q` is a proper law. -/
theorem criticalHeight_eq_ruleHeight_of_finish (hQ : G.IsProperLaw Q)
    (hcons : ∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1) (R : V) :
    G.criticalHeight Q R = ruleHeight (G.meanMatrix Q) R :=
  criticalHeight_eq_ruleHeight hQ (fun T => by
    rw [extinctionVector_eq_toReal_mass hQ T, hcons T, ENNReal.toReal_one]) R

end PricedGrammars.Skeleton
