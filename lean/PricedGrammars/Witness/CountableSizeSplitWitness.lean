/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ChainCoreRuleSet
public import PricedGrammars.Witness.CountableLeastFixedPointWitness
import PricedGrammars.Countable.InfiniteProductions

/-!
# Infinitely many derivations without a cycle: two ways on countable skeletons

On a finite productive skeleton a rule has infinitely many derivations exactly when a cyclic
component is reachable from it. On countable skeletons two more mechanisms give infinitely many
derivations with no rule referencing its own component:

* a rule with infinitely many productions: the one-rule skeleton `s → t_k` (`k ∈ ℕ`) has infinitely
  many derivations, all of size one, and its rule references nothing;
* a chain: the pass/stop chain `R_n → a | ⟨R_{n+1}⟩` has a derivation of every size from `R_0`, and
  no production references a rule that reaches back.

## Main results

* `CountableSkeleton.LeastFixedPointWitness.terminalSkeleton_nodeCount` — every derivation of the
  terminal rule has size one.
* `CountableSkeleton.LeastFixedPointWitness.infinite_terminalSkeleton_derivation` — it has
  infinitely many derivations.
* `CountableSkeleton.LeastFixedPointWitness.terminalSkeleton_not_refs` — its rule references
  nothing.
* `CountableSkeleton.nodeCount_passStopPath` — the path with `j` passes has size `j + 1`.
* `CountableSkeleton.passStop_acyclic` — no production of the chain references a rule that
  reaches its own rule.
* `CountableSkeleton.LeastFixedPointWitness.infinite_derivations_without_cycle` — the two
  mechanisms together: infinitely many derivations of bounded size on a rule with infinitely many
  productions, and derivations of unbounded size on a chain, neither with a cycle.

## Modeling decisions

* **The skeletons of the library**: `CountableSkeleton.LeastFixedPointWitness.terminalSkeleton` (one
  rule, productions `ℕ`, every production has no references) and the pass/stop chain
  `CountableSkeleton.chain` with its paths `CountableSkeleton.passStopPath`; size is the node count.

## Scope

Witnesses only; no statement about every countable skeleton.

## Tags

witness, countable skeleton, infinitely many productions, chain, size, cycle
-/

@[expose] public section

noncomputable section

namespace PricedGrammars

namespace CountableSkeleton

/-- **The path with `j` passes has size `j + 1`.** -/
theorem nodeCount_passStopPath (n j : ℕ) : (passStopPath n j).nodeCount = j + 1 := by
  induction j generalizing n with
  | zero => simp [passStopPath, Derivation.nodeCount_node]
  | succ j ih =>
    rw [passStopPath, Derivation.nodeCount_node]
    simp [ih, add_comm]

/-- **No production of the pass/stop chain references a rule reaching back**: the chain has no
cycle. -/
theorem passStop_acyclic (n : ℕ) (p : Bool) (S : ℕ)
    (hS : passStop.mult n p S ≠ 0) :
    ¬ passStop.Reach S n := by
  rw [chain_mult_apply] at hS
  split_ifs at hS with h
  · subst h
    exact fun hR => absurd (chain_reach_le hR) (by omega)
  · exact absurd rfl hS

namespace LeastFixedPointWitness

/-- **Every derivation of the terminal rule has size one.** -/
theorem terminalSkeleton_nodeCount (τ : terminalSkeleton.Derivation ()) : τ.nodeCount = 1 := by
  cases τ with
  | node p ch => simp [Derivation.nodeCount_node]

/-- **The terminal rule has infinitely many derivations.** -/
theorem infinite_terminalSkeleton_derivation : Infinite (terminalSkeleton.Derivation ()) := by
  have h := infinite_setOf_nodeCount_eq_one (G := terminalSkeleton) (R := ())
    (Set.infinite_of_forall_exists_gt fun k => ⟨k + 1, rfl, Nat.lt_succ_self k⟩)
  exact Set.infinite_univ_iff.mp (h.mono (Set.subset_univ _))

/-- **The terminal rule references nothing**: its one rule is no cycle. -/
theorem terminalSkeleton_not_refs : ¬ terminalSkeleton.Refs () () := fun ⟨_, h⟩ => h rfl

/-- **Infinitely many derivations without a cycle, two ways**: the terminal rule has infinitely many
derivations, all of size one, and references nothing; the pass/stop chain has from `R_0` a
derivation of every size `j + 1`, and no production references a rule reaching back. -/
theorem infinite_derivations_without_cycle :
    (Infinite (terminalSkeleton.Derivation ()) ∧ (∀ τ : terminalSkeleton.Derivation (), τ.nodeCount
        = 1) ∧
      ¬ terminalSkeleton.Refs () ()) ∧
    ((∀ j : ℕ, ∃ τ : passStop.Derivation 0, τ.nodeCount = j + 1) ∧
      ∀ n (p : Bool) S, passStop.mult n p S ≠ 0 →
        ¬ passStop.Reach S n) :=
  ⟨⟨infinite_terminalSkeleton_derivation, terminalSkeleton_nodeCount, terminalSkeleton_not_refs⟩,
    fun j => ⟨passStopPath 0 j, nodeCount_passStopPath 0 j⟩, passStop_acyclic⟩

end LeastFixedPointWitness

end CountableSkeleton

end PricedGrammars

end
