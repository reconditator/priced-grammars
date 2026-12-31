/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Census
public import PricedGrammars.Countable.FlatLaw
import PricedGrammars.Countable.InfiniteProductions

/-!
# Counting at a rule with infinitely many terminal productions

At a rule with infinitely many terminal productions there are infinitely many derivations of size
one. So the number of derivations of size one is `∞`, the counting series is infinite at every
`x ≠ 0` and its singular point is `0`: no flat law exists there.

## Main results

* `CountableSkeleton.exactCount_one_eq_top`, `CountableSkeleton.census_one_eq_top` — the number of
  derivations of size one is `∞`.
* `CountableSkeleton.countingSeries_eq_top_of_infinite_terminal`,
  `CountableSkeleton.flatSingularPoint_eq_zero_of_infinite_terminal` — the counting series is `∞` at
  every `x ≠ 0`, and the singular point is `0`.

## Modeling decisions

* The hypothesis is that the terminal productions of the rule form an infinite set. The counts are
  sums of ones over the derivations, in `[0, ∞]`.

## Scope

* At a rule with infinitely many productions of which finitely many are terminal nothing is said.
* The pressure at order zero is not decided: it can be `−∞`, as on `R → a_k`, `k ≥ 1`, where every
  derivation has size one (`CountableSkeleton.InfiniteTerminalWitness.pressure_zero_eq_bot`).
-/

@[expose] public section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {R : V}

/-- **The number of derivations of size one is `∞`** at a rule with infinitely many terminal
productions. -/
theorem exactCount_one_eq_top (h : {p : G.Production R | G.IsTerminal p}.Infinite) :
    G.exactCount R 1 = ⊤ := by
  have hinf := (infinite_setOf_nodeCount_eq_one h).to_subtype
  refine top_le_iff.1 ?_
  calc (⊤ : ℝ≥0∞) = ∑' _ : {τ : G.Derivation R | τ.nodeCount = 1}, (1 : ℝ≥0∞) :=
        (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
    _ = ∑' τ : {τ : G.Derivation R | τ.nodeCount = 1}, if τ.1.nodeCount = 1 then 1 else 0 :=
        tsum_congr fun τ => (if_pos τ.2).symm
    _ ≤ G.exactCount R 1 := ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
        fun τ : G.Derivation R => if τ.nodeCount = 1 then 1 else 0

/-- The census at size one is `∞` at a rule with infinitely many terminal productions, at every row
function. -/
theorem census_one_eq_top (P : ∀ R, G.Production R → ℝ≥0∞)
    (h : {p : G.Production R | G.IsTerminal p}.Infinite) : G.census P R 1 = ⊤ := by
  rw [← exactCount_one_eq_top h]
  exact tsum_congr fun τ => by simp

/-- **The counting series is `∞` at every `x ≠ 0`** at a rule with infinitely many terminal
productions. -/
theorem countingSeries_eq_top_of_infinite_terminal
    (h : {p : G.Production R | G.IsTerminal p}.Infinite) {x : ℝ≥0∞} (hx : x ≠ 0) :
    G.countingSeries x R = ⊤ := by
  rw [countingSeries_eq_tsum_exactCount]
  refine top_le_iff.1 (le_trans ?_ (ENNReal.le_tsum 1))
  rw [exactCount_one_eq_top h, pow_one, ENNReal.top_mul hx]

/-- **The singular point is `0`** at a rule with infinitely many terminal productions: no positive
`x` has a flat law. -/
theorem flatSingularPoint_eq_zero_of_infinite_terminal
    (h : {p : G.Production R | G.IsTerminal p}.Infinite) : G.flatSingularPoint R = 0 := by
  refine le_antisymm (iSup₂_le fun x hx => ?_) zero_le
  by_contra h0
  exact hx (countingSeries_eq_top_of_infinite_terminal h (not_le.1 h0).ne')

end CountableSkeleton

end PricedGrammars
