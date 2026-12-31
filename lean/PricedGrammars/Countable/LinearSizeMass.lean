/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.LawClasses
import PricedGrammars.Countable.SizeTruncatedMass

/-!
# Size and height agree on a skeleton of linear productions

On a skeleton each of whose productions carries at most one reference, a derivation is a path:
its number of nodes is its number of levels. So the mass of the derivations with at most `n`
nodes is the mass of those of height at most `n`, `Q_R(height ≤ n)`, and the mass of the
derivations with exactly `n + 1` nodes is the difference of two height masses.

## Main results

* `CountableSkeleton.tsum_ite_nodeCount_le_eq_heightMass` — at most one reference per production:
  the mass of the derivations from `R` with at most `n` nodes is `Q_R(height ≤ n)`; any row
  function.
* `CountableSkeleton.tsum_ite_nodeCount_eq_succ_add_heightMass` — under the same hypothesis the
  mass of the derivations with exactly `n + 1` nodes plus `Q_R(height ≤ n)` is
  `Q_R(height ≤ n + 1)`.

## Modeling decisions

* The size of a derivation is `CountableSkeleton.Derivation.nodeCount`, the height mass is
  `CountableSkeleton.heightMass`; masses are in `[0, ∞]`, so the statements hold for every row
  function, a law's rows included.

## Scope

* Only skeletons whose productions all carry at most one reference are treated; on a branching
  skeleton the size and the height differ and the size-truncated mass is only a subsolution
  (`CountableSkeleton.tsum_ite_nodeCount_le_succ_le_generatingMap`).

## Tags

countable skeleton, derivation, size, height, linear productions
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **Size and height masses agree on linear productions**: if every production has at most one
reference, the mass of the derivations from `R` with at most `n` nodes is `Q_R(height ≤ n)`. -/
theorem tsum_ite_nodeCount_le_eq_heightMass (Q : ∀ R, G.Production R → ℝ≥0∞)
    (h : G.RefsBoundedBy 1) (n : ℕ) (R : V) :
    ∑' τ : G.Derivation R, (if τ.nodeCount ≤ n then G.derivMass Q τ else 0) =
      G.heightMass Q n R := by
  rw [heightMass_eq_iterate]
  induction n generalizing R with
  | zero =>
    refine (ENNReal.tsum_eq_zero.2 fun τ => ?_).trans rfl
    rcases τ with ⟨p, ch⟩
    rw [if_neg]
    rw [Derivation.nodeCount_node]
    omega
  | succ n ih =>
    rw [tsum_ite_nodeCount_le_succ_eq_generatingMap Q n (h R), Function.iterate_succ_apply']
    rw [show (fun S => ∑' τ : G.Derivation S, if τ.nodeCount ≤ n then G.derivMass Q τ else 0) =
      (⇑(G.generatingMap Q))^[n] 0 from funext ih]

/-- **The mass of the derivations of size `n + 1`** on linear productions (every production has at
most one reference): added to `Q_R(height ≤ n)` it gives `Q_R(height ≤ n + 1)`. -/
theorem tsum_ite_nodeCount_eq_succ_add_heightMass (Q : ∀ R, G.Production R → ℝ≥0∞)
    (h : G.RefsBoundedBy 1) (n : ℕ) (R : V) :
    (∑' τ : G.Derivation R, if τ.nodeCount = n + 1 then G.derivMass Q τ else 0) +
        G.heightMass Q n R = G.heightMass Q (n + 1) R := by
  rw [← tsum_ite_nodeCount_le_eq_heightMass Q h, ← tsum_ite_nodeCount_le_eq_heightMass Q h,
    ← ENNReal.tsum_add]
  refine tsum_congr fun τ => ?_
  by_cases h1 : τ.nodeCount = n + 1
  · rw [if_pos h1, if_neg (by omega), if_pos (by omega), add_zero]
  · rw [if_neg h1, zero_add]
    by_cases h2 : τ.nodeCount ≤ n
    · rw [if_pos h2, if_pos (by omega)]
    · rw [if_neg h2, if_neg (by omega)]

end CountableSkeleton

end PricedGrammars
