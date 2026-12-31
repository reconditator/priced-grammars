/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CoreRuleSet

/-!
# Positive row mass gives a block

The row mass of rows `Q` at a rule `R` on a core rule set `V₀` is the total of the block law over
the blocks at `R` (the finite derivations of the killed region rooted at `R`). A rule with no block
has row mass `0`. So positive row mass at a rule gives a block there, and row mass one at every core
rule gives a block at every core rule: the hypothesis that builds the inlined skeleton
`CountableSkeleton.inlineOnto`. A statement on the inlined skeleton that assumes row mass one at
every core rule therefore needs no productivity to have these blocks.

## Main results

* `CountableSkeleton.nonempty_block_of_rowMass_ne_zero` — a rule of positive row mass has a block.
* `CountableSkeleton.nonempty_block_of_rowMass_eq_one` — row mass one at every core rule gives a
  block at every core rule.

## Modeling decisions

* The rows `Q` are any nonnegative row function; no law, charge or skeleton hypothesis is used.

## Scope

* Nothing is said about blocks at a rule of row mass `0`; the inlined skeleton needs a block at
  every core rule, and this module gives one only from positive row mass.

## Tags

countable skeleton, core rule set, block, row mass, inlining
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **Positive row mass gives a block**: the row mass at `R` is a sum over the blocks at `R`, so it
is `0` when there is none. -/
theorem nonempty_block_of_rowMass_ne_zero {Q : ∀ R, G.Production R → ℝ≥0∞} {V₀ : Set V} {R : V}
    (h : G.rowMass Q V₀ R ≠ 0) : Nonempty (G.Block V₀ R) := by
  by_contra hne
  rw [not_nonempty_iff] at hne
  exact h (by rw [rowMass, tsum_empty])

/-- **Row mass one gives a block at every core rule.** -/
theorem nonempty_block_of_rowMass_eq_one {Q : ∀ R, G.Production R → ℝ≥0∞} {V₀ : Set V}
    (hrm : ∀ R : V₀, G.rowMass Q V₀ R = 1) (R : V₀) : Nonempty (G.Block V₀ R) :=
  nonempty_block_of_rowMass_ne_zero ((hrm R).symm ▸ one_ne_zero)

end CountableSkeleton

end PricedGrammars

end
