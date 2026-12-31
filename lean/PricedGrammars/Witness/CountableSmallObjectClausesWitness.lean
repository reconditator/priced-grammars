/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ChainSkeleton
public import PricedGrammars.Countable.DiversityExport
public import PricedGrammars.StructureChange.LiftBudgetCeiling
import PricedGrammars.Witness.CountableDiversityChainWitness
import PricedGrammars.Witness.LiftCeilingSupremumWitness

/-!
# Witness facts of the plain chain and the lift family, stated whole

Two witness facts, each stated whole from the facts proved separately.

* On the plain chain `R_n → a | ⟨R_{n+1}⟩` every rule is all-exit, every solution of the
  Diversity export equation at the unit shares has `pool(R_0) ≥ n + 1` for every `n`, and none is
  finite at the start.
* The selection bounds of the lift family `stayChainBlocks (L + 1)` of the stay witness at equal
  shares are all below one and have supremum one: no ceiling below one survives the countable family
  of lifts.

## Main results

* `CountableSkeleton.InexactChainWitness.plainChain_no_exportVector` — the plain chain's facts.
* `BlockLift.stayChainBlocks_no_ceiling` — the lift family's facts.

## Modeling decisions

* **Packaging only.** Each theorem is the conjunction of facts of
  `PricedGrammars/Witness/CountableDiversityChainWitness.lean` and
  `PricedGrammars/Witness/LiftCeilingSupremumWitness.lean`; no new mathematics.

## Scope

Witness facts only; the general statements they witness are elsewhere.

## Tags

witness, plain chain, Diversity export, lift budget, selection bound
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace InexactChainWitness

/-- **The plain chain has no Diversity export vector** (the witness whole): every rule is
all-exit; every solution of the export equation at the unit shares has `pool(R_0) ≥ n + 1` for
every `n`; and no solution is finite at the start. -/
theorem plainChain_no_exportVector :
    (∀ n, passStop.IsAllExit n) ∧
      (∀ pool : ℕ → ℝ≥0∞, passStop.SolvesAllExitExport (fun _ _ => 1) pool →
        ∀ n : ℕ, (n : ℝ≥0∞) + 1 ≤ pool 0) ∧
      ¬ ∃ pool : ℕ → ℝ≥0∞, pool 0 ≠ ⊤ ∧ passStop.SolvesAllExitExport (fun _ _ => 1) pool :=
  ⟨passStop_isAllExit, fun _ h n => natCast_add_one_le_exportVector h n,
    not_exists_finite_exportVector⟩

end InexactChainWitness

end CountableSkeleton

namespace BlockLift

/-- **No lift ceiling survives the countable family of lifts** (the witness whole): every selection
bound at equal shares of the family `stayChainBlocks (L + 1)` is below one, and their supremum is
one. -/
theorem stayChainBlocks_no_ceiling :
    (∀ L : ℕ, (liftGraph stayWitness (stayChainBlocks (L + 1))).selectionBound
      (liftGraph stayWitness (stayChainBlocks (L + 1))).equalShares < 1) ∧
    ⨆ L : ℕ, (liftGraph stayWitness (stayChainBlocks (L + 1))).selectionBound
      (liftGraph stayWitness (stayChainBlocks (L + 1))).equalShares = 1 :=
  ⟨stayChainBlocks_selectionBound_lt_one, iSup_stayChainBlocks_selectionBound⟩

end BlockLift

end PricedGrammars

end
