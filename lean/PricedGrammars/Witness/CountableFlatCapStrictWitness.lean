/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableFlatCapWitness
import PricedGrammars.Countable.FlatMeanSizeStrict

/-!
# The size cap of the flat law binds strictly on the tree of width two or more

On the skeleton `flatCap wd` the counting series is finite at `1/wd` and infinite above it, and the
mean size of the flat law there is finite. Below `1/wd` the mean size is strictly smaller, so no
value `x` other than `1/wd` reaches it.

## Main results

* `CountableSkeleton.FlatCapWitness.flatMeanSize_root_lt` — the mean size at every `0 < x < 1/wd` is
  below the one at `1/wd`.

## Modeling decisions

* The skeleton and its counts are those of `PricedGrammars.Witness.CountableFlatCapWitness`.

## Scope

* One family of skeletons, at the root.

## Tags

witness, flat law, mean size, counting series
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

open FlatCapWitness in
/-- **The mean size of the flat law is largest at `1/wd` only**: at every `0 < x < 1/wd` it is
strictly smaller, from the start of the level tree of width `wd ≥ 2`. -/
theorem FlatCapWitness.flatMeanSize_root_lt {wd : ℕ} (hwd : 2 ≤ wd) {x : ℝ≥0∞} (hx : x ≠ 0)
    (hlt : x < (wd : ℝ≥0∞)⁻¹) :
    (flatCap wd).flatMeanSize x (root wd) < (flatCap wd).flatMeanSize (wd : ℝ≥0∞)⁻¹ (root wd) := by
  have hpos : ∀ k, (flatCap wd).exactCount (root wd) (k + 1) ≠ 0 := fun k => by
    rw [exactCount_root_succ (by omega) k]
    exact_mod_cast (levelCount_pos (by omega) k).ne'
  have hex : ∀ n, (flatCap wd).exactCount (root wd) n ≠ 0 →
      ∃ τ : (flatCap wd).Derivation (root wd), τ.nodeCount = n := fun n h => by
    by_contra hne
    push Not at hne
    exact h (ENNReal.tsum_eq_zero.2 fun τ => if_neg (hne τ))
  obtain ⟨τ, hτ⟩ := hex 1 (hpos 0)
  obtain ⟨τ', hτ'⟩ := hex 2 (hpos 1)
  exact flatMeanSize_lt_of_lt hlt hx (countingSeries_inv_ne_top hwd _) (τ := τ) (τ' := τ')
    (by omega)

end CountableSkeleton

end PricedGrammars
