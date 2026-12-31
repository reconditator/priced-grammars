/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Census
public import PricedGrammars.Witness.CountableLeastFixedPointWitness

/-!
# Infinitely many derivations of one size, and the pressure at order zero

The pressure at order zero is the growth rate of the numbers of derivations by size. An infinite
number at one size does not make it infinite: on the one rule `R → a_k`, `k ≥ 1`, there are
infinitely many derivations of size one and none of any other size, and the pressure is `−∞`.

## Main results

* `CountableSkeleton.InfiniteTerminalWitness.infinite_terminal` — infinitely many terminal
  productions.
* `CountableSkeleton.InfiniteTerminalWitness.pressure_zero_eq_bot` — the pressure at order zero is
  `−∞`, at every row function.

## Modeling decisions

* The skeleton is `CountableSkeleton.LeastFixedPointWitness.terminalSkeleton`. The pressure is
  `CountableSkeleton.pressure`, a limit superior in the extended reals, with `ln 0 = −∞`.

## Scope

* One grammar; no value of the pressure is claimed elsewhere.
-/

@[expose] public section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace InfiniteTerminalWitness

open LeastFixedPointWitness

/-- **The pressure at order zero can be `−∞`** at a rule with infinitely many terminal productions:
on `R → a_k`, `k ≥ 1`, at every row function, no derivation has two nodes. -/
theorem pressure_zero_eq_bot (P : ∀ R, terminalSkeleton.Production R → ℝ≥0∞) :
    terminalSkeleton.pressure P () 0 = ⊥ := by
  have hone : ∀ τ : terminalSkeleton.Derivation (), τ.nodeCount = 1 := by
    rintro ⟨p, ch⟩
    rw [Derivation.nodeCount_node]
    exact congrArg (1 + ·) (Finset.sum_eq_zero fun S hS => absurd hS (by simp))
  have hzero : (fun n => terminalSkeleton.strataSum P () n 0) =ᶠ[atTop] 0 := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    refine ENNReal.tsum_eq_zero.2 fun τ => if_neg ?_
    rw [hone τ]
    omega
  rw [pressure, ExpGrowth.expGrowthSup_congr hzero, ExpGrowth.expGrowthSup_zero]

/-- The terminal productions of the one rule are infinitely many. -/
theorem infinite_terminal : {p : terminalSkeleton.Production () |
    terminalSkeleton.IsTerminal p}.Infinite :=
  (Set.infinite_univ (α := ℕ)).mono fun _ _ => rfl

end InfiniteTerminalWitness

end CountableSkeleton

end PricedGrammars
