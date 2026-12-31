/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.LongDenominatorChainWitness

/-!
# The long-denominator chain: each solved charge is a harmonic mean of the one below

On the chain `X_0 → ε | ε`, `X_i → ⟨X_{i−1}⟩ | ⟨X_{i−1}⟩` (`LongDenominatorChainWitness.graph n`)
with the pair of charges `(1, 2)` at every rule and equal shares, the solved charge at `X_i`,
`1 ≤ i ≤ n`, is the harmonic mean `2 / ((1 + y)⁻¹ + (2 + y)⁻¹)` of `1 + y` and `2 + y`, where `y`
is the solved charge at `X_{i−1}`.

## Main results

* `LongDenominatorChainWitness.meanStep_eq_harmonicMean` — for `y ≥ 0`, the mean step
  `LongDenominatorChainWitness.meanStep y` is `2 / ((1 + y)⁻¹ + (2 + y)⁻¹)`.
* `LongDenominatorChainWitness.chargedLfp_succ_eq_harmonicMean` — for `i : Fin n`, the from-zero
  solve at rule `i.succ` is the harmonic mean of `1 + y` and `2 + y`, `y` the from-zero solve at
  rule `i.castSucc`, at the chain's charge and equal shares.

## Modeling decisions

* The harmonic mean of two positive numbers `a, b` is written `2 / (a⁻¹ + b⁻¹)`. The solved
  charge is the from-zero solve `Skeleton.chargedLfp`, read through
  `LongDenominatorChainWitness.chargedLfp_eq_chainValue`.

## Scope

* The statements are about this chain at its charge and equal shares only.

## Tags

witness
-/

@[expose] public section

namespace PricedGrammars

namespace LongDenominatorChainWitness

open Skeleton

/-- **The mean step is the harmonic mean** of `1 + y` and `2 + y` at every `y ≥ 0`. -/
theorem meanStep_eq_harmonicMean {y : ℚ} (hy : 0 ≤ y) :
    meanStep y = 2 / ((1 + y)⁻¹ + (2 + y)⁻¹) := by
  have h1 : (1 + y) ≠ 0 := by positivity
  have h2 : (2 + y) ≠ 0 := by positivity
  have h3 : (3 + 2 * y) ≠ 0 := by positivity
  rw [meanStep]
  field_simp
  ring

/-- **Each solved charge of the chain is the harmonic mean of the two production charges above the
one below**: at rule `i.succ` the from-zero solve is `2 / ((1 + y)⁻¹ + (2 + y)⁻¹)` with `y` the
from-zero solve at rule `i.castSucc`. Here the chain is taken at its charge, `1` and `2` on the two
productions of every rule, and equal shares. -/
theorem chargedLfp_succ_eq_harmonicMean (n : ℕ) (i : Fin n) :
    (graph n).chargedLfp (charge n) (graph n).equalShares i.succ =
      2 / ((1 + (graph n).chargedLfp (charge n) (graph n).equalShares i.castSucc)⁻¹ +
        (2 + (graph n).chargedLfp (charge n) (graph n).equalShares i.castSucc)⁻¹) := by
  rw [chargedLfp_eq_chainValue, chargedLfp_eq_chainValue, Fin.val_succ, Fin.val_castSucc,
    chainValue, meanStep_eq_harmonicMean (chainValue_nonneg _)]
  push_cast
  rfl

end LongDenominatorChainWitness

end PricedGrammars
