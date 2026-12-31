/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableNonComputableSolvedChargeWitness

/-!
# Witness: the enumeration built from halting, stage by stage

The values of the enumeration `haltEnum` of the witness for a solved charge that is not a
computable real, as one equation: the stage that pairs a code number `e` with a step count `t` is
sent to `2 * e` when the code numbered `e` halts on input `0` within `t + 1` steps and not within
`t`, and to twice the stage plus one otherwise.

## Main results

* `CountableSkeleton.ComputablePresentationWitness.haltEnum_apply`: the value of `haltEnum` at a
  stage `k`, read through `Nat.unpair`.
* `CountableSkeleton.ComputablePresentationWitness.haltEnum_pair`: the value at the stage
  `Nat.pair e t`, for every code number `e` and step count `t`. Every stage is such a pair.

## Modeling decisions

* **Halting within a number of steps** is `HaltingChainWitness.halted`, the test the definition
  of `haltEnum` uses, at the code `Denumerable.ofNat Code e` numbered `e` and the input `0`.
* **One equation.** The case split is a conditional on the proposition "halted within `t + 1`
  steps and not within `t`", so that one equation gives both cases at every stage.

## Scope

* The two statements unfold a definition of a witness; they hold for every stage and say nothing
  beyond the definition.

## Tags

witness, enumeration, halting
-/

@[expose] public section

noncomputable section

open Nat.Partrec (Code)

namespace PricedGrammars

namespace CountableSkeleton

namespace ComputablePresentationWitness

open HaltingChainWitness

/-- **The enumeration built from halting at a stage**: the stage `k`, read as the pair of a code
number and a step count, is sent to twice the code number when the code halts on input `0`
within one step more than the count and not within the count, and to `2 * k + 1` otherwise. -/
theorem haltEnum_apply (k : ℕ) :
    haltEnum k =
      if halted (Denumerable.ofNat Code k.unpair.1) 0 (k.unpair.2 + 1) = true ∧
          halted (Denumerable.ofNat Code k.unpair.1) 0 k.unpair.2 = false
      then 2 * k.unpair.1 else 2 * k + 1 := by
  unfold haltEnum
  cases halted (Denumerable.ofNat Code k.unpair.1) 0 (k.unpair.2 + 1) <;>
    cases halted (Denumerable.ofNat Code k.unpair.1) 0 k.unpair.2 <;> rfl

/-- **The enumeration built from halting at the stage `(e, t)`**: the stage that pairs the code
number `e` with the step count `t` is sent to `2 * e` when the code numbered `e` halts on input
`0` within `t + 1` steps and not within `t`, and to twice the stage plus one otherwise. -/
theorem haltEnum_pair (e t : ℕ) :
    haltEnum (Nat.pair e t) =
      if halted (Denumerable.ofNat Code e) 0 (t + 1) = true ∧
          halted (Denumerable.ofNat Code e) 0 t = false
      then 2 * e else 2 * Nat.pair e t + 1 := by
  rw [haltEnum_apply, Nat.unpair_pair]

end ComputablePresentationWitness

end CountableSkeleton

end PricedGrammars
