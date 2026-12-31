/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CoreRuleSetMeans
public import PricedGrammars.Countable.CoreRuleSetProfile
public import PricedGrammars.Witness.CountableTwoRayWalkWitness
import PricedGrammars.Witness.CountableTwoRayWalkCoreWitness

/-!
# The two-ray walk inlined onto `{R_0}`: the escape moved into a deficit

On the walk `R_n → a | ⟨R_{n+1}⟩ | ⟨R_{n−1}⟩` at its law and the unit charge, at the fibre point
`x = 4 + 𝔥⁺` (`(cp, cm) = (1, 0)`, `x(R_0) = 5`) and the core rule set `{R_0}`, the reduced
pricing's identity reads `d^{V₀} + M^{V₀}·x(R_0) = 7/2 + (1/8)·5 = 33/8 = (33/40)·5`: the core
rule's share scale is `33/40` and its deficit `7/40`, the chance that the spine escapes before
returning to `R_0` (`CountableSkeleton.coreShareScaleDeficit_mul_eq_harmonicPart`).

## Main results

* `CountableSkeleton.TwoRayWalkWitness.inliningDeficit_values` — at `(cp, cm) = (1, 0)` and
  `{R_0}`: the expected charge of the piece `7/2`, the first-entrance kernel `1/8`, `x(R_0) = 5`,
  `d^{V₀} + M^{V₀}·x(R_0) = 33/8 = ms^{V₀}·x(R_0)`, `ms^{V₀} = 33/40` and the deficit `7/40`.

## Modeling decisions

* The charge per node and the first-entrance kernel are those of the walk's law, which is the
  pricing output at every fibre point (`CountableSkeleton.TwoRayWalkWitness.prices_fibreCharge`);
  the share scale and its deficit are read at the fibre point's profile, `lawFamily` at `fibreCharge
  1 0`.

## Scope

A witness at one fibre point and one core rule set; the general identity is not restated here.

## Tags

witness, two-ray walk, core rule set, deficit, inlining
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace TwoRayWalkWitness

/-- **The inlining moves the escape into a deficit** at `(cp, cm) = (1, 0)` and `{R_0}`:
`d^{V₀} = 7/2`, `M^{V₀}(R_0, R_0) = 1/8`, `x(R_0) = 5`, `d^{V₀} + M^{V₀}·x(R_0) = 33/8`, which is
`ms^{V₀}·x(R_0)` with `ms^{V₀} = 33/40`, and the deficit `1 − ms^{V₀}` is `7/40`. Here the charge is
the unit charge and the law is that of the two-ray walk. -/
theorem inliningDeficit_values :
    twoRayWalk.pieceExpectedCharge twoRayWalk.unitCharge walkLaw.rows {0} ⟨0, Set.mem_singleton 0⟩ =
        ENNReal.ofReal (7 / 2) ∧
      (twoRayWalk.meanMatrix walkLaw.rows).firstEntranceKernel {0} ⟨0, Set.mem_singleton 0⟩
        ⟨0, Set.mem_singleton 0⟩ = ENNReal.ofReal (1 / 8) ∧
      fibreCharge 1 0 0 = ENNReal.ofReal 5 ∧
      twoRayWalk.pieceExpectedCharge twoRayWalk.unitCharge walkLaw.rows {0} ⟨0, Set.mem_singleton 0⟩
          +
          (twoRayWalk.meanMatrix walkLaw.rows).firstEntranceKernel {0}
            ⟨0, Set.mem_singleton 0⟩ ⟨0, Set.mem_singleton 0⟩ * fibreCharge 1 0 0 =
        ENNReal.ofReal (33 / 8) ∧
      twoRayWalk.coreShareScale twoRayWalk.unitCharge
          (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge 1 0))
          (fibreCharge 1 0) {0} ⟨0, Set.mem_singleton 0⟩ * fibreCharge 1 0 0 =
        ENNReal.ofReal (33 / 8) ∧
      twoRayWalk.coreShareScale twoRayWalk.unitCharge
          (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge 1 0))
          (fibreCharge 1 0) {0} ⟨0, Set.mem_singleton 0⟩ = ENNReal.ofReal (33 / 40) ∧
      twoRayWalk.coreShareScaleDeficit twoRayWalk.unitCharge
          (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge 1 0))
          (fibreCharge 1 0) {0} ⟨0, Set.mem_singleton 0⟩ = ENNReal.ofReal (7 / 40) := by
  have hx : fibreCharge 1 0 0 = ENNReal.ofReal 5 := by
    rw [fibreCharge_zero]
    norm_num
  have hms := coreShareScale_fibreCharge_values.1
  have hsum : ENNReal.ofReal (7 / 2) + ENNReal.ofReal (1 / 8) * ENNReal.ofReal 5 =
      ENNReal.ofReal (33 / 8) := by
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  refine ⟨pieceExpectedCharge_walkLaw, firstEntranceKernel_walkLaw, hx, ?_, ?_, hms, ?_⟩
  · rw [pieceExpectedCharge_walkLaw, firstEntranceKernel_walkLaw, hx, hsum]
  · rw [hms, hx, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  · rw [coreShareScaleDeficit, hms, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ (by norm_num)]
    norm_num

end TwoRayWalkWitness

end CountableSkeleton

end PricedGrammars
