/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ChainFinishing
public import PricedGrammars.Witness.CountableHubClimbWitness

/-!
# The hub and the climb: a stop floor of one quarter

The law `CountableSkeleton.HubClimbWitness.hubLaw` on the hub-and-climb skeleton
`CountableSkeleton.HubClimbWitness.hubClimb` takes its terminal production `a` with probability
`3/10` at the hub `o` and `1/2 − 2^{−(k+1)} ≥ 1/4` at the climb rule `C_k`: its terminal share is
at least one quarter at every rule, so the law has a stop floor.

## Main results

* `CountableSkeleton.HubClimbWitness.quarter_le_terminalShare_hubLaw` — the terminal share is at
  least `1/4` at every rule.
* `CountableSkeleton.HubClimbWitness.hasStopFloor_hubLaw` — the law has a stop floor.

## Modeling decisions

* The terminal share is `CountableSkeleton.terminalShare` (the mass of the productions with no
  references); a stop floor is `CountableSkeleton.HasStopFloor`.

## Scope

* A witness: one law on one skeleton.

## Tags

witness, countable skeleton, hub, climb, stop floor
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace HubClimbWitness

/-- **The terminal share of the hub-and-climb law is at least one quarter at every rule.** -/
theorem quarter_le_terminalShare_hubLaw (R : ℕ) :
    (4⁻¹ : ℝ≥0∞) ≤ hubClimb.terminalShare hubLaw.rows R := by
  have hT : hubClimb.IsTerminal (R := R) (2 : Fin 3) := by
    cases R <;> rfl
  refine le_trans ?_ (ENNReal.le_tsum
    (⟨2, hT⟩ : {p : hubClimb.Production R // hubClimb.IsTerminal p}))
  rw [hubLaw_rows]
  have h4 : (4⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 4) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
  rw [h4]
  refine ENNReal.ofReal_le_ofReal ?_
  cases R with
  | zero => change (1 / 4 : ℝ) ≤ 3 / 10; norm_num
  | succ k =>
    have h : (1 / 2 : ℝ) ^ (k + 2) ≤ 1 / 4 := by
      calc (1 / 2 : ℝ) ^ (k + 2) = (1 / 2) ^ k * (1 / 4) := by ring
        _ ≤ 1 * (1 / 4) := by gcongr; exact pow_le_one₀ (by norm_num) (by norm_num)
        _ = 1 / 4 := one_mul _
    change (1 / 4 : ℝ) ≤ 1 / 2 - (1 / 2) ^ (k + 2)
    linarith

/-- **The hub-and-climb law has a stop floor** (one quarter). -/
theorem hasStopFloor_hubLaw : hubClimb.HasStopFloor hubLaw.rows :=
  ⟨4⁻¹, by norm_num, quarter_le_terminalShare_hubLaw⟩

end HubClimbWitness

end CountableSkeleton

end PricedGrammars
