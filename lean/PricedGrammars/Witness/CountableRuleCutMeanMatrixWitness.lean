/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableRuleCutFloorWitness
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Witness.CountableRuleCutRowsWitness

/-!
# The mean matrix and the charge per node of the rule cut without a charge floor

The statements this witness bounds: along an increasing family of kept sets exhausting every rule's
productions, under a charge floor at a share profile, at a rule whose least fixed point is finite,
the mean matrix entries in its row and its charge per node, read at the rescaled rule cut's pricing
output, converge to their values at the solved charge
(`CountableSkeleton.tendsto_meanMatrix_rescaled_of_hasChargeFloor`,
`CountableSkeleton.tendsto_chargePerNode_rescaled_of_hasChargeFloor`). The witness is the pass/stop
chain `CountableSkeleton.SolvedChargeContinuumWitness.passChain` at `c > 2` with the front kept
sets, where every hypothesis but the charge floor holds
(`CountableSkeleton.SolvedChargeContinuumWitness.tendsto_gfp_ne_chargedLfp_frontKept`) and the least
fixed point is finite at every rule. The rows of the rescaled cut tend to the rows at the greatest
fixed point, which differs from the least one at `R_0` and so at `R_1`.

* The entry `(R_0, R_1)` of the mean matrix is the pricing output of the pass production of
  `R_0`; the rows at both fixed points sum to one, so it differs between them as the terminal
  production's output does, and the entry does not converge to its value at the solved charge.
* At `R_0` both productions are charged one, so the charge per node there is the row's total, one
  at every `N` and at the solved charge: it converges. At `R_1` the pass production is charged
  `c^{−1} ≠ 1`, the charge per node is `c^{−1} + (1 − c^{−1})·P(a|R_1)` on a probability row, and
  it does not converge to its value at the solved charge.

## Main results

* `CountableSkeleton.SolvedChargeContinuumWitness.not_tendsto_meanMatrix_rescaled_frontKept` — at
  `c > 2`, with `Γ̄(R_0)` finite, the entry `(R_0, R_1)` does not converge to its value at the
  solved charge.
* `CountableSkeleton.SolvedChargeContinuumWitness.not_tendsto_chargePerNode_rescaled_frontKept` —
  at `c > 2`, with `Γ̄(R_1)` finite, the charge per node at `R_1` does not converge to its value at
  the solved charge.
* `CountableSkeleton.SolvedChargeContinuumWitness.chargePerNode_rescaled_frontKept_zero` — at
  every `c > 0`, the charge per node at `R_0` is one for the rescaled cut at every `N` and at the
  solved charge.

## Modeling decisions

* The chain is `CountableSkeleton.SolvedChargeContinuumWitness.passChain` at one reference, with
  its charge `CountableSkeleton.SolvedChargeContinuumWitness.passCharge`, its equal shares and the
  front kept sets `CountableSkeleton.SolvedChargeContinuumWitness.frontKept`;
  the hypotheses that hold there are proved in
  `CountableSkeleton.SolvedChargeContinuumWitness.tendsto_gfp_ne_chargedLfp_frontKept`.
* The gap at `R_1` is read from the gap at `R_0`: a solved charge at `R_0` is a function of its
  value at `R_1` (`CountableSkeleton.SolvedChargeContinuumWitness.toReal_eq`).

## Scope

This module is a witness: one hand-built chain grammar; nothing here is a result about every
admissible grammar. It shows that the charge floor cannot be dropped from the convergence of the
mean matrix entries and of the charge per node of the rescaled rule cut when only a floor at every
rule holds, at the entry `(R_0, R_1)` and at the rule `R_1`; at `R_0` the charge per node
converges. It does not show which weaker hypothesis would suffice. The failure is at `c > 2`: at
`c ≤ 2` the greatest fixed point is the least one
(`CountableSkeleton.SolvedChargeContinuumWitness.chargedLfp_eq_gfp_iff`).

## Tags

witness, countable skeleton, chain grammar, rule cut, rescaled shares, mean matrix, charge per
node, charge floor, greatest fixed point
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace SolvedChargeContinuumWitness

variable {c : ℝ≥0}

/-- The entry `(R_0, R_1)` of the mean matrix of a row function on the pass/stop chain is its
value at the pass production of `R_0`. -/
theorem meanMatrix_passChain_zero_one (Q : ∀ n, (passChain 1).Production n → ℝ≥0∞) :
    (passChain 1).meanMatrix Q 0 1 = Q 0 true := by
  rw [meanMatrix_apply, tsum_bool]
  simp

/-- The charge per node of a row function at `R_n` of the pass/stop chain:
`Q(a|R_n) + Q(pass|R_n)·c^{−n}`. -/
theorem chargePerNode_passChain_apply (Q : ∀ n, (passChain 1).Production n → ℝ≥0∞) (n : ℕ) :
    (passChain 1).chargePerNode (passCharge c) Q n =
      Q n false + Q n true * ((c⁻¹ ^ n : ℝ≥0) : ℝ≥0∞) := by
  rw [chargePerNode_apply, tsum_bool]
  simp [passCharge]

/-- At a solved charge the pricing output at `R_n` is a probability row over its two
productions. -/
theorem pricingOutput_false_add_true {x : ℕ → ℝ≥0∞}
    (hx : (passChain 1).IsSolvedCharge (passCharge c) halfShares x) (n : ℕ) :
    (passChain 1).pricingOutput (passCharge c) halfShares x n false +
      (passChain 1).pricingOutput (passCharge c) halfShares x n true = 1 := by
  rw [← tsum_pricingOutput (hx.pos n) (hx.ne_top n) (congrFun hx.fixed n), tsum_bool, add_comm]

/-- **The mean matrix of the rescaled cut needs the charge floor** (`c > 2`): the least fixed point
is finite at `R_0`, and the entry `(R_0, R_1)` of the mean matrix of the rescaled cut's pricing
output does not tend to the entry at the solved charge. -/
theorem not_tendsto_meanMatrix_rescaled_frontKept (hc : 2 < c) :
    (passChain 1).chargedLfp (passCharge c) halfShares 0 ≠ ⊤ ∧
    ¬ Tendsto (fun N => (passChain 1).meanMatrix ((passChain 1).pricingOutput (passCharge c)
        (fun R p => (passChain 1).keptShares halfShares (frontKept N) R p /
          (passChain 1).shareScale ((passChain 1).keptShares halfShares (frontKept N)) R)
        ((passChain 1).chargedLfp (passCharge c)
          (fun R p => (passChain 1).keptShares halfShares (frontKept N) R p /
            (passChain 1).shareScale ((passChain 1).keptShares halfShares (frontKept N)) R)))
        0 1) atTop
      (𝓝 ((passChain 1).meanMatrix ((passChain 1).pricingOutput (passCharge c) halfShares
        ((passChain 1).chargedLfp (passCharge c) halfShares)) 0 1)) := by
  have hc0 : c ≠ 0 := by positivity
  refine ⟨(isSolvedCharge_least hc0).ne_top 0, fun h => ?_⟩
  simp only [meanMatrix_passChain_zero_one] at h
  have heq := tendsto_nhds_unique (tendsto_pricingOutput_rescaled_frontKept_apply hc0 0 true) h
  have hg := pricingOutput_false_add_true (isSolvedCharge_greatest (bs := 1) hc0) 0
  have hl := pricingOutput_false_add_true (isSolvedCharge_least (bs := 1) hc0) 0
  rw [heq, ← hl] at hg
  have hfin : (passChain 1).pricingOutput (passCharge c) halfShares
      ((passChain 1).chargedLfp (passCharge c) halfShares) 0 true ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (hl ▸ le_add_self)
  exact pricingOutput_gfp_ne_chargedLfp hc ((ENNReal.add_left_inj hfin).1 hg)

/-- **The charge per node of the rescaled cut needs the charge floor** (`c > 2`): the least fixed
point is finite at `R_1`, and the charge per node at `R_1` of the rescaled cut's pricing output
does not tend to its value at the solved charge. -/
theorem not_tendsto_chargePerNode_rescaled_frontKept (hc : 2 < c) :
    (passChain 1).chargedLfp (passCharge c) halfShares 1 ≠ ⊤ ∧
    ¬ Tendsto (fun N => (passChain 1).chargePerNode (passCharge c)
        ((passChain 1).pricingOutput (passCharge c)
          (fun R p => (passChain 1).keptShares halfShares (frontKept N) R p /
            (passChain 1).shareScale ((passChain 1).keptShares halfShares (frontKept N)) R)
          ((passChain 1).chargedLfp (passCharge c)
            (fun R p => (passChain 1).keptShares halfShares (frontKept N) R p /
              (passChain 1).shareScale ((passChain 1).keptShares halfShares (frontKept N)) R)))
        1) atTop
      (𝓝 ((passChain 1).chargePerNode (passCharge c) ((passChain 1).pricingOutput (passCharge c)
        halfShares ((passChain 1).chargedLfp (passCharge c) halfShares)) 1)) := by
  have hc0 : c ≠ 0 := by positivity
  have hG := isSolvedCharge_greatest (bs := 1) hc0
  have hL := isSolvedCharge_least (bs := 1) hc0
  refine ⟨hL.ne_top 1, fun h => ?_⟩
  simp only [chargePerNode_passChain_apply] at h
  have heq := tendsto_nhds_unique (((tendsto_pricingOutput_rescaled_frontKept_apply hc0 1
    false).add (ENNReal.Tendsto.mul_const (tendsto_pricingOutput_rescaled_frontKept_apply hc0 1
      true) (Or.inr ENNReal.coe_ne_top)))) h
  have hg := pricingOutput_false_add_true hG 1
  have hl := pricingOutput_false_add_true hL 1
  set a := (passChain 1).pricingOutput (passCharge c) halfShares
    ((passChain 1).chargedPhiAtShares (passCharge c) halfShares).gfp 1 false with ha
  set b := (passChain 1).pricingOutput (passCharge c) halfShares
    ((passChain 1).chargedPhiAtShares (passCharge c) halfShares).gfp 1 true
  set a' := (passChain 1).pricingOutput (passCharge c) halfShares
    ((passChain 1).chargedLfp (passCharge c) halfShares) 1 false with ha'
  set b' := (passChain 1).pricingOutput (passCharge c) halfShares
    ((passChain 1).chargedLfp (passCharge c) halfShares) 1 true
  have hat : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hg ▸ le_self_add)
  have hbt : b ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hg ▸ le_add_self)
  have hat' : a' ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hl ▸ le_self_add)
  have hbt' : b' ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hl ▸ le_add_self)
  have h1 := congrArg ENNReal.toReal hg
  have h2 := congrArg ENNReal.toReal hl
  have h3 := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_add hat hbt] at h1
  rw [ENNReal.toReal_add hat' hbt'] at h2
  rw [ENNReal.toReal_add hat (ENNReal.mul_ne_top hbt ENNReal.coe_ne_top),
    ENNReal.toReal_add hat' (ENNReal.mul_ne_top hbt' ENNReal.coe_ne_top),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal] at h3
  set k : ℝ := ((c⁻¹ ^ 1 : ℝ≥0) : ℝ)
  have hk : k ≠ 1 := by
    simp only [k, pow_one, NNReal.coe_inv]
    have : (2 : ℝ) < c := by exact_mod_cast hc
    exact ne_of_lt (inv_lt_one_of_one_lt₀ (by linarith))
  have hprod : (1 - k) * (a.toReal - a'.toReal) = 0 := by
    linear_combination h3 - k * h1 + k * h2
  have haa : a = a' := (ENNReal.toReal_eq_toReal_iff' hat hat').1
    (sub_eq_zero.1 ((mul_eq_zero.1 hprod).resolve_left (sub_ne_zero.2 (Ne.symm hk))))
  have hpo : ∀ x : ℕ → ℝ≥0∞,
      (passChain 1).pricingOutput (passCharge c) halfShares x 1 false = 2⁻¹ * x 1 := fun x => by
    rw [pricingOutput_apply, prodCharge_eq_tsum]
    simp [passCharge, halfShares]
  rw [ha, ha', hpo, hpo] at haa
  have h11 := (ENNReal.mul_right_inj (by simp) (by simp)).1 haa
  have h00 : ((passChain 1).chargedPhiAtShares (passCharge c) halfShares).gfp 0 =
      (passChain 1).chargedLfp (passCharge c) halfShares 0 := by
    rw [← ENNReal.toReal_eq_toReal_iff' (hG.ne_top 0) (hL.ne_top 0), toReal_eq hc0 hG 0,
      toReal_eq hc0 hL 0, zero_add, h11]
  exact (chargedLfp_zero_lt_gfp_zero (bs := 1) (by simpa using hc) one_ne_zero).ne h00.symm

/-- **At `R_0` the charge per node does not see the gap**: both productions of `R_0` are charged
one, so at every `c > 0` the charge per node at `R_0` is one for the rescaled cut at every `N`
and at the solved charge. -/
theorem chargePerNode_rescaled_frontKept_zero (hc : c ≠ 0) (N : ℕ) :
    (passChain 1).chargePerNode (passCharge c)
        ((passChain 1).pricingOutput (passCharge c)
          (fun R p => (passChain 1).keptShares halfShares (frontKept N) R p /
            (passChain 1).shareScale ((passChain 1).keptShares halfShares (frontKept N)) R)
          ((passChain 1).chargedLfp (passCharge c)
            (fun R p => (passChain 1).keptShares halfShares (frontKept N) R p /
              (passChain 1).shareScale ((passChain 1).keptShares halfShares (frontKept N)) R)))
        0 = 1 ∧
      (passChain 1).chargePerNode (passCharge c) ((passChain 1).pricingOutput (passCharge c)
        halfShares ((passChain 1).chargedLfp (passCharge c) halfShares)) 0 = 1 := by
  simp only [chargePerNode_passChain_apply, pow_zero, ENNReal.coe_one, mul_one]
  refine ⟨?_, pricingOutput_false_add_true (isSolvedCharge_least (bs := 1) hc) 0⟩
  have hv := chargedLfp_rescaled_frontKept_eq hc (Nat.zero_le N)
  have h1 : 1 ≤ realBack c 1 0 (N - 0) 1 :=
    one_le_realBack (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc)) _ 0 le_rfl
  have hpos : 0 < (passChain 1).chargedLfp (passCharge c)
      (fun R p => (passChain 1).keptShares halfShares (frontKept N) R p /
        (passChain 1).shareScale ((passChain 1).keptShares halfShares (frontKept N)) R) 0 := by
    rw [hv]
    exact ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le h1)
  rw [← tsum_pricingOutput hpos (by rw [hv]; exact ENNReal.ofReal_ne_top)
    (congrFun (chargedPhiAtShares_chargedLfp _ _) 0), tsum_bool, add_comm]

end SolvedChargeContinuumWitness

end CountableSkeleton

end PricedGrammars
