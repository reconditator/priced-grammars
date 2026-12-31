/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CoreRuleSet
public import PricedGrammars.Countable.RuleCutLowerEnd
public import PricedGrammars.Countable.SolverObjects
public import PricedGrammars.Witness.CountableProductiveSkeletonNeededWitness
public import PricedGrammars.Witness.CountableSolvedChargeContinuumWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.RuleCutJointBracket
import PricedGrammars.Witness.CountableLoopPricingReadingsWitness
import PricedGrammars.Witness.CountableRuleTruncationIndexingWitness

/-!
# A hypothesis of the joint bracket and one of the inlined law that cannot be dropped

*Finite levels of the indexing.* On the pass/stop chain at `passCharge c` and the half shares,
`c > 2`, with every rule at the index `0`, the two ends of the joint bracket of the rule cut and the
rule truncation close, although there are two solved charges.

*A productive skeleton.* On the loop `o → ⟨o⟩` at the unit charge, a floor, and the share `1` the
pricing output at the least fixed point is the zero row, and its row mass at `{o}` is `0`.

## Main results

* `CountableSkeleton.TruncationHypothesesWitness.witness_passChain_const_indexing_bracket_closes` —
  the bracket closes at the constant indexing, and there are two solved charges.
* `CountableSkeleton.TruncationHypothesesWitness.witness_loop_rowMass_eq_zero` — the loop.

## Modeling decisions

* The chain is `CountableSkeleton.SolvedChargeContinuumWitness.passChain 1`: the production `true`
  of `R_n` passes to `R_{n+1}`, the production `false` stops. The loop is
  `CountableSkeleton.LocalExtinctionCertificateWitness.loop`.

## Scope

* Witnesses only.
-/

@[expose] public section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace TruncationHypothesesWitness

open SolvedChargeContinuumWitness

variable {c : ℝ≥0}

/-- **The joint bracket can close with no unique solved charge when a level is infinite**: on the
pass/stop chain at `passCharge c` and the half shares, `c > 2`, with every production kept, every
rule at the index `0` and the tail stop's charge `c^{−n}`, which is at most every charge of `R_n`,
the gap of the bracket tends to `0` at every rule, and there are two solved charges. -/
theorem witness_passChain_const_indexing_bracket_closes (hc : 2 < c) :
    (passChain 1).IsShareProfile halfShares ∧
      (∀ n, 0 < c⁻¹ ^ n) ∧ (∀ n b, c⁻¹ ^ n ≤ passCharge c n b) ∧
      (∀ n, Tendsto (fun k : ℕ × ℕ =>
        OrderHom.lfp ((passChain 1).layerPhiAtShares (passCharge c)
          ((passChain 1).keptShares halfShares fun _ => Set.univ) {_n | k.2 < 0} fun _ => ⊤) n -
        OrderHom.lfp ((passChain 1).withTailStop.layerPhiAtShares
          ((passChain 1).tailStopCharge (passCharge c) fun n => c⁻¹ ^ n)
          ((passChain 1).tailStopShares halfShares fun _ => Set.univ) {_n | k.2 < 0}
          fun n => ((c⁻¹ ^ n : ℝ≥0) : ℝ≥0∞)) n) atTop (𝓝 0)) ∧
      ∃ x y : ℕ → ℝ≥0∞, x ≠ y ∧ (passChain 1).IsSolvedCharge (passCharge c) halfShares x ∧
        (passChain 1).IsSolvedCharge (passCharge c) halfShares y := by
  have hc0 : c ≠ 0 := (zero_le.trans_lt hc).ne'
  have hc1 : (1 : ℝ≥0) ≤ c := le_trans (by norm_num) hc.le
  have hg0 : ∀ n : ℕ, 0 < c⁻¹ ^ n := fun n => pow_pos (inv_pos.2 (pos_iff_ne_zero.2 hc0)) n
  have hg : ∀ n b, c⁻¹ ^ n ≤ passCharge c n b := fun n b => by
    cases b
    · exact pow_le_one' (inv_le_one_of_one_le₀ hc1) n
    · exact le_rfl
  have hlt := chargedLfp_zero_lt_gfp_zero (bs := 1) (c := c) (by simpa using hc) one_ne_zero
  have hL := isSolvedCharge_least (bs := 1) hc0
  refine ⟨isShareProfile_halfShares, hg0, hg, fun n => ?_, ?_⟩
  · have hlo := (monotone_tendsto_lfp_layerPhiAtShares_withTailStop (G := passChain 1)
      (γ := passCharge c) (m := halfShares) (fun R => (isShareProfile_halfShares.2 R).le)
      (g := fun n => c⁻¹ ^ n) hg0 hg (A := fun _ _ => Set.univ) (fun _ _ _ _ => subset_rfl)
      (fun _ _ => ⟨0, trivial⟩) fun _ => 0).2.2 n
    have hkept : (passChain 1).keptShares halfShares (fun _ => Set.univ) = halfShares := by
      funext S p
      simp [keptShares_apply]
    have hhi : ∀ k : ℕ × ℕ, OrderHom.lfp ((passChain 1).layerPhiAtShares (passCharge c)
        ((passChain 1).keptShares halfShares fun _ => Set.univ) {_n | k.2 < 0} fun _ => ⊤) n =
        (passChain 1).chargedLfp (passCharge c) halfShares n := fun k => by
      simp only [hkept, Nat.not_lt_zero, Set.ofPred_false,
        RuleTruncationIndexingWitness.layerPhiAtShares_empty]
      rfl
    simp_rw [hhi]
    have h := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (passChain 1).chargedLfp
      (passCharge c) halfShares n)) hlo (Or.inl (hL.ne_top n))
    rwa [tsub_self] at h
  · exact ⟨_, _, fun h => hlt.ne (congrFun h 0), hL, isSolvedCharge_greatest hc0⟩

open LocalExtinctionCertificateWitness ProductiveSkeletonNeededWitness
  LoopPricingReadingsWitness in
/-- **The inlined law of a priced law need not be proper off a productive skeleton**: on the loop at
the unit charge, a floor, and the share profile `1`, the row mass of the output at `{o}` is `0`. -/
theorem witness_loop_rowMass_eq_zero :
    ¬ loop.Productive ∧ loop.HasChargeFloor loop.unitCharge ∧ loop.IsShareProfile loopShares ∧
      loop.rowMass (loop.pricingOutput loop.unitCharge loopShares
        (loop.chargedLfp loop.unitCharge loopShares)) {()} () = 0 := by
  refine ⟨not_productive_loop, hasChargeFloor_unitCharge, isShareProfile_loopShares, ?_⟩
  have h0 : loop.pricingOutput loop.unitCharge loopShares
      (loop.chargedLfp loop.unitCharge loopShares) = 0 := by
    funext R p
    rw [chargedLfp_loop, pricingOutput_apply]
    simp [prodCharge, unitCharge]
  rw [h0, rowMass_eq_extinctionVector]
  refine le_antisymm (extinctionVector_le_of_generatingMap_le (s := 0) (fun R => ?_) ()) zero_le
  rw [generatingMap_apply]
  simp

end TruncationHypothesesWitness

end CountableSkeleton

end PricedGrammars
