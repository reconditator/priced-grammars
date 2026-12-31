/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Pricing.PricingOutput
public import PricedGrammars.Solver.CertificateFrameShares
public import PricedGrammars.Solver.ClusterWitness
public import PricedGrammars.Solver.SolverCalculus
import PricedGrammars.ChargedOperator.ConcaveUniqueness
import PricedGrammars.Solver.StepChargeEqualShareBridge

/-!
# The two-rule cluster witness in the charged frame

The two-rule grammar `clusterG` (`X` with twenty `⟨X⟩`, ten `⟨Y⟩` and one costed exit, `Y` with a
hundred `⟨Y⟩` and one costed exit), its fixed point `Γ̄ ≡ 10⁶` and the supersolution
`x = (1 + ξ^rel)Γ̄`, `ξ^rel = (2, 1)`, are built in `ClusterWitness`. This file reads the witness in
the charged frame at the step charge `1 + cost` and equal shares: the grammar is admissible, `Γ̄` is
a nonnegative fixed point, `x` a supersolution at error norm `2`, and both the depth-one and the
depth-two rules fail at `X`.

## Main results

* `clusterG_isAdmissibleGrammar` — the witness is admissible at the start `X` and its step charge.
* `errorNorm_clusterSolvedCharge_clusterx` — `‖x − Γ̄‖_{Γ̄} = 2`.
* `not_chargedDepthRuleAt_one_two` — the depth-one and depth-two rules both fail at `X`.
* `clusterG_depth_two_defeated` — the witness written out: solved charge `10⁶` at both rules,
  supersolution with relative errors `(2, 1)`, and at `X` the depth-one and depth-two rules fail.
* `exists_charged_depth_two_defeated` — the packaged witness: a two-rule admissible grammar with a
  nonnegative fixed point and a supersolution at error norm `2` on which, at one rule, the
  depth-one and depth-two rules both fail.

## Modeling decisions

* The charge is the step charge `1 + cost`, since the witness carries nonzero exit costs; the
  shares are equal. The charged objects are identified with the harmonic ones through
  `StepChargeEqualShareBridge`.

## Scope

This module is a witness: a hand-built grammar showing that a supersolution at the step charge
`1 + cost` and equal shares need not meet the depth-one or the depth-two certificate rule
(`Skeleton.ChargedDepthRuleAt`) at every rule; nothing here is a result about every
admissible grammar.

One grammar, one supersolution, depths one and two. Nothing here addresses depth three or more
on this grammar, other charges or other shares.

## Tags

witness
-/

@[expose] public section

namespace PricedGrammars

namespace ClusterWitness

open Skeleton

/-- Both rules are reachable from `X`. -/
theorem clusterG_isPreconditioned : clusterG.IsPreconditioned true := by
  intro b
  cases b
  · exact CountFlow.UsedReaches.step CountFlow.UsedReaches.refl
      (show clusterG.Production true from (⟨20, by decide⟩ : Fin 31)) trivial (by decide)
  · exact CountFlow.UsedReaches.refl

/-- The witness is productive: it has a nonnegative fixed point. -/
theorem clusterG_productive : clusterG.Productive :=
  (clusterG.exists_nonneg_fixedPoint_iff_productive).1
    ⟨clusterSolvedCharge, fun _ => by
        unfold clusterSolvedCharge V₀; norm_num, isFixedPoint_clusterSolvedCharge⟩

/-- The witness is admissible at the start `X` and its step charge. -/
theorem clusterG_isAdmissibleGrammar : clusterG.IsAdmissibleGrammar true clusterG.stepCharge :=
  ⟨clusterG_isPreconditioned, clusterG_productive, clusterG.isActiveCharge_stepCharge true⟩

/-- The fixed point is positive. -/
theorem clusterSolvedCharge_pos : ∀ b, 0 < clusterSolvedCharge b := fun _ => by
    unfold clusterSolvedCharge V₀; norm_num

/-- The supersolution has error norm `2`. -/
theorem errorNorm_clusterSolvedCharge_clusterx : errorNorm clusterSolvedCharge clusterx = 2 :=
  errorNorm_eq_of_le_of_eq clusterSolvedCharge_pos clusterSolvedCharge_le_clusterx (by norm_num)
    sub_clusterSolvedCharge_le_two_mul ⟨true, by change 3 * V₀ - V₀ = 2 * V₀; ring⟩

/-- At the step charge and equal shares, the depth-one and the depth-two rules both fail at
the rule `X`. -/
theorem not_chargedDepthRuleAt_one_two :
    ¬ clusterG.ChargedDepthRuleAt clusterG.stepCharge clusterG.equalShares
        clusterSolvedCharge clusterx 1
        true ∧
      ¬ clusterG.ChargedDepthRuleAt clusterG.stepCharge clusterG.equalShares
          clusterSolvedCharge clusterx 2
        true := by
  have hslack : ∀ K, clusterG.chargedDepthSlack clusterG.stepCharge clusterG.equalShares
      clusterSolvedCharge clusterx K true = clusterG.truncSum clusterx
        (fun S => clusterx S - clusterG.Φ clusterx S) K true +
        clusterG.aqIter clusterx clusterPsi K true - clusterPsi true := fun K => by
    rw [clusterG.chargedDepthSlack_stepCharge_equalShares isFixedPoint_clusterSolvedCharge,
      errorNorm_clusterSolvedCharge_clusterx, clusterPsi_eq_certProfileTwo]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [chargedDepthRuleAt_iff_slack, hslack, truncSum_one, aqIter_one] at h
    linarith [add_aqApply_clusterPsi_lt_clusterPsi]
  · rw [chargedDepthRuleAt_iff_slack, hslack, truncSum_succ, truncSum_one] at h
    have h2 : clusterG.aqIter clusterx clusterPsi 2 true =
        clusterG.aqApply clusterx (fun b => clusterG.aqApply clusterx clusterPsi b) true := rfl
    have h1 : clusterG.aqIter clusterx (fun S => clusterx S - clusterG.Φ clusterx S) 1 true =
        clusterG.aqApply clusterx (fun b => clusterx b - clusterG.Φ clusterx b) true := rfl
    rw [h1, h2] at h
    linarith [add_aqApply_two_clusterPsi_lt_clusterPsi]

/-- **The two-rule grammar that defeats depth two.** At the step charge and equal shares the witness
is admissible at `X`, its nonnegative fixed point is `10⁶` at both rules, the state `(3, 2)·Γ̄` is a
supersolution of error norm `2`, and at `X` both the depth-one and the depth-two rules fail. -/
theorem clusterG_depth_two_defeated :
    clusterG.IsAdmissibleGrammar true clusterG.stepCharge ∧
    clusterG.IsNonnegFixedPoint clusterG.stepCharge clusterG.equalShares clusterSolvedCharge ∧
    (∀ R, clusterSolvedCharge R = 10 ^ 6) ∧
    clusterG.IsSupersolution clusterG.stepCharge clusterG.equalShares clusterx ∧
    (clusterx true = (1 + 2) * clusterSolvedCharge true ∧
      clusterx false = (1 + 1) * clusterSolvedCharge false) ∧
    errorNorm clusterSolvedCharge clusterx = 2 ∧
    ¬ clusterG.ChargedDepthRuleAt clusterG.stepCharge clusterG.equalShares clusterSolvedCharge
        clusterx 1 true ∧
    ¬ clusterG.ChargedDepthRuleAt clusterG.stepCharge clusterG.equalShares clusterSolvedCharge
        clusterx 2 true := by
  refine ⟨clusterG_isAdmissibleGrammar,
    (clusterG.isNonnegFixedPoint_stepCharge_equalShares_iff clusterSolvedCharge).2
      ⟨fun b => (clusterSolvedCharge_pos b).le, isFixedPoint_clusterSolvedCharge⟩, fun _ => ?_,
    (clusterG.isSupersolution_stepCharge_equalShares_iff clusterx).2
      ⟨fun b => (clusterSolvedCharge_pos b).le.trans (clusterSolvedCharge_le_clusterx b),
        Phi_clusterx_le⟩, ⟨?_, ?_⟩, errorNorm_clusterSolvedCharge_clusterx,
    not_chargedDepthRuleAt_one_two⟩
  · unfold clusterSolvedCharge V₀
    norm_num
  · change 3 * V₀ = (1 + 2) * V₀
    ring
  · change 2 * V₀ = (1 + 1) * V₀
    ring

/-- **Depth two is defeated at equal shares on a two-rule grammar.** There are a two-rule
grammar admissible at some start and charge, a nonnegative fixed point at equal shares and a
supersolution at error norm `2` such that at one rule both the depth-one and the depth-two rules
fail. -/
theorem exists_charged_depth_two_defeated :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : Skeleton V) (s : V)
      (γ : G.ProdFun) (Γ x : V → ℝ),
      Fintype.card V = 2 ∧ G.IsAdmissibleGrammar s γ
          ∧ G.IsNonnegFixedPoint γ G.equalShares Γ ∧
      G.IsSupersolution γ G.equalShares x ∧ errorNorm Γ x = 2 ∧
      ∃ R : V, ¬ G.ChargedDepthRuleAt γ G.equalShares Γ x 1 R ∧
        ¬ G.ChargedDepthRuleAt γ G.equalShares Γ x 2 R :=
  have h := clusterG_depth_two_defeated
  ⟨Bool, inferInstance, inferInstance, clusterG, true, clusterG.stepCharge,
    clusterSolvedCharge, clusterx, rfl, h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.2.1, true,
    h.2.2.2.2.2.2⟩

end ClusterWitness

end PricedGrammars
