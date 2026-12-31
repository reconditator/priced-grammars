/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CoreRuleSetProfile
public import PricedGrammars.Witness.CountableSolvedChargeContinuumWitness
import PricedGrammars.Countable.ChainCoreRuleSet
import PricedGrammars.Countable.InliningDeficitSplit
import PricedGrammars.Countable.InliningShareScale
import PricedGrammars.Countable.OneNodeBlockShare
import PricedGrammars.Witness.CountableCoreShareScaleShortfallWitness

/-!
# Two solved charges at the same shares with different reduced profiles at a core rule set

The pass/stop chain `R_n → a | ⟨R_{n+1}⟩` at the equal shares, `γ(a) = 1`, the passing production
of `R_n` charged `4^{−n}`
(`PricedGrammars.CountableSkeleton.SolvedChargeContinuumWitness`, one reference in the pass
production, `c = 4`), read at the core rule set `{R_0}`. Its least and greatest fixed points are two
solved charges of the same shares. At the greatest the priced law finishes and the profile is exact,
so the core rule's share scale is one; at the least the priced law does not finish and the share
scale is below one. So the reduced profile of the same shares depends on the solved charge. At
the least fixed point the identity of the deficit production by production fails for the passing
production of `R_0`: without row mass one at the core rule it does not hold.

## Main results

* `coreShareScale_greatest_eq_one`, `coreShareScale_least_lt_one`,
  `coreShareScale_least_lt_greatest`, `reducedProfile_least_ne_greatest` — the two solved charges
  of the equal shares give core rule share scales `< 1` and `= 1` at `R_0`, and different reduced
  profiles.
* `not_tsum_reducedProfile_node_add_true` — at the least fixed point the per-production identity
  of `CountableSkeleton.tsum_reducedProfile_node_add` fails for the passing production of `R_0`.
(All names are in this module's witness namespace.)

## Modeling decisions

* **The solved charges** are `CountableSkeleton.chargedLfp` (least) and the greatest fixed
  point of the charged operator, read through `SolvedChargeContinuumWitness.isSolvedCharge_least`
  and `SolvedChargeContinuumWitness.isSolvedCharge_greatest`.
* **The core rule set `{0}`**, which no production references
  (`CoreShareScaleShortfallWitness.mult_eq_zero`).

## Scope

This module is a witness: one hand-built chain grammar with infinitely many rules and a charge with
no floor; nothing here is a result about every admissible grammar. The values of the share scales
at the least fixed point are not computed.

## Tags

witness, countable skeleton, core rule set, share scale, reduced profile, solved charge
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace TwoSolvedChargesCoreScaleWitness

open SolvedChargeContinuumWitness CoreShareScaleShortfallWitness

/-- **The charge `(1, 4^{−n})` on the pass/stop chain is positive**: it is `1` on the stop `a` and
`4^{−n}` on the passing production of `R_n`. -/
theorem isPositiveCharge : (passChain 1).IsPositiveCharge (passCharge 4) := fun n b =>
  passCharge_pos (c := 4) (by norm_num) n b

/-- **At the greatest fixed point the core rule's share scale at `R_0` is one.** Here the grammar is
the pass/stop chain at equal shares and the charge `(1, 4^{−n})`, and the core rule set is `{R_0}`.
-/
theorem coreShareScale_greatest_eq_one :
    (passChain 1).coreShareScale (passCharge 4) halfShares
      ((passChain 1).chargedPhiAtShares (passCharge 4) halfShares).gfp {0} ⟨0, rfl⟩ = 1 := by
  have hx := isSolvedCharge_greatest (bs := 1) (c := 4) (by norm_num)
  have hfin := isFinishing_pricingOutput_gfp (c := 4) (by norm_num)
  have hrm : ∀ R : ({0} : Set ℕ), (passChain 1).rowMass ((passChain 1).pricingOutput
      (passCharge 4) halfShares ((passChain 1).chargedPhiAtShares (passCharge 4)
        halfShares).gfp) {0} R = 1 := fun R => by
    rw [rowMass_eq_extinctionVector_of_mult_eq_zero mult_eq_zero]
    exact congrFun hfin R
  exact coreShareScale_eq_one_of_harmonicPart_eq_zero {0} isPositiveCharge
    (isShareProfile_halfShares (bs := 1)).isClosedShareProfile hx hrm
    (congrFun (isExactAt hx) 0)

/-- **At the least fixed point the core rule's share scale at `R_0` is below one.** Here the grammar
is the pass/stop chain at equal shares and the charge `(1, 4^{−n})`, and the core rule set is
`{R_0}`. -/
theorem coreShareScale_least_lt_one :
    (passChain 1).coreShareScale (passCharge 4) halfShares
      ((passChain 1).chargedLfp (passCharge 4) halfShares) {0} ⟨0, rfl⟩ < 1 :=
  tsub_pos_iff_lt.mp coreShareScaleDeficit_pos

/-- **The same shares, two solved charges, two core rule share scales.** Here the grammar is the
pass/stop chain at equal shares and the charge `(1, 4^{−n})`, and the core rule set is `{R_0}`. -/
theorem coreShareScale_least_lt_greatest :
    (passChain 1).coreShareScale (passCharge 4) halfShares
        ((passChain 1).chargedLfp (passCharge 4) halfShares) {0} ⟨0, rfl⟩ <
      (passChain 1).coreShareScale (passCharge 4) halfShares
        ((passChain 1).chargedPhiAtShares (passCharge 4) halfShares).gfp {0} ⟨0, rfl⟩ := by
  rw [coreShareScale_greatest_eq_one]
  exact coreShareScale_least_lt_one

/-- **The reduced profile of the equal shares depends on the solved charge**: at `{R_0}` it differs
at the least and the greatest fixed point. Here the grammar is the pass/stop chain at equal shares
and the charge `(1, 4^{−n})`. -/
theorem reducedProfile_least_ne_greatest :
    (passChain 1).reducedProfile (passCharge 4) halfShares
        ((passChain 1).chargedLfp (passCharge 4) halfShares) {0} ≠
      (passChain 1).reducedProfile (passCharge 4) halfShares
        ((passChain 1).chargedPhiAtShares (passCharge 4) halfShares).gfp {0} := by
  intro h
  have h' := coreShareScale_least_lt_greatest
  rw [coreShareScale, coreShareScale, h] at h'
  exact lt_irrefl _ h'

/-- **Without row mass one the deficit production by production fails**: at the least fixed point,
for the passing production of `R_0`, the reduced profile of its blocks plus
`P(p|R_0)·Σ_{S ∉ {R_0}} c_p(S)·h′(S)/x(R_0)` is not its share. Here the grammar is the pass/stop
chain at equal shares and the charge `(1, 4^{−n})`, `P` is the pricing output at the least fixed
point `x`, and `h′` is `x` less the expected charge of the piece with its `R_0`-leaves charged
`x(R_0)`. -/
theorem not_tsum_reducedProfile_node_add_true :
    ∑' ch : (∀ S, Fin (((passChain 1).killedRegion {0}).mult 0 true S) →
        (passChain 1).Block {0} S),
        (passChain 1).reducedProfile (passCharge 4) halfShares
          ((passChain 1).chargedLfp (passCharge 4) halfShares) {0} ⟨0, rfl⟩
          (.node true ch) +
      (passChain 1).pricingOutput (passCharge 4) halfShares
          ((passChain 1).chargedLfp (passCharge 4) halfShares) 0 true *
        (∑' S, (((passChain 1).killedRegion {0}).mult 0 true S : ℝ≥0∞) *
          (((passChain 1).chargedLfp (passCharge 4) halfShares) -
            (((passChain 1).meanMatrix ((passChain 1).pricingOutput (passCharge 4) halfShares
              ((passChain 1).chargedLfp (passCharge 4) halfShares))).taboo {0}).potential
              ((passChain 1).chargePerNode (passCharge 4) ((passChain 1).pricingOutput
                (passCharge 4) halfShares ((passChain 1).chargedLfp (passCharge 4)
                  halfShares)) +
                (passChain 1).meanMatrix ((passChain 1).pricingOutput (passCharge 4) halfShares
                  ((passChain 1).chargedLfp (passCharge 4) halfShares)) •
                  ({0} : Set ℕ).indicator ((passChain 1).chargedLfp (passCharge 4)
                    halfShares))) S) /
        (passChain 1).chargedLfp (passCharge 4) halfShares 0 ≠ halfShares 0 true := by
  intro h
  have hx := isSolvedCharge_least (bs := 1) (c := 4) (by norm_num)
  have hc := (isShareProfile_halfShares (bs := 1)).isClosedShareProfile
  -- the escape vanishes: `x − z` is the taboo harmonic part, which is the harmonic part
  have h0 := sub_potential_taboo_eq_harmonicPart {0} isPositiveCharge hc hx
  rw [taboo_meanMatrix_eq_of_mult_eq_zero mult_eq_zero] at h0
  have hex : (passChain 1).harmonicPart (passCharge 4) halfShares
      ((passChain 1).chargedLfp (passCharge 4) halfShares) = 0 := isExactAt hx
  rw [harmonicPart] at hex
  rw [taboo_meanMatrix_eq_of_mult_eq_zero mult_eq_zero, h0, hex] at h
  simp only [Pi.zero_apply, mul_zero, tsum_zero, ENNReal.zero_div, add_zero] at h
  -- the terminal production keeps its share
  have hfalse : ∀ ch : (∀ S, Fin (((passChain 1).killedRegion {0}).mult 0 false S) →
      (passChain 1).Block {0} S),
      (passChain 1).reducedProfile (passCharge 4) halfShares
        ((passChain 1).chargedLfp (passCharge 4) halfShares) {0} ⟨0, rfl⟩
        (.node false ch) = halfShares 0 false := fun ch =>
    reducedProfile_node_eq_of_mult_mem isPositiveCharge hx {0} ⟨0, rfl⟩ false
      (fun S hS => absurd hS (by simp)) ch
  have hsum : (passChain 1).coreShareScale (passCharge 4) halfShares
      ((passChain 1).chargedLfp (passCharge 4) halfShares) {0} ⟨0, rfl⟩ = 1 := by
    rw [coreShareScale, tsum_derivation_eq, tsum_bool]
    rw [(((passChain 1).killedRegion {0}).childrenEquiv false).symm.tsum_eq
        (fun ch => (passChain 1).reducedProfile (passCharge 4) halfShares
          ((passChain 1).chargedLfp (passCharge 4) halfShares) {0} ⟨0, rfl⟩
          (.node false ch)),
      (((passChain 1).killedRegion {0}).childrenEquiv true).symm.tsum_eq
        (fun ch => (passChain 1).reducedProfile (passCharge 4) halfShares
          ((passChain 1).chargedLfp (passCharge 4) halfShares) {0} ⟨0, rfl⟩
          (.node true ch))]
    have hK : ∀ S, ((passChain 1).killedRegion {0}).mult 0 false S = 0 := fun S => by
      simp [Finsupp.filter_apply]
    have ch0 : ∀ S, Fin (((passChain 1).killedRegion {0}).mult 0 false S) →
        (passChain 1).Block {0} S := fun S i =>
      (Nat.not_lt_zero _ (lt_of_lt_of_eq i.2 (hK S))).elim
    have h1 : ∑' ch : (∀ S, Fin (((passChain 1).killedRegion {0}).mult 0 false S) →
        (passChain 1).Block {0} S),
        (passChain 1).reducedProfile (passCharge 4) halfShares
          ((passChain 1).chargedLfp (passCharge 4) halfShares) {0} ⟨0, rfl⟩
          (.node false ch) = halfShares 0 false := by
      rw [tsum_eq_single ch0 fun ch' hne => absurd (funext fun S => funext fun i =>
        (Nat.not_lt_zero _ (lt_of_lt_of_eq i.2 (hK S))).elim) hne]
      exact hfalse ch0
    have h2 : ∑' ch : (∀ S, Fin (((passChain 1).killedRegion {0}).mult 0 true S) →
        (passChain 1).Block {0} S),
        (passChain 1).reducedProfile (passCharge 4) halfShares
          ((passChain 1).chargedLfp (passCharge 4) halfShares) {0} ⟨0, rfl⟩
          (.node true ch) = halfShares 0 true := h
    refine (congrArg₂ (· + ·) h1 h2).trans ?_
    have := hc 0
    rwa [shareScale_apply, tsum_bool] at this
  exact (lt_irrefl _ (hsum ▸ coreShareScale_least_lt_one))

end TwoSolvedChargesCoreScaleWitness

end CountableSkeleton

end PricedGrammars

end
