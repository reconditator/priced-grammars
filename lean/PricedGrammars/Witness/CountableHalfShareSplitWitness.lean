/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.HarmonicPart
public import PricedGrammars.Countable.PhantomShare
public import PricedGrammars.Witness.CountableComputablePresentationWitness
import PricedGrammars.Witness.CountableComputableEntriesWitness

/-!
# The split of the solved charge needs a share profile

At a share profile the least fixed point `x` splits at every rule as the expected charge `y` of the
pricing output, plus the potential of the phantoms, plus the harmonic part
(`CountableSkeleton.chargedLfp_eq_expectedCharge_potential_harmonicPart_of_isShareProfile`). At
unnormalised shares whose scale is below one this fails. On the one-rule grammar `R → a`
(`CountableSkeleton.ComputablePresentationWitness.terminalRule`) at the unit charge and the share
`1/2`, the least fixed point is `2`, the pricing output puts `1` on `a`, its expected charge is
`1`, there is no phantom and the harmonic part is `0`: `2 ≠ 1 + 0 + 0`. The missing `1` is the
unpaid share `1 − 1/2` times the least fixed point.

## Main results

* `CountableSkeleton.HalfShareSplitWitness.witness_terminalRule_halfShare_split_fails` — at the
  unit charge (a charge floor) and the unnormalised share `1/2` (share scale `1/2`): `x = 2`,
  `y = 1`, the potential of the phantoms `0`, the harmonic part `0`; the split fails, and so does
  "`x = y + 𝔥` exactly when the potential of the phantoms vanishes".

## Modeling decisions

* The grammar is the one-rule skeleton `terminalRule`; its least fixed point `c/s` is
  `CountableSkeleton.ComputablePresentationWitness.chargedLfp_terminalRule_share`.
* The phantoms are the productions of infinite production charge (`CountableSkeleton.IsPhantom`);
  `a` references nothing, so its production charge is its charge `1`.

## Scope

A witness: one grammar at one charge and one share. It shows that the share profile cannot be
replaced by unnormalised shares of scale below one in the split as stated; the split with the
unpaid share (the share scale's deficit `1 − ms_R` and the phantoms' share) is not stated here.

## Tags

witness, countable skeleton, share profile, unnormalised shares, harmonic part, phantom production
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace HalfShareSplitWitness

open ComputablePresentationWitness

/-- **The share `1/2`** on the one-rule grammar `R → a`. -/
def halfShare : ∀ R, terminalRule.Production R → ℝ≥0∞ := fun _ _ => 2⁻¹

/-- The share `1/2` is an unnormalised share, of scale `1/2`
(`CountableSkeleton.HalfShareSplitWitness.shareScale_halfShare`). -/
theorem isUnnormalizedShares_halfShare : terminalRule.IsUnnormalizedShares halfShare :=
  fun _ _ => ⟨by simp [halfShare], by simp [halfShare]⟩

/-- The share scale of `1/2` is `1/2`. -/
theorem shareScale_halfShare (R : Unit) : terminalRule.shareScale halfShare R = 2⁻¹ := by
  rw [shareScale_apply]
  simp [halfShare]

/-- The least fixed point on `R → a` at the unit charge and the share `1/2` is `2`. -/
theorem chargedLfp_halfShare : terminalRule.chargedLfp terminalRule.unitCharge halfShare = 2 := by
  funext R
  have h := chargedLfp_terminalRule_share (c := 1) one_ne_zero 2⁻¹
  change terminalRule.chargedLfp (fun _ _ => 1) (fun _ _ => 2⁻¹) R = 2
  rw [Subsingleton.elim R (), h]
  simp

/-- The pricing output at the least fixed point puts `1` on `a`, on `R → a` at the unit charge and
the share `1/2`. -/
theorem pricingOutput_halfShare :
    terminalRule.pricingOutput terminalRule.unitCharge halfShare
      (terminalRule.chargedLfp terminalRule.unitCharge halfShare) = fun _ _ => 1 := by
  funext R p
  rw [chargedLfp_halfShare, pricingOutput]
  simp [halfShare, prodCharge, unitCharge, ENNReal.inv_mul_cancel]

/-- The mean matrix of the pricing output is zero on `R → a` at the unit charge and the share `1/2`.
-/
theorem meanMatrix_halfShare :
    terminalRule.meanMatrix (terminalRule.pricingOutput terminalRule.unitCharge halfShare
      (terminalRule.chargedLfp terminalRule.unitCharge halfShare)) = 0 := by
  funext R S
  simp [meanMatrix_apply]

/-- The potential of a vector under the zero kernel is the vector. -/
theorem potential_zero_kernel (d : Unit → ℝ≥0∞) : (0 : NonnegKernel Unit).potential d = d := by
  funext i
  rw [NonnegKernel.potential_apply, tsum_eq_single 0 fun n hn => ?_]
  · simp
  · rw [zero_pow hn]
    simp [NonnegKernel.smul_apply]

/-- **The split of the solved charge needs a share profile.** On `R → a` at the unit charge (a
charge floor) and the unnormalised share `1/2`: the least fixed point is `2`, the expected charge
of the pricing output `1`, the potential of the phantoms `0` and the harmonic part `0`; so
`x = y + Σ_k M^k(dft ⊙ x) + 𝔥` fails at the rule, and `x = y + 𝔥` fails while the potential of the
phantoms vanishes. -/
theorem witness_terminalRule_halfShare_split_fails :
    terminalRule.HasChargeFloor terminalRule.unitCharge ∧
      terminalRule.IsUnnormalizedShares halfShare ∧ terminalRule.shareScale halfShare () = 2⁻¹ ∧
      terminalRule.chargedLfp terminalRule.unitCharge halfShare () = 2 ∧
      terminalRule.expectedCharge terminalRule.unitCharge
        (terminalRule.pricingOutput terminalRule.unitCharge halfShare
          (terminalRule.chargedLfp terminalRule.unitCharge halfShare)) () = 1 ∧
      (terminalRule.meanMatrix (terminalRule.pricingOutput terminalRule.unitCharge halfShare
          (terminalRule.chargedLfp terminalRule.unitCharge halfShare))).potential
        (fun S => terminalRule.phantomShare terminalRule.unitCharge halfShare
          (terminalRule.chargedLfp terminalRule.unitCharge halfShare) S *
            terminalRule.chargedLfp terminalRule.unitCharge halfShare S) () = 0 ∧
      terminalRule.harmonicPart terminalRule.unitCharge halfShare
        (terminalRule.chargedLfp terminalRule.unitCharge halfShare) () = 0 ∧
      terminalRule.chargedLfp terminalRule.unitCharge halfShare () ≠
        terminalRule.expectedCharge terminalRule.unitCharge
            (terminalRule.pricingOutput terminalRule.unitCharge halfShare
              (terminalRule.chargedLfp terminalRule.unitCharge halfShare)) () +
          (terminalRule.meanMatrix (terminalRule.pricingOutput terminalRule.unitCharge halfShare
              (terminalRule.chargedLfp terminalRule.unitCharge halfShare))).potential
            (fun S => terminalRule.phantomShare terminalRule.unitCharge halfShare
              (terminalRule.chargedLfp terminalRule.unitCharge halfShare) S *
                terminalRule.chargedLfp terminalRule.unitCharge halfShare S) () +
          terminalRule.harmonicPart terminalRule.unitCharge halfShare
            (terminalRule.chargedLfp terminalRule.unitCharge halfShare) () ∧
      terminalRule.chargedLfp terminalRule.unitCharge halfShare () ≠
        terminalRule.expectedCharge terminalRule.unitCharge
            (terminalRule.pricingOutput terminalRule.unitCharge halfShare
              (terminalRule.chargedLfp terminalRule.unitCharge halfShare)) () +
          terminalRule.harmonicPart terminalRule.unitCharge halfShare
            (terminalRule.chargedLfp terminalRule.unitCharge halfShare) () := by
  have hy : terminalRule.expectedCharge terminalRule.unitCharge
      (terminalRule.pricingOutput terminalRule.unitCharge halfShare
        (terminalRule.chargedLfp terminalRule.unitCharge halfShare)) () = 1 := by
    rw [expectedCharge, meanMatrix_halfShare, potential_zero_kernel, pricingOutput_halfShare]
    simp [chargePerNode, unitCharge]
  have hpot : (terminalRule.meanMatrix (terminalRule.pricingOutput terminalRule.unitCharge
      halfShare (terminalRule.chargedLfp terminalRule.unitCharge halfShare))).potential
        (fun S => terminalRule.phantomShare terminalRule.unitCharge halfShare
          (terminalRule.chargedLfp terminalRule.unitCharge halfShare) S *
            terminalRule.chargedLfp terminalRule.unitCharge halfShare S) () = 0 := by
    rw [meanMatrix_halfShare, potential_zero_kernel, chargedLfp_halfShare]
    simp [phantomShare, IsPhantom, prodCharge, unitCharge]
  have hh : terminalRule.harmonicPart terminalRule.unitCharge halfShare
      (terminalRule.chargedLfp terminalRule.unitCharge halfShare) () = 0 := by
    rw [harmonicPart_apply]
    refine le_antisymm ((iInf_le _ 1).trans_eq ?_) zero_le
    rw [meanMatrix_halfShare, pow_one, NonnegKernel.smul_apply]
    simp
  have hx : terminalRule.chargedLfp terminalRule.unitCharge halfShare () = 2 :=
    congrFun chargedLfp_halfShare ()
  refine ⟨hasChargeFloor_unitCharge, isUnnormalizedShares_halfShare, shareScale_halfShare (),
    hx, hy, hpot, hh, ?_, ?_⟩
  · rw [hx, hy, hpot, hh]; norm_num
  · rw [hx, hy, hh]; norm_num

end HalfShareSplitWitness

end CountableSkeleton

end PricedGrammars
