/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.PhantomShare
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.UnpaidSharePotential

/-!
# The unpaid-share split at a fixed point, at share scale at most one, without a charge floor

At unnormalised shares of share scale at most one at every rule, every fixed point `x` of the
charged operator is, at every rule, the expected charge of its pricing output, plus the potential
under the pricing output's mean matrix of the unpaid share times `x`, plus the harmonic part. No
charge floor, no positivity of `x`, no finiteness of `x` and no productive skeleton is assumed:
at a rule where `x` is `0` or `∞` the pricing output's row is zero; where `x` is `∞` the unpaid
share is one, so both sides are `∞`, and where `x` is `0` both sides are `0`. In particular the
least fixed point satisfies the split at every charge, and at a share profile the unpaid share is
the phantoms' share.

## Main results

* `CountableSkeleton.chargedLfp_unpaidShare_split_of_shareScale_le_one` — the split of
  `CountableSkeleton.eq_expectedCharge_add_potential_unpaidShare_add_harmonicPart_of_fixedPt` at the
  least fixed point, without a charge floor.
* `CountableSkeleton.chargedLfp_eq_expectedCharge_potential_harmonicPart_of_isShareProfile` — at a
  share profile: `x = y + Σ_k M^k(dft ⊙ x) + 𝔥` at every rule, without a charge floor, with `x` the
  least fixed point, `y` and `M` the expected charge and the mean matrix of the pricing output at
  `x`, `dft` the phantoms' share and `𝔥` the harmonic part.
* `CountableSkeleton.eq_expectedCharge_add_harmonicPart_iff_of_fixedPt`,
  `CountableSkeleton.chargedLfp_eq_expectedCharge_add_harmonicPart_iff_of_isShareProfile` —
  `x(R) = y(R) + 𝔥(R)`, with `x` a fixed point (at a share profile the least one) and `y` the
  expected charge of its pricing output, exactly when the potential of the unpaid share (at a share
  profile: of the phantoms) vanishes at `R`, at every rule, without a charge floor.
* `CountableSkeleton.expectedCharge_eq_zero_and_harmonicPart_eq_zero_of_fixedPt` — at a rule where
  a fixed point is `0` or `∞` the expected charge of the pricing output and the harmonic part
  vanish.

## Modeling decisions

* The unpaid share at `S` is `(1 − 𝔰(S)) + dft_x(S)` with the share scale `𝔰`
  (`CountableSkeleton.shareScale`) and the phantoms' share `dft_x`
  (`CountableSkeleton.phantomShare`), as in `PricedGrammars.Countable.UnpaidSharePotential`;
  truncated subtraction is exact because `𝔰(S) ≤ 1`.
* All values are in `[0, ∞]`. The pricing output at a rule where `x` is `0` or `∞` is read as
  the library defines it (`m·x/γ_x` in `[0, ∞]`), which is the zero row there.

## Scope

* The identity is an identity in `[0, ∞]`: at a rule where the fixed point is `∞` it reads
  `∞ = ∞` and carries no information about the law.
* Nothing is said about which fixed points exist, nor about the vanishing of the harmonic part.
* Share scale at most one is needed (`PricedGrammars.Witness.CountableNeededHypothesesWitness`).

## Tags

countable skeleton, unpaid share, phantom, potential, expected charge, harmonic part, fixed point
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞}

/-- **Where a fixed point is `0` or `∞`, its expected charge and its harmonic part vanish.** Here
the shares are unnormalised: positive and finite at every production. -/
theorem expectedCharge_eq_zero_and_harmonicPart_eq_zero_of_fixedPt
    (hm : G.IsUnnormalizedShares m) {x : V → ℝ≥0∞} {R : V}
    (hfix : G.chargedPhiAtShares γ m x R = x R) (hR : x R = 0 ∨ x R = ⊤) :
    G.expectedCharge γ (G.pricingOutput γ m x) R = 0 ∧ G.harmonicPart γ m x R = 0 := by
  have hrow := pricingOutput_eq_zero_of_fixedPt hm hfix hR
  refine ⟨?_, ?_⟩
  · rw [expectedCharge_eq_tsum_rows_mul_prodCharge]
    simp [hrow]
  · rw [harmonicPart_apply]
    refine le_antisymm (iInf_le_of_le 1 ?_) bot_le
    rw [pow_one, NonnegKernel.smul_apply]
    simp [meanMatrix_apply, hrow]

/-- Where a fixed point is `∞`, the unpaid share is one: every production is a phantom. Here the
shares are unnormalised and their share scale at that rule is at most one. -/
theorem one_sub_shareScale_add_phantomShare_eq_one_of_fixedPt (hm : G.IsUnnormalizedShares m)
    {x : V → ℝ≥0∞} {R : V} (hms : G.shareScale m R ≤ 1)
    (hfix : G.chargedPhiAtShares γ m x R = x R) (hR : x R = ⊤) :
    (1 - G.shareScale m R) + G.phantomShare γ m x R = 1 := by
  classical
  have hph : G.phantomShare γ m x R = G.shareScale m R := by
    rw [phantomShare, shareScale_apply]
    exact tsum_congr fun p ↦ if_pos (prodCharge_eq_top_of_fixedPt hm hfix hR p)
  rw [hph, tsub_add_cancel_of_le hms]

/-- **The least fixed point is the expected charge plus the potential of the unpaid share plus the
harmonic part, at every rule, at every charge**: at unnormalised shares of share scale at most one
at every rule, with no charge floor, on a skeleton that need not be productive. -/
theorem chargedLfp_unpaidShare_split_of_shareScale_le_one
    (hm : G.IsUnnormalizedShares m) (hms : ∀ R, G.shareScale m R ≤ 1) (R : V) :
    G.chargedLfp γ m R =
      G.expectedCharge γ (G.pricingOutput γ m (G.chargedLfp γ m)) R +
        (G.meanMatrix (G.pricingOutput γ m (G.chargedLfp γ m))).potential
          (fun S ↦ ((1 - G.shareScale m S) + G.phantomShare γ m (G.chargedLfp γ m) S) *
            G.chargedLfp γ m S) R +
        G.harmonicPart γ m (G.chargedLfp γ m) R :=
  eq_expectedCharge_add_potential_unpaidShare_add_harmonicPart_of_fixedPt hm hms
    (chargedPhiAtShares_chargedLfp γ m) R

/-- **At a share profile the solved charge splits into the expected charge, the potential of the
phantoms and the harmonic part**, at every rule, at every charge: `x = y + Σ_k M^k(dft ⊙ x) + 𝔥`
with `x` the least fixed point, `y` and `M` the expected charge and the mean matrix of the pricing
output at `x`, `dft` the phantoms' share and `𝔥` the harmonic part, without a charge floor and on a
skeleton that need not be productive. -/
theorem chargedLfp_eq_expectedCharge_potential_harmonicPart_of_isShareProfile
    {sp : ∀ R, G.Production R → ℝ≥0∞} (hsp : G.IsShareProfile sp) (R : V) :
    G.chargedLfp γ sp R =
      G.expectedCharge γ (G.pricingOutput γ sp (G.chargedLfp γ sp)) R +
        (G.meanMatrix (G.pricingOutput γ sp (G.chargedLfp γ sp))).potential
          (fun S => G.phantomShare γ sp (G.chargedLfp γ sp) S * G.chargedLfp γ sp S) R +
        G.harmonicPart γ sp (G.chargedLfp γ sp) R := by
  have h := chargedLfp_unpaidShare_split_of_shareScale_le_one
    (γ := γ) hsp.1 (fun S ↦ (hsp.2 S).le) R
  simpa only [hsp.2, tsub_self, zero_add] using h

/-- **`x = y + 𝔥` exactly where the potential of the unpaid share vanishes**, at every fixed point
and every rule: at unnormalised shares of share scale at most one at every rule, at every charge.
Here `y` is the expected charge of the pricing output at the fixed point `x`, and `𝔥` the harmonic
part. Where `x` is `∞` neither side holds. -/
theorem eq_expectedCharge_add_harmonicPart_iff_of_fixedPt
    (hm : G.IsUnnormalizedShares m) (hms : ∀ R, G.shareScale m R ≤ 1) {x : V → ℝ≥0∞}
    (hfix : G.chargedPhiAtShares γ m x = x) (R : V) :
    x R = G.expectedCharge γ (G.pricingOutput γ m x) R + G.harmonicPart γ m x R ↔
      (G.meanMatrix (G.pricingOutput γ m x)).potential
        (fun S ↦ ((1 - G.shareScale m S) + G.phantomShare γ m x S) * x S) R = 0 := by
  have h := eq_expectedCharge_add_potential_unpaidShare_add_harmonicPart_of_fixedPt hm hms hfix R
  set y := G.expectedCharge γ (G.pricingOutput γ m x) R
  set c := (G.meanMatrix (G.pricingOutput γ m x)).potential
    (fun S ↦ ((1 - G.shareScale m S) + G.phantomShare γ m x S) * x S) R
  set d := G.harmonicPart γ m x R
  by_cases hxt : x R = ⊤
  · have hyd := expectedCharge_eq_zero_and_harmonicPart_eq_zero_of_fixedPt hm (congrFun hfix R)
      (Or.inr hxt)
    have hu := one_sub_shareScale_add_phantomShare_eq_one_of_fixedPt hm (hms R)
      (congrFun hfix R) hxt
    have hc : c = ⊤ := by
      have hpot := congrFun (NonnegKernel.potential_eq (G.meanMatrix (G.pricingOutput γ m x))
        (fun S ↦ ((1 - G.shareScale m S) + G.phantomShare γ m x S) * x S)) R
      rw [Pi.add_apply, hu, hxt, one_mul, top_add] at hpot
      exact hpot
    rw [hxt, show y = 0 from hyd.1, show d = 0 from hyd.2, hc]
    simp
  · constructor
    · intro he
      have hyd : y + d ≠ ⊤ := he ▸ hxt
      have : (y + d) + c = (y + d) + 0 :=
        calc (y + d) + c = y + c + d := by ring
          _ = y + d := h.symm.trans he
          _ = (y + d) + 0 := (add_zero _).symm
      exact (ENNReal.add_right_inj hyd).1 this
    · intro h0
      rw [h, h0, add_zero]

/-- **At a share profile `x = y + 𝔥` exactly where the potential of the phantoms vanishes**, at
every rule, at every charge, with `x` the least fixed point: without a charge floor and on a
skeleton that need not be productive. -/
theorem chargedLfp_eq_expectedCharge_add_harmonicPart_iff_of_isShareProfile
    {sp : ∀ R, G.Production R → ℝ≥0∞} (hsp : G.IsShareProfile sp) (R : V) :
    G.chargedLfp γ sp R =
        G.expectedCharge γ (G.pricingOutput γ sp (G.chargedLfp γ sp)) R +
          G.harmonicPart γ sp (G.chargedLfp γ sp) R ↔
      (G.meanMatrix (G.pricingOutput γ sp (G.chargedLfp γ sp))).potential
          (fun S ↦ G.phantomShare γ sp (G.chargedLfp γ sp) S * G.chargedLfp γ sp S) R =
        0 := by
  have h := eq_expectedCharge_add_harmonicPart_iff_of_fixedPt (γ := γ) hsp.1
    (fun S ↦ (hsp.2 S).le) (chargedPhiAtShares_chargedLfp γ sp) R
  simpa only [hsp.2, tsub_self, zero_add] using h

end CountableSkeleton

end PricedGrammars
