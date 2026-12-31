/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.PhantomShare
import PricedGrammars.Classical.NonnegKernel.FirstEntranceDecomposition
import PricedGrammars.Classical.NonnegKernel.GreenSupport
import PricedGrammars.Countable.FixedPointExactFiniteRules
import PricedGrammars.Countable.LeastFixedPoint
import PricedGrammars.Countable.Merge
import PricedGrammars.Countable.ProductiveRestrictionDerivations

/-!
# The solved charge: expected charge, potential of the unpaid share, and harmonic part

At a fixed point `x` of the charged operator at unnormalised shares of share scale at most one, the
share left unpaid at a rule is the deficit of its share scale together with the shares of its
phantoms (the productions that reference a rule where `x` is `∞`). At every rule, `x` is the
expected charge of its pricing output, plus the potential under the pricing output's mean matrix of
the unpaid share times `x`, plus the harmonic part. The least fixed point satisfies this at every
rule under a charge floor, on a skeleton that need not be productive. On finitely many rules with
finitely many productions at a positive charge the harmonic part vanishes, and the least fixed point
exceeds the expected charge at a productive rule exactly when a rule with unpaid share is reached
from it under the pricing output.

## Main results

* `CountableSkeleton.eq_expectedCharge_add_potential_unpaidShare_add_harmonicPart_of_fixedPt` —
  at every fixed point, at unnormalised shares of share scale at most one, at every rule; any
  charge, no productive skeleton.
* `CountableSkeleton.prodCharge_eq_top_of_fixedPt`,
  `CountableSkeleton.pricingOutput_eq_zero_of_fixedPt` — where a fixed point is `∞` every
  production of the rule is a phantom; where it is `0` or `∞` the pricing output's row vanishes.
* `CountableSkeleton.chargedLfp_eq_expectedCharge_add_potential_unpaidShare_add_harmonicPart` —
  the least fixed point, at every rule, under a charge floor.
* `CountableSkeleton.chargedLfp_eq_expectedCharge_add_potential_unpaidShare_of_finite` — on
  finitely many rules with finitely many productions at a positive charge: no harmonic part.
* `CountableSkeleton.chargedLfp_eq_expectedCharge_add_potential_of_finite` — the same on a
  productive skeleton, where no production is a phantom: the unpaid share is `1 − 𝔰(R)`.
* `CountableSkeleton.chargedLfp_eq_expectedCharge_add_potential_phantomShare_of_finite` —
  the same at a share profile, where the unpaid share is the phantoms' share.
* `CountableSkeleton.expectedCharge_lt_chargedLfp_iff_of_finite` — on finitely many rules with
  finitely many productions at a positive charge, at a productive rule the expected charge is
  strictly below the least fixed point exactly when some rule reached from it along nonzero
  entries of the mean matrix has share scale below one or a phantom.

## Modeling decisions

* The unpaid share at `S` is `(1 − 𝔰(S)) + dft_x(S)`, with `𝔰` the share scale
  (`CountableSkeleton.shareScale`) and `dft_x` the phantoms' share
  (`CountableSkeleton.phantomShare`); truncated subtraction in `[0, ∞]` is exact because
  `𝔰(S) ≤ 1`.
* "Reached" is the reflexive-transitive closure of `M(R, S) ≠ 0` for the mean matrix `M` of the
  pricing output at the least fixed point; it never leaves the rules where the least fixed point is
  finite.
* All values are in `[0, ∞]`; at a rule that is not productive both sides of the identities are
  `∞`.

## Scope

* The identity at a fixed point holds at every rule; where the fixed point is `∞` both sides are
  `∞`, and it says nothing about the law.
* The vanishing of the harmonic part is used only on finitely many rules; on countable skeletons a
  harmonic part may stand beside the potential.

## Tags

countable skeleton, unpaid share, phantom, potential, expected charge, harmonic part
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞}

/-- At a rule where a fixed point of the charged operator is `∞`, every production of the rule has
production charge `∞`: it is a phantom. Here the shares are unnormalised: positive and finite at
every production. -/
theorem prodCharge_eq_top_of_fixedPt (hm : G.IsUnnormalizedShares m) {x : V → ℝ≥0∞} {R : V}
    (hfix : G.chargedPhiAtShares γ m x R = x R) (hR : x R = ⊤) (p : G.Production R) :
    G.prodCharge γ x p = ⊤ := by
  rw [chargedPhiAtShares_apply, hR, ENNReal.inv_eq_top, ENNReal.tsum_eq_zero] at hfix
  have h := hfix p
  rw [ENNReal.div_eq_zero_iff] at h
  exact h.resolve_left (hm R p).1.ne'

/-- **The pricing output's row vanishes where a fixed point is `0` or `∞`.** Here the shares are
unnormalised: positive and finite at every production. -/
theorem pricingOutput_eq_zero_of_fixedPt (hm : G.IsUnnormalizedShares m) {x : V → ℝ≥0∞} {R : V}
    (hfix : G.chargedPhiAtShares γ m x R = x R) (hR : x R = 0 ∨ x R = ⊤) (p : G.Production R) :
    G.pricingOutput γ m x R p = 0 := by
  rw [pricingOutput_apply]
  rcases hR with h0 | htop
  · rw [h0, mul_zero, ENNReal.zero_div]
  · rw [prodCharge_eq_top_of_fixedPt hm hfix htop, ENNReal.div_top]

/-- **Every fixed point is the expected charge plus the potential of the unpaid share plus the
harmonic part**, at every rule: at unnormalised shares of share scale at most one at every rule,
at every charge, with no positivity or finiteness of the fixed point and on a skeleton that need
not be productive. -/
theorem eq_expectedCharge_add_potential_unpaidShare_add_harmonicPart_of_fixedPt
    (hm : G.IsUnnormalizedShares m) (hms : ∀ R, G.shareScale m R ≤ 1) {x : V → ℝ≥0∞}
    (hfix : G.chargedPhiAtShares γ m x = x) (R : V) :
    x R = G.expectedCharge γ (G.pricingOutput γ m x) R +
      (G.meanMatrix (G.pricingOutput γ m x)).potential
        (fun S ↦ ((1 - G.shareScale m S) + G.phantomShare γ m x S) * x S) R +
      G.harmonicPart γ m x R := by
  classical
  set K := G.meanMatrix (G.pricingOutput γ m x)
  set d := G.chargePerNode γ (G.pricingOutput γ m x)
  set u : V → ℝ≥0∞ := fun S ↦ ((1 - G.shareScale m S) + G.phantomShare γ m x S) * x S
  have hx : x = (d + u) + K • x := by
    funext S
    simp only [Pi.add_apply]
    rcases eq_or_ne (x S) 0 with h0 | hpos
    · have hrow := pricingOutput_eq_zero_of_fixedPt hm (congrFun hfix S) (Or.inl h0)
      have hd : d S = 0 := by simp [d, chargePerNode_apply, hrow]
      have hK : (K • x) S = 0 := by simp [K, NonnegKernel.smul_apply, meanMatrix_apply, hrow]
      simp [u, h0, hd, hK]
    · have h := chargePerNode_add_meanMatrix_smul_add_phantomShare (γ := γ) hm
        (congrFun hfix S) (pos_iff_ne_zero.2 hpos)
      calc x S = G.shareScale m S * x S + (1 - G.shareScale m S) * x S := by
            rw [← add_mul, add_tsub_cancel_of_le (hms S), one_mul]
        _ = d S + (K • x) S + G.phantomShare γ m x S * x S +
              (1 - G.shareScale m S) * x S := by rw [h]
        _ = d S + u S + (K • x) S := by simp only [u, add_mul]; ring
  have hdec := congrFun (NonnegKernel.potential_add_harmonicPart hx) R
  rw [Pi.add_apply, NonnegKernel.potential_add, Pi.add_apply] at hdec
  rw [expectedCharge, harmonicPart]
  exact hdec.symm

/-- **The least fixed point is the expected charge plus the potential of the unpaid share plus the
harmonic part, at every rule**: under a charge floor at unnormalised shares of share scale at most
one at every rule, on a skeleton that need not be productive. At a rule that is not productive both
sides are `∞`. -/
theorem chargedLfp_eq_expectedCharge_add_potential_unpaidShare_add_harmonicPart
    (hm : G.IsUnnormalizedShares m) (hfl : G.HasChargeFloor γ)
    (hms : ∀ R, G.shareScale m R ≤ 1) (R : V) :
    G.chargedLfp γ m R =
      G.expectedCharge γ (G.pricingOutput γ m (G.chargedLfp γ m)) R +
        (G.meanMatrix (G.pricingOutput γ m (G.chargedLfp γ m))).potential
          (fun S ↦ ((1 - G.shareScale m S) + G.phantomShare γ m (G.chargedLfp γ m) S) *
            G.chargedLfp γ m S) R +
        G.harmonicPart γ m (G.chargedLfp γ m) R := by
  by_cases hR : G.IsProductive R
  · exact eq_expectedCharge_add_potential_unpaidShare_add_harmonicPart_of_fixedPt hm hms
      (chargedPhiAtShares_chargedLfp γ m) R
  · have htop := potential_phantomShare_eq_top_of_not_isProductive hm hfl hms hR
    have hle : (G.meanMatrix (G.pricingOutput γ m (G.chargedLfp γ m))).potential
        (fun S ↦ G.phantomShare γ m (G.chargedLfp γ m) S * G.chargedLfp γ m S) R ≤
        (G.meanMatrix (G.pricingOutput γ m (G.chargedLfp γ m))).potential
          (fun S ↦ ((1 - G.shareScale m S) + G.phantomShare γ m (G.chargedLfp γ m) S) *
            G.chargedLfp γ m S) R :=
      NonnegKernel.potential_mono _ (fun S ↦ mul_le_mul_left le_add_self _) R
    have htop' := top_le_iff.1 (htop.symm.le.trans hle)
    rw [(chargedLfp_eq_top_iff_not_isProductive hm hfl hms).2 hR, htop']
    simp

/-- **On finitely many rules the least fixed point is the expected charge plus the potential of the
unpaid share, at every rule**: with finitely many productions at every rule, at a positive charge
and unnormalised shares of share scale at most one at every rule, on a skeleton that need not be
productive; the harmonic part vanishes. -/
theorem chargedLfp_eq_expectedCharge_add_potential_unpaidShare_of_finite [Finite V]
    (hrow : G.HasFiniteProductions) (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hms : ∀ R, G.shareScale m R ≤ 1) (R : V) :
    G.chargedLfp γ m R =
      G.expectedCharge γ (G.pricingOutput γ m (G.chargedLfp γ m)) R +
        (G.meanMatrix (G.pricingOutput γ m (G.chargedLfp γ m))).potential
          (fun S ↦ ((1 - G.shareScale m S) + G.phantomShare γ m (G.chargedLfp γ m) S) *
            G.chargedLfp γ m S) R := by
  have hrf := hasPositiveRuleFloor_of_hasFiniteProductions hrow hγ fun R p ↦ (hm R p).2
  have hex : G.harmonicPart γ m (G.chargedLfp γ m) = 0 :=
    CountableSkeleton.isExactProfile_of_finite_of_isPositiveCharge hγ hm hms
  have h := chargedLfp_eq_expectedCharge_add_potential_unpaidShare_add_harmonicPart hm
    (IsPositiveCharge.hasChargeFloor_of_finite hrow hγ) hms R
  rw [hex, Pi.zero_apply, add_zero] at h
  exact h

/-- **On a finite productive skeleton the least fixed point is the expected charge plus the
potential of `(1 − 𝔰)·Γ̄`**: with finitely many productions at every rule, at a positive charge and
unnormalised shares of share scale at most one at every rule; no harmonic part, no phantom. -/
theorem chargedLfp_eq_expectedCharge_add_potential_of_finite [Finite V]
    (hrow : G.HasFiniteProductions) (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hms : ∀ R, G.shareScale m R ≤ 1) (hG : G.Productive) (R : V) :
    G.chargedLfp γ m R =
      G.expectedCharge γ (G.pricingOutput γ m (G.chargedLfp γ m)) R +
        (G.meanMatrix (G.pricingOutput γ m (G.chargedLfp γ m))).potential
          (fun S ↦ (1 - G.shareScale m S) * G.chargedLfp γ m S) R := by
  have h := chargedLfp_eq_expectedCharge_add_potential_unpaidShare_of_finite hrow hγ hm hms R
  simp only [phantomShare_chargedLfp hG hm, add_zero] at h
  exact h

/-- **On finitely many rules at a share profile the least fixed point is the expected charge plus
the potential of the phantoms' share**, at every rule: with finitely many productions at every
rule, at a positive charge, on a skeleton that need not be productive; no harmonic part. -/
theorem chargedLfp_eq_expectedCharge_add_potential_phantomShare_of_finite [Finite V]
    (hrow : G.HasFiniteProductions) (hγ : G.IsPositiveCharge γ) (hsp : G.IsShareProfile m)
    (R : V) :
    G.chargedLfp γ m R =
      G.expectedCharge γ (G.pricingOutput γ m (G.chargedLfp γ m)) R +
        (G.meanMatrix (G.pricingOutput γ m (G.chargedLfp γ m))).potential
          (fun S ↦ G.phantomShare γ m (G.chargedLfp γ m) S * G.chargedLfp γ m S) R := by
  have h := chargedLfp_eq_expectedCharge_add_potential_unpaidShare_of_finite hrow hγ hsp.1
    (fun R ↦ (hsp.2 R).le) R
  simp only [hsp.2, tsub_self, zero_add] at h
  exact h

/-- **The least fixed point exceeds the expected charge exactly where unpaid share is reached**: on
finitely many rules with finitely many productions at a positive charge and unnormalised shares of
share scale at most one at every rule, at a productive rule `R`, the expected charge of the pricing
output is strictly below the least fixed point if and only if some rule `S` reached from `R` along
nonzero entries of the mean matrix has share scale below one or a production of positive share
that is a phantom. -/
theorem expectedCharge_lt_chargedLfp_iff_of_finite [Finite V] (hrow : G.HasFiniteProductions)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hms : ∀ R, G.shareScale m R ≤ 1) {R : V} (hR : G.IsProductive R) :
    G.expectedCharge γ (G.pricingOutput γ m (G.chargedLfp γ m)) R < G.chargedLfp γ m R ↔
      ∃ S, Relation.ReflTransGen
          (fun a b ↦ G.meanMatrix (G.pricingOutput γ m (G.chargedLfp γ m)) a b ≠ 0) R S ∧
        (G.shareScale m S < 1 ∨ G.phantomShare γ m (G.chargedLfp γ m) S ≠ 0) := by
  have hrf := hasPositiveRuleFloor_of_hasFiniteProductions hrow hγ fun R p ↦ (hm R p).2
  have hxR : G.chargedLfp γ m R ≠ ⊤ := chargedLfp_ne_top_of_isProductive γ hm hR
  have h := chargedLfp_eq_expectedCharge_add_potential_unpaidShare_of_finite hrow hγ hm hms R
  have hE : G.expectedCharge γ (G.pricingOutput γ m (G.chargedLfp γ m)) R ≠ ⊤ :=
    ne_top_of_le_ne_top hxR (le_self_add.trans_eq h.symm)
  have hlt : G.expectedCharge γ (G.pricingOutput γ m (G.chargedLfp γ m)) R <
      G.chargedLfp γ m R ↔
      (G.meanMatrix (G.pricingOutput γ m (G.chargedLfp γ m))).potential
        (fun S ↦ ((1 - G.shareScale m S) + G.phantomShare γ m (G.chargedLfp γ m) S) *
          G.chargedLfp γ m S) R ≠ 0 := by
    constructor
    · intro hl h0
      rw [h, h0, add_zero] at hl
      exact lt_irrefl _ hl
    · intro h0
      rw [h]
      exact ENNReal.lt_add_right hE h0
  rw [hlt, ← NonnegKernel.green_smul, NonnegKernel.smul_apply, Ne, ENNReal.tsum_eq_zero]
  push Not
  refine exists_congr fun S ↦ ?_
  rw [mul_ne_zero_iff, NonnegKernel.green_apply_ne_zero_iff]
  refine and_congr_right fun _ ↦ ?_
  simp only [mul_ne_zero_iff, ne_eq, add_eq_zero, tsub_eq_zero_iff_le, not_and_or, not_le]
  exact and_iff_left (chargedLfp_pos hrf S).ne'

end CountableSkeleton

end PricedGrammars
