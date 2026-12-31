/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Merge
import PricedGrammars.Countable.FixedPointExactFiniteRules
import PricedGrammars.Countable.LeastFixedPoint

/-!
# A merge onto finitely many rules needs no charge floor

A merge of a countable skeleton onto a finite one pulls exactness back at every positive charge. The
merged grammar has finitely many rules, so a positive charge on it makes the profile exact there
whatever the infimum of the charges, and exactness passes to the skeleton along the merge. In the
same way a productive skeleton with a merge onto finitely many rules has a bounded solved charge at
every pulled-back share profile, with no condition on the charge.

## Main results

* `CountableSkeleton.IsBisimulationMerge.isExactProfile_of_isPositiveCharge` — the pulled-back
  shares are exact at every pulled-back positive charge.
* `CountableSkeleton.IsBisimulationMerge.tendsto_meanMatrix_pow_smul_of_isPositiveCharge` — the
  powers of the mean matrix of the priced law take the solved charge to zero.
* `CountableSkeleton.IsBisimulationMerge.mem_boundedChargeProfiles_of_productive` — on a productive
  skeleton every pulled-back share profile has a bounded solved charge.

## Modeling decisions

* The merge is `CountableSkeleton.IsBisimulationMerge`; the charge and the shares of the skeleton
  are the pull-backs of those of the merged grammar along the production maps.
* The first two statements ask positive finite shares and a share scale at most one; the third asks
  a share profile.

## Scope

* The merged grammar has finitely many rules; a rule may have infinitely many productions.
* No bound on the solved charge that is uniform over the shares is claimed.

## Tags

merge, counting bisimulation, exact profile, solved charge, positive charge
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

open Filter Topology

namespace PricedGrammars

namespace CountableSkeleton

section Merge

variable {V W : Type*} {G : CountableSkeleton V} {G' : CountableSkeleton W} {s : V} {π : V → W}
  {f : ∀ R, G.Production R → G'.Production (π R)}

namespace IsBisimulationMerge

/-- **A merge onto finitely many rules pulls exactness back at every positive charge**: shares and a
charge pulled back from the merged grammar, the shares positive and finite with share scale at most
one, form an exact profile. No positive lower bound of the charge is assumed. -/
theorem isExactProfile_of_isPositiveCharge [Finite W] (h : G.IsBisimulationMerge G' s π f)
    {γ : ∀ R, G.Production R → ℝ≥0} {γ' : ∀ a, G'.Production a → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {m' : ∀ a, G'.Production a → ℝ≥0∞}
    (hγ : ∀ R p, γ R p = γ' (π R) (f R p)) (hm : ∀ R p, m R p = m' (π R) (f R p))
    (hsp : G.IsUnnormalizedShares m) (hms : ∀ R, G.shareScale m R ≤ 1)
    (hγ' : G'.IsPositiveCharge γ') : G.IsExactProfile γ m := by
  refine ((h.isPricingLumpingOf hγ hm).isExactProfile_iff h.surjective).2
    (isExactProfile_of_finite_of_isPositiveCharge hγ' (fun a p' => ?_) fun a => ?_)
  · obtain ⟨R, rfl⟩ := h.surjective a
    obtain ⟨p, rfl⟩ := (h.bijective R).2 p'
    exact hm R p ▸ hsp R p
  · obtain ⟨R, rfl⟩ := h.surjective a
    refine le_of_eq_of_le ?_ (hms R)
    rw [shareScale_apply, shareScale_apply, ← (Equiv.ofBijective (f R) (h.bijective R)).tsum_eq]
    exact tsum_congr fun p => (hm R p).symm

/-- **The harmonic part vanishes along the powers**: for a merge onto finitely many rules, at the
pull-back of a positive charge, `M^n • Γ̄` tends to zero at every rule, `M` the mean matrix of the
pricing output at the least fixed point `Γ̄`. Here the shares are positive and finite, with share
scale at most one, and pulled back from the merged grammar too. -/
theorem tendsto_meanMatrix_pow_smul_of_isPositiveCharge [Finite W]
    (h : G.IsBisimulationMerge G' s π f)
    {γ : ∀ R, G.Production R → ℝ≥0} {γ' : ∀ a, G'.Production a → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {m' : ∀ a, G'.Production a → ℝ≥0∞}
    (hγ : ∀ R p, γ R p = γ' (π R) (f R p)) (hm : ∀ R p, m R p = m' (π R) (f R p))
    (hsp : G.IsUnnormalizedShares m) (hms : ∀ R, G.shareScale m R ≤ 1)
    (hγ' : G'.IsPositiveCharge γ') (R : V) :
    Tendsto (fun n => ((G.meanMatrix (G.pricingOutput γ m (G.chargedLfp γ m)) ^ n) •
      G.chargedLfp γ m) R) atTop (𝓝 0) := by
  have h0 := congrFun ((isExactProfile_iff _ _).1
    (h.isExactProfile_of_isPositiveCharge hγ hm hsp hms hγ')) R
  rw [harmonicPart_apply, Pi.zero_apply] at h0
  rw [← h0]
  have hexc : NonnegKernel.IsExcessive (G.meanMatrix (G.pricingOutput γ m (G.chargedLfp γ m)))
      (G.chargedLfp γ m) := fun S =>
    (le_self_add.trans (meanMatrix_smul_add_chargePerNode_le γ m _ S)).trans
      (mul_le_of_le_one_right zero_le (hms S))
  exact tendsto_atTop_iInf fun a b hab => hexc.antitone_pow_smul hab R

/-- **A productive skeleton with a merge onto finitely many rules has a bounded solved charge** at
every pulled-back share profile and every pulled-back charge, zero charges included: the least fixed
point takes finitely many values, all finite. -/
theorem mem_boundedChargeProfiles_of_productive [Finite W] (h : G.IsBisimulationMerge G' s π f)
    {γ : ∀ R, G.Production R → ℝ≥0} {γ' : ∀ a, G'.Production a → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {m' : ∀ a, G'.Production a → ℝ≥0∞}
    (hγ : ∀ R p, γ R p = γ' (π R) (f R p)) (hm : ∀ R p, m R p = m' (π R) (f R p))
    (hG : G.Productive) (hsp : G.IsShareProfile m) : m ∈ G.boundedChargeProfiles γ := by
  obtain ⟨x', hx'⟩ := (h.isPricingLumpingOf hγ hm).isPricingLumpable.exists_chargedLfp_eq_comp
  have : Fintype W := Fintype.ofFinite W
  refine mem_boundedChargeProfiles_iff.mpr ⟨hsp, ∑ b, (x' b).toNNReal, fun R => ?_⟩
  have hR := chargedLfp_ne_top_of_isProductive γ hsp.1 (hG R)
  rw [hx', Function.comp_apply] at hR ⊢
  rw [← ENNReal.coe_toNNReal hR, ENNReal.coe_le_coe]
  exact Finset.single_le_sum (f := fun b => (x' b).toNNReal) (fun _ _ => by positivity)
    (Finset.mem_univ _)

end IsBisimulationMerge

end Merge

end CountableSkeleton

end PricedGrammars
