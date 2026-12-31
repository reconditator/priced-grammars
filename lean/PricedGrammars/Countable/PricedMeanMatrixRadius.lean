/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.MatrixPassage
public import PricedGrammars.Countable.HarmonicPart
import PricedGrammars.Classical.NonnegMatrix.AffineSupersolutionCertificate
import PricedGrammars.Countable.CertifiedShareSets
import PricedGrammars.Countable.FixedPointExactFiniteRules
import PricedGrammars.Countable.PhantomShare
import PricedGrammars.Countable.SolvedChargeTargets

/-!
# The priced mean matrix on finitely many rules, productive or not

On finitely many rules, at a positive charge and unnormalised shares of scale at most one that meet
the positive rule floor, the mean matrix of the pricing output at the least fixed point has spectral
radius below one. No rule is asked to finish: at a rule of infinite least fixed point the output row
is zero, and at the other rules the least fixed point certifies the bound. So a mixture and a
rule-by-rule assembly of share profiles at a per-rule charge floor are exact with spectral radius
below one on every skeleton with finitely many rules.

## Main results

* `CountableSkeleton.realRadius_meanMatrix_pricingOutput_chargedLfp_lt_one`: the bound.
* `CountableSkeleton.mixture_isExactProfile_and_realRadius_lt_one`: a mixture of two share
  profiles is an exact profile with the bound.
* `CountableSkeleton.rowAssembly_isExactProfile_and_realRadius_lt_one`: the same for the profile
  that takes each rule's row from a family of share profiles.

## Modeling decisions

* The spectral radius is that of the real matrix of the mean matrix (`toMatrix`, `realRadius`).
* The pricing output is read at the least fixed point, which may be infinite at some rules; the
  output need not be a law there.

## Scope

Finitely many rules, countably many productions at a rule. That the output is a law, and that the
least fixed point is the one solved charge, is for productive skeletons
(`CountableSkeleton.mixture_safe_pricing_of_hasPerRuleChargeFloor`).

## Tags

mean matrix, spectral radius, pricing output, least fixed point, share profile, mixture, assembly
-/

@[expose] public section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

/-- **The spectral radius of the priced mean matrix is below one on finitely many rules**, whether
or not every rule can finish: at a positive charge and unnormalised shares of scale at most one that
meet the positive rule floor (RF), the mean matrix of the pricing output at the least fixed point
has spectral radius below one. At a rule of infinite least fixed point the output row is zero, and
at the other rules the least fixed point is at least the charge per node plus its mean over the
references. -/
theorem realRadius_meanMatrix_pricingOutput_chargedLfp_lt_one {V : Type*} [Fintype V]
    [DecidableEq V] {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞}
    (hγ : G.IsPositiveCharge γ) (hfl : G.HasPositiveRuleFloor γ m)
    (hm : G.IsUnnormalizedShares m) (hms : ∀ R, G.shareScale m R ≤ 1) :
    (G.meanMatrix (G.pricingOutput γ m (G.chargedLfp γ m))).toMatrix.realRadius < 1 := by
  set x := G.chargedLfp γ m with hxdef
  have hfix : G.chargedPhiAtShares γ m x = x := OrderHom.map_lfp _
  have hpos : ∀ R, 0 < x R := chargedLfp_pos hfl
  set P := G.pricingOutput γ m x with hP
  set M := G.meanMatrix P with hM
  have hrow : ∀ R, x R = ⊤ → ∀ p, P R p = 0 := fun R hR p => by
    have h := congrFun hfix R
    rw [hR] at h
    have h0 : ∑' p, m R p / G.prodCharge γ x p = 0 := ENNReal.inv_eq_top.1 h
    have h1 := ENNReal.tsum_eq_zero.1 h0 p
    have h2 : G.prodCharge γ x p = ⊤ :=
      (ENNReal.div_eq_zero_iff.1 h1).resolve_left (hm R p).1.ne'
    rw [hP, pricingOutput, h2, ENNReal.div_top]
  have hbal : ∀ R, G.chargePerNode γ P R + (M • x) R ≤ x R := fun R => by
    have h := chargePerNode_add_meanMatrix_smul_add_phantomShare hm (congrFun hfix R) (hpos R)
    refine (le_add_right le_rfl).trans (h.le.trans ?_)
    exact (mul_le_mul_left (hms R) _).trans_eq (one_mul _)
  have hMx : ∀ R S, M R S * x S ≤ (M • x) R := fun R S => by
    rw [NonnegKernel.smul_apply]
    exact ENNReal.le_tsum S
  have hMtop : ∀ R S, x S = ⊤ → M R S = 0 := fun R S hS => by
    by_contra hne
    rcases eq_or_ne (x R) ⊤ with hR | hR
    · exact hne (by simp [hM, meanMatrix_apply, hrow R hR])
    · refine hR (top_le_iff.1 ?_)
      have h := (hMx R S).trans ((le_add_left le_rfl).trans (hbal R))
      rwa [hS, ENNReal.mul_top hne] at h
  have hMne : ∀ R S, M R S ≠ ⊤ := fun R S htop => by
    rcases eq_or_ne (x R) ⊤ with hR | hR
    · rw [hM, meanMatrix_apply] at htop
      simp [hrow R hR] at htop
    · refine hR (top_le_iff.1 ?_)
      have h := (hMx R S).trans ((le_add_left le_rfl).trans (hbal R))
      rwa [htop, ENNReal.top_mul (hpos S).ne'] at h
  have hd : ∀ R, x R ≠ ⊤ → 0 < G.chargePerNode γ P R := fun R hR => by
    rw [pos_iff_ne_zero, chargePerNode_apply]
    intro h0
    have h1 : ∀ p, m R p / G.prodCharge γ x p = 0 := fun p => by
      have h2 := (mul_eq_zero.1 (ENNReal.tsum_eq_zero.1 h0 p)).resolve_right
        (ENNReal.coe_ne_zero.2 (hγ R p).ne')
      rw [hP, pricingOutput, ENNReal.div_eq_zero_iff] at h2
      rcases h2 with h2 | h2
      · exact absurd h2 (mul_ne_zero (hm R p).1.ne' (hpos R).ne')
      · rw [h2, ENNReal.div_top]
    refine hR ?_
    rw [← congrFun hfix R]
    change (∑' p, m R p / G.prodCharge γ x p)⁻¹ = ⊤
    simp [h1]
  classical
  let d : V → ℝ := fun R => if x R = ⊤ then 1 else (G.chargePerNode γ P R).toReal
  let z : V → ℝ := fun R => if x R = ⊤ then 1 else (x R).toReal
  have hdpos : ∀ R, 0 < d R := fun R => by
    by_cases hR : x R = ⊤
    · simp [d, hR]
    · simp only [d, hR, if_false]
      exact ENNReal.toReal_pos (hd R hR).ne'
        (ne_top_of_le_ne_top hR ((le_add_right le_rfl).trans (hbal R)))
  have hz : ∀ R, 0 ≤ z R := fun R => by
    simp only [z]
    split_ifs
    · exact zero_le_one
    · exact ENNReal.toReal_nonneg
  rcases isEmpty_or_nonempty V with hV | hV
  · exact Matrix.realRadius_lt_one_of_affine_le (d := d) (z := z) (c := 1)
      (fun i => hV.elim i) one_pos (fun i => hV.elim i) hz (fun i => hV.elim i)
  obtain ⟨R₀, hR₀⟩ := Finite.exists_min d
  refine Matrix.realRadius_lt_one_of_affine_le (d := d) (z := z)
    (fun _ _ => ENNReal.toReal_nonneg) (hdpos R₀) hR₀ hz fun R => ?_
  change d R + ∑ S, (M R S).toReal * z S ≤ z R
  by_cases hR : x R = ⊤
  · have h0 : ∀ S, M R S = 0 := fun S => by simp [hM, meanMatrix_apply, hrow R hR]
    simp [d, z, hR, h0]
  · have hterm : ∀ S, (M R S).toReal * z S = (M R S * x S).toReal := fun S => by
      by_cases hS : x S = ⊤
      · simp [hMtop R S hS]
      · simp [z, hS, ENNReal.toReal_mul]
    have hfin : ∀ S, M R S * x S ≠ ⊤ := fun S =>
      ne_top_of_le_ne_top hR ((hMx R S).trans ((le_add_left le_rfl).trans (hbal R)))
    have hsum : ∑ S, (M R S).toReal * z S = ((M • x) R).toReal := by
      rw [NonnegKernel.smul_apply, tsum_fintype, ENNReal.toReal_sum fun S _ => hfin S]
      exact Finset.sum_congr rfl fun S _ => hterm S
    rw [hsum]
    simp only [d, z, hR, if_false]
    rw [← ENNReal.toReal_add
      (ne_top_of_le_ne_top hR ((le_add_right le_rfl).trans (hbal R)))
      (ne_top_of_le_ne_top hR ((le_add_left le_rfl).trans (hbal R)))]
    exact ENNReal.toReal_mono hR (hbal R)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : CountableSkeleton V}
  {γ : ∀ R, G.Production R → ℝ≥0}

/-- **A mixture of two share profiles is exact with spectral radius below one**, on finitely many
rules at a per-rule charge floor, whether or not every rule can finish. Here the spectral radius is
that of the mean matrix of the pricing output at the least fixed point. -/
theorem mixture_isExactProfile_and_realRadius_lt_one (hfl : G.HasPerRuleChargeFloor γ)
    {sp' sp₀ : ∀ R, G.Production R → ℝ≥0∞} (hsp' : G.IsShareProfile sp')
    (hsp₀ : G.IsShareProfile sp₀) {lam : ℝ≥0∞} (hlam : lam ≤ 1) :
    G.IsExactProfile γ ((1 - lam) • sp' + lam • sp₀) ∧
      (G.meanMatrix (G.pricingOutput γ ((1 - lam) • sp' + lam • sp₀)
        (G.chargedLfp γ ((1 - lam) • sp' + lam • sp₀)))).toMatrix.realRadius < 1 := by
  have hm := isShareProfile_mixture hsp' hsp₀ hlam
  exact ⟨isExactProfile_of_finite_of_isPositiveCharge hfl.isPositiveCharge hm.1
      (fun R => (hm.2 R).le),
    realRadius_meanMatrix_pricingOutput_chargedLfp_lt_one hfl.isPositiveCharge
      (hfl.hasPositiveRuleFloor_of_isShareProfile hm) hm.1 (fun R => (hm.2 R).le)⟩

/-- **A rule-by-rule assembly of share profiles is exact with spectral radius below one**, on
finitely many rules at a per-rule charge floor, whether or not every rule can finish. Here the
spectral radius is that of the mean matrix of the pricing output at the least fixed point. -/
theorem rowAssembly_isExactProfile_and_realRadius_lt_one (hfl : G.HasPerRuleChargeFloor γ)
    {ι : Type*} {sps : ι → ∀ R, G.Production R → ℝ≥0∞} (hsps : ∀ i, G.IsShareProfile (sps i))
    (a : V → ι) :
    G.IsExactProfile γ (fun R p => sps (a R) R p) ∧
      (G.meanMatrix (G.pricingOutput γ (fun R p => sps (a R) R p)
        (G.chargedLfp γ (fun R p => sps (a R) R p)))).toMatrix.realRadius < 1 := by
  have hm := isShareProfile_rowAssembly a hsps
  exact ⟨isExactProfile_of_finite_of_isPositiveCharge hfl.isPositiveCharge hm.1
      (fun R => (hm.2 R).le),
    realRadius_meanMatrix_pricingOutput_chargedLfp_lt_one hfl.isPositiveCharge
      (hfl.hasPositiveRuleFloor_of_isShareProfile hm) hm.1 (fun R => (hm.2 R).le)⟩

end CountableSkeleton

end PricedGrammars
