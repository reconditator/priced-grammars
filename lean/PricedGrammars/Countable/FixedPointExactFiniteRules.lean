/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.HarmonicPart
import PricedGrammars.Classical.NonnegKernel.GeometricDecay
import PricedGrammars.Countable.Finishing

/-!
# On finitely many rules at share scale at most one, every fixed point of the operator is exact

On finitely many rules, at a positive charge and unnormalised shares of share scale at most one at
every rule, every fixed point `x ∈ [0, ∞]^V` of the charged operator has harmonic part zero: no
productive skeleton, no rule floor and no finiteness of `x` is asked. At a rule where `x` is `∞`
every production's charge at `x` is `∞`, and where `x` is `0` the pricing output is `0`: in both
cases the row of the mean matrix `M_x` is zero. At a rule where `x` is finite and positive the
pricing output is a law with positive charge per node `d_x(R)`, and
`(M_x x)(R) + d_x(R) ≤ ms(R)·x(R) ≤ x(R)`. With finitely many rules this is a contraction
`M_x x ≤ c·x` with `c < 1` read where `x` is finite, so `M_x^n x → 0`.

## Main results

* `CountableSkeleton.meanMatrix_smul_add_chargePerNode_le` — on every countable skeleton, at every
  charge, shares and vector, `(M_x x)(R) + d_x(R) ≤ x(R)·ms(R)`.
* `CountableSkeleton.meanMatrix_pricingOutput_smul_eq_zero_of_fixed_of_eq_top` and
  `CountableSkeleton.meanMatrix_pricingOutput_smul_eq_zero_of_eq_zero` — the row of `M_x` is zero
  at a rule where `x` is `0`, and at a rule where `x` is `∞` and fixed.
* `CountableSkeleton.isExactAt_of_finite_of_chargedPhiAtShares_eq` — finitely many rules, a
  positive charge, unnormalised shares of share scale at most one: every fixed point is exact.
* `CountableSkeleton.isExactProfile_of_finite_of_isPositiveCharge` — so all such shares are an
  exact profile, with no rule floor.

## Modeling decisions

* The exactness of a profile reads only that the least fixed point is a fixed point, so it asks no
  rule floor (RF).

## Scope

* Finitely many rules are used for the contraction constant (a finite maximum); with infinitely
  many rules nothing is stated here.
* A fixed point with value `0` at a rule (possible without (RF)) is covered; the statement says
  nothing about which fixed points exist.

## Tags

countable skeleton, finitely many rules, fixed point, harmonic part, exact profile
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **One step of the mean matrix and the charge per node against the share scale**: at every
charge, shares and vector, `(M_x x)(R) + d_x(R) ≤ x(R)·ms(R)`, with `M_x`, `d_x` read at the pricing
output at `x`. -/
theorem meanMatrix_smul_add_chargePerNode_le (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (x : V → ℝ≥0∞) (R : V) :
    (G.meanMatrix (G.pricingOutput γ m x) • x) R + G.chargePerNode γ (G.pricingOutput γ m x) R ≤
      x R * G.shareScale m R := by
  rw [meanMatrix_smul_apply, chargePerNode_apply, ← ENNReal.tsum_add, shareScale_apply,
    ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun p => ?_
  rw [← mul_add, add_comm]
  change G.pricingOutput γ m x R p * G.prodCharge γ x p ≤ _
  rw [pricingOutput_apply, mul_comm (m R p) (x R), mul_comm]
  exact ENNReal.mul_div_le

/-- **The row of `M_x` is zero where `x` is `0`.** -/
theorem meanMatrix_pricingOutput_smul_eq_zero_of_eq_zero (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) {x : V → ℝ≥0∞} {R : V} (h0 : x R = 0)
    (y : V → ℝ≥0∞) : (G.meanMatrix (G.pricingOutput γ m x) • y) R = 0 := by
  rw [meanMatrix_smul_apply]
  refine ENNReal.tsum_eq_zero.2 fun p => ?_
  rw [pricingOutput_apply, h0, mul_zero, ENNReal.zero_div, zero_mul]

/-- **The row of `M_x` is zero where `x` is `∞` and fixed**: there every production's charge at `x`
is `∞`, at unnormalised shares. -/
theorem meanMatrix_pricingOutput_smul_eq_zero_of_fixed_of_eq_top
    (γ : ∀ R, G.Production R → ℝ≥0) {m : ∀ R, G.Production R → ℝ≥0∞}
    (hm : G.IsUnnormalizedShares m) {x : V → ℝ≥0∞} {R : V}
    (hfix : G.chargedPhiAtShares γ m x R = x R) (htop : x R = ⊤) (y : V → ℝ≥0∞) :
    (G.meanMatrix (G.pricingOutput γ m x) • y) R = 0 := by
  rw [htop, chargedPhiAtShares_apply, ENNReal.inv_eq_top, ENNReal.tsum_eq_zero] at hfix
  rw [meanMatrix_smul_apply]
  refine ENNReal.tsum_eq_zero.2 fun p => ?_
  have hp := hfix p
  rw [ENNReal.div_eq_zero_iff] at hp
  have hc : G.prodCharge γ x p = ⊤ := hp.resolve_left (hm R p).1.ne'
  rw [pricingOutput_apply, hc, ENNReal.div_top, zero_mul]

/-- **Every fixed point is exact on finitely many rules**: at a positive charge and unnormalised
shares of share scale at most one at every rule, every fixed point `x ∈ [0, ∞]^V` of the charged
operator has harmonic part zero; by a contraction of `M_x` on the rules where `x` is finite and
positive. -/
theorem isExactAt_of_finite_of_chargedPhiAtShares_eq [Finite V]
    {γ : ∀ R, G.Production R → ℝ≥0} (hγ : G.IsPositiveCharge γ)
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsUnnormalizedShares m)
    (hs : ∀ R, G.shareScale m R ≤ 1) {x : V → ℝ≥0∞} (hx : G.chargedPhiAtShares γ m x = x) :
    G.IsExactAt γ m x := by
  classical
  have := Fintype.ofFinite V
  set K := G.meanMatrix (G.pricingOutput γ m x) with hK
  set d := G.chargePerNode γ (G.pricingOutput γ m x) with hd
  -- the rows where `x` is `0` or `∞` are zero
  have hrow : ∀ R, (x R = 0 ∨ x R = ⊤) → ∀ y : V → ℝ≥0∞, (K • y) R = 0 := fun R hR y => by
    rcases hR with h0 | htop
    · exact meanMatrix_pricingOutput_smul_eq_zero_of_eq_zero γ m h0 y
    · exact meanMatrix_pricingOutput_smul_eq_zero_of_fixed_of_eq_top γ hm (congrFun hx R) htop y
  -- the step bound
  have hstep : ∀ R, (K • x) R + d R ≤ x R := fun R =>
    (meanMatrix_smul_add_chargePerNode_le γ m x R).trans (mul_le_of_le_one_right zero_le (hs R))
  -- the charge per node is positive where `x` is finite and positive
  have hdpos : ∀ R, x R ≠ 0 → x R ≠ ⊤ → 0 < d R := fun R h0 htop => by
    have hfix := congrFun hx R
    rw [chargedPhiAtShares_apply] at hfix
    have hsum : ∑' p, m R p / G.prodCharge γ x p ≠ 0 := by
      intro h
      rw [h, ENNReal.inv_zero] at hfix
      exact htop hfix.symm
    obtain ⟨p, hp⟩ := not_forall.1 (mt ENNReal.tsum_eq_zero.2 hsum)
    have hc : G.prodCharge γ x p ≠ ⊤ := fun h => hp (by rw [h, ENNReal.div_top])
    have hP : G.pricingOutput γ m x R p ≠ 0 := by
      rw [pricingOutput_apply]
      exact ENNReal.div_ne_zero.2 ⟨mul_ne_zero (hm R p).1.ne' h0, hc⟩
    rw [hd, chargePerNode_apply]
    refine lt_of_lt_of_le ?_ (ENNReal.le_tsum p)
    exact ENNReal.mul_pos hP (ENNReal.coe_pos.2 (hγ R p)).ne'
  -- the contraction constant
  set f : V → ℝ≥0∞ := fun R => if x R ≠ 0 ∧ x R ≠ ⊤ then 1 - d R / x R else 0 with hf
  have hf1 : ∀ R, f R < 1 := fun R => by
    simp only [hf]
    split_ifs with h
    · refine ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero ?_
      exact (ENNReal.div_pos (hdpos R h.1 h.2).ne' h.2).ne'
    · exact zero_lt_one
  set c : ℝ≥0∞ := Finset.univ.sup f with hc
  have hc1 : c < 1 := (Finset.sup_lt_iff zero_lt_one).2 fun R _ => hf1 R
  have hcontr : K • x ≤ c • x := fun R => by
    by_cases hR : x R ≠ 0 ∧ x R ≠ ⊤
    · have hdt : d R ≠ ⊤ := ne_top_of_le_ne_top hR.2 (le_add_self.trans (hstep R))
      have h1 : (K • x) R ≤ x R - d R := ENNReal.le_sub_of_add_le_right hdt (hstep R)
      have h2 : x R - d R = f R * x R := by
        simp only [hf, if_pos hR]
        rw [ENNReal.sub_mul fun _ _ => hR.2, one_mul, ENNReal.div_mul_cancel hR.1 hR.2]
      rw [Pi.smul_apply, smul_eq_mul]
      refine h1.trans (h2.le.trans ?_)
      gcongr
      exact Finset.le_sup (f := f) (Finset.mem_univ R)
    · rw [not_and_or, not_not, not_not] at hR
      rw [hrow R hR x]
      exact zero_le
  have hpow := NonnegKernel.pow_smul_le_pow_smul_of_smul_le hcontr
  funext R
  change K.harmonicPart x R = 0
  rw [NonnegKernel.harmonicPart_apply]
  by_cases hR : x R = 0 ∨ x R = ⊤
  · refine le_antisymm ((iInf_le _ 1).trans ?_) zero_le
    rw [pow_one, hrow R hR x]
  · rw [not_or] at hR
    have ht := ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hc1)
      (Or.inr hR.2)
    rw [zero_mul] at ht
    refine le_antisymm (ge_of_tendsto' ht fun n => (iInf_le _ n).trans ?_) zero_le
    exact (hpow n R).trans_eq (by rw [Pi.smul_apply, smul_eq_mul])

/-- **All shares of share scale at most one are an exact profile on finitely many rules**, with no
rule floor: at a positive charge and unnormalised shares of share scale at most one at every rule,
the harmonic part at the least fixed point vanishes. -/
theorem isExactProfile_of_finite_of_isPositiveCharge [Finite V]
    {γ : ∀ R, G.Production R → ℝ≥0} (hγ : G.IsPositiveCharge γ)
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsUnnormalizedShares m)
    (hs : ∀ R, G.shareScale m R ≤ 1) : G.IsExactProfile γ m :=
  isExactAt_of_finite_of_chargedPhiAtShares_eq hγ hm hs (chargedPhiAtShares_chargedLfp γ m)

end CountableSkeleton

end PricedGrammars

end
