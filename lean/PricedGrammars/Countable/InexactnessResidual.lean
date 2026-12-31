/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.InformationTheory.DataProcessing
public import PricedGrammars.Countable.HarmonicPart
public import PricedGrammars.Countable.ReadOff
import PricedGrammars.Classical.InformationTheory.DiscDivZero
import PricedGrammars.Classical.NonnegKernel.GreenSupport
import PricedGrammars.Countable.EscapeEquation
import PricedGrammars.Countable.FamilyOfALaw
import PricedGrammars.Countable.PricedLawUnderFloor
import PricedGrammars.Countable.SpineRootChoice

/-!
# Inexactness measured in nats

At a charge positive on every production and a share profile `sp` whose least fixed point
`x = Γ̄_sp` is a solved charge, the priced law `P = P_sp` has its own expected charge
`y = Γ̄^γ_P ≤ x`, and the read-off of `P` at `y` is the read-off of the priced law `rtr(sp)`. This
module shows that `rtr(sp)` is the one share vector at which `y` is a solved charge pricing `P` —
the cross share vector of `P` at its own charge, in profile normalisation — and measures how far
`sp` is from it along the rules a start reaches: the *inexactness residual* from `s`,

  `inx_s(sp) = Σ_R v^P_s(R) · KL(rtr(sp)|_R ‖ sp|_R) ∈ [0, ∞]`,

with `v^P_s(R) = Σ_n M_P^n(s, R)` the visits to `R` from `s` (the tree-law visitation from `s` of
`P`) and `KL` the relative entropy of the two rows. The residual vanishes
exactly when `sp` is exact on the rules `s` reaches: the harmonic part of `x` is zero there.

## Main definitions

* `CountableSkeleton.inexactnessResidual` — `inx_s(sp)`.

## Main results

The first five bullets assume a charge positive on every production, a share profile `sp` and
that its least fixed point is a solved charge (finite and positive at every rule).
* `CountableSkeleton.IsSolvedCharge.eq_readOffPricedLaw_iff` — shares `m` make the law's own
  expected charge `Γ̄^γ_P` a solved charge with pricing output `P` exactly when `m = rtr(sp)`.
* `CountableSkeleton.IsSolvedCharge.isShareProfile_readOffPricedLaw` — `rtr(sp)` is a share
  profile.
* `CountableSkeleton.IsSolvedCharge.forall_reach_readOffPricedLaw_eq_iff` — `rtr(sp)` and `sp`
  agree at every rule `s` reaches exactly when the harmonic part vanishes at every rule `s`
  reaches; no productivity is assumed.
* `CountableSkeleton.IsSolvedCharge.inexactnessResidual_eq_zero_iff` — `inx_s(sp) = 0` exactly
  when the harmonic part vanishes at every rule `s` reaches.
* `CountableSkeleton.inexactnessResidual_eq_zero_iff` — the same on a productive skeleton under a
  charge floor at a share profile (the floor supplies the positive charge and the solved charge).
* `CountableSkeleton.IsSolvedCharge.inexactnessResidual_eq` — at a solved least fixed point alone
  (any charge, any shares), the residual is read from the law `P`, its expected charge `Γ̄^γ_P`
  and `sp`.
* `CountableSkeleton.treeLawVisitation_ne_zero_iff_reach` — for a strictly positive law the visits
  from `s` are positive exactly at the rules `s` reaches; no other hypothesis.

## Modeling decisions

* **The relative entropy of two rows** is the library's divergence of two countable tables,
  `InformationTheory.discDiv`, on the nonnegative integrand `a·ln(a/b) − a + b`; at two
  probability rows it is their Kullback–Leibler divergence, in nats, with values in `[0, ∞]`.
* **The residual is total**: it is defined from `sp` alone through the least fixed point; where
  that point is not a solved charge it is a junk value, and every statement about it carries the
  solved-charge hypothesis.
* **Exact on the reach** is read as the vanishing of the harmonic part `𝔥 = lim_n M_x^n x` at
  every rule the start reaches (`CountableSkeleton.Reach`, the start included).
* **Why the least fixed point matters.** The converse direction uses that `x` is the LEAST fixed
  point: where `sp` agrees with `rtr(sp)` on the reach, the vector equal to `Γ̄^γ_P` on the reach
  and to `x` elsewhere is lowered by the charged operator, so it lies above `x`.

## Scope

No value of the residual is computed here; its values on a chain are in
`CountableSkeleton.InexactChainWitness.agreementResidual_values`. The residual reads the law's
expected charge `Γ̄^γ_P`: it is a measurement after that charge is solved, not a test of exactness
that solves nothing. The failure of the equal-share agreement criterion at a single charge is not
treated.

## Tags

countable skeleton, exact profile, harmonic part, read-off, relative entropy, tree-law visitation
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} (G : CountableSkeleton V)

/-- **The inexactness residual** `inx_s(sp) = Σ_R v^P_s(R)·KL(rtr(sp)|_R ‖ sp|_R)` from a start `s`:
the relative entropy of the read-off of the priced law against the profile at every rule, weighted
by the visits to the rule from `s` under the priced law `P = P_sp` (the tree-law visitation of `P`
from `s`), all read at the least fixed point. Where that point is not a solved charge (finite and
positive at every rule) the value has no meaning. -/
def inexactnessResidual (γ : ∀ R, G.Production R → ℝ≥0) (sp : ∀ R, G.Production R → ℝ≥0∞)
    (s : V) : ℝ≥0∞ :=
  ∑' R, (G.meanMatrix (G.pricingOutput γ sp (G.chargedLfp γ sp))).green s R *
    InformationTheory.discDiv (G.readOffPricedLaw γ sp R) (sp R)

variable {G}

/-- **The visits from `s` under a strictly positive law are positive exactly at the rules `s`
reaches.** -/
theorem treeLawVisitation_ne_zero_iff_reach {Q : G.ProperLaw} (hQ : IsPositiveLaw Q) (s R : V) :
    (G.meanMatrix Q.rows).green s R ≠ 0 ↔ G.Reach s R := by
  have h : (fun a b => G.meanMatrix Q.rows a b ≠ 0) = G.Refs := by
    funext a b
    exact propext (meanMatrix_ne_zero_iff_refs hQ a b)
  rw [NonnegKernel.green_apply_ne_zero_iff, h]
  rfl

variable {γ : ∀ R, G.Production R → ℝ≥0} {sp : ∀ R, G.Production R → ℝ≥0∞}

/-- **The read-off of the priced law is the cross share vector at the law's own charge**: shares `m`
make the expected charge `Γ̄^γ_P` of the priced law a solved charge whose pricing output is `P`
exactly when `m = rtr(sp)`. Here `γ` is a positive charge, `sp` is a share profile, and the least
fixed point of the charged operator at `γ` and `sp` is a solved charge, the one that prices `P`. -/
theorem IsSolvedCharge.eq_readOffPricedLaw_iff (hγ : G.IsPositiveCharge γ)
    (hsp : G.IsShareProfile sp) (h : G.IsSolvedCharge γ sp (G.chargedLfp γ sp))
    (m : ∀ R, G.Production R → ℝ≥0∞) :
    m = G.readOffPricedLaw γ sp ↔
      G.IsSolvedCharge γ m (G.expectedCharge γ h.pricedLaw.rows) ∧
        G.pricingOutput γ m (G.expectedCharge γ h.pricedLaw.rows) = h.pricedLaw.rows := by
  have hy := IsSolvedCharge.expectedCharge_pos_ne_top hγ hsp.isClosedShareProfile h
  rw [← h.readOffPricedLaw_eq]
  constructor
  · rintro rfl
    exact ⟨⟨fun R => (hy R).1, fun R => (hy R).2, chargedPhiAtShares_lawFamily hγ _
      fun R => (hy R).2⟩, pricingOutput_lawFamily hγ _ (fun R => (hy R).1) fun R => (hy R).2⟩
  · rintro ⟨hm, hout⟩
    have hL : hm.pricedLaw = h.pricedLaw := by
      ext R p
      rw [hm.pricedLaw_productionLaw]
      exact congrFun (congrFun hout R) p
    rw [← hm.lawFamily_pricedLaw hγ, hL]
    rfl

/-- **The read-off of the priced law is a share profile.** Here `γ` is a positive charge, `sp` is a
share profile and its least fixed point `G.chargedLfp γ sp` is a solved charge. -/
theorem IsSolvedCharge.isShareProfile_readOffPricedLaw (hγ : G.IsPositiveCharge γ)
    (hsp : G.IsShareProfile sp) (h : G.IsSolvedCharge γ sp (G.chargedLfp γ sp)) :
    G.IsShareProfile (G.readOffPricedLaw γ sp) := by
  have hy := IsSolvedCharge.expectedCharge_pos_ne_top hγ hsp.isClosedShareProfile h
  rw [← h.readOffPricedLaw_eq]
  exact isShareProfile_chartInv hγ (h.isPositiveLaw_pricedLaw hsp.1) fun R => (hy R).2

/-- **The read-off agrees with the profile on the reach exactly where the profile is exact there**:
at every rule `s` reaches, `rtr(sp) = sp` iff the harmonic part of the least fixed point vanishes at
every rule `s` reaches (the global form at any solved charge, on a productive skeleton, is
`CountableSkeleton.IsSolvedCharge.readOffPricedLaw_eq_iff_isExactAt`). Here `γ` is a positive
charge, `sp` is a share profile and the least fixed point of the charged operator at `γ` and `sp` is
a solved charge. -/
theorem IsSolvedCharge.forall_reach_readOffPricedLaw_eq_iff (hγ : G.IsPositiveCharge γ)
    (hsp : G.IsShareProfile sp) (h : G.IsSolvedCharge γ sp (G.chargedLfp γ sp))
    (s : V) :
    (∀ R, G.Reach s R → G.readOffPricedLaw γ sp R = sp R) ↔
      ∀ R, G.Reach s R → G.harmonicPart γ sp (G.chargedLfp γ sp) R = 0 := by
  set x := G.chargedLfp γ sp with hxdef
  set y := G.expectedCharge γ h.pricedLaw.rows with hydef
  have hy := IsSolvedCharge.expectedCharge_pos_ne_top hγ hsp.isClosedShareProfile h
  have hsplit : ∀ S, y S + G.harmonicPart γ sp x S = x S := fun S =>
    congrFun (h.expectedCharge_add_harmonicPart hsp.isClosedShareProfile) S
  have hrtr : G.readOffPricedLaw γ sp = G.lawFamily γ h.pricedLaw y := by
    rw [← h.readOffPricedLaw_eq]
    rfl
  have hspx : G.lawFamily γ h.pricedLaw x = sp := h.lawFamily_pricedLaw hγ
  have hrefs : ∀ {R S : V} (p : G.Production R), G.Reach s R → S ∈ (G.mult R p).support →
      G.Reach s S := fun p hR hS => hR.tail ⟨p, Finsupp.mem_support_iff.mp hS⟩
  constructor
  · classical
    intro heq
    set y' : V → ℝ≥0∞ := fun R => if G.Reach s R then y R else x R with hy'def
    have hy'x : y' ≤ x := fun R => by
      by_cases hR : G.Reach s R
      · simp only [hy'def, if_pos hR]
        exact (hsplit R).symm ▸ le_self_add
      · simp only [hy'def, if_neg hR, le_refl]
    have hpre : G.chargedPhiAtShares γ sp y' ≤ y' := fun R => by
      by_cases hR : G.Reach s R
      · have hpc : ∀ p : G.Production R, G.prodCharge γ y' p = G.prodCharge γ y p := fun p => by
          unfold prodCharge
          refine congrArg _ (Finset.sum_congr rfl fun S hS => ?_)
          simp only [hy'def, if_pos (hrefs p hR hS)]
        have hval : G.chargedPhiAtShares γ sp y' R =
            G.chargedPhiAtShares γ (G.lawFamily γ h.pricedLaw y) y R := by
          rw [chargedPhiAtShares_apply, chargedPhiAtShares_apply, ← heq R hR, hrtr]
          simp only [hpc]
        have hyfin : ∀ S, y S ≠ ⊤ := fun S => (hy S).2
        rw [hval, congrFun (chargedPhiAtShares_lawFamily hγ h.pricedLaw hyfin) R]
        simp only [hy'def, if_pos hR, le_refl]
      · calc G.chargedPhiAtShares γ sp y' R ≤ G.chargedPhiAtShares γ sp x R :=
              (G.chargedPhiAtShares γ sp).monotone hy'x R
          _ = x R := congrFun h.fixed R
          _ = y' R := by simp only [hy'def, if_neg hR]
    have hxy' : x ≤ y' := OrderHom.lfp_le _ hpre
    intro R hR
    have h1 : y R + G.harmonicPart γ sp x R ≤ y R + 0 := by
      rw [hsplit R, add_zero]
      simpa only [hy'def, if_pos hR] using hxy' R
    exact le_antisymm ((ENNReal.add_le_add_iff_left (hy R).2).mp h1) bot_le
  · intro h0 R hR
    have hxy : ∀ S, G.Reach s S → x S = y S := fun S hS => by
      rw [← hsplit S, h0 S hS, add_zero]
    funext p
    rw [hrtr, ← congrFun (congrFun hspx R) p, lawFamily_apply, lawFamily_apply, hxy R hR]
    congr 2
    unfold prodCharge
    refine congrArg _ (Finset.sum_congr rfl fun S hS => ?_)
    rw [hxy S (hrefs p hR hS)]

/-- **The inexactness residual vanishes exactly when the profile is exact on the reach**: at a
charge positive on every production, a share profile and a solved least fixed point,
`inx_s(sp) = 0` iff the harmonic part vanishes at every rule `s` reaches. -/
theorem IsSolvedCharge.inexactnessResidual_eq_zero_iff (hγ : G.IsPositiveCharge γ)
    (hsp : G.IsShareProfile sp) (h : G.IsSolvedCharge γ sp (G.chargedLfp γ sp))
    (s : V) :
    G.inexactnessResidual γ sp s = 0 ↔
      ∀ R, G.Reach s R → G.harmonicPart γ sp (G.chargedLfp γ sp) R = 0 := by
  rw [← h.forall_reach_readOffPricedLaw_eq_iff hγ hsp s, inexactnessResidual,
    ENNReal.tsum_eq_zero]
  have hrtr := (h.isShareProfile_readOffPricedLaw hγ hsp).1
  refine forall_congr' fun R => ?_
  rw [mul_eq_zero, InformationTheory.discDiv_eq_zero_iff (fun p => (hrtr R p).2)
    (fun p => (hsp.1 R p).2)]
  have hv := treeLawVisitation_ne_zero_iff_reach (h.isPositiveLaw_pricedLaw hsp.1) s R
  rw [h.pricedLaw_rows] at hv
  constructor
  · rintro (h0 | heq) hR
    · exact absurd h0 (hv.mpr hR)
    · exact heq
  · intro himp
    by_cases hR : G.Reach s R
    · exact Or.inr (himp hR)
    · exact Or.inl (not_not.mp (mt hv.mp hR))

/-- **Inexactness measured in nats**: on a productive skeleton, under a charge floor, at a share
profile, `inx_s(sp) = 0` iff the harmonic part of the solved charge vanishes at every rule `s`
reaches. -/
theorem inexactnessResidual_eq_zero_iff (hG : G.Productive) (hfl : G.HasChargeFloor γ)
    (hsp : G.IsShareProfile sp) (s : V) :
    G.inexactnessResidual γ sp s = 0 ↔
      ∀ R, G.Reach s R → G.harmonicPart γ sp (G.chargedLfp γ sp) R = 0 :=
  (isSolvedCharge_chargedLfp_of_hasChargeFloor hG hsp hfl).inexactnessResidual_eq_zero_iff
    hfl.hasPerRuleChargeFloor.isPositiveCharge hsp s

/-- **The residual reads the law's expected charge**: it is computed from the priced law `P`, its
expected charge `Γ̄^γ_P` (through the read-off of `P` at `Γ̄^γ_P`) and the profile alone, where the
least fixed point is a solved charge. -/
theorem IsSolvedCharge.inexactnessResidual_eq
    (h : G.IsSolvedCharge γ sp (G.chargedLfp γ sp)) (s : V) :
    G.inexactnessResidual γ sp s =
      ∑' R, (G.meanMatrix h.pricedLaw.rows).green s R *
        InformationTheory.discDiv
          (G.lawFamily γ h.pricedLaw (G.expectedCharge γ h.pricedLaw.rows) R) (sp R) :=
  rfl

end CountableSkeleton

end PricedGrammars

end
