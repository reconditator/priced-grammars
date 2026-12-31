/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.SizeTilt
public import PricedGrammars.Pricing.ShareScaleChart
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingCriterion
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.LawFamilyShares
import PricedGrammars.Pricing.SizeTargetImport
import PricedGrammars.Solver.ExpectedChargeCertificates

/-!
# The shares of a law at a target's expected charges: the move and the excess

Fix a skeleton and a positive charge `γ`. A proper subcritical law `P` (the
target) has expected charges `Γ̄^γ_P`, positive at every rule. A second law `Q`
read at the target's expected charges gives the shares
`m^{Q|P}_p = n_R·Q(p|R)·Γ̄^γ_P(p)/Γ̄^γ_P(R)`, the point `y = Γ̄^γ_P` of the family of `Q`
(`Skeleton.lawFamily_prices`). This module compares these shares with the shares read off the
target, `χ_γ^{-1}(P) = Skeleton.chartInv γ P`.

## Main results

* `Skeleton.lawFamily_target_move_excess` — for any rows `Q` and a proper subcritical target `P`:
  the move `m^{Q|P}_p − χ_γ^{-1}(P)_p = n_R (Q − P)(p|R) Γ̄^γ_P(p)/Γ̄^γ_P(R)`; the excess
  `ms_R(m^{Q|P}) − 1 = Σ_p (Q − P)(p|R) Γ̄^γ_P(p)/Γ̄^γ_P(R)`; and
  `exc ⊙ Γ̄^γ_P = (M_Q − M_P)Γ̄^γ_P + (d^γ_Q − d^γ_P)`.
* `Skeleton.lawFamily_target` — when moreover `Q` is proper and strictly positive, `m^{Q|P}` are
  unnormalised shares whose solve is `Γ̄^γ_P` and whose pricing output is `Q`, together with the
  three identities above.
* `Skeleton.lawFamily_target_oneRule` — on a one-rule skeleton at the unit charge, for a proper
  `Q` and a proper subcritical `P`, the excess is `ρ(M_Q) − ρ(M_P)`.
* `Skeleton.sizeTiltRows_one_eq_self` — a proper, strictly positive, subcritical law is its own
  size tilt at `x = 1`.
* `Skeleton.lawFamily_target_self` — at such a law `Q`, read against its size tilt at `1`: the
  tilt is `Q`, the shares at the target's expected charges are the shares read off the target, and
  every share scale is one.

## Modeling decisions

* The shares at the target's expected charges are written out as the family point
  `fun R p => n_R·Q(p|R)·Γ̄^γ_P(p)/Γ̄^γ_P(R)` with `Γ̄^γ_P(p) = Skeleton.prodChargeAtExpected`,
  which is by definition the production charge of `p` at the point `Γ̄^γ_P`; no new object is
  defined.
* The excess is `ms_R − 1` with `ms_R = Skeleton.shareScale`, the average share at `R`.
* The target is read through its hypotheses (proper, subcritical); strict positivity of the
  target is not used, and strict positivity of `Q` is used only for the pricing clauses.

## Scope

* The pricing clauses of `Skeleton.lawFamily_target` need `Q` proper and strictly positive; the
  move and excess identities hold for any rows `Q`.
* The one-rule identity is stated at the unit charge on a skeleton with exactly one rule only.
* `Skeleton.sizeTiltRows_one_eq_self` and `Skeleton.lawFamily_target_self` need the law safe
  (proper, strictly positive, subcritical), and `Skeleton.lawFamily_target_self` also a positive
  charge.

## Tags

law family, shares, expected charge, excess, share scale, size tilt
-/

@[expose] public section

open scoped BigOperators Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The move and the excess at a target's expected charges.** On a skeleton, at
a positive charge `γ`, for any rows `Q` and a proper subcritical target `P`: the shares of `Q` at
`Γ̄^γ_P` differ from the shares read off `P` by `n_R (Q − P)(p|R) Γ̄^γ_P(p)/Γ̄^γ_P(R)`; their share
scale exceeds one by `Σ_p (Q − P)(p|R) Γ̄^γ_P(p)/Γ̄^γ_P(R)`; and that excess, times `Γ̄^γ_P`, is
`(M_Q − M_P)Γ̄^γ_P + d^γ_Q − d^γ_P`. -/
theorem lawFamily_target_move_excess (G : Skeleton V) (γ : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (Q P : G.ProdFun) (hP : G.IsProperLaw P)
    (hPsub : G.IsSubcriticalLaw P) :
    (∀ (R : V) (p : G.Production R),
      (G.n R : ℝ) * Q R p * G.prodChargeAtExpected γ P R p / G.expectedCharge γ P R -
          G.chartInv γ P R p =
        (G.n R : ℝ) * (Q R p - P R p) * G.prodChargeAtExpected γ P R p /
          G.expectedCharge γ P R) ∧
    (∀ R : V, G.shareScale (fun R p => (G.n R : ℝ) * Q R p *
          G.prodChargeAtExpected γ P R p / G.expectedCharge γ P R) R - 1 =
      ∑ p : G.Production R,
        (Q R p - P R p) * G.prodChargeAtExpected γ P R p / G.expectedCharge γ P R) ∧
    ∀ R : V,
      (G.shareScale (fun R p => (G.n R : ℝ) * Q R p *
          G.prodChargeAtExpected γ P R p / G.expectedCharge γ P R) R - 1) *
          G.expectedCharge γ P R =
        ((G.meanMatrix Q - G.meanMatrix P) *ᵥ G.expectedCharge γ P) R +
          (G.chargePerNode γ Q R - G.chargePerNode γ P R) := by
  have hy : ∀ R, 0 < G.expectedCharge γ P R :=
    ChargedChartBijection.expectedCharge_pos hγ hP hPsub
  have hn : ∀ R, (G.n R : ℝ) ≠ 0 := fun R => Nat.cast_ne_zero.2 (G.n_ne_zero R)
  have hPsum : ∀ R, ∑ p, P R p * G.prodChargeAtExpected γ P R p = G.expectedCharge γ P R :=
    ChargedChartBijection.sum_mul_prodChargeAtExpected hPsub γ
  have hscale : ∀ R, G.shareScale (fun R p => (G.n R : ℝ) * Q R p *
      G.prodChargeAtExpected γ P R p / G.expectedCharge γ P R) R - 1 =
      ∑ p : G.Production R,
        (Q R p - P R p) * G.prodChargeAtExpected γ P R p / G.expectedCharge γ P R := by
    intro R
    have hyR := (hy R).ne'
    have e1 : ∑ p : G.Production R, (G.n R : ℝ) * Q R p * G.prodChargeAtExpected γ P R p /
        G.expectedCharge γ P R = (G.n R : ℝ) * (∑ p, Q R p * G.prodChargeAtExpected γ P R p) /
        G.expectedCharge γ P R := by
      rw [Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun p _ => by ring
    have e2 : ∑ p : G.Production R, (Q R p - P R p) * G.prodChargeAtExpected γ P R p /
        G.expectedCharge γ P R = (∑ p, Q R p * G.prodChargeAtExpected γ P R p -
          ∑ p, P R p * G.prodChargeAtExpected γ P R p) / G.expectedCharge γ P R := by
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun p _ => by ring
    rw [shareScale_apply, e1, e2, hPsum R]
    field_simp [hn R]
  refine ⟨fun R p => ?_, hscale, fun R => ?_⟩
  · rw [chartInv_apply]
    ring
  · rw [hscale R, Finset.sum_mul]
    have hyR := (hy R).ne'
    have hQ := sum_mul_prodCharge Q γ (G.expectedCharge γ P) R
    have hP' := sum_mul_prodCharge P γ (G.expectedCharge γ P) R
    rw [Matrix.sub_mulVec, Pi.sub_apply]
    calc ∑ p : G.Production R,
          (Q R p - P R p) * G.prodChargeAtExpected γ P R p / G.expectedCharge γ P R *
            G.expectedCharge γ P R
        = ∑ p, Q R p * G.prodCharge γ (G.expectedCharge γ P) p -
            ∑ p, P R p * G.prodCharge γ (G.expectedCharge γ P) p := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [div_mul_cancel₀ _ hyR, sub_mul]
          rfl
      _ = _ := by rw [hQ, hP']; ring

/-- **The shares of a law at a target's expected charges price the law.** At a positive
charge `γ`, a proper strictly positive `Q` and a proper subcritical target
`P`: the shares `m^{Q|P}_p = n_R·Q(p|R)·Γ̄^γ_P(p)/Γ̄^γ_P(R)` are unnormalised shares whose solved
charge is the expected charge `Γ̄^γ_P` and whose pricing output is `Q`; the move and the excess are
those of `Skeleton.lawFamily_target_move_excess`. -/
theorem lawFamily_target (G : Skeleton V) (γ : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (Q : G.ProdFun) (hQ : G.IsProperLaw Q)
    (hQpos : G.IsPositiveLaw Q) (P : G.ProdFun) (hP : G.IsProperLaw P)
    (hPsub : G.IsSubcriticalLaw P) :
    G.IsUnnormalizedShares (fun R p => (G.n R : ℝ) * Q R p *
      G.prodChargeAtExpected γ P R p / G.expectedCharge γ P R) ∧
    G.chargedLfp γ (fun R p => (G.n R : ℝ) * Q R p *
      G.prodChargeAtExpected γ P R p / G.expectedCharge γ P R) =
        G.expectedCharge γ P ∧
    G.chart γ (fun R p => (G.n R : ℝ) * Q R p *
      G.prodChargeAtExpected γ P R p / G.expectedCharge γ P R) = Q ∧
    (∀ (R : V) (p : G.Production R),
      (G.n R : ℝ) * Q R p * G.prodChargeAtExpected γ P R p / G.expectedCharge γ P R -
          G.chartInv γ P R p =
        (G.n R : ℝ) * (Q R p - P R p) * G.prodChargeAtExpected γ P R p /
          G.expectedCharge γ P R) ∧
    (∀ R : V, G.shareScale (fun R p => (G.n R : ℝ) * Q R p *
          G.prodChargeAtExpected γ P R p / G.expectedCharge γ P R) R - 1 =
      ∑ p : G.Production R,
        (Q R p - P R p) * G.prodChargeAtExpected γ P R p / G.expectedCharge γ P R) ∧
    ∀ R : V,
      (G.shareScale (fun R p => (G.n R : ℝ) * Q R p *
          G.prodChargeAtExpected γ P R p / G.expectedCharge γ P R) R - 1) *
          G.expectedCharge γ P R =
        ((G.meanMatrix Q - G.meanMatrix P) *ᵥ G.expectedCharge γ P) R +
          (G.chargePerNode γ Q R - G.chargePerNode γ P R) := by
  obtain ⟨h1, -, h3, -, h5⟩ := lawFamily_prices G γ hγ Q hQ hQpos _
    (ChargedChartBijection.expectedCharge_pos hγ hP hPsub)
  exact ⟨h1, h3, h5, lawFamily_target_move_excess G γ hγ Q P hP hPsub⟩

/-- **The excess on one rule at the unit charge is a difference of spectral radii.** On a
skeleton with exactly one rule, at the unit charge, for a proper `Q` and a proper
subcritical target `P`: the share scale of the shares of `Q` at `Γ̄^{γ_u}_P` exceeds one by
`ρ(M_Q) − ρ(M_P)`. -/
theorem lawFamily_target_oneRule [Unique V] (G : Skeleton V) (Q : G.ProdFun)
    (hQ : G.IsProperLaw Q) (P : G.ProdFun) (hP : G.IsProperLaw P)
    (hPsub : G.IsSubcriticalLaw P) (R : V) :
    G.shareScale (fun R p => (G.n R : ℝ) * Q R p *
        G.prodChargeAtExpected G.unitCharge P R p / G.expectedCharge G.unitCharge P R) R -
        1 =
      (G.meanMatrix Q).realRadius - (G.meanMatrix P).realRadius := by
  have hγ : G.IsPositiveCharge G.unitCharge := fun _ _ => one_pos
  have hy := ChargedChartBijection.expectedCharge_pos hγ hP hPsub R
  have h := (lawFamily_target_move_excess G _ hγ Q P hP hPsub).2.2 R
  have hd : ∀ L : G.ProdFun, G.IsProperLaw L → G.chargePerNode G.unitCharge L R = 1 :=
    fun L hL => by
      rw [chargePerNode_apply]
      simp only [unitCharge, mul_one]
      exact hL.2 R
  have hsum : ∀ (A : Matrix V V ℝ) (v : V → ℝ), (A *ᵥ v) R = A R R * v R := fun A v => by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_unique, Unique.default_eq R]
  have hρ : ∀ L : G.ProdFun, G.IsProperLaw L → (G.meanMatrix L).realRadius = G.meanMatrix L R R :=
    fun L hL => Matrix.realRadius_eq_of_mulVec_eq (v := fun _ => 1) (meanMatrix_nonneg G hL.1)
      (fun _ => one_pos) (meanMatrix_nonneg G hL.1 R R)
      (fun i => by rw [Subsingleton.elim i R, hsum])
  rw [hd Q hQ, hd P hP, hsum, Matrix.sub_apply] at h
  rw [hρ Q hQ, hρ P hP]
  exact mul_right_cancel₀ hy.ne' (h.trans (by ring))

/-- **A safe law is its own size tilt at one.** On a skeleton, a proper, strictly
positive, subcritical `Q` finishes from every rule, so its size tilt at `x = 1` is `Q`. -/
theorem sizeTiltRows_one_eq_self (G : Skeleton V) (Q : G.ProdFun)
    (hQ : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q) (hQsub : G.IsSubcriticalLaw Q) :
    G.sizeTiltRows Q 1 = Q := by
  have hprod := ImportedLaw.productive_of_importable (γ := G.unitCharge)
    (fun _ _ => one_pos) hQ hQpos hQsub
  have hq : ∀ R, G.extinctionVector Q R = 1 :=
    (forall_extinctionVector_eq_one_iff hprod hQ hQpos).2
      ((Matrix.realRadius_lt_one_iff _).2 hQsub).le
  rw [sizeTiltRows_one_eq_extinctionDualRows hQ]
  funext R p
  rw [extinctionDualRows_apply]
  simp [hq]

/-- **A safe law read against its own size tilt at one.** On a skeleton, at a
positive charge and a proper, strictly positive, subcritical `Q`: the target `ℙ^Q_1` is `Q`, the
shares of `Q` at the target's expected charges are the shares read off the target (every move is
zero), and every share scale is one (every excess is zero). -/
theorem lawFamily_target_self (G : Skeleton V) (γ : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (Q : G.ProdFun) (hQ : G.IsProperLaw Q)
    (hQpos : G.IsPositiveLaw Q) (hQsub : G.IsSubcriticalLaw Q) :
    G.sizeTiltRows Q 1 = Q ∧
    (fun R p => (G.n R : ℝ) * Q R p * G.prodChargeAtExpected γ (G.sizeTiltRows Q 1) R p /
        G.expectedCharge γ (G.sizeTiltRows Q 1) R) = G.chartInv γ (G.sizeTiltRows Q 1) ∧
    ∀ R : V, G.shareScale (fun R p => (G.n R : ℝ) * Q R p *
        G.prodChargeAtExpected γ (G.sizeTiltRows Q 1) R p /
          G.expectedCharge γ (G.sizeTiltRows Q 1) R) R = 1 := by
  have h := sizeTiltRows_one_eq_self G Q hQ hQpos hQsub
  refine ⟨h, ?_, fun R => ?_⟩
  · rw [h]
    funext R p
    rw [chartInv_apply]
  · rw [h]
    have hx := (lawFamily_target_move_excess G γ hγ Q Q hQ hQsub).2.1 R
    simp only [sub_self, zero_mul, zero_div, Finset.sum_const_zero] at hx
    linarith

end Skeleton

end PricedGrammars
