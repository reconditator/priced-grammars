/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Chart
import PricedGrammars.Countable.ComputableHarmonicPart
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.LeastFixedPoint
import PricedGrammars.Countable.ProductiveRestrictionDerivations
import PricedGrammars.Countable.SolvedChargeUniqueness
import PricedGrammars.Countable.UnpaidSharePotential

/-!
# Reading off the priced law twice changes nothing, productive skeleton or not

The read-off of the priced law sends shares `m` to `rtr(m)`, the exact read-off of the pricing
output `P` at the least fixed point of `Φ_m`. Under a charge floor, at unnormalised shares of share
scale at most one, `rtr(rtr(m)) = rtr(m)` on every countable skeleton. At a rule that is not
productive the least fixed point is `⊤`, the output's row and the read-off's are zero, and they stay
so. At a productive rule the expected charge `y` of `P` is finite and positive, the read-off
`P(p|R)·γ_y(p)/y(R)` sums to one and charges only productions whose references are all productive,
and on the skeleton of the productive rules `y` is its solved charge; so the least fixed point at
the read-off is `y` there, and its pricing output is `P` again.

## Main results

* `CountableSkeleton.chargedLfp_readOffPricedLaw` — under a charge floor, at unnormalised shares of
  share scale at most one (as in the two statements below), the least fixed point at the read-off is
  the expected charge of the output at the productive rules and `⊤` at the others.
* `CountableSkeleton.chart_readOffPricedLaw_of_hasChargeFloor` — the read-off prices the same rows.
* `CountableSkeleton.readOffPricedLaw_readOffPricedLaw_of_hasChargeFloor` — `rtr ∘ rtr = rtr`.

## Modeling decisions

* `rtr` is `CountableSkeleton.readOffPricedLaw`, read by its formula also where the output is not a
  law, with `0/0 = 0`; `CountableSkeleton.chart` is the pricing output at the least fixed point.

## Scope

* The charge floor is asked: it makes the least fixed point `⊤` at every rule that is not productive
  and the output's rows sum to one at the productive rules. Without one nothing is said here.
* That `rtr` maps the profiles onto the exact ones, and fixes exactly those, needs a productive
  skeleton (`CountableSkeleton.LoopComponentReadOffWitness.loop_readOffPricedLaw_ne_self`).
-/

@[expose] public section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞}

/-- **The least fixed point at the read-off, and its pricing output**: under a charge floor, at
unnormalised shares `m` of share scale at most one, the least fixed point at `rtr(m)` is the
expected charge of the pricing output of `m` at a productive rule and `⊤` elsewhere, and `rtr(m)`
prices the same rows as `m`. -/
private theorem readOffPricedLaw_aux (hm : G.IsUnnormalizedShares m) (hfl : G.HasChargeFloor γ)
    (hs : ∀ R, G.shareScale m R ≤ 1) :
    (∀ R, G.IsProductive R → G.chargedLfp γ (G.readOffPricedLaw γ m) R =
      G.expectedCharge γ (G.chart γ m) R) ∧
      (∀ R, ¬ G.IsProductive R → G.chargedLfp γ (G.readOffPricedLaw γ m) R = ⊤) ∧
      G.chart γ (G.readOffPricedLaw γ m) = G.chart γ m := by
  classical
  set Γ := G.chargedLfp γ m with hΓ
  set P := G.pricingOutput γ m Γ with hPdef
  set y := G.expectedCharge γ P with hy
  set m' := G.readOffPricedLaw γ m with hm'def
  have hPchart : G.chart γ m = P := rfl
  have hm' : ∀ R p, m' R p = P R p * G.prodCharge γ y p / y R := fun _ _ => rfl
  have hΓtop : ∀ S, ¬ G.IsProductive S → Γ S = ⊤ := fun S hS =>
    (chargedLfp_eq_top_iff_not_isProductive hm hfl hs).2 hS
  have hsum : ∀ R, G.IsProductive R → ∑' p, P R p = 1 := fun R hR =>
    tsum_pricingOutput_chargedLfp_of_isProductive hm hfl hs hR
  have hP0 : ∀ R, ¬ G.IsProductive R → ∀ p, P R p = 0 := fun R hR p =>
    pricingOutput_eq_zero_of_not_isProductive γ m hΓtop hR p
  have hPrefs : ∀ R p, P R p ≠ 0 → ∀ S, G.mult R p S ≠ 0 → G.IsProductive S := by
    intro R p hp S hS
    by_contra hSn
    refine hp ?_
    have htop : G.prodCharge γ Γ p = ⊤ := (isPhantom_iff (γ := γ) Γ p).2 ⟨S, hS, hΓtop S hSn⟩
    rw [hPdef, pricingOutput_apply, htop, ENNReal.div_top]
  have hyeq : ∀ R, y R = ∑' p, P R p * G.prodCharge γ y p := fun R => by
    conv_lhs => rw [hy, expectedCharge_eq_tsum_rows_mul_prodCharge γ P R, ← hy]
  have hyt : ∀ R, G.IsProductive R → y R ≠ ⊤ := fun R hR => by
    have hle : y R ≤ Γ R := by
      rw [hΓ, chargedLfp_eq_expectedCharge_add_potential_unpaidShare_add_harmonicPart hm hfl hs R]
      exact le_self_add.trans le_self_add
    exact ne_top_of_le_ne_top (chargedLfp_ne_top_of_isProductive γ hm hR) hle
  have hy0 : ∀ R, G.IsProductive R → y R ≠ 0 := fun R hR => by
    obtain ⟨c, hc, hle⟩ := hfl
    refine (lt_of_lt_of_le (ENNReal.coe_pos.2 hc) ?_).ne'
    calc (c : ℝ≥0∞) = ∑' p, P R p * c := by rw [ENNReal.tsum_mul_right, hsum R hR, one_mul]
      _ ≤ ∑' p, P R p * G.prodCharge γ y p := ENNReal.tsum_le_tsum fun p =>
          mul_le_mul_right ((ENNReal.coe_le_coe.2 (hle R p)).trans
            (by rw [prodCharge_eq_tsum]; exact le_self_add)) _
      _ = y R := (hyeq R).symm
  have hs' : ∀ R, G.shareScale m' R ≤ 1 := fun R => by
    by_cases hR : G.IsProductive R
    · refine le_of_eq ?_
      change ∑' p, m' R p = 1
      simp_rw [hm', div_eq_mul_inv]
      rw [ENNReal.tsum_mul_right, ← hyeq R, ENNReal.mul_inv_cancel (hy0 R hR) (hyt R hR)]
    · refine le_trans (le_of_eq ?_) zero_le
      change ∑' p, m' R p = 0
      simp [hm', hP0 R hR]
  set Γ' := G.chargedLfp γ m' with hΓ'
  have hfix' : G.chargedPhiAtShares γ m' Γ' = Γ' := chargedPhiAtShares_chargedLfp γ m'
  have htop' : ∀ R, ¬ G.IsProductive R → Γ' R = ⊤ := fun R hR =>
    eq_top_of_isSupersolution_of_not_isProductive hfl hs' hfix'.le hR
  set z : V → ℝ≥0∞ := fun R => if G.IsProductive R then y R else ⊤ with hz
  have hzp : ∀ R, G.IsProductive R → z R = y R := fun R hR => if_pos hR
  have hzn : ∀ R, ¬ G.IsProductive R → z R = ⊤ := fun R hR => if_neg hR
  have hcharge : ∀ R p, P R p ≠ 0 → G.prodCharge γ z p = G.prodCharge γ y p := by
    intro R p hp
    rw [prodCharge_eq_tsum, prodCharge_eq_tsum]
    refine congrArg _ (tsum_congr fun S => ?_)
    by_cases hS : G.mult R p S = 0
    · simp [hS]
    · rw [hzp S (hPrefs R p hp S hS)]
  have hchargen : ∀ R p, P R p ≠ 0 → G.prodCharge γ y p ≠ ⊤ := by
    intro R p hp h
    obtain ⟨S, hS, hSt⟩ := (isPhantom_iff (γ := γ) y p).1 h
    exact hyt S (hPrefs R p hp S hS) hSt
  have hcharge0 : ∀ R (p : G.Production R), G.prodCharge γ y p ≠ 0 := by
    intro R p h
    obtain ⟨c, hc, hle⟩ := hfl
    rw [prodCharge_eq_tsum, add_eq_zero] at h
    exact (hc.trans_le (hle R p)).ne' (ENNReal.coe_eq_zero.1 h.1)
  have hzfix : ∀ R, G.IsProductive R → G.chargedPhiAtShares γ m' z R = z R := by
    intro R hR
    have hterm : ∀ p, m' R p / G.prodCharge γ z p = P R p * (y R)⁻¹ := by
      intro p
      by_cases hp : P R p = 0
      · simp [hm', hp]
      · rw [hcharge R p hp, hm', div_eq_mul_inv, div_eq_mul_inv, mul_right_comm,
          mul_assoc (P R p), ENNReal.mul_inv_cancel (hcharge0 R p) (hchargen R p hp), mul_one]
    rw [chargedPhiAtShares_apply, tsum_congr hterm, ENNReal.tsum_mul_right, hsum R hR, one_mul,
      inv_inv, hzp R hR]
  have hle : Γ' ≤ z := chargedLfp_le_of_isSupersolution fun R => by
    by_cases hR : G.IsProductive R
    · exact (hzfix R hR).le
    · rw [hzn R hR]
      exact le_top
  suffices hmain : ∀ R, G.IsProductive R → Γ' R = y R by
    refine ⟨hmain, htop', funext fun R => funext fun p => ?_⟩
    have hΓz : Γ' = z := funext fun S => by
      by_cases hS : G.IsProductive S
      · rw [hmain S hS, hzp S hS]
      · rw [htop' S hS, hzn S hS]
    change G.pricingOutput γ m' Γ' R p = P R p
    rw [pricingOutput_apply]
    by_cases hp : P R p = 0
    · simp [hm', hp]
    · have hR : G.IsProductive R := by_contra fun h => hp (hP0 R h p)
      rw [hΓz, hcharge R p hp, hzp R hR, hm',
        ENNReal.div_mul_cancel (hy0 R hR) (hyt R hR),
        ENNReal.mul_div_cancel_right (hcharge0 R p) (hchargen R p hp)]
  intro R hR
  set H := G.productiveRestriction
  set mH : ∀ R, H.Production R → ℝ≥0∞ := fun R p => m' R.1 p.1
  have hflH : H.HasChargeFloor fun R p => γ R.1 p.1 := by
    obtain ⟨c, hc, hle⟩ := hfl
    exact ⟨c, hc, fun R p => hle R.1 p.1⟩
  have hsH : ∀ R, H.shareScale mH R ≤ 1 := fun R =>
    (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective (m' R.1)).trans (hs' R.1)
  have hsolved : H.IsSolvedCharge (fun R p => γ R.1 p.1) mH fun S => y S.1 := by
    refine ⟨fun S => pos_iff_ne_zero.2 (hy0 S.1 S.2), fun S => hyt S.1 S.2, funext fun S => ?_⟩
    have h := chargedPhiAtShares_productiveRestriction γ m' hzn S
    rw [hzfix S.1 S.2, hzp S.1 S.2] at h
    have hzy : (fun S : {R // G.IsProductive R} => z S.1) = fun S => y S.1 :=
      funext fun S => hzp S.1 S.2
    rw [hzy] at h
    exact h
  have hlow : H.chargedLfp (fun R p => γ R.1 p.1) mH ≤ fun S => Γ' S.1 := by
    refine chargedLfp_le_of_isSupersolution fun S => ?_
    rw [chargedPhiAtShares_productiveRestriction γ m' htop' S]
    exact (congrFun hfix' S.1).le
  have heq := eq_chargedLfp_of_hasChargeFloor hflH hsH hsolved
  refine le_antisymm ((hle R).trans_eq (hzp R hR)) ?_
  have h := hlow ⟨R, hR⟩
  rw [← heq] at h
  exact h

/-- **The least fixed point at the read-off of the priced law**: the expected charge of the pricing
output at a productive rule, `⊤` elsewhere; under a charge floor, at unnormalised shares of share
scale at most one. -/
theorem chargedLfp_readOffPricedLaw (hm : G.IsUnnormalizedShares m) (hfl : G.HasChargeFloor γ)
    (hs : ∀ R, G.shareScale m R ≤ 1) :
    (∀ R, G.IsProductive R → G.chargedLfp γ (G.readOffPricedLaw γ m) R =
      G.expectedCharge γ (G.chart γ m) R) ∧
      ∀ R, ¬ G.IsProductive R → G.chargedLfp γ (G.readOffPricedLaw γ m) R = ⊤ :=
  ⟨(readOffPricedLaw_aux hm hfl hs).1, (readOffPricedLaw_aux hm hfl hs).2.1⟩

/-- **The read-off of the priced law prices the same rows**, under a charge floor, at unnormalised
shares of share scale at most one, on every countable skeleton. -/
theorem chart_readOffPricedLaw_of_hasChargeFloor (hm : G.IsUnnormalizedShares m)
    (hfl : G.HasChargeFloor γ) (hs : ∀ R, G.shareScale m R ≤ 1) :
    G.chart γ (G.readOffPricedLaw γ m) = G.chart γ m :=
  (readOffPricedLaw_aux hm hfl hs).2.2

/-- **Reading off the priced law twice changes nothing**: `rtr ∘ rtr = rtr` under a charge floor, at
unnormalised shares of share scale at most one, on every countable skeleton. -/
theorem readOffPricedLaw_readOffPricedLaw_of_hasChargeFloor (hm : G.IsUnnormalizedShares m)
    (hfl : G.HasChargeFloor γ) (hs : ∀ R, G.shareScale m R ≤ 1) :
    G.readOffPricedLaw γ (G.readOffPricedLaw γ m) = G.readOffPricedLaw γ m := by
  have h := chart_readOffPricedLaw_of_hasChargeFloor hm hfl hs
  rw [chart, chart] at h
  funext R p
  rw [readOffPricedLaw, h]
  rfl

end CountableSkeleton

end PricedGrammars
