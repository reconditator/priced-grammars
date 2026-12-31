/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.DepthUnrolled
public import PricedGrammars.Countable.FiniteRuleShareScale
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.DialDepthUnrolled
import PricedGrammars.Countable.FamilyOfALaw
import PricedGrammars.Countable.LeastFixedPoint

/-!
# A solved charge with bounded production charges is the least fixed point

Under a charge floor `c`, let `y` be a finite fixed point of the charged operator `Φ_m`, at any
shares `m` and at any share scale, whose production charges `Γ_y(p)` are at most a finite `B`. Then
`y` is the least fixed point. Put `θ = c/B`. The production charge at `κ·y` is
`κ·Γ_y(p) + (1 − κ)·γ(p)`, at least `(κ + (1 − κ)θ)·Γ_y(p)`. So `κ·y ≤ Γ̄_m` gives
`(κ + (1 − κ)θ)·y ≤ Γ̄_m`, and from `κ = 0` the factor is `1 − (1 − θ)^n` after `n` steps.

Under a charge floor and ceiling and boundedly many references per production every bounded solved
charge has bounded production charges, so there is at most one, at every share scale. The solved
charge of the dial at a share scale above the bound on the references is bounded
(`CountableSkeleton.discountedExpectedCharge_le_of_refsBoundedBy`): there the discounted expected
charge is the least fixed point at the law's shares, and the depth-unrolled copy's least fixed point
is its level-scaled vector.

## Main results

* `CountableSkeleton.eq_chargedLfp_of_prodCharge_le` — a finite fixed point with bounded production
  charges is the least fixed point, under a charge floor.
* `CountableSkeleton.IsSolvedCharge.eq_chargedLfp_of_refsBoundedBy` — a bounded solved charge is
  the least fixed point, under a charge floor and ceiling and boundedly many references per
  production.
* `CountableSkeleton.chargedLfp_lawFamily_discountedExpectedCharge_of_bounded`,
  `CountableSkeleton.chargedLfp_depthUnrolled_shareScaleReadOff_of_bounded` — under a charge floor
  and ceiling and boundedly many references per production, for a law, the discounted expected
  charge, where it is bounded, is the least fixed point at the law's shares, and its level-scaled
  vector is the least fixed point of the depth-unrolled copy.

## Modeling decisions

* **The shares are arbitrary.** The proof reads `Φ_m` only through its monotonicity and its scaling,
  so no positivity, finiteness or share scale of `m` is asked.
* **The bound is on the production charges**, not on `y`: with a charge ceiling and boundedly many
  references per production a bound on `y` gives one on the production charges
  (`CountableSkeleton.prodCharge_le_of_refsBoundedBy`).

## Scope

Nothing is said of a solved charge with unbounded production charges: above share scale one, under a
charge floor, there can be others
(`PricedGrammars.Witness.CountableSolvedChargeContinuumWitness`), and the
discounted expected charge itself can lie above the least fixed point
(`PricedGrammars.Witness.CountableDialAboveOneWitness`).

## Tags

countable skeleton, solved charge, least fixed point, uniqueness, share scale, dial, charge floor
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **One step**: at a fixed point `y` with production charges at most `B`, `θ·B` at most the charge
floor, `κ + δ = 1` and `κ·y ≤ x` at a fixed point `x`, also `(κ + δθ)·y ≤ x`. -/
theorem smul_le_of_smul_le_of_prodCharge_le {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {x y : V → ℝ≥0∞} (hx : G.chargedPhiAtShares γ m x = x)
    (hy : G.chargedPhiAtShares γ m y = y) {B θ κ δ : ℝ≥0∞}
    (hB : ∀ R (p : G.Production R), G.prodCharge γ y p ≤ B)
    (hθ : ∀ R (p : G.Production R), θ * B ≤ γ R p) (hκδ : κ + δ = 1)
    (h : κ • y ≤ x) : (κ + δ * θ) • y ≤ x := by
  set t := κ + δ * θ with ht
  rcases eq_or_ne t 0 with ht0 | ht0
  · rw [ht0, zero_smul]
    exact bot_le
  rcases eq_or_ne t ⊤ with htt | htt
  · have hκt : κ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hκδ ▸ le_self_add)
    have hδt : δ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hκδ ▸ le_add_self)
    have hθt : θ = ⊤ := by
      by_contra hθt
      exact ENNReal.add_ne_top.2 ⟨hκt, ENNReal.mul_ne_top hδt hθt⟩ (ht.symm.trans htt)
    have hp0 : ∀ R (p : G.Production R), G.prodCharge γ y p = 0 := fun R p => by
      have hB0 : B = 0 := by
        by_contra hB0
        have := hθ R p
        rw [hθt, ENNReal.top_mul hB0, top_le_iff] at this
        exact ENNReal.coe_ne_top this
      exact le_antisymm ((hB R p).trans hB0.le) bot_le
    intro R
    rw [Pi.smul_apply, smul_eq_mul]
    rcases eq_or_ne (y R) 0 with hy0 | hy0
    · rw [hy0, mul_zero]
      exact bot_le
    · have hm : ∀ p, m R p = 0 := fun p => by
        by_contra hmp
        refine hy0 ((congrFun hy R).symm.trans ?_)
        rw [chargedPhiAtShares_apply, ENNReal.inv_eq_zero]
        refine top_le_iff.1 (le_of_eq_of_le ?_ (ENNReal.le_tsum p))
        rw [hp0 R p, ENNReal.div_zero hmp]
      have hxR : x R = ⊤ := by
        rw [← congrFun hx R, chargedPhiAtShares_apply]
        simp [hm]
      rw [hxR]
      exact le_top
  have hp : ∀ R (p : G.Production R), t * G.prodCharge γ y p ≤ G.prodCharge γ (κ • y) p := by
    intro R p
    have h1 : δ * θ * G.prodCharge γ y p ≤ δ * γ R p := by
      rw [mul_assoc]
      gcongr
      exact (mul_le_mul_right (hB R p) θ).trans (hθ R p)
    have h2 : κ * G.prodCharge γ y p + δ * γ R p = G.prodCharge γ (κ • y) p := by
      have h3 : κ * ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * y S =
          ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * (κ • y) S := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Pi.smul_apply, smul_eq_mul]
        ring
      rw [prodCharge, prodCharge, mul_add, h3, add_right_comm, ← add_mul, hκδ, one_mul]
    calc t * G.prodCharge γ y p = κ * G.prodCharge γ y p + δ * θ * G.prodCharge γ y p := add_mul ..
      _ ≤ κ * G.prodCharge γ y p + δ * γ R p := by gcongr
      _ = _ := h2
  intro R
  have hle : ∑' p, m R p / G.prodCharge γ (κ • y) p ≤ t⁻¹ * ∑' p, m R p / G.prodCharge γ y p := by
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun p => ?_
    calc m R p / G.prodCharge γ (κ • y) p ≤ m R p / (t * G.prodCharge γ y p) :=
          ENNReal.div_le_div_left (hp R p) _
      _ = t⁻¹ * (m R p / G.prodCharge γ y p) := by
          rw [div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_inv (Or.inl ht0) (Or.inl htt)]
          ring
  calc (t • y) R = t * (∑' p, m R p / G.prodCharge γ y p)⁻¹ := by
        rw [Pi.smul_apply, smul_eq_mul]
        exact congrArg (t * ·) (congrFun hy R).symm
    _ = (t⁻¹ * ∑' p, m R p / G.prodCharge γ y p)⁻¹ := by
        rw [ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.mpr htt))
          (Or.inl (ENNReal.inv_ne_top.mpr ht0)), inv_inv]
    _ ≤ (∑' p, m R p / G.prodCharge γ (κ • y) p)⁻¹ := ENNReal.inv_le_inv.mpr hle
    _ = G.chargedPhiAtShares γ m (κ • y) R := rfl
    _ ≤ G.chargedPhiAtShares γ m x R := (G.chargedPhiAtShares γ m).monotone h R
    _ = x R := congrFun hx R

/-- **A finite fixed point with bounded production charges is the least fixed point**, under a
charge floor, at any shares and at any share scale. -/
theorem eq_chargedLfp_of_prodCharge_le {γ : ∀ R, G.Production R → ℝ≥0} (hγ : G.HasChargeFloor γ)
    {m : ∀ R, G.Production R → ℝ≥0∞} {y : V → ℝ≥0∞} (hfin : ∀ R, y R ≠ ⊤)
    (hy : G.chargedPhiAtShares γ m y = y) {B : ℝ≥0}
    (hB : ∀ R (p : G.Production R), G.prodCharge γ y p ≤ B) : y = G.chargedLfp γ m := by
  obtain ⟨c, hc0, hc⟩ := hγ
  set x := G.chargedLfp γ m
  have hx : G.chargedPhiAtShares γ m x = x := chargedPhiAtShares_chargedLfp γ m
  refine le_antisymm ?_ (chargedLfp_le_of_isSupersolution hy.le)
  set D : ℝ≥0 := max B c
  have hD0 : 0 < D := hc0.trans_le (le_max_right _ _)
  set θ : ℝ≥0 := c / D
  have hθ0 : 0 < θ := div_pos hc0 hD0
  have hθ1 : θ ≤ 1 := div_le_one_of_le₀ (le_max_right _ _) zero_le
  set r : ℝ≥0 := 1 - θ
  have hrθ : r + θ = 1 := tsub_add_cancel_of_le hθ1
  have hr1 : r < 1 := tsub_lt_self one_pos hθ0
  have hθD : ∀ R (p : G.Production R), (θ : ℝ≥0∞) * D ≤ γ R p := fun R p => by
    rw [← ENNReal.coe_mul, div_mul_cancel₀ _ hD0.ne']
    exact_mod_cast hc R p
  have hB' : ∀ R (p : G.Production R), G.prodCharge γ y p ≤ D := fun R p =>
    (hB R p).trans (by exact_mod_cast le_max_left B c)
  have key : ∀ n : ℕ, ∃ κ : ℝ≥0, κ + r ^ n = 1 ∧ (κ : ℝ≥0∞) • y ≤ x := by
    intro n
    induction n with
    | zero => exact ⟨0, by simp, by simp⟩
    | succ n ih =>
      obtain ⟨κ, hκ, hle⟩ := ih
      have h1 : κ + r ^ n * θ + r ^ (n + 1) = 1 := by
        rw [pow_succ, add_assoc, ← mul_add, add_comm θ r, hrθ, mul_one, hκ]
      refine ⟨κ + r ^ n * θ, h1, ?_⟩
      have := smul_le_of_smul_le_of_prodCharge_le (κ := κ) (δ := (r ^ n : ℝ≥0)) (θ := θ) hx hy hB'
        hθD (by exact_mod_cast hκ) hle
      rwa [← ENNReal.coe_mul, ← ENNReal.coe_add] at this
  intro R
  have hbound : ∀ n : ℕ, y R ≤ x R + (r : ℝ≥0∞) ^ n * y R := fun n => by
    obtain ⟨κ, hκ, hle⟩ := key n
    have h1 : (κ : ℝ≥0∞) + (r : ℝ≥0∞) ^ n = 1 := by exact_mod_cast hκ
    calc y R = κ * y R + (r : ℝ≥0∞) ^ n * y R := by rw [← add_mul, h1, one_mul]
      _ ≤ _ := by gcongr; exact hle R
  have hlim : Tendsto (fun n : ℕ => x R + (r : ℝ≥0∞) ^ n * y R) atTop (𝓝 (x R)) := by
    have h0 : Tendsto (fun n : ℕ => (r : ℝ≥0∞) ^ n) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by exact_mod_cast hr1)
    simpa using (ENNReal.Tendsto.mul_const h0 (Or.inr (hfin R))).const_add (x R)
  exact ge_of_tendsto' hlim hbound

/-- With a charge ceiling and boundedly many references per production, a bounded vector has bounded
production charges. -/
theorem prodCharge_le_of_refsBoundedBy {bd : ℕ} (hbd : G.RefsBoundedBy bd)
    {γ : ∀ R, G.Production R → ℝ≥0} {C : ℝ≥0} (hC : ∀ R p, γ R p ≤ C) {y : V → ℝ≥0∞} {b : ℝ≥0∞}
    (hb : ∀ R, y R ≤ b) (R : V) (p : G.Production R) : G.prodCharge γ y p ≤ C + bd * b := by
  have h1 : ((∑ S ∈ (G.mult R p).support, G.mult R p S : ℕ) : ℝ≥0∞) ≤ bd := by
    exact_mod_cast hbd R p
  calc G.prodCharge γ y p
      ≤ C + ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * b := by
        rw [prodCharge]
        gcongr with S
        · exact_mod_cast hC R p
        · exact hb S
    _ ≤ C + bd * b := by
        rw [← Finset.sum_mul, ← Nat.cast_sum]
        gcongr

/-- **A bounded solved charge is the least fixed point**, at any shares and any share scale, under a
charge floor, a charge ceiling and boundedly many references per production. -/
theorem IsSolvedCharge.eq_chargedLfp_of_refsBoundedBy {bd : ℕ} (hbd : G.RefsBoundedBy bd)
    {γ : ∀ R, G.Production R → ℝ≥0} (hγ : G.HasChargeFloor γ) {C : ℝ≥0} (hC : ∀ R p, γ R p ≤ C)
    {m : ∀ R, G.Production R → ℝ≥0∞} {y : V → ℝ≥0∞} (hy : G.IsSolvedCharge γ m y)
    (hb : (⨆ R, y R) ≠ ⊤) : y = G.chargedLfp γ m := by
  have hBt : (C : ℝ≥0∞) + bd * (⨆ R, y R) ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hb⟩
  refine eq_chargedLfp_of_prodCharge_le hγ hy.ne_top hy.fixed
    (B := ((C : ℝ≥0∞) + bd * (⨆ R, y R)).toNNReal) fun R p => ?_
  rw [ENNReal.coe_toNNReal hBt]
  exact prodCharge_le_of_refsBoundedBy hbd hC (le_iSup y) R p

/-- **The dial's solved charge is the least fixed point where it is bounded**: under a charge floor
and ceiling and boundedly many references per production, for a law, at a share scale
`𝔰 ∈ (0, ∞)` with `sup Γ̄^{γ,𝔰}_Q < ∞`, the least fixed point at the shares of the law at
`Γ̄^{γ,𝔰}_Q` is `Γ̄^{γ,𝔰}_Q`. -/
theorem chargedLfp_lawFamily_discountedExpectedCharge_of_bounded {bd : ℕ}
    (hbd : G.RefsBoundedBy bd) {γ : ∀ R, G.Production R → ℝ≥0} (hγ : G.HasChargeFloor γ) {C : ℝ≥0}
    (hC : ∀ R p, γ R p ≤ C) (Q : G.ProperLaw) {s : ℝ≥0∞} (hst : s ≠ ⊤)
    (hb : (⨆ R, G.discountedExpectedCharge γ Q.rows s R) ≠ ⊤) :
    G.chargedLfp γ (G.lawFamily γ Q (G.discountedExpectedCharge γ Q.rows s)) =
      G.discountedExpectedCharge γ Q.rows s := by
  have hpos := hγ.hasPerRuleChargeFloor.isPositiveCharge
  have hfin : ∀ R, G.discountedExpectedCharge γ Q.rows s R ≠ ⊤ := fun R =>
    ne_top_of_le_ne_top hb (le_iSup (G.discountedExpectedCharge γ Q.rows s) R)
  have hsol : G.IsSolvedCharge γ (G.lawFamily γ Q (G.discountedExpectedCharge γ Q.rows s))
      (G.discountedExpectedCharge γ Q.rows s) :=
    ⟨discountedExpectedCharge_pos hpos Q hst, hfin, chargedPhiAtShares_lawFamily hpos Q hfin⟩
  exact (hsol.eq_chargedLfp_of_refsBoundedBy hbd hγ hC hb).symm

/-- **On the depth-unrolled copy the least fixed point is the level-scaled discounted expected
charge** under a charge floor and ceiling and boundedly many references per production, for a law,
at a share scale `𝔰 ∈ (0, ∞)`, `𝔰 > 1` included, with `sup Γ̄^{γ,𝔰}_Q < ∞`. -/
theorem chargedLfp_depthUnrolled_shareScaleReadOff_of_bounded {bd : ℕ}
    (hbd : G.RefsBoundedBy bd) {γ : ∀ R, G.Production R → ℝ≥0} (hγ : G.HasChargeFloor γ) {C : ℝ≥0}
    (hC : ∀ R p, γ R p ≤ C) (Q : G.ProperLaw) {s : ℝ≥0} (hs0 : s ≠ 0)
    (hb : (⨆ R, G.discountedExpectedCharge γ Q.rows s R) ≠ ⊤) (R : V) (k : ℕ) :
    G.depthUnrolled.chargedLfp (G.depthUnrolledCharge γ s)
        (G.depthUnrolledRows (G.shareScaleReadOff γ s Q)) (R, k) =
      (s : ℝ≥0∞)⁻¹ ^ k * G.discountedExpectedCharge γ Q.rows s R := by
  rw [chargedLfp_depthUnrolled γ hs0, smul_shareScaleReadOff (ENNReal.coe_ne_zero.mpr hs0)
    ENNReal.coe_ne_top Q,
    chargedLfp_lawFamily_discountedExpectedCharge_of_bounded hbd hγ hC Q ENNReal.coe_ne_top hb]

end CountableSkeleton

end PricedGrammars

end
