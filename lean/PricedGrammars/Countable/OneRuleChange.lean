/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ShareTransferMonotonicity
import PricedGrammars.Countable.ProfileSelfCompensation
import PricedGrammars.Countable.RuleCutSolvedChargeCorrespondence
import PricedGrammars.Countable.RuleTruncationCertificates

/-!
# A change at one rule: the solved charge moves most there

Two pricings of one countable skeleton whose charges and shares agree at every rule but `R` have
least fixed points `Γ̄` and `Γ̄′` whose growth `Γ̄′/Γ̄` is extreme at `R`: a rule `T ≠ R` feels the
change only through its references, and the pricing map grows at most linearly along rays. No
positive rule floor, no tangent margin, no bound on the solved charges and no finiteness of the
rule set enters. Two consequences are drawn at unnormalised shares where `Γ̄` is a solved charge.

* **One charge lowered.** With the charge of one production `p` of `R` lowered to a positive value,
  the proportional fall is largest at `R`, strictly at every rule with a production of positive
  charge; every rival of positive charge is drawn less, and `p` more when there is one.
* **A share transfer at `R`.** Toward the cheaper production, the same comparisons. Toward the
  dearer production, the solved charge does not fall at any rule and rises at `R`; where it stays
  finite at `R` the proportional growth is largest at `R`, the receiver is drawn more, the giver
  less, and every other production of positive charge more.

## Main results

* `CountableSkeleton.chargedLfp_le_smul_of_eq_off` — `Γ̄′(R) ≤ c·Γ̄(R)` with `1 ≤ c < ∞` gives
  `Γ̄′ ≤ c·Γ̄` at every rule, for two pricings equal at every rule but `R`; any charges, any shares.
* `CountableSkeleton.smul_chargedLfp_le_of_eq_off` — `a·Γ̄(R) ≤ Γ̄′(R)` with `a ≤ 1` gives
  `a·Γ̄ ≤ Γ̄′` at every rule, in the same setting.
* `CountableSkeleton.mul_chargedLfp_le_of_charge_lt_of_isSolvedCharge`,
  `CountableSkeleton.div_lt_div_of_charge_lt_of_isSolvedCharge`,
  `CountableSkeleton.pricingOutput_lt_of_charge_lt_of_isSolvedCharge` — one charge lowered.
* `CountableSkeleton.IsShareTransfer.div_mul_le_of_isSolvedCharge`,
  `CountableSkeleton.IsShareTransfer.div_lt_div_of_isSolvedCharge`,
  `CountableSkeleton.IsShareTransfer.pricingOutput_of_isSolvedCharge` — the transfer toward the
  cheaper production.
* `CountableSkeleton.IsShareTransfer.le_and_lt_of_dearer`,
  `CountableSkeleton.IsShareTransfer.div_lt_div_of_dearer`,
  `CountableSkeleton.IsShareTransfer.pricingOutput_of_dearer` — the transfer toward the dearer
  production.

## Modeling decisions

* The first two statements ask that the two pricing maps agree at every vector at the rules other
  than `R`; equal charges and shares there give it.
* Growths are quotients in `[0, ∞]`; they are the real ones where a solved charge is the
  denominator.

## Scope

* The uniform gap of the growths, which the tangent margin measures, is
  `CountableSkeleton.chargedLfp_div_sub_mul_le_of_charge_lt`; here the comparison at `T ≠ R` is
  strict and carries no uniform gap.
* Toward the dearer production finiteness of the new least fixed point at `R` is not claimed; the
  comparisons of growths and of outputs assume it.

## Tags

countable skeleton, solved charge, self-compensation, share transfer, pricing output
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ γ' : ∀ R, G.Production R → ℝ≥0}
  {m m' : ∀ R, G.Production R → ℝ≥0∞} {R : V}

/-! ### Two pricings that agree at every rule but one -/

/-- **The change at one rule bounds the change everywhere, from above**: when two pricing maps agree
at every rule but `R` and `Γ̄′(R) ≤ c·Γ̄(R)` for some `1 ≤ c < ∞`, then `Γ̄′ ≤ c·Γ̄` at every
rule. -/
theorem chargedLfp_le_smul_of_eq_off
    (hoff : ∀ T, T ≠ R → ∀ x, G.chargedPhiAtShares γ' m' x T = G.chargedPhiAtShares γ m x T)
    {c : ℝ≥0∞} (hc : 1 ≤ c) (hct : c ≠ ⊤)
    (hR : G.chargedLfp γ' m' R ≤ c * G.chargedLfp γ m R) :
    G.chargedLfp γ' m' ≤ c • G.chargedLfp γ m := by
  set w : V → ℝ≥0∞ := G.chargedLfp γ' m' ⊓ c • G.chargedLfp γ m with hw
  have hsup : G.IsSupersolution γ' m' w := by
    intro T
    have h1 : G.chargedPhiAtShares γ' m' w T ≤ G.chargedLfp γ' m' T :=
      ((G.chargedPhiAtShares γ' m').monotone inf_le_left T).trans
        (congrFun (chargedPhiAtShares_chargedLfp γ' m') T).le
    by_cases hT : T = R
    · subst hT
      exact h1.trans (le_inf le_rfl hR)
    · refine le_inf h1 ?_
      rw [hoff T hT]
      calc G.chargedPhiAtShares γ m w T ≤ G.chargedPhiAtShares γ m (c • G.chargedLfp γ m) T :=
            (G.chargedPhiAtShares γ m).monotone inf_le_right T
        _ ≤ (c • G.chargedPhiAtShares γ m (G.chargedLfp γ m)) T :=
            chargedPhiAtShares_smul_le_smul γ m hc hct _ T
        _ = (c • G.chargedLfp γ m) T := by rw [chargedPhiAtShares_chargedLfp]
  exact (chargedLfp_le_of_isSupersolution hsup).trans inf_le_right

/-- **The change at one rule bounds the change everywhere, from below**: when two pricing maps agree
at every rule but `R` and `a·Γ̄(R) ≤ Γ̄′(R)` for some `a ≤ 1`, then `a·Γ̄ ≤ Γ̄′` at every rule. -/
theorem smul_chargedLfp_le_of_eq_off
    (hoff : ∀ T, T ≠ R → ∀ x, G.chargedPhiAtShares γ' m' x T = G.chargedPhiAtShares γ m x T)
    {a : ℝ≥0∞} (ha : a ≤ 1) (hR : a * G.chargedLfp γ m R ≤ G.chargedLfp γ' m' R) :
    a • G.chargedLfp γ m ≤ G.chargedLfp γ' m' := by
  rcases eq_or_ne a 0 with rfl | ha0
  · intro S; simp
  have hat : a ≠ ⊤ := (ha.trans_lt ENNReal.one_lt_top).ne
  have h := chargedLfp_le_smul_of_eq_off (γ := γ') (γ' := γ) (m := m') (m' := m)
    (fun T hT x => (hoff T hT x).symm) (c := a⁻¹) (ENNReal.one_le_inv.mpr ha)
    (ENNReal.inv_ne_top.mpr ha0) (by
      calc G.chargedLfp γ m R = a⁻¹ * (a * G.chargedLfp γ m R) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel ha0 hat, one_mul]
        _ ≤ a⁻¹ * G.chargedLfp γ' m' R := mul_le_mul' le_rfl hR)
  intro S
  calc a * G.chargedLfp γ m S ≤ a * (a⁻¹ * G.chargedLfp γ' m' S) := mul_le_mul' le_rfl (h S)
    _ = G.chargedLfp γ' m' S := by rw [← mul_assoc, ENNReal.mul_inv_cancel ha0 hat, one_mul]

/-- **Below the old solved charge, strictly off the changed rule**: when two pricing maps agree at
every rule but `R`, the shares are unnormalised, `Γ̄` is a solved charge and `0 < Γ̄′(R) < Γ̄(R)`
with `Γ̄′` finite at every rule, the growth at a rule `T ≠ R` with a production of positive charge
is strictly above the growth at `R`. -/
theorem div_lt_div_of_eq_off
    (hoff : ∀ T, T ≠ R → ∀ x, G.chargedPhiAtShares γ' m' x T = G.chargedPhiAtShares γ m x T)
    (hm : G.IsUnnormalizedShares m) (hx : G.IsSolvedCharge γ m (G.chargedLfp γ m))
    (hpos : 0 < G.chargedLfp γ' m' R) (hlt : G.chargedLfp γ' m' R < G.chargedLfp γ m R)
    (hfin : ∀ S, G.chargedLfp γ' m' S ≠ ⊤) {T : V} (hT : T ≠ R)
    (hγT : ∃ q : G.Production T, 0 < γ T q) :
    G.chargedLfp γ' m' R / G.chargedLfp γ m R < G.chargedLfp γ' m' T / G.chargedLfp γ m T := by
  set Γ := G.chargedLfp γ m
  set Γ' := G.chargedLfp γ' m'
  obtain ⟨q, hq⟩ := hγT
  set a : ℝ≥0∞ := Γ' R / Γ R with ha
  have ha0 : a ≠ 0 := (ENNReal.div_pos hpos.ne' (hx.ne_top R)).ne'
  have ha1 : a < 1 := by
    rw [ha, ENNReal.div_lt_iff (Or.inl (hx.pos R).ne') (Or.inl (hx.ne_top R)), one_mul]
    exact hlt
  have hat : a ≠ ⊤ := ne_top_of_lt ha1
  have hle : a • Γ ≤ Γ' := smul_chargedLfp_le_of_eq_off hoff ha1.le
    (by rw [ha, ENNReal.div_mul_cancel (hx.pos R).ne' (hx.ne_top R)])
  have hfixT : G.chargedPhiAtShares γ m Γ' T = Γ' T := by
    rw [← hoff T hT]; exact congrFun (chargedPhiAtShares_chargedLfp γ' m') T
  have hpT : 0 < Γ' T := lt_of_lt_of_le (ENNReal.mul_pos ha0 (hx.pos T).ne') (hle T)
  have hC1 : (1 : ℝ≥0) < (a⁻¹).toNNReal := by
    rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal (ENNReal.inv_ne_top.mpr ha0)]
    exact ENNReal.one_lt_inv.mpr ha1
  have hCe : (((a⁻¹).toNNReal : ℝ≥0) : ℝ≥0∞) = a⁻¹ :=
    ENNReal.coe_toNNReal (ENNReal.inv_ne_top.mpr ha0)
  have hkey : Γ T < a⁻¹ * Γ' T := by
    calc Γ T = G.chargedPhiAtShares γ m Γ T := (congrFun hx.fixed T).symm
      _ ≤ G.chargedPhiAtShares γ m ((((a⁻¹).toNNReal : ℝ≥0) : ℝ≥0∞) • Γ') T := by
          refine (G.chargedPhiAtShares γ m).monotone (fun S => ?_) T
          rw [hCe, Pi.smul_apply, smul_eq_mul]
          calc Γ S = a⁻¹ * (a * Γ S) := by
                rw [← mul_assoc, ENNReal.inv_mul_cancel ha0 hat, one_mul]
            _ ≤ a⁻¹ * Γ' S := mul_le_mul' le_rfl (hle S)
      _ < ((a⁻¹).toNNReal : ℝ≥0) * G.chargedPhiAtShares γ m Γ' T :=
          chargedPhiAtShares_smul_lt hm hfin hC1 hq (hfixT ▸ hpT)
      _ = a⁻¹ * Γ' T := by rw [hCe, hfixT]
  rw [ENNReal.lt_div_iff_mul_lt (Or.inl (hx.pos T).ne') (Or.inl (hx.ne_top T))]
  calc a * Γ T < a * (a⁻¹ * Γ' T) := ENNReal.mul_lt_mul_right ha0 hat hkey
    _ = Γ' T := by rw [← mul_assoc, ENNReal.mul_inv_cancel ha0 hat, one_mul]

/-- **Above the old solved charge, strictly off the changed rule**: when two pricing maps agree at
every rule but `R`, the shares are unnormalised, `Γ̄` is a solved charge and
`Γ̄(R) < Γ̄′(R) < ∞`, the growth at a rule `T ≠ R` with a production of positive charge is strictly
below the growth at `R`. -/
theorem div_lt_div_of_eq_off_of_lt
    (hoff : ∀ T, T ≠ R → ∀ x, G.chargedPhiAtShares γ' m' x T = G.chargedPhiAtShares γ m x T)
    (hm : G.IsUnnormalizedShares m) (hx : G.IsSolvedCharge γ m (G.chargedLfp γ m))
    (hlt : G.chargedLfp γ m R < G.chargedLfp γ' m' R) (hfin : G.chargedLfp γ' m' R ≠ ⊤)
    {T : V} (hT : T ≠ R) (hγT : ∃ q : G.Production T, 0 < γ T q) :
    G.chargedLfp γ' m' T / G.chargedLfp γ m T < G.chargedLfp γ' m' R / G.chargedLfp γ m R := by
  set Γ := G.chargedLfp γ m
  set Γ' := G.chargedLfp γ' m'
  obtain ⟨q, hq⟩ := hγT
  set c : ℝ≥0∞ := Γ' R / Γ R with hc
  have hct : c ≠ ⊤ := ENNReal.div_ne_top hfin (hx.pos R).ne'
  have hc1 : 1 < c := by
    rw [hc, ENNReal.lt_div_iff_mul_lt (Or.inl (hx.pos R).ne') (Or.inl (hx.ne_top R)), one_mul]
    exact hlt
  have hle : Γ' ≤ c • Γ := chargedLfp_le_smul_of_eq_off hoff hc1.le hct
    (by rw [hc, ENNReal.div_mul_cancel (hx.pos R).ne' (hx.ne_top R)])
  have hCe : ((c.toNNReal : ℝ≥0) : ℝ≥0∞) = c := ENNReal.coe_toNNReal hct
  have hC1 : (1 : ℝ≥0) < c.toNNReal := by rw [← ENNReal.coe_lt_coe, hCe]; exact hc1
  rw [ENNReal.div_lt_iff (Or.inl (hx.pos T).ne') (Or.inl (hx.ne_top T))]
  calc Γ' T = G.chargedPhiAtShares γ m Γ' T := by
        rw [← hoff T hT]; exact (congrFun (chargedPhiAtShares_chargedLfp γ' m') T).symm
    _ ≤ G.chargedPhiAtShares γ m (((c.toNNReal : ℝ≥0) : ℝ≥0∞) • Γ) T := by
        rw [hCe]; exact (G.chargedPhiAtShares γ m).monotone hle T
    _ < (c.toNNReal : ℝ≥0) * G.chargedPhiAtShares γ m Γ T :=
        chargedPhiAtShares_smul_lt hm hx.ne_top hC1 hq
          ((congrFun hx.fixed T).symm ▸ hx.pos T)
    _ = c * Γ T := by rw [hCe, congrFun hx.fixed T]

/-! ### One charge lowered -/

/-- The pricing maps of two charges that agree at every rule but `R` agree there. -/
theorem chargedPhiAtShares_eq_of_charge_eq (hT : ∀ T, T ≠ R → ∀ q, γ' T q = γ T q) :
    ∀ T, T ≠ R → ∀ x, G.chargedPhiAtShares γ' m x T = G.chargedPhiAtShares γ m x T :=
  fun T hTR x => by
    simp only [chargedPhiAtShares_apply, prodCharge, hT T hTR]

/-- **One charge lowered: the fall is largest at its rule**, with no tangent margin: at
unnormalised shares, where `Γ̄` is a solved charge and the charge of one production `p` of `R` is
lowered to a positive value, `0 < Γ̄′(R)/Γ̄(R) < 1` and `(Γ̄′(R)/Γ̄(R))·Γ̄ ≤ Γ̄′` at every rule. -/
theorem mul_chargedLfp_le_of_charge_lt_of_isSolvedCharge (hm : G.IsUnnormalizedShares m)
    {p : G.Production R} (hT : ∀ T, T ≠ R → ∀ q, γ' T q = γ T q)
    (hR : ∀ q, q ≠ p → γ' R q = γ R q) (hlt : γ' R p < γ R p) (hpos' : 0 < γ' R p)
    (hx : G.IsSolvedCharge γ m (G.chargedLfp γ m)) :
    0 < G.chargedLfp γ' m R / G.chargedLfp γ m R ∧
      G.chargedLfp γ' m R / G.chargedLfp γ m R < 1 ∧
      ∀ S, G.chargedLfp γ' m R / G.chargedLfp γ m R * G.chargedLfp γ m S ≤
        G.chargedLfp γ' m S := by
  have hle : ∀ T q, γ' T q ≤ γ T q := fun T q => by
    by_cases hTR : T = R
    · subst hTR
      by_cases hq : q = p
      · subst hq; exact hlt.le
      · exact (hR q hq).le
    · exact (hT T hTR q).le
  have hlt' := chargedLfp_lt_of_charge_lt hle hm hlt hx.ne_top (hx.pos R)
  have hpos : 0 < G.chargedLfp γ' m R := by
    refine lt_of_lt_of_le ?_ ((smul_chargedLfp_le_of_charge_le m hT hR hlt.le hpos').1 R)
    exact ENNReal.mul_pos (ENNReal.coe_ne_zero.mpr (div_pos hpos' (hpos'.trans hlt)).ne')
      (hx.pos R).ne'
  have h1 : G.chargedLfp γ' m R / G.chargedLfp γ m R < 1 := by
    rw [ENNReal.div_lt_iff (Or.inl (hx.pos R).ne') (Or.inl (hx.ne_top R)), one_mul]
    exact hlt'
  exact ⟨ENNReal.div_pos hpos.ne' (hx.ne_top R), h1,
    smul_chargedLfp_le_of_eq_off (chargedPhiAtShares_eq_of_charge_eq hT) h1.le
      (by rw [ENNReal.div_mul_cancel (hx.pos R).ne' (hx.ne_top R)])⟩

/-- **One charge lowered: strictly largest at its rule**, with no tangent margin: at unnormalised
shares, where `Γ̄` is a solved charge and the charge of one production `p` of `R` is lowered to a
positive value, `Γ̄′(R)/Γ̄(R) < Γ̄′(T)/Γ̄(T)` at every rule `T ≠ R` with a production of positive
charge. -/
theorem div_lt_div_of_charge_lt_of_isSolvedCharge (hm : G.IsUnnormalizedShares m)
    {p : G.Production R} (hT : ∀ T, T ≠ R → ∀ q, γ' T q = γ T q)
    (hR : ∀ q, q ≠ p → γ' R q = γ R q) (hlt : γ' R p < γ R p) (hpos' : 0 < γ' R p)
    (hx : G.IsSolvedCharge γ m (G.chargedLfp γ m)) {T : V} (hTR : T ≠ R)
    (hγT : ∃ q : G.Production T, 0 < γ T q) :
    G.chargedLfp γ' m R / G.chargedLfp γ m R < G.chargedLfp γ' m T / G.chargedLfp γ m T := by
  obtain ⟨h0, h1, -⟩ := mul_chargedLfp_le_of_charge_lt_of_isSolvedCharge hm hT hR hlt hpos' hx
  have hbr := (smul_chargedLfp_le_of_charge_le m hT hR hlt.le hpos').2
  refine div_lt_div_of_eq_off (chargedPhiAtShares_eq_of_charge_eq hT) hm hx ?_ ?_
    (fun S => ne_top_of_le_ne_top (hx.ne_top S) (hbr S)) hTR hγT
  · by_contra h
    rw [not_lt, nonpos_iff_eq_zero] at h
    simp [h] at h0
  · rwa [ENNReal.div_lt_iff (Or.inl (hx.pos R).ne') (Or.inl (hx.ne_top R)), one_mul] at h1

/-- **One charge lowered: the drawn productions**, with no tangent margin: at unnormalised shares,
where `Γ̄` is a solved charge and the charge of one production `p` of `R` is lowered to a positive
value, every rival `q ≠ p` of positive charge is drawn less, and `p` is drawn more when some rival
has positive charge. -/
theorem pricingOutput_lt_of_charge_lt_of_isSolvedCharge (hm : G.IsUnnormalizedShares m)
    {p : G.Production R} (hT : ∀ T, T ≠ R → ∀ q, γ' T q = γ T q)
    (hR : ∀ q, q ≠ p → γ' R q = γ R q) (hlt : γ' R p < γ R p) (hpos' : 0 < γ' R p)
    (hx : G.IsSolvedCharge γ m (G.chargedLfp γ m)) :
    (∀ q : G.Production R, q ≠ p → 0 < γ R q →
      G.pricingOutput γ' m (G.chargedLfp γ' m) R q < G.pricingOutput γ m (G.chargedLfp γ m) R q) ∧
    ∀ q₀ : G.Production R, q₀ ≠ p → 0 < γ R q₀ →
      G.pricingOutput γ m (G.chargedLfp γ m) R p <
        G.pricingOutput γ' m (G.chargedLfp γ' m) R p := by
  obtain ⟨hc0, hc1, hcx⟩ := mul_chargedLfp_le_of_charge_lt_of_isSolvedCharge hm hT hR hlt hpos' hx
  have hbr := (smul_chargedLfp_le_of_charge_le m hT hR hlt.le hpos').2
  set x := G.chargedLfp γ m
  set x' := G.chargedLfp γ' m
  have hcR : x' R = x' R / x R * x R := by
    rw [ENNReal.div_mul_cancel (hx.pos R).ne' (hx.ne_top R)]
  have hx'pos : 0 < x' R := by
    rw [hcR]; exact ENNReal.mul_pos hc0.ne' (hx.pos R).ne'
  have hx't : x' R ≠ ⊤ := ne_top_of_le_ne_top (hx.ne_top R) (hbr R)
  have hriv : ∀ q : G.Production R, q ≠ p → 0 < γ R q →
      G.pricingOutput γ' m x' R q < G.pricingOutput γ m x R q := fun q hqp hγq =>
    pricingOutput_lt_of_mul_le hc1 hcx hx.ne_top (hx.pos R) hcR (hR q hqp) hγq (hm R q).1 (hm R q).2
  refine ⟨hriv, fun q₀ hq₀ hγq₀ => ?_⟩
  have hfix' := congrFun (chargedPhiAtShares_chargedLfp γ' m) R
  by_contra hcon
  have hle : ∀ s, G.pricingOutput γ' m x' R s ≤ G.pricingOutput γ m x R s := fun s => by
    by_cases hsp : s = p
    · subst hsp; exact not_lt.mp hcon
    · exact pricingOutput_le_of_mul_le hc0 hc1.le hcx hx.ne_top hcR (hR s hsp)
        (prodCharge_ne_zero_of_fixed (hm R s).1.ne' (hx.pos R) (congrFun hx.fixed R))
  have hlt' := ENNReal.tsum_lt_tsum (i := q₀) (by
      rw [tsum_pricingOutput hx'pos hx't hfix']
      exact ENNReal.one_ne_top) hle (hriv q₀ hq₀ hγq₀)
  rw [tsum_pricingOutput hx'pos hx't hfix',
    tsum_pricingOutput (hx.pos R) (hx.ne_top R) (congrFun hx.fixed R)] at hlt'
  exact lt_irrefl 1 hlt'

/-! ### A share transfer -/

namespace IsShareTransfer

variable {p q : G.Production R} {δ : ℝ≥0∞}

/-- **A share transfer keeps the solved charge positive at its rule**: at unnormalised shares,
where `Γ̄(R) > 0`, also `Γ̄′(R) > 0`; at every charge. -/
theorem chargedLfp_pos (h : G.IsShareTransfer m m' p q δ) (hm : G.IsUnnormalizedShares m)
    {γ : ∀ R, G.Production R → ℝ≥0} (hpos : 0 < G.chargedLfp γ m R) :
    0 < G.chargedLfp γ m' R := by
  by_contra h0
  rw [not_lt, nonpos_iff_eq_zero] at h0
  have hδt : δ ≠ ⊤ := ne_top_of_lt h.lt_giver
  have hK : ∀ r, m' R r ≤ (1 + δ / m R p) * m R r := fun r => by
    rw [add_mul, one_mul]
    by_cases hrp : r = p
    · subst hrp
      rw [h.receiver, ENNReal.div_mul_cancel (hm R r).1.ne' (hm R r).2]
    · by_cases hrq : r = q
      · subst hrq
        rw [h.giver]; exact tsub_le_self.trans le_self_add
      · rw [h.rival_eq r hrp hrq]; exact le_self_add
  have hKt : 1 + δ / m R p ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.div_ne_top hδt (hm R p).1.ne'⟩
  set x' := G.chargedLfp γ m'
  have hR0 : G.chargedPhiAtShares γ m x' R = 0 := by
    have hfix' : G.chargedPhiAtShares γ m' x' R = x' R :=
      congrFun (chargedPhiAtShares_chargedLfp γ m') R
    rw [h0, chargedPhiAtShares_apply, ENNReal.inv_eq_zero] at hfix'
    rw [chargedPhiAtShares_apply, ENNReal.inv_eq_zero]
    by_contra hne
    refine ENNReal.mul_ne_top hKt hne (top_le_iff.mp ?_)
    rw [← hfix', ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun r => ?_
    rw [← mul_div_assoc]
    exact ENNReal.div_le_div_right (hK r) _
  have hsup : G.IsSupersolution γ m x' := fun T => by
    by_cases hT : T = R
    · subst hT; rw [hR0]; exact bot_le
    · rw [← h.chargedPhiAtShares_of_ne hT]
      exact (congrFun (chargedPhiAtShares_chargedLfp γ m') T).le
  have := chargedLfp_le_of_isSupersolution hsup R
  rw [h0] at this
  exact hpos.ne' (le_antisymm this bot_le)

/-- **The transfer toward the cheaper production: the fall is largest at its rule**, with no tangent
margin and no lower bound assumed: at unnormalised shares, where `Γ̄` is a solved charge at which
the receiver `p` is cheaper than the giver `q`, `0 < Γ̄′(R)/Γ̄(R) < 1`,
`(Γ̄′(R)/Γ̄(R))·Γ̄ ≤ Γ̄′` at every rule, and `Γ̄′` is finite. -/
theorem div_mul_le_of_isSolvedCharge (h : G.IsShareTransfer m m' p q δ)
    (hm : G.IsUnnormalizedShares m) {γ : ∀ R, G.Production R → ℝ≥0}
    (hx : G.IsSolvedCharge γ m (G.chargedLfp γ m))
    (hlt : G.prodCharge γ (G.chargedLfp γ m) p < G.prodCharge γ (G.chargedLfp γ m) q) :
    0 < G.chargedLfp γ m' R / G.chargedLfp γ m R ∧
      G.chargedLfp γ m' R / G.chargedLfp γ m R < 1 ∧
      (∀ S, G.chargedLfp γ m' R / G.chargedLfp γ m R * G.chargedLfp γ m S ≤
        G.chargedLfp γ m' S) ∧
      ∀ S, G.chargedLfp γ m' S ≠ ⊤ := by
  obtain ⟨hle, hltR⟩ := h.chargedLfp_lt hx hlt
  have h1 : G.chargedLfp γ m' R / G.chargedLfp γ m R < 1 := by
    rw [ENNReal.div_lt_iff (Or.inl (hx.pos R).ne') (Or.inl (hx.ne_top R)), one_mul]
    exact hltR
  exact ⟨ENNReal.div_pos (h.chargedLfp_pos hm (hx.pos R)).ne' (hx.ne_top R), h1,
    smul_chargedLfp_le_of_eq_off (fun _ hT x => h.chargedPhiAtShares_of_ne hT γ x) h1.le
      (by rw [ENNReal.div_mul_cancel (hx.pos R).ne' (hx.ne_top R)]),
    fun S => ne_top_of_le_ne_top (hx.ne_top S) (hle S)⟩

/-- **The transfer toward the cheaper production: the fall is strictly largest at its rule**: at
unnormalised shares, where `Γ̄` is a solved charge at which the receiver is cheaper than the giver,
`Γ̄′(R)/Γ̄(R) < Γ̄′(T)/Γ̄(T)` at every rule `T ≠ R` with a production of positive charge. -/
theorem div_lt_div_of_isSolvedCharge (h : G.IsShareTransfer m m' p q δ)
    (hm : G.IsUnnormalizedShares m) {γ : ∀ R, G.Production R → ℝ≥0}
    (hx : G.IsSolvedCharge γ m (G.chargedLfp γ m))
    (hlt : G.prodCharge γ (G.chargedLfp γ m) p < G.prodCharge γ (G.chargedLfp γ m) q)
    {T : V} (hT : T ≠ R) (hγT : ∃ q : G.Production T, 0 < γ T q) :
    G.chargedLfp γ m' R / G.chargedLfp γ m R < G.chargedLfp γ m' T / G.chargedLfp γ m T :=
  div_lt_div_of_eq_off (fun _ hT x => h.chargedPhiAtShares_of_ne hT γ x) hm hx
    (h.chargedLfp_pos hm (hx.pos R)) (h.chargedLfp_lt hx hlt).2
    (h.div_mul_le_of_isSolvedCharge hm hx hlt).2.2.2 hT hγT

/-- **The transfer toward the cheaper production: the drawn productions**, at unnormalised shares,
where `Γ̄` is a solved charge at which the receiver is cheaper than the giver: the receiver is drawn
more, the giver less, and every other production of `R` of positive charge less. -/
theorem pricingOutput_of_isSolvedCharge (h : G.IsShareTransfer m m' p q δ)
    (hm : G.IsUnnormalizedShares m) {γ : ∀ R, G.Production R → ℝ≥0}
    (hx : G.IsSolvedCharge γ m (G.chargedLfp γ m))
    (hlt : G.prodCharge γ (G.chargedLfp γ m) p < G.prodCharge γ (G.chargedLfp γ m) q) :
    G.pricingOutput γ m (G.chargedLfp γ m) R p < G.pricingOutput γ m' (G.chargedLfp γ m') R p ∧
      G.pricingOutput γ m' (G.chargedLfp γ m') R q < G.pricingOutput γ m (G.chargedLfp γ m) R q ∧
      ∀ s : G.Production R, s ≠ p → s ≠ q → 0 < γ R s →
        G.pricingOutput γ m' (G.chargedLfp γ m') R s <
          G.pricingOutput γ m (G.chargedLfp γ m) R s := by
  obtain ⟨hc0, hc1, hcx, hx't⟩ := h.div_mul_le_of_isSolvedCharge hm hx hlt
  set x := G.chargedLfp γ m
  set x' := G.chargedLfp γ m'
  have hcR : x' R = x' R / x R * x R := by
    rw [ENNReal.div_mul_cancel (hx.pos R).ne' (hx.ne_top R)]
  have hx'pos : 0 < x' R := h.chargedLfp_pos hm (hx.pos R)
  have hfix' := congrFun (chargedPhiAtShares_chargedLfp γ m') R
  have h0 : ∀ s, G.prodCharge γ x s ≠ 0 := fun s =>
    prodCharge_ne_zero_of_fixed (hm R s).1.ne' (hx.pos R) (congrFun hx.fixed R)
  have hle0 : ∀ s, m R s * x' R / G.prodCharge γ x' s ≤ G.pricingOutput γ m x R s := fun s => by
    rw [← pricingOutput_apply]
    exact pricingOutput_le_of_mul_le (γ' := γ) hc0 hc1.le hcx hx.ne_top hcR rfl (h0 s)
  have hgiver : G.pricingOutput γ m' x' R q < G.pricingOutput γ m x R q := by
    refine lt_of_lt_of_le ?_ (hle0 q)
    have hq0' : G.prodCharge γ x' q ≠ 0 := prodCharge_ne_zero_of_fixed
      (by rw [h.giver]; exact (tsub_pos_of_lt h.lt_giver).ne') hx'pos hfix'
    have hqt' : G.prodCharge γ x' q ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top,
      ENNReal.sum_ne_top.mpr fun S _ => ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hx't S)⟩
    rw [pricingOutput_apply, h.giver]
    simp only [div_eq_mul_inv]
    refine ENNReal.mul_lt_mul_left (ENNReal.inv_ne_zero.mpr hqt') (ENNReal.inv_ne_top.mpr hq0') ?_
    exact ENNReal.mul_lt_mul_left hx'pos.ne' (hx't R)
      (ENNReal.sub_lt_self (hm R q).2 (hm R q).1.ne' h.pos.ne')
  refine ⟨?_, hgiver, fun s hsp hsq hγs => ?_⟩
  · by_contra hcon
    have hle : ∀ s, G.pricingOutput γ m' x' R s ≤ G.pricingOutput γ m x R s := fun s => by
      by_cases hsp : s = p
      · subst hsp; exact not_lt.mp hcon
      · by_cases hsq : s = q
        · subst hsq; exact hgiver.le
        · rw [pricingOutput_apply, h.rival_eq s hsp hsq]; exact hle0 s
    have hlt' := ENNReal.tsum_lt_tsum (i := q) (by
        rw [tsum_pricingOutput hx'pos (hx't R) hfix']
        exact ENNReal.one_ne_top) hle hgiver
    rw [tsum_pricingOutput hx'pos (hx't R) hfix',
      tsum_pricingOutput (hx.pos R) (hx.ne_top R) (congrFun hx.fixed R)] at hlt'
    exact lt_irrefl 1 hlt'
  · rw [pricingOutput_apply, h.rival_eq s hsp hsq, ← pricingOutput_apply]
    exact pricingOutput_lt_of_mul_le (γ' := γ) hc1 hcx hx.ne_top (hx.pos R) hcR rfl hγs
      (hm R s).1 (hm R s).2

/-- **The transfer toward the dearer production raises the solved charge**: on every countable
skeleton, at unnormalised shares, where `Γ̄` is a solved charge at which the receiver `p` is dearer
than the giver `q`, `Γ̄ ≤ Γ̄′` at every rule and `Γ̄(R) < Γ̄′(R)`, the value `∞` allowed for
`Γ̄′`. -/
theorem le_and_lt_of_dearer (h : G.IsShareTransfer m m' p q δ)
    (hm : G.IsUnnormalizedShares m) {γ : ∀ R, G.Production R → ℝ≥0}
    (hx : G.IsSolvedCharge γ m (G.chargedLfp γ m))
    (hlt : G.prodCharge γ (G.chargedLfp γ m) q < G.prodCharge γ (G.chargedLfp γ m) p) :
    G.chargedLfp γ m ≤ G.chargedLfp γ m' ∧ G.chargedLfp γ m R < G.chargedLfp γ m' R := by
  set x := G.chargedLfp γ m
  set x' := G.chargedLfp γ m'
  have hoff : ∀ T, T ≠ R → ∀ y, G.chargedPhiAtShares γ m' y T = G.chargedPhiAtShares γ m y T :=
    fun T hT y => h.chargedPhiAtShares_of_ne hT γ y
  have hfixR := congrFun hx.fixed R
  have hup : x R < G.chargedPhiAtShares γ m' x R := by
    conv_lhs => rw [← hfixR]
    refine h.chargedPhiAtShares_lt_of_lt hlt
      (prodCharge_ne_zero_of_fixed (hm R q).1.ne' (hx.pos R) hfixR) fun htop => ?_
    rw [chargedPhiAtShares_apply, htop, ENNReal.inv_top] at hfixR
    exact (hx.pos R).ne hfixR
  have hR : x R < x' R := by
    by_contra hcon
    rw [not_lt] at hcon
    set a : ℝ≥0∞ := x' R / x R with ha
    have ha1 : a ≤ 1 := ENNReal.div_le_of_le_mul (by rwa [one_mul])
    have ha0 : a ≠ 0 := (ENNReal.div_pos (h.chargedLfp_pos hm (hx.pos R)).ne' (hx.ne_top R)).ne'
    have hat : a ≠ ⊤ := (ha1.trans_lt ENNReal.one_lt_top).ne
    have haR : a * x R = x' R := by
      rw [ha, ENNReal.div_mul_cancel (hx.pos R).ne' (hx.ne_top R)]
    have hle : a • x ≤ x' := smul_chargedLfp_le_of_eq_off hoff ha1 haR.le
    have : x' R < x' R := by
      calc x' R = a * x R := haR.symm
        _ < a * G.chargedPhiAtShares γ m' x R := ENNReal.mul_lt_mul_right ha0 hat hup
        _ ≤ G.chargedPhiAtShares γ m' (a • x) R := mul_chargedPhiAtShares_le_smul γ m' ha1 x R
        _ ≤ G.chargedPhiAtShares γ m' x' R := (G.chargedPhiAtShares γ m').monotone hle R
        _ = x' R := congrFun (chargedPhiAtShares_chargedLfp γ m') R
    exact lt_irrefl _ this
  refine ⟨?_, hR⟩
  have := smul_chargedLfp_le_of_eq_off (a := 1) hoff le_rfl (by rw [one_mul]; exact hR.le)
  rwa [one_smul] at this

/-- **The transfer toward the dearer production: the growth is largest at its rule**: at
unnormalised shares, where `Γ̄` is a solved charge at which the receiver is dearer than the giver
and `Γ̄′(R)` is finite, `Γ̄′ ≤ (Γ̄′(R)/Γ̄(R))·Γ̄` at every rule, `Γ̄′` is finite, and the growth at
a rule `T ≠ R` with a production of positive charge is strictly below the growth at `R`. -/
theorem div_lt_div_of_dearer (h : G.IsShareTransfer m m' p q δ)
    (hm : G.IsUnnormalizedShares m) {γ : ∀ R, G.Production R → ℝ≥0}
    (hx : G.IsSolvedCharge γ m (G.chargedLfp γ m))
    (hlt : G.prodCharge γ (G.chargedLfp γ m) q < G.prodCharge γ (G.chargedLfp γ m) p)
    (hfin : G.chargedLfp γ m' R ≠ ⊤) :
    (∀ S, G.chargedLfp γ m' S ≤
        G.chargedLfp γ m' R / G.chargedLfp γ m R * G.chargedLfp γ m S) ∧
      (∀ S, G.chargedLfp γ m' S ≠ ⊤) ∧
      ∀ T, T ≠ R → (∃ q : G.Production T, 0 < γ T q) →
        G.chargedLfp γ m' T / G.chargedLfp γ m T < G.chargedLfp γ m' R / G.chargedLfp γ m R := by
  have hoff : ∀ T, T ≠ R → ∀ y, G.chargedPhiAtShares γ m' y T = G.chargedPhiAtShares γ m y T :=
    fun T hT y => h.chargedPhiAtShares_of_ne hT γ y
  have hR := (h.le_and_lt_of_dearer hm hx hlt).2
  have hct := ENNReal.div_ne_top hfin (hx.pos R).ne'
  have hc1 : 1 ≤ G.chargedLfp γ m' R / G.chargedLfp γ m R :=
    (ENNReal.le_div_iff_mul_le (Or.inl (hx.pos R).ne') (Or.inl (hx.ne_top R))).mpr
      (by rw [one_mul]; exact hR.le)
  have hle := chargedLfp_le_smul_of_eq_off hoff hc1 hct
    (by rw [ENNReal.div_mul_cancel (hx.pos R).ne' (hx.ne_top R)])
  exact ⟨hle, fun S => ne_top_of_le_ne_top (ENNReal.mul_ne_top hct (hx.ne_top S)) (hle S),
    fun T hT hγT => div_lt_div_of_eq_off_of_lt hoff hm hx hR hfin hT hγT⟩

/-- **The transfer toward the dearer production: the drawn productions**: at unnormalised shares,
where `Γ̄` is a solved charge at which the receiver is dearer than the giver and `Γ̄′(R)` is finite,
the receiver is drawn more, the giver less, and every other production of `R` of positive charge
more. -/
theorem pricingOutput_of_dearer (h : G.IsShareTransfer m m' p q δ)
    (hm : G.IsUnnormalizedShares m) {γ : ∀ R, G.Production R → ℝ≥0}
    (hx : G.IsSolvedCharge γ m (G.chargedLfp γ m))
    (hlt : G.prodCharge γ (G.chargedLfp γ m) q < G.prodCharge γ (G.chargedLfp γ m) p)
    (hfin : G.chargedLfp γ m' R ≠ ⊤) :
    G.pricingOutput γ m (G.chargedLfp γ m) R p < G.pricingOutput γ m' (G.chargedLfp γ m') R p ∧
      G.pricingOutput γ m' (G.chargedLfp γ m') R q < G.pricingOutput γ m (G.chargedLfp γ m) R q ∧
      ∀ s : G.Production R, s ≠ p → s ≠ q → 0 < γ R s →
        G.pricingOutput γ m (G.chargedLfp γ m) R s <
          G.pricingOutput γ m' (G.chargedLfp γ m') R s := by
  obtain ⟨hcx, hx't, -⟩ := h.div_lt_div_of_dearer hm hx hlt hfin
  have hR := (h.le_and_lt_of_dearer hm hx hlt).2
  set x := G.chargedLfp γ m
  set x' := G.chargedLfp γ m'
  set c : ℝ≥0∞ := x' R / x R with hc
  have hct : c ≠ ⊤ := ENNReal.div_ne_top hfin (hx.pos R).ne'
  have hc1 : 1 < c := by
    rw [hc, ENNReal.lt_div_iff_mul_lt (Or.inl (hx.pos R).ne') (Or.inl (hx.ne_top R)), one_mul]
    exact hR
  have hc0 : c ≠ 0 := (zero_lt_one.trans hc1).ne'
  have hcR : x' R = c * x R := by
    rw [hc, ENNReal.div_mul_cancel (hx.pos R).ne' (hx.ne_top R)]
  have hx'pos : 0 < x' R := (hx.pos R).trans hR
  have hfix := congrFun hx.fixed R
  have hfix' := congrFun (chargedPhiAtShares_chargedLfp γ m') R
  have h0 : ∀ s, G.prodCharge γ x s ≠ 0 := fun s =>
    prodCharge_ne_zero_of_fixed (hm R s).1.ne' (hx.pos R) hfix
  have hinv : c⁻¹ • x' ≤ x := fun S => by
    calc c⁻¹ * x' S ≤ c⁻¹ * (c * x S) := mul_le_mul' le_rfl (hcx S)
      _ = x S := by rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hct, one_mul]
  have hcRi : x R = c⁻¹ * x' R := by
    rw [hcR, ← mul_assoc, ENNReal.inv_mul_cancel hc0 hct, one_mul]
  have hci0 : 0 < c⁻¹ := ENNReal.inv_pos.mpr hct
  have hci1 : c⁻¹ < 1 := ENNReal.inv_lt_one.mpr hc1
  have hm' := h.isUnnormalizedShares hm
  have h0' : ∀ s, G.prodCharge γ x' s ≠ 0 := fun s =>
    prodCharge_ne_zero_of_fixed (hm' R s).1.ne' hx'pos hfix'
  -- the share `m` read at the new solved charge is drawn at least as much as at the old one
  have hge : ∀ s, G.pricingOutput γ m x R s ≤ m R s * x' R / G.prodCharge γ x' s := fun s => by
    rw [← pricingOutput_apply]
    exact pricingOutput_le_of_mul_le (γ' := γ) (m := m) hci0 hci1.le hinv hx't hcRi rfl
      (h0' s)
  have hrecv : G.pricingOutput γ m x R p < G.pricingOutput γ m' x' R p := by
    refine lt_of_le_of_lt (hge p) ?_
    have hpt' : G.prodCharge γ x' p ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top,
      ENNReal.sum_ne_top.mpr fun S _ => ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hx't S)⟩
    rw [pricingOutput_apply, h.receiver]
    simp only [div_eq_mul_inv]
    refine ENNReal.mul_lt_mul_left (ENNReal.inv_ne_zero.mpr hpt')
      (ENNReal.inv_ne_top.mpr (h0' p)) ?_
    exact ENNReal.mul_lt_mul_left hx'pos.ne' hfin
      (ENNReal.lt_add_right (hm R p).2 h.pos.ne')
  refine ⟨hrecv, ?_, fun s hsp hsq hγs => ?_⟩
  · by_contra hcon
    have hle : ∀ s, G.pricingOutput γ m x R s ≤ G.pricingOutput γ m' x' R s := fun s => by
      by_cases hsp : s = p
      · subst hsp; exact hrecv.le
      · by_cases hsq : s = q
        · subst hsq; exact not_lt.mp hcon
        · rw [pricingOutput_apply (m := m'), h.rival_eq s hsp hsq]; exact hge s
    have hlt' := ENNReal.tsum_lt_tsum (i := p) (by
        rw [tsum_pricingOutput (hx.pos R) (hx.ne_top R) hfix]
        exact ENNReal.one_ne_top) hle hrecv
    rw [tsum_pricingOutput hx'pos hfin hfix',
      tsum_pricingOutput (hx.pos R) (hx.ne_top R) hfix] at hlt'
    exact lt_irrefl 1 hlt'
  · rw [pricingOutput_apply (m := m'), h.rival_eq s hsp hsq, ← pricingOutput_apply]
    exact pricingOutput_lt_of_mul_le (γ' := γ) hci1 hinv hx't hx'pos hcRi rfl hγs
      (hm R s).1 (hm R s).2

end IsShareTransfer

end CountableSkeleton

end PricedGrammars
