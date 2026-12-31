/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.RuleCutSolvedChargeCorrespondence
import PricedGrammars.Countable.ProfileSelfCompensation

/-!
# The solved charges of a grammar and of its rule cut correspond at every charge

At unnormalised shares, under uniform cut-output bounds finite at every rule that tend to one along
the rules, the solved charges of a grammar and those of its rule cut are in order-preserving
correspondence, each solved charge below its partner and agreeing with it at infinity.
`CountableSkeleton.keptSharesSolvedChargeOrderIso` proves it at a positive charge, where a partner
is found by its agreement at infinity. At a charge with zeros agreement at infinity no longer picks
the partner. The least solved charge of the rule cut above a solved charge of the grammar still
does, and its inverse is the greatest solved charge of the grammar below one of the rule cut.

Two solved charges of one system with a bound tending to one between them, if they differ, have
their largest ratio on a finite set of rules that is closed under references and references itself.
A cut-output bound falls along references, so it is constant on a part of that set, and there the
cut drops nothing: the two systems coincide there and could not have moved the value.

## Main results

* `CountableSkeleton.exists_orderIso_keptShares_of_cutOutputBounds` — at every charge and
  unnormalised shares, under uniform cut-output bounds finite at every rule and tending to one along
  the rules, an order isomorphism from the solved charges of the grammar onto those of the rule cut,
  each solved charge at most its partner and agreeing with it at infinity.

## Modeling decisions

* The partner is the least vector above a solved charge that the rule cut's operator does not raise,
  and in the other direction the greatest vector below that the grammar's operator does not lower.

## Scope

* At a charge with zeros the isomorphism is one that pairs by agreement at infinity, not the only
  one (`CountableSkeleton.ZeroChargeUniquenessWitness.witness_doublingOnly_ruleCut_pairing_fails`).

## Tags

countable skeleton, rule cut, solved charge, order isomorphism, agreement at infinity
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞}

/-- **Two solved charges with a bound tending to one between them differ on a closed finite set**:
for solved charges `u ≤ w ≤ θ·u` at finite shares, `θ` tending to one along the rules, with
`u ≠ w`, some finite nonempty set `F` of rules has `u < w` on it, holds every rule that a
production of positive share of one of its rules references, and at each of its rules has such a
production with a reference. -/
theorem IsSolvedCharge.exists_finite_closed_of_ne (hmt : ∀ R p, m R p ≠ ⊤) {u w θ : V → ℝ≥0∞}
    (hu : G.IsSolvedCharge γ m u) (hw : G.IsSolvedCharge γ m w) (huw : u ≤ w)
    (hwu : ∀ R, w R ≤ θ R * u R) (hθ : Tendsto θ cofinite (𝓝 1)) (hne : u ≠ w) :
    ∃ F : Set V, F.Finite ∧ F.Nonempty ∧ (∀ R ∈ F, u R < w R) ∧
      (∀ R ∈ F, ∀ p, m R p ≠ 0 → ∀ S, G.mult R p S ≠ 0 → S ∈ F) ∧
      ∀ R ∈ F, ∃ p S, m R p ≠ 0 ∧ G.mult R p S ≠ 0 := by
  classical
  have hrt : ∀ R, w R / u R ≠ ⊤ := fun R => ENNReal.div_ne_top (hw.ne_top R) (hu.pos R).ne'
  have hrw : ∀ R, w R / u R * u R = w R := fun R =>
    ENNReal.div_mul_cancel (hu.pos R).ne' (hu.ne_top R)
  obtain ⟨R₀, hR₀⟩ : ∃ R, u R < w R := by
    by_contra h
    push Not at h
    exact hne (le_antisymm huw h)
  have h1 : 1 < w R₀ / u R₀ := by
    rwa [ENNReal.lt_div_iff_mul_lt (Or.inl (hu.pos R₀).ne') (Or.inl (hu.ne_top R₀)), one_mul]
  -- only finitely many rules have a ratio at least that at `R₀`, so the largest ratio is attained
  have hfin : {R | w R₀ / u R₀ ≤ w R / u R}.Finite := by
    have hev : ∀ᶠ R in cofinite, θ R < w R₀ / u R₀ := hθ.eventually (gt_mem_nhds h1)
    refine (eventually_cofinite.mp hev).subset fun R hR => ?_
    rw [Set.mem_ofPred_eq, not_lt]
    refine le_trans hR ?_
    rw [ENNReal.div_le_iff (hu.pos R).ne' (hu.ne_top R)]
    exact hwu R
  obtain ⟨R₁, hR₁, hmax⟩ := Set.exists_max_image _ (fun R => w R / u R) hfin
    ⟨R₀, le_refl (w R₀ / u R₀)⟩
  set M : ℝ≥0∞ := w R₁ / u R₁ with hM
  have hM1 : 1 < M := h1.trans_le hR₁
  have hMt : M ≠ ⊤ := hrt R₁
  have hall : ∀ R, w R ≤ M * u R := fun R => by
    rw [← ENNReal.div_le_iff (hu.pos R).ne' (hu.ne_top R)]
    by_cases hR : w R₀ / u R₀ ≤ w R / u R
    · exact hmax R hR
    · exact (not_le.mp hR).le.trans hR₁
  -- at a rule of largest ratio every production of positive share is free and passes the ratio on
  have hstep : ∀ R, w R = M * u R → ∀ p, m R p ≠ 0 →
      G.prodCharge γ w p = M * G.prodCharge γ u p := by
    intro R hR p hp
    have hsumle : ∀ p : G.Production R, G.prodCharge γ w p ≤ M * G.prodCharge γ u p := fun p => by
      rw [prodCharge, prodCharge, mul_add, Finset.mul_sum]
      refine add_le_add (le_mul_of_one_le_left bot_le hM1.le) (Finset.sum_le_sum fun S _ => ?_)
      rw [mul_left_comm]
      exact mul_le_mul' le_rfl (hall S)
    by_contra hcon
    have hlt := lt_of_le_of_ne (hsumle p) hcon
    have hut : ∀ p : G.Production R, G.prodCharge γ u p ≠ ⊤ := fun p =>
      ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, ENNReal.sum_ne_top.mpr fun S _ =>
        ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hu.ne_top S)⟩
    have hfu := congrFun hu.fixed R
    have hfw := congrFun hw.fixed R
    rw [chargedPhiAtShares_apply] at hfu hfw
    have hsu : ∑' p, m R p / G.prodCharge γ u p = (u R)⁻¹ := by rw [← hfu, inv_inv]
    have hsw : ∑' p, m R p / G.prodCharge γ w p = (w R)⁻¹ := by rw [← hfw, inv_inv]
    have hsM : ∑' p, m R p / (M * G.prodCharge γ u p) = (w R)⁻¹ := by
      rw [hR, ENNReal.mul_inv (Or.inl (zero_lt_one.trans hM1).ne') (Or.inl hMt), ← hsu,
        ← ENNReal.tsum_mul_left]
      refine tsum_congr fun p => ?_
      rw [div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_inv
        (Or.inl (zero_lt_one.trans hM1).ne') (Or.inl hMt)]
      ring
    have := ENNReal.tsum_lt_tsum (i := p) (by rw [hsM]; exact ENNReal.inv_ne_top.mpr (hw.pos R).ne')
      (fun p => ENNReal.div_le_div_left (hsumle p) _)
      (by
        simp only [div_eq_mul_inv]
        exact ENNReal.mul_lt_mul_right hp (hmt R p) (ENNReal.inv_lt_inv.mpr hlt))
    rw [hsM, hsw] at this
    exact lt_irrefl _ this
  have hdetail : ∀ R, w R = M * u R → ∀ p, m R p ≠ 0 →
      (γ R p : ℝ≥0∞) = 0 ∧ ∀ S, G.mult R p S ≠ 0 → w S = M * u S := by
    intro R hR p hp
    have h := hstep R hR p hp
    rw [prodCharge, prodCharge, mul_add, Finset.mul_sum] at h
    have hB : ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * w S ≤
        ∑ S ∈ (G.mult R p).support, M * ((G.mult R p S : ℝ≥0∞) * u S) :=
      Finset.sum_le_sum fun S _ => by
        rw [mul_left_comm]; exact mul_le_mul' le_rfl (hall S)
    have hBt : ∑ S ∈ (G.mult R p).support, M * ((G.mult R p S : ℝ≥0∞) * u S) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun S _ => ENNReal.mul_ne_top hMt
        (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hu.ne_top S))
    have hγ0 : (γ R p : ℝ≥0∞) = 0 := by
      by_contra hγ
      have hlt : (γ R p : ℝ≥0∞) < M * γ R p := by
        calc (γ R p : ℝ≥0∞) = 1 * γ R p := (one_mul _).symm
          _ < M * γ R p := ENNReal.mul_lt_mul_left hγ ENNReal.coe_ne_top hM1
      exact h.not_lt (ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top hBt hB) hlt hB)
    refine ⟨hγ0, fun S hS => ?_⟩
    rw [hγ0, zero_add, mul_zero, zero_add] at h
    by_contra hneS
    have hltS : w S < M * u S := lt_of_le_of_ne (hall S) hneS
    have hSs : S ∈ (G.mult R p).support := Finsupp.mem_support_iff.mpr hS
    refine h.not_lt ?_
    rw [← Finset.add_sum_erase _ _ hSs, ← Finset.add_sum_erase _ _ hSs]
    refine ENNReal.add_lt_add_of_lt_of_le ?_ ?_ (Finset.sum_le_sum fun S _ => ?_)
    · exact ENNReal.sum_ne_top.mpr fun S _ =>
        ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hw.ne_top S)
    · rw [mul_left_comm M]
      exact ENNReal.mul_lt_mul_right (Nat.cast_ne_zero.mpr hS) (ENNReal.natCast_ne_top _) hltS
    · rw [mul_left_comm M]; exact mul_le_mul' le_rfl (hall S)
  refine ⟨{R | w R = M * u R}, hfin.subset fun R hR => ?_, ⟨R₁, ?_⟩, fun R hR => ?_,
    fun R hR p hp S hS => (hdetail R hR p hp).2 S hS, fun R hR => ?_⟩
  · rw [Set.mem_ofPred_eq] at hR ⊢
    rw [hR, ENNReal.mul_div_cancel_right (hu.pos R).ne' (hu.ne_top R)]
    exact hR₁
  · rw [Set.mem_ofPred_eq, hM, hrw]
  · rw [Set.mem_ofPred_eq] at hR
    rw [hR]
    calc u R = 1 * u R := (one_mul _).symm
      _ < M * u R := ENNReal.mul_lt_mul_left (hu.pos R).ne' (hu.ne_top R) hM1
  · by_contra hcon
    push Not at hcon
    have hfu := congrFun hu.fixed R
    have hsum : ∃ p, m R p ≠ 0 := by
      by_contra h
      push Not at h
      rw [chargedPhiAtShares_apply] at hfu
      simp only [h, ENNReal.zero_div, tsum_zero, ENNReal.inv_zero] at hfu
      exact hu.ne_top R hfu.symm
    obtain ⟨p, hp⟩ := hsum
    have h0 : G.prodCharge γ u p = 0 := by
      rw [prodCharge, (hdetail R hR p hp).1, zero_add]
      refine Finset.sum_eq_zero fun S hS => ?_
      exact absurd (hcon p S hp) (Finsupp.mem_support_iff.mp hS)
    exact prodCharge_ne_zero_of_fixed hp (hu.pos R) hfu h0

/-! ### The two partners -/

variable (G γ m) in
/-- **The partner in the rule cut**: the least vector above `x` that the rule cut's operator does
not raise. -/
def cutPartner (A : ∀ R, Set (G.Production R)) (x : V → ℝ≥0∞) : V → ℝ≥0∞ :=
  sInf {z | x ≤ z ∧ G.chargedPhiAtShares γ (G.keptShares m A) z ≤ z}

variable (G γ m) in
/-- **The partner in the grammar**: the greatest vector below `y` that the grammar's operator does
not lower. -/
def grammarPartner (y : V → ℝ≥0∞) : V → ℝ≥0∞ :=
  sSup {z | z ≤ y ∧ z ≤ G.chargedPhiAtShares γ m z}

variable {A : ∀ R, Set (G.Production R)} {x y : V → ℝ≥0∞}

/-- The grammar's operator lies below the rule cut's. -/
theorem chargedPhiAtShares_le_chargedPhiAtShares_keptShares (z : V → ℝ≥0∞) :
    G.chargedPhiAtShares γ m z ≤ G.chargedPhiAtShares γ (G.keptShares m A) z := fun R => by
  rw [chargedPhiAtShares_apply, chargedPhiAtShares_apply]
  exact ENNReal.inv_le_inv.mpr (ENNReal.tsum_le_tsum fun p =>
    ENNReal.div_le_div_right (keptShares_le m A R p) _)

/-- The partner in the rule cut lies above, and is a fixed point of the rule cut's operator. Here
`x` is a fixed point of the grammar's operator. -/
theorem le_cutPartner_and_fixed (hx : G.chargedPhiAtShares γ m x = x) :
    x ≤ cutPartner G γ m A x ∧ G.chargedPhiAtShares γ (G.keptShares m A)
      (cutPartner G γ m A x) = cutPartner G γ m A x := by
  have h1 : x ≤ cutPartner G γ m A x := le_sInf fun z hz => hz.1
  have h2 : G.chargedPhiAtShares γ (G.keptShares m A) (cutPartner G γ m A x) ≤
      cutPartner G γ m A x := le_sInf fun z hz =>
    ((G.chargedPhiAtShares γ (G.keptShares m A)).monotone (sInf_le hz)).trans hz.2
  refine ⟨h1, le_antisymm h2 (sInf_le ⟨?_, (G.chargedPhiAtShares γ _).monotone h2⟩)⟩
  calc x = G.chargedPhiAtShares γ m x := hx.symm
    _ ≤ G.chargedPhiAtShares γ (G.keptShares m A) x :=
        chargedPhiAtShares_le_chargedPhiAtShares_keptShares x
    _ ≤ _ := (G.chargedPhiAtShares γ _).monotone h1

/-- The partner in the grammar lies below, and is a fixed point of the grammar's operator. Here `y`
is a fixed point of the rule cut's operator. -/
theorem grammarPartner_le_and_fixed
    (hy : G.chargedPhiAtShares γ (G.keptShares m A) y = y) :
    grammarPartner G γ m y ≤ y ∧
      G.chargedPhiAtShares γ m (grammarPartner G γ m y) = grammarPartner G γ m y := by
  have h1 : grammarPartner G γ m y ≤ y := sSup_le fun z hz => hz.1
  have h2 : grammarPartner G γ m y ≤ G.chargedPhiAtShares γ m (grammarPartner G γ m y) :=
    sSup_le fun z hz => hz.2.trans ((G.chargedPhiAtShares γ m).monotone (le_sSup hz))
  refine ⟨h1, le_antisymm (le_sSup ⟨?_, (G.chargedPhiAtShares γ m).monotone h2⟩) h2⟩
  calc G.chargedPhiAtShares γ m (grammarPartner G γ m y) ≤ G.chargedPhiAtShares γ m y :=
        (G.chargedPhiAtShares γ m).monotone h1
    _ ≤ G.chargedPhiAtShares γ (G.keptShares m A) y :=
        chargedPhiAtShares_le_chargedPhiAtShares_keptShares y
    _ = y := hy

/-- The partner in the rule cut is a solved charge of the cut grammar between `x`
(`CountableSkeleton.le_cutPartner_and_fixed`) and `θ·x`. Here `x` is a solved charge of the grammar
and `θ`, finite at every rule, an upper cut-output bound at `x`. -/
theorem IsSolvedCharge.cutPartner {θ : V → ℝ≥0∞} (hx : G.IsSolvedCharge γ m x)
    (hθt : ∀ R, θ R ≠ ⊤) (h : G.IsUpperCutOutputBound γ m A x θ) :
    G.IsSolvedCharge γ (G.keptShares m A) (cutPartner G γ m A x) ∧
      ∀ R, CountableSkeleton.cutPartner G γ m A x R ≤ θ R * x R := by
  obtain ⟨z, hz, hxz, hzx⟩ := exists_isSolvedCharge_keptShares_of_isUpperCutOutputBound hx hθt h
  have hle : CountableSkeleton.cutPartner G γ m A x ≤ z := sInf_le ⟨hxz, hz.fixed.le⟩
  obtain ⟨h1, h2⟩ := le_cutPartner_and_fixed (A := A) hx.fixed
  exact ⟨⟨fun R => (hx.pos R).trans_le (h1 R), fun R => ne_top_of_le_ne_top (hz.ne_top R) (hle R),
    h2⟩, fun R => (hle R).trans (hzx R)⟩

/-- The partner in the grammar is a solved charge below `y`
(`CountableSkeleton.grammarPartner_le_and_fixed`), and `y` is at most `θ` times it. Here the shares
`m` are unnormalised, `y` is a solved charge of the cut grammar and `θ`, finite at every rule, a
lower cut-output bound at `y`. -/
theorem IsSolvedCharge.grammarPartner {θ : V → ℝ≥0∞} (hm : G.IsUnnormalizedShares m)
    (hy : G.IsSolvedCharge γ (G.keptShares m A) y) (hθt : ∀ R, θ R ≠ ⊤)
    (h : G.IsLowerCutOutputBound γ m A y θ) :
    G.IsSolvedCharge γ m (grammarPartner G γ m y) ∧
      ∀ R, y R ≤ θ R * CountableSkeleton.grammarPartner G γ m y R := by
  obtain ⟨z, hz, hyz, hzy⟩ := exists_isSolvedCharge_of_isLowerCutOutputBound hm hy hθt h
  have hle : z ≤ CountableSkeleton.grammarPartner G γ m y := le_sSup ⟨hzy, hz.fixed.ge⟩
  obtain ⟨h1, h2⟩ := grammarPartner_le_and_fixed hy.fixed
  exact ⟨⟨fun R => (hz.pos R).trans_le (hle R), fun R => ne_top_of_le_ne_top (hy.ne_top R) (h1 R),
    h2⟩, fun R => (hyz R).trans (mul_le_mul' le_rfl (hle R))⟩

/-- On a finite nonempty set of rules a vector takes its least value. -/
theorem exists_min_on_finite {F : Set V} (hF : F.Finite) (hne : F.Nonempty) (θ : V → ℝ≥0∞) :
    ∃ R₀ ∈ F, ∀ R ∈ F, θ R₀ ≤ θ R :=
  Set.exists_min_image F θ hF hne

/-- **The partner in the rule cut determines the solved charge of the grammar**: two solved charges
`x ≤ x'` of the grammar, the second at most the partner of the first in the rule cut, are equal, at
unnormalised shares, under an upper cut-output bound at `x`, finite and tending to one along the
rules. -/
theorem IsSolvedCharge.eq_of_cutPartner_eq (hm : G.IsUnnormalizedShares m) {x' θ : V → ℝ≥0∞}
    (hx : G.IsSolvedCharge γ m x) (hx' : G.IsSolvedCharge γ m x') (hxx : x ≤ x')
    (hθt : ∀ R, θ R ≠ ⊤) (hθ : Tendsto θ cofinite (𝓝 1)) (h : G.IsUpperCutOutputBound γ m A x θ)
    (hle : x' ≤ CountableSkeleton.cutPartner G γ m A x) : x = x' := by
  classical
  by_contra hne
  obtain ⟨F, hF, hFne, hlt, hcl, href⟩ := hx.exists_finite_closed_of_ne (fun R p => (hm R p).2) hx'
    hxx (fun R => (hle R).trans ((hx.cutPartner hθt h).2 R)) hθ hne
  obtain ⟨R₀, hR₀, hmin⟩ := exists_min_on_finite hF hFne θ
  set F₀ : Set V := {R | R ∈ F ∧ θ R = θ R₀}
  have hxt : ∀ {R} (p : G.Production R), G.prodCharge γ x p ≠ ⊤ := fun p =>
    ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, ENNReal.sum_ne_top.mpr fun S _ =>
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hx.ne_top S)⟩
  -- on `F₀` nothing is dropped, and references stay in `F₀`
  have hkeep : ∀ R ∈ F₀, (∀ p, p ∈ A R) ∧ ∀ (p : G.Production R) S, G.mult R p S ≠ 0 → S ∈ F₀ := by
    rintro R ⟨hRF, hRθ⟩
    have hθ0 : θ R ≠ 0 := fun h0 => by
      have := (h R).1
      rw [h0, zero_mul] at this
      exact absurd this (by simp)
    have hle1 : ∀ c : ℝ≥0∞, θ R * (1 - c) ≤ θ R := fun c =>
      mul_le_of_le_one_right bot_le tsub_le_self
    have hstay : ∀ (p : G.Production R) S, G.mult R p S ≠ 0 → S ∈ F₀ := fun p S hS =>
      have hSF := hcl R hRF p (hm R p).1.ne' S hS
      ⟨hSF, le_antisymm (((h R).2 S ⟨p, hS⟩).trans ((hle1 _).trans hRθ.le)) (hmin S hSF)⟩
    refine ⟨fun p => ?_, hstay⟩
    obtain ⟨p₁, S, -, hS⟩ := href R hRF
    have h2 := (h R).2 S ⟨p₁, hS⟩
    rw [(hstay p₁ S hS).2, ← hRθ] at h2
    have h0 : ∑' p, (A R)ᶜ.indicator (G.pricingOutput γ m x R) p = 0 := by
      by_contra hc
      refine absurd h2 (not_le.mpr ?_)
      calc θ R * (1 - _) < θ R * 1 := ENNReal.mul_lt_mul_right hθ0 (hθt R)
            (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hc)
        _ = θ R := mul_one _
    by_contra hp
    have := ENNReal.tsum_eq_zero.mp h0 p
    rw [Set.indicator_of_mem (by exact hp), pricingOutput_apply, ENNReal.div_eq_zero_iff] at this
    rcases this with h3 | h3
    · exact mul_ne_zero (hm R p).1.ne' (hx.pos R).ne' h3
    · exact hxt p h3
  -- the vector equal to `x` on `F₀` and to the partner off it is not raised by the rule cut
  set z : V → ℝ≥0∞ := F₀.piecewise x (CountableSkeleton.cutPartner G γ m A x) with hz
  obtain ⟨hxp, hfix⟩ := le_cutPartner_and_fixed (A := A) hx.fixed
  have hzle : z ≤ CountableSkeleton.cutPartner G γ m A x := fun R => by
    by_cases hR : R ∈ F₀
    · rw [hz, Set.piecewise_eq_of_mem _ _ _ hR]; exact hxp R
    · rw [hz, Set.piecewise_eq_of_notMem _ _ _ hR]
  have hmem : CountableSkeleton.cutPartner G γ m A x ≤ z := by
    refine sInf_le ⟨fun R => ?_, fun R => ?_⟩
    · by_cases hR : R ∈ F₀
      · rw [hz, Set.piecewise_eq_of_mem _ _ _ hR]
      · rw [hz, Set.piecewise_eq_of_notMem _ _ _ hR]; exact hxp R
    · by_cases hR : R ∈ F₀
      · rw [hz, Set.piecewise_eq_of_mem _ _ _ hR, ← hz]
        refine le_of_eq ?_
        conv_rhs => rw [← congrFun hx.fixed R]
        rw [chargedPhiAtShares_apply, chargedPhiAtShares_apply]
        congr 1
        refine tsum_congr fun p => ?_
        rw [keptShares_apply, Set.indicator_of_mem ((hkeep R hR).1 p)]
        congr 1
        rw [prodCharge, prodCharge]
        congr 1
        refine Finset.sum_congr rfl fun S hS => ?_
        rw [hz, Set.piecewise_eq_of_mem _ _ _
          ((hkeep R hR).2 p S (Finsupp.mem_support_iff.mp hS))]
      · rw [hz, Set.piecewise_eq_of_notMem _ _ _ hR, ← hz]
        exact ((G.chargedPhiAtShares γ _).monotone hzle R).trans (congrFun hfix R).le
  have := hmem R₀
  rw [hz, Set.piecewise_eq_of_mem _ _ _ (show R₀ ∈ F₀ from ⟨hR₀, rfl⟩)] at this
  exact absurd ((hle R₀).trans this) (not_le.mpr (hlt R₀ hR₀))

/-- **The partner in the grammar determines the solved charge of the rule cut**: two solved charges
`y' ≤ y` of the rule cut, the first above the partner of the second in the grammar, are equal, at
unnormalised shares, under a lower cut-output bound at each, finite and tending to one along the
rules. -/
theorem IsSolvedCharge.eq_of_grammarPartner_le (hm : G.IsUnnormalizedShares m)
    {y' θ : V → ℝ≥0∞} (hy' : G.IsSolvedCharge γ (G.keptShares m A) y')
    (hy : G.IsSolvedCharge γ (G.keptShares m A) y) (hyy : y' ≤ y) (hθt : ∀ R, θ R ≠ ⊤)
    (hθ : Tendsto θ cofinite (𝓝 1)) (h : G.IsLowerCutOutputBound γ m A y θ)
    (h' : G.IsLowerCutOutputBound γ m A y' θ)
    (hle : CountableSkeleton.grammarPartner G γ m y ≤ y') : y' = y := by
  classical
  by_contra hne
  obtain ⟨F, hF, hFne, hlt, hcl, href⟩ := hy'.exists_finite_closed_of_ne
    (fun R p => ne_top_of_le_ne_top (hm R p).2 (keptShares_le m A R p)) hy hyy
    (fun R => ((hy.grammarPartner hm hθt h).2 R).trans (mul_le_mul' le_rfl (hle R))) hθ hne
  obtain ⟨R₀, hR₀, hmin⟩ := exists_min_on_finite hF hFne θ
  set F₀ : Set V := {R | R ∈ F ∧ θ R = θ R₀}
  have hyt : ∀ {R} (p : G.Production R), G.prodCharge γ y' p ≠ ⊤ := fun p =>
    ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, ENNReal.sum_ne_top.mpr fun S _ =>
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hy'.ne_top S)⟩
  have hkeep : ∀ R ∈ F₀, (∀ p, p ∈ A R) ∧ ∀ (p : G.Production R) S, G.mult R p S ≠ 0 → S ∈ F₀ := by
    rintro R ⟨hRF, hRθ⟩
    have hθ0 : θ R ≠ 0 := fun h0 => by
      have := (h' R).1
      rw [h0] at this
      exact absurd (le_self_add.trans this) (by simp)
    have hle1 : ∀ c t : ℝ≥0∞, t ≤ (1 + c) * t := fun c t =>
      le_mul_of_one_le_left bot_le le_self_add
    have hall : ∀ p, p ∈ A R := by
      obtain ⟨p₁, S, hp₁, hS⟩ := href R hRF
      have hSF := hcl R hRF p₁ hp₁ S hS
      have h2 := (h' R).2 S ⟨p₁, hS⟩
      have hSθ : θ S = θ R := le_antisymm ((hle1 _ _).trans h2) (hRθ ▸ hmin S hSF)
      rw [hSθ] at h2
      have h0 : ∑' p, (A R)ᶜ.indicator (G.pricingOutput γ m y' R) p = 0 := by
        by_contra hc
        refine absurd h2 (not_le.mpr ?_)
        calc θ R = 1 * θ R := (one_mul _).symm
          _ < (1 + _) * θ R := ENNReal.mul_lt_mul_left hθ0 (hθt R)
              (ENNReal.lt_add_right ENNReal.one_ne_top hc)
      intro p
      by_contra hp
      have := ENNReal.tsum_eq_zero.mp h0 p
      rw [Set.indicator_of_mem (by exact hp), pricingOutput_apply, ENNReal.div_eq_zero_iff] at this
      rcases this with h3 | h3
      · exact mul_ne_zero (hm R p).1.ne' (hy'.pos R).ne' h3
      · exact hyt p h3
    refine ⟨hall, fun p S hS => ?_⟩
    have hSF := hcl R hRF p (by rw [keptShares_apply, Set.indicator_of_mem (hall p)]
                                exact (hm R p).1.ne') S hS
    exact ⟨hSF, le_antisymm (((hle1 _ _).trans ((h' R).2 S ⟨p, hS⟩)).trans hRθ.le) (hmin S hSF)⟩
  set z : V → ℝ≥0∞ := F₀.piecewise y (CountableSkeleton.grammarPartner G γ m y) with hz
  obtain ⟨hpy, hfix⟩ := grammarPartner_le_and_fixed hy.fixed
  have hzle : CountableSkeleton.grammarPartner G γ m y ≤ z := fun R => by
    by_cases hR : R ∈ F₀
    · rw [hz, Set.piecewise_eq_of_mem _ _ _ hR]; exact hpy R
    · rw [hz, Set.piecewise_eq_of_notMem _ _ _ hR]
  have hmem : z ≤ CountableSkeleton.grammarPartner G γ m y := by
    refine le_sSup ⟨fun R => ?_, fun R => ?_⟩
    · by_cases hR : R ∈ F₀
      · rw [hz, Set.piecewise_eq_of_mem _ _ _ hR]
      · rw [hz, Set.piecewise_eq_of_notMem _ _ _ hR]; exact hpy R
    · by_cases hR : R ∈ F₀
      · rw [hz, Set.piecewise_eq_of_mem _ _ _ hR, ← hz]
        refine le_of_eq ?_
        conv_lhs => rw [← congrFun hy.fixed R]
        rw [chargedPhiAtShares_apply, chargedPhiAtShares_apply]
        congr 1
        refine tsum_congr fun p => ?_
        rw [keptShares_apply, Set.indicator_of_mem ((hkeep R hR).1 p)]
        congr 1
        rw [prodCharge, prodCharge]
        congr 1
        refine Finset.sum_congr rfl fun S hS => ?_
        rw [hz, Set.piecewise_eq_of_mem _ _ _
          ((hkeep R hR).2 p S (Finsupp.mem_support_iff.mp hS))]
      · rw [hz, Set.piecewise_eq_of_notMem _ _ _ hR, ← hz]
        exact (congrFun hfix R).ge.trans ((G.chargedPhiAtShares γ m).monotone hzle R)
  have := hmem R₀
  rw [hz, Set.piecewise_eq_of_mem _ _ _ (show R₀ ∈ F₀ from ⟨hR₀, rfl⟩)] at this
  exact absurd (this.trans (hle R₀)) (not_le.mpr (hlt R₀ hR₀))

/-- **The solved charges of a grammar and of its rule cut correspond at every charge**: at
unnormalised shares, where one vector `θ` is an upper cut-output bound at every solved charge of the
grammar and one vector `θ'` a lower one at every solved charge of the rule cut, both finite at
every rule and tending to one along the rules, an order isomorphism from the solved charges of the
grammar onto those of the rule cut pairs each with one that agrees with it at infinity and lies
above it. -/
theorem exists_orderIso_keptShares_of_cutOutputBounds (hm : G.IsUnnormalizedShares m)
    {θ θ' : V → ℝ≥0∞} (hθt : ∀ R, θ R ≠ ⊤) (hθ't : ∀ R, θ' R ≠ ⊤)
    (hθ : Tendsto θ cofinite (𝓝 1)) (hθ' : Tendsto θ' cofinite (𝓝 1))
    (hup : ∀ x, G.IsSolvedCharge γ m x → G.IsUpperCutOutputBound γ m A x θ)
    (hlo : ∀ y, G.IsSolvedCharge γ (G.keptShares m A) y → G.IsLowerCutOutputBound γ m A y θ') :
    ∃ e : {x // G.IsSolvedCharge γ m x} ≃o {y // G.IsSolvedCharge γ (G.keptShares m A) y},
      (∀ x, AgreeAtInfinity (e x).1 x.1) ∧ ∀ x, x.1 ≤ (e x).1 := by
  have hT := fun (x : {x // G.IsSolvedCharge γ m x}) => x.2.cutPartner hθt (hup x.1 x.2)
  have hS := fun (y : {y // G.IsSolvedCharge γ (G.keptShares m A) y}) =>
    y.2.grammarPartner hm hθ't (hlo y.1 y.2)
  -- the partners come back
  have hback : ∀ x : {x // G.IsSolvedCharge γ m x},
      grammarPartner G γ m (cutPartner G γ m A x.1) = x.1 := fun x => by
    have h1 := (le_cutPartner_and_fixed (A := A) x.2.fixed)
    exact (x.2.eq_of_cutPartner_eq hm (hS ⟨_, (hT x).1⟩).1 (le_sSup ⟨h1.1, x.2.fixed.ge⟩) hθt hθ
      (hup x.1 x.2) (grammarPartner_le_and_fixed (hT x).1.fixed).1).symm
  have hforth : ∀ y : {y // G.IsSolvedCharge γ (G.keptShares m A) y},
      cutPartner G γ m A (grammarPartner G γ m y.1) = y.1 := fun y => by
    have h1 := grammarPartner_le_and_fixed y.2.fixed
    have h2 := (hT ⟨_, (hS y).1⟩).1
    exact h2.eq_of_grammarPartner_le hm y.2 (sInf_le ⟨h1.1, y.2.fixed.le⟩) hθ't hθ' (hlo y.1 y.2)
      (hlo _ h2) (le_cutPartner_and_fixed (hS y).1.fixed).1
  refine ⟨⟨⟨fun x => ⟨_, (hT x).1⟩, fun y => ⟨_, (hS y).1⟩, fun x => Subtype.ext (hback x),
    fun y => Subtype.ext (hforth y)⟩, fun {x x'} => ⟨fun h => ?_, fun h => ?_⟩⟩, fun x => ?_,
    fun x => (le_cutPartner_and_fixed x.2.fixed).1⟩
  · have h1 : cutPartner G γ m A x.1 ≤ cutPartner G γ m A x'.1 := h
    change x.1 ≤ x'.1
    rw [← hback x, ← hback x']
    exact sSup_le_sSup fun z hz => ⟨hz.1.trans h1, hz.2⟩
  · change cutPartner G γ m A x.1 ≤ cutPartner G γ m A x'.1
    exact sInf_le_sInf fun z hz => ⟨le_trans h hz.1, hz.2⟩
  · have h1 : ∀ R, (1 : ℝ≥0∞) ≤ θ R := fun R =>
      ((hup x.1 x.2 R).1).trans (mul_le_of_le_one_right bot_le tsub_le_self)
    exact agreeAtInfinity_of_le_mul hθ (fun R => ((le_cutPartner_and_fixed x.2.fixed).1 R).trans
      (le_mul_of_one_le_left bot_le (h1 R))) (hT x).2

end CountableSkeleton

end PricedGrammars
