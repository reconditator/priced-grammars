/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.RuleCut
import PricedGrammars.Countable.ClosedShareLimit
import PricedGrammars.Countable.FixedPointZeroShares

/-!
# Continuity of the pricing on every countable skeleton

The shares carry the product topology: convergence at every production. Under a charge floor the
least fixed point of the charged operator, and with it the pricing output at the rules where that
point is finite, is continuous in the shares along profiles, on every countable skeleton; finitely
many rules or productions are not asked. The one thing to watch is share escaping to infinitely many
productions of one rule, which is excluded by the convergence of the share scales and is automatic
along profiles and at finitely many productions. Where every rule has finitely many productions, the
shares are finite, the charges of the masked productions tend to infinity and the kept charges stay
fixed, no floor is needed.

## Main results

* `CountableSkeleton.tendsto_of_isFixedPt_of_tendsto_shares_of_hasChargeFloor` — under one floor
  below all the charges, along charges and shares converging at every production with converging
  share scales, to a limit of share scale at most one at every rule, fixed points converge to the
  least fixed point at the limit.
* `CountableSkeleton.tendsto_pricingOutput_chargedLfp_of_tendsto_shares_of_hasChargeFloor` — the
  pricing outputs converge where the limit is finite.
* `CountableSkeleton.continuousOn_chargedLfp_isClosedShareProfile`,
  `CountableSkeleton.continuousOn_chart_isShareProfile` — at a charge with a floor the least fixed
  point is continuous on the closed share profiles and, on a productive skeleton, the chart is
  continuous on the share profiles, in the product topology.
* `CountableSkeleton.tendsto_chargedLfp_of_tendsto_charge_masked`,
  `CountableSkeleton.tendsto_pricingOutput_chargedLfp_of_tendsto_charge_masked` — finitely many
  productions at every rule, finite shares, no floor: as the charges of the masked productions tend
  to infinity and the kept charges stay fixed, the least fixed points and, where that of the kept
  shares is finite, the pricing outputs converge to those of the kept shares.

## Modeling decisions

* **Filters.** Convergence is along any filter; the rule set need not be countable.
* **The limit vector** is found by compactness of `[0, ∞]^V` and identified by the uniqueness of the
  fixed point under a charge floor, or, for masked charges, by comparison with the kept shares.

## Scope

* In the convergence theorems along moving shares the share scales are asked to converge, and the
  limit to have share scale at most one; the masked-charge theorems ask neither. The convergence is
  rule by rule, with no rate.

## Tags

countable skeleton, share profile, product topology, continuity, pricing output, charge floor
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

/-- **Dominated convergence for series in `[0, ∞]` with a converging bound**: along any filter, if
`f_t ≤ g_t` at every index, both converge at every index and `Σ g_t` converges to the finite
`Σ g`, then `Σ f_t` converges to `Σ f`. -/
theorem tendsto_tsum_of_tendsto_of_le_of_tendsto_tsum {ι α : Type*} {l : Filter ι}
    {f g : ι → α → ℝ≥0∞} {F G : α → ℝ≥0∞} (hf : ∀ a, Tendsto (fun t => f t a) l (𝓝 (F a)))
    (hg : ∀ a, Tendsto (fun t => g t a) l (𝓝 (G a))) (hfg : ∀ t a, f t a ≤ g t a)
    (hG : ∑' a, G a ≠ ⊤) (hsum : Tendsto (fun t => ∑' a, g t a) l (𝓝 (∑' a, G a))) :
    Tendsto (fun t => ∑' a, f t a) l (𝓝 (∑' a, F a)) := by
  classical
  refine tendsto_order.mpr ⟨fun b hb => ?_, fun b hb => ?_⟩
  · obtain ⟨s, hs⟩ : ∃ s : Finset α, b < ∑ a ∈ s, F a := by
      rw [ENNReal.tsum_eq_iSup_sum] at hb
      exact lt_iSup_iff.mp hb
    filter_upwards [(tendsto_finsetSum s fun a _ => hf a).eventually (lt_mem_nhds hs)] with t ht
    exact ht.trans_le (ENNReal.sum_le_tsum s)
  · obtain ⟨c, hFc, hcb⟩ := exists_between hb
    have hε : c - ∑' a, F a ≠ 0 := (tsub_pos_of_lt hFc).ne'
    have hFt : ∑' a, F a ≠ ⊤ := hb.ne_top
    obtain ⟨s, hs⟩ := (((ENNReal.tendsto_tsum_compl_atTop_zero hG).eventually
      (gt_mem_nhds (pos_iff_ne_zero.mpr hε))).exists)
    have hsG : ∑ a ∈ s, G a ≠ ⊤ := ne_top_of_le_ne_top hG (ENNReal.sum_le_tsum s)
    have htail : ∀ h : α → ℝ≥0∞, ∑ a ∈ s, h a ≠ ⊤ →
        ∑' a : {a // a ∉ s}, h a = ∑' a, h a - ∑ a ∈ s, h a := fun h hh => by
      rw [← ENNReal.sum_add_tsum_compl s h, ENNReal.add_sub_cancel_left hh]
      rfl
    have hlim : Tendsto (fun t => ∑ a ∈ s, f t a + (∑' a, g t a - ∑ a ∈ s, g t a)) l
        (𝓝 (∑ a ∈ s, F a + (∑' a, G a - ∑ a ∈ s, G a))) :=
      (tendsto_finsetSum s fun a _ => hf a).add
        (ENNReal.Tendsto.sub hsum (tendsto_finsetSum s fun a _ => hg a) (Or.inl hG))
    have hlt : ∑ a ∈ s, F a + (∑' a, G a - ∑ a ∈ s, G a) < b := by
      rw [← htail G hsG]
      calc ∑ a ∈ s, F a + ∑' a : {a // a ∉ s}, G a ≤ ∑' a, F a + (c - ∑' a, F a) :=
            add_le_add (ENNReal.sum_le_tsum s) hs.le
        _ = c := add_tsub_cancel_of_le hFc.le
        _ < b := hcb
    have hgs : ∀ᶠ t in l, ∑ a ∈ s, g t a < ⊤ :=
      (tendsto_finsetSum s fun a _ => hg a).eventually (gt_mem_nhds hsG.lt_top)
    filter_upwards [hlim.eventually (gt_mem_nhds hlt), hgs] with t ht hgt
    refine lt_of_le_of_lt ?_ ht
    rw [← htail (g t) hgt.ne, ← ENNReal.sum_add_tsum_compl s (f t)]
    exact add_le_add le_rfl (ENNReal.tsum_le_tsum fun a => hfg t a)

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-! ### Under one charge floor -/

/-- **The charged operator is jointly continuous under one charge floor**, at rules with infinitely
many productions too: along any filter, charges `γ_t ≥ c > 0` converging at every production of `R`
to a charge, shares converging at every production of `R` with share scales converging to a finite
share scale, and vectors converging in `[0, ∞]^V`, the charged operator at `R` converges. -/
theorem tendsto_chargedPhiAtShares_of_tendsto_shareScale {ι : Type*} {l : Filter ι}
    {γt : ι → ∀ R, G.Production R → ℝ≥0} {γ : ∀ R, G.Production R → ℝ≥0}
    {mt : ι → ∀ R, G.Production R → ℝ≥0∞} {m : ∀ R, G.Production R → ℝ≥0∞}
    {x : ι → V → ℝ≥0∞} {L : V → ℝ≥0∞} {R : V} {c : ℝ≥0} (hc : 0 < c)
    (hγc : ∀ t (p : G.Production R), c ≤ γt t R p)
    (hγ : ∀ p, Tendsto (fun t => γt t R p) l (𝓝 (γ R p)))
    (hm : ∀ p, Tendsto (fun t => mt t R p) l (𝓝 (m R p)))
    (hscale : Tendsto (fun t => G.shareScale (mt t) R) l (𝓝 (G.shareScale m R)))
    (hfin : G.shareScale m R ≠ ⊤) (hx : Tendsto x l (𝓝 L)) :
    Tendsto (fun t => G.chargedPhiAtShares (γt t) (mt t) (x t) R) l
      (𝓝 (G.chargedPhiAtShares γ m L R)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hc' : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hc.ne'
  have hci : (c : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hc'
  have hγpos : ∀ p, (γ R p : ℝ≥0∞) ≠ 0 := fun p =>
    ENNReal.coe_ne_zero.mpr (hc.trans_le (ge_of_tendsto' (hγ p) fun t => hγc t p)).ne'
  have hmf : ∀ p, m R p ≠ ⊤ := fun p =>
    ne_top_of_le_ne_top hfin (by rw [shareScale_apply]; exact ENNReal.le_tsum p)
  simp only [chargedPhiAtShares_apply]
  refine Tendsto.inv (tendsto_tsum_of_tendsto_of_le_of_tendsto_tsum
    (g := fun t p => mt t R p * (c : ℝ≥0∞)⁻¹) (G := fun p => m R p * (c : ℝ≥0∞)⁻¹)
    (fun p => ?_) (fun p => ?_) (fun t p => ?_) ?_ ?_)
  · exact tendsto_div_prodCharge_of_tendsto (g := fun R p => (γ R p : ℝ≥0∞)) p
      (ENNReal.tendsto_coe.mpr (hγ p)) (hγpos p) (hm p) (hmf p) hx
  · exact ENNReal.Tendsto.mul_const (hm p) (Or.inr hci)
  · rw [div_eq_mul_inv]
    refine mul_le_mul_right (ENNReal.inv_le_inv.mpr ?_) _
    exact (ENNReal.coe_le_coe.mpr (hγc t p)).trans (le_prodCharge _ _ p)
  · rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_ne_top (by rwa [shareScale_apply] at hfin) hci
  · simp only [ENNReal.tsum_mul_right]
    simp only [shareScale_apply] at hscale
    exact ENNReal.Tendsto.mul_const hscale (Or.inr hci)

/-- **Fixed points converge to the least fixed point under one charge floor**, on every countable
skeleton: along any filter, charges `γ_t ≥ c > 0` converging at every production to a charge `γ`,
and shares converging at every production, with converging share scales, to shares `m` of share
scale at most one at every rule, any fixed points of the charged operators in `[0, ∞]^V` converge
at every rule to the least fixed point at `γ` and `m`. No productivity and no finiteness of the
rules or productions. -/
theorem tendsto_of_isFixedPt_of_tendsto_shares_of_hasChargeFloor {ι : Type*} {l : Filter ι}
    {γt : ι → ∀ R, G.Production R → ℝ≥0} {γ : ∀ R, G.Production R → ℝ≥0}
    {mt : ι → ∀ R, G.Production R → ℝ≥0∞} {m : ∀ R, G.Production R → ℝ≥0∞} {c : ℝ≥0}
    (hc : 0 < c) (hγc : ∀ t R (p : G.Production R), c ≤ γt t R p)
    (hγ : ∀ R p, Tendsto (fun t => γt t R p) l (𝓝 (γ R p)))
    (hm : ∀ R p, Tendsto (fun t => mt t R p) l (𝓝 (m R p)))
    (hscale : ∀ R, Tendsto (fun t => G.shareScale (mt t) R) l (𝓝 (G.shareScale m R)))
    (hms : ∀ R, G.shareScale m R ≤ 1) {x : ι → V → ℝ≥0∞}
    (hx : ∀ t, G.chargedPhiAtShares (γt t) (mt t) (x t) = x t) :
    Tendsto x l (𝓝 (G.chargedLfp γ m)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hfl : G.HasChargeFloor γ := ⟨c, hc, fun R p => ge_of_tendsto' (hγ R p) fun t => hγc t R p⟩
  refine tendsto_nhds_of_unique_mapClusterPt fun y hy => ?_
  obtain ⟨U, hU, hyU⟩ := mapClusterPt_iff_ultrafilter.mp hy
  refine eq_chargedLfp_of_isFixedPt_of_shareScale_le_one hfl hms (funext fun R => ?_)
  have h1 := tendsto_chargedPhiAtShares_of_tendsto_shareScale (R := R) hc (fun t p => hγc t R p)
    (fun p => (hγ R p).mono_left hU) (fun p => (hm R p).mono_left hU)
    ((hscale R).mono_left hU) (ne_top_of_le_ne_top ENNReal.one_ne_top (hms R)) hyU
  simp only [hx] at h1
  exact tendsto_nhds_unique h1 (tendsto_pi_nhds.mp hyU R)

/-- **The least fixed point converges under one charge floor**, on every countable skeleton: along
any filter, as charges `γ_t ≥ c > 0` converge at every production to a charge and shares converge at
every production, with converging share scales, to shares of share scale at most one at every rule,
the least fixed points converge at every rule to the one at the limit, `⊤` included at the rules
where it is infinite. -/
theorem tendsto_chargedLfp_of_tendsto_shares_of_hasChargeFloor {ι : Type*} {l : Filter ι}
    {γt : ι → ∀ R, G.Production R → ℝ≥0} {γ : ∀ R, G.Production R → ℝ≥0}
    {mt : ι → ∀ R, G.Production R → ℝ≥0∞} {m : ∀ R, G.Production R → ℝ≥0∞} {c : ℝ≥0}
    (hc : 0 < c) (hγc : ∀ t R (p : G.Production R), c ≤ γt t R p)
    (hγ : ∀ R p, Tendsto (fun t => γt t R p) l (𝓝 (γ R p)))
    (hm : ∀ R p, Tendsto (fun t => mt t R p) l (𝓝 (m R p)))
    (hscale : ∀ R, Tendsto (fun t => G.shareScale (mt t) R) l (𝓝 (G.shareScale m R)))
    (hms : ∀ R, G.shareScale m R ≤ 1) :
    Tendsto (fun t => G.chargedLfp (γt t) (mt t)) l (𝓝 (G.chargedLfp γ m)) :=
  tendsto_of_isFixedPt_of_tendsto_shares_of_hasChargeFloor hc hγc hγ hm hscale hms fun t =>
    chargedPhiAtShares_chargedLfp (γt t) (mt t)

/-- **The pricing output converges under one charge floor**, on every countable skeleton: along any
filter, as charges `γ_t ≥ c > 0` converge at every production to a charge and shares converge at
every production, with converging share scales, to shares whose share scales are at most one, at
every rule where the least fixed point at the limit is finite, the pricing outputs converge at every
production to the pricing output at the limit. -/
theorem tendsto_pricingOutput_chargedLfp_of_tendsto_shares_of_hasChargeFloor {ι : Type*}
    {l : Filter ι} {γt : ι → ∀ R, G.Production R → ℝ≥0} {γ : ∀ R, G.Production R → ℝ≥0}
    {mt : ι → ∀ R, G.Production R → ℝ≥0∞} {m : ∀ R, G.Production R → ℝ≥0∞} {c : ℝ≥0}
    (hc : 0 < c) (hγc : ∀ t R (p : G.Production R), c ≤ γt t R p)
    (hγ : ∀ R p, Tendsto (fun t => γt t R p) l (𝓝 (γ R p)))
    (hm : ∀ R p, Tendsto (fun t => mt t R p) l (𝓝 (m R p)))
    (hscale : ∀ R, Tendsto (fun t => G.shareScale (mt t) R) l (𝓝 (G.shareScale m R)))
    (hms : ∀ R, G.shareScale m R ≤ 1) {R : V} (hR : G.chargedLfp γ m R ≠ ⊤)
    (p : G.Production R) :
    Tendsto (fun t => G.pricingOutput (γt t) (mt t) (G.chargedLfp (γt t) (mt t)) R p) l
      (𝓝 (G.pricingOutput γ m (G.chargedLfp γ m) R p)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hpos : (γ R p : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.mpr (hc.trans_le (ge_of_tendsto' (hγ R p) fun t => hγc t R p)).ne'
  have hmf : m R p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    ((by rw [shareScale_apply]; exact ENNReal.le_tsum p : m R p ≤ G.shareScale m R).trans (hms R))
  exact tendsto_pricingOutput_of_tendsto (g := fun R p => (γ R p : ℝ≥0∞)) p
    (ENNReal.tendsto_coe.mpr (hγ R p)) hpos (hm R p) hmf
    (tendsto_chargedLfp_of_tendsto_shares_of_hasChargeFloor hc hγc hγ hm hscale hms) hR

/-- **At finitely many productions the share scale is continuous**: shares converging at every
production of a rule with finitely many productions have converging share scales. -/
theorem tendsto_shareScale_of_finite {ι : Type*} {l : Filter ι} {R : V} [Finite (G.Production R)]
    {mt : ι → ∀ R, G.Production R → ℝ≥0∞} {m : ∀ R, G.Production R → ℝ≥0∞}
    (hm : ∀ p, Tendsto (fun t => mt t R p) l (𝓝 (m R p))) :
    Tendsto (fun t => G.shareScale (mt t) R) l (𝓝 (G.shareScale m R)) := by
  have := Fintype.ofFinite (G.Production R)
  simp only [shareScale_apply, tsum_fintype]
  exact tendsto_finsetSum _ fun p _ => hm p

/-- **The least fixed point is continuous on the closed share profiles**, in the product topology
on the shares and on `[0, ∞]^V`: every countable skeleton, a charge with a floor, zero shares
allowed, no productivity. -/
theorem continuousOn_chargedLfp_isClosedShareProfile {γ : ∀ R, G.Production R → ℝ≥0}
    (hfl : G.HasChargeFloor γ) :
    ContinuousOn (G.chargedLfp γ) {m | G.IsClosedShareProfile m} := by
  obtain ⟨c, hc, hγc⟩ := hfl
  intro m hm
  have hone : ∀ {m' : ∀ R, G.Production R → ℝ≥0∞}, G.IsClosedShareProfile m' →
      ∀ R, G.shareScale m' R = 1 := fun h R => h R
  refine tendsto_nhdsWithin_iff_subtype hm _ _ |>.mpr ?_
  refine tendsto_chargedLfp_of_tendsto_shares_of_hasChargeFloor (γt := fun _ => γ) hc
    (fun _ => hγc) (fun R p => tendsto_const_nhds) (fun R p => ?_) (fun R => ?_)
    fun R => (hone hm R).le
  · exact ((continuous_apply p).comp ((continuous_apply R).comp continuous_subtype_val)).tendsto _
  · refine tendsto_const_nhds.congr fun m' => ?_
    rw [hone hm R, hone m'.2 R]

/-- **The chart is continuous on the share profiles**, in the product topology: on a productive
countable skeleton, at a charge with a floor, `sp ↦ P_sp` is continuous on the share profiles,
convergence of the shares and of the output read at every production. -/
theorem continuousOn_chart_isShareProfile (hG : G.Productive) {γ : ∀ R, G.Production R → ℝ≥0}
    (hfl : G.HasChargeFloor γ) :
    ContinuousOn (fun m => G.pricingOutput γ m (G.chargedLfp γ m)) {m | G.IsShareProfile m} := by
  obtain ⟨c, hc, hγc⟩ := hfl
  intro m hm
  have hone : ∀ {m' : ∀ R, G.Production R → ℝ≥0∞}, G.IsShareProfile m' →
      ∀ R, G.shareScale m' R = 1 := fun h R => h.2 R
  refine tendsto_nhdsWithin_iff_subtype hm _ _ |>.mpr ?_
  refine tendsto_pi_nhds.mpr fun R => tendsto_pi_nhds.mpr fun p => ?_
  refine tendsto_pricingOutput_chargedLfp_of_tendsto_shares_of_hasChargeFloor (γt := fun _ => γ) hc
    (fun _ => hγc) (fun R p => tendsto_const_nhds) (fun R p => ?_) (fun R => ?_)
    (fun R => (hone hm R).le) ?_ p
  · exact ((continuous_apply p).comp ((continuous_apply R).comp continuous_subtype_val)).tendsto _
  · refine tendsto_const_nhds.congr fun m' => ?_
    rw [hone hm R, hone m'.2 R]
  · exact ((chargedLfp_le_structuralBound γ hm.1 R).trans_lt
      (structuralBound_lt_top γ hm.1 (hG R))).ne

/-! ### Masked productions charged to infinity -/

/-- **The least fixed point at the masked charges lies below that at the kept shares**, where the
charges agree with `γ` on the kept productions; any charges, any shares. -/
theorem chargedLfp_le_chargedLfp_keptShares {γ γ' : ∀ R, G.Production R → ℝ≥0}
    (m : ∀ R, G.Production R → ℝ≥0∞) {A : ∀ R, Set (G.Production R)}
    (hkept : ∀ R, ∀ p ∈ A R, γ' R p = γ R p) :
    G.chargedLfp γ' m ≤ G.chargedLfp γ (G.keptShares m A) := by
  classical
  refine chargedLfp_le_of_isSupersolution fun R => ?_
  conv_rhs => rw [← chargedPhiAtShares_chargedLfp γ (G.keptShares m A)]
  rw [chargedPhiAtShares_apply, chargedPhiAtShares_apply]
  refine ENNReal.inv_le_inv.mpr (ENNReal.tsum_le_tsum fun p => ?_)
  by_cases hp : p ∈ A R
  · rw [show G.keptShares m A R p = m R p by simp [keptShares, hp], prodCharge, prodCharge,
      hkept R p hp]
  · rw [show G.keptShares m A R p = 0 by simp [keptShares, hp], ENNReal.zero_div]
    exact zero_le

/-- **Soft masking on every countable skeleton with finitely many productions at every rule**: at
finite shares, along any filter, as the charges of the productions outside `A` tend to infinity and
those of `A` stay at `γ`, the least fixed points converge at every rule, in `[0, ∞]`, to the least
fixed point at the kept shares. No charge floor, no positivity of the charge, no bound on the share
scale and no finiteness of the rules. -/
theorem tendsto_chargedLfp_of_tendsto_charge_masked (hrow : G.HasFiniteProductions) {ι : Type*}
    {l : Filter ι} {γt : ι → ∀ R, G.Production R → ℝ≥0} {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : ∀ R p, m R p ≠ ⊤) {A : ∀ R, Set (G.Production R)}
    (hkept : ∀ t R, ∀ p ∈ A R, γt t R p = γ R p)
    (hlim : ∀ R, ∀ p ∉ A R, Tendsto (fun t => (γt t R p : ℝ≥0∞)) l (𝓝 ⊤)) :
    Tendsto (fun t => G.chargedLfp (γt t) m) l (𝓝 (G.chargedLfp γ (G.keptShares m A))) := by
  classical
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  refine tendsto_nhds_of_unique_mapClusterPt fun y hy => ?_
  obtain ⟨U, hU, hyU⟩ := mapClusterPt_iff_ultrafilter.mp hy
  refine le_antisymm (le_of_tendsto' hyU fun t =>
    chargedLfp_le_chargedLfp_keptShares m (hkept t)) ?_
  refine chargedLfp_le_of_isSupersolution (le_of_eq (funext fun R => ?_))
  have := hrow R
  have := Fintype.ofFinite (G.Production R)
  have h1 : Tendsto (fun t => G.chargedPhiAtShares (γt t) m (G.chargedLfp (γt t) m) R) U
      (𝓝 (G.chargedPhiAtShares γ (G.keptShares m A) y R)) := by
    simp only [chargedPhiAtShares_apply, tsum_fintype]
    refine Tendsto.inv (tendsto_finsetSum _ fun p _ => ?_)
    have hsum := tendsto_sum_mult_mul_of_tendsto hyU p
    by_cases hp : p ∈ A R
    · rw [show G.keptShares m A R p = m R p by simp [keptShares, hp]]
      simp only [prodCharge, hkept _ R p hp, div_eq_mul_inv]
      exact ENNReal.Tendsto.const_mul (tendsto_const_nhds.add hsum).inv (Or.inr (hm R p))
    · rw [show G.keptShares m A R p = 0 by simp [keptShares, hp], ENNReal.zero_div]
      simp only [prodCharge, div_eq_mul_inv]
      have h2 := (((hlim R p hp).mono_left hU).add hsum).inv
      rw [top_add, ENNReal.inv_top] at h2
      simpa using ENNReal.Tendsto.const_mul h2 (Or.inr (hm R p))
  simp only [chargedPhiAtShares_chargedLfp] at h1
  exact tendsto_nhds_unique h1 (tendsto_pi_nhds.mp hyU R)

/-- **The pricing outputs of soft masking**: with finitely many productions at every rule and finite
shares, along any filter, as the charges of the productions outside `A` tend to infinity and those
of `A` stay at `γ`, at every rule where the least fixed point at the kept shares is finite, the
pricing outputs converge at every production to the pricing output at the kept shares, zero at the
masked productions. -/
theorem tendsto_pricingOutput_chargedLfp_of_tendsto_charge_masked (hrow : G.HasFiniteProductions)
    {ι : Type*} {l : Filter ι} {γt : ι → ∀ R, G.Production R → ℝ≥0}
    {γ : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞} (hm : ∀ R p, m R p ≠ ⊤)
    {A : ∀ R, Set (G.Production R)} (hkept : ∀ t R, ∀ p ∈ A R, γt t R p = γ R p)
    (hlim : ∀ R, ∀ p ∉ A R, Tendsto (fun t => (γt t R p : ℝ≥0∞)) l (𝓝 ⊤)) {R : V}
    (hR : G.chargedLfp γ (G.keptShares m A) R ≠ ⊤) (p : G.Production R) :
    Tendsto (fun t => G.pricingOutput (γt t) m (G.chargedLfp (γt t) m) R p) l
      (𝓝 (G.pricingOutput γ (G.keptShares m A) (G.chargedLfp γ (G.keptShares m A)) R p)) := by
  classical
  have hx := tendsto_chargedLfp_of_tendsto_charge_masked hrow hm hkept hlim
  have hxR := tendsto_pi_nhds.mp hx R
  have hsum := tendsto_sum_mult_mul_of_tendsto hx p
  have hle : ∀ t, G.chargedLfp (γt t) m R ≤ G.chargedLfp γ (G.keptShares m A) R := fun t =>
    chargedLfp_le_chargedLfp_keptShares m (hkept t) R
  rcases eq_or_ne (G.chargedLfp γ (G.keptShares m A) R) 0 with h0 | h0
  · have hz : ∀ t, G.chargedLfp (γt t) m R = 0 := fun t => le_antisymm ((hle t).trans h0.le) zero_le
    simp only [pricingOutput_apply, h0, hz, mul_zero, ENNReal.zero_div]
    exact tendsto_const_nhds
  simp only [pricingOutput_apply]
  have hnum : Tendsto (fun t => m R p * G.chargedLfp (γt t) m R) l
      (𝓝 (m R p * G.chargedLfp γ (G.keptShares m A) R)) :=
    ENNReal.Tendsto.const_mul hxR (Or.inr (hm R p))
  have hnt : m R p * G.chargedLfp γ (G.keptShares m A) R ≠ ⊤ := ENNReal.mul_ne_top (hm R p) hR
  by_cases hp : p ∈ A R
  · rw [show G.keptShares m A R p = m R p by simp [keptShares, hp]]
    rcases eq_or_ne (m R p) 0 with hm0 | hm0
    · simp only [hm0, zero_mul, ENNReal.zero_div]
      exact tendsto_const_nhds
    simp only [prodCharge, hkept _ R p hp, div_eq_mul_inv]
    exact ENNReal.Tendsto.mul hnum (Or.inl (mul_ne_zero hm0 h0))
      (tendsto_const_nhds.add hsum).inv (Or.inr hnt)
  · rw [show G.keptShares m A R p = 0 by simp [keptShares, hp], zero_mul, ENNReal.zero_div]
    simp only [prodCharge, div_eq_mul_inv]
    have h2 := ((hlim R p hp).add hsum).inv
    rw [top_add, ENNReal.inv_top] at h2
    simpa using ENNReal.Tendsto.mul hnum (Or.inr ENNReal.zero_ne_top) h2 (Or.inr hnt)

end CountableSkeleton

end PricedGrammars

end

end
