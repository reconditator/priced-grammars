/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.GrowGrammar
public import PricedGrammars.Countable.ProductiveRestriction
import PricedGrammars.Countable.GrowGrammarLimit
import PricedGrammars.Countable.ProductiveRestrictionHarmonicPart

/-!
# The grow grammars on a skeleton that is not productive

A grow grammar keeps a production only when every rule it references is productive, so the grow
grammars of a countable skeleton never see a phantom production (one referencing a rule that is not
productive). At a productive rule, at unnormalised shares of finite share scale, the grow values are
those of the productive restriction at the restricted shares, rescaled by KEEP; rescaling the shares
rule by rule changes nothing, so they are the productive restriction's grow values at its
renormalised profile — the restricted shares divided by their share scale. Under a charge floor that
restriction is a productive skeleton with a floor at a share profile, and its grow values tend to
its least fixed point. Hence, with no productive skeleton:

* at a productive rule the grow values tend to the least fixed point of the productive restriction
  at the renormalised profile;
* at a rule that is not productive every grow value from the first level on is `∞`;
* at shares of share scale at most one that limit is at most the skeleton's least fixed point, and
  strictly below it at every productive rule carrying a phantom production.

## Main definitions

* `CountableSkeleton.renormalizedRestrictedShares` — the shares of the productive restriction
  divided by their share scale at every productive rule.

## Main results

* `CountableSkeleton.IsGrowKept.isProductive` — a kept production references productive rules
  only.
* `CountableSkeleton.depth_productiveRestriction` — productive depths agree on the restriction.
* `CountableSkeleton.growKeptShares_div`, `CountableSkeleton.growValue_div` — the rescaled kept
  shares and the grow values do not change when the shares of each rule are divided by a finite
  positive number.
* `CountableSkeleton.growValue_productiveRestriction` — at a productive rule the grow values are the
  restriction's at the renormalised profile, at unnormalised shares of finite share scale.
* `CountableSkeleton.growValue_succ_eq_top_of_not_isProductive` — `∞` off the productive rules.
* `CountableSkeleton.isShareProfile_renormalizedRestrictedShares` — the renormalised shares are a
  share profile, at unnormalised shares of finite share scale.
* `CountableSkeleton.tendsto_growValue_productiveRestriction` — under a charge floor, at
  unnormalised shares of finite share scale, the grow values at a productive rule tend to the
  restriction's least fixed point at the renormalised profile.
* `CountableSkeleton.chargedLfp_renormalizedRestrictedShares_le` — at share scale at most one that
  limit is at most the skeleton's least fixed point.
* `CountableSkeleton.chargedLfp_renormalizedRestrictedShares_lt` — at share scale at most one it is
  strictly below at a productive rule with a phantom production.

## Modeling decisions

* The productive restriction is `CountableSkeleton.productiveRestriction`; charges and shares are
  restricted by composition with the inclusions, and the renormalised profile divides the
  restricted shares by their share scale at each productive rule (positive: a productive rule has a
  production referencing productive rules only; finite at finite share scale).
* The limit is stated at the grow values; the grow grammars' least fixed points are the grow values
  (`CountableSkeleton.chargedLfp_growGrammar`).

## Scope

The convergence is proved under a charge floor (the hypothesis of
`CountableSkeleton.tendsto_growValue` on the restriction); without a floor see
`PricedGrammars/Countable/GrowGrammarUpperBound.lean`. The rows and laws of the grow grammars off a
productive skeleton are not treated here. The strict inequality is stated at the rule carrying the
phantom production only.

## Tags

countable skeleton, grow grammar, productive restriction, phantom production, charge floor
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Filter Topology

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **A kept production references productive rules only.** -/
theorem IsGrowKept.isProductive {n : ℕ} {R : V} {p : G.Production R} (hp : G.IsGrowKept n p)
    {S : V} (hS : G.mult R p S ≠ 0) : G.IsProductive S :=
  (hp S hS).1

/-- A rule with a kept production is productive. -/
theorem isProductive_of_isGrowKept {n : ℕ} {R : V} {p : G.Production R}
    (hp : G.IsGrowKept n p) : G.IsProductive R :=
  .step p fun _ hS => hp.isProductive hS

/-- The productive stages of the restriction are those of the skeleton. -/
theorem mem_prodStage_productiveRestriction_iff :
    ∀ (k : ℕ) (R : {R : V // G.IsProductive R}),
      R ∈ G.productiveRestriction.prodStage k ↔ R.1 ∈ G.prodStage k
  | 0, R => by simp [prodStage_zero]
  | k + 1, R => by
    rw [mem_prodStage_succ, mem_prodStage_succ]
    constructor
    · rintro ⟨p, hp⟩
      refine ⟨p.1, fun S hS => ?_⟩
      have h := hp ⟨S, p.2 S hS⟩ hS
      exact (mem_prodStage_productiveRestriction_iff k _).mp h
    · rintro ⟨p, hp⟩
      refine ⟨⟨p, fun S hS => G.isProductive_of_mem_prodStage (hp S hS)⟩, fun S hS => ?_⟩
      exact (mem_prodStage_productiveRestriction_iff k S).mpr (hp S.1 hS)

/-- **Productive depths agree on the productive restriction.** -/
theorem depth_productiveRestriction (R : {R : V // G.IsProductive R}) :
    G.productiveRestriction.depth R = G.depth R.1 := by
  have hR' := G.productive_productiveRestriction R
  refine le_antisymm (G.productiveRestriction.depth_le ?_) (G.depth_le ?_)
  · exact (mem_prodStage_productiveRestriction_iff _ R).mpr (G.mem_prodStage_depth R.2)
  · exact (mem_prodStage_productiveRestriction_iff _ R).mp
      (G.productiveRestriction.mem_prodStage_depth hR')

/-- A production of the restriction is kept there exactly when it is kept in the skeleton. -/
theorem isGrowKept_productiveRestriction_iff {n : ℕ} {R : {R : V // G.IsProductive R}}
    (p : G.productiveRestriction.Production R) :
    G.productiveRestriction.IsGrowKept n p ↔ G.IsGrowKept n p.1 := by
  constructor
  · intro h S hS
    have := h ⟨S, p.2 S hS⟩ hS
    exact ⟨p.2 S hS, by simpa [depth_productiveRestriction] using this.2⟩
  · intro h S hS
    have hS' : G.mult R.1 p.1 S.1 ≠ 0 := hS
    exact ⟨G.productive_productiveRestriction S, by
      simpa [depth_productiveRestriction] using (h S.1 hS').2⟩

/-- The kept share mass of the restriction at the restricted shares is the skeleton's. -/
theorem shareScale_keptShares_productiveRestriction (sp : ∀ R, G.Production R → ℝ≥0∞) (n : ℕ)
    (R : {R : V // G.IsProductive R}) :
    G.productiveRestriction.shareScale (G.productiveRestriction.keptShares
        (fun R p => sp R.1 p.1) fun _ => {p | G.productiveRestriction.IsGrowKept n p}) R =
      G.shareScale (G.keptShares sp fun _ => {p | G.IsGrowKept n p}) R.1 := by
  rw [shareScale_apply, shareScale_apply]
  simp only [keptShares_apply]
  refine Eq.trans (tsum_congr fun p => ?_) (tsum_subtype_eq_of_support_subset
    (s := {p : G.Production R.1 | ∀ S, G.mult R.1 p S ≠ 0 → G.IsProductive S})
    (f := fun p => {p | G.IsGrowKept n p}.indicator (sp R.1) p) fun p hp S hS => ?_)
  · by_cases hk : G.IsGrowKept n p.1
    · rw [Set.indicator_of_mem (show p ∈ {p | G.productiveRestriction.IsGrowKept n p} from
        (isGrowKept_productiveRestriction_iff p).mpr hk), Set.indicator_of_mem
        (show p.1 ∈ {p | G.IsGrowKept n p} from hk)]
    · rw [Set.indicator_of_notMem (show p ∉ {p | G.productiveRestriction.IsGrowKept n p} from
        fun h => hk ((isGrowKept_productiveRestriction_iff p).mp h)), Set.indicator_of_notMem
        (show p.1 ∉ {p | G.IsGrowKept n p} from hk)]
  · by_contra hk
    refine hp ?_
    exact Set.indicator_of_notMem (fun h => hk ((show G.IsGrowKept n p from h).isProductive hS)) _

/-- The rescaled kept shares of the restriction at the restricted shares are the skeleton's. -/
theorem growKeptShares_productiveRestriction (sp : ∀ R, G.Production R → ℝ≥0∞) (n : ℕ)
    (R : {R : V // G.IsProductive R}) (p : G.productiveRestriction.Production R) :
    G.productiveRestriction.growKeptShares (fun R p => sp R.1 p.1) n R p =
      G.growKeptShares sp n R.1 p.1 := by
  rw [growKeptShares, growKeptShares, shareScale_keptShares_productiveRestriction,
    keptShares_apply, keptShares_apply]
  congr 1
  by_cases hk : G.IsGrowKept n p.1
  · rw [Set.indicator_of_mem (show p ∈ {p | G.productiveRestriction.IsGrowKept n p} from
      (isGrowKept_productiveRestriction_iff p).mpr hk), Set.indicator_of_mem
      (show p.1 ∈ {p | G.IsGrowKept n p} from hk)]
  · rw [Set.indicator_of_notMem (show p ∉ {p | G.productiveRestriction.IsGrowKept n p} from
      fun h => hk ((isGrowKept_productiveRestriction_iff p).mp h)), Set.indicator_of_notMem
      (show p.1 ∉ {p | G.IsGrowKept n p} from hk)]

/-- **KEEP forgets the scale of each rule**: dividing the shares of every rule by a finite positive
number does not change the rescaled kept shares. -/
theorem growKeptShares_div (sp : ∀ R, G.Production R → ℝ≥0∞) {c : V → ℝ≥0∞}
    (hc0 : ∀ R, c R ≠ 0) (hcT : ∀ R, c R ≠ ⊤) (n : ℕ) :
    G.growKeptShares (fun R p => sp R p / c R) n = G.growKeptShares sp n := by
  funext R p
  have hk : ∀ q : G.Production R, G.keptShares (fun R p => sp R p / c R)
      (fun _ => {p | G.IsGrowKept n p}) R q =
      G.keptShares sp (fun _ => {p | G.IsGrowKept n p}) R q * (c R)⁻¹ := fun q => by
    rw [keptShares_apply, keptShares_apply]
    by_cases hq : q ∈ {p | G.IsGrowKept n p}
    · rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq, div_eq_mul_inv]
    · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq, zero_mul]
  have hM : G.shareScale (G.keptShares (fun R p => sp R p / c R)
      fun _ => {p | G.IsGrowKept n p}) R =
      G.shareScale (G.keptShares sp fun _ => {p | G.IsGrowKept n p}) R * (c R)⁻¹ := by
    rw [shareScale_apply, shareScale_apply, ← ENNReal.tsum_mul_right]
    exact tsum_congr hk
  rw [growKeptShares, growKeptShares, hM, hk, div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inr (ENNReal.inv_ne_top.mpr (hc0 R)))
      (Or.inr (ENNReal.inv_ne_zero.mpr (hcT R))), inv_inv]
  calc _ = G.keptShares sp (fun _ => {p | G.IsGrowKept n p}) R p *
        (G.shareScale (G.keptShares sp fun _ => {p | G.IsGrowKept n p}) R)⁻¹ *
        ((c R)⁻¹ * c R) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel (hc0 R) (hcT R), mul_one]

/-- The charged operator of the skeleton at the rescaled kept shares, at a productive rule, is
that of the restriction: the dropped productions carry no kept share. -/
theorem chargedPhiAtShares_growKeptShares_productiveRestriction (γ : ∀ R, G.Production R → ℝ≥0)
    (sp : ∀ R, G.Production R → ℝ≥0∞) (n : ℕ) (z : V → ℝ≥0∞)
    (R : {R : V // G.IsProductive R}) :
    G.productiveRestriction.chargedPhiAtShares (fun R p => γ R.1 p.1)
        (G.productiveRestriction.growKeptShares (fun R p => sp R.1 p.1) n) (fun S => z S.1) R =
      G.chargedPhiAtShares γ (G.growKeptShares sp n) z R.1 := by
  rw [chargedPhiAtShares_apply, chargedPhiAtShares_apply]
  congr 1
  simp only [prodCharge_productiveRestriction, growKeptShares_productiveRestriction]
  refine tsum_subtype_eq_of_support_subset
    (s := {p : G.Production R.1 | ∀ S, G.mult R.1 p S ≠ 0 → G.IsProductive S})
    (f := fun p => G.growKeptShares sp n R.1 p / G.prodCharge γ z p) fun p hp S hS => ?_
  by_contra hSn
  refine hp ?_
  have h0 : G.growKeptShares sp n R.1 p = 0 := by
    rw [growKeptShares, keptShares_apply, Set.indicator_of_notMem
      (fun h => hSn ((show G.IsGrowKept n p from h).isProductive hS)), ENNReal.zero_div]
  simp [h0]

/-- At a productive rule the grow values are the restriction's at the restricted shares. -/
theorem growValue_productiveRestriction_restricted (γ : ∀ R, G.Production R → ℝ≥0)
    (sp : ∀ R, G.Production R → ℝ≥0∞) :
    ∀ (n : ℕ) (R : {R : V // G.IsProductive R}),
      G.productiveRestriction.growValue (fun R p => γ R.1 p.1) (fun R p => sp R.1 p.1) n R =
        G.growValue γ sp n R.1
  | 0, _ => rfl
  | n + 1, R => by
    rw [growValue_succ, growValue_succ, ← chargedPhiAtShares_growKeptShares_productiveRestriction,
      show G.productiveRestriction.growValue (fun R p => γ R.1 p.1) (fun R p => sp R.1 p.1) n =
        fun S => G.growValue γ sp n S.1 from
        funext fun S => growValue_productiveRestriction_restricted γ sp n S]

/-- **The renormalised restricted shares**: at a productive rule, the shares of the productions that
reference productive rules only, divided by their sum; the value is `0` where that sum is `0` or
`∞`. -/
def renormalizedRestrictedShares (sp : ∀ R, G.Production R → ℝ≥0∞) :
    ∀ R, G.productiveRestriction.Production R → ℝ≥0∞ :=
  fun R p => sp R.1 p.1 / G.productiveRestriction.shareScale (fun R p => sp R.1 p.1) R

theorem restrictedShareScale_pos {sp : ∀ R, G.Production R → ℝ≥0∞}
    (hu : G.IsUnnormalizedShares sp) (R : {R : V // G.IsProductive R}) :
    0 < G.productiveRestriction.shareScale (fun R p => sp R.1 p.1) R := by
  obtain ⟨p⟩ := G.productiveRestriction.nonempty R
  exact (hu R.1 p.1).1.trans_le (ENNReal.le_tsum p)

theorem restrictedShareScale_le (sp : ∀ R, G.Production R → ℝ≥0∞)
    (R : {R : V // G.IsProductive R}) :
    G.productiveRestriction.shareScale (fun R p => sp R.1 p.1) R ≤ G.shareScale sp R.1 :=
  ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _

/-- **KEEP forgets the scale of each rule, in the grow values**: dividing the shares of every rule
by a finite positive number does not change the grow values. -/
theorem growValue_div (γ : ∀ R, G.Production R → ℝ≥0) (sp : ∀ R, G.Production R → ℝ≥0∞)
    {c : V → ℝ≥0∞} (hc0 : ∀ R, c R ≠ 0) (hcT : ∀ R, c R ≠ ⊤) :
    ∀ n, G.growValue γ (fun R p => sp R p / c R) n = G.growValue γ sp n
  | 0 => rfl
  | n + 1 => by
    rw [growValue_succ, growValue_succ, growKeptShares_div sp hc0 hcT, growValue_div γ sp hc0 hcT n]

/-- **At a productive rule the grow values are the restriction's at the renormalised profile**;
any charge, unnormalised shares of finite share scale. -/
theorem growValue_productiveRestriction (γ : ∀ R, G.Production R → ℝ≥0)
    {sp : ∀ R, G.Production R → ℝ≥0∞} (hu : G.IsUnnormalizedShares sp)
    (hs : ∀ R, G.shareScale sp R ≠ ⊤) (n : ℕ) (R : {R : V // G.IsProductive R}) :
    G.productiveRestriction.growValue (fun R p => γ R.1 p.1)
        (G.renormalizedRestrictedShares sp) n R = G.growValue γ sp n R.1 := by
  rw [← growValue_productiveRestriction_restricted, show G.renormalizedRestrictedShares sp =
    fun R p => sp R.1 p.1 / G.productiveRestriction.shareScale (fun R p => sp R.1 p.1) R from rfl,
    growValue_div (G := G.productiveRestriction) _ (fun R p => sp R.1 p.1)
      (fun R => (restrictedShareScale_pos hu R).ne')
      (fun R => ne_top_of_le_ne_top (hs R.1) (restrictedShareScale_le sp R))]

/-- **Off the productive rules every grow value from the first level on is `∞`**: no production of
such a rule is ever kept. -/
theorem growValue_succ_eq_top_of_not_isProductive (γ : ∀ R, G.Production R → ℝ≥0)
    (sp : ∀ R, G.Production R → ℝ≥0∞) (n : ℕ) {R : V} (hR : ¬ G.IsProductive R) :
    G.growValue γ sp (n + 1) R = ⊤ := by
  rw [growValue_succ, chargedPhiAtShares_apply, ENNReal.inv_eq_top, ENNReal.tsum_eq_zero]
  intro p
  rw [growKeptShares, keptShares_apply, Set.indicator_of_notMem
    (fun h => hR (isProductive_of_isGrowKept (show G.IsGrowKept (n + 1) p from h))),
    ENNReal.zero_div, ENNReal.zero_div]

/-- **The renormalised restricted shares are a share profile** on the productive restriction, at
unnormalised shares of finite share scale. -/
theorem isShareProfile_renormalizedRestrictedShares {sp : ∀ R, G.Production R → ℝ≥0∞}
    (hu : G.IsUnnormalizedShares sp) (hs : ∀ R, G.shareScale sp R ≠ ⊤) :
    G.productiveRestriction.IsShareProfile (G.renormalizedRestrictedShares sp) := by
  have h0 := fun R => (restrictedShareScale_pos hu R).ne'
  have hT := fun R => ne_top_of_le_ne_top (hs R.1) (restrictedShareScale_le sp R)
  refine ⟨fun R p => ⟨ENNReal.div_pos (hu R.1 p.1).1.ne' (hT R),
    ENNReal.div_ne_top (hu R.1 p.1).2 (h0 R)⟩, fun R => ?_⟩
  have he : ∀ p, G.renormalizedRestrictedShares sp R p =
      sp R.1 p.1 * (G.productiveRestriction.shareScale (fun R p => sp R.1 p.1) R)⁻¹ :=
    fun p => div_eq_mul_inv _ _
  rw [shareScale_apply, tsum_congr he, ENNReal.tsum_mul_right]
  exact ENNReal.mul_inv_cancel (h0 R) (hT R)

/-- **Under a charge floor the grow values at a productive rule tend to the least fixed point of
the productive restriction at the renormalised profile**, at unnormalised shares of finite share
scale; no productive skeleton. -/
theorem tendsto_growValue_productiveRestriction {γ : ∀ R, G.Production R → ℝ≥0}
    (hF : G.HasChargeFloor γ) {sp : ∀ R, G.Production R → ℝ≥0∞} (hu : G.IsUnnormalizedShares sp)
    (hs : ∀ R, G.shareScale sp R ≠ ⊤) (R : {R : V // G.IsProductive R}) :
    Tendsto (fun n => G.growValue γ sp n R.1) atTop
      (𝓝 (G.productiveRestriction.chargedLfp (fun R p => γ R.1 p.1)
        (G.renormalizedRestrictedShares sp) R)) := by
  have hF' : G.productiveRestriction.HasChargeFloor fun R p => γ R.1 p.1 := by
    obtain ⟨c, hc, h⟩ := hF
    exact ⟨c, hc, fun R p => h R.1 p.1⟩
  refine (tendsto_growValue G.productive_productiveRestriction hF'
    (isShareProfile_renormalizedRestrictedShares hu hs) R).congr fun n => ?_
  exact growValue_productiveRestriction γ hu hs n R

/-- **The limit lies below the skeleton's least fixed point**: under a charge floor, at
unnormalised shares of share scale at most one, the least fixed point of the productive restriction
at the renormalised profile is at most the skeleton's least fixed point at every productive rule. -/
theorem chargedLfp_renormalizedRestrictedShares_le {γ : ∀ R, G.Production R → ℝ≥0}
    (hF : G.HasChargeFloor γ) {sp : ∀ R, G.Production R → ℝ≥0∞} (hu : G.IsUnnormalizedShares sp)
    (hs : ∀ R, G.shareScale sp R ≤ 1) (R : {R : V // G.IsProductive R}) :
    G.productiveRestriction.chargedLfp (fun R p => γ R.1 p.1)
      (G.renormalizedRestrictedShares sp) R ≤ G.chargedLfp γ sp R.1 := by
  have hx : ∀ S, ¬ G.IsProductive S → G.chargedLfp γ sp S = ⊤ := fun S hS =>
    (chargedLfp_eq_top_iff_not_isProductive hu hF hs).mpr hS
  have heq := chargedLfp_productiveRestriction γ sp hx
  refine (chargedLfp_le_of_isSupersolution (G := G.productiveRestriction)
    (y := fun S => G.chargedLfp γ sp S.1) ?_) R
  intro S
  have h1 := congrFun (chargedPhiAtShares_chargedLfp (G := G.productiveRestriction)
    (fun R p => γ R.1 p.1) (fun R p => sp R.1 p.1)) S
  rw [heq] at h1
  refine le_of_le_of_eq ?_ h1
  rw [chargedPhiAtShares_apply, chargedPhiAtShares_apply]
  refine ENNReal.inv_le_inv.mpr (ENNReal.tsum_le_tsum fun p => ?_)
  refine ENNReal.div_le_div_right ?_ _
  change sp S.1 p.1 ≤ sp S.1 p.1 / G.productiveRestriction.shareScale (fun R p => sp R.1 p.1) S
  refine ENNReal.le_div_iff_mul_le (Or.inl (restrictedShareScale_pos hu S).ne')
    (Or.inl (ne_top_of_le_ne_top ENNReal.one_ne_top
      ((restrictedShareScale_le sp S).trans (hs S.1)))) |>.mpr ?_
  exact mul_le_of_le_one_right' ((restrictedShareScale_le sp S).trans (hs S.1))

/-- **Strictly below at a phantom**: under a charge floor, at unnormalised shares of share scale at
most one, at a productive rule with a production referencing a rule that is not productive, the
least fixed point of the productive restriction at the renormalised profile is strictly below the
skeleton's least fixed point. -/
theorem chargedLfp_renormalizedRestrictedShares_lt {γ : ∀ R, G.Production R → ℝ≥0}
    (hF : G.HasChargeFloor γ) {sp : ∀ R, G.Production R → ℝ≥0∞}
    (hu : G.IsUnnormalizedShares sp) (hs1 : ∀ R, G.shareScale sp R ≤ 1)
    (R : {R : V // G.IsProductive R}) {p : G.Production R.1} {S : V} (hpS : G.mult R.1 p S ≠ 0)
    (hS : ¬ G.IsProductive S) :
    G.productiveRestriction.chargedLfp (fun R p => γ R.1 p.1)
      (G.renormalizedRestrictedShares sp) R < G.chargedLfp γ sp R.1 := by
  set c := G.productiveRestriction.shareScale (fun R p => sp R.1 p.1) R
  set x := G.chargedLfp γ sp R.1
  set x'' := G.productiveRestriction.chargedLfp (fun R p => γ R.1 p.1)
    (G.renormalizedRestrictedShares sp)
  have hc0 : c ≠ 0 := (restrictedShareScale_pos hu R).ne'
  have hcT : c ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    ((restrictedShareScale_le sp R).trans (hs1 R.1))
  -- the restricted share mass is strictly below one
  have hc1 : c < 1 := by
    set s := {p : G.Production R.1 | ∀ S, G.mult R.1 p S ≠ 0 → G.IsProductive S}
    have hp : p ∈ sᶜ := fun h => hS (h S hpS)
    have hcs : c = ∑' q, s.indicator (sp R.1) q := tsum_subtype s (sp R.1)
    have hsplit : G.shareScale sp R.1 =
        ∑' q, s.indicator (sp R.1) q + ∑' q, sᶜ.indicator (sp R.1) q := by
      rw [← ENNReal.tsum_add, shareScale_apply]
      exact tsum_congr fun q => (congrFun (Set.indicator_self_add_compl s (sp R.1)) q).symm
    have hcomp : sp R.1 p ≤ ∑' q, sᶜ.indicator (sp R.1) q := by
      rw [← Set.indicator_of_mem hp (sp R.1)]
      exact ENNReal.le_tsum p
    calc c < c + sp R.1 p := ENNReal.lt_add_right hcT (hu R.1 p).1.ne'
      _ ≤ G.shareScale sp R.1 := by rw [hsplit, hcs]; gcongr
      _ ≤ 1 := hs1 R.1
  have hx : ∀ S, ¬ G.IsProductive S → G.chargedLfp γ sp S = ⊤ := fun S hS =>
    (chargedLfp_eq_top_iff_not_isProductive hu hF hs1).mpr hS
  have heq := chargedLfp_productiveRestriction γ sp hx
  have hle : x'' ≤ fun S => G.chargedLfp γ sp S.1 := fun S =>
    chargedLfp_renormalizedRestrictedShares_le hF hu hs1 S
  have hxT : x ≠ ⊤ := fun h =>
    ((chargedLfp_eq_top_iff_not_isProductive hu hF hs1).mp h) R.2
  have hpos := hF.hasPerRuleChargeFloor.hasPositiveRuleFloor
    fun R => ne_top_of_le_ne_top ENNReal.one_ne_top (hs1 R)
  have hx0 : x ≠ 0 := (chargedLfp_pos hpos R.1).ne'
  -- the renormalised operator is `c` times the restricted one
  have hscale : ∀ y : {R : V // G.IsProductive R} → ℝ≥0∞,
      G.productiveRestriction.chargedPhiAtShares (fun R p => γ R.1 p.1)
        (G.renormalizedRestrictedShares sp) y R =
      c * G.productiveRestriction.chargedPhiAtShares (fun R p => γ R.1 p.1)
        (fun R p => sp R.1 p.1) y R := fun y => by
    rw [chargedPhiAtShares_apply, chargedPhiAtShares_apply]
    have : ∀ q : G.productiveRestriction.Production R,
        G.renormalizedRestrictedShares sp R q /
          G.productiveRestriction.prodCharge (fun R p => γ R.1 p.1) y q =
        sp R.1 q.1 / G.productiveRestriction.prodCharge (fun R p => γ R.1 p.1) y q * c⁻¹ :=
      fun q => by
        rw [show G.renormalizedRestrictedShares sp R q = sp R.1 q.1 / c from rfl,
          div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
        ring
    rw [tsum_congr this, ENNReal.tsum_mul_right,
      ENNReal.mul_inv (Or.inr (ENNReal.inv_ne_top.mpr hc0))
        (Or.inr (ENNReal.inv_ne_zero.mpr hcT)), inv_inv, mul_comm]
  have h1 : x'' R = c * G.productiveRestriction.chargedPhiAtShares (fun R p => γ R.1 p.1)
      (fun R p => sp R.1 p.1) x'' R := by
    rw [← hscale]
    exact (congrFun (chargedPhiAtShares_chargedLfp (G := G.productiveRestriction) _ _) R).symm
  have h2 : G.productiveRestriction.chargedPhiAtShares (fun R p => γ R.1 p.1)
      (fun R p => sp R.1 p.1) x'' R ≤ x := by
    have hm := (G.productiveRestriction.chargedPhiAtShares (fun R p => γ R.1 p.1)
      (fun R p => sp R.1 p.1)).monotone hle R
    have hfix := congrFun (chargedPhiAtShares_chargedLfp (G := G.productiveRestriction)
      (fun R p => γ R.1 p.1) (fun R p => sp R.1 p.1)) R
    rw [heq] at hfix
    exact hm.trans_eq hfix
  calc x'' R = c * _ := h1
    _ ≤ c * x := by gcongr
    _ < 1 * x := by
        have := ENNReal.mul_lt_mul_right hx0 hxT hc1
        rwa [mul_comm x, mul_comm x] at this
    _ = x := one_mul x

end CountableSkeleton

end PricedGrammars

end
