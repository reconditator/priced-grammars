/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.GrowGrammarProductiveRestriction
public import PricedGrammars.Countable.RuleTruncationRescaled
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Countable.ProductiveRestrictionHarmonicPart
import PricedGrammars.Countable.RuleCutSandwich
import PricedGrammars.Countable.RuleTruncationOffProductive

/-!
# The limit of the rescaled rule truncation at a productive rule, under a charge floor

For an indexing `e : V → ℕ` of the rules, the rescaled rule truncation at level `N` is the least
fixed point at the kept shares of the rule truncation divided by their share scale. On a productive
skeleton under a charge floor, at shares that sum to one at every rule, it converges to the least
fixed point at the shares themselves
(`CountableSkeleton.tendsto_chargedLfp_rescaled_truncationKept`). On a skeleton that need not be
productive, a production referencing a rule that is not productive is never kept, so the limit at a
productive rule forgets it: under a charge floor, at unnormalised shares of finite share scale, the
rescaled rule truncation converges at every productive rule to the least fixed point of the
productive restriction at the renormalised shares — at every productive rule, the shares of the
productions whose references are all productive, divided by their sum.

## Main definitions

* `CountableSkeleton.truncationKeptRestricted` — the kept productions of the rule truncation,
  read on the productive restriction.

## Main results

* `CountableSkeleton.tendsto_chargedLfp_rescaled_truncationKept_productiveRestriction` — at a
  productive rule of any countable skeleton, under a charge floor at unnormalised shares of finite
  share scale, the rescaled rule truncation tends to the least fixed point of the productive
  restriction at the renormalised shares `CountableSkeleton.renormalizedRestrictedShares`.
* `CountableSkeleton.chargedLfp_productiveRestriction_of_eq_zero` — at shares vanishing on every
  production that references a rule that is not productive, the least fixed point at a productive
  rule is the productive restriction's; any charge, no other hypothesis on the shares.
* `CountableSkeleton.rescaled_truncationKeptRestricted` — the rescaled kept shares of the rule
  truncation on the productive restriction, at the renormalised shares, are the skeleton's, at
  unnormalised shares of finite share scale.

## Modeling decisions

* The productive restriction and its renormalised shares are the library's
  `CountableSkeleton.productiveRestriction` and `CountableSkeleton.renormalizedRestrictedShares`;
  the rule truncation and its rescaling are those of
  `PricedGrammars.Countable.RuleTruncationRescaled`. The indexing is any map `e : V → ℕ`.
* The share hypotheses are unnormalised shares of finite share scale at every rule; a share
  profile is the case of share scale one. The convergence is in `[0, ∞]`.

## Scope

* The limit is stated at a productive rule only; the convergence at a rule that is not
  productive is not treated here.
* Whether the limit equals the least fixed point at the shares themselves is not treated here.
* No rate is stated, and the charge floor is not dropped here.

## Tags

countable skeleton, rule truncation, productive restriction, renormalised shares, least fixed
point
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **Shares that vanish off the productive references live on the productive restriction**: at
shares vanishing on every production that references a rule that is not productive, the least
fixed point at a productive rule is the productive restriction's; any charge. -/
theorem chargedLfp_productiveRestriction_of_eq_zero (γ : ∀ R, G.Production R → ℝ≥0)
    {μ : ∀ R, G.Production R → ℝ≥0∞}
    (hμ : ∀ R (p : G.Production R), ¬ (∀ S, G.mult R p S ≠ 0 → G.IsProductive S) → μ R p = 0)
    (R : {R : V // G.IsProductive R}) :
    G.productiveRestriction.chargedLfp (fun R p ↦ γ R.1 p.1) (fun R p ↦ μ R.1 p.1) R =
      G.chargedLfp γ μ R.1 := by
  refine congrFun (chargedLfp_productiveRestriction γ μ fun S hS ↦ ?_) R
  -- off the productive rules every share vanishes, so the operator is `∞` there
  rw [← congrFun (chargedPhiAtShares_chargedLfp γ μ) S, chargedPhiAtShares_apply,
    ENNReal.inv_eq_top, ENNReal.tsum_eq_zero]
  intro p
  rw [hμ S p fun h ↦ hS (.step p h), ENNReal.zero_div]

/-- The kept productions of the rule truncation, read on the productive restriction. -/
def truncationKeptRestricted (e : V → ℕ) (N : ℕ) :
    ∀ R, Set (G.productiveRestriction.Production R) :=
  fun R ↦ {p | p.1 ∈ G.truncationKept e N R.1}

/-- A kept production of the rule truncation references productive rules only. -/
theorem isProductive_of_mem_truncationKept {e : V → ℕ} {N : ℕ} {R : V} {p : G.Production R}
    (hp : p ∈ G.truncationKept e N R) : ∀ S, G.mult R p S ≠ 0 → G.IsProductive S :=
  fun S hS ↦ (hp S hS).isProductive

/-- On the productive restriction the rescaled kept shares of the rule truncation at the
renormalised shares are the skeleton's rescaled kept shares of the rule truncation. Here `m` are
unnormalised shares of finite share scale at every rule. -/
theorem rescaled_truncationKeptRestricted {m : ∀ R, G.Production R → ℝ≥0∞}
    (hm : G.IsUnnormalizedShares m) (hs : ∀ R, G.shareScale m R ≠ ⊤) (e : V → ℕ) (N : ℕ)
    (R : {R : V // G.IsProductive R}) (p : G.productiveRestriction.Production R) :
    G.productiveRestriction.keptShares (G.renormalizedRestrictedShares m)
        (truncationKeptRestricted e N) R p /
      G.productiveRestriction.shareScale (G.productiveRestriction.keptShares
        (G.renormalizedRestrictedShares m) (truncationKeptRestricted e N)) R =
      G.keptShares m (G.truncationKept e N) R.1 p.1 /
        G.shareScale (G.keptShares m (G.truncationKept e N)) R.1 := by
  set c := G.productiveRestriction.shareScale (fun R p => m R.1 p.1) R
  have h0 : c ≠ 0 := (restrictedShareScale_pos hm R).ne'
  have hT : c ≠ ⊤ := ne_top_of_le_ne_top (hs R.1) (restrictedShareScale_le m R)
  have hk : ∀ q : G.productiveRestriction.Production R,
      G.productiveRestriction.keptShares (G.renormalizedRestrictedShares m)
        (truncationKeptRestricted e N) R q =
        G.keptShares m (G.truncationKept e N) R.1 q.1 * c⁻¹ := fun q ↦ by
    by_cases hq : q.1 ∈ G.truncationKept e N R.1
    · simp [keptShares_apply, truncationKeptRestricted, hq, renormalizedRestrictedShares,
        div_eq_mul_inv, c]
    · simp [keptShares_apply, truncationKeptRestricted, hq]
  have hscale : G.productiveRestriction.shareScale (G.productiveRestriction.keptShares
      (G.renormalizedRestrictedShares m) (truncationKeptRestricted e N)) R =
      G.shareScale (G.keptShares m (G.truncationKept e N)) R.1 * c⁻¹ := by
    rw [shareScale_apply, tsum_congr hk, ENNReal.tsum_mul_right, shareScale_apply]
    congr 1
    refine tsum_subtype_eq_of_support_subset
      (s := {q : G.Production R.1 | ∀ S, G.mult R.1 q S ≠ 0 → G.IsProductive S})
      (f := fun q ↦ G.keptShares m (G.truncationKept e N) R.1 q) fun q hq ↦ ?_
    by_contra hn
    refine hq ?_
    have : q ∉ G.truncationKept e N R.1 := fun h ↦ hn (isProductive_of_mem_truncationKept h)
    simp [keptShares_apply, this]
  rw [hk, hscale, div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inr (ENNReal.inv_ne_top.2 h0)) (Or.inr (ENNReal.inv_ne_zero.2 hT)),
    inv_inv]
  calc _ = G.keptShares m (G.truncationKept e N) R.1 p.1 *
        (G.shareScale (G.keptShares m (G.truncationKept e N)) R.1)⁻¹ * (c⁻¹ * c) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel h0 hT, mul_one]

/-- **At a productive rule the rescaled rule truncation converges to the least fixed point of the
productive restriction at the renormalised shares**, on every skeleton, under a charge floor at
unnormalised shares of finite share scale. -/
theorem tendsto_chargedLfp_rescaled_truncationKept_productiveRestriction
    {e : V → ℕ} {γ : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞}
    (hm : G.IsUnnormalizedShares m) (hs : ∀ R, G.shareScale m R ≠ ⊤) (hfl : G.HasChargeFloor γ)
    {R : V} (hR : G.IsProductive R) :
    Tendsto (fun N => G.chargedLfp γ (fun R p => G.keptShares m (G.truncationKept e N) R p /
        G.shareScale (G.keptShares m (G.truncationKept e N)) R) R) atTop
      (𝓝 (G.productiveRestriction.chargedLfp (fun R p ↦ γ R.1 p.1)
        (G.renormalizedRestrictedShares m) ⟨R, hR⟩)) := by
  have hfl' : G.productiveRestriction.HasChargeFloor fun R p ↦ γ R.1 p.1 := by
    obtain ⟨c, hc, h⟩ := hfl
    exact ⟨c, hc, fun R p ↦ h R.1 p.1⟩
  have hmono : ∀ N N', N ≤ N' → ∀ R, truncationKeptRestricted (G := G) e N R ⊆
      truncationKeptRestricted e N' R := fun N N' hNN' R p hp ↦
    truncationKept_mono N N' hNN' R.1 hp
  have hex : ∀ R (p : G.productiveRestriction.Production R),
      ∃ N, p ∈ truncationKeptRestricted e N R := fun R p ↦ by
    have hev : ∀ᶠ N in atTop, ∀ S ∈ (G.mult R.1 p.1).support, G.IsProductiveWithin e N S :=
      (Finset.eventually_all _).2 fun S hS ↦
        (p.2 S (Finsupp.mem_support_iff.mp hS)).eventually_isProductiveWithin
    obtain ⟨N, hN⟩ := hev.exists
    exact ⟨N, fun S hS ↦ hN S (Finsupp.mem_support_iff.mpr hS)⟩
  have ht := tendsto_chargedLfp_rescaled_of_isShareProfile_of_hasChargeFloor
    (isShareProfile_renormalizedRestrictedShares hm hs) hfl' hmono hex ⟨R, hR⟩
  have hN : ∀ N, G.productiveRestriction.chargedLfp (fun R p ↦ γ R.1 p.1)
      (fun R p ↦ G.productiveRestriction.keptShares (G.renormalizedRestrictedShares m)
        (truncationKeptRestricted e N) R p / G.productiveRestriction.shareScale
          (G.productiveRestriction.keptShares (G.renormalizedRestrictedShares m)
            (truncationKeptRestricted e N)) R) ⟨R, hR⟩ =
      G.chargedLfp γ (fun R p => G.keptShares m (G.truncationKept e N) R p /
        G.shareScale (G.keptShares m (G.truncationKept e N)) R) R := fun N ↦ by
    have hfun : (fun R p ↦ G.productiveRestriction.keptShares (G.renormalizedRestrictedShares m)
        (truncationKeptRestricted e N) R p / G.productiveRestriction.shareScale
          (G.productiveRestriction.keptShares (G.renormalizedRestrictedShares m)
            (truncationKeptRestricted e N)) R) = fun R p ↦
        G.keptShares m (G.truncationKept e N) R.1 p.1 /
          G.shareScale (G.keptShares m (G.truncationKept e N)) R.1 :=
      funext fun R ↦ funext fun p ↦ rescaled_truncationKeptRestricted hm hs e N R p
    rw [hfun]
    refine chargedLfp_productiveRestriction_of_eq_zero γ
      (μ := fun R p ↦ G.keptShares m (G.truncationKept e N) R p /
        G.shareScale (G.keptShares m (G.truncationKept e N)) R) (fun S q hq ↦ ?_) ⟨R, hR⟩
    have hq' : q ∉ G.truncationKept e N S := fun h ↦ hq (isProductive_of_mem_truncationKept h)
    rw [keptShares_apply, Set.indicator_of_notMem hq', ENNReal.zero_div]
  exact ht.congr hN

end CountableSkeleton

end PricedGrammars
