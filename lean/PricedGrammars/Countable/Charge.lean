/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Shares

/-!
# Charges on a countable skeleton: positivity, floors, extremes

A charge gives every production a finite nonnegative number `γ(p)`. On a countable skeleton a rule
may have infinitely many productions, so the least and the largest charge are an infimum and a
supremum that need not be attained, and the least charge can be `0` although every charge is
positive. This module names the charge's positivity (on every production and on the active ones),
the charge floor and the per-rule charge floor as predicates with a witness constant, the infimum
and the supremum of the charge in `[0, ∞]`, bounded charges and the unit charge, and the two
conditions that read the charge against shares: (RF), a finite series `Σ_p m_p/γ(p)` at every rule,
and path divergence (PD), with the implications between the floors and these conditions.

## Main definitions

* `CountableSkeleton.IsPositiveCharge`, `CountableSkeleton.IsActiveCharge` — `γ(p) > 0` on every
  production; on every production of every rule reachable from a start.
* `CountableSkeleton.HasChargeFloor`, `CountableSkeleton.HasPerRuleChargeFloor` — some `c > 0` at
  most every charge; at every rule some `c_R > 0` at most every charge of that rule.
* `CountableSkeleton.leastCharge`, `CountableSkeleton.maxCharge` — `γ_min` and `γ_max`, the
  infimum and the supremum of the charge over all productions, in `[0, ∞]`.
* `CountableSkeleton.IsBoundedCharge`, `CountableSkeleton.unitCharge` — some finite bound above
  every charge; the charge `γ ≡ 1`.
* `CountableSkeleton.HasPositiveRuleFloor`, `CountableSkeleton.IsProductionPath`,
  `CountableSkeleton.IsPathDivergent` — (RF): `Σ_p m_p/γ(p) < ∞` at every rule; a path of
  productions each referencing the rule of the next; (PD): (RF) and divergent charge along every
  path.

## Main results

* `CountableSkeleton.hasChargeFloor_iff_leastCharge_pos` — a charge floor exists iff the infimum of
  the charge is positive; no hypothesis.
* `CountableSkeleton.isBoundedCharge_iff_maxCharge_ne_top` — the charge is bounded iff its
  supremum is finite; no hypothesis.
* `CountableSkeleton.HasChargeFloor.hasPerRuleChargeFloor`,
  `CountableSkeleton.HasPerRuleChargeFloor.isPositiveCharge` — a charge floor gives a per-rule
  charge floor, which gives a positive charge.
* `CountableSkeleton.HasPerRuleChargeFloor.hasPositiveRuleFloor`,
  `CountableSkeleton.HasPerRuleChargeFloor.hasPositiveRuleFloor_of_isShareProfile` — a per-rule
  charge floor gives (RF) at all shares of finite share scale at every rule, in particular at every
  share profile.
* `CountableSkeleton.HasChargeFloor.isPathDivergent`,
  `CountableSkeleton.HasChargeFloor.isPathDivergent_of_isShareProfile` — a charge floor gives (PD)
  at all shares of finite share scale at every rule, in particular at every share profile.

## Modeling decisions

* **A charge is a function, finite by type.** `γ : ∀ R, G.Production R → ℝ≥0`; positivity is a
  predicate, not part of the type, so that the function and its positivity enter a statement
  separately; without positivity it is a nonnegative function in place of the charge.
* **Floors are predicates with a witness.** A floor is "some `c > 0` is at most every charge", never
  a defined minimum: on a rule with infinitely many productions the infimum of positive charges can
  be `0`.
* **Extremes in `[0, ∞]`.** `leastCharge` and `maxCharge` are `⨅` and `⨆` in `ℝ≥0∞`, which are
  always the true infimum and supremum (`⊤` and `0` on a skeleton with no rule); the floor and
  boundedness predicates agree with their positivity and finiteness by the two equivalences above.
* **(RF) and (PD) at unnormalised shares.** Both conditions are stated at any shares `m`; at a
  share profile they are the conditions on a profile. The implications from the floors need only a
  finite share scale at every rule, which every profile has; the path in (PD) is any sequence of
  productions each referencing the rule of the next.
* **Over every production.** Positivity, floors and extremes are read over all productions; on a
  preconditioned skeleton every production is active. `IsActiveCharge` is positivity on the
  productions reachable from a start.

## Scope

No charged operator or law is read here; the rule floor `Φ_m(0)` and its agreement with (RF) are in
`PricedGrammars/Countable/PricingSystem.lean`. Nothing is claimed about a cost family producing a
charge, nor about (RF) or (PD) without a floor.

## Tags

countable skeleton, charge, charge floor, per-rule charge floor, least charge, bounded charge,
path divergence
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} (G : CountableSkeleton V)

/-- A charge is **positive** when every production carries a strictly positive charge. -/
def IsPositiveCharge (γ : ∀ R, G.Production R → ℝ≥0) : Prop := ∀ R (p : G.Production R), 0 < γ R p

/-- A charge is **positive on the active productions** of a start `s`: strictly positive on every
production of every rule reachable from `s`. -/
def IsActiveCharge (s : V) (γ : ∀ R, G.Production R → ℝ≥0) : Prop :=
  ∀ R : V, G.Reach s R → ∀ p : G.Production R, 0 < γ R p

/-- A **charge floor**: some `c > 0` is at most the charge of every production. -/
def HasChargeFloor (γ : ∀ R, G.Production R → ℝ≥0) : Prop :=
  ∃ c : ℝ≥0, 0 < c ∧ ∀ R (p : G.Production R), c ≤ γ R p

/-- A **per-rule charge floor**: at every rule some `c_R > 0` is at most the charge of every
production of that rule. -/
def HasPerRuleChargeFloor (γ : ∀ R, G.Production R → ℝ≥0) : Prop :=
  ∀ R, ∃ c : ℝ≥0, 0 < c ∧ ∀ p : G.Production R, c ≤ γ R p

/-- The **least charge** `γ_min`: the infimum of the charge over all productions, in `[0, ∞]`;
it need not be attained. -/
def leastCharge (γ : ∀ R, G.Production R → ℝ≥0) : ℝ≥0∞ := ⨅ R, ⨅ p : G.Production R, (γ R p : ℝ≥0∞)

/-- The **largest charge** `γ_max`: the supremum of the charge over all productions, in `[0, ∞]`;
it need not be attained. -/
def maxCharge (γ : ∀ R, G.Production R → ℝ≥0) : ℝ≥0∞ := ⨆ R, ⨆ p : G.Production R, (γ R p : ℝ≥0∞)

/-- The charge is **bounded**: some finite constant lies above the charge of every production. -/
def IsBoundedCharge (γ : ∀ R, G.Production R → ℝ≥0) : Prop :=
  ∃ C : ℝ≥0, ∀ R (p : G.Production R), γ R p ≤ C

/-- The **unit charge** `γ ≡ 1`. -/
def unitCharge : ∀ R, G.Production R → ℝ≥0 := fun _ _ => 1

/-- **(RF)**: at every rule the series `Σ_{p ∈ out(R)} m_p/γ(p)` is finite, i.e. the rule floor
`Φ_m(0)(R)` is positive. At `γ(p) = 0` the term is `∞` where `m_p ≠ 0` and `0` where `m_p = 0`. -/
def HasPositiveRuleFloor (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞) :
    Prop :=
  ∀ R, ∑' p, m R p / (γ R p : ℝ≥0∞) ≠ ⊤

/-- A **path of productions**: rules `R n` and productions `p n ∈ out(R n)`, each production
referencing the rule of the next. -/
def IsProductionPath (R : ℕ → V) (p : ∀ n, G.Production (R n)) : Prop :=
  ∀ n, G.mult (R n) (p n) (R (n + 1)) ≠ 0

/-- **Path divergence (PD)**: the positive rule floor (RF), and the charges sum to `∞` along every
path of productions. -/
def IsPathDivergent (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞) : Prop :=
  G.HasPositiveRuleFloor γ m ∧
    ∀ (R : ℕ → V) (p : ∀ n, G.Production (R n)), G.IsProductionPath R p →
      ∑' n, (γ (R n) (p n) : ℝ≥0∞) = ⊤

variable {G}

/-- The unit charge is positive. -/
theorem isPositiveCharge_unitCharge : G.IsPositiveCharge G.unitCharge := fun _ _ => one_pos

/-- The unit charge has a charge floor. -/
theorem hasChargeFloor_unitCharge : G.HasChargeFloor G.unitCharge :=
  ⟨1, one_pos, fun _ _ => le_rfl⟩

/-- A positive charge is positive on the active productions of every start. -/
theorem IsPositiveCharge.isActiveCharge {γ : ∀ R, G.Production R → ℝ≥0}
    (h : G.IsPositiveCharge γ) (s : V) : G.IsActiveCharge s γ :=
  fun R _ p => h R p

/-- On a preconditioned skeleton, positivity on the active productions is positivity. -/
theorem IsActiveCharge.isPositiveCharge {s : V} {γ : ∀ R, G.Production R → ℝ≥0}
    (h : G.IsActiveCharge s γ) (hs : G.IsPreconditioned s) : G.IsPositiveCharge γ :=
  fun R p => h R (hs R) p

/-- The least charge is at most the charge of every production. -/
theorem leastCharge_le (γ : ∀ R, G.Production R → ℝ≥0) (R : V) (p : G.Production R) :
    G.leastCharge γ ≤ γ R p :=
  (iInf_le _ R).trans (iInf_le _ p)

/-- Every charge lies below the largest charge. -/
theorem le_maxCharge (γ : ∀ R, G.Production R → ℝ≥0) (R : V) (p : G.Production R) :
    (γ R p : ℝ≥0∞) ≤ G.maxCharge γ :=
  (le_iSup (fun p : G.Production R => (γ R p : ℝ≥0∞)) p).trans
    (le_iSup (fun R => ⨆ p : G.Production R, (γ R p : ℝ≥0∞)) R)

/-- **A charge floor exists iff the least charge is positive.** -/
theorem hasChargeFloor_iff_leastCharge_pos (γ : ∀ R, G.Production R → ℝ≥0) :
    G.HasChargeFloor γ ↔ 0 < G.leastCharge γ := by
  constructor
  · rintro ⟨c, hc, hle⟩
    exact (ENNReal.coe_pos.mpr hc).trans_le (le_iInf₂ fun R p => ENNReal.coe_le_coe.mpr (hle R p))
  · intro h
    have hlt : min (G.leastCharge γ) 1 ≠ ⊤ := (min_le_right _ _).trans_lt ENNReal.one_lt_top |>.ne
    refine ⟨(min (G.leastCharge γ) 1).toNNReal, ?_, fun R p => ?_⟩
    · exact ENNReal.toNNReal_pos (lt_min h one_pos).ne' hlt
    · rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hlt]
      exact (min_le_left _ _).trans (leastCharge_le γ R p)

/-- **The charge is bounded iff the largest charge is finite.** -/
theorem isBoundedCharge_iff_maxCharge_ne_top (γ : ∀ R, G.Production R → ℝ≥0) :
    G.IsBoundedCharge γ ↔ G.maxCharge γ ≠ ⊤ := by
  constructor
  · rintro ⟨C, hC⟩
    exact ((iSup₂_le fun R p => ENNReal.coe_le_coe.mpr (hC R p)).trans_lt
      ENNReal.coe_lt_top).ne
  · intro h
    refine ⟨(G.maxCharge γ).toNNReal, fun R p => ?_⟩
    rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal h]
    exact le_maxCharge γ R p

/-- A charge floor gives a per-rule charge floor. -/
theorem HasChargeFloor.hasPerRuleChargeFloor {γ : ∀ R, G.Production R → ℝ≥0}
    (h : G.HasChargeFloor γ) : G.HasPerRuleChargeFloor γ := by
  obtain ⟨c, hc, hle⟩ := h
  exact fun R => ⟨c, hc, hle R⟩

/-- A per-rule charge floor gives a positive charge. -/
theorem HasPerRuleChargeFloor.isPositiveCharge {γ : ∀ R, G.Production R → ℝ≥0}
    (h : G.HasPerRuleChargeFloor γ) : G.IsPositiveCharge γ := by
  intro R p
  obtain ⟨c, hc, hle⟩ := h R
  exact hc.trans_le (hle p)

/-- **A per-rule charge floor gives the positive rule floor (RF)** at all shares of finite share
scale at every rule: `Σ_p m_p/γ(p) ≤ ms_R(m)/c_R`, with `ms_R(m)` the share scale at `R` and `c_R`
the charge floor of the rule. -/
theorem HasPerRuleChargeFloor.hasPositiveRuleFloor {γ : ∀ R, G.Production R → ℝ≥0}
    (h : G.HasPerRuleChargeFloor γ) {m : ∀ R, G.Production R → ℝ≥0∞}
    (hm : ∀ R, G.shareScale m R ≠ ⊤) : G.HasPositiveRuleFloor γ m := by
  intro R
  obtain ⟨c, hc, hle⟩ := h R
  have hc' : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hc.ne'
  refine ne_top_of_le_ne_top (b := G.shareScale m R / c) ?_ ?_
  · exact ENNReal.div_ne_top (hm R) hc'
  · rw [shareScale_apply, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun p => ?_
    rw [← div_eq_mul_inv]
    exact ENNReal.div_le_div_left (ENNReal.coe_le_coe.mpr (hle p)) _

/-- **A per-rule charge floor gives the positive rule floor (RF) at every share profile.** -/
theorem HasPerRuleChargeFloor.hasPositiveRuleFloor_of_isShareProfile
    {γ : ∀ R, G.Production R → ℝ≥0} (h : G.HasPerRuleChargeFloor γ)
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsShareProfile m) : G.HasPositiveRuleFloor γ m :=
  h.hasPositiveRuleFloor fun R => by rw [hm.2 R]; exact ENNReal.one_ne_top

/-- **A charge floor gives path divergence (PD)** at all shares of finite share scale at every
rule: (RF) by the per-rule floor, and every path of productions carries at least the floor at each
step. -/
theorem HasChargeFloor.isPathDivergent {γ : ∀ R, G.Production R → ℝ≥0} (h : G.HasChargeFloor γ)
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : ∀ R, G.shareScale m R ≠ ⊤) :
    G.IsPathDivergent γ m := by
  refine ⟨h.hasPerRuleChargeFloor.hasPositiveRuleFloor hm, fun R p _ => ?_⟩
  obtain ⟨c, hc, hle⟩ := h
  refine top_le_iff.mp ?_
  calc (⊤ : ℝ≥0∞) = ∑' _ : ℕ, (c : ℝ≥0∞) :=
        (ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.coe_ne_zero.mpr hc.ne')).symm
    _ ≤ ∑' n, (γ (R n) (p n) : ℝ≥0∞) :=
        ENNReal.tsum_le_tsum fun n => ENNReal.coe_le_coe.mpr (hle (R n) (p n))

/-- **A charge floor gives path divergence (PD) at every share profile.** -/
theorem HasChargeFloor.isPathDivergent_of_isShareProfile {γ : ∀ R, G.Production R → ℝ≥0}
    (h : G.HasChargeFloor γ) {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsShareProfile m) :
    G.IsPathDivergent γ m :=
  h.isPathDivergent fun R => by rw [hm.2 R]; exact ENNReal.one_ne_top

end CountableSkeleton

end PricedGrammars

end
