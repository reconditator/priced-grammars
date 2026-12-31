/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.RuleCut
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Topology.Metrizable.Real
import PricedGrammars.Countable.ClosedShareLimit
import PricedGrammars.Countable.ZeroShareDeletion

/-!
# Pricing productions out by raising their charges, with dead rules allowed

Price a set of productions out by raising their charges to infinity, keeping the charges of the
other productions and the shares of all of them. On finitely many rules with finitely many
productions at a positive charge and unnormalised shares of share scale at most one, with a
production kept at every rule, the least fixed points converge at every rule, in `[0, ∞]`, to the
least fixed point at the kept shares (the shares of the priced-out productions set to zero), with no
monotonicity asked of the charges. Along increasing charges, at finite shares and under the positive
rule floor (RF) at the first charge, the convergence, and the increase, hold on every countable
skeleton (`CountableSkeleton.tendsto_chargedLfp_keptShares_of_tendsto_charge`). The limit is `∞`
exactly at the rules that are not productive among the kept productions (the dead rules of the mask)
and finite elsewhere, where it is the least fixed point of the kept skeleton's productive
restriction at the kept shares, not renormalised; no rule need stay productive. At every rule where
the limit is finite the pricing output converges at every production to the pricing output at the
kept shares: zero at every priced-out production and at every production into a dead rule.

## Main results

* `CountableSkeleton.tendsto_chargedLfp_of_tendsto_charge_top_of_finite` — the least fixed points
  converge at every rule to the least fixed point at the kept shares.
* `CountableSkeleton.tendsto_pricingOutput_chargedLfp_of_tendsto_charge_top_of_finite` — at every
  rule where the limit is finite, the pricing output converges at every production.
* The limit is read by `CountableSkeleton.eq_chargedLfp_of_isFixedPt_of_support_of_finite` at the
  kept shares: `∞` exactly off the rules productive among the kept productions.

## Modeling decisions

* The priced-out productions are `B R` at every rule; the kept shares are
  `CountableSkeleton.keptShares m (fun R ↦ (B R)ᶜ)`. Every rule keeps a production.
* Along `t` the charges `γ_t` agree with `γ` off the priced-out productions and tend to `∞` on them
  (as values in `[0, ∞]`); no monotonicity is asked for the convergence.

## Scope

* Only finitely many rules with finitely many productions are treated.
* Nothing is claimed of the pricing output at the dead rules, where the least fixed points tend to
  `∞`.

## Tags

countable skeleton, mask, kept shares, dead rule, least fixed point, charge to infinity
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- The limiting harmonic mean with the priced-out charges at `∞` is the charged operator at the
kept shares. -/
theorem inv_tsum_ite_top_eq_chargedPhiAtShares_keptShares (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (B : ∀ R, Set (G.Production R))
    [∀ R p, Decidable (p ∈ B R)] (L : V → ℝ≥0∞) (R : V) :
    (∑' p, m R p / ((if p ∈ B R then ⊤ else (γ R p : ℝ≥0∞)) +
      ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * L S))⁻¹ =
      G.chargedPhiAtShares γ (G.keptShares m fun R ↦ (B R)ᶜ) L R := by
  rw [chargedPhiAtShares_apply]
  congr 1
  refine tsum_congr fun p ↦ ?_
  by_cases hp : p ∈ B R
  · simp [hp, keptShares_apply, ENNReal.div_top]
  · simp [hp, keptShares_apply, prodCharge]

/-- **Pricing productions out by raising their charges to `∞`**: on finitely many rules with
finitely many productions, at a positive charge `γ` and unnormalised shares of share scale at most
one at every rule, with a kept production at every rule, if the charges `γ_t` agree with `γ` off
the priced-out productions and tend to `∞` on them, the least fixed points converge at every rule,
in `[0, ∞]`, to the least fixed point at the kept shares. -/
theorem tendsto_chargedLfp_of_tendsto_charge_top_of_finite [Finite V]
    (hrow : G.HasFiniteProductions) {γ : ∀ R, G.Production R → ℝ≥0} (hγ : G.IsPositiveCharge γ)
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsUnnormalizedShares m)
    (hms : ∀ R, G.shareScale m R ≤ 1) {B : ∀ R, Set (G.Production R)}
    (hkeep : ∀ R, (B R)ᶜ.Nonempty) {γt : ℕ → ∀ R, G.Production R → ℝ≥0}
    (hoff : ∀ t R p, p ∉ B R → γt t R p = γ R p)
    (hon : ∀ R p, p ∈ B R → Tendsto (fun t ↦ (γt t R p : ℝ≥0∞)) atTop (𝓝 ⊤)) (R : V) :
    Tendsto (fun t ↦ G.chargedLfp (γt t) m R) atTop
      (𝓝 (G.chargedLfp γ (G.keptShares m fun R ↦ (B R)ᶜ) R)) := by
  classical
  set k := G.keptShares m fun R ↦ (B R)ᶜ
  have hkf : ∀ R p, k R p ≠ ⊤ := fun R p ↦ by
    simp only [k, keptShares_apply]
    exact ne_top_of_le_ne_top (hm R p).2 (Set.indicator_le_self _ _ p)
  have hkne : ∀ R, ({p | k R p ≠ 0} : Set (G.Production R)).Nonempty := fun R ↦ by
    obtain ⟨p, hp⟩ := hkeep R
    exact ⟨p, by simpa [k, keptShares_apply, (hm R p).1.ne'] using hp⟩
  have hks : ∀ R, G.shareScale k R ≤ 1 := fun R ↦
    (ENNReal.tsum_le_tsum fun p ↦ Set.indicator_le_self _ _ p).trans (hms R)
  have hmf : ∀ R p, m R p ≠ ⊤ := fun R p ↦ (hm R p).2
  set g : ∀ R, G.Production R → ℝ≥0∞ := fun R p ↦ if p ∈ B R then ⊤ else (γ R p : ℝ≥0∞)
  have hg : ∀ R p, g R p ≠ 0 := fun R p ↦ by
    by_cases hp : p ∈ B R
    · simp [g, hp]
    · simp [g, hp, (hγ R p).ne']
  have hγt : ∀ R p, Tendsto (fun t ↦ (γt t R p : ℝ≥0∞)) atTop (𝓝 (g R p)) := fun R p ↦ by
    by_cases hp : p ∈ B R
    · simp only [g, if_pos hp]
      exact hon R p hp
    · simp only [g, if_neg hp, hoff _ R p hp]
      exact tendsto_const_nhds
  refine tendsto_pi_nhds.1 (tendsto_nhds_of_unique_mapClusterPt fun y hy ↦ ?_) R
  obtain ⟨ψ, hψ, hxψ⟩ := hy.tendsto_subseq
  have hfix : G.chargedPhiAtShares γ k y = y := by
    funext R
    have h1 := tendsto_chargedPhiAtShares_of_tendsto (l := atTop) (γt := fun t ↦ γt (ψ t))
      (g := g) (mt := fun _ ↦ m) (m := m) hrow R (fun p ↦ (hγt R p).comp hψ.tendsto_atTop)
      (hg R) (fun _ ↦ tendsto_const_nhds) (hmf R) hxψ
    rw [inv_tsum_ite_top_eq_chargedPhiAtShares_keptShares γ m B y R] at h1
    have h2 : Tendsto (fun t ↦ G.chargedPhiAtShares (γt (ψ t)) m
        ((fun t ↦ G.chargedLfp (γt t) m) ∘ ψ <| t) R) atTop (𝓝 (y R)) := by
      simp only [Function.comp_apply, chargedPhiAtShares_chargedLfp]
      exact tendsto_pi_nhds.1 hxψ R
    exact tendsto_nhds_unique h1 h2
  exact (eq_chargedLfp_of_isFixedPt_of_support_of_finite hrow hγ hkf hkne hks hfix).1

/-- **The law converges where the masked limit is finite**: on finitely many rules with finitely
many productions, at a positive charge `γ` and unnormalised shares of share scale at most one at
every rule, with a kept production at every rule and charges `γ_t` that agree with `γ` off the
priced-out productions and tend to `∞` on them, at every rule where the least fixed point at the
kept shares is finite, the pricing output at the least fixed point converges at every production to
the pricing output at the kept shares. -/
theorem tendsto_pricingOutput_chargedLfp_of_tendsto_charge_top_of_finite [Finite V]
    (hrow : G.HasFiniteProductions) {γ : ∀ R, G.Production R → ℝ≥0} (hγ : G.IsPositiveCharge γ)
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsUnnormalizedShares m)
    (hms : ∀ R, G.shareScale m R ≤ 1) {B : ∀ R, Set (G.Production R)}
    (hkeep : ∀ R, (B R)ᶜ.Nonempty) {γt : ℕ → ∀ R, G.Production R → ℝ≥0}
    (hoff : ∀ t R p, p ∉ B R → γt t R p = γ R p)
    (hon : ∀ R p, p ∈ B R → Tendsto (fun t ↦ (γt t R p : ℝ≥0∞)) atTop (𝓝 ⊤)) {R : V}
    (hR : G.chargedLfp γ (G.keptShares m fun R ↦ (B R)ᶜ) R ≠ ⊤) (p : G.Production R) :
    Tendsto (fun t ↦ G.pricingOutput (γt t) m (G.chargedLfp (γt t) m) R p) atTop
      (𝓝 (G.pricingOutput γ (G.keptShares m fun R ↦ (B R)ᶜ)
        (G.chargedLfp γ (G.keptShares m fun R ↦ (B R)ᶜ)) R p)) := by
  classical
  set L := G.chargedLfp γ (G.keptShares m fun R ↦ (B R)ᶜ)
  have hx : Tendsto (fun t ↦ G.chargedLfp (γt t) m) atTop (𝓝 L) :=
    tendsto_pi_nhds.2 (tendsto_chargedLfp_of_tendsto_charge_top_of_finite hrow hγ hm hms hkeep
      hoff hon)
  by_cases hp : p ∈ B R
  · have h := tendsto_pricingOutput_of_tendsto (γt := γt) (g := fun _ _ ↦ ⊤) (mt := fun _ ↦ m)
      (m := m) (L := L) p (hon R p hp) ENNReal.top_ne_zero tendsto_const_nhds (hm R p).2 hx hR
    have h0 : G.pricingOutput γ (G.keptShares m fun R ↦ (B R)ᶜ) L R p = 0 :=
      pricingOutput_eq_zero_of_eq_zero γ L (by simp [keptShares_apply, hp])
    rw [h0]
    simpa [ENNReal.div_top] using h
  · have h := tendsto_pricingOutput_of_tendsto (γt := γt) (g := fun R p ↦ (γ R p : ℝ≥0∞))
      (mt := fun _ ↦ m) (m := m) (L := L) p
      (by simp only [hoff _ R p hp]; exact tendsto_const_nhds)
      (ENNReal.coe_ne_zero.mpr (hγ R p).ne') tendsto_const_nhds (hm R p).2 hx hR
    have hk : (G.keptShares m fun R ↦ (B R)ᶜ) R p = m R p := by
      simp [keptShares_apply, hp]
    simp only [pricingOutput, hk]
    exact h

end CountableSkeleton

end PricedGrammars
