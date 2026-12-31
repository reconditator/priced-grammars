/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Computability.Semicomputable
public import PricedGrammars.Countable.ComputablePresentation
public import PricedGrammars.Countable.ConductanceSeries
import PricedGrammars.Countable.ComputablePricing
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.SolvedChargeUniqueness

/-!
# Where the conductance series diverges: a charge floor, the greatest fixed point, computability

The conductance series `Σ_k 1/c_k(R)` of a countable skeleton is read off the charges and the shares
alone (`PricedGrammars.CountableSkeleton.conductanceSeries`). This module says what its divergence
gives and when it diverges.

* Under a charge floor `γ ≥ c` and shares of share scale at most `t` at every rule, the terms obey
  `c_k(R) ≤ t^{k+1}/c`. At `t ≤ 1` every term of the series is at least `c`, so the series diverges
  at every rule.
* On a productive skeleton, at unnormalised shares under the positive rule floor (RF), where the
  series diverges at every rule, the greatest fixed point of the charged operator is the least.
* On a computable presentation of productive skeletons with computable charge and share rows, at
  unnormalised shares under (RF), where the series diverges at every rule of every skeleton, the
  least fixed point is computable, uniformly in the parameter and the rule.

## Main results

* `PricedGrammars.CountableSkeleton.conductanceTerm_le_pow_div` — for a floor `c` at most every
  charge and shares of share scale at most `t` at every rule, `c_k(R) ≤ t^{k+1}/c`.
* `PricedGrammars.CountableSkeleton.conductanceSeries_eq_top_of_hasChargeFloor` — under a charge
  floor, at shares of share scale at most one at every rule, the series diverges at every rule.
* `PricedGrammars.CountableSkeleton.IsUnnormalizedShares.isPositiveCharge_of_hasPositiveRuleFloor`
  — at unnormalised shares, (RF) makes the charge positive on every production.
* `PricedGrammars.CountableSkeleton.gfp_eq_chargedLfp_of_conductanceSeries_eq_top` — on a
  productive skeleton, at unnormalised shares, under (RF), a series divergent at every rule makes
  the greatest fixed point the least.
* `CountableSkeleton.ComputablePresentation.isComputable_chargedLfp_of_conductanceSeries_eq_top`,
  on a computable presentation with computable charge and share rows, every skeleton productive,
  at unnormalised shares, under (RF), the series divergent at every rule: the least fixed point is
  computable.

## Modeling decisions

* The floor in `conductanceTerm_le_pow_div` is a named constant `c : ℝ≥0` at most every charge, so
  that it can appear in the bound; `CountableSkeleton.HasChargeFloor` is the same hypothesis with
  the constant existential and positive. The share scale bound `t` lives in `[0, ∞]`.
* The divergence statements use the series of `PricedGrammars.Countable.ConductanceSeries` as it
  stands, values in `[0, ∞]`; no finiteness of the productions at a rule is asked.
* The positive charge asked by the conductance-series bound is not a hypothesis of the
  computability theorem: at unnormalised shares it follows from (RF), since a production of charge
  zero carries the term `m_p/0 = ∞`.

## Scope

* Under a floor and share scale at most one, the uniqueness this module recovers through the series
  asks that the least fixed point be a solved charge (or that the skeleton be productive under
  (RF)); the route through the series is recorded as an `example` only.
* The bound `c_k ≤ t^{k+1}/c` gives divergence for `t ≤ 1` only. Above one nothing is said here
  about divergence or about uniqueness.
* Path divergence is not a case of the divergent series: the pass/stop chain with falling stop
  charges is path divergent while the series converges at its first rule
  (`ConductanceSeriesWitness.witness_stopDecayChain_conductanceSeries_ne_top_existsUnique`).
  So `ComputablePresentation.isComputable_chargedLfp_of_isPathDivergent` is not derived from the
  computability theorem here.
* The divergence of the series is sufficient for uniqueness and is not necessary
  (`ConductanceSeriesWitness.witness_stopDecayChain_conductanceSeries_ne_top_existsUnique`);
  no criterion in both directions is claimed.

## Tags

conductance series, charge floor, share scale, greatest fixed point, computable solved charge,
countable skeleton
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞}

/-- **The terms of the conductance series under a floor and a share scale.** If `c` is at most the
charge of every production and the shares have share scale at most `t` at every rule, then `c_k(R) ≤
t^{k+1}/c` at every rule and every `k`. -/
theorem conductanceTerm_le_pow_div {c : ℝ≥0} (hc : ∀ R (p : G.Production R), c ≤ γ R p)
    {t : ℝ≥0∞} (ht : ∀ R, G.shareScale m R ≤ t) (k : ℕ) (R : V) :
    G.conductanceTerm γ m k R ≤ t ^ (k + 1) / c := by
  induction k generalizing R with
  | zero =>
    rw [conductanceTerm_zero, zero_add, pow_one]
    calc ∑' p, m R p / (γ R p : ℝ≥0∞) ≤ ∑' p, m R p / (c : ℝ≥0∞) :=
          ENNReal.tsum_le_tsum fun p => ENNReal.div_le_div_left (by exact_mod_cast hc R p) _
      _ = G.shareScale m R / c := by
          simp only [div_eq_mul_inv, ENNReal.tsum_mul_right, shareScale]
      _ ≤ t / c := by gcongr; exact ht R
  | succ k ih =>
    rw [conductanceTerm_succ]
    calc ∑' p, m R p * ⨆ (S : V) (_ : G.mult R p S ≠ 0),
          G.conductanceTerm γ m k S / (G.mult R p S : ℝ≥0∞)
        ≤ ∑' p, m R p * (t ^ (k + 1) / c) := by
          refine ENNReal.tsum_le_tsum fun p => ?_
          gcongr
          refine iSup₂_le fun S hS => ?_
          calc G.conductanceTerm γ m k S / (G.mult R p S : ℝ≥0∞)
              ≤ G.conductanceTerm γ m k S := by
                refine ENNReal.div_le_of_le_mul ?_
                have h1 : (1 : ℝ≥0∞) ≤ (G.mult R p S : ℝ≥0∞) := by
                  exact_mod_cast Nat.one_le_iff_ne_zero.mpr hS
                calc G.conductanceTerm γ m k S = G.conductanceTerm γ m k S * 1 := (mul_one _).symm
                  _ ≤ _ := by gcongr
            _ ≤ t ^ (k + 1) / c := ih S
      _ = G.shareScale m R * (t ^ (k + 1) / c) := by
          rw [shareScale, ENNReal.tsum_mul_right]
      _ ≤ t * (t ^ (k + 1) / c) := by gcongr; exact ht R
      _ = t ^ (k + 1 + 1) / c := by rw [← mul_div_assoc, ← pow_succ']

/-- **Under a charge floor at share scale at most one the conductance series diverges** at every
rule: every term `1/c_k(R)` is at least the floor. -/
theorem conductanceSeries_eq_top_of_hasChargeFloor (hfl : G.HasChargeFloor γ)
    (hms : ∀ R, G.shareScale m R ≤ 1) (R : V) : G.conductanceSeries γ m R = ⊤ := by
  obtain ⟨c, hc0, hc⟩ := hfl
  have hterm : ∀ k, (c : ℝ≥0∞) ≤ (G.conductanceTerm γ m k R)⁻¹ := fun k => by
    have h := conductanceTerm_le_pow_div hc hms k R
    rw [one_pow, one_div] at h
    calc (c : ℝ≥0∞) = ((c : ℝ≥0∞)⁻¹)⁻¹ := (inv_inv _).symm
      _ ≤ _ := ENNReal.inv_le_inv.mpr h
  refine top_le_iff.mp ?_
  calc (⊤ : ℝ≥0∞) = ∑' _ : ℕ, (c : ℝ≥0∞) :=
        (ENNReal.tsum_const_eq_top_of_ne_zero (by exact_mod_cast hc0.ne')).symm
    _ ≤ G.conductanceSeries γ m R := ENNReal.tsum_le_tsum hterm

/-- **The positive rule floor (RF) makes the charge positive** at unnormalised shares: a production
of charge zero would carry the term `m_p/0 = ∞` in the series `Σ_p m_p/γ(p)`. -/
theorem IsUnnormalizedShares.isPositiveCharge_of_hasPositiveRuleFloor
    (hm : G.IsUnnormalizedShares m) (hRF : G.HasPositiveRuleFloor γ m) : G.IsPositiveCharge γ := by
  intro R p
  by_contra h0
  have hγ : γ R p = 0 := le_antisymm (not_lt.mp h0) zero_le
  apply hRF R
  refine top_le_iff.mp ?_
  calc (⊤ : ℝ≥0∞) = m R p / (γ R p : ℝ≥0∞) := by
        rw [hγ, ENNReal.coe_zero, ENNReal.div_zero (hm R p).1.ne']
    _ ≤ ∑' p, m R p / (γ R p : ℝ≥0∞) := ENNReal.le_tsum p

/-- **A divergent conductance series makes the greatest fixed point the least.** On a productive
skeleton, at unnormalised shares under the positive rule floor (RF), if the conductance series
diverges at every rule, the greatest fixed point of the charged operator is the least fixed point.
-/
theorem gfp_eq_chargedLfp_of_conductanceSeries_eq_top (hP : G.Productive)
    (hm : G.IsUnnormalizedShares m) (hRF : G.HasPositiveRuleFloor γ m)
    (h : ∀ R, G.conductanceSeries γ m R = ⊤) :
    OrderHom.gfp (G.chargedPhiAtShares γ m) = G.chargedLfp γ m := by
  have hγ := hm.isPositiveCharge_of_hasPositiveRuleFloor hRF
  have hgfp := isSolvedCharge_gfp hP hm hRF
  have hΓ := isSolvedCharge_chargedLfp_of_isSolvedCharge hRF hgfp
  exact funext fun R => eq_chargedLfp_of_conductanceSeries_eq_top hγ hm hΓ (h R) hgfp

/-- Under a charge floor at share scale at most one, uniqueness of the solved charge through the
conductance series (when the least fixed point is a solved charge); the shipped
`eq_chargedLfp_of_hasChargeFloor` asks less. -/
example (hfl : G.HasChargeFloor γ) (hm : G.IsUnnormalizedShares m)
    (hms : ∀ R, G.shareScale m R ≤ 1) (hΓ : G.IsSolvedCharge γ m (G.chargedLfp γ m))
    {y : V → ℝ≥0∞} (hy : G.IsSolvedCharge γ m y) : y = G.chargedLfp γ m :=
  funext fun R => eq_chargedLfp_of_conductanceSeries_eq_top
    (HasPerRuleChargeFloor.isPositiveCharge fun _ => by
      obtain ⟨c, hc0, hc⟩ := hfl; exact ⟨c, hc0, hc _⟩)
    hm hΓ (conductanceSeries_eq_top_of_hasChargeFloor hfl hms R) hy

namespace ComputablePresentation

variable {α : Type*} [Primcodable α] [Primcodable V] {G : α → CountableSkeleton V}
  {γ : ∀ a R, (G a).Production R → ℝ≥0} {m : ∀ a R, (G a).Production R → ℝ≥0∞}

/-- **Computable where the conductance series diverges.** On a computable presentation with
computable charge and share rows, every skeleton productive, at unnormalised shares under the
positive rule floor (RF): if the conductance series diverges at every rule of every skeleton, the
least fixed point is computable, uniformly in the parameter and the rule. No charge floor and no
share-scale bound is asked. -/
theorem isComputable_chargedLfp_of_conductanceSeries_eq_top (P : ComputablePresentation G)
    (hγ : P.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hmc : P.IsComputableRow m)
    (hP : ∀ a, (G a).Productive) (hm : ∀ a, (G a).IsUnnormalizedShares (m a))
    (hRF : ∀ a, (G a).HasPositiveRuleFloor (γ a) (m a))
    (h : ∀ a R, (G a).conductanceSeries (γ a) (m a) R = ⊤) :
    ENNReal.IsComputable fun q : α × V ↦ (G q.1).chargedLfp (γ q.1) (m q.1) q.2 :=
  P.isComputable_chargedLfp_of_gfp_eq hγ hmc hRF fun a =>
    gfp_eq_chargedLfp_of_conductanceSeries_eq_top (hP a) (hm a) (hRF a) (h a)

end ComputablePresentation

end CountableSkeleton

end PricedGrammars
