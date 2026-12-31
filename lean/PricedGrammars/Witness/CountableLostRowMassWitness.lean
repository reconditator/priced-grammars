/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableChartWitness
public import PricedGrammars.Witness.CountableLeastFixedPointWitness

/-!
# Lost row mass: a limit of profiles on a rule with infinitely many productions

On the one-rule skeleton `R → a_1 | a_2 | …` with every production terminal, the closed share
profiles `sp_t` with share `1/2` at `a_1` and `1/2` at `a_{t+2}` converge production by production
to the shares `1/2` at `a_1` and `0` elsewhere, which sum to `1/2`: the limit of profiles on a
rule with infinitely many productions can be a sub-probability vector, the missing share escaping to
the point at infinity of the rule's productions. Whether that share is paid out as probability
depends on the charge. At the unit charge every `sp_t` prices the rule at `1` with probability `1/2`
on `a_{t+2}`, while the limit shares price it at `2`. At the charge `γ(a_k) = k` the solved charges
tend to `2` and the probability of `a_{t+2}` tends to `0`.

## Main definitions

* `CountableSkeleton.LeastFixedPointWitness.lostShares` — the shares `sp_t`.
* `CountableSkeleton.LeastFixedPointWitness.limitShares` — their production-wise limit.
* `CountableSkeleton.ChartWitness.succCharge` — the charge `γ(a_k) = k`, used here.

## Main results

* `CountableSkeleton.LeastFixedPointWitness.isClosedShareProfile_lostShares`,
  `CountableSkeleton.LeastFixedPointWitness.tendsto_lostShares`,
  `CountableSkeleton.LeastFixedPointWitness.shareScale_limitShares` — each `sp_t` is a closed share
  profile, `sp_t → limitShares` production-wise, and the limit has share scale `1/2`.
* `CountableSkeleton.LeastFixedPointWitness.chargedLfp_terminalSkeleton` — on the one rule the
  least fixed point is the rule floor `(Σ_k m_k/γ_k)⁻¹`, at every charge and shares.
* `CountableSkeleton.LeastFixedPointWitness.chargedLfp_unit_lostShares`,
  `CountableSkeleton.LeastFixedPointWitness.pricingOutput_unit_lostShares`,
  `CountableSkeleton.LeastFixedPointWitness.chargedLfp_unit_limitShares` — at the unit
  charge: `x = 1` and `P(a_{t+2}) = 1/2` at every `t`, and `x = 2` at the limit shares.
* `CountableSkeleton.LeastFixedPointWitness.tendsto_chargedLfp_succ_lostShares`,
  `CountableSkeleton.LeastFixedPointWitness.tendsto_pricingOutput_succ_lostShares` — at
  `γ(a_k) = k`: `x_t → 2` and `P(a_{t+2}) → 0`.

## Modeling decisions

* **Indices.** The production `k : ℕ` is `a_{k+1}`; `sp_t` puts `1/2` on `k = 0` and on
  `k = t + 1`; the charge `γ(a_k) = k` is `k + 1` at index `k`.
* **Closed profiles.** `sp_t` has zero shares, so it is a closed share profile.

## Scope

This module is a witness: one hand-built skeleton; nothing here is a result about every
admissible grammar. No topology on profiles is defined; the convergence is production by
production.

## Tags

witness, countable skeleton, rule with infinitely many productions, closed share profile, lost row
mass
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace LeastFixedPointWitness

open ChartWitness (succCharge)

/-- **The shares `sp_t`**: `1/2` at `a_1` (index `0`) and `1/2` at `a_{t+2}` (index `t + 1`). -/
def lostShares (t : ℕ) : ∀ R, terminalSkeleton.Production R → ℝ≥0∞ := fun _ (k : ℕ) =>
  if k = 0 then 2⁻¹ else if k = t + 1 then 2⁻¹ else 0

/-- **The limit shares**: `1/2` at `a_1`, `0` elsewhere. -/
def limitShares : ∀ R, terminalSkeleton.Production R → ℝ≥0∞ := fun _ (k : ℕ) =>
  if k = 0 then 2⁻¹ else 0

/-- **On the one rule the least fixed point is the rule floor** `(Σ_k m_k/γ_k)⁻¹`. -/
theorem chargedLfp_terminalSkeleton (γ : ∀ R, terminalSkeleton.Production R → ℝ≥0)
    (m : ∀ R, terminalSkeleton.Production R → ℝ≥0∞) :
    terminalSkeleton.chargedLfp γ m () = (∑' k, m () k / (γ () k : ℝ≥0∞))⁻¹ := by
  rw [← chargedPhiAtShares_chargedLfp, chargedPhiAtShares_apply]
  simp_rw [prodCharge_terminalSkeleton]

/-- A series over the row with two nonzero terms, at `a_1` and `a_{t+2}`. -/
theorem tsum_lostShares_div (t : ℕ) (γ : ∀ R, terminalSkeleton.Production R → ℝ≥0) :
    ∑' k, lostShares t () k / (γ () k : ℝ≥0∞) =
      2⁻¹ / (γ () (0 : ℕ) : ℝ≥0∞) + 2⁻¹ / (γ () (t + 1 : ℕ) : ℝ≥0∞) := by
  rw [tsum_eq_sum (s := {0, t + 1}) fun k hk => ?_]
  · rw [Finset.sum_pair (Nat.succ_ne_zero t).symm]
    simp [lostShares]
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [lostShares, hk.1, hk.2]

/-- **Each `sp_t` is a closed share profile.** Here `sp_t` puts `1/2` on `a_1` and `1/2` on
`a_{t+2}`, on the one-rule skeleton `R → a_1 | a_2 | …`. -/
theorem isClosedShareProfile_lostShares (t : ℕ) : terminalSkeleton.IsClosedShareProfile (lostShares
    t) :=
  fun R => by
    have h := tsum_lostShares_div t terminalSkeleton.unitCharge
    simp only [unitCharge, ENNReal.coe_one, div_one] at h
    rw [shareScale_apply]
    exact h.trans ENNReal.inv_two_add_inv_two

/-- **The shares converge production by production** to the limit shares. -/
theorem tendsto_lostShares (k : terminalSkeleton.Production ()) :
    Tendsto (fun t => lostShares t () k) atTop (𝓝 (limitShares () k)) := by
  refine tendsto_atTop_of_eventually_const (i₀ := (k : ℕ)) fun t ht => ?_
  change (if (k : ℕ) = 0 then 2⁻¹ else if (k : ℕ) = t + 1 then 2⁻¹ else 0) =
    if (k : ℕ) = 0 then 2⁻¹ else 0
  rw [if_neg (Nat.lt_succ_of_le ht).ne]

/-- **The limit shares have share scale `1/2`**: a sub-probability vector. -/
theorem shareScale_limitShares : terminalSkeleton.shareScale limitShares () = 2⁻¹ := by
  rw [shareScale_apply, tsum_eq_single (0 : ℕ) fun k hk => by simp [limitShares, hk]]
  simp [limitShares]

/-- **At the unit charge `sp_t` prices the rule at `1`.** Here `sp_t` puts `1/2` on `a_1` and `1/2`
on `a_{t+2}`, on the one-rule skeleton `R → a_1 | a_2 | …`. -/
theorem chargedLfp_unit_lostShares (t : ℕ) :
    terminalSkeleton.chargedLfp terminalSkeleton.unitCharge (lostShares t) () = 1 := by
  rw [chargedLfp_terminalSkeleton, tsum_lostShares_div]
  simp [unitCharge, ENNReal.inv_two_add_inv_two]

/-- **At the unit charge the probability of `a_{t+2}` is `1/2`** at every `t`. -/
theorem pricingOutput_unit_lostShares (t : ℕ) :
    terminalSkeleton.pricingOutput terminalSkeleton.unitCharge (lostShares t)
      (terminalSkeleton.chargedLfp terminalSkeleton.unitCharge (lostShares t)) () (t + 1 : ℕ) =
      2⁻¹ := by
  rw [pricingOutput_apply, prodCharge_terminalSkeleton, chargedLfp_unit_lostShares]
  simp [lostShares, unitCharge]

/-- **At the unit charge the limit shares price the rule at `2`.** -/
theorem chargedLfp_unit_limitShares :
    terminalSkeleton.chargedLfp terminalSkeleton.unitCharge limitShares () = 2 := by
  rw [chargedLfp_terminalSkeleton,
    tsum_eq_single (0 : ℕ) fun k hk => by simp [limitShares, hk]]
  simp [limitShares, unitCharge]

/-- The solved charge of the shares `sp_t`, `1/2` at `a_1` and `1/2` at `a_{t+2}`, at the charge
`γ(a_k) = k`: `(1/2 + 1/(2(t + 2)))⁻¹`. -/
theorem chargedLfp_succ_lostShares (t : ℕ) :
    terminalSkeleton.chargedLfp succCharge (lostShares t) () =
      (2⁻¹ + 2⁻¹ / ((t : ℝ≥0∞) + 2))⁻¹ := by
  rw [chargedLfp_terminalSkeleton, tsum_lostShares_div]
  simp only [succCharge]
  push_cast
  rw [add_assoc, one_add_one_eq_two]
  simp

/-- `t + 2 → ∞` in `[0, ∞]`. -/
theorem tendsto_natCast_add_two : Tendsto (fun t : ℕ => (t : ℝ≥0∞) + 2) atTop (𝓝 ⊤) := by
  have h := ENNReal.tendsto_nat_nhds_top.comp (tendsto_add_atTop_nat 2)
  refine h.congr fun t => ?_
  simp

/-- `2⁻¹/(t + 2) → 0`. -/
theorem tendsto_inv_two_div :
    Tendsto (fun t : ℕ => (2⁻¹ : ℝ≥0∞) / ((t : ℝ≥0∞) + 2)) atTop (𝓝 0) := by
  simpa using ENNReal.Tendsto.const_div tendsto_natCast_add_two (Or.inr (by simp))

/-- **At `γ(a_k) = k` the solved charges tend to `2`.** These are the solved charges at the shares
`sp_t`: `sp_t` puts `1/2` on `a_1` and `1/2` on `a_{t+2}`, on the one-rule skeleton `R → a_1 | a_2 |
…`. -/
theorem tendsto_chargedLfp_succ_lostShares :
    Tendsto (fun t => terminalSkeleton.chargedLfp succCharge (lostShares t) ()) atTop
      (𝓝 2) := by
  simp_rw [chargedLfp_succ_lostShares]
  have h := (tendsto_const_nhds (x := (2⁻¹ : ℝ≥0∞))).add tendsto_inv_two_div
  rw [add_zero] at h
  have h' := tendsto_inv_iff.mpr h
  rwa [inv_inv] at h'

/-- **At `γ(a_k) = k` the probability of `a_{t+2}` tends to `0`** as `t → ∞`. Here, on the one rule
`R → a_1 | a_2 | …`, the probabilities are the pricing output of the shares `sp_t`, `1/2` at `a_1`
and `1/2` at `a_{t+2}`, at the least fixed point. -/
theorem tendsto_pricingOutput_succ_lostShares :
    Tendsto (fun t => terminalSkeleton.pricingOutput succCharge (lostShares t)
      (terminalSkeleton.chargedLfp succCharge (lostShares t)) () (t + 1 : ℕ)) atTop
      (𝓝 0) := by
  have hden : Tendsto (fun t : ℕ => ((succCharge () (t + 1 : ℕ) : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 ⊤) := by
    simp only [succCharge]
    push_cast
    simpa [add_assoc, one_add_one_eq_two] using tendsto_natCast_add_two
  have hnum : Tendsto (fun t => lostShares t () (t + 1 : ℕ) *
      terminalSkeleton.chargedLfp succCharge (lostShares t) ()) atTop (𝓝 (2⁻¹ * 2)) := by
    have hl : ∀ t : ℕ, lostShares t () (t + 1 : ℕ) = 2⁻¹ := fun t => by simp [lostShares]
    simp_rw [hl]
    exact ENNReal.Tendsto.const_mul tendsto_chargedLfp_succ_lostShares (Or.inr (by simp))
  have h := ENNReal.Tendsto.div hnum (Or.inr ENNReal.top_ne_zero) hden (Or.inr (by simp))
  simp only [ENNReal.div_top] at h
  refine h.congr fun t => ?_
  rw [pricingOutput_apply, prodCharge_terminalSkeleton]

end LeastFixedPointWitness

end CountableSkeleton

end PricedGrammars

end
