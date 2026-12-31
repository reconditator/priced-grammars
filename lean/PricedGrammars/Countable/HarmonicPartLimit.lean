/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.HarmonicPart
import PricedGrammars.Countable.EscapeEquation
import PricedGrammars.Countable.PricedLawUnderFloor
import PricedGrammars.Countable.TruncationBracketsGeneral

/-!
# The harmonic part is a decreasing limit

At a solved charge `x` of a closed share profile, the solved charge splits as the expected charge
`y = Σ_k M^k d` of the law it prices plus the harmonic part `𝔥`
(`CountableSkeleton.IsSolvedCharge.expectedCharge_add_harmonicPart`), where `M` and `d` are
the mean matrix and the charge per node of the priced law. The partial sums `y_n = Σ_{k<n} M^k d`
increase to `y`, so `x − y_n` decreases to `𝔥`. Under a charge floor at a share profile of a
productive skeleton the solved charge itself is the decreasing limit of the upper brackets
`Φ^n(bnd)` (the iterates of the charged operator from the structural bound), and `Φ^n(bnd) − y_n`
decreases to `𝔥` as well: the harmonic part is a limit from above of differences of an upper bracket
of the solved charge and a lower bracket of the law's expected charge.

## Main results

* `CountableSkeleton.IsSolvedCharge.antitone_tendsto_sub_partialSum_harmonicPart` — at every
  solved charge of a closed share profile, at every rule, `x − y_n` is nonincreasing in `n` and
  tends to `𝔥`; no other hypothesis.
* `CountableSkeleton.harmonicPart_limit_from_above` — on a productive skeleton, at a charge with a
  floor and a share profile, at the least fixed point `x = Γ̄_sp`: at every rule `x − y_n` and
  `Φ^n(bnd) − y_n` are nonincreasing in `n`, lie above `𝔥`, and tend to `𝔥`.

## Modeling decisions

* `y_n(R) = Σ_{k<n} (M^k • d)(R)` is the `n`-th partial sum of the series
  `CountableSkeleton.expectedCharge_apply` defining the expected charge of the priced law
  `CountableSkeleton.pricingOutput γ m x`.
* The differences are truncated subtractions in `[0, ∞]`; at the limit they are exact because the
  solved charge is finite.

## Scope

The statements are about limits in `[0, ∞]`; nothing here formalises computability (no
computable presentation and no computable real is defined). The bracket form is stated under the
hypotheses of the truncation brackets (productive, charge floor, share profile) only.

## Tags

countable skeleton, harmonic part, solved charge, expected charge, truncation brackets
-/

@[expose] public section

open Finset Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞}

/-- **The harmonic part is the decreasing limit of the solved charge minus the partial sums of
the law's expected charge**: at a solved charge `x` of a closed share profile, at every rule,
`x − Σ_{k<n} M^k d` is nonincreasing in `n` and tends to `𝔥`. -/
theorem IsSolvedCharge.antitone_tendsto_sub_partialSum_harmonicPart {x : V → ℝ≥0∞}
    (hx : G.IsSolvedCharge γ m x) (hm : G.IsClosedShareProfile m) (R : V) :
    Antitone (fun n => x R - ∑ k ∈ range n, (G.meanMatrix (G.pricingOutput γ m x) ^ k •
        G.chargePerNode γ (G.pricingOutput γ m x)) R) ∧
      Tendsto (fun n => x R - ∑ k ∈ range n, (G.meanMatrix (G.pricingOutput γ m x) ^ k •
        G.chargePerNode γ (G.pricingOutput γ m x)) R) atTop (𝓝 (G.harmonicPart γ m x R)) := by
  set f : ℕ → ℝ≥0∞ := fun k => (G.meanMatrix (G.pricingOutput γ m x) ^ k •
    G.chargePerNode γ (G.pricingOutput γ m x)) R
  have hsplit := congrFun (hx.expectedCharge_add_harmonicPart hm) R
  have hy : G.expectedCharge γ (G.pricingOutput γ m x) R = ∑' k, f k :=
    expectedCharge_apply _ _ R
  have hyx : ∑' k, f k ≠ ⊤ := by
    rw [← hy]
    exact ne_top_of_le_ne_top (hx.ne_top R) (by rw [← hsplit]; exact le_self_add)
  refine ⟨fun a b hab => tsub_le_tsub_left (sum_le_sum_of_subset (range_mono hab)) _, ?_⟩
  have h := ENNReal.Tendsto.sub (tendsto_const_nhds (x := x R)) (ENNReal.tendsto_nat_tsum f)
    (Or.inr hyx)
  convert h using 2
  rw [← hy, ← hsplit, Pi.add_apply, ENNReal.add_sub_cancel_left (hy ▸ hyx)]

/-- **The harmonic part is a limit from above.** On a productive skeleton, at a charge with a
floor and a share profile `sp`, let `x = Γ̄_sp` be the solved charge, `y_n = Σ_{k<n} M^k d` the
partial sums of the expected charge of the law it prices, and `Φ^n(bnd)` the upper brackets of
`x`. At every rule, `x − y_n` and `Φ^n(bnd) − y_n` are nonincreasing in `n`, lie above `𝔥`, and
tend to `𝔥`. -/
theorem harmonicPart_limit_from_above (hG : G.Productive) (hfl : G.HasChargeFloor γ)
    (hsp : G.IsShareProfile m) (R : V) :
    Antitone (fun n => G.chargedLfp γ m R - ∑ k ∈ range n,
        (G.meanMatrix (G.pricingOutput γ m (G.chargedLfp γ m)) ^ k •
          G.chargePerNode γ (G.pricingOutput γ m (G.chargedLfp γ m))) R) ∧
      Tendsto (fun n => G.chargedLfp γ m R - ∑ k ∈ range n,
        (G.meanMatrix (G.pricingOutput γ m (G.chargedLfp γ m)) ^ k •
          G.chargePerNode γ (G.pricingOutput γ m (G.chargedLfp γ m))) R) atTop
        (𝓝 (G.harmonicPart γ m (G.chargedLfp γ m) R)) ∧
      Antitone (fun n => (G.chargedPhiAtShares γ m)^[n] (G.structuralBound γ m) R -
        ∑ k ∈ range n, (G.meanMatrix (G.pricingOutput γ m (G.chargedLfp γ m)) ^ k •
          G.chargePerNode γ (G.pricingOutput γ m (G.chargedLfp γ m))) R) ∧
      (∀ n, G.harmonicPart γ m (G.chargedLfp γ m) R ≤
        (G.chargedPhiAtShares γ m)^[n] (G.structuralBound γ m) R -
          ∑ k ∈ range n, (G.meanMatrix (G.pricingOutput γ m (G.chargedLfp γ m)) ^ k •
            G.chargePerNode γ (G.pricingOutput γ m (G.chargedLfp γ m))) R) ∧
      Tendsto (fun n => (G.chargedPhiAtShares γ m)^[n] (G.structuralBound γ m) R -
        ∑ k ∈ range n, (G.meanMatrix (G.pricingOutput γ m (G.chargedLfp γ m)) ^ k •
          G.chargePerNode γ (G.pricingOutput γ m (G.chargedLfp γ m))) R) atTop
        (𝓝 (G.harmonicPart γ m (G.chargedLfp γ m) R)) := by
  set x := G.chargedLfp γ m
  set f : ℕ → ℝ≥0∞ := fun k => (G.meanMatrix (G.pricingOutput γ m x) ^ k •
    G.chargePerNode γ (G.pricingOutput γ m x)) R
  have hx : G.IsSolvedCharge γ m x :=
    isSolvedCharge_chargedLfp_of_hasChargeFloor hG hsp hfl
  obtain ⟨h1, h2⟩ := hx.antitone_tendsto_sub_partialSum_harmonicPart hsp.isClosedShareProfile R
  obtain ⟨-, hanti, hbr, hlim⟩ :=
    truncation_brackets_of_hasChargeFloor hsp.1 hfl fun R => (hsp.2 R).le
  have hmono : Monotone fun n => ∑ k ∈ range n, f k :=
    fun a b hab => sum_le_sum_of_subset (range_mono hab)
  have hyx : ∑' k, f k ≠ ⊤ := by
    have hsplit := congrFun (hx.expectedCharge_add_harmonicPart hsp.isClosedShareProfile) R
    rw [← expectedCharge_apply]
    exact ne_top_of_le_ne_top (hx.ne_top R) (by rw [← hsplit]; exact le_self_add)
  have h3 : Antitone fun n => (G.chargedPhiAtShares γ m)^[n] (G.structuralBound γ m) R -
      ∑ k ∈ range n, f k := fun a b hab => tsub_le_tsub (hanti hab R) (hmono hab)
  refine ⟨h1, h2, h3, fun n => ?_, ?_⟩
  · exact (h1.le_of_tendsto h2 n).trans (tsub_le_tsub_right ((hbr n).2 R) _)
  · have h := ENNReal.Tendsto.sub (hlim R).2 (ENNReal.tendsto_nat_tsum f) (Or.inr hyx)
    have h' := ENNReal.Tendsto.sub (tendsto_const_nhds (x := x R))
      (ENNReal.tendsto_nat_tsum f) (Or.inr hyx)
    rw [tendsto_nhds_unique h' h2] at h
    exact h

end CountableSkeleton

end PricedGrammars
