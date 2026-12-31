/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.DepthUnrolled
public import PricedGrammars.Countable.LawRates
public import PricedGrammars.Countable.LeastShareScale
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegKernel.GlobalRateIrreducible
import PricedGrammars.Countable.DialDepthUnrolled
import PricedGrammars.Countable.LeastShareScaleByClass

/-!
# The dial's copy level by level, and the unit charge at an attained global rate

On the uncapped depth-unrolled skeleton `G^{[∞]}` at the dial `𝔰`, with shares `m` read at every
depth:
* the iterates from zero of the copy's charged operator stay level-scaled: the `n`-th iterate at
  `(R, k)` is `𝔰^{-k}` times the `n`-th iterate from zero of the charged operator at the
  unnormalised shares `𝔰 m` at `R`;
* the copy's charges `γ(p)𝔰^{-(k+1)}` tend to zero along the levels at `𝔰 > 1` (production by
  production, and uniformly under a ceiling), so the copy has no charge floor there; at `𝔰 ≤ 1` a
  floor of `γ` is one of the copy (`CountableSkeleton.hasChargeFloor_depthUnrolledCharge`).
For a law with an irreducible mean matrix whose global rate is finite and attained, the unit
charge's discounted expected charge at share scale `ρ_glob` is a dial vector with
`d + M_Q y = ρ_glob y`: the unit charge realises the least share scale of the floored charges at
the rate itself (no floored charge has a dial vector below the rate,
`CountableSkeleton.globalRate_le_of_isDialVector`).

## Main results

* `CountableSkeleton.iterate_chargedPhiAtShares_depthUnrolled_zero` — `𝔰 ≠ 0`, any shares: the
  iterates from zero of the copy are level-scaled.
* `CountableSkeleton.depthUnrolledCharge_le_of_ceiling`,
  `CountableSkeleton.tendsto_depthUnrolledCharge`,
  `CountableSkeleton.not_hasChargeFloor_depthUnrolledCharge` — a ceiling bounds level `k` by
  `γ_max 𝔰^{-(k+1)}`; at `𝔰 > 1` every copy charge tends to zero along the levels, and (with a
  rule) the copy has no charge floor.
* `CountableSkeleton.isDialVector_unitCharge_globalRate_of_isGlobalRateAttained` — irreducible
  `M_Q`, `ρ_glob` finite and attained: the unit charge's dial vector at share scale `ρ_glob`.

## Modeling decisions

* **Iterates from zero** are `(⇑Φ)^[n] 0` of the charged operator
  `CountableSkeleton.chargedPhiAtShares`, the sequence the library compares with the least fixed
  point.
* **The dial `𝔰 ∈ ℝ≥0`** with `𝔰 ≠ 0`, as in `CountableSkeleton.depthUnrolledCharge`.

## Scope

* Whether the copy has finite fixed points other than its least one at `𝔰 > 1` is not treated.
* The attained case uses irreducibility only through the rule-independence of the rate and of its
  attainment; no finiteness of the row sums of `M_Q` is assumed.

## Tags

countable skeleton, dial, depth unrolling, iterates from zero, charge floor, global rate,
unit charge
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology

open NonnegKernel PowerSeries Filter

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-! ### Iterates from zero stay level-scaled -/

/-- **The copy's iterates from zero are level-scaled**: at the dial `𝔰 ≠ 0`, with shares `m` read
at every depth, the `n`-th iterate from zero of the copy's charged operator at `(R, k)` is `𝔰^{-k}`
times the `n`-th iterate from zero of `Φ_{𝔰m}` at `R`. -/
theorem iterate_chargedPhiAtShares_depthUnrolled_zero (γ : ∀ R, G.Production R → ℝ≥0)
    {s : ℝ≥0} (hs : s ≠ 0) (m : ∀ R, G.Production R → ℝ≥0∞) (n : ℕ) :
    (⇑(G.depthUnrolled.chargedPhiAtShares (G.depthUnrolledCharge γ s)
        (G.depthUnrolledRows m)))^[n] 0 =
      fun x => ((s : ℝ≥0∞)⁻¹) ^ x.2 *
        (⇑(G.chargedPhiAtShares γ ((s : ℝ≥0∞) • m)))^[n] 0 x.1 := by
  induction n with
  | zero => funext x; simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    funext x
    rw [Function.iterate_succ_apply', chargedPhiAtShares_depthUnrolled_levelScaled γ hs]

/-! ### The copy's charges along the levels -/

/-- **A ceiling bounds the copy's charges level by level**: under `γ ≤ γ_max`, the copy's charge at
level `k` is at most `γ_max 𝔰^{-(k+1)}`. -/
theorem depthUnrolledCharge_le_of_ceiling {γ : ∀ R, G.Production R → ℝ≥0} {C : ℝ≥0}
    (hC : ∀ R p, γ R p ≤ C) (s : ℝ≥0) (R : V) (k : ℕ) (p : G.Production R) :
    G.depthUnrolledCharge γ s (R, k) p ≤ C * s⁻¹ ^ (k + 1) := by
  rw [depthUnrolledCharge_apply]
  gcongr
  exact hC R p

/-- **At `𝔰 > 1` the copy's charges tend to zero along the levels**: for every production,
`γ(p)𝔰^{-(k+1)} → 0` as `k → ∞`. -/
theorem tendsto_depthUnrolledCharge (γ : ∀ R, G.Production R → ℝ≥0) {s : ℝ≥0} (hs : 1 < s)
    (R : V) (p : G.Production R) :
    Tendsto (fun k : ℕ => G.depthUnrolledCharge γ s (R, k) p) atTop (𝓝 0) := by
  simp_rw [depthUnrolledCharge_apply, pow_succ]
  have h : Tendsto (fun k : ℕ => s⁻¹ ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one bot_le (inv_lt_one_of_one_lt₀ hs)
  simpa [mul_assoc] using (h.mul_const s⁻¹).const_mul (γ R p)

/-- **At `𝔰 > 1` the copy has no charge floor**, on a nonempty rule set, whatever the charge. -/
theorem not_hasChargeFloor_depthUnrolledCharge [Nonempty V] (γ : ∀ R, G.Production R → ℝ≥0)
    {s : ℝ≥0} (hs : 1 < s) : ¬ G.depthUnrolled.HasChargeFloor (G.depthUnrolledCharge γ s) := by
  rintro ⟨c, hc0, hc⟩
  obtain ⟨R⟩ := ‹Nonempty V›
  obtain ⟨p⟩ := G.nonempty R
  have h := (tendsto_depthUnrolledCharge γ hs R p).eventually (gt_mem_nhds hc0)
  obtain ⟨k, hk⟩ := h.exists
  exact absurd (hc (R, k) p) (not_le.mpr hk)

/-! ### The unit charge at an attained global rate -/

/-- **At a finite attained global rate the unit charge realises it**: for a law with an irreducible
mean matrix whose global rate `ρ_glob` (at a rule `o`) is finite and attained, the unit charge's
discounted expected charge at share scale `ρ_glob` is a dial vector, with
`d + M_Q y = ρ_glob y`. -/
theorem isDialVector_unitCharge_globalRate_of_isGlobalRateAttained (Q : G.ProperLaw)
    (hK : (G.meanMatrix Q.rows).IsIrreducible) {o : V} (hρ : G.globalRate Q.rows o ≠ ⊤)
    (h : G.IsGlobalRateAttained Q.rows o) :
    G.IsDialVector G.unitCharge Q.rows (G.globalRate Q.rows o)
        (G.discountedExpectedCharge G.unitCharge Q.rows (G.globalRate Q.rows o)) ∧
      G.chargePerNode G.unitCharge Q.rows + G.meanMatrix Q.rows •
          G.discountedExpectedCharge G.unitCharge Q.rows (G.globalRate Q.rows o) =
        G.globalRate Q.rows o •
          G.discountedExpectedCharge G.unitCharge Q.rows (G.globalRate Q.rows o) := by
  have hρ0 : G.globalRate Q.rows o ≠ 0 := fun h0 =>
    hK.convergenceNorm_ne_zero o (le_antisymm (h0 ▸ convergenceNorm_le_rowGrowthRate _ o)
      bot_le)
  refine ⟨isDialVector_unitCharge_of_evalENNReal_ne_top Q hρ0 hρ fun R => ?_,
    (isLeast_discountedExpectedCharge _ _ hρ0 hρ).1⟩
  rw [isGlobalRateAttained_iff] at h
  have hR := (hK.isRowGrowthRateAttained_iff o R).1 h
  rw [isRowGrowthRateAttained_iff, hK.rowGrowthRate_eq R o] at hR
  exact hR

end CountableSkeleton

end PricedGrammars
