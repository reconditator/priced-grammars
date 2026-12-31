/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.AlmostSureExponent
public import PricedGrammars.Classical.Probability.LawExponent
public import PricedGrammars.DerivationLaw.Divergence.TwoLawDivergence
public import PricedGrammars.DerivationLaw.SizeLaw.LargestDerivationAnyCriticalClasses
public import PricedGrammars.DerivationLaw.TotalCharge.ChargeConstantOnLaw
import PricedGrammars.Classical.Probability.PowerTailOccupancy
import PricedGrammars.DerivationLaw.TotalCharge.DrawsAtPositiveCriticalHeight

/-!
# The number of distinct images of many draws from a rule of positive critical height

Draw derivations from a rule of critical height `k ≥ 1` under a proper law `Q` conditioned on
finishing, put `a = 2^{−k}` and let `C = c^s(R) / Γ(1 − a)`, `c^s` the charge constant of the
surprisal charge: the number of distinct derivations among `N` draws is `~ C N / (ln N) ^ a`
(`PricedGrammars.Skeleton.draws_of_one_le_criticalHeight`). For every map `φ` of the derivations the
number of distinct images among `N` draws is at most `b N / (ln N) ^ a` from some `N` on, for every
`b > C`; where at most `K` derivations of positive probability share an image it is at least
`(b / K) N / (ln N) ^ a`, for every `b < C`. Both hold in mean and almost surely.

## Main results

* `PricedGrammars.Skeleton.eventually_distinctCount_comp_le_conditionedDerivPMF` — the upper bound,
  for every map.
* `PricedGrammars.Skeleton.eventually_le_distinctCount_comp_conditionedDerivPMF` — the lower bound,
  where at most `K` derivations of positive probability share an image.

## Modeling decisions

* The hypothesis on `φ` is `ProbabilityTheory.Occupancy.BoundedFibers`. At the yield map the images
  are words, and `K` bounds the number of derivations of positive probability of a word.

## Scope

* The rule has positive critical height. No limit of the number of distinct images is stated, and
  where no `K` bounds the derivations that share an image only the upper bound is.

## Tags

distinct images, words, occupancy, critical class, critical height
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory ProbabilityTheory.Occupancy Topology

noncomputable section

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V} {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
  [DecidableEq V]

/-- **Distinct images, the upper bound.** At a rule of critical height `k ≥ 1`, with `a = 2^{−k}`
and `C = c^s(R) / Γ(1 − a)`, `s` the surprisal charge, for every `b > C` and every map `φ` of the
derivations the number of distinct images of `N` independent draws is at most `b N / (ln N) ^ a`
from some `N` on, in mean and almost surely. Here `Q` is a proper law, and the draws are from `Q`
conditioned on finishing at `R`. -/
theorem eventually_distinctCount_comp_le_conditionedDerivPMF {R : V} (hk : 1 ≤ G.criticalHeight Q R)
    (hR : 0 < G.extinctionVector Q R) {b : ℝ}
    (hb : G.chargeConstant Q hQ (G.codeStat Q) R /
      Real.Gamma (1 - ((2 : ℝ) ^ G.criticalHeight Q R)⁻¹) < b) {Y : Type*} (φ : G.Derivation R → Y)
          :
    (∀ᶠ N : ℕ in atTop, (∫ ω, ((distinctCount (φ ∘ ω) : ℕ) : ℝ)
        ∂(Measure.pi fun _ : Fin N => (G.conditionedDerivPMF Q hQ R hR).toMeasure)) ≤
          b * (N / Real.log N ^ ((2 : ℝ) ^ G.criticalHeight Q R)⁻¹)) ∧
      ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => (G.conditionedDerivPMF Q hQ R hR).toMeasure),
        ∀ᶠ N : ℕ in atTop, distinctCountUpto N (φ ∘ ω) ≤
          b * (N / Real.log N ^ ((2 : ℝ) ^ G.criticalHeight Q R)⁻¹) := by
  have hpos : ∀ᶠ N : ℕ in atTop, 0 < Real.log N ^ ((2 : ℝ) ^ G.criticalHeight Q R)⁻¹ / N := by
    filter_upwards [eventually_gt_atTop 1] with N hN
    exact div_pos (Real.rpow_pos_of_pos (Real.log_pos (by exact_mod_cast hN)) _)
      (by exact_mod_cast (zero_lt_one.trans hN))
  constructor
  · filter_upwards [(tendsto_distinctCount_conditionedDerivPMF hQ hk hR).eventually
      (gt_mem_nhds hb),
      hpos] with N h1 h2
    rw [← inv_div, ← div_eq_mul_inv, le_div_iff₀ h2]
    exact (mul_le_mul_of_nonneg_right (integral_distinctCount_comp_le φ N) h2.le).trans h1.le
  · filter_upwards [ae_tendsto_distinctCountUpto_conditionedDerivPMF hQ hk hR] with ω hω
    filter_upwards [hω.eventually (gt_mem_nhds hb), hpos] with N h1 h2
    rw [← inv_div, ← div_eq_mul_inv, le_div_iff₀ h2]
    exact (mul_le_mul_of_nonneg_right (distinctCountUpto_comp_le φ N ω) h2.le).trans h1.le

/-- **Distinct images, the lower bound.** At a rule of critical height `k ≥ 1`, with `a = 2^{−k}`
and `C = c^s(R) / Γ(1 − a)`, `s` the surprisal charge, for every `b < C` and every map `φ` of the
derivations under which at most `K ≥ 1` derivations of positive probability share an image, the
number of distinct images of `N` independent draws is at least `(b / K) N / (ln N) ^ a` from some
`N` on, in mean and almost surely. Here `Q` is a proper law, and the draws are from `Q` conditioned
on finishing at `R`. -/
theorem eventually_le_distinctCount_comp_conditionedDerivPMF {R : V} (hk : 1 ≤ G.criticalHeight Q R)
    (hR : 0 < G.extinctionVector Q R) {b : ℝ}
    (hb : b < G.chargeConstant Q hQ (G.codeStat Q) R /
      Real.Gamma (1 - ((2 : ℝ) ^ G.criticalHeight Q R)⁻¹)) {Y : Type*} (φ : G.Derivation R → Y)
      {K : ℕ}
    (hK0 : 0 < K) (hK : BoundedFibers φ (G.conditionedDerivPMF Q hQ R hR).toMeasure K) :
    (∀ᶠ N : ℕ in atTop, b / K * (N / Real.log N ^ ((2 : ℝ) ^ G.criticalHeight Q R)⁻¹) ≤
        ∫ ω, ((distinctCount (φ ∘ ω) : ℕ) : ℝ)
          ∂(Measure.pi fun _ : Fin N => (G.conditionedDerivPMF Q hQ R hR).toMeasure)) ∧
      ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => (G.conditionedDerivPMF Q hQ R hR).toMeasure),
        ∀ᶠ N : ℕ in atTop, b / K * (N / Real.log N ^ ((2 : ℝ) ^ G.criticalHeight Q R)⁻¹) ≤
          distinctCountUpto N (φ ∘ ω) := by
  have hpos : ∀ᶠ N : ℕ in atTop, 0 < Real.log N ^ ((2 : ℝ) ^ G.criticalHeight Q R)⁻¹ / N := by
    filter_upwards [eventually_gt_atTop 1] with N hN
    exact div_pos (Real.rpow_pos_of_pos (Real.log_pos (by exact_mod_cast hN)) _)
      (by exact_mod_cast (zero_lt_one.trans hN))
  have hK' : (0 : ℝ) < K := Nat.cast_pos.2 hK0
  obtain ⟨h1, h2⟩ := hK.distinctCount_le_mul_distinctCount_comp
  constructor
  · filter_upwards [(tendsto_distinctCount_conditionedDerivPMF hQ hk hR).eventually
      (lt_mem_nhds hb),
      hpos] with N h3 h4
    rw [← inv_div (Real.log N ^ _), ← div_eq_mul_inv, div_le_iff₀ h4, div_le_iff₀ hK',
      mul_right_comm, mul_comm _ (K : ℝ)]
    exact h3.le.trans (mul_le_mul_of_nonneg_right (h1 N) h4.le)
  · filter_upwards [ae_tendsto_distinctCountUpto_conditionedDerivPMF hQ hk hR, h2] with ω hω h2
    filter_upwards [hω.eventually (lt_mem_nhds hb), hpos] with N h3 h4
    rw [← inv_div (Real.log N ^ _), ← div_eq_mul_inv, div_le_iff₀ h4, div_le_iff₀ hK',
      mul_right_comm, mul_comm _ (K : ℝ)]
    exact h3.le.trans (mul_le_mul_of_nonneg_right (h2 N) h4.le)

end PricedGrammars.Skeleton
