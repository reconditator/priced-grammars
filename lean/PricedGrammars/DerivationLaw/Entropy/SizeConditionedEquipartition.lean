/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.DominantComponentPressure
public import PricedGrammars.DerivationLaw.Collision.PoweredSums
public import PricedGrammars.DerivationLaw.Enumeration.ComponentReturnSpan
public import PricedGrammars.Pricing.ComponentPassSolve
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.DerivationLaw.Census.ComponentPressureMaximum
import PricedGrammars.DerivationLaw.Census.LinearComponentReturnFloor
import PricedGrammars.DerivationLaw.Census.PressureWeightForm
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment

/-!
# Equipartition: the code length per node under the size-conditioned law, at a differentiable point
  and at a corner

Condition the derivation law of a productive grammar on the size `|τ| = n`, at proper drawn rows (a
pricing output or the drawn rows of a cut pricing) with a cyclic component reachable from the start.
The real pressure `𝒫` is convex on the whole line, so its one-sided slopes `𝒫′_−(1) ≤ 𝒫′_+(1)` at
order one exist, whether or not `𝒫` is differentiable there. Along the sizes of the occupied residue
classes of every lowest dominant component at order one, the code length per node
`s_P(τ)/n = −ln P(τ)/n`:

* concentrates at the rate `λ_1 = −𝒫′(1)` when the pressure is differentiable at order one;
* at a corner, falls with conditioned probability tending to one in every neighbourhood
  `[−𝒫′_+(1) − ε, −𝒫′_−(1) + ε]` of the interval between the two slopes.

The argument is the exponential Chebyshev bound at the tilted orders `1 ± δ`: the mass of the
derivations of size `n` with a long (short) code length is at most `e^{∓δt}` times the strata sum
at `1 ∓ δ`, which grows at the rate `𝒫(1 ∓ δ)`, while the mass of size `n` itself grows at the rate
`𝒫(1)` along the occupied classes; the left slope controls the order `1 − δ` and the right slope
the order `1 + δ`.

## Main results

### At a differentiable point

* `SizeEquipartition.measure_codeLength_gt_le`, `SizeEquipartition.measure_codeLength_lt_le` —
  the exponential Chebyshev bounds at the tilted orders.
* `SizeEquipartition.tendsto_tails` — the conditioned tails vanish along any filter of sizes on
  which the strata at order one grow at the rate `𝒫(1)`, at every offset.
* `SizeEquipartition.tendsto_cond_codeLength` — concentration along a set of sizes on which the
  strata converge.
* `SizeEquipartition.tendsto_cond_far`, `SizeEquipartition.tendsto_cond_near` — the shifted forms
  used to read a derivation through its first production.
* `SizeEquipartition.equipartition_theory` — on a productive grammar at a pressure differentiable at
  order one, equipartition along the occupied residue classes of every lowest dominant component at
  order one, with every such size carrying positive mass.

### At a corner

* `SizeEquipartition.tendsto_tails_of_hasDerivWithinAt` — the conditioned tails above
  `n·(−D₋ + ε)` and below `n·(−D₊ − ε)` vanish along any filter of sizes finer than `atTop` on
  which the strata at order one grow at least at the rate `𝒫(1)`, `D₋` and `D₊` being left and
  right derivatives at `1`. The one-sided tangent control it reads is
  `ConvexPressure.exists_delta_of_hasDerivWithinAt` (module `ConvexPressure`).
* `SizeEquipartition.exists_occupiedClasses_tendsto_cond_codeLength_mem_Icc` — on a productive
  grammar, along the occupied residue classes of every lowest dominant component at order one (past
  a threshold where every size carries positive mass) the conditioned probability that the code
  length per node lies in `[−𝒫′_+(1) − ε, −𝒫′_−(1) + ε]` tends to `1`, for every `ε > 0` (the
  one-sided slopes exist and are ordered by the convexity of the real pressure,
  `Skeleton.convexOn_realPressure`).

## Modeling decisions

* **The conditioned law is `ProbabilityTheory.cond`** on the event `{|τ| = n}`; every size used
  carries positive mass, which is part of the result, so the conditioning is never the zero
  measure.
* **Rows.** The rows are drawn rows (a pricing output or the drawn rows of a cut pricing); nothing
  here edits a row. The tilted orders enter only through the strata sums `S_n(β)`, never through a
  reweighted law.
* **Filters.** Concentration is proved along any filter of sizes finer than `atTop` that carries a
  lower growth bound at order one; the occupied classes are one such filter.
* **One-sided slopes** are `ConvexPressure.leftDeriv` and `ConvexPressure.rightDeriv`, the
  derivatives within `Set.Iio 1` and `Set.Ioi 1`; since a derivative within a set is `0` where it
  does not exist, existence is stated as the two `HasDerivWithinAt` facts.

## Scope

1. At a corner the result locates the code length per node in a neighbourhood of the interval
   between the two slopes; how the conditioned law distributes inside the interval is not
   determined here. At a differentiable pressure the interval is a point and the result is that of
   `SizeEquipartition.equipartition_theory`.
2. Convergence in probability only; no rate, large-deviation function or central limit theorem is
   claimed.

## Tags

equipartition, asymptotic equipartition, size-conditioned law, code length, exponential Chebyshev,
pressure, one-sided derivative, convex pressure
-/

@[expose] public section
section DifferentiablePoint

open scoped BigOperators ENNReal Topology
open MeasureTheory Filter

namespace PricedGrammars

namespace SizeEquipartition

open Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : G.ProdFun}

/-- **The exponential Chebyshev bound, long code lengths**: at order `1 − δ` (`δ ≥ 0`), the mass of
the derivations of size `n` whose code length exceeds `t` is at most `e^{−δt}·S_n(1 − δ)`. Here `Q`
is proper and subcritical. -/
theorem measure_codeLength_gt_le (hQp : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) (s : V)
    (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (t : ℝ) :
    G.derivationMeasure Q hQp s
        ({τ | DerivationLaw.nodeCount τ = n} ∩ {τ | t < τ.codeLength Q}) ≤
      ENNReal.ofReal (Real.exp (-(δ * t))) * G.strataSum Q s n (1 - δ) := by
  rw [derivationMeasure_eq_tsum hQp hsub, strataSum_eq, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun τ => ?_
  by_cases hmem : τ ∈ {τ | DerivationLaw.nodeCount τ = n} ∩ {τ | t < τ.codeLength Q}
  · rw [Set.indicator_of_mem hmem, if_pos (show DerivationLaw.nodeCount τ = n from hmem.1)]
    rcases (EntropyLedger.prob_nonneg hQp τ).eq_or_lt with h0 | hp
    · rw [← h0, ENNReal.ofReal_zero]; exact zero_le
    rw [ENNReal.ofReal_rpow_of_pos hp, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcl : t < -Real.log (τ.prob Q) := hmem.2
    have hsplit : τ.prob Q = τ.prob Q ^ (1 - δ) * τ.prob Q ^ δ := by
      rw [← Real.rpow_add hp, sub_add_cancel, Real.rpow_one]
    have hpow : τ.prob Q ^ δ ≤ Real.exp (-(δ * t)) := by
      rw [Real.rpow_def_of_pos hp, Real.exp_le_exp]
      nlinarith
    calc τ.prob Q = τ.prob Q ^ (1 - δ) * τ.prob Q ^ δ := hsplit
      _ ≤ τ.prob Q ^ (1 - δ) * Real.exp (-(δ * t)) :=
          mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hp.le _)
      _ = Real.exp (-(δ * t)) * τ.prob Q ^ (1 - δ) := mul_comm _ _
  · rw [Set.indicator_of_notMem hmem]; exact zero_le

/-- **The exponential Chebyshev bound, short code lengths**: at order `1 + δ` (`δ ≥ 0`), the mass of
the derivations of size `n` whose code length is below `t` is at most `e^{δt}·S_n(1 + δ)`. Here `Q`
is proper and subcritical. -/
theorem measure_codeLength_lt_le (hQp : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) (s : V)
    (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (t : ℝ) :
    G.derivationMeasure Q hQp s
        ({τ | DerivationLaw.nodeCount τ = n} ∩ {τ | τ.codeLength Q < t}) ≤
      ENNReal.ofReal (Real.exp (δ * t)) * G.strataSum Q s n (1 + δ) := by
  rw [derivationMeasure_eq_tsum hQp hsub, strataSum_eq, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun τ => ?_
  by_cases hmem : τ ∈ {τ | DerivationLaw.nodeCount τ = n} ∩ {τ | τ.codeLength Q < t}
  · rw [Set.indicator_of_mem hmem, if_pos (show DerivationLaw.nodeCount τ = n from hmem.1)]
    rcases (EntropyLedger.prob_nonneg hQp τ).eq_or_lt with h0 | hp
    · rw [← h0, ENNReal.ofReal_zero]; exact zero_le
    rw [ENNReal.ofReal_rpow_of_pos hp, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcl : -Real.log (τ.prob Q) < t := hmem.2
    have hsplit : τ.prob Q = τ.prob Q ^ (1 + δ) * τ.prob Q ^ (-δ) := by
      rw [← Real.rpow_add hp, add_neg_cancel_right, Real.rpow_one]
    have hpow : τ.prob Q ^ (-δ) ≤ Real.exp (δ * t) := by
      rw [Real.rpow_def_of_pos hp, Real.exp_le_exp]
      nlinarith
    calc τ.prob Q = τ.prob Q ^ (1 + δ) * τ.prob Q ^ (-δ) := hsplit
      _ ≤ τ.prob Q ^ (1 + δ) * Real.exp (δ * t) :=
          mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hp.le _)
      _ = Real.exp (δ * t) * τ.prob Q ^ (1 + δ) := mul_comm _ _
  · rw [Set.indicator_of_notMem hmem]; exact zero_le

/-- **The two tails of the code length, conditioned on the size, vanish** (the exponential
Chebyshev argument at the tilted orders `1 ± δ`). At a priced law with a cyclic component reachable
from `s` and real pressure with derivative `D` at `1`, along any filter of sizes `F` finer than
`atTop` on which the strata at order one grow at least at the rate `𝒫(1)`: for every `ε > 0` and
every offset `c₀`, the mass of the derivations of size `n` whose code length exceeds
`n·(−D + ε) + c₀` or falls below `n·(−D − ε) − c₀`, divided by the mass of size `n`, tends to `0`
along `F`. -/
theorem tendsto_tails (hQ : Skeleton.IsDrawnRows G Q)
    (hQp : G.IsProperLaw Q) {s : V} (hc : ¬ Condensation.IsAcyclicBelow G s) {D : ℝ}
    (hD : HasDerivAt (G.realPressure Q s) D 1) {F : Filter ℕ} (hF : F ≤ atTop)
    (hL : ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in F,
      Real.exp ((n : ℝ) * (G.realPressure Q s 1 - η)) ≤ (G.strataSum Q s n 1).toReal)
    {ε : ℝ} (hε : 0 < ε) (c₀ : ℝ) :
    Tendsto (fun n : ℕ =>
        (G.derivationMeasure Q hQp s {τ | DerivationLaw.nodeCount τ = n})⁻¹ *
          G.derivationMeasure Q hQp s ({τ | DerivationLaw.nodeCount τ = n} ∩
            ({τ | (n : ℝ) * (-D + ε) + c₀ < τ.codeLength Q} ∪
              {τ | τ.codeLength Q < (n : ℝ) * (-D - ε) - c₀}))) F (𝓝 0) := by
  have hne : Nonempty ((R : V) × G.Production R) :=
    ⟨⟨s, (Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero (G.n_ne_zero s))).some⟩⟩
  have hsub : G.IsSubcriticalLaw Q := Skeleton.isSubcriticalLaw_of_isDrawnRows hQ
  have hpos : G.IsPositiveLaw Q := Skeleton.isPositiveLaw_of_isDrawnRows hQ
  set P := G.realPressure Q s with hP
  obtain ⟨δ, hδ0, hδ1, hm, hp⟩ := ConvexPressure.exists_delta_of_hasDerivAt hD (c := ε / 4) (by
      positivity)
  set η := δ * ε / 8 with hη
  have hηpos : 0 < η := by positivity
  set κ := δ * ε / 2 with hκ
  have hκpos : 0 < κ := by positivity
  set K := Real.exp (-(δ * c₀)) with hK
  have hU1 := CensusCountingRegular.eventually_toReal_strataSum_le hQ hc (1 - δ) hηpos
  have hU2 := CensusCountingRegular.eventually_toReal_strataSum_le hQ hc (1 + δ) hηpos
  have hbound : ∀ᶠ n : ℕ in F,
      (G.derivationMeasure Q hQp s {τ | DerivationLaw.nodeCount τ = n})⁻¹ *
          G.derivationMeasure Q hQp s ({τ | DerivationLaw.nodeCount τ = n} ∩
            ({τ | (n : ℝ) * (-D + ε) + c₀ < τ.codeLength Q} ∪
              {τ | τ.codeLength Q < (n : ℝ) * (-D - ε) - c₀})) ≤
        ENNReal.ofReal (2 * K * Real.exp (-((n : ℝ) * κ))) := by
    filter_upwards [hU1.filter_mono hF, hU2.filter_mono hF, hL η hηpos] with n h1 h2 h3
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    set a := (G.strataSum Q s n 1).toReal with ha
    have hapos : 0 < a := lt_of_lt_of_le (Real.exp_pos _) h3
    have hA1 : G.derivationMeasure Q hQp s {τ | DerivationLaw.nodeCount τ = n} =
        ENNReal.ofReal a := by
      rw [derivationMeasure_nodeCount_eq hQp hsub, ha,
        ENNReal.ofReal_toReal (strataSum_ne_top_of_isPositiveLaw hpos s n 1)]
    set l := -D with hl
    set e1 := Real.exp (-(δ * ((n : ℝ) * (l + ε) + c₀))) with he1
    set e2 := Real.exp (δ * ((n : ℝ) * (l - ε) - c₀)) with he2
    set E1 := Real.exp ((n : ℝ) * (P (1 - δ) + η)) with hE1
    set E2 := Real.exp ((n : ℝ) * (P (1 + δ) + η)) with hE2
    have hS1 : G.strataSum Q s n (1 - δ) ≤ ENNReal.ofReal E1 := by
      rw [← ENNReal.ofReal_toReal (strataSum_ne_top_of_isPositiveLaw hpos s n (1 - δ))]
      exact ENNReal.ofReal_le_ofReal h1
    have hS2 : G.strataSum Q s n (1 + δ) ≤ ENNReal.ofReal E2 := by
      rw [← ENNReal.ofReal_toReal (strataSum_ne_top_of_isPositiveLaw hpos s n (1 + δ))]
      exact ENNReal.ofReal_le_ofReal h2
    have hmass : G.derivationMeasure Q hQp s ({τ | DerivationLaw.nodeCount τ = n} ∩
          ({τ | (n : ℝ) * (l + ε) + c₀ < τ.codeLength Q} ∪
            {τ | τ.codeLength Q < (n : ℝ) * (l - ε) - c₀})) ≤
        ENNReal.ofReal (e1 * E1 + e2 * E2) := by
      rw [Set.inter_union_distrib_left]
      calc _ ≤ _ := measure_union_le _ _
        _ ≤ ENNReal.ofReal e1 * G.strataSum Q s n (1 - δ) +
              ENNReal.ofReal e2 * G.strataSum Q s n (1 + δ) :=
            add_le_add (measure_codeLength_gt_le hQp hsub s n hδ0.le _)
              (measure_codeLength_lt_le hQp hsub s n hδ0.le _)
        _ ≤ ENNReal.ofReal e1 * ENNReal.ofReal E1 + ENNReal.ofReal e2 * ENNReal.ofReal E2 := by
            gcongr
        _ = ENNReal.ofReal (e1 * E1 + e2 * E2) := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
    have hinv : a⁻¹ ≤ Real.exp (-((n : ℝ) * (P 1 - η))) := by
      rw [Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos _) h3
    have ht1 : -((n : ℝ) * (P 1 - η)) + (-(δ * ((n : ℝ) * (l + ε) + c₀)) +
        (n : ℝ) * (P (1 - δ) + η)) ≤ -(δ * c₀) + -((n : ℝ) * κ) := by
      have hX : -(P 1 - η) - δ * (l + ε) + (P (1 - δ) + η) ≤ -κ := by
        rw [hl, hη, hκ]; nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hX hn0]
    have ht2 : -((n : ℝ) * (P 1 - η)) + (δ * ((n : ℝ) * (l - ε) - c₀) +
        (n : ℝ) * (P (1 + δ) + η)) ≤ -(δ * c₀) + -((n : ℝ) * κ) := by
      have hX : -(P 1 - η) + δ * (l - ε) + (P (1 + δ) + η) ≤ -κ := by
        rw [hl, hη, hκ]; nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hX hn0]
    have hreal : a⁻¹ * (e1 * E1 + e2 * E2) ≤ 2 * K * Real.exp (-((n : ℝ) * κ)) := by
      calc a⁻¹ * (e1 * E1 + e2 * E2) ≤
            Real.exp (-((n : ℝ) * (P 1 - η))) * (e1 * E1 + e2 * E2) :=
          mul_le_mul_of_nonneg_right hinv (by positivity)
        _ = Real.exp (-((n : ℝ) * (P 1 - η)) + (-(δ * ((n : ℝ) * (l + ε) + c₀)) +
              (n : ℝ) * (P (1 - δ) + η))) +
            Real.exp (-((n : ℝ) * (P 1 - η)) + (δ * ((n : ℝ) * (l - ε) - c₀) +
              (n : ℝ) * (P (1 + δ) + η))) := by
          rw [he1, he2, hE1, hE2, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]; ring
        _ ≤ Real.exp (-(δ * c₀) + -((n : ℝ) * κ)) + Real.exp (-(δ * c₀) + -((n : ℝ) * κ)) :=
          add_le_add (Real.exp_le_exp.2 ht1) (Real.exp_le_exp.2 ht2)
        _ = 2 * K * Real.exp (-((n : ℝ) * κ)) := by rw [hK, Real.exp_add]; ring
    rw [hA1]
    calc (ENNReal.ofReal a)⁻¹ * G.derivationMeasure Q hQp s
          ({τ | DerivationLaw.nodeCount τ = n} ∩
            ({τ | (n : ℝ) * (l + ε) + c₀ < τ.codeLength Q} ∪
              {τ | τ.codeLength Q < (n : ℝ) * (l - ε) - c₀})) ≤
          (ENNReal.ofReal a)⁻¹ * ENNReal.ofReal (e1 * E1 + e2 * E2) := by gcongr
      _ = ENNReal.ofReal (a⁻¹ * (e1 * E1 + e2 * E2)) := by
          rw [ENNReal.ofReal_mul (inv_nonneg.2 hapos.le), ENNReal.ofReal_inv_of_pos hapos]
      _ ≤ ENNReal.ofReal (2 * K * Real.exp (-((n : ℝ) * κ))) := ENNReal.ofReal_le_ofReal hreal
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (2 * K * Real.exp (-((n : ℝ) * κ)))) F
      (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => 2 * K * Real.exp (-((n : ℝ) * κ))) atTop (𝓝 (2 * K * 0)) := by
      refine Tendsto.const_mul (2 * K) (Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_)
      exact tendsto_natCast_atTop_atTop.atTop_mul_const hκpos
    rw [mul_zero] at h0
    have := ENNReal.tendsto_ofReal h0
    rw [ENNReal.ofReal_zero] at this
    exact this.mono_left hF
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) hbound

/-- **Concentration of the code length per node along a set of sizes**. At a priced law with a
cyclic component reachable from `s`, if the strata at order one converge to the pressure along a
set of sizes `A` and the real pressure has derivative `D` at `1`, then under the law conditioned on
the size `n` the code length per node concentrates at `−D`: for every `ε > 0` the conditioned mass
of `{|s_P/n + D| > ε}` tends to `0` along `A`. -/
theorem tendsto_cond_codeLength (hQ : Skeleton.IsDrawnRows G Q)
    (hQp : G.IsProperLaw Q) {s : V} (hc : ¬ Condensation.IsAcyclicBelow G s) {A : Set ℕ}
    (hA : G.StrataConvergeAlong Q s A 1) {D : ℝ} (hD : HasDerivAt (G.realPressure Q s) D 1)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => ProbabilityTheory.cond (G.derivationMeasure Q hQp s)
        {τ | DerivationLaw.nodeCount τ = n}
        {τ | ε < |τ.codeLength Q / (n : ℝ) - -D|}) (atTop ⊓ 𝓟 A) (𝓝 0) := by
  have hne : Nonempty ((R : V) × G.Production R) :=
    ⟨⟨s, (Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero (G.n_ne_zero s))).some⟩⟩
  have hT := tendsto_tails hQ hQp hc hD inf_le_left
    (fun η hη => CensusCountingRegular.eventually_le_toReal_strataSum hQ hc hA hη) hε 0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [(eventually_ge_atTop 1).filter_mono (inf_le_left : atTop ⊓ 𝓟 A ≤ atTop)]
    with n hn
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [ProbabilityTheory.cond_apply (MeasurableSet.of_discrete)]
  gcongr
  intro τ hτ
  have hτ' : ε < |τ.codeLength Q / (n : ℝ) - -D| := hτ
  rcases lt_abs.1 hτ' with h | h
  · left
    have : -D + ε < τ.codeLength Q / n := by linarith
    rw [lt_div_iff₀ hnpos] at this
    change (n : ℝ) * (-D + ε) + 0 < τ.codeLength Q
    linarith
  · right
    have : τ.codeLength Q / n < -D - ε := by linarith
    rw [div_lt_iff₀ hnpos] at this
    change τ.codeLength Q < (n : ℝ) * (-D - ε) - 0
    linarith

/-- **A value far from its centre after a shift lies in a tail.** If the code length `x`, shifted by
`L` and read per node over `m + 1` nodes, is at least `ε > 0` away from `−D`, then `x` lies above
`m·(−D + ε/2) + c₀` or below `m·(−D − ε/2) − c₀`, for the offset
`c₀ = min(−D + ε + L, −(−D − ε + L)) − 1`. -/
theorem far_imp_tails {x L D ε : ℝ} (hε : 0 < ε) (m : ℕ)
    (h : ε ≤ |(x - L) / ((m : ℝ) + 1) - -D|) :
    (m : ℝ) * (-D + ε / 2) + (min (-D + ε + L) (-(-D - ε + L)) - 1) < x ∨
      x < (m : ℝ) * (-D - ε / 2) - (min (-D + ε + L) (-(-D - ε + L)) - 1) := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have hmin1 := min_le_left (-D + ε + L) (-(-D - ε + L))
  have hmin2 := min_le_right (-D + ε + L) (-(-D - ε + L))
  rcases le_abs.1 h with h1 | h1
  · left
    have : (m + 1 : ℝ) * (-D + ε) ≤ x - L := by
      rw [← le_div_iff₀' hm1]; linarith
    nlinarith
  · right
    have : x - L ≤ (m + 1 : ℝ) * (-D - ε) := by
      rw [← div_le_iff₀' hm1]; linarith
    nlinarith

/-- **Shifted concentration, the far side.** At a priced law with a cyclic component reachable from
`s` and real pressure with derivative `D` at `1`, if the strata at order one grow at least at the
rate `𝒫(1)` along all sizes, then for every `ε > 0` and every shift `L`, the mass of the derivations
of size `m` whose shifted code length per node `(s_P − L)/(m + 1)` is at least `ε` away from `−D`,
conditioned on the size, tends to `0`. -/
theorem tendsto_cond_far (hQ : Skeleton.IsDrawnRows G Q)
    (hQp : G.IsProperLaw Q) {s : V} (hc : ¬ Condensation.IsAcyclicBelow G s) {D : ℝ}
    (hD : HasDerivAt (G.realPressure Q s) D 1)
    (hL : ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
      Real.exp ((n : ℝ) * (G.realPressure Q s 1 - η)) ≤ (G.strataSum Q s n 1).toReal)
    {ε : ℝ} (hε : 0 < ε) (L : ℝ) :
    Tendsto (fun m : ℕ => ProbabilityTheory.cond (G.derivationMeasure Q hQp s)
        {τ | DerivationLaw.nodeCount τ = m}
        {τ | ε ≤ |(τ.codeLength Q - L) / ((m : ℝ) + 1) - -D|}) atTop (𝓝 0) := by
  have hT := tendsto_tails hQ hQp hc hD le_rfl hL (half_pos hε)
    (min (-D + ε + L) (-(-D - ε + L)) - 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT
    (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun m => ?_)
  rw [ProbabilityTheory.cond_apply (MeasurableSet.of_discrete)]
  gcongr
  intro τ hτ
  exact far_imp_tails hε m hτ

/-- **Shifted concentration, the near side.** At a priced law with a cyclic component reachable from
`s` and real pressure with derivative `D` at `1`, if the strata at order one grow at least at the
rate `𝒫(1)` along all sizes, then for every `ε > 0` and every shift `L`, the mass of the derivations
of size `m` whose shifted code length per node is within `ε` of `−D`, conditioned on the size, tends
to `1`. -/
theorem tendsto_cond_near (hQ : Skeleton.IsDrawnRows G Q)
    (hQp : G.IsProperLaw Q) {s : V} (hc : ¬ Condensation.IsAcyclicBelow G s) {D : ℝ}
    (hD : HasDerivAt (G.realPressure Q s) D 1)
    (hL : ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
      Real.exp ((n : ℝ) * (G.realPressure Q s 1 - η)) ≤ (G.strataSum Q s n 1).toReal)
    {ε : ℝ} (hε : 0 < ε) (L : ℝ) :
    Tendsto (fun m : ℕ => ProbabilityTheory.cond (G.derivationMeasure Q hQp s)
        {τ | DerivationLaw.nodeCount τ = m}
        {τ | |(τ.codeLength Q - L) / ((m : ℝ) + 1) - -D| < ε}) atTop (𝓝 1) := by
  have hsub : G.IsSubcriticalLaw Q := Skeleton.isSubcriticalLaw_of_isDrawnRows hQ
  have hprob := isProbabilityMeasure_derivationMeasure hQp hsub s
  have hfar := tendsto_cond_far hQ hQp hc hD hL hε L
  have h1 : Tendsto (fun m : ℕ => 1 - ProbabilityTheory.cond (G.derivationMeasure Q hQp s)
      {τ | DerivationLaw.nodeCount τ = m}
      {τ | ε ≤ |(τ.codeLength Q - L) / ((m : ℝ) + 1) - -D|}) atTop (𝓝 (1 - 0)) :=
    ENNReal.Tendsto.sub tendsto_const_nhds hfar (Or.inl ENNReal.one_ne_top)
  rw [tsub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [hL 1 one_pos] with m hm
  have hpos : G.derivationMeasure Q hQp s {τ | DerivationLaw.nodeCount τ = m} ≠ 0 := by
    rw [derivationMeasure_nodeCount_eq hQp hsub]
    exact (ENNReal.toReal_pos_iff.1 (lt_of_lt_of_le (Real.exp_pos _) hm)).1.ne'
  have := ProbabilityTheory.cond_isProbabilityMeasure (μ := G.derivationMeasure Q hQp s) hpos
  rw [← prob_compl_eq_one_sub (MeasurableSet.of_discrete)]
  congr 1
  ext τ
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]

/-- **Equipartition** (the size-conditioned law of large numbers for the code length). At a priced
law and a start `s` from which a cyclic component is reachable, with the real pressure
differentiable at `1`: for every lowest dominant component at order one and every rule `R` of it,
past some threshold `n₀` every size in the occupied residue classes carries positive mass, and along
those sizes, under the law conditioned on the size `n`, the code length per node converges in
probability to the left slope at one `λ_1 = −𝒫′(1)`. Here `G` is productive and `Q` is proper. -/
theorem equipartition_theory (G : Skeleton V) (hprod : G.Productive)
    (Q : G.ProdFun) (hQ : Skeleton.IsDrawnRows G Q) (hQp : G.IsProperLaw Q) (s : V) :
    ¬ Condensation.IsAcyclicBelow G s → DifferentiableAt ℝ (G.realPressure Q s) 1 →
    ∀ C : G.CycComponent, G.IsLowestDominantComponent Q s C 1 → ∀ R ∈ C.1, ∃ n₀ : ℕ,
      (∀ n ∈ G.occupiedClasses C.1 s R n₀,
        0 < G.derivationMeasure Q hQp s {τ | DerivationLaw.nodeCount τ = n}) ∧
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n : ℕ => ProbabilityTheory.cond (G.derivationMeasure Q hQp s)
            {τ | DerivationLaw.nodeCount τ = n}
            {τ | ε < |τ.codeLength Q / (n : ℝ) - G.leftSlopeAtOne Q s|})
          (atTop ⊓ 𝓟 (G.occupiedClasses C.1 s R n₀)) (𝓝 0) := by
  intro hc hdiff C hC R hR
  have hne : Nonempty ((R : V) × G.Production R) :=
    ⟨⟨s, (Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero (G.n_ne_zero s))).some⟩⟩
  have hsub : G.IsSubcriticalLaw Q := Skeleton.isSubcriticalLaw_of_isDrawnRows hQ
  have hfin : G.pressure Q s 1 ≠ ⊥ ∧ G.pressure Q s 1 ≠ ⊤ :=
    ⟨pressure_ne_bot_of_not_isAcyclicBelow hQ hc 1,
      pressure_ne_top_of_isDrawnRows hQ s 1⟩
  obtain ⟨n₀, _, hconv⟩ := exists_hasBoundedGaps_strataConvergeAlong G hprod Q hQ s
    (linearDominantReturnSumFloor G hprod Q hQ s) 1 zero_le_one hfin.1 hfin.2 C hC R hR
  have hD := hdiff.hasDerivAt
  have hslope : G.leftSlopeAtOne Q s = -deriv (G.realPressure Q s) 1 := by
    rw [leftSlopeAtOne_eq, ConvexPressure.leftDeriv_eq_of_hasDerivAt hD]
  have hL := CensusCountingRegular.eventually_le_toReal_strataSum hQ hc hconv one_pos
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_inf_principal.1 hL)
  have hsubset : G.occupiedClasses C.1 s R (max n₀ N) ⊆ G.occupiedClasses C.1 s R n₀ :=
    fun n hn => ⟨le_trans (le_max_left _ _) hn.1, hn.2⟩
  refine ⟨max n₀ N, fun n hn => ?_, fun ε hε => ?_⟩
  · have hle := hN n (le_trans (le_max_right _ _) hn.1) (hsubset hn)
    rw [derivationMeasure_nodeCount_eq hQp hsub]
    exact (ENNReal.toReal_pos_iff.1 (lt_of_lt_of_le (Real.exp_pos _) hle)).1
  · rw [hslope]
    exact (tendsto_cond_codeLength hQ hQp hc hconv hD hε).mono_left
      (inf_le_inf_left _ (principal_mono.2 hsubset))

end SizeEquipartition

end PricedGrammars

end DifferentiablePoint

section CornerInterval

open scoped BigOperators ENNReal Topology
open MeasureTheory Filter

namespace PricedGrammars

namespace SizeEquipartition

open Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : G.ProdFun}

/-- **The two tails of the code length at the two one-sided slopes, conditioned on the size,
vanish.** At a priced law with a cyclic component reachable from `s` and real pressure with left
derivative `D₋` and right derivative `D₊` at `1`, along any filter of sizes `F` finer than `atTop`
on which the strata at order one grow at least at the rate `𝒫(1)`: for every `ε > 0`, the mass of
the derivations of size `n` whose code length exceeds `n·(−D₋ + ε)` or falls below
`n·(−D₊ − ε)`, divided by the mass of size `n`, tends to `0` along `F`. -/
theorem tendsto_tails_of_hasDerivWithinAt
    (hQ : Skeleton.IsDrawnRows G Q) (hQp : G.IsProperLaw Q) {s : V}
    (hc : ¬ Condensation.IsAcyclicBelow G s) {Dm Dp : ℝ}
    (hDm : HasDerivWithinAt (G.realPressure Q s) Dm (Set.Iio 1) 1)
    (hDp : HasDerivWithinAt (G.realPressure Q s) Dp (Set.Ioi 1) 1) {F : Filter ℕ}
    (hF : F ≤ atTop)
    (hL : ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in F,
      Real.exp ((n : ℝ) * (G.realPressure Q s 1 - η)) ≤ (G.strataSum Q s n 1).toReal)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ =>
        (G.derivationMeasure Q hQp s {τ | DerivationLaw.nodeCount τ = n})⁻¹ *
          G.derivationMeasure Q hQp s ({τ | DerivationLaw.nodeCount τ = n} ∩
            ({τ | (n : ℝ) * (-Dm + ε) < τ.codeLength Q} ∪
              {τ | τ.codeLength Q < (n : ℝ) * (-Dp - ε)}))) F (𝓝 0) := by
  have hne : Nonempty ((R : V) × G.Production R) :=
    ⟨⟨s, (Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero (G.n_ne_zero s))).some⟩⟩
  have hsub : G.IsSubcriticalLaw Q := Skeleton.isSubcriticalLaw_of_isDrawnRows hQ
  have hpos : G.IsPositiveLaw Q := Skeleton.isPositiveLaw_of_isDrawnRows hQ
  set P := G.realPressure Q s with hP
  obtain ⟨δ, hδ0, _, hm, hp⟩ := ConvexPressure.exists_delta_of_hasDerivWithinAt hDm hDp (c := ε / 4)
    (by positivity)
  set η := δ * ε / 8 with hη
  have hηpos : 0 < η := by positivity
  set κ := δ * ε / 2 with hκ
  have hκpos : 0 < κ := by positivity
  have hU1 := CensusCountingRegular.eventually_toReal_strataSum_le hQ hc (1 - δ) hηpos
  have hU2 := CensusCountingRegular.eventually_toReal_strataSum_le hQ hc (1 + δ) hηpos
  have hbound : ∀ᶠ n : ℕ in F,
      (G.derivationMeasure Q hQp s {τ | DerivationLaw.nodeCount τ = n})⁻¹ *
          G.derivationMeasure Q hQp s ({τ | DerivationLaw.nodeCount τ = n} ∩
            ({τ | (n : ℝ) * (-Dm + ε) < τ.codeLength Q} ∪
              {τ | τ.codeLength Q < (n : ℝ) * (-Dp - ε)})) ≤
        ENNReal.ofReal (2 * Real.exp (-((n : ℝ) * κ))) := by
    filter_upwards [hU1.filter_mono hF, hU2.filter_mono hF, hL η hηpos] with n h1 h2 h3
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    set a := (G.strataSum Q s n 1).toReal with ha
    have hapos : 0 < a := lt_of_lt_of_le (Real.exp_pos _) h3
    have hA1 : G.derivationMeasure Q hQp s {τ | DerivationLaw.nodeCount τ = n} =
        ENNReal.ofReal a := by
      rw [derivationMeasure_nodeCount_eq hQp hsub, ha,
        ENNReal.ofReal_toReal (strataSum_ne_top_of_isPositiveLaw hpos s n 1)]
    set e1 := Real.exp (-(δ * ((n : ℝ) * (-Dm + ε)))) with he1
    set e2 := Real.exp (δ * ((n : ℝ) * (-Dp - ε))) with he2
    set E1 := Real.exp ((n : ℝ) * (P (1 - δ) + η)) with hE1
    set E2 := Real.exp ((n : ℝ) * (P (1 + δ) + η)) with hE2
    have hS1 : G.strataSum Q s n (1 - δ) ≤ ENNReal.ofReal E1 := by
      rw [← ENNReal.ofReal_toReal (strataSum_ne_top_of_isPositiveLaw hpos s n (1 - δ))]
      exact ENNReal.ofReal_le_ofReal h1
    have hS2 : G.strataSum Q s n (1 + δ) ≤ ENNReal.ofReal E2 := by
      rw [← ENNReal.ofReal_toReal (strataSum_ne_top_of_isPositiveLaw hpos s n (1 + δ))]
      exact ENNReal.ofReal_le_ofReal h2
    have hmass : G.derivationMeasure Q hQp s ({τ | DerivationLaw.nodeCount τ = n} ∩
          ({τ | (n : ℝ) * (-Dm + ε) < τ.codeLength Q} ∪
            {τ | τ.codeLength Q < (n : ℝ) * (-Dp - ε)})) ≤
        ENNReal.ofReal (e1 * E1 + e2 * E2) := by
      rw [Set.inter_union_distrib_left]
      calc _ ≤ _ := measure_union_le _ _
        _ ≤ ENNReal.ofReal e1 * G.strataSum Q s n (1 - δ) +
              ENNReal.ofReal e2 * G.strataSum Q s n (1 + δ) :=
            add_le_add (measure_codeLength_gt_le hQp hsub s n hδ0.le _)
              (measure_codeLength_lt_le hQp hsub s n hδ0.le _)
        _ ≤ ENNReal.ofReal e1 * ENNReal.ofReal E1 + ENNReal.ofReal e2 * ENNReal.ofReal E2 := by
            gcongr
        _ = ENNReal.ofReal (e1 * E1 + e2 * E2) := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
    have hinv : a⁻¹ ≤ Real.exp (-((n : ℝ) * (P 1 - η))) := by
      rw [Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos _) h3
    have ht1 : -((n : ℝ) * (P 1 - η)) + (-(δ * ((n : ℝ) * (-Dm + ε))) +
        (n : ℝ) * (P (1 - δ) + η)) ≤ -((n : ℝ) * κ) := by
      have hX : -(P 1 - η) - δ * (-Dm + ε) + (P (1 - δ) + η) ≤ -κ := by
        rw [hη, hκ]; nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hX hn0]
    have ht2 : -((n : ℝ) * (P 1 - η)) + (δ * ((n : ℝ) * (-Dp - ε)) +
        (n : ℝ) * (P (1 + δ) + η)) ≤ -((n : ℝ) * κ) := by
      have hX : -(P 1 - η) + δ * (-Dp - ε) + (P (1 + δ) + η) ≤ -κ := by
        rw [hη, hκ]; nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hX hn0]
    have hreal : a⁻¹ * (e1 * E1 + e2 * E2) ≤ 2 * Real.exp (-((n : ℝ) * κ)) := by
      calc a⁻¹ * (e1 * E1 + e2 * E2) ≤
            Real.exp (-((n : ℝ) * (P 1 - η))) * (e1 * E1 + e2 * E2) :=
          mul_le_mul_of_nonneg_right hinv (by positivity)
        _ = Real.exp (-((n : ℝ) * (P 1 - η)) + (-(δ * ((n : ℝ) * (-Dm + ε))) +
              (n : ℝ) * (P (1 - δ) + η))) +
            Real.exp (-((n : ℝ) * (P 1 - η)) + (δ * ((n : ℝ) * (-Dp - ε)) +
              (n : ℝ) * (P (1 + δ) + η))) := by
          rw [he1, he2, hE1, hE2, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]; ring
        _ ≤ Real.exp (-((n : ℝ) * κ)) + Real.exp (-((n : ℝ) * κ)) :=
          add_le_add (Real.exp_le_exp.2 ht1) (Real.exp_le_exp.2 ht2)
        _ = 2 * Real.exp (-((n : ℝ) * κ)) := by ring
    rw [hA1]
    calc (ENNReal.ofReal a)⁻¹ * G.derivationMeasure Q hQp s
          ({τ | DerivationLaw.nodeCount τ = n} ∩
            ({τ | (n : ℝ) * (-Dm + ε) < τ.codeLength Q} ∪
              {τ | τ.codeLength Q < (n : ℝ) * (-Dp - ε)})) ≤
          (ENNReal.ofReal a)⁻¹ * ENNReal.ofReal (e1 * E1 + e2 * E2) := by gcongr
      _ = ENNReal.ofReal (a⁻¹ * (e1 * E1 + e2 * E2)) := by
          rw [ENNReal.ofReal_mul (inv_nonneg.2 hapos.le), ENNReal.ofReal_inv_of_pos hapos]
      _ ≤ ENNReal.ofReal (2 * Real.exp (-((n : ℝ) * κ))) := ENNReal.ofReal_le_ofReal hreal
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (2 * Real.exp (-((n : ℝ) * κ)))) F
      (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => 2 * Real.exp (-((n : ℝ) * κ))) atTop (𝓝 (2 * 0)) := by
      refine Tendsto.const_mul 2 (Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_)
      exact tendsto_natCast_atTop_atTop.atTop_mul_const hκpos
    rw [mul_zero] at h0
    have := ENNReal.tendsto_ofReal h0
    rw [ENNReal.ofReal_zero] at this
    exact this.mono_left hF
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) hbound

/-- **Equipartition at a corner, the interval form.** At a priced law and a start `s` from which a
cyclic component is reachable, for every lowest dominant component at order one and every rule `R`
of it, past some threshold `n₀` every size in the occupied residue classes carries positive mass,
and along those sizes, under the law conditioned on the size `n`, the probability that the code
length per node lies in `[−𝒫′_+(1) − ε, −𝒫′_−(1) + ε]` tends to `1`, for every `ε > 0` (the
one-sided slopes exist and are ordered since the real pressure is convex,
`Skeleton.convexOn_realPressure`). Here `G` is productive and `Q` is proper. -/
theorem exists_occupiedClasses_tendsto_cond_codeLength_mem_Icc (G : Skeleton V)
    (hprod : G.Productive) (Q : G.ProdFun) (hQ : Skeleton.IsDrawnRows G Q)
    (hQp : G.IsProperLaw Q) (s : V) (hc : ¬ Condensation.IsAcyclicBelow G s) :
    ∀ C : G.CycComponent, G.IsLowestDominantComponent Q s C 1 → ∀ R ∈ C.1, ∃ n₀ : ℕ,
      (∀ n ∈ G.occupiedClasses C.1 s R n₀,
        0 < G.derivationMeasure Q hQp s {τ | DerivationLaw.nodeCount τ = n}) ∧
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n : ℕ => ProbabilityTheory.cond (G.derivationMeasure Q hQp s)
            {τ | DerivationLaw.nodeCount τ = n}
            {τ | τ.codeLength Q / (n : ℝ) ∈
              Set.Icc (-ConvexPressure.rightDeriv (G.realPressure Q s) 1 - ε)
                (-ConvexPressure.leftDeriv (G.realPressure Q s) 1 + ε)})
          (atTop ⊓ 𝓟 (G.occupiedClasses C.1 s R n₀)) (𝓝 1) := by
  have hne : Nonempty ((R : V) × G.Production R) :=
    ⟨⟨s, (Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero (G.n_ne_zero s))).some⟩⟩
  have hsub : G.IsSubcriticalLaw Q := Skeleton.isSubcriticalLaw_of_isDrawnRows hQ
  have hconv := convexOn_realPressure hQ hc
  have hint : (1 : ℝ) ∈ interior Set.univ := by rw [interior_univ]; exact Set.mem_univ _
  have hDm : HasDerivWithinAt (G.realPressure Q s)
      (ConvexPressure.leftDeriv (G.realPressure Q s) 1) (Set.Iio 1) 1 :=
    hconv.hasDerivWithinAt_leftDeriv_of_mem_interior hint
  have hDp : HasDerivWithinAt (G.realPressure Q s)
      (ConvexPressure.rightDeriv (G.realPressure Q s) 1) (Set.Ioi 1) 1 :=
    hconv.hasDerivWithinAt_rightDeriv_of_mem_interior hint
  intro C hC R hR
  have hfin : G.pressure Q s 1 ≠ ⊥ ∧ G.pressure Q s 1 ≠ ⊤ :=
    ⟨pressure_ne_bot_of_not_isAcyclicBelow hQ hc 1,
      pressure_ne_top_of_isDrawnRows hQ s 1⟩
  obtain ⟨n₀, _, hconv'⟩ := exists_hasBoundedGaps_strataConvergeAlong G hprod Q hQ s
    (linearDominantReturnSumFloor G hprod Q hQ s) 1 zero_le_one hfin.1 hfin.2 C hC R hR
  have hL := CensusCountingRegular.eventually_le_toReal_strataSum hQ hc hconv' one_pos
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_inf_principal.1 hL)
  have hsubset : G.occupiedClasses C.1 s R (max n₀ N) ⊆ G.occupiedClasses C.1 s R n₀ :=
    fun n hn => ⟨le_trans (le_max_left _ _) hn.1, hn.2⟩
  have hmass : ∀ n ∈ G.occupiedClasses C.1 s R (max n₀ N),
      0 < G.derivationMeasure Q hQp s {τ | DerivationLaw.nodeCount τ = n} := by
    intro n hn
    have hle := hN n (le_trans (le_max_right _ _) hn.1) (hsubset hn)
    rw [derivationMeasure_nodeCount_eq hQp hsub]
    exact (ENNReal.toReal_pos_iff.1 (lt_of_lt_of_le (Real.exp_pos _) hle)).1
  refine ⟨max n₀ N, hmass, fun ε hε => ?_⟩
  set Dm := ConvexPressure.leftDeriv (G.realPressure Q s) 1
  set Dp := ConvexPressure.rightDeriv (G.realPressure Q s) 1
  set F := atTop ⊓ 𝓟 (G.occupiedClasses C.1 s R (max n₀ N)) with hFdef
  have hF : F ≤ atTop := inf_le_left
  have hLF : ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in F,
      Real.exp ((n : ℝ) * (G.realPressure Q s 1 - η)) ≤ (G.strataSum Q s n 1).toReal :=
    fun η hη => (CensusCountingRegular.eventually_le_toReal_strataSum hQ hc hconv'
      hη).filter_mono (inf_le_inf_left _ (principal_mono.2 hsubset))
  have hT := tendsto_tails_of_hasDerivWithinAt hQ hQp hc hDm hDp hF hLF hε
  have hfar : Tendsto (fun n : ℕ => ProbabilityTheory.cond (G.derivationMeasure Q hQp s)
      {τ | DerivationLaw.nodeCount τ = n}
      {τ | τ.codeLength Q / (n : ℝ) ∈ Set.Icc (-Dp - ε) (-Dm + ε)}ᶜ) F (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [(eventually_ge_atTop 1).filter_mono hF] with n hn
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 hn
    rw [ProbabilityTheory.cond_apply (MeasurableSet.of_discrete)]
    gcongr
    intro τ hτ
    have hτ' : τ.codeLength Q / (n : ℝ) ∉ Set.Icc (-Dp - ε) (-Dm + ε) := hτ
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hτ'
    rcases hτ' with h | h
    · right
      rw [div_lt_iff₀ hnpos] at h
      change τ.codeLength Q < (n : ℝ) * (-Dp - ε)
      linarith
    · left
      rw [lt_div_iff₀ hnpos] at h
      change (n : ℝ) * (-Dm + ε) < τ.codeLength Q
      linarith
  have hprob := isProbabilityMeasure_derivationMeasure hQp hsub s
  have h1 : Tendsto (fun n : ℕ => 1 - ProbabilityTheory.cond (G.derivationMeasure Q hQp s)
      {τ | DerivationLaw.nodeCount τ = n}
      {τ | τ.codeLength Q / (n : ℝ) ∈ Set.Icc (-Dp - ε) (-Dm + ε)}ᶜ) F (𝓝 (1 - 0)) :=
    ENNReal.Tendsto.sub tendsto_const_nhds hfar (Or.inl ENNReal.one_ne_top)
  rw [tsub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [(eventually_principal.2 fun n hn => hmass n hn).filter_mono
    (inf_le_right : F ≤ _)] with n hn
  have := ProbabilityTheory.cond_isProbabilityMeasure (μ := G.derivationMeasure Q hQp s) hn.ne'
  rw [prob_compl_eq_one_sub (MeasurableSet.of_discrete)]
  exact ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one

end SizeEquipartition

end PricedGrammars

end CornerInterval
