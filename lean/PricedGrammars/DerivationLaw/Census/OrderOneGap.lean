/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import PricedGrammars.DerivationLaw.Census.CensusPressure
public import PricedGrammars.Pricing.ComponentPassSolve
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.DerivationLaw.Census.ComponentGrowthAssembly
import PricedGrammars.DerivationLaw.Census.ComponentPressureMaximum
import PricedGrammars.DerivationLaw.Census.DerivationSizeCount
import PricedGrammars.DerivationLaw.Census.LinearComponentReturnFloor
import PricedGrammars.DerivationLaw.Census.PressureSlopeRatio
import PricedGrammars.DerivationLaw.Census.PressureWeightForm
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment

/-!
# The order-one gap of a derivation law, the heavy mass of a size, and the spread a positive gap
  gives

Rows `Q(p|R)` give each complete derivation `τ` from a start `s` the probability
`P(τ) = Π_{u ∈ τ} Q(p_u|R_u)`. This module names two quantities read from that law, and proves
that a positive order-one gap spreads the law.

* **The order-one gap** `g_P = 𝒫(1) − b_∞`: the pressure at order one less the asymptotic slope
  `b_∞ = lim_{β→∞} 𝒫(β)/β` of the pressure. It measures how much faster the heaviest derivation of
  a size loses mass than the size as a whole.
* **The heavy mass** `H_n(θ)`: the mass the within-size law `P(· | n)` puts on the derivations
  `τ` of size `n` with `P(τ | n) ≥ θ`, where `P(τ | n) = P(τ)/p_n` and `p_n = Σ_{|τ| = n} P(τ)` is
  the size law.

Let rows `P` be proper, strictly positive and subcritical on a productive grammar,
with a cyclic component reachable from the start `s`. The heaviest derivation of size `n` has mass
at most `e^{n(b_∞ + ε)}` for large `n` (the stratum sums at a large order bound it), while along the
occupied sizes of a lowest dominant component at order one — a set of sizes with bounded gaps — the
size law has mass `p_n ≥ e^{n(𝒫(1) − ε)}`. When the order-one gap `𝒫(1) − b_∞` is positive, each
derivation of such a size carries at most `e^{−nε}` of it: the base law is spread, with the
size `n` and `ln(1/p_n)` both logarithmic in the spread factor.

## Main definitions

* `Skeleton.asymptoticSlope` — `b_∞ = lim_{β→∞} 𝒫(β)/β`, as a real number.
* `Skeleton.orderOneGap` — `g_P = 𝒫(1) − b_∞`, as a real number.
* `Skeleton.withinSizeProb` — `P(τ | n) = P(τ)/p_n` in `[0, ∞]`.
* `Skeleton.heavyMass` — `H_n(θ) = Σ_{|τ| = n, P(τ|n) ≥ θ} P(τ | n)` in `[0, ∞]`.

## Main results

The slope and the gap:
* `Skeleton.tendsto_asymptoticSlope` — at the rows of a priced grammar or the drawn rows of a cut
  pricing, on a skeleton with at least one production where some cyclic component is
  reachable from `s`, the ratio `𝒫(β)/β` converges to `asymptoticSlope` as `β → ∞`.
* `Skeleton.orderOneGap_eq_of_pressure_eq_max` — a pressure equal at every order to the
  greater of `β ln a` and `c + β ln d` has order-one gap `max(ln a, c + ln d) − max(ln a, ln d)`.
* `Skeleton.strataSum_one_eq` — the stratum sum at order one is the size law
  `p_n = Σ_{|τ| = n} P(τ)`.

The spread a positive gap gives (proper, strictly positive, subcritical rows on a productive
grammar):
* `Skeleton.eventually_prob_le_exp_asymptoticSlope` — with a cyclic component reachable from `s`,
  every derivation of size `n` has mass at most `e^{n(b_∞ + ε)}` for all large `n`.
* `Skeleton.not_isAcyclicBelow_of_orderOneGap_pos` — a positive order-one gap asks for a cyclic
  component reachable from `s`.
* `Skeleton.exists_spread_of_orderOneGap_pos` — with a positive order-one gap, the base's
  derivation law is spread: for every `X ≥ 1` some size `n ≤ a ln X + b` of positive mass `p_n`
  has every derivation of mass at most `p_n / X`, and `ln(1/p_n) ≤ a ln X + b`.

Within-size probabilities:
* `Skeleton.tsum_withinSizeProb_nodeCount_le_one` — the within-size probabilities of the
  derivations of one size sum to at most `1`.
* `Skeleton.tsum_indicator_heavy_size_lt_le` — for `θ > 0`, at most `K/θ` derivations of size below
  `K` have within-size probability at least `θ`.

## Modeling decisions

* **The law is read, not changed.** Every object takes rows `Q` and a start `s` and returns
  numbers: at a base the rows are the pricing output of a priced grammar (or the drawn rows of a
  cut pricing); nothing here forms, edits or normalises a row. The within-size probability is
  a ratio of two numbers read from the law. In the spread results the base law is the derivation
  measure of the rows, given as a probability measure `Pm`.
* **The pressure** is `Skeleton.pressure` (an `EReal` limsup of the stratum sums), read in
  `ℝ` through `Skeleton.realPressure` (JUNK VALUE `0` at `⊥`, `⊤`).
* **The asymptotic slope as a real number.** `asymptoticSlope` is Mathlib's `limUnder atTop` of
  `β ↦ realPressure β / β`. Where the limit exists it is that limit; otherwise it is an unspecified
  real (the junk of `limUnder`). The limit exists and is finite at every base with a cyclic
  component reachable from the start (`tendsto_asymptoticSlope`, from `exists_asymptSlope`).
  When no cyclic component is reachable the pressure is `⊥` at every order, the real pressure is the
  junk `0`, and both the asymptotic slope and the gap read `0`; the gap `−∞ − (−∞)` has no value
  there and this reading is a convention. `eventually_prob_le_exp_asymptoticSlope` assumes a
  reachable cyclic component; `exists_spread_of_orderOneGap_pos` does not, a positive gap implying
  one.
* **The order-one gap** is the real difference `realPressure 1 − asymptoticSlope`.
* **Size** is `DerivationLaw.nodeCount`. The size law is the stratum sum at order one,
  `p_n = strataSum Q s n 1` (`strataSum_one_eq`), in `[0, ∞]`; a negative `P(τ)` counts as `0`.
* **The within-size probability** is `ofReal P(τ) / p_n` in `[0, ∞]`. At an attainable size
  (`0 < p_n`) of a proper law (`p_n ≤ 1`) it is the conditional probability `P(τ | n)`. At a
  size with `p_n = 0` it is JUNK (`x / 0 = ⊤` for `x > 0`, `0 / 0 = 0`); the heavy mass is only
  meant at attainable sizes. It is defined for every derivation from `s`; only those of size
  `n` enter the heavy mass.
* **The heavy mass** sums `P(τ | n)` over the derivations of size `n` with `ofReal θ ≤ P(τ | n)`,
  in `[0, ∞]`. It is defined for every real `θ`; the meaningful range is `θ ∈ (0, 1]`.
* **Constants before the clock.** In the spread result the constants `a`, `b` depend on the rows
  only; "for all large `n`" has a threshold depending on `ε`.

## Scope

The convergence of the ratio to the asymptotic slope holds at a base with a reachable cyclic
component and at least one production (the hypotheses of
`exists_asymptSlope`). Nothing here proves the nonnegativity or any positivity of the gap, any
identification of the gap with a census growth, any bound on the heavy mass below one, any
monotonicity in `θ`, or any statement about the cost of generating distinct derivations. The
asymptotic slope is not claimed to have any meaning on an acyclic reach.
The spread statement assumes a positive order-one gap; nothing here decides what happens at a
zero gap. The spread bound uses only sizes along the occupied sizes of one lowest dominant component
at order one. The mass bound on single derivations is asymptotic in `n`, with no explicit
threshold.

## Tags

pressure, asymptotic slope, order-one gap, within-size law, heavy mass, spread law,
derivation mass
-/

@[expose] public section
section GapAndHeavyMass

open Filter Topology
open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V]

section Definitions

variable (G : Skeleton V)

/-- **The asymptotic slope** `b_∞ = lim_{β→∞} 𝒫(β)/β` of the pressure of rows `Q` from `s`, as a
real number: Mathlib's `limUnder atTop` of `β ↦ realPressure β / β`. It is the limit wherever the
limit exists (at priced rows with a cyclic component reachable from `s`,
`tendsto_asymptoticSlope`); JUNK VALUE of `limUnder` otherwise. -/
noncomputable def asymptoticSlope (Q : G.ProdFun) (s : V) : ℝ :=
  limUnder atTop fun β => G.realPressure Q s β / β

/-- Unfolding the asymptotic slope. -/
lemma asymptoticSlope_eq (Q : G.ProdFun) (s : V) :
    G.asymptoticSlope Q s = limUnder atTop fun β => G.realPressure Q s β / β := rfl

/-- **The order-one gap** `g_P = 𝒫(1) − b_∞` of rows `Q` from `s`: the real pressure at order one
less the asymptotic slope. On an acyclic reach both terms read the junk `0`. -/
noncomputable def orderOneGap (Q : G.ProdFun) (s : V) : ℝ :=
  G.realPressure Q s 1 - G.asymptoticSlope Q s

/-- Unfolding the order-one gap. -/
lemma orderOneGap_eq (Q : G.ProdFun) (s : V) :
    G.orderOneGap Q s = G.realPressure Q s 1 - G.asymptoticSlope Q s := rfl

/-- **The within-size probability** `P(τ | n) = P(τ)/p_n` of a derivation `τ` from `s` under rows
`Q`, with `p_n = strataSum Q s n 1` the size law, in `[0, ∞]`. It is the conditional probability
of `τ` given size `n` when `τ` has size `n` and `0 < p_n ≤ 1`; JUNK at `p_n = 0`. -/
noncomputable def withinSizeProb (Q : G.ProdFun) (s : V) (n : ℕ) (τ : G.Derivation s) :
    ℝ≥0∞ :=
  ENNReal.ofReal (τ.prob Q) / G.strataSum Q s n 1

/-- Unfolding the within-size probability. -/
lemma withinSizeProb_eq (Q : G.ProdFun) (s : V) (n : ℕ) (τ : G.Derivation s) :
    G.withinSizeProb Q s n τ = ENNReal.ofReal (τ.prob Q) / G.strataSum Q s n 1 := rfl

open scoped Classical in
/-- **The heavy mass** `H_n(θ)` of rows `Q` from `s`: the mass the within-size law `P(· | n)`
puts on the derivations `τ` of size `n` with `P(τ | n) ≥ θ`, in `[0, ∞]`. Meant at an attainable
size (`0 < p_n`) and `θ ∈ (0, 1]`. -/
noncomputable def heavyMass (Q : G.ProdFun) (s : V) (n : ℕ) (θ : ℝ) : ℝ≥0∞ :=
  ∑' τ : G.Derivation s,
    if DerivationLaw.nodeCount τ = n ∧ ENNReal.ofReal θ ≤ G.withinSizeProb Q s n τ then
      G.withinSizeProb Q s n τ else 0

open scoped Classical in
/-- Unfolding the heavy mass. -/
lemma heavyMass_eq (Q : G.ProdFun) (s : V) (n : ℕ) (θ : ℝ) :
    G.heavyMass Q s n θ = ∑' τ : G.Derivation s,
      if DerivationLaw.nodeCount τ = n ∧ ENNReal.ofReal θ ≤ G.withinSizeProb Q s n τ then
        G.withinSizeProb Q s n τ else 0 := rfl

/-- **The stratum sum at order one is the size law** `p_n = Σ_{|τ| = n} P(τ)`. -/
lemma strataSum_one_eq (Q : G.ProdFun) (s : V) (n : ℕ) :
    G.strataSum Q s n 1 = ∑' τ : G.Derivation s,
      if DerivationLaw.nodeCount τ = n then ENNReal.ofReal (τ.prob Q) else 0 := by
  simp [strataSum_eq]

end Definitions

section Slope

variable [DecidableEq V] {G : Skeleton V}

/-- **The ratio `𝒫(β)/β` converges to the asymptotic slope** at the rows of a priced grammar or the
drawn rows of a cut pricing, on a skeleton, from a start
whose reach contains a cyclic component. -/
theorem tendsto_asymptoticSlope [Nonempty ((R : V) × G.Production R)]
    {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q) {s : V}
    (hcyc : ¬ Condensation.IsAcyclicBelow G s) :
    Tendsto (fun β => G.realPressure Q s β / β) atTop (𝓝 (G.asymptoticSlope Q s)) := by
  obtain ⟨binf, hlim, -⟩ := exists_asymptSlope hQ hcyc
  rw [asymptoticSlope_eq, hlim.limUnder_eq]
  exact hlim

end Slope

end Skeleton

namespace Skeleton

/-- **The gap of a pressure made of two affine pieces.** If the pressure of rows `Q` from `s` is
`max(β ln a, c + β ln d)` at every order, with `a, d > 0`, its order-one gap is
`max(ln a, c + ln d) − max(ln a, ln d)`. -/
theorem orderOneGap_eq_of_pressure_eq_max {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun} {s : V} {a c d : ℝ}
    (h : ∀ (β : ℝ), G.pressure Q s β = (↑(Max.max (β * Real.log a) (c + β * Real.log d)) : EReal)) :
    G.orderOneGap Q s = Max.max (Real.log a) (c + Real.log d) - Max.max (Real.log a) (Real.log d) :=
    by
  have hr : ∀ β, G.realPressure Q s β = max (β * Real.log a) (c + β * Real.log d) := fun β => by
    rw [realPressure_apply, h, EReal.toReal_coe]
  have hlim : Tendsto (fun β => G.realPressure Q s β / β) atTop
      (𝓝 (max (Real.log a) (Real.log d))) := by
    have h1 : Tendsto (fun β : ℝ => max (Real.log a) (c * β⁻¹ + Real.log d)) atTop
        (𝓝 (max (Real.log a) (c * 0 + Real.log d))) :=
      tendsto_const_nhds.max ((tendsto_const_nhds.mul tendsto_inv_atTop_zero).add
        tendsto_const_nhds)
    rw [mul_zero, zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with β hβ
    rw [hr, eq_div_iff hβ.ne', max_mul_of_nonneg _ _ hβ.le]
    congr 1
    · ring
    · field_simp
  rw [orderOneGap_eq, asymptoticSlope_eq, hlim.limUnder_eq, hr, one_mul, one_mul]

end Skeleton

end PricedGrammars

end GapAndHeavyMass

section GapSpread

open MeasureTheory Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace Skeleton

open Condensation

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The heaviest derivation of a size decays at the asymptotic slope `b_∞`.** At proper, strictly
positive, subcritical rows with a cyclic component reachable from `s`, for every `ε > 0` every
derivation of size `n` has mass at most `e^{n(b_∞ + ε)}` for all large `n`. -/
theorem eventually_prob_le_exp_asymptoticSlope
    {P : G.ProdFun} (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) {s : V} (hcyc : ¬ IsAcyclicBelow G s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ τ : G.Derivation s, DerivationLaw.nodeCount τ = n →
      τ.prob P ≤ Real.exp (n * (G.asymptoticSlope P s + ε)) := by
  have : Nonempty ((R : V) × G.Production R) := by
    have hcard : 0 < Fintype.card (G.Production s) := Nat.pos_of_ne_zero (G.n_ne_zero s)
    obtain ⟨p⟩ := Fintype.card_pos_iff.1 hcard
    exact ⟨⟨s, p⟩⟩
  have hQ := isDrawnRows_of_laws hPp hPpos hPsub
  set bi := G.asymptoticSlope P s
  obtain ⟨β, hβ, hβ1⟩ : ∃ β : ℝ, G.realPressure P s β / β < bi + ε / 2 ∧ 1 ≤ β :=
    (((tendsto_asymptoticSlope hQ hcyc).eventually
      (gt_mem_nhds (by linarith : bi < bi + ε / 2))).and (eventually_ge_atTop 1)).exists
  have hβ0 : 0 < β := by linarith
  have hPβ : G.realPressure P s β < β * (bi + ε / 2) := by
    rwa [div_lt_iff₀ hβ0, mul_comm] at hβ
  filter_upwards [CensusCountingRegular.eventually_toReal_strataSum_le hQ hcyc β
    (by positivity : 0 < β * (ε / 2))] with n hn τ hτ
  have hp0 : 0 ≤ τ.prob P := Derivation.prob_nonneg hPp.1 τ
  have hp1 : τ.prob P ≤ 1 := by
    have h := RootConditioning.derivationMeasure_singleton G hPp hPsub τ
    have hle : G.derivationMeasure P hPp s {τ} ≤ 1 := by
      have := isProbabilityMeasure_derivationMeasure hPp hPsub s
      exact prob_le_one
    rw [h] at hle
    exact (ENNReal.ofReal_le_one).1 hle
  have hterm : ENNReal.ofReal (τ.prob P) ^ β ≤ G.strataSum P s n β := by
    rw [strataSum_eq]
    refine le_trans (le_of_eq ?_) (ENNReal.le_tsum τ)
    rw [if_pos hτ]
  have hS1 : G.strataSum P s n β ≤ G.strataSum P s n 1 := by
    rw [strataSum_eq, strataSum_eq]
    refine ENNReal.tsum_le_tsum fun σ => ?_
    split_ifs
    · have hq : ENNReal.ofReal (σ.prob P) ≤ 1 := by
        have h := RootConditioning.derivationMeasure_singleton G hPp hPsub σ
        have := isProbabilityMeasure_derivationMeasure hPp hPsub s
        rw [← h]
        exact prob_le_one
      rw [ENNReal.rpow_one]
      exact ENNReal.rpow_le_self_of_le_one hq hβ1
    · exact le_rfl
  have hSfin : G.strataSum P s n β ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ hS1
    have := isProbabilityMeasure_derivationMeasure hPp hPsub s
    rw [← SizeEquipartition.derivationMeasure_nodeCount_eq hPp hPsub s n]
    exact measure_ne_top _ _
  have hpow : τ.prob P ^ β ≤ Real.exp (n * (G.realPressure P s β + β * (ε / 2))) := by
    refine le_trans ?_ hn
    rw [← ENNReal.toReal_ofReal hp0, ENNReal.toReal_rpow]
    exact ENNReal.toReal_mono hSfin hterm
  have hexp : Real.exp (n * (G.realPressure P s β + β * (ε / 2))) ≤
      Real.exp (n * (bi + ε)) ^ β := by
    rw [← Real.exp_mul]
    refine Real.exp_le_exp.2 ?_
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  exact (Real.rpow_le_rpow_iff hp0 (Real.exp_pos _).le hβ0).1 (hpow.trans hexp)

/-- **A positive order-one gap asks for a cyclic component reachable from the start.** Here the
rows are proper, strictly positive and subcritical on a productive grammar; below an acyclic start
every derivation stratum is eventually empty, and the gap reads `0`. -/
theorem not_isAcyclicBelow_of_orderOneGap_pos (hG : G.Productive)
    {P : G.ProdFun} (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) {s : V} (hgap : 0 < G.orderOneGap P s) :
    ¬ IsAcyclicBelow G s := fun hac => by
  have h0 : ∀ β, G.realPressure P s β = 0 := fun β => by
    rw [realPressure_apply, pressure_eq_bot_of_isAcyclicBelow_of_isDrawnRows hG
      (isDrawnRows_of_laws hPp hPpos hPsub) hac β, EReal.toReal_bot]
  have h1 : G.asymptoticSlope P s = 0 := by
    rw [asymptoticSlope_eq]
    simp only [h0, zero_div]
    exact tendsto_const_nhds.limUnder_eq
  rw [orderOneGap_eq, h0, h1, sub_zero] at hgap
  exact lt_irrefl _ hgap

/-- **A positive order-one gap spreads the base.** At proper, strictly positive, subcritical rows on
a productive grammar, with a positive order-one gap from `s`, the derivation law `Pm` satisfies: for
every `X ≥ 1`, some size `n ≤ a ln X + b` of positive mass `p_n` has every derivation of mass at
most `p_n / X`, and `ln(1/p_n) ≤ a ln X + b`, for some constants `a ≥ 0` and `b`. -/
theorem exists_spread_of_orderOneGap_pos (hG : G.Productive)
    {P : G.ProdFun} (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) {s : V}
    (hgap : 0 < G.orderOneGap P s) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s) :
    ∃ a b : ℝ, 0 ≤ a ∧ ∀ X : ℝ, 1 ≤ X → ∃ n : ℕ,
      (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n}) ≠ 0 ∧
      (∀ τ, DerivationLaw.nodeCount τ = n → ENNReal.ofReal X *
        (Pm : Measure (G.Derivation s)) {τ} ≤
          (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n})) ∧
      -Real.log ((Pm : Measure (G.Derivation s))
        (DerivationLaw.nodeCount ⁻¹' {n})).toReal ≤ a * Real.log X + b ∧
      (n : ℝ) ≤ a * Real.log X + b := by
  have hcyc := not_isAcyclicBelow_of_orderOneGap_pos hG hPp hPpos hPsub hgap
  have : Nonempty ((R : V) × G.Production R) := by
    have hcard : 0 < Fintype.card (G.Production s) := Nat.pos_of_ne_zero (G.n_ne_zero s)
    obtain ⟨p⟩ := Fintype.card_pos_iff.1 hcard
    exact ⟨⟨s, p⟩⟩
  have hQ := isDrawnRows_of_laws hPp hPpos hPsub
  set bi := G.asymptoticSlope P s
  set P1 := G.realPressure P s 1
  set ε := G.orderOneGap P s / 4 with hεdef
  have hε : 0 < ε := by positivity
  have hgapeq : P1 = bi + 4 * ε := by
    rw [hεdef, orderOneGap_eq]
    ring
  -- the heaviest derivation of a size
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1
    (eventually_prob_le_exp_asymptoticSlope hPp hPpos hPsub hcyc
      (by positivity : 0 < 2 * ε))
  -- the size law along a set with bounded gaps
  obtain ⟨C, hC⟩ := exists_isLowestDominantComponent_of_not_isAcyclicBelow
    (Skeleton.isPositiveLaw_of_isDrawnRows hQ) (G.absorbing_iff_productive.mpr hG)
    hcyc 1
  obtain ⟨R, hRC, -⟩ := hC.1.1
  obtain ⟨n₀, ⟨K, hK⟩, hconv⟩ := exists_hasBoundedGaps_strataConvergeAlong G hG P hQ s
    (linearDominantReturnSumFloor G hG P hQ s) 1 zero_le_one
    (pressure_ne_bot_of_not_isAcyclicBelow hQ hcyc 1)
    (pressure_ne_top_of_isDrawnRows hQ s 1) C hC R hRC
  set A := G.occupiedClasses (↑C) s R n₀
  have hlow := CensusCountingRegular.eventually_le_toReal_strataSum hQ hcyc hconv hε
  rw [Filter.eventually_inf_principal] at hlow
  obtain ⟨n₂, hn₂⟩ := eventually_atTop.1 hlow
  set D := |P1| + ε + 1 with hD
  have hD0 : 1 ≤ D := by have := abs_nonneg P1; linarith
  set m₀ : ℕ := max n₁ n₂
  refine ⟨D / ε, D * (m₀ + K + 1), by positivity, fun X hX => ?_⟩
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg hX
  obtain ⟨n, hnA, hmn, hnm⟩ := hK (m₀ + ⌈Real.log X / ε⌉₊)
  have hn1 : n₁ ≤ n := le_trans (le_max_left _ _) (le_trans (Nat.le_add_right _ _) hmn)
  have hn2 : n₂ ≤ n := le_trans (le_max_right _ _) (le_trans (Nat.le_add_right _ _) hmn)
  have hnX : Real.log X ≤ ε * n := by
    have h1 : Real.log X / ε ≤ ⌈Real.log X / ε⌉₊ := Nat.le_ceil _
    have h2 : ((m₀ + ⌈Real.log X / ε⌉₊ : ℕ) : ℝ) ≤ n := by exact_mod_cast hmn
    push_cast at h2
    have h3 : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg _
    rw [div_le_iff₀ hε] at h1
    nlinarith
  have hnle : (n : ℝ) ≤ m₀ + K + 1 + Real.log X / ε := by
    have h1 : (⌈Real.log X / ε⌉₊ : ℝ) < Real.log X / ε + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h2 : (n : ℝ) ≤ ((m₀ + ⌈Real.log X / ε⌉₊ + K : ℕ) : ℝ) := by exact_mod_cast hnm
    push_cast at h2
    linarith
  have hlen : (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n}) =
      G.strataSum P s n 1 := by
    rw [hPm]
    exact SizeEquipartition.derivationMeasure_nodeCount_eq hPp hPsub s n
  have hSfin : G.strataSum P s n 1 ≠ ⊤ := by
    rw [← hlen]
    exact measure_ne_top _ _
  have hpn : Real.exp (n * (P1 - ε)) ≤ (G.strataSum P s n 1).toReal := hn₂ n hn2 hnA
  have hpn0 : 0 < (G.strataSum P s n 1).toReal := lt_of_lt_of_le (Real.exp_pos _) hpn
  refine ⟨n, ?_, fun τ hτ => ?_, ?_, ?_⟩
  · rw [hlen]
    exact fun h => by rw [h] at hpn0; simp at hpn0
  · rw [hlen, hPm, RootConditioning.derivationMeasure_singleton G hPp hPsub τ,
      ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_toReal hSfin]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ hpn)
    have hτ' := hn₁ n hn1 τ hτ
    have hp0 : 0 ≤ τ.prob P := Derivation.prob_nonneg hPp.1 τ
    have hXe : X ≤ Real.exp (ε * n) := by
      rw [← Real.exp_log (by linarith : 0 < X)]
      exact Real.exp_le_exp.2 hnX
    calc X * τ.prob P ≤ Real.exp (ε * n) * Real.exp (n * (bi + 2 * ε)) :=
          mul_le_mul hXe hτ' hp0 (Real.exp_pos _).le
      _ = Real.exp (n * (P1 - ε)) := by
          rw [← Real.exp_add, hgapeq]
          ring_nf
  · rw [hlen]
    have h1 : -Real.log (G.strataSum P s n 1).toReal ≤ -(n * (P1 - ε)) := by
      have := Real.log_le_log (Real.exp_pos _) hpn
      rw [Real.log_exp] at this
      linarith
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h2 : -(n * (P1 - ε)) ≤ n * D := by
      have := neg_abs_le P1
      nlinarith
    have h3 : n * D ≤ D * (m₀ + K + 1 + Real.log X / ε) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hnle (by linarith)
    have h4 : D * (m₀ + K + 1 + Real.log X / ε) = D / ε * Real.log X + D * (m₀ + K + 1) := by
      field_simp
      ring
    linarith
  · have h3 : (n : ℝ) ≤ D * (m₀ + K + 1 + Real.log X / ε) := by
      have h0 : (0 : ℝ) ≤ m₀ + K + 1 + Real.log X / ε := by positivity
      nlinarith
    have h4 : D * (m₀ + K + 1 + Real.log X / ε) = D / ε * Real.log X + D * (m₀ + K + 1) := by
      field_simp
      ring
    linarith

/-! ### Within-size probabilities -/

omit [DecidableEq V] in
/-- The within-size probabilities of the derivations of one size sum to at most `1`. -/
theorem tsum_withinSizeProb_nodeCount_le_one (Q : G.ProdFun) (s : V) (n : ℕ) :
    ∑' τ : G.Derivation s,
      (if DerivationLaw.nodeCount τ = n then G.withinSizeProb Q s n τ else 0) ≤ 1 := by
  have h : ∀ τ : G.Derivation s,
      (if DerivationLaw.nodeCount τ = n then G.withinSizeProb Q s n τ else 0) =
        (if DerivationLaw.nodeCount τ = n then ENNReal.ofReal (τ.prob Q) else 0) *
          (G.strataSum Q s n 1)⁻¹ := fun τ => by
    split_ifs
    · rw [withinSizeProb_eq, div_eq_mul_inv]
    · rw [zero_mul]
  rw [tsum_congr h, ENNReal.tsum_mul_right, ← strataSum_one_eq]
  exact ENNReal.mul_inv_le_one _

omit [DecidableEq V] in
/-- For `θ > 0`, at most `K/θ` derivations of size below `K` have within-size probability at least
`θ`. -/
theorem tsum_indicator_heavy_size_lt_le (Q : G.ProdFun) (s : V) {θ : ℝ} (hθ : 0 < θ)
    (K : ℕ) :
    ∑' τ : G.Derivation s,
      {τ | ENNReal.ofReal θ ≤ G.withinSizeProb Q s (DerivationLaw.nodeCount τ) τ ∧
        DerivationLaw.nodeCount τ < K}.indicator (fun _ => (1 : ℝ≥0∞)) τ ≤
      ENNReal.ofReal (1 / θ * K) := by
  set H : Set (G.Derivation s) := {τ | ENNReal.ofReal θ ≤
    G.withinSizeProb Q s (DerivationLaw.nodeCount τ) τ ∧ DerivationLaw.nodeCount τ < K} with hH
  have hn : ∀ n, ∑' τ, (if DerivationLaw.nodeCount τ = n then H.indicator
      (fun _ => (1 : ℝ≥0∞)) τ else 0) ≤ if n < K then ENNReal.ofReal (1 / θ) else 0 := by
    intro n
    split_ifs with hnK
    · rw [one_div, ENNReal.ofReal_inv_of_pos hθ, ENNReal.le_inv_iff_mul_le, mul_comm,
        ← ENNReal.tsum_mul_left]
      refine le_trans (ENNReal.tsum_le_tsum fun τ => ?_)
        (tsum_withinSizeProb_nodeCount_le_one Q s n)
      split_ifs with h
      · by_cases hm : τ ∈ H
        · rw [Set.indicator_of_mem hm, mul_one, ← h]
          exact hm.1
        · rw [Set.indicator_of_notMem hm, mul_zero]; exact zero_le
      · rw [mul_zero]
    · refine le_of_eq (ENNReal.tsum_eq_zero.2 fun τ => ?_)
      split_ifs with h
      · exact Set.indicator_of_notMem (fun hm => hnK (h ▸ hm.2)) _
      · rfl
  rw [tsum_eq_tsum_nodeCount_fiber]
  refine (ENNReal.tsum_le_tsum hn).trans (le_of_eq ?_)
  rw [tsum_eq_sum (s := Finset.range K) fun n hn => if_neg (by simpa using hn),
    Finset.sum_congr rfl fun n hn => if_pos (Finset.mem_range.1 hn), Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_comm, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast]

end Skeleton

end PricedGrammars

end GapSpread
