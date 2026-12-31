/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Analysis.GeometricFactor
public import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.IncrementVector
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegMatrix.LinearRecursionLimits
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.TypeDirection

/-!
# Limits of the generations from scaled increments

This module proves the convergence of the generations of a multitype branching process at a scale
`s n ρ ^ n`, `ρ > 1`, when the powers of the mean matrix are bounded and have limits at that scale.
A generation is the start against a power of the matrix plus the increments against the later
powers; the squares of the increments, scaled by a geometric factor, have finite expected sum, which
gives a square integrable dominating function and convergence almost surely and in mean square.

## Main definitions

* `scaledIncrementSq`, `scaledIncrementSqSum` — the scaled squares of the increments and their sum.
* `limitVector` — the limit, as the start against the limits of the powers plus a series.
* `dominatingFunction` — a bound for the squares of the generations at the scale.

## Main results

* `integrable_dominatingFunction`: the bound for the squares is integrable.
* `ae_tendsto_limitVector`: convergence almost surely, with domination.
* `tendsto_integral_sq_limitVector`: convergence in mean square, with the mean and sign of the
  limit.

## Modeling decisions

* The scale `s` is positive with `s k σ ^ k` summable for every `σ` in `(0, 1)`.
* The bounds and limits of the powers are asked on the rows of a closed set `U` of types that
  carries the start.
* Finite second moments of the offspring are assumed.

## Scope

* The bounds and limits of the powers are hypotheses here.

## Tags

multitype branching process, increments, domination, mean square convergence
-/

@[expose] public section

open Matrix Filter MeasureTheory
open scoped Topology

namespace MultitypeGaltonWatson

variable {V : Type*} [Fintype V] [DecidableEq V] {μ : V → Measure (V → ℕ)}
  [∀ R, IsProbabilityMeasure (μ R)] {M : Matrix V V ℝ}

/-- The square of the increment `k` over `ρ ^ (k + 1)`, divided by the `2 k`-th power of the
geometric factor of `ρ`. JUNK VALUE: `0` at `ρ = 0`. -/
noncomputable def scaledIncrementSq (M : Matrix V V ℝ) (ρ : ℝ) (z₀ : V → ℕ) (k : ℕ)
    (ω : ℕ → V × ℕ → V → ℕ) (R : V) : ℝ :=
  ((Real.geometricFactor ρ)⁻¹) ^ (2 * k) * (incrementVector M z₀ k ω R / ρ ^ (k + 1)) ^ 2

omit [DecidableEq V] in
/-- The scaled squares are nonnegative. -/
theorem scaledIncrementSq_nonneg {ρ : ℝ} (hρ : 1 < ρ) (z₀ : V → ℕ) (k : ℕ) (ω : ℕ → V × ℕ → V → ℕ)
    (R : V) :
    0 ≤ scaledIncrementSq M ρ z₀ k ω R :=
  mul_nonneg (pow_nonneg (inv_nonneg.2 (Real.geometricFactor_pos hρ).le) _) (sq_nonneg _)

omit [DecidableEq V] in
/-- Each scaled square is measurable in the offspring array. -/
theorem measurable_scaledIncrementSq (M : Matrix V V ℝ) (ρ : ℝ) (z₀ : V → ℕ) (k : ℕ) (R : V) :
    Measurable fun ω : ℕ → V × ℕ → V → ℕ => scaledIncrementSq M ρ z₀ k ω R :=
  (((measurable_incrementVector M z₀ k R).div_const _).pow_const 2).const_mul _

/-- The sum over `k` of the scaled squares of the increments at a type. JUNK VALUE: `0` where the
series diverges. -/
noncomputable def scaledIncrementSqSum (M : Matrix V V ℝ) (ρ : ℝ) (z₀ : V → ℕ)
    (ω : ℕ → V × ℕ → V → ℕ) (R : V) :
    ℝ :=
  ∑' k, scaledIncrementSq M ρ z₀ k ω R

/-- At `ρ > 1` with finite second moments, the expected sum of the scaled squares is finite when the
start lies in a set `U` on whose rows the powers are bounded at the scale `s n ρ ^ i`. Here `M` is
the real mean matrix of the offspring laws, the scale `s` is positive with `s k * σ ^ k` summable
for every `σ` in `(0, 1)`, and `|(M ^ i) R S| ≤ K * s n * ρ ^ i` for `R` in `U` and `i ≤ n`, with
`K ≥ 0`. -/
theorem lintegral_tsum_scaledIncrementSq_ne_top (hM : HasMeanMatrix μ M)
    (h2 : ∀ R S, ∫⁻ x, (x S : ENNReal) ^ 2 ∂μ R ≠ ⊤) {ρ : ℝ} (hρ : 1 < ρ) {U : Set V}
    (z₀ : V → ℕ) (hz : ∀ R, R ∉ U → z₀ R = 0) {s : ℕ → ℝ} (hs : ∀ n, 0 < s n)
    (hss : ∀ σ : ℝ, 0 < σ → σ < 1 → Summable fun k => s k * σ ^ k) {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ R ∈ U, ∀ S i n, i ≤ n → |(M ^ i) R S| ≤ K * s n * ρ ^ i) (R : V) :
    ∫⁻ ω, ∑' k, ENNReal.ofReal (scaledIncrementSq M ρ z₀ k ω R) ∂offspringArrayLaw μ ≠ ⊤ := by
  have hρ0 : 0 < ρ := by linarith
  have hτ := Real.geometricFactor_pos hρ
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = K * (∑ R, (z₀ R : ℝ)) *
      (∑ R', ProbabilityTheory.variance (fun x : V → ℕ => (x R : ℝ)) (μ R')) := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by
    rw [hC]
    exact mul_nonneg (mul_nonneg hK (Finset.sum_nonneg fun R _ => Nat.cast_nonneg _))
      (Finset.sum_nonneg fun R _ => ProbabilityTheory.variance_nonneg _ _)
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = (Real.geometricFactor ρ ^ 2 * ρ)⁻¹ := ⟨_, rfl⟩
  have hσp : 0 < σ := by
    rw [hσ]; exact inv_pos.2 (one_pos.trans (Real.one_lt_geometricFactor_sq_mul hρ))
  have hσ0 : 0 ≤ σ := hσp.le
  have hσ1 : σ < 1 := by
    rw [hσ]; exact inv_lt_one_of_one_lt₀ (Real.one_lt_geometricFactor_sq_mul hρ)
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℝ, ∀ k, b k = C / ρ ^ 2 * (s k * σ ^ k) := ⟨_, fun _ => rfl⟩
  have hb0 : ∀ k, 0 ≤ b k := fun k => by
    rw [hb]
    exact mul_nonneg (div_nonneg hC0 (by positivity))
      (mul_nonneg (hs k).le (pow_nonneg hσ0 k))
  have hbs : Summable b := by
    have := (hss σ hσp hσ1).mul_left (C / ρ ^ 2)
    exact this.congr fun k => (hb k).symm
  have e : ∀ k, (fun ω => scaledIncrementSq M ρ z₀ k ω R) = fun ω =>
      ((Real.geometricFactor ρ)⁻¹ ^ (2 * k) / (ρ ^ (k + 1)) ^ 2) * incrementVector M z₀ k ω R ^ 2 :=
        fun k => by
    funext ω
    unfold scaledIncrementSq
    rw [div_pow]
    ring
  have hint : ∀ k, Integrable (fun ω => scaledIncrementSq M ρ z₀ k ω R) (offspringArrayLaw μ) :=
    fun k => by
    have h' : Integrable (fun ω => incrementVector M z₀ k ω R ^ 2) (offspringArrayLaw μ) :=
      (memLp_generationVector_succ_sub_vecMul_apply hM h2 z₀ k R).integrable_sq
    rw [e k]
    exact h'.const_mul _
  have hle : ∀ k, ∫ ω, scaledIncrementSq M ρ z₀ k ω R ∂offspringArrayLaw μ ≤ b k := fun k => by
    rw [e k, integral_const_mul]
    have h1 := integral_sq_incrementVector_le hM h2 z₀ hz hbound k R
    rw [← hC] at h1
    have hcoef : 0 ≤ (Real.geometricFactor ρ)⁻¹ ^ (2 * k) / (ρ ^ (k + 1)) ^ 2 :=
      div_nonneg (pow_nonneg (inv_nonneg.2 hτ.le) _) (by positivity)
    refine (mul_le_mul_of_nonneg_left h1 hcoef).trans (le_of_eq ?_)
    rw [hb, hσ, mul_inv, mul_pow, ← inv_pow, ← pow_mul, inv_pow ρ k]
    have hk := pow_pos hρ0 k
    field_simp
    ring
  rw [lintegral_tsum fun k => (measurable_scaledIncrementSq M ρ z₀ k R).ennreal_ofReal.aemeasurable]
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ∑' k, b k)) ?_
  rw [ENNReal.ofReal_tsum_of_nonneg hb0 hbs]
  refine ENNReal.tsum_le_tsum fun k => ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (hint k)
    (ae_of_all _ fun ω => scaledIncrementSq_nonneg hρ z₀ k ω R)]
  exact ENNReal.ofReal_le_ofReal (hle k)

/-- At `ρ > 1` with finite second moments, the sum of the scaled squares is integrable when the
start lies in a set `U`. Here `M` is the real mean matrix of the offspring laws, the scale `s` is
positive with `s k * σ ^ k` summable for every `σ` in `(0, 1)`, and
`|(M ^ i) R S| ≤ K * s n * ρ ^ i` for `R` in `U` and `i ≤ n`, with `K ≥ 0`. -/
theorem integrable_scaledIncrementSqSum (hM : HasMeanMatrix μ M)
    (h2 : ∀ R S, ∫⁻ x, (x S : ENNReal) ^ 2 ∂μ R ≠ ⊤) {ρ : ℝ} (hρ : 1 < ρ) {U : Set V}
    (z₀ : V → ℕ) (hz : ∀ R, R ∉ U → z₀ R = 0) {s : ℕ → ℝ} (hs : ∀ n, 0 < s n)
    (hss : ∀ σ : ℝ, 0 < σ → σ < 1 → Summable fun k => s k * σ ^ k) {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ R ∈ U, ∀ S i n, i ≤ n → |(M ^ i) R S| ≤ K * s n * ρ ^ i) (R : V) :
    Integrable (fun ω => scaledIncrementSqSum M ρ z₀ ω R) (offspringArrayLaw μ) := by
  have h := lintegral_tsum_scaledIncrementSq_ne_top hM h2 hρ z₀ hz hs hss hK hbound R
  have hm : AEMeasurable (fun ω => ∑' k, ENNReal.ofReal (scaledIncrementSq M ρ z₀ k ω R))
      (offspringArrayLaw μ) :=
    (Measurable.tsum fun k => (measurable_scaledIncrementSq M ρ z₀ k R).ennreal_ofReal).aemeasurable
  refine (integrable_toReal_of_lintegral_ne_top hm h).congr (ae_of_all _ fun ω => ?_)
  change (∑' k, ENNReal.ofReal (scaledIncrementSq M ρ z₀ k ω R)).toReal = ∑' k,
    scaledIncrementSq M ρ z₀ k ω R
  rw [ENNReal.tsum_toReal_eq fun k => ENNReal.ofReal_ne_top]
  exact tsum_congr fun k => ENNReal.toReal_ofReal (scaledIncrementSq_nonneg hρ z₀ k ω R)

/-- At `ρ > 1` with finite second moments, almost surely the scaled squares are summable at every
type when the start lies in a set `U`. Here `M` is the real mean matrix of the offspring laws, the
scale `s` is positive with `s k * σ ^ k` summable for every `σ` in `(0, 1)`, and
`|(M ^ i) R S| ≤ K * s n * ρ ^ i` for `R` in `U` and `i ≤ n`, with `K ≥ 0`. -/
theorem ae_summable_scaledIncrementSq (hM : HasMeanMatrix μ M)
    (h2 : ∀ R S, ∫⁻ x, (x S : ENNReal) ^ 2 ∂μ R ≠ ⊤) {ρ : ℝ} (hρ : 1 < ρ) {U : Set V}
    (z₀ : V → ℕ) (hz : ∀ R, R ∉ U → z₀ R = 0) {s : ℕ → ℝ} (hs : ∀ n, 0 < s n)
    (hss : ∀ σ : ℝ, 0 < σ → σ < 1 → Summable fun k => s k * σ ^ k) {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ R ∈ U, ∀ S i n, i ≤ n → |(M ^ i) R S| ≤ K * s n * ρ ^ i) :
    ∀ᵐ ω ∂offspringArrayLaw μ, ∀ R, Summable fun k => scaledIncrementSq M ρ z₀ k ω R := by
  rw [ae_all_iff]
  intro R
  have h := lintegral_tsum_scaledIncrementSq_ne_top hM h2 hρ z₀ hz hs hss hK hbound R
  have hm : AEMeasurable (fun ω => ∑' k, ENNReal.ofReal (scaledIncrementSq M ρ z₀ k ω R))
      (offspringArrayLaw μ) :=
    (Measurable.tsum fun k => (measurable_scaledIncrementSq M ρ z₀ k R).ennreal_ofReal).aemeasurable
  filter_upwards [ae_lt_top' hm h] with ω hω
  exact (ENNReal.summable_toReal hω.ne).congr fun k =>
    ENNReal.toReal_ofReal (scaledIncrementSq_nonneg hρ z₀ k ω R)

/-- **The limit vector**: the start against `Λ 0`, plus every increment `k`, divided by
`ρ ^ (k + 1)`, against the vectors `Λ (k + 1)`. JUNK VALUE: the series reads `0` where it diverges.
-/
noncomputable def limitVector (M : Matrix V V ℝ) (ρ : ℝ) (z₀ : V → ℕ) (Λ : ℕ → V → V → ℝ)
    (ω : ℕ → V × ℕ → V → ℕ) (S : V) : ℝ :=
  ∑ R, (z₀ R : ℝ) * Λ 0 R S + ∑' k, ∑ R, incrementVector M z₀ k ω R / ρ ^ (k + 1) * Λ (k + 1) R S

/-- A constant built from the start and `K`, plus a multiple of the summed scaled squares: the
bound for the squares of the normalised generations. -/
noncomputable def dominatingFunction (M : Matrix V V ℝ) (ρ : ℝ) (z₀ : V → ℕ) (K : ℝ)
    (ω : ℕ → V × ℕ → V → ℕ) : ℝ :=
  2 * K ^ 2 * (∑ R, (z₀ R : ℝ)) ^ 2 +
    2 * K ^ 2 * (Fintype.card V) * (1 - Real.geometricFactor ρ ^ 2)⁻¹ * ∑ R,
      scaledIncrementSqSum M ρ z₀ ω R

/-- **Convergence almost surely.** At `ρ > 1` with finite second moments, from a start inside a
closed set `U`: if on the rows of `U` the powers are bounded at the scale `s n ρ ^ n` and have
limits `Λ` along a filter `l`, then almost surely the generations at that scale converge along `l`
to `limitVector`, their squares are dominated by `dominatingFunction`, the path stays in `U` and its
increments are summable. Here `M` is the real mean matrix of the offspring laws, the scale `s` is
positive with `s k * σ ^ k` summable for every `σ` in `(0, 1)`, `|(M ^ i) R S| ≤ K * s n * ρ ^ i`
for `R` in `U` and `i ≤ n`, with `K ≥ 0`, and `l` is finer than `atTop`. -/
theorem ae_tendsto_limitVector (hM : HasMeanMatrix μ M)
    (h2 : ∀ R S, ∫⁻ x, (x S : ENNReal) ^ 2 ∂μ R ≠ ⊤) {ρ : ℝ} (hρ : 1 < ρ) {U : Set V}
    (hcl : ∀ R ∈ U, ∀ S, S ∉ U → M R S = 0) (z₀ : V → ℕ) (hz : ∀ R, R ∉ U → z₀ R = 0)
    {s : ℕ → ℝ} (hs : ∀ n, 0 < s n)
    (hss : ∀ σ : ℝ, 0 < σ → σ < 1 → Summable fun k => s k * σ ^ k) {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ R ∈ U, ∀ S i n, i ≤ n → |(M ^ i) R S| ≤ K * s n * ρ ^ i)
    {l : Filter ℕ} (hl : l ≤ atTop) (Λ : ℕ → V → V → ℝ)
    (hlim : ∀ i, ∀ R ∈ U, ∀ S,
      Tendsto (fun n => (M ^ (n - i)) R S / (s n * ρ ^ (n - i))) l (𝓝 (Λ i R S))) :
    ∀ᵐ ω ∂offspringArrayLaw μ,
      (∀ S, Tendsto (fun n => (generationVector z₀ n ω S : ℝ) / (s n * ρ ^ n)) l
        (𝓝 (limitVector M ρ z₀ Λ ω S))) ∧
      (∀ n S, ((generationVector z₀ n ω S : ℝ) / (s n * ρ ^ n)) ^ 2 ≤
        dominatingFunction M ρ z₀ K ω) ∧
      (∀ n S, S ∉ U → generationVector z₀ n ω S = 0) ∧
      (∀ R, Summable fun k => |incrementVector M z₀ k ω R| / ρ ^ (k + 1)) := by
  have hρ0 : 0 < ρ := by linarith
  have hτ0 := Real.geometricFactor_pos hρ
  have hτ1 := Real.geometricFactor_lt_one hρ
  filter_upwards [ae_generationVector_eq_zero_of_closed hM hcl z₀ hz,
    ae_summable_scaledIncrementSq hM h2 hρ z₀ hz hs hss hK hbound]
    with ω hU hq
  have hCS : ∀ R, Summable (fun k => |incrementVector M z₀ k ω R / ρ ^ (k + 1)|) ∧
      (∑' k, |incrementVector M z₀ k ω R / ρ ^ (k + 1)|) ^ 2 ≤
        (1 - Real.geometricFactor ρ ^ 2)⁻¹ * scaledIncrementSqSum M ρ z₀ ω R := fun R =>
    Real.summable_abs_and_sq_tsum_le hτ0 hτ1
      (a := fun k => incrementVector M z₀ k ω R / ρ ^ (k + 1)) (hq R)
  have habs : ∀ R k, |incrementVector M z₀ k ω R / ρ ^ (k + 1)| = |incrementVector M z₀ k ω R| / ρ ^
    (k + 1) :=
    fun R k => by rw [abs_div, abs_of_pos (pow_pos hρ0 _)]
  have hsum : ∀ R, Summable fun k => |incrementVector M z₀ k ω R| / ρ ^ (k + 1) := fun R =>
    (hCS R).1.congr fun k => habs R k
  have hsq : ∀ R, (∑' k, |incrementVector M z₀ k ω R| / ρ ^ (k + 1)) ^ 2 ≤
      (1 - Real.geometricFactor ρ ^ 2)⁻¹ * scaledIncrementSqSum M ρ z₀ ω R := fun R => by
    have := (hCS R).2
    rwa [tsum_congr fun k => habs R k] at this
  have hzU : ∀ R, R ∉ U → (fun R => (z₀ R : ℝ)) R = 0 := fun R hR => by simp [hz R hR]
  have hδU : ∀ k R, R ∉ U → incrementVector M z₀ k ω R = 0 := fun k R hR =>
    incrementVector_eq_zero_of_closed hcl hU k R hR
  have hZ : ∀ n, (fun S => (generationVector z₀ n ω S : ℝ)) = (fun R => (z₀ R : ℝ)) ᵥ* M ^ n +
      ∑ k ∈ Finset.range n, incrementVector M z₀ k ω ᵥ* M ^ (n - 1 - k) := fun n =>
        generationVector_eq_sum_incrementVector M z₀ n ω
  refine ⟨fun S => ?_, fun n S => ?_, hU, hsum⟩
  · exact tendsto_linearRecursion_div hρ0 (Zr := fun n S => (generationVector z₀ n ω S : ℝ)) hZ hzU
      hδU hsum hs
      hK hbound hl Λ hlim S
  · have hb :=
      abs_linearRecursion_div_le hρ0 (Zr := fun n S => (generationVector z₀ n ω S : ℝ)) hZ hzU hδU
      hsum hs hK hbound n S
    obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ∑ R, (z₀ R : ℝ) := ⟨_, rfl⟩
    obtain ⟨t, ht⟩ : ∃ t : V → ℝ, ∀ R, t R = ∑' k, |incrementVector M z₀ k ω R| / ρ ^ (k + 1) :=
      ⟨_, fun _ => rfl⟩
    have ht0 : ∀ R, 0 ≤ t R := fun R => by
      rw [ht]; exact tsum_nonneg fun k => div_nonneg (abs_nonneg _) (pow_pos hρ0 _).le
    have ha0 : 0 ≤ a := by rw [ha]; exact Finset.sum_nonneg fun R _ => Nat.cast_nonneg _
    have e1 : ∑ R, |(fun R => (z₀ R : ℝ)) R| = a := by
      rw [ha]; exact Finset.sum_congr rfl fun R _ => abs_of_nonneg (Nat.cast_nonneg _)
    have e2 : ∑ R, ∑' k, |incrementVector M z₀ k ω R| / ρ ^ (k + 1) = ∑ R, t R :=
      Finset.sum_congr rfl fun R _ => (ht R).symm
    rw [e1, e2] at hb
    have hT2 : (∑ R, t R) ^ 2 ≤ (Fintype.card V) * ∑ R, t R ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset V)) (f := t)
      simpa [Finset.card_univ] using this
    have hT3 : ∑ R, t R ^ 2 ≤ (1 - Real.geometricFactor ρ ^ 2)⁻¹ * ∑ R,
      scaledIncrementSqSum M ρ z₀ ω R := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun R _ => by rw [ht]; exact hsq R
    have hc : 0 ≤ (1 - Real.geometricFactor ρ ^ 2)⁻¹ := inv_nonneg.2 (by nlinarith)
    have hTQ : 0 ≤ ∑ R, scaledIncrementSqSum M ρ z₀ ω R := Finset.sum_nonneg fun R _ =>
      tsum_nonneg fun k => scaledIncrementSq_nonneg hρ z₀ k ω R
    have hB0 : 0 ≤ K * (a + ∑ R, t R) :=
      mul_nonneg hK (add_nonneg ha0 (Finset.sum_nonneg fun R _ => ht0 R))
    have h4 : ((generationVector z₀ n ω S : ℝ) / (s n * ρ ^ n)) ^ 2 ≤
        (K * (a + ∑ R, t R)) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    refine h4.trans ?_
    unfold dominatingFunction
    rw [← ha]
    have hK2 : 0 ≤ K ^ 2 := sq_nonneg _
    have hcard : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
    have h5 : (a + ∑ R, t R) ^ 2 ≤ 2 * a ^ 2 + 2 * (∑ R, t R) ^ 2 := by
      nlinarith [sq_nonneg (a - ∑ R, t R)]
    have h6 : (∑ R, t R) ^ 2 ≤ (Fintype.card V) *
      ((1 - Real.geometricFactor ρ ^ 2)⁻¹ * ∑ R, scaledIncrementSqSum M ρ z₀ ω R) :=
      hT2.trans (mul_le_mul_of_nonneg_left hT3 hcard)
    calc (K * (a + ∑ R, t R)) ^ 2 = K ^ 2 * (a + ∑ R, t R) ^ 2 := by ring
      _ ≤ K ^ 2 * (2 * a ^ 2 + 2 * ((Fintype.card V) *
            ((1 - Real.geometricFactor ρ ^ 2)⁻¹ * ∑ R, scaledIncrementSqSum M ρ z₀ ω R))) :=
          mul_le_mul_of_nonneg_left (h5.trans (by linarith)) hK2
      _ = _ := by ring

/-- At `ρ > 1` with finite second moments, the dominating function is integrable when the start lies
in a set `U`. Here `M` is the real mean matrix of the offspring laws, the scale `s` is positive with
`s k * σ ^ k` summable for every `σ` in `(0, 1)`, and `|(M ^ i) R S| ≤ K * s n * ρ ^ i` for `R` in
`U` and `i ≤ n`, with `K ≥ 0`. -/
theorem integrable_dominatingFunction (hM : HasMeanMatrix μ M)
    (h2 : ∀ R S, ∫⁻ x, (x S : ENNReal) ^ 2 ∂μ R ≠ ⊤) {ρ : ℝ} (hρ : 1 < ρ) {U : Set V}
    (z₀ : V → ℕ) (hz : ∀ R, R ∉ U → z₀ R = 0) {s : ℕ → ℝ} (hs : ∀ n, 0 < s n)
    (hss : ∀ σ : ℝ, 0 < σ → σ < 1 → Summable fun k => s k * σ ^ k) {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ R ∈ U, ∀ S i n, i ≤ n → |(M ^ i) R S| ≤ K * s n * ρ ^ i) :
    Integrable (dominatingFunction M ρ z₀ K) (offspringArrayLaw μ) := by
  unfold dominatingFunction
  exact (integrable_const _).add ((integrable_finsetSum _ fun R _ =>
    integrable_scaledIncrementSqSum hM h2 hρ z₀ hz hs hss hK hbound R).const_mul _)

/-- **Convergence in mean square.** At `ρ > 1` with finite second moments, from a start inside a
closed set `U` on whose rows the powers are bounded at the scale `s n ρ ^ n` and have limits `Λ`
along a countably generated nontrivial filter `l` finer than `atTop`, the generations at that scale
converge in mean square along `l` to `limitVector`; its mean is the start against `Λ 0`, it is
nonnegative and has a finite second moment. Here `M` is the real mean matrix of the offspring laws,
the scale `s` is positive with `s k * σ ^ k` summable for every `σ` in `(0, 1)`, and
`|(M ^ i) R S| ≤ K * s n * ρ ^ i` for `R` in `U` and `i ≤ n`, with `K ≥ 0`. -/
theorem tendsto_integral_sq_limitVector (hM : HasMeanMatrix μ M)
    (h2 : ∀ R S, ∫⁻ x, (x S : ENNReal) ^ 2 ∂μ R ≠ ⊤) {ρ : ℝ} (hρ : 1 < ρ) {U : Set V}
    (hcl : ∀ R ∈ U, ∀ S, S ∉ U → M R S = 0) (z₀ : V → ℕ) (hz : ∀ R, R ∉ U → z₀ R = 0)
    {s : ℕ → ℝ} (hs : ∀ n, 0 < s n)
    (hss : ∀ σ : ℝ, 0 < σ → σ < 1 → Summable fun k => s k * σ ^ k) {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ R ∈ U, ∀ S i n, i ≤ n → |(M ^ i) R S| ≤ K * s n * ρ ^ i)
    {l : Filter ℕ} [l.NeBot] [l.IsCountablyGenerated] (hl : l ≤ atTop) (Λ : ℕ → V → V → ℝ)
    (hlim : ∀ i, ∀ R ∈ U, ∀ S,
      Tendsto (fun n => (M ^ (n - i)) R S / (s n * ρ ^ (n - i))) l (𝓝 (Λ i R S))) :
    (∀ S, AEStronglyMeasurable (fun ω => limitVector M ρ z₀ Λ ω S) (offspringArrayLaw μ)) ∧
    (∀ n S, Integrable (fun ω => ((generationVector z₀ n ω S : ℝ) / (s n * ρ ^ n) -
      limitVector M ρ z₀ Λ ω S) ^ 2) (offspringArrayLaw μ)) ∧
    (∀ S, Tendsto (fun n => ∫ ω, ((generationVector z₀ n ω S : ℝ) / (s n * ρ ^ n) -
      limitVector M ρ z₀ Λ ω S) ^ 2 ∂offspringArrayLaw μ) l (𝓝 0)) ∧
    (∀ S, Integrable (fun ω => limitVector M ρ z₀ Λ ω S) (offspringArrayLaw μ) ∧
      ∫ ω, limitVector M ρ z₀ Λ ω S ∂offspringArrayLaw μ = ∑ R, (z₀ R : ℝ) * Λ 0 R S) ∧
    (∀ᵐ ω ∂offspringArrayLaw μ, ∀ S, 0 ≤ limitVector M ρ z₀ Λ ω S) ∧
    (∀ S, Integrable (fun ω => limitVector M ρ z₀ Λ ω S ^ 2) (offspringArrayLaw μ)) := by
  have hρ0 : 0 < ρ := by linarith
  have hae := ae_tendsto_limitVector hM h2 hρ hcl z₀ hz hs hss hK hbound hl Λ hlim
  have hdom := integrable_dominatingFunction hM h2 hρ z₀ hz hs hss hK hbound
  have hXm : ∀ n S, Measurable fun ω : ℕ → V × ℕ → V → ℕ =>
      (generationVector z₀ n ω S : ℝ) / (s n * ρ ^ n) := fun n S =>
    (measurable_generationVector_real z₀ n S).div_const _
  have hYm : ∀ S, AEStronglyMeasurable (fun ω => limitVector M ρ z₀ Λ ω S) (offspringArrayLaw μ) :=
    fun S => aestronglyMeasurable_of_tendsto_ae l (fun n => (hXm n S).aestronglyMeasurable)
      (hae.mono fun ω h => h.1 S)
  have hYsq : ∀ᵐ ω ∂offspringArrayLaw μ, ∀ S, limitVector M ρ z₀ Λ ω S ^ 2 ≤
    dominatingFunction M ρ z₀ K ω := by
    filter_upwards [hae] with ω h S
    exact le_of_tendsto ((h.1 S).pow 2) (Eventually.of_forall fun n => h.2.1 n S)
  have hdiff : ∀ᵐ ω ∂offspringArrayLaw μ, ∀ n S,
      ((generationVector z₀ n ω S : ℝ) / (s n * ρ ^ n) - limitVector M ρ z₀ Λ ω S) ^ 2 ≤
        4 * dominatingFunction M ρ z₀ K ω := by
    filter_upwards [hae, hYsq] with ω h hy n S
    have h1 := h.2.1 n S
    have h2' := hy S
    nlinarith [sq_nonneg ((generationVector z₀ n ω S : ℝ) / (s n * ρ ^ n) +
      limitVector M ρ z₀ Λ ω S)]
  have hFm : ∀ n S, AEStronglyMeasurable (fun ω => ((generationVector z₀ n ω S : ℝ) /
      (s n * ρ ^ n) - limitVector M ρ z₀ Λ ω S) ^ 2) (offspringArrayLaw μ) := fun n S =>
    (((hXm n S).aestronglyMeasurable).sub (hYm S)).pow 2
  have hFb : ∀ n S, ∀ᵐ ω ∂offspringArrayLaw μ, ‖((generationVector z₀ n ω S : ℝ) /
      (s n * ρ ^ n) - limitVector M ρ z₀ Λ ω S) ^ 2‖ ≤ 4 * dominatingFunction M ρ z₀ K ω :=
        fun n S => by
    filter_upwards [hdiff] with ω h
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact h n S
  have hYint : ∀ S, Integrable (fun ω => limitVector M ρ z₀ Λ ω S) (offspringArrayLaw μ) := fun S =>
    by
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add hdom) (hYm S) ?_
    filter_upwards [hYsq] with ω hy
    rw [Real.norm_eq_abs, Pi.add_apply]
    have := hy S
    have h3 : |limitVector M ρ z₀ Λ ω S| ≤ 1 + limitVector M ρ z₀ Λ ω S ^ 2 := by
      rw [← sq_abs]
      nlinarith [sq_nonneg (|limitVector M ρ z₀ Λ ω S| - 1), abs_nonneg (limitVector M ρ z₀ Λ ω S)]
    linarith
  refine ⟨hYm, fun n S => Integrable.mono' (hdom.const_mul 4) (hFm n S) (hFb n S), fun S => ?_,
    fun S => ⟨hYint S, ?_⟩, ?_, fun S => Integrable.mono' hdom ((hYm S).pow 2) (by
      filter_upwards [hYsq] with ω hy
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hy S)⟩
  · have := tendsto_integral_filter_of_dominated_convergence (μ := offspringArrayLaw μ) (l := l)
      (F := fun n ω => ((generationVector z₀ n ω S : ℝ) / (s n * ρ ^ n) -
        limitVector M ρ z₀ Λ ω S) ^ 2) (f := fun _ => (0 : ℝ))
          (fun ω => 4 * dominatingFunction M ρ z₀ K ω)
      (Eventually.of_forall fun n => hFm n S) (Eventually.of_forall fun n => hFb n S)
      (hdom.const_mul 4) (by
        filter_upwards [hae] with ω h
        have h1 := ((h.1 S).sub_const (limitVector M ρ z₀ Λ ω S)).pow 2
        simpa using h1)
    simpa using this
  · have h1 := tendsto_integral_filter_of_dominated_convergence (μ := offspringArrayLaw μ) (l := l)
      (F := fun n ω => (generationVector z₀ n ω S : ℝ) / (s n * ρ ^ n))
      (f := fun ω => limitVector M ρ z₀ Λ ω S) (fun ω => 1 + dominatingFunction M ρ z₀ K ω)
      (Eventually.of_forall fun n => (hXm n S).aestronglyMeasurable)
      (Eventually.of_forall fun n => by
        filter_upwards [hae] with ω h
        have h1 := h.2.1 n S
        rw [Real.norm_eq_abs]
        have h3 : |(generationVector z₀ n ω S : ℝ) / (s n * ρ ^ n)| ≤
            1 + ((generationVector z₀ n ω S : ℝ) / (s n * ρ ^ n)) ^ 2 := by
          rw [← sq_abs]
          nlinarith [sq_nonneg (|(generationVector z₀ n ω S : ℝ) / (s n * ρ ^ n)| - 1),
            abs_nonneg ((generationVector z₀ n ω S : ℝ) / (s n * ρ ^ n))]
        linarith)
      ((integrable_const (1 : ℝ)).add hdom) (hae.mono fun ω h => h.1 S)
    have h2' : Tendsto (fun n => ∫ ω, (generationVector z₀ n ω S : ℝ) / (s n * ρ ^ n)
        ∂offspringArrayLaw μ) l (𝓝 (∑ R, (z₀ R : ℝ) * Λ 0 R S)) := by
      have e : ∀ n, ∫ ω, (generationVector z₀ n ω S : ℝ) / (s n * ρ ^ n) ∂offspringArrayLaw μ =
          ∑ R, (z₀ R : ℝ) * ((M ^ n) R S / (s n * ρ ^ n)) := fun n => by
        rw [integral_div, integral_generationVector hM z₀ n S]
        change (∑ R, (z₀ R : ℝ) * (M ^ n) R S) / (s n * ρ ^ n) = _
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun R _ => by ring
      simp only [e]
      refine tendsto_finsetSum _ fun R _ => ?_
      by_cases hR : R ∈ U
      · have := (hlim 0 R hR S).const_mul (z₀ R : ℝ)
        simpa using this
      · simp only [hz R hR, Nat.cast_zero, zero_mul]
        exact tendsto_const_nhds
    exact tendsto_nhds_unique h1 h2'
  · filter_upwards [hae] with ω h S
    exact ge_of_tendsto (h.1 S) (Eventually.of_forall fun n =>
      div_nonneg (Nat.cast_nonneg _) (mul_pos (hs n) (pow_pos hρ0 n)).le)

end MultitypeGaltonWatson
