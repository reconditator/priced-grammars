/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.Tannery
import PricedGrammars.Classical.InformationTheory.CountableGibbs
import PricedGrammars.Classical.InformationTheory.Gibbs

/-!
# The mean of an exponential family on an arbitrary index type

A nonnegative statistic `Γ` on an index type `ι` gives, at every real `θ`, the exponential sum
`Z(θ) = Σ_i e^{−θΓ(i)}` and, where it converges, the law `e^{−θΓ}/Z(θ)` with mean
`c(θ) = Σ_i e^{−θΓ(i)}·Γ(i)/Z(θ)`. This file studies `θ ↦ c(θ)` on the parameters that have a
margin: a `θ₀ < θ` at which the exponential sum still converges.

## Main definitions

* `InformationTheory.expSum Γ θ` — the exponential sum `Σ_i e^{−θΓ(i)}` (the real `tsum`).
* `InformationTheory.expMean Γ θ` — the mean `Σ_i e^{−θΓ(i)}/Z(θ)·Γ(i)` (the real `tsum`).

## Main results

* `InformationTheory.summable_exp_of_le`, `InformationTheory.summable_mul_exp` — convergence at `θ₀`
  gives convergence of the exponential sum at every `θ ≥ θ₀` and of the first moment at every
  `θ > θ₀`.
* `InformationTheory.hasDerivAt_expSum`, `InformationTheory.hasDerivAt_log_expSum` — with a margin,
  `Z` is differentiable with derivative `−Σ Γ·e^{−θΓ}`, and `ln Z` has derivative `−c(θ)`.
* `InformationTheory.expSum_lt_of_lt`, `InformationTheory.exists_expSum_eq_one` — for `Γ > 0` on a
  nonempty type the exponential sum is strictly decreasing where it converges; for `Γ` bounded below
  by a positive number it takes the value one if it is at least one at some parameter with a margin.
* `InformationTheory.continuousAt_expMean` — the mean is continuous at every parameter with a
  margin.
* `InformationTheory.expMean_anti` — the mean is nonincreasing, and strictly decreasing unless `Γ`
  is constant, between parameters with a margin (a derivative-free argument from the Gibbs
  inequality applied in both directions).
* `InformationTheory.tendsto_expMean_atTop` — for `Γ ≥ 0` whose exponential sum converges at some
  `θ₀`, when `Γ` attains its infimum `m`, the mean tends to `m` as `θ → ∞`.
* `InformationTheory.tendsto_expMean_atBot` — on a finite index type, when `Γ` attains its maximum
  `M`, the mean tends to `M` as `θ → −∞`.
* `InformationTheory.tendsto_expMean_nhdsGT` — at a `t` above which the exponential sum converges
  everywhere, if the exponential sum or the first moment diverges at `t`, the mean tends to `∞`
  as `θ ↓ t`.

## Modeling decisions

* **Real sums.** Both objects are real `tsum`s; every statement carries the convergence it
  needs, so the junk value `0` of a divergent `tsum` is never read.
* **Nonnegative statistic.** `Γ ≥ 0` is a standing hypothesis: it makes convergence monotone in `θ`
  and the exponential sum nonincreasing.
* **Margins.** "Strictly inside the convergence range" is carried as a witness `θ₀ < θ` with a
  convergent exponential sum at `θ₀`.

## Scope

No second derivative, variance or analyticity is proved; strict monotonicity is proved without
them. The limit at `−∞` is stated only on a finite index type. The divergence at the boundary is
proved under one of two explicit divergence hypotheses, not from the boundary being the infimum
of the convergence range.

## References

* L. D. Brown, *Fundamentals of Statistical Exponential Families*, IMS Lecture Notes 9 (1986).
* O. Barndorff-Nielsen, *Information and Exponential Families in Statistical Theory*, Wiley (1978).

## Tags

exponential family, partition function, mean map, log-partition derivative
-/

@[expose] public section

open scoped BigOperators Topology
open Filter

namespace InformationTheory

variable {ι : Type*}

/-- **The exponential sum** `Z(θ) = Σ_i e^{−θΓ(i)}` of a statistic `Γ` at a real `θ`, as a real
`tsum` (junk value `0` where it diverges). -/
noncomputable def expSum (Γ : ι → ℝ) (θ : ℝ) : ℝ := ∑' i, Real.exp (-(θ * Γ i))

/-- **The mean of the exponential family** at `θ`: `Σ_i e^{−θΓ(i)}/Z(θ)·Γ(i)`, as a real `tsum`
(junk value `0` where it diverges). -/
noncomputable def expMean (Γ : ι → ℝ) (θ : ℝ) : ℝ :=
  ∑' i, Real.exp (-(θ * Γ i)) / expSum Γ θ * Γ i

variable {Γ : ι → ℝ}

/-- Convergence of the exponential sum at `θ₀` gives convergence at every `θ ≥ θ₀`, for a
nonnegative statistic `Γ`. -/
theorem summable_exp_of_le (hΓ : ∀ i, 0 ≤ Γ i) {θ₀ θ : ℝ}
    (h₀ : Summable fun i => Real.exp (-(θ₀ * Γ i))) (hθ : θ₀ ≤ θ) :
    Summable fun i => Real.exp (-(θ * Γ i)) :=
  Summable.of_nonneg_of_le (fun i => (Real.exp_pos _).le)
    (fun i => Real.exp_le_exp.2 (by nlinarith [hΓ i])) h₀

/-- The pointwise bound `Γ·e^{−θΓ} ≤ e^{−θ₀Γ}/(θ − θ₀)` for a statistic `Γ` and `θ₀ < θ`. -/
lemma mul_exp_le {θ₀ θ : ℝ} (hθ : θ₀ < θ) (i : ι) :
    Γ i * Real.exp (-(θ * Γ i)) ≤ Real.exp (-(θ₀ * Γ i)) / (θ - θ₀) := by
  have ha : 0 < θ - θ₀ := sub_pos.2 hθ
  have h1 : (θ - θ₀) * Γ i ≤ Real.exp ((θ - θ₀) * Γ i) := by
    linarith [Real.add_one_le_exp ((θ - θ₀) * Γ i)]
  have hsplit : Real.exp (-(θ₀ * Γ i)) = Real.exp ((θ - θ₀) * Γ i) * Real.exp (-(θ * Γ i)) := by
    rw [← Real.exp_add]; ring_nf
  rw [le_div_iff₀ ha, hsplit]
  have := Real.exp_pos (-(θ * Γ i))
  nlinarith

/-- Convergence of the exponential sum at `θ₀` gives convergence of the first moment `Σ Γ·e^{−θΓ}`
at every `θ > θ₀`, for a nonnegative statistic `Γ`. -/
theorem summable_mul_exp (hΓ : ∀ i, 0 ≤ Γ i) {θ₀ θ : ℝ}
    (h₀ : Summable fun i => Real.exp (-(θ₀ * Γ i))) (hθ : θ₀ < θ) :
    Summable fun i => Γ i * Real.exp (-(θ * Γ i)) :=
  Summable.of_nonneg_of_le (fun i => mul_nonneg (hΓ i) (Real.exp_pos _).le)
    (mul_exp_le hθ) (h₀.div_const _)

/-- The exponential sum is positive where it converges, on a nonempty index type. -/
lemma expSum_pos [Nonempty ι] {θ : ℝ} (hZ : Summable fun i => Real.exp (-(θ * Γ i))) :
    0 < expSum Γ θ :=
  Real.tsum_exp_neg_mul_pos hZ

/-- The mean is the first moment divided by the exponential sum. -/
lemma expMean_eq_div (θ : ℝ) :
    expMean Γ θ = (∑' i, Γ i * Real.exp (-(θ * Γ i))) / expSum Γ θ := by
  rw [expMean, ← tsum_div_const]
  exact tsum_congr fun i => by ring

/-- The law `e^{−θΓ}/Z` has its mean as a `HasSum`, where the first moment converges. -/
lemma hasSum_expMean {θ : ℝ} (hN : Summable fun i => Γ i * Real.exp (-(θ * Γ i))) :
    HasSum (fun i => Real.exp (-(θ * Γ i)) / expSum Γ θ * Γ i) (expMean Γ θ) := by
  refine Summable.hasSum ?_
  have := hN.div_const (expSum Γ θ)
  exact this.congr fun i => by ring

/-- **The exponential sum is differentiable with a margin**, with derivative the negated first
moment. Here the statistic `Γ` is nonnegative, and the margin at `θ` is a `θ₀ < θ` at which the
exponential sum converges. -/
theorem hasDerivAt_expSum (hΓ : ∀ i, 0 ≤ Γ i) {θ₀ θ : ℝ}
    (h₀ : Summable fun i => Real.exp (-(θ₀ * Γ i))) (hθ : θ₀ < θ) :
    HasDerivAt (expSum Γ) (-∑' i, Γ i * Real.exp (-(θ * Γ i))) θ := by
  set θ₁ := (θ₀ + θ) / 2 with hθ₁
  have h01 : θ₀ < θ₁ := by rw [hθ₁]; linarith
  have h1 : θ₁ < θ := by rw [hθ₁]; linarith
  have hu := summable_mul_exp hΓ h₀ h01
  have hderiv : ∀ i y, HasDerivAt (fun z => Real.exp (-(z * Γ i)))
      (-(Γ i * Real.exp (-(y * Γ i)))) y := fun i y => by
    have h2 : HasDerivAt (fun z => -(z * Γ i)) (-(Γ i)) y := by
      simpa using ((hasDerivAt_id' y).mul_const (Γ i)).fun_neg
    convert h2.exp using 1
    ring
  have h := hasDerivAt_tsum_of_isPreconnected (g := fun i z => Real.exp (-(z * Γ i)))
    (g' := fun i y => -(Γ i * Real.exp (-(y * Γ i)))) hu isOpen_Ioi isPreconnected_Ioi
    (fun i y _ => hderiv i y) (fun i y hy => ?_) (Set.mem_Ioi.2 h1)
    (summable_exp_of_le hΓ h₀ hθ.le) (Set.mem_Ioi.2 h1)
  · rw [tsum_neg] at h
    exact h
  · rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hΓ i) (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (by nlinarith [hΓ i, Set.mem_Ioi.1 hy])) (hΓ i)

/-- The exponential sum of a positive statistic is strictly decreasing where it converges. -/
theorem expSum_lt_of_lt [Nonempty ι] (hΓ : ∀ i, 0 < Γ i) {θ θ' : ℝ}
    (h : Summable fun i => Real.exp (-(θ * Γ i))) (hθ : θ < θ') : expSum Γ θ' < expSum Γ θ := by
  have hlt : ∀ i, Real.exp (-(θ' * Γ i)) < Real.exp (-(θ * Γ i)) := fun i =>
    Real.exp_lt_exp.2 (by nlinarith [hΓ i])
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact Summable.tsum_lt_tsum (fun i => (hlt i).le) (hlt i)
    (summable_exp_of_le (fun i => (hΓ i).le) h hθ.le) h

/-- **The exponential sum passes through one**: for a statistic bounded below by `m > 0`, if the sum
converges at `θ₀` and is at least one at some `θ₁ > θ₀`, it is one at some `θ ≥ θ₁`. -/
theorem exists_expSum_eq_one [Nonempty ι] {m : ℝ} (hm : 0 < m) (hΓ : ∀ i, m ≤ Γ i) {θ₀ θ₁ : ℝ}
    (h₀ : Summable fun i => Real.exp (-(θ₀ * Γ i))) (h01 : θ₀ < θ₁) (h1 : 1 ≤ expSum Γ θ₁) :
    ∃ θ, θ₁ ≤ θ ∧ expSum Γ θ = 1 := by
  have hΓ0 : ∀ i, 0 ≤ Γ i := fun i => hm.le.trans (hΓ i)
  have hs1 := summable_exp_of_le hΓ0 h₀ h01.le
  have hpos := expSum_pos (Γ := Γ) hs1
  set d := expSum Γ θ₁ / m with hd
  have hd0 : 0 < d := div_pos hpos hm
  have hle : expSum Γ (θ₁ + d) ≤ 1 := by
    have hterm : ∀ i, Real.exp (-((θ₁ + d) * Γ i)) ≤
        Real.exp (-(d * m)) * Real.exp (-(θ₁ * Γ i)) := fun i => by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left (hΓ i) hd0.le])
    have h2 : expSum Γ (θ₁ + d) ≤ Real.exp (-(d * m)) * expSum Γ θ₁ := by
      rw [expSum, expSum, ← tsum_mul_left]
      exact Summable.tsum_le_tsum hterm
        (summable_exp_of_le hΓ0 h₀ (by linarith)) (hs1.mul_left _)
    have h3 : d * m = expSum Γ θ₁ := div_mul_cancel₀ _ hm.ne'
    have h4 : expSum Γ θ₁ ≤ Real.exp (expSum Γ θ₁) := by
      linarith [Real.add_one_le_exp (expSum Γ θ₁)]
    rw [h3] at h2
    refine h2.trans ?_
    rw [Real.exp_neg, inv_mul_le_one₀ (Real.exp_pos _)]
    exact h4
  have hc : ContinuousOn (expSum Γ) (Set.Icc θ₁ (θ₁ + d)) := fun θ hθ =>
    (hasDerivAt_expSum hΓ0 h₀ (h01.trans_le hθ.1)).continuousAt.continuousWithinAt
  obtain ⟨θ, hθ, h⟩ := intermediate_value_Icc' (by linarith) hc ⟨hle, h1⟩
  exact ⟨θ, hθ.1, h⟩

/-- **The first moment is continuous with a margin.** Here the statistic `Γ` is nonnegative, and the
margin at `θ` is a `θ₀ < θ` at which the exponential sum converges. -/
theorem continuousAt_moment (hΓ : ∀ i, 0 ≤ Γ i) {θ₀ θ : ℝ}
    (h₀ : Summable fun i => Real.exp (-(θ₀ * Γ i))) (hθ : θ₀ < θ) :
    ContinuousAt (fun θ => ∑' i, Γ i * Real.exp (-(θ * Γ i))) θ := by
  set θ₁ := (θ₀ + θ) / 2 with hθ₁
  have h01 : θ₀ < θ₁ := by rw [hθ₁]; linarith
  have h1 : θ₁ < θ := by rw [hθ₁]; linarith
  have hc := continuousOn_tsum (f := fun i θ => Γ i * Real.exp (-(θ * Γ i)))
    (s := Set.Ioi θ₁) (fun i => by fun_prop) (summable_mul_exp hΓ h₀ h01) (fun i y hy => ?_)
  · exact hc.continuousAt (Ioi_mem_nhds h1)
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hΓ i) (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (by nlinarith [hΓ i, Set.mem_Ioi.1 hy])) (hΓ i)

/-- **The mean is continuous with a margin.** Here the statistic `Γ` is nonnegative, and the margin
at `θ` is a `θ₀ < θ` at which the exponential sum converges. -/
theorem continuousAt_expMean [Nonempty ι] (hΓ : ∀ i, 0 ≤ Γ i) {θ₀ θ : ℝ}
    (h₀ : Summable fun i => Real.exp (-(θ₀ * Γ i))) (hθ : θ₀ < θ) :
    ContinuousAt (expMean Γ) θ := by
  have hZ := (hasDerivAt_expSum hΓ h₀ hθ).continuousAt
  have hpos := expSum_pos (Γ := Γ) (summable_exp_of_le hΓ h₀ hθ.le)
  have := (continuousAt_moment hΓ h₀ hθ).div hZ hpos.ne'
  exact this.congr (Eventually.of_forall fun θ => (expMean_eq_div θ).symm)

/-- **The logarithm of the exponential sum has derivative minus the mean**, with a margin. Here the
statistic `Γ` is nonnegative, and the margin at `θ` is a `θ₀ < θ` at which the exponential sum
converges. -/
theorem hasDerivAt_log_expSum [Nonempty ι] (hΓ : ∀ i, 0 ≤ Γ i) {θ₀ θ : ℝ}
    (h₀ : Summable fun i => Real.exp (-(θ₀ * Γ i))) (hθ : θ₀ < θ) :
    HasDerivAt (fun θ => Real.log (expSum Γ θ)) (-expMean Γ θ) θ := by
  have hpos := expSum_pos (Γ := Γ) (summable_exp_of_le hΓ h₀ hθ.le)
  have := (hasDerivAt_expSum hΓ h₀ hθ).log hpos.ne'
  convert this using 1
  rw [expMean_eq_div, neg_div]

/-- Gibbs at `θ'` for the exponential-family law at `θ`: `θ·c(θ) + ln Z(θ) ≤ θ'·c(θ) + ln Z(θ')`, at
parameters `θ` with a margin and `θ'` with a convergent exponential sum; equality makes the laws at
`θ` and `θ'` the same. Here `Γ` is a nonnegative statistic, `c(θ)` the mean, `Z(θ)` the exponential
sum, and the margin at `θ` is a `θ₀ < θ` at which that sum converges. -/
theorem mul_expMean_add_log_le [Nonempty ι] (hΓ : ∀ i, 0 ≤ Γ i) {θ₀ θ θ' : ℝ}
    (h₀ : Summable fun i => Real.exp (-(θ₀ * Γ i))) (hθ : θ₀ < θ)
    (h' : Summable fun i => Real.exp (-(θ' * Γ i))) :
    θ * expMean Γ θ + Real.log (expSum Γ θ) ≤ θ' * expMean Γ θ + Real.log (expSum Γ θ') ∧
      (θ * expMean Γ θ + Real.log (expSum Γ θ) = θ' * expMean Γ θ + Real.log (expSum Γ θ') →
        ∀ i, Real.exp (-(θ * Γ i)) / expSum Γ θ = Real.exp (-(θ' * Γ i)) / expSum Γ θ') := by
  have hZ := summable_exp_of_le hΓ h₀ hθ.le
  have hc := hasSum_expMean (summable_mul_exp hΓ h₀ hθ)
  have hp0 := Real.exp_neg_mul_div_tsum_pos hZ
  have hp := Real.hasSum_exp_neg_mul_div_tsum hZ
  have hH := Real.hasSum_negMulLog_exp_neg_mul_div_tsum hZ hc
  have hle := Real.tsum_negMulLog_le_mul_add_log_tsum_exp h' (fun i => (hp0 i).le) hp hc
  have hiff := Real.tsum_negMulLog_eq_mul_add_log_tsum_exp_iff h' (fun i => (hp0 i).le) hp hc
  rw [hH.tsum_eq] at hle hiff
  exact ⟨hle, fun h => funext_iff.1 (hiff.1 h)⟩

/-- **The mean is monotone.** Between parameters `θ₁ < θ₂` with a margin below `θ₁`, the mean does
not increase, and it strictly decreases unless `Γ` is constant. Here the statistic `Γ` is
nonnegative, and the margin is a `θ₀ < θ₁` at which the exponential sum converges. -/
theorem expMean_anti [Nonempty ι] (hΓ : ∀ i, 0 ≤ Γ i) {θ₀ θ₁ θ₂ : ℝ}
    (h₀ : Summable fun i => Real.exp (-(θ₀ * Γ i))) (h01 : θ₀ < θ₁) (h12 : θ₁ < θ₂) :
    expMean Γ θ₂ ≤ expMean Γ θ₁ ∧ ((∃ i j, Γ i ≠ Γ j) → expMean Γ θ₂ < expMean Γ θ₁) := by
  have hZ1 := summable_exp_of_le hΓ h₀ h01.le
  have hZ2 := summable_exp_of_le hΓ h₀ (h01.trans h12).le
  obtain ⟨hA, hAeq⟩ := mul_expMean_add_log_le hΓ h₀ h01 hZ2
  obtain ⟨hB, -⟩ := mul_expMean_add_log_le hΓ h₀ (h01.trans h12) hZ1
  have hle : expMean Γ θ₂ ≤ expMean Γ θ₁ := by nlinarith
  refine ⟨hle, fun ⟨i, j, hij⟩ => lt_of_le_of_ne hle fun heq => hij ?_⟩
  have hpos1 := expSum_pos (Γ := Γ) hZ1
  have hpos2 := expSum_pos (Γ := Γ) hZ2
  have hEq := hAeq (by rw [heq] at hB; linarith)
  have hlog : ∀ k, (θ₂ - θ₁) * Γ k = Real.log (expSum Γ θ₁) - Real.log (expSum Γ θ₂) := by
    intro k
    have := congrArg Real.log (hEq k)
    rw [log_exp_div hpos1, log_exp_div hpos2] at this
    linarith
  have := (hlog i).trans (hlog j).symm
  exact mul_left_cancel₀ (sub_pos.2 h12).ne' this

/-- **The mean tends to the least value of the statistic as `θ → ∞`**, when that least value `m` is
attained and the exponential sum converges somewhere. Here the statistic is nonnegative. -/
theorem tendsto_expMean_atTop (hΓ : ∀ i, 0 ≤ Γ i) {θ₀ : ℝ}
    (h₀ : Summable fun i => Real.exp (-(θ₀ * Γ i))) {m : ℝ} (hm : ∀ i, m ≤ Γ i)
    (hatt : ∃ i, Γ i = m) : Tendsto (expMean Γ) atTop (𝓝 m) := by
  obtain ⟨i₀, hi₀⟩ := hatt
  have : Nonempty ι := ⟨i₀⟩
  set θ₁ := θ₀ + 1 with hθ₁
  have h01 : θ₀ < θ₁ := by rw [hθ₁]; linarith
  -- the shifted weights `e^{−θ(Γ−m)}` and their pointwise limit, the indicator of `Γ = m`
  set g : ι → ℝ := fun i => if Γ i = m then 1 else 0 with hg
  have hlim : ∀ i, Tendsto (fun θ => Real.exp (-(θ * (Γ i - m)))) atTop (𝓝 (g i)) := by
    intro i
    by_cases h : Γ i = m
    · simp only [hg, h, if_pos, sub_self, mul_zero, neg_zero, Real.exp_zero]
      exact tendsto_const_nhds
    · simp only [hg, h, if_false]
      have hpos : 0 < Γ i - m := sub_pos.2 (lt_of_le_of_ne (hm i) (Ne.symm h))
      exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hpos)
  have hbound : ∀ θ, θ₁ ≤ θ → ∀ i, Real.exp (-(θ * (Γ i - m))) ≤
      Real.exp (θ₁ * m) * Real.exp (-(θ₁ * Γ i)) := fun θ hθ i => by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith [hm i])
  have hS1 : Summable fun i => Real.exp (θ₁ * m) * Real.exp (-(θ₁ * Γ i)) :=
    (summable_exp_of_le hΓ h₀ h01.le).mul_left _
  have hS2 : Summable fun i => Real.exp (θ₁ * m) * (Γ i * Real.exp (-(θ₁ * Γ i))) :=
    (summable_mul_exp hΓ h₀ h01).mul_left _
  have hZlim : Tendsto (fun θ => ∑' i, Real.exp (-(θ * (Γ i - m)))) atTop (𝓝 (∑' i, g i)) :=
    tendsto_tsum_of_dominated_convergence hS1 hlim
      (eventually_atTop.2 ⟨θ₁, fun θ hθ i => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]; exact hbound θ hθ i⟩)
  have hNlim : Tendsto (fun θ => ∑' i, Γ i * Real.exp (-(θ * (Γ i - m)))) atTop
      (𝓝 (∑' i, Γ i * g i)) :=
    tendsto_tsum_of_dominated_convergence hS2 (fun i => (hlim i).const_mul (Γ i))
      (eventually_atTop.2 ⟨θ₁, fun θ hθ i => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hΓ i) (Real.exp_pos _).le),
          mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hbound θ hθ i) (hΓ i)⟩)
  have hgs : Summable g := Summable.of_nonneg_of_le
    (fun i => by simp only [hg]; split_ifs <;> norm_num)
    (fun i => by
      have := le_of_tendsto (hlim i) (eventually_atTop.2 ⟨θ₁, fun θ hθ => hbound θ hθ i⟩)
      exact this) hS1
  have hgpos : 0 < ∑' i, g i :=
    hgs.tsum_pos (fun i => by simp only [hg]; split_ifs <;> norm_num) i₀
      (by simp only [hg, hi₀, if_pos]; norm_num)
  have hΓg : ∑' i, Γ i * g i = m * ∑' i, g i := by
    rw [← tsum_mul_left]
    exact tsum_congr fun i => by simp only [hg]; split_ifs with h <;> simp [h]
  have hdiv := hNlim.div hZlim hgpos.ne'
  rw [hΓg, mul_div_assoc, div_self hgpos.ne', mul_one] at hdiv
  refine hdiv.congr' (eventually_atTop.2 ⟨θ₁, fun θ hθ => ?_⟩)
  -- the shifted ratio is the mean
  have hsh : ∀ i, Real.exp (-(θ * Γ i)) = Real.exp (-(θ * m)) * Real.exp (-(θ * (Γ i - m))) :=
    fun i => by rw [← Real.exp_add]; ring_nf
  rw [expMean_eq_div, expSum]
  simp_rw [hsh, mul_left_comm (Γ _), tsum_mul_left]
  rw [mul_div_mul_left _ _ (Real.exp_pos _).ne']
  rfl

/-- **On a finite index type the mean tends to the greatest value of the statistic as
`θ → −∞`.** -/
theorem tendsto_expMean_atBot [Finite ι] {M : ℝ} (hM : ∀ i, Γ i ≤ M) (hatt : ∃ i, Γ i = M) :
    Tendsto (expMean Γ) atBot (𝓝 M) := by
  obtain ⟨i₀, hi₀⟩ := hatt
  have : Nonempty ι := ⟨i₀⟩
  have := Fintype.ofFinite ι
  set Γ' : ι → ℝ := fun i => M - Γ i with hΓ'
  have hΓ'0 : ∀ i, 0 ≤ Γ' i := fun i => sub_nonneg.2 (hM i)
  have hS : ∀ θ, Summable fun i => Real.exp (-(θ * Γ' i)) := fun θ => Summable.of_finite
  have hlim := tendsto_expMean_atTop hΓ'0 (hS 0) (m := 0) hΓ'0 ⟨i₀, by simp [hΓ', hi₀]⟩
  have hlim' := (tendsto_const_nhds (x := M)).sub (hlim.comp tendsto_neg_atBot_atTop)
  rw [sub_zero] at hlim'
  refine hlim'.congr fun θ => ?_
  -- the law at `θ` for `Γ` is the law at `−θ` for `Γ'`
  have hsh : ∀ i, Real.exp (-(θ * Γ i)) = Real.exp (-(θ * M)) * Real.exp (-(-θ * Γ' i)) :=
    fun i => by rw [← Real.exp_add]; simp only [hΓ']; ring_nf
  have hZ : expSum Γ θ = Real.exp (-(θ * M)) * expSum Γ' (-θ) := by
    rw [expSum, expSum, ← tsum_mul_left]; exact tsum_congr hsh
  have hp := Real.hasSum_exp_neg_mul_div_tsum (hS (-θ))
  have hmass : ∑' i, Real.exp (-(-θ * Γ' i)) / expSum Γ' (-θ) = 1 := hp.tsum_eq
  simp only [Function.comp, expMean]
  rw [hZ]
  have hterm : ∀ i, Real.exp (-(θ * Γ i)) / (Real.exp (-(θ * M)) * expSum Γ' (-θ)) * Γ i =
      M * (Real.exp (-(-θ * Γ' i)) / expSum Γ' (-θ)) -
        Real.exp (-(-θ * Γ' i)) / expSum Γ' (-θ) * Γ' i := fun i => by
    rw [hsh i, mul_div_mul_left _ _ (Real.exp_pos _).ne']
    simp only [hΓ']; ring
  rw [tsum_congr hterm, Summable.tsum_sub (Summable.of_finite) Summable.of_finite,
    tsum_mul_left, hmass, mul_one]

/-- Divergence of a nonnegative family gives a finite set of indices with sum above any bound. -/
lemma exists_finset_lt_sum {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) (hns : ¬ Summable f) (K : ℝ) :
    ∃ F : Finset ι, K < ∑ i ∈ F, f i := by
  by_contra h
  simp only [not_exists, not_lt] at h
  exact hns (summable_of_sum_le hf h)

/-- A finite partial sum of `θ ↦ Σ_{i∈F} f(i)·e^{−θΓ(i)}` exceeds a bound near `t` once it does
at `t`. -/
lemma eventually_lt_finsetSum {f : ι → ℝ} (F : Finset ι) {t K : ℝ}
    (hK : K < ∑ i ∈ F, f i * Real.exp (-(t * Γ i))) :
    ∀ᶠ θ in 𝓝 t, K < ∑ i ∈ F, f i * Real.exp (-(θ * Γ i)) := by
  have hc : Continuous fun θ => ∑ i ∈ F, f i * Real.exp (-(θ * Γ i)) := by fun_prop
  exact hc.continuousAt.eventually (lt_mem_nhds hK)

/-- **The mean diverges at a boundary of divergence.** If the exponential sum converges at every
`θ > t`, and at `t` either the exponential sum or the first moment diverges, then the mean tends to
`∞` as `θ ↓ t`. Here the statistic `Γ` is nonnegative. -/
theorem tendsto_expMean_nhdsGT [Nonempty ι] (hΓ : ∀ i, 0 ≤ Γ i) {t : ℝ}
    (hgood : ∀ θ, t < θ → Summable fun i => Real.exp (-(θ * Γ i)))
    (hbad : ¬ Summable (fun i => Real.exp (-(t * Γ i))) ∨
      ¬ Summable (fun i => Γ i * Real.exp (-(t * Γ i)))) :
    Tendsto (expMean Γ) (𝓝[>] t) atTop := by
  rw [tendsto_atTop]
  intro K
  by_cases hZt : Summable fun i => Real.exp (-(t * Γ i))
  · -- the exponential sum converges at `t`; the first moment does not
    have hN : ¬ Summable fun i => Γ i * Real.exp (-(t * Γ i)) := hbad.resolve_left (not_not.2 hZt)
    have hZtpos := expSum_pos (Γ := Γ) hZt
    obtain ⟨F, hF⟩ := exists_finset_lt_sum (fun i => mul_nonneg (hΓ i) (Real.exp_pos _).le) hN
      ((|K| + 1) * expSum Γ t)
    have hev := eventually_lt_finsetSum (f := Γ) F hF
    filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with θ hθF hθ
    have hθ' : t < θ := hθ
    have hZθ := hgood θ hθ'
    have hZθpos := expSum_pos (Γ := Γ) hZθ
    have hZle : expSum Γ θ ≤ expSum Γ t :=
      hZθ.tsum_le_tsum (fun i => Real.exp_le_exp.2 (by nlinarith [hΓ i])) hZt
    have hNθ := summable_mul_exp hΓ (hgood ((t + θ) / 2) (by linarith)) (by linarith : _ < θ)
    have hFle : ∑ i ∈ F, Γ i * Real.exp (-(θ * Γ i)) ≤ ∑' i, Γ i * Real.exp (-(θ * Γ i)) :=
      hNθ.sum_le_tsum F fun i _ => mul_nonneg (hΓ i) (Real.exp_pos _).le
    rw [expMean_eq_div, le_div_iff₀ hZθpos]
    have h1 : K * expSum Γ θ ≤ (|K| + 1) * expSum Γ t := by
      have := le_abs_self K
      nlinarith [abs_nonneg K]
    linarith
  · -- the exponential sum diverges at `t`, so `ln Z(θ) → ∞`, and Gibbs bounds `ln Z` by the mean
    set θ' := t + 1 with hθ'def
    have hZ' := hgood θ' (by rw [hθ'def]; linarith)
    have hZ'pos := expSum_pos (Γ := Γ) hZ'
    obtain ⟨F, hF⟩ := exists_finset_lt_sum (fun i => (Real.exp_pos _).le) hZt
      (Real.exp (|K| + Real.log (expSum Γ θ')))
    have hev := eventually_lt_finsetSum (f := fun _ => (1 : ℝ)) (Γ := Γ) F
      (by simpa using hF)
    filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (by rw [hθ'def]; linarith : t < θ'))]
      with θ hθF hθ hθ'lt
    have hθt : t < θ := hθ
    have hθ₀ : t < (t + θ) / 2 := by linarith
    have hmargin := hgood _ hθ₀
    have hZθ := hgood θ hθt
    have hZθpos := expSum_pos (Γ := Γ) hZθ
    have hFle : ∑ i ∈ F, Real.exp (-(θ * Γ i)) ≤ expSum Γ θ :=
      hZθ.sum_le_tsum F fun i _ => (Real.exp_pos _).le
    have hlogZ : |K| + Real.log (expSum Γ θ') < Real.log (expSum Γ θ) := by
      rw [Real.lt_log_iff_exp_lt hZθpos]
      simp only [one_mul] at hθF
      linarith
    obtain ⟨hG, -⟩ := mul_expMean_add_log_le hΓ hmargin (by linarith : (t + θ) / 2 < θ) hZ'
    have hmean0 : 0 ≤ expMean Γ θ := by
      rw [expMean_eq_div]
      exact div_nonneg (tsum_nonneg fun i => mul_nonneg (hΓ i) (Real.exp_pos _).le) hZθpos.le
    have hθ'θ : θ' - θ ≤ 1 := by rw [hθ'def]; linarith
    have : K < expMean Γ θ := by
      have hKabs := le_abs_self K
      nlinarith
    exact this.le

end InformationTheory
