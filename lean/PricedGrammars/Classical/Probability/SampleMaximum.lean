/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.ProductMeasure
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# The largest of `N` independent draws

Draw independently from one probability law and read a natural number off every draw. How large is
the largest number among the first `N`? The tail of one draw decides. When the tail falls
exponentially at rate `r`, the largest value is `log N / r` to leading order, almost surely. When
the tail falls like `c n^{-a}`, the largest value is of order `N^{1/a}` and stays random at that
scale: divided by `N^{1/a}` it converges in law to the Fréchet law of shape `a`.

## Main definitions

* `ProbabilityTheory.prefixMax` — the largest of the first `N` terms of a sequence.
* `ProbabilityTheory.sampleMax` — the largest value of `f` over a sample of size `N`.
* `ProbabilityTheory.frechetMeasure` — the law of `(c / E)^{1/a}` for `E` exponential of rate one.

## Main results

* `ProbabilityTheory.cdf_frechetMeasure` — for `a, c > 0` its distribution function is
  `exp (-(c x^{-a}))` for `x > 0` and `0` for `x ≤ 0`;
  `ProbabilityTheory.cdf_frechetMeasure_eq_scale` — in the usual parameters: `exp (-((x / s)^{-a}))`
  for `x > 0`, with the scale `s = c^{1/a}`.
* `ProbabilityTheory.tendsto_cdf_sampleMax` — a tail `c n^{-a}` with `a, c > 0` gives the Fréchet
  limit of the largest value over `N^{1/a}`, at every real `x`.
* `ProbabilityTheory.tendsto_measureReal_sampleMax_le_zero` — under the same tail, the probability
  that the largest value is at most `y N` tends to zero for every `y N = o(N^{1/a})`.
* `ProbabilityTheory.ae_tendsto_prefixMax_div_log` — exponential moments below the rate `r` and a
  floor `e^{-(r+δ)n}` along sizes of bounded gaps give `(largest of the first N) / log N → 1/r`
  almost surely.
* `ProbabilityTheory.ae_tendsto_prefixMax_div_log_zero` — with every exponential moment finite the
  same ratio tends to `0` almost surely.
* `ProbabilityTheory.tendsto_prefixMax_div_rpow_zero` — a sequence whose largest term is eventually
  at most a multiple of `log N` has its largest term over `N^p` tending to `0`, for every `p > 0`.

## Modeling decisions

* The values are natural numbers and the space of draws is discrete, so every set is measurable.
* The largest value over an empty sample is `0`.
* Convergence in law is stated as convergence of the distribution functions at every real `x`; the
  limit has a continuous distribution function.
* The floor in the almost sure statement is asked only along a set of sizes with bounded gaps, so a
  law that lives on a lattice is covered.

## Scope

Independent draws from one law. No rate of convergence, and no second-order term of the
logarithmic statement, is claimed.

## References

* B. Gnedenko, *Sur la distribution limite du terme maximum d'une série aléatoire*, Ann. of Math.
  44 (1943), 423–453.

## Tags

extreme value, sample maximum, Fréchet law, Borel-Cantelli lemma
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace ProbabilityTheory

/-! ### The largest value -/

/-- The largest of the first `N` terms of a sequence of natural numbers; `0` for `N = 0`. -/
def prefixMax (x : ℕ → ℕ) (N : ℕ) : ℕ := (Finset.range N).sup x

/-- The largest value of `f` over a sample of size `N`; `0` for `N = 0`. -/
def sampleMax {T : Type*} (f : T → ℕ) (N : ℕ) (ω : Fin N → T) : ℕ :=
  Finset.univ.sup fun i => f (ω i)

/-- The largest value is at most `y ≥ 0` exactly when every value is. -/
lemma sampleMax_le_iff {T : Type*} {f : T → ℕ} {N : ℕ} {ω : Fin N → T} {y : ℝ} (hy : 0 ≤ y) :
    (sampleMax f N ω : ℝ) ≤ y ↔ ∀ i, (f (ω i) : ℝ) ≤ y := by
  simp only [sampleMax, ← Nat.le_floor_iff hy, Finset.sup_le_iff, Finset.mem_univ, true_imp_iff]

/-- The largest of the first `N` terms is at most `y ≥ 0` exactly when each of them is. -/
lemma prefixMax_le_iff {x : ℕ → ℕ} {N : ℕ} {y : ℝ} (hy : 0 ≤ y) :
    (prefixMax x N : ℝ) ≤ y ↔ ∀ i < N, (x i : ℝ) ≤ y := by
  simp only [prefixMax, ← Nat.le_floor_iff hy, Finset.sup_le_iff, Finset.mem_range]

/-- A sequence eventually below `a log (i + 1)` has prefix maxima eventually at most `a log N`. -/
lemma eventually_prefixMax_le_mul_log {x : ℕ → ℕ} {a : ℝ}
    (h : ∀ᶠ i : ℕ in atTop, (x i : ℝ) < a * Real.log (i + 1)) :
    ∀ᶠ N : ℕ in atTop, (prefixMax x N : ℝ) ≤ a * Real.log N := by
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.1 h
  have ha : 0 < a := by
    have h1 := (Nat.cast_nonneg (x (i₀ + 1))).trans_lt (hi₀ (i₀ + 1) (Nat.le_succ _))
    refine pos_of_mul_pos_left h1 (Real.log_nonneg ?_)
    push_cast
    linarith [(Nat.cast_nonneg i₀ : (0 : ℝ) ≤ i₀)]
  have hlog : Tendsto (fun N : ℕ => a * Real.log N) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop ha
  filter_upwards [hlog.eventually_ge_atTop (prefixMax x i₀ : ℝ)] with N hN
  have hy : 0 ≤ a * Real.log N := le_trans (Nat.cast_nonneg _) hN
  refine (prefixMax_le_iff hy).2 fun i hi => ?_
  rcases lt_or_ge i i₀ with hlt | hge
  · exact le_trans (by exact_mod_cast Finset.le_sup (f := x) (Finset.mem_range.2 hlt)) hN
  · refine (hi₀ i hge).le.trans
      (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) ha.le)
    exact_mod_cast hi

/-! ### The Fréchet law -/

/-- The Fréchet law of shape `a` with constant `c`: the law of `(c / E)^{1/a}` for `E` exponential
of rate one. For `a, c > 0` its distribution function is `exp (-(c x^{-a}))` on `x > 0`
(`cdf_frechetMeasure`). In the usual parameters, shape and scale, the scale is `c^{1/a}`
(`cdf_frechetMeasure_eq_scale`). -/
def frechetMeasure (a c : ℝ) : Measure ℝ := (expMeasure 1).map fun t => (c / t) ^ (1 / a)

lemma measurable_div_rpow (a c : ℝ) : Measurable fun t : ℝ => (c / t) ^ (1 / a) := by fun_prop

/-- The Fréchet law is a probability measure, for every `a` and `c`. -/
instance isProbabilityMeasure_frechetMeasure (a c : ℝ) :
    IsProbabilityMeasure (frechetMeasure a c) :=
  have := isProbabilityMeasure_expMeasure one_pos
  Measure.isProbabilityMeasure_map (measurable_div_rpow a c).aemeasurable

/-- The distribution function of the exponential law of rate one, as a real number. -/
lemma real_Iic_expMeasure_one (x : ℝ) :
    (expMeasure 1).real (Set.Iic x) = if 0 ≤ x then 1 - Real.exp (-x) else 0 := by
  have := isProbabilityMeasure_expMeasure one_pos
  rw [← cdf_eq_real, cdf_expMeasure_eq one_pos]; simp

/-- **The distribution function of the Fréchet law**: for `a, c > 0` it is `exp (-(c x^{-a}))` at
`x > 0`, and `0` at `x ≤ 0`. -/
theorem cdf_frechetMeasure {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (x : ℝ) :
    cdf (frechetMeasure a c) x = if 0 < x then Real.exp (-(c * x ^ (-a))) else 0 := by
  have := isProbabilityMeasure_expMeasure one_pos
  have : NullSingletonClass (expMeasure 1) := by unfold expMeasure gammaMeasure; infer_instance
  have h0 : (expMeasure 1).real (Set.Iic 0) = 0 := by rw [real_Iic_expMeasure_one]; simp
  rw [cdf_eq_real, frechetMeasure,
    map_measureReal_apply (measurable_div_rpow a c) measurableSet_Iic]
  split_ifs with hx
  · have hs : 0 < x ^ a := Real.rpow_pos_of_pos hx _
    have he : c * x ^ (-a) = c / x ^ a := by rw [Real.rpow_neg hx.le, div_eq_mul_inv]
    have hiff : ∀ t : ℝ, 0 < t → ((c / t) ^ (1 / a) ≤ x ↔ c / x ^ a ≤ t) := fun t ht => by
      rw [one_div, Real.rpow_inv_le_iff_of_pos (by positivity) hx.le ha, div_le_iff₀ ht,
        div_le_iff₀ hs, mul_comm]
    have hae : ∀ᵐ t ∂(expMeasure 1), 0 < t := by
      rw [ae_iff]
      have : {b : ℝ | ¬ 0 < b} = Set.Iic 0 := by ext; simp
      rw [this]
      exact (measureReal_eq_zero_iff).1 h0
    have hset : (expMeasure 1).real ((fun t : ℝ => (c / t) ^ (1 / a)) ⁻¹' Set.Iic x)
        = (expMeasure 1).real (Set.Iio (c / x ^ a))ᶜ := by
      refine measureReal_congr ?_
      filter_upwards [hae] with t ht
      refine propext (Iff.trans (hiff t ht) ?_)
      change c / x ^ a ≤ t ↔ ¬ t < c / x ^ a
      exact not_lt.symm
    rw [hset, probReal_compl_eq_one_sub measurableSet_Iio,
      measureReal_congr (Iio_ae_eq_Iic (μ := expMeasure 1)), real_Iic_expMeasure_one,
      if_pos (by positivity), he]
    ring
  · refine le_antisymm ?_ measureReal_nonneg
    rw [← h0]
    refine measureReal_mono fun t ht => ?_
    by_contra hcon
    have ht0 : 0 < t := by simpa using hcon
    have h1 : 0 < (c / t) ^ (1 / a) := by positivity
    have h2 : (c / t) ^ (1 / a) ≤ x := ht
    linarith

/-- **The Fréchet law in its usual parameters**: for `a, c > 0` and with the scale `s = c^{1/a}` its
distribution function at `x > 0` is `exp (-((x / s)^{-a}))`. -/
theorem cdf_frechetMeasure_eq_scale {a c : ℝ} (ha : 0 < a) (hc : 0 < c) {x : ℝ} (hx : 0 < x) :
    cdf (frechetMeasure a c) x = Real.exp (-((x / c ^ (1 / a)) ^ (-a))) := by
  rw [cdf_frechetMeasure ha hc, if_pos hx, Real.div_rpow hx.le (by positivity),
    ← Real.rpow_mul hc.le, show 1 / a * -a = -1 by field_simp, Real.rpow_neg_one, div_inv_eq_mul,
    mul_comm]

section Draws

variable {T : Type*} [MeasurableSpace T] [DiscreteMeasurableSpace T] (μ : Measure T)
  [IsProbabilityMeasure μ] (f : T → ℕ)

lemma measurable_sampleMax (N : ℕ) : Measurable (sampleMax f N) := by
  refine measurable_of_Iic fun m => ?_
  have : sampleMax f N ⁻¹' Set.Iic m = ⋂ i, (fun ω : Fin N → T => ω i) ⁻¹' {t | f t ≤ m} := by
    ext ω; simp [sampleMax]
  rw [this]
  exact MeasurableSet.iInter fun i => measurable_pi_apply i MeasurableSet.of_discrete

/-- The probability that `f` is at most `y ≥ 0` is one minus its tail at `⌊y⌋`. -/
lemma measureReal_le_eq_one_sub_floor {y : ℝ} (hy : 0 ≤ y) :
    μ.real {t | (f t : ℝ) ≤ y} = 1 - μ.real {t | ⌊y⌋₊ < f t} := by
  have h : {t | (f t : ℝ) ≤ y} = {t | ⌊y⌋₊ < f t}ᶜ := by
    ext t; simp [Nat.le_floor_iff hy]
  rw [h, probReal_compl_eq_one_sub (MeasurableSet.of_discrete)]

/-- For `y ≥ 0`, the largest value of `f` over `N` independent draws from the law `μ` is at most `y`
with probability `(1 - μ (f > ⌊y⌋))^N`. -/
theorem measureReal_sampleMax_le {y : ℝ} (hy : 0 ≤ y) (N : ℕ) :
    (Measure.pi fun _ : Fin N => μ).real {ω | (sampleMax f N ω : ℝ) ≤ y}
      = (1 - μ.real {t | ⌊y⌋₊ < f t}) ^ N := by
  have h : {ω : Fin N → T | (sampleMax f N ω : ℝ) ≤ y}
      = Set.pi Set.univ fun _ => {t | (f t : ℝ) ≤ y} := by
    ext ω; simp [sampleMax_le_iff hy]
  rw [h, measureReal_def, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.toReal_pow, ← measureReal_def, measureReal_le_eq_one_sub_floor μ f hy]

/-! ### A power tail -/

section PowerTail

variable {a c : ℝ}

/-- For independent draws from one law whose values have a tail `c n^{-a}` with `a > 0`, and for
`x > 0`: the largest of `N` draws is at most `x N^{1/a}` with probability tending to
`exp (-(c x^{-a}))`. -/
theorem tendsto_measureReal_sampleMax_le (ha : 0 < a)
    (hc : Tendsto (fun n : ℕ => (n : ℝ) ^ a * μ.real {t | n < f t}) atTop (𝓝 c))
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun N : ℕ => (Measure.pi fun _ : Fin N => μ).real
      {ω | (sampleMax f N ω : ℝ) ≤ x * (N : ℝ) ^ (1 / a)}) atTop
      (𝓝 (Real.exp (-(c * x ^ (-a))))) := by
  have hNa : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / a)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  have hm : Tendsto (fun N : ℕ => ⌊x * (N : ℝ) ^ (1 / a)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (hNa.const_mul_atTop hx)
  have hr : Tendsto (fun N : ℕ => ((⌊x * (N : ℝ) ^ (1 / a)⌋₊ : ℕ) : ℝ) / (N : ℝ) ^ (1 / a))
      atTop (𝓝 x) := (tendsto_nat_floor_mul_div_atTop hx.le).comp hNa
  have hs := hr.rpow_const (p := -a) (Or.inl hx.ne')
  have hmain : Tendsto (fun N : ℕ => (N : ℝ) *
      (-μ.real {t | ⌊x * (N : ℝ) ^ (1 / a)⌋₊ < f t})) atTop (𝓝 (-(c * x ^ (-a)))) := by
    refine ((hc.comp hm).mul hs).neg.congr' ?_
    filter_upwards [eventually_gt_atTop 0, hm.eventually_gt_atTop 0] with N hN hN'
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    have hm0 : (0 : ℝ) < ((⌊x * (N : ℝ) ^ (1 / a)⌋₊ : ℕ) : ℝ) := by exact_mod_cast hN'
    simp only [Function.comp]
    rw [Real.div_rpow hm0.le (by positivity), ← Real.rpow_mul hN0.le,
      show 1 / a * -a = -1 by field_simp, Real.rpow_neg hm0.le, Real.rpow_neg_one]
    have := (Real.rpow_pos_of_pos hm0 a).ne'
    field_simp
  refine (Real.tendsto_one_add_pow_exp_of_tendsto hmain).congr fun N => ?_
  rw [measureReal_sampleMax_le μ f (by positivity)]
  ring

/-- For independent draws from one law whose values have a tail `c n^{-a}` with `a, c > 0`, the
largest of `N` draws leaves every scale smaller than `N^{1/a}` behind: it is at most `y N` with
probability tending to zero when `y N / N^{1/a} → 0`. -/
theorem tendsto_measureReal_sampleMax_le_zero (ha : 0 < a) (hc0 : 0 < c)
    (hc : Tendsto (fun n : ℕ => (n : ℝ) ^ a * μ.real {t | n < f t}) atTop (𝓝 c)) {y : ℕ → ℝ}
    (hy : Tendsto (fun N : ℕ => y N / (N : ℝ) ^ (1 / a)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (Measure.pi fun _ : Fin N => μ).real
      {ω | (sampleMax f N ω : ℝ) ≤ y N}) atTop (𝓝 0) := by
  have hlim : Tendsto (fun x : ℝ => Real.exp (-(c * x ^ (-a)))) (𝓝[>] 0) (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.2 ha)).const_mul_atTop hc0)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨x, hxε, hx⟩ := ((hlim.eventually (gt_mem_nhds hε)).and self_mem_nhdsWithin).exists
  have hx0 : (0 : ℝ) < x := hx
  filter_upwards [(tendsto_measureReal_sampleMax_le μ f ha hc hx0).eventually (gt_mem_nhds hxε),
    hy.eventually (gt_mem_nhds hx0), eventually_gt_atTop 0] with N h1 h2 hN
  have hN0 : (0 : ℝ) < (N : ℝ) ^ (1 / a) := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact (measureReal_mono fun ω (hω : (sampleMax f N ω : ℝ) ≤ y N) =>
    hω.trans ((div_lt_iff₀ hN0).1 h2).le).trans_lt h1

/-- **The largest of `N` independent draws with a tail `c n^{-a}`, `a, c > 0`, over `N^{1/a}`,
converges in law to the Fréchet law**: the distribution functions converge at every real `x`. -/
theorem tendsto_cdf_sampleMax (ha : 0 < a) (hc0 : 0 < c)
    (hc : Tendsto (fun n : ℕ => (n : ℝ) ^ a * μ.real {t | n < f t}) atTop (𝓝 c)) (x : ℝ) :
    Tendsto (fun N : ℕ => cdf ((Measure.pi fun _ : Fin N => μ).map
      fun ω => (sampleMax f N ω : ℝ) / (N : ℝ) ^ (1 / a)) x) atTop
      (𝓝 (cdf (frechetMeasure a c) x)) := by
  have hmeas : ∀ N : ℕ, Measurable fun ω : Fin N → T =>
      (sampleMax f N ω : ℝ) / (N : ℝ) ^ (1 / a) :=
    fun N => (measurable_from_top.comp (measurable_sampleMax f N)).div_const _
  have hcdf : ∀ N : ℕ, 0 < N → cdf ((Measure.pi fun _ : Fin N => μ).map
      fun ω => (sampleMax f N ω : ℝ) / (N : ℝ) ^ (1 / a)) x
      = (Measure.pi fun _ : Fin N => μ).real
        {ω | (sampleMax f N ω : ℝ) ≤ x * (N : ℝ) ^ (1 / a)} := fun N hN => by
    have := Measure.isProbabilityMeasure_map (μ := Measure.pi fun _ : Fin N => μ)
      (hmeas N).aemeasurable
    rw [cdf_eq_real, map_measureReal_apply (hmeas N) measurableSet_Iic]
    congr 1
    ext ω
    have h : (0 : ℝ) < (N : ℝ) ^ (1 / a) := by positivity
    exact div_le_iff₀ h
  rw [cdf_frechetMeasure ha hc0]
  split_ifs with hx
  · refine (tendsto_measureReal_sampleMax_le μ f ha hc hx).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    rw [hcdf N hN]
  · have h0 : Tendsto (fun N : ℕ => (0 : ℝ) / (N : ℝ) ^ (1 / a)) atTop (𝓝 0) := by simp
    refine squeeze_zero' (Eventually.of_forall fun N => cdf_nonneg _ _) ?_
      (tendsto_measureReal_sampleMax_le_zero μ f ha hc0 hc h0)
    filter_upwards [eventually_gt_atTop 0] with N hN
    rw [hcdf N hN]
    refine measureReal_mono fun ω (hω : (sampleMax f N ω : ℝ) ≤ x * (N : ℝ) ^ (1 / a)) =>
      show (sampleMax f N ω : ℝ) ≤ 0 from hω.trans ?_
    exact mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hx) (by positivity)

end PowerTail

/-! ### An exponential tail -/

/-- Stretched exponentials are summable: `exp (-(C N^δ))` over the natural numbers, `C, δ > 0`. -/
lemma summable_exp_neg_mul_rpow {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ) :
    Summable fun N : ℕ => Real.exp (-(C * (N : ℝ) ^ δ)) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / δ)
  have hk' : 1 < δ * k := by
    rw [div_lt_iff₀ hδ] at hk; linarith
  refine Summable.of_norm_bounded_eventually_nat
    ((Real.summable_nat_rpow_inv.2 hk').mul_left (k.factorial / C ^ k)) ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hy : 0 < C * (N : ℝ) ^ δ := by positivity
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg]
  calc (Real.exp (C * (N : ℝ) ^ δ))⁻¹ ≤ ((C * (N : ℝ) ^ δ) ^ k / k.factorial)⁻¹ :=
        inv_anti₀ (by positivity) (Real.pow_div_factorial_le_exp _ hy.le k)
    _ = k.factorial / C ^ k * ((N : ℝ) ^ (δ * k))⁻¹ := by
        rw [Real.rpow_mul hN0.le, Real.rpow_natCast, mul_pow]; field_simp

/-- A finite exponential moment at `t > 0`, and `t b > 1`: along independent draws from one law,
almost surely the value at every late draw `i` stays below `b log (i + 1)`. -/
theorem ae_eventually_lt_mul_log {t b : ℝ} (ht : 0 < t) (htb : 1 < t * b)
    (hK : ∫⁻ τ, ENNReal.ofReal (Real.exp (t * f τ)) ∂μ ≠ ⊤) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => μ),
      ∀ᶠ i : ℕ in atTop, (f (ω i) : ℝ) < b * Real.log (i + 1) := by
  set K := ∫⁻ τ, ENNReal.ofReal (Real.exp (t * f τ)) ∂μ with hKdef
  have hb : ∀ i : ℕ, (Measure.infinitePi fun _ : ℕ => μ) {ω | b * Real.log (i + 1) ≤ f (ω i)}
      ≤ K * ENNReal.ofReal (((i + 1 : ℕ) : ℝ) ^ (-(t * b))) := by
    intro i
    have hN0 : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := by positivity
    have he : (Measure.infinitePi fun _ : ℕ => μ) {ω | b * Real.log (i + 1) ≤ f (ω i)}
        = μ {τ | b * Real.log (i + 1) ≤ f τ} :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) i).measure_preimage
        (MeasurableSet.of_discrete (s := {τ | b * Real.log (i + 1) ≤ f τ})).nullMeasurableSet
    rw [he]
    have hsub : {τ | b * Real.log (i + 1) ≤ f τ} ⊆ {τ | ENNReal.ofReal
        (((i + 1 : ℕ) : ℝ) ^ (t * b)) ≤ ENNReal.ofReal (Real.exp (t * f τ))} := by
      intro τ hτ
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.rpow_def_of_pos hN0]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left (show b * Real.log (i + 1) ≤ f τ from hτ) ht.le
      push_cast; linarith
    refine (measure_mono hsub).trans
      ((meas_ge_le_lintegral_div (Measurable.of_discrete).aemeasurable
        (by simpa using Real.rpow_pos_of_pos hN0 _) ENNReal.ofReal_ne_top).trans ?_)
    rw [Real.rpow_neg hN0.le, ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hN0 _),
      ← div_eq_mul_inv]
  have hs : ∑' i : ℕ, (Measure.infinitePi fun _ : ℕ => μ) {ω | b * Real.log (i + 1) ≤ f (ω i)}
      ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hb)
    rw [ENNReal.tsum_mul_left]
    refine ENNReal.mul_ne_top hK ?_
    have hsum : Summable fun i : ℕ => ((i + 1 : ℕ) : ℝ) ^ (-(t * b)) :=
      (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by linarith))
    exact hsum.tsum_ofReal_ne_top
  filter_upwards [ae_eventually_notMem hs] with ω hω
  filter_upwards [hω] with i hi
  simpa using hi

/-- A floor `e^{-ρ n}`, `ρ > 0`, on the probabilities along sizes of bounded gaps, and `b > 0`: the
probability that `N` independent draws all stay at or below `b log N` is at most
`exp (-(C N^{1-ρ b}))` for some `C > 0`, for all large `N`. -/
lemma exists_measureReal_le_mul_log_pow_le {ρ b : ℝ} (hρ : 0 < ρ) {A : Set ℕ}
    (hA : ∃ K : ℕ, ∀ n : ℕ, ∃ m ∈ A, n ≤ m ∧ m ≤ n + K)
    (hL : ∀ᶠ n : ℕ in atTop ⊓ 𝓟 A, Real.exp (-(ρ * n)) ≤ μ.real {τ | f τ = n}) (hb' : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, μ.real {τ | (f τ : ℝ) ≤ b * Real.log N} ^ N
      ≤ Real.exp (-(C * (N : ℝ) ^ (1 - ρ * b))) := by
  obtain ⟨K, hK⟩ := hA
  rw [eventually_inf_principal] at hL
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hL
  have hlog : Tendsto (fun N : ℕ => b * Real.log N) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hb'
  set C := Real.exp (-(ρ * (K + 1)))
  refine ⟨C, Real.exp_pos _, ?_⟩
  filter_upwards [eventually_gt_atTop 0, hlog.eventually_ge_atTop (n₀ : ℝ)] with N hN hNn
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hy : 0 ≤ b * Real.log N := le_trans (Nat.cast_nonneg _) hNn
  obtain ⟨n, hnA, hn1, hn2⟩ := hK (⌊b * Real.log N⌋₊ + 1)
  have hfl := Nat.floor_le hy
  have hp : C * (N : ℝ) ^ (-(ρ * b)) ≤ μ.real {τ | ⌊b * Real.log N⌋₊ < f τ} := by
    have h1 := hn₀ n (by have := Nat.le_floor hNn; omega) hnA
    refine le_trans ?_ (h1.trans (measureReal_mono fun τ (hτ : f τ = n) => by
      simp only [Set.mem_ofPred_eq]; omega))
    rw [Real.rpow_def_of_pos hN0, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h2 : (n : ℝ) ≤ b * Real.log N + (K + 1) := by
      have : (n : ℝ) ≤ (⌊b * Real.log N⌋₊ : ℝ) + 1 + K := by exact_mod_cast hn2
      linarith
    nlinarith [mul_le_mul_of_nonneg_left h2 hρ.le]
  rw [measureReal_le_eq_one_sub_floor μ f hy]
  set p := μ.real {τ | ⌊b * Real.log N⌋₊ < f τ}
  have hp1 : p ≤ 1 := measureReal_le_one
  calc (1 - p) ^ N ≤ Real.exp (-p) ^ N :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-p)]) _
    _ = Real.exp (-(N * p)) := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ _ := by
        refine Real.exp_le_exp.2 (neg_le_neg ?_)
        calc C * (N : ℝ) ^ (1 - ρ * b) = N * (C * (N : ℝ) ^ (-(ρ * b))) := by
              rw [sub_eq_add_neg, Real.rpow_add hN0, Real.rpow_one]; ring
          _ ≤ N * p := by gcongr

/-- A floor `e^{-ρ n}` along sizes of bounded gaps, with `ρ, b > 0` and `ρ b < 1`, for independent
draws from one law: almost surely, for every large `N`, some draw among the first `N` passes
`b log N`. -/
theorem ae_eventually_exists_mul_log_lt {ρ b : ℝ} (hρ : 0 < ρ) (hρb : ρ * b < 1) {A : Set ℕ}
    (hA : ∃ K : ℕ, ∀ n : ℕ, ∃ m ∈ A, n ≤ m ∧ m ≤ n + K)
    (hL : ∀ᶠ n : ℕ in atTop ⊓ 𝓟 A, Real.exp (-(ρ * n)) ≤ μ.real {τ | f τ = n}) (hb : 0 < b) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => μ),
      ∀ᶠ N : ℕ in atTop, ∃ i < N, b * Real.log N < f (ω i) := by
  obtain ⟨C, hC, hq⟩ := exists_measureReal_le_mul_log_pow_le μ f hρ hA hL hb
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hq
  set s : ℕ → Set (ℕ → T) := fun N => {ω | N₀ ≤ N ∧ ∀ i < N, (f (ω i) : ℝ) ≤ b * Real.log N}
  have hb : ∀ N, (Measure.infinitePi fun _ : ℕ => μ) (s N)
      ≤ ENNReal.ofReal (Real.exp (-(C * (N : ℝ) ^ (1 - ρ * b)))) := by
    intro N
    by_cases hN : N₀ ≤ N
    · have he : s N = Set.pi (Finset.range N : Set ℕ)
          fun _ => {τ | (f τ : ℝ) ≤ b * Real.log N} := by
        ext ω; simp [s, hN, Set.mem_pi]
      rw [he, Measure.infinitePi_pi _ fun _ _ => MeasurableSet.of_discrete, Finset.prod_const,
        Finset.card_range]
      refine (ENNReal.le_ofReal_iff_toReal_le (by finiteness) (Real.exp_pos _).le).2 ?_
      rw [ENNReal.toReal_pow]
      exact hN₀ N hN
    · have : s N = ∅ := by ext ω; simp [s, hN]
      simp [this]
  have hs : ∑' N, (Measure.infinitePi fun _ : ℕ => μ) (s N) ≠ ⊤ :=
    ne_top_of_le_ne_top (summable_exp_neg_mul_rpow hC (sub_pos.2 hρb)).tsum_ofReal_ne_top
      (ENNReal.tsum_le_tsum hb)
  filter_upwards [ae_eventually_notMem hs] with ω hω
  filter_upwards [hω, eventually_ge_atTop N₀] with N hN hN'
  simpa [s, hN'] using hN

/-- The upper half of the almost sure statements: if for every `ε > 0` some exponential moment at
`t > 0` with `t (q + ε) > 1` is finite, then almost surely the largest of the first `N` independent
draws over `log N` is, for every `ε > 0`, below `q + ε` from some `N` on. -/
lemma ae_eventually_prefixMax_div_log_lt {q : ℝ}
    (hup : ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧ 1 < t * (q + ε) ∧
      ∫⁻ τ, ENNReal.ofReal (Real.exp (t * f τ)) ∂μ ≠ ⊤) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => μ), ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N : ℕ in atTop, (prefixMax (fun i => f (ω i)) N : ℝ) / Real.log N < q + ε := by
  have h1 : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => μ), ∀ k : ℕ,
      ∀ᶠ i : ℕ in atTop, (f (ω i) : ℝ) < (q + 1 / (k + 1)) * Real.log (i + 1) := by
    rw [ae_all_iff]
    intro k
    obtain ⟨t, ht, htlt, hK⟩ := hup (1 / (k + 1)) (by positivity)
    exact ae_eventually_lt_mul_log μ f ht htlt hK
  filter_upwards [h1] with ω hω ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  filter_upwards [eventually_gt_atTop 1, eventually_prefixMax_le_mul_log (hω k)]
    with N hN hNu
  have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  exact ((div_le_iff₀ hlog).2 hNu).trans_lt (by linarith)

/-- **An exponential tail at rate `r > 0`: the largest of the first `N` independent draws is
`log N / r` to leading order, almost surely.** The upper bound asks for exponential moments at every
order below `r` (in the form: for every `ε > 0` a finite moment at some `t > 0` with
`t (1/r + ε) > 1`), the lower bound for a floor `e^{-(r+δ)n}`, for every `δ > 0`, on the masses at
all large sizes of a set with bounded gaps. -/
theorem ae_tendsto_prefixMax_div_log {r : ℝ} (hr : 0 < r)
    (hup : ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧ 1 < t * (1 / r + ε) ∧
      ∫⁻ τ, ENNReal.ofReal (Real.exp (t * f τ)) ∂μ ≠ ⊤)
    {A : Set ℕ} (hA : ∃ K : ℕ, ∀ n : ℕ, ∃ m ∈ A, n ≤ m ∧ m ≤ n + K)
    (hfl : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop ⊓ 𝓟 A,
      Real.exp (-((r + δ) * n)) ≤ μ.real {τ | f τ = n}) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => μ),
      Tendsto (fun N : ℕ => (prefixMax (fun i => f (ω i)) N : ℝ) / Real.log N) atTop
        (𝓝 (1 / r)) := by
  have h2 : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => μ),
      ∀ k : ℕ, ∀ᶠ N : ℕ in atTop, ∃ i < N,
        max (1 / r - 1 / (k + 1)) (1 / (2 * r)) * Real.log N < f (ω i) := by
    rw [ae_all_iff]
    intro k
    have hε : (0 : ℝ) < 1 / (k + 1) := by positivity
    set b := max (1 / r - 1 / ((k : ℝ) + 1)) (1 / (2 * r)) with hbdef
    have hb0 : 0 < b := lt_max_of_lt_right (by positivity)
    have hrb : r * b < 1 := by
      rw [hbdef, mul_max_of_nonneg _ _ hr.le, max_lt_iff]
      constructor
      · rw [mul_sub, mul_one_div_cancel hr.ne']; nlinarith
      · field_simp; norm_num
    have hδ : 0 < (1 - r * b) / (2 * b) := by have := sub_pos.2 hrb; positivity
    exact ae_eventually_exists_mul_log_lt μ f (by positivity)
      (by rw [add_mul]; field_simp; nlinarith) hA (hfl _ hδ) hb0
  filter_upwards [ae_eventually_prefixMax_div_log_lt μ f hup, h2] with ω hω1 hω2
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  filter_upwards [eventually_gt_atTop 1, hω1 ε hε, hω2 k] with N hN hNu ⟨i, hi, hNl⟩
  have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have hge : (f (ω i) : ℝ) ≤ prefixMax (fun i => f (ω i)) N := by
    exact_mod_cast Finset.le_sup (f := fun i => f (ω i)) (Finset.mem_range.2 hi)
  have hlo : (1 / r - 1 / ((k : ℝ) + 1)) * Real.log N < prefixMax (fun i => f (ω i)) N :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog.le) (hNl.trans_le hge)
  rw [Real.dist_eq, abs_lt]
  constructor
  · have := (lt_div_iff₀ hlog).2 hlo; linarith
  · linarith

/-- With every exponential moment finite, in particular for a bounded reading, the largest of the
first `N` independent draws from one law is `o(log N)` almost surely. -/
theorem ae_tendsto_prefixMax_div_log_zero
    (hall : ∀ t : ℝ, ∫⁻ τ, ENNReal.ofReal (Real.exp (t * f τ)) ∂μ ≠ ⊤) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => μ),
      Tendsto (fun N : ℕ => (prefixMax (fun i => f (ω i)) N : ℝ) / Real.log N) atTop (𝓝 0) := by
  filter_upwards [ae_eventually_prefixMax_div_log_lt μ f fun ε hε =>
    ⟨2 / ε, by positivity, by rw [zero_add, div_mul_cancel₀ _ hε.ne']; norm_num, hall _⟩]
    with ω hω
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hω ε hε] with N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  linarith

end Draws

/-- A running maximum that is eventually at most a multiple of `log N` is `o(N^κ)` for every
`κ > 0`. -/
theorem tendsto_prefixMax_div_rpow_zero {x : ℕ → ℕ} {L : ℝ}
    (h : ∀ᶠ N : ℕ in atTop, (prefixMax x N : ℝ) ≤ L * Real.log N) {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun N : ℕ => (prefixMax x N : ℝ) / (N : ℝ) ^ κ) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ => L * (Real.log N / (N : ℝ) ^ κ)) atTop (𝓝 0) := by
    simpa using (((isLittleO_log_rpow_atTop hκ).tendsto_div_nhds_zero).comp
      tendsto_natCast_atTop_atTop).const_mul L
  refine squeeze_zero' (Eventually.of_forall fun N => by positivity) ?_ h1
  filter_upwards [h] with N hN
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hN (by positivity)

end ProbabilityTheory

end

end
