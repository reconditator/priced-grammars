/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.Distributions.Exponential
public import PricedGrammars.Classical.Probability.GaltonWatson.Process
import PricedGrammars.Classical.Probability.GaltonWatson.KestenTreeSizes
import PricedGrammars.Classical.Probability.GaltonWatson.KolmogorovSurvival

/-!
# Yaglom's limit law for critical Galton–Watson processes

For the single-type Galton–Watson process `Z` of
`PricedGrammars/Classical/Probability/GaltonWatson/Process.lean` (one
ancestor, offspring law `μ` on `ℕ` with point masses `p`) at mean `1` with finite positive
variance `σ ^ 2`, this module proves Yaglom's limit law in its Laplace-transform form: given
`Z n > 0`, the variable `Z n / n` has Laplace transform converging, at every `t ≥ 0`, to
`1 / (1 + t σ ^ 2 / 2)`, the Laplace transform of the exponential law of mean `σ ^ 2 / 2`.

## Main results

* `GaltonWatson.tendsto_integral_cond_exp_neg_mul_generationSize_div_critical` — **Yaglom's
  limit law, Laplace form**: for `μ.real {k} = p k`, `HasSum (fun k ↦ k * p k) 1`,
  `HasSum (fun k ↦ k * (k - 1) * p k) (σ ^ 2)`, `σ ≠ 0` and `t ≥ 0`,
  `𝔼[exp (-t Z n / n) | Z n > 0] → 1 / (1 + t σ ^ 2 / 2)`.
* `GaltonWatson.tendsto_integral_cond_exp_neg_mul_generationSize_div_expMeasure` — the same
  limit written as `∫ x, exp (-t x) ∂(expMeasure (2 / σ ^ 2))`, the Laplace transform at `t` of
  Mathlib's exponential law of rate `2 / σ ^ 2`.
* `ProbabilityTheory.integral_exp_neg_mul_expMeasure` — for `r > 0` and `t ≥ 0`, the Laplace
  transform of the exponential law of rate `r` is `r / (r + t)`.
* `GaltonWatson.integral_cond_pow_generationSize` — for every offspring law and `s ∈ [0, 1]`,
  `𝔼[s ^ Z n | Z n > 0] = ((genFun p)^[n] s - (genFun p)^[n] 0) / survivalProb p n`.
* `GaltonWatson.tendsto_mul_one_sub_iterate_genFun_critical` — the analytic core: under the
  same moment hypotheses, for `t > 0` and a sequence `s n` eventually in `[0, 1)` with
  `n (1 - s n) → t`, `n (1 - (genFun p)^[n] (s n)) → t / (1 + t σ ^ 2 / 2)`.
* `GaltonWatson.tendsto_one_sub_iterate_genFun_exp_div_survivalProb_critical` — under the same
  moment hypotheses and `t ≥ 0`, `(1 - (genFun p)^[n] (exp (-t / n))) / survivalProb p n →
  (t σ ^ 2 / 2) / (1 + t σ ^ 2 / 2)`.
* Supporting statements: `GaltonWatson.tendsto_one_div_one_sub_genFun_sub` (at mean `1` and
  finite second factorial moment `v`, `1 / (1 - genFun p s) - 1 / (1 - s) → v / 2` as
  `s → 1⁻`), `GaltonWatson.tendsto_sum_range_div_of_uniform` (Cesàro averages of a triangular
  array with a uniform bound and a uniformly small tail),
  `GaltonWatson.tendsto_natCast_mul_one_sub_exp_neg_div` (`n (1 - exp (-t / n)) → t`),
  `GaltonWatson.iterate_genFun_mem_Ico`, `GaltonWatson.iterate_genFun_zero_le_iterate` and
  `GaltonWatson.apply_zero_ne_one_and_apply_one_ne_one` (a nonzero second factorial moment
  forces `p 0 ≠ 1` and `p 1 ≠ 1`).

## Modeling decisions

* The process, its sample space of offspring arrays and the offspring law `μ` with
  `μ.real {k} = p k` are those of
  `PricedGrammars/Classical/Probability/GaltonWatson/Process.lean`; the moment
  hypotheses are those of Kolmogorov's estimate `GaltonWatson.tendsto_mul_survivalProb_critical`:
  mean `1` as `HasSum (fun k ↦ k * p k) 1`, the second factorial moment (the variance at mean
  `1`) as `HasSum (fun k ↦ k * (k - 1) * p k) (σ ^ 2)`, and non-degeneracy as `σ ≠ 0`. No third
  moment is assumed.
* Conditioning on survival is Mathlib's `ProbabilityTheory.cond`, `P[|{Z n > 0}]`; the
  conditional Laplace transform of `Z n / n` at `t` is the integral of
  `exp (-t * (Z n / n))` against it. At `n = 0` the quotient `Z 0 / 0` is `0` by Lean's
  convention; only the limit `n → ∞` is claimed.
* The limit law is identified through its Laplace transform: `1 / (1 + t σ ^ 2 / 2)` is the
  Laplace transform at `t` of Mathlib's `ProbabilityTheory.expMeasure (2 / σ ^ 2)`, the
  exponential law of rate `2 / σ ^ 2`, that is of mean `σ ^ 2 / 2`.
* The proof is the analytic one: with `s n = exp (-t / n)`, the conditional transform is
  `1 - (1 - f^[n](s n)) / (1 - f^[n](0))`; the numerator is handled by telescoping
  `1 / (1 - f^[n](s)) - 1 / (1 - s)` into a sum of `g (f^[j](s))`,
  `g x = 1 / (1 - f x) - 1 / (1 - x) → σ ^ 2 / 2` as `x → 1⁻`, a Cesàro average made uniform in
  `n` by `f^[j](0) ≤ f^[j](s n) < 1` and `f^[j](0) → 1`; the denominator is Kolmogorov's
  estimate.

## Scope

* The theorem is the Laplace-transform form of Yaglom's law. Its distributional form —
  convergence in distribution of `Z n / n` given `Z n > 0` to the exponential law, for instance
  `ℙ(Z n / n > x | Z n > 0) → exp (-2 x / σ ^ 2)` for `x ≥ 0` — is not stated here: it is
  derived in `Classical/Probability/GaltonWatson/YaglomDistribution.lean` from the continuity
  theorem for Laplace transforms on `[0, ∞)` of `Classical/Probability/LaplaceContinuity.lean`
  (Mathlib has Lévy's theorem for characteristic functions,
  `MeasureTheory.ProbabilityMeasure.tendsto_iff_tendsto_charFun`, and no Laplace form).
* Only the critical case with finite positive variance is covered; the infinite-variance
  critical case (stable limits), and the subcritical Yaglom limit (a quasi-stationary law of
  `Z n` itself) are not treated.
* Single-type processes from one ancestor only; the multitype Yaglom theorem is in
  `PricedGrammars/Classical/Probability/GaltonWatson/Multitype/YaglomLimit.lean` and, in vector
  form, `PricedGrammars/Classical/Probability/GaltonWatson/Multitype/YaglomVector.lean`.

## References

* A. M. Yaglom, *Certain limit theorems of the theory of branching random processes*, Doklady
  Akad. Nauk SSSR 56 (1947).
* H. Kesten, P. Ney and F. Spitzer, *The Galton–Watson process with mean one and finite
  variance*, Theory Probab. Appl. 11 (1966).
* K. B. Athreya, P. E. Ney, *Branching Processes*, Springer, 1972, Chapter I.9.
* R. Lyons, R. Pemantle, Y. Peres, *Conceptual proofs of `L log L` criteria for mean behavior of
  branching processes*, Ann. Probab. 23 (1995), Theorem C.

## Tags

Galton–Watson process, Yaglom's theorem, critical branching, conditioning on survival, Laplace
transform, exponential law
-/

@[expose] public section

noncomputable section

open MeasureTheory Finset Filter Set Topology
open scoped ENNReal

namespace ProbabilityTheory

/-- **The Laplace transform of the exponential law**: for rate `r > 0` and `t ≥ 0`,
`∫ x, exp (-t x) ∂(expMeasure r) = r / (r + t)`. -/
theorem integral_exp_neg_mul_expMeasure {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    ∫ x, Real.exp (-t * x) ∂(expMeasure r) = r / (r + t) := by
  have hfun : (fun x ↦ (gammaPDF 1 r x).toReal • Real.exp (-t * x)) =
      (Set.Ici 0).indicator (fun x ↦ r * Real.exp (-(r + t) * x)) := by
    funext x
    rw [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg one_pos hr x), smul_eq_mul]
    by_cases hx : 0 ≤ x
    · rw [Set.indicator_of_mem (Set.mem_Ici.2 hx), gammaPDFReal, if_pos hx]
      simp only [Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    · rw [Set.indicator_of_notMem (by simpa using hx), gammaPDFReal, if_neg hx, zero_mul]
  rw [expMeasure, gammaMeasure, integral_withDensity_eq_integral_toReal_smul
    (f := gammaPDF 1 r) (measurable_gammaPDFReal 1 r).ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    hfun, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_const_mul, integral_exp_mul_Ioi (by linarith) 0]
  have : r + t ≠ 0 := by positivity
  simp only [mul_zero, Real.exp_zero]
  field_simp

end ProbabilityTheory

namespace GaltonWatson

open ProbabilityTheory

/-- A law on `ℕ` with a nonzero second factorial moment is neither the point mass at `0` nor
the point mass at `1`. -/
theorem apply_zero_ne_one_and_apply_one_ne_one {p : ℕ → ℝ} {v : ℝ} (hp : ∀ k, 0 ≤ p k)
    (hp1 : HasSum p 1) (hv : HasSum (fun k : ℕ ↦ (k : ℝ) * (k - 1) * p k) v) (hv0 : v ≠ 0) :
    p 0 ≠ 1 ∧ p 1 ≠ 1 := by
  obtain ⟨k, hk, hpk⟩ : ∃ k, 2 ≤ k ∧ p k ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : HasSum (fun k : ℕ ↦ (k : ℝ) * (k - 1) * p k) 0 := by
      have e : (fun k : ℕ ↦ (k : ℝ) * (k - 1) * p k) = fun _ ↦ 0 := by
        funext j
        rcases Nat.lt_or_ge j 2 with hj | hj
        · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
          all_goals simp
        · simp [h j hj]
      rw [e]
      exact hasSum_zero
    exact hv0 (hv.unique h0)
  have hpk' : 0 < p k := (hp k).lt_of_ne' hpk
  have hpair : ∀ j, j ≠ k → p j < 1 := fun j hj ↦ by
    have := sum_le_hasSum {j, k} (fun i _ ↦ hp i) hp1
    rw [sum_pair hj] at this
    linarith
  exact ⟨(hpair 0 (by omega)).ne, (hpair 1 (by omega)).ne⟩

/-- Unless all mass sits at `0`, the iterates of the generating function map `[0, 1)` into itself.
Here `p` is nonnegative and sums to one. -/
theorem iterate_genFun_mem_Ico {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1)
    (hp0 : p 0 ≠ 1) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (n : ℕ) :
    (genFun p)^[n] s ∈ Ico (0 : ℝ) 1 := by
  induction n with
  | zero => exact hs
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨genFun_nonneg hp ih.1, genFun_lt_one hp hp1 hp0 ih⟩

/-- The iterates of the generating function are smallest at `0` on `[0, 1]`. Here `p` is nonnegative
and sums to one. -/
theorem iterate_genFun_zero_le_iterate {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (n : ℕ) : (genFun p)^[n] 0 ≤ (genFun p)^[n] s := by
  have hmaps : MapsTo (genFun p) (Icc 0 1) (Icc 0 1) := fun _ hx ↦ genFun_mem_Icc hp hp1 hx
  induction n with
  | zero => exact hs.1
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact genFun_le_genFun hp hp1 (hmaps.iterate n ⟨le_rfl, zero_le_one⟩) (hmaps.iterate n hs) ih

/-- At mean `1` and finite second factorial moment `v`, `1 / (1 - genFun p s) - 1 / (1 - s) → v / 2`
as `s → 1⁻`. Here `p` is nonnegative and sums to one. -/
theorem tendsto_one_div_one_sub_genFun_sub {p : ℕ → ℝ} {v : ℝ} (hp : ∀ k, 0 ≤ p k)
    (hp1 : HasSum p 1) (hmean : HasSum (fun k : ℕ ↦ (k : ℝ) * p k) 1)
    (hv : HasSum (fun k : ℕ ↦ (k : ℝ) * (k - 1) * p k) v) :
    Tendsto (fun s ↦ 1 / (1 - genFun p s) - 1 / (1 - s)) (𝓝[<] 1) (𝓝 (v / 2)) := by
  have hA := tendsto_one_sub_genFun_div hp hp1 hmean
  have hB := tendsto_genFun_sub_div_sq hp hp1 hmean hv
  have h := hB.div hA one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hA.eventually_ne one_ne_zero] with s hs hA0
  have h1 : 1 - s ≠ 0 := sub_ne_zero.2 (ne_of_gt hs)
  have h2 : 1 - genFun p s ≠ 0 := fun h0 ↦ hA0 (by rw [h0, zero_div])
  simp only [Pi.div_apply]
  field_simp
  ring

/-- **Cesàro averages of a triangular array**: if eventually in `n` every `|a n j - L|` is at
most `C`, and for every `ε > 0` there is `N` such that eventually in `n` every `|a n j - L|` with
`j ≥ N` is at most `ε`, then `(∑ j < n, a n j) / n → L`. -/
theorem tendsto_sum_range_div_of_uniform {a : ℕ → ℕ → ℝ} {L C : ℝ}
    (hC : ∀ᶠ n in atTop, ∀ j, |a n j - L| ≤ C)
    (htail : ∀ ε > 0, ∃ N, ∀ᶠ n in atTop, ∀ j, N ≤ j → |a n j - L| ≤ ε) :
    Tendsto (fun n : ℕ ↦ (∑ j ∈ range n, a n j) / n) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := htail (ε / 2) (half_pos hε)
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hC.and hN)
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * N * |C| / ε)
  refine ⟨max M (max N (K + 1)), fun n hn ↦ ?_⟩
  obtain ⟨hCn, hNn⟩ := hM n (le_of_max_le_left hn)
  have hNn' : N ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hKn : K + 1 ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsum : |∑ j ∈ range n, (a n j - L)| ≤ N * |C| + n * (ε / 2) := by
    calc |∑ j ∈ range n, (a n j - L)| ≤ ∑ j ∈ range n, |a n j - L| := abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ range N, |a n j - L| + ∑ j ∈ Ico N n, |a n j - L| :=
          (sum_range_add_sum_Ico _ hNn').symm
      _ ≤ ∑ j ∈ range N, |C| + ∑ j ∈ Ico N n, ε / 2 := by
          exact add_le_add (sum_le_sum fun j _ ↦ (hCn j).trans (le_abs_self C))
            (sum_le_sum fun j hj ↦ hNn j (Finset.mem_Ico.1 hj).1)
      _ ≤ N * |C| + n * (ε / 2) := by
          simp only [sum_const, card_range, Nat.card_Ico, nsmul_eq_mul]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
            (by exact_mod_cast Nat.sub_le n N) (by positivity))
  have hKn' : (K : ℝ) < n := by exact_mod_cast (show K < n by omega)
  have hNC : 2 * N * |C| < n * ε :=
    lt_of_lt_of_le ((div_lt_iff₀ hε).1 hK) (mul_le_mul_of_nonneg_right hKn'.le hε.le)
  have heq : (∑ j ∈ range n, a n j) / n - L = (∑ j ∈ range n, (a n j - L)) / n := by
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    field_simp
  rw [Real.dist_eq, heq, abs_div, abs_of_pos hn0, div_lt_iff₀ hn0]
  linarith

/-- **The non-extinction transform along `s n`**: at mean `1` and finite variance `σ ^ 2 ≠ 0`, for
`t > 0` and `s n` eventually in `[0, 1)` with `n (1 - s n) → t`,
`n (1 - (genFun p)^[n] (s n)) → t / (1 + t σ ^ 2 / 2)`. Here `p` is nonnegative and sums to one. -/
theorem tendsto_mul_one_sub_iterate_genFun_critical {p : ℕ → ℝ} {σ t : ℝ} (hp : ∀ k, 0 ≤ p k)
    (hp1 : HasSum p 1) (hmean : HasSum (fun k : ℕ ↦ (k : ℝ) * p k) 1)
    (hvar : HasSum (fun k : ℕ ↦ (k : ℝ) * (k - 1) * p k) (σ ^ 2)) (hσ : σ ≠ 0) {s : ℕ → ℝ}
    (hs : ∀ᶠ n in atTop, s n ∈ Ico (0 : ℝ) 1) (ht : 0 < t)
    (hst : Tendsto (fun n : ℕ ↦ n * (1 - s n)) atTop (𝓝 t)) :
    Tendsto (fun n : ℕ ↦ n * (1 - (genFun p)^[n] (s n))) atTop
      (𝓝 (t / (1 + t * σ ^ 2 / 2))) := by
  obtain ⟨hp0, hp1'⟩ := apply_zero_ne_one_and_apply_one_ne_one hp hp1 hvar (pow_ne_zero 2 hσ)
  set f := genFun p with hf
  set g : ℝ → ℝ := fun x ↦ 1 / (1 - f x) - 1 / (1 - x) with hg
  have hglim : Tendsto g (𝓝[<] 1) (𝓝 (σ ^ 2 / 2)) :=
    tendsto_one_div_one_sub_genFun_sub hp hp1 hmean hvar
  have hx : Tendsto (fun j ↦ f^[j] 0) atTop (𝓝 1) := by
    have := tendsto_iterate_genFun_zero hp hp1
    rwa [extinctionProb_eq_one hp hp1 hmean le_rfl hp1'] at this
  -- near `1`, `g` is within `ε` of `σ ^ 2 / 2`
  have hnear : ∀ ε : ℝ, 0 < ε → ∃ l : ℝ, l < 1 ∧ ∀ x ∈ Set.Ioo l 1, |g x - σ ^ 2 / 2| ≤ ε := by
    intro ε hε
    obtain ⟨l, hl, hsub⟩ :=
      mem_nhdsLT_iff_exists_Ioo_subset.1 (hglim (Metric.closedBall_mem_nhds _ hε))
    exact ⟨l, hl, fun x hx ↦ by simpa [Real.dist_eq] using hsub hx⟩
  -- the tail of the orbit of any `x ∈ [0, 1)` is uniformly close to `1`
  have htail : ∀ ε > 0, ∃ N, ∀ x ∈ Ico (0 : ℝ) 1, ∀ j, N ≤ j →
      |g (f^[j] x) - σ ^ 2 / 2| ≤ ε := by
    intro ε hε
    obtain ⟨l, hl, hle⟩ := hnear ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hx.eventually (Ioi_mem_nhds hl))
    refine ⟨N, fun x hx' j hj ↦ hle _ ⟨?_, (iterate_genFun_mem_Ico hp hp1 hp0 hx' j).2⟩⟩
    have h1 : f^[N] 0 ≤ f^[j] 0 := monotone_iterate_genFun_zero hp hp1 hj
    exact lt_of_lt_of_le (hN N le_rfl) (h1.trans
      (iterate_genFun_zero_le_iterate hp hp1 (Ico_subset_Icc_self hx') j))
  -- a uniform bound on `[0, 1)`
  have hbound : ∃ C, ∀ x ∈ Ico (0 : ℝ) 1, |g x - σ ^ 2 / 2| ≤ C := by
    obtain ⟨l, hl, hle⟩ := hnear 1 one_pos
    have hcont : ContinuousOn (fun x ↦ g x - σ ^ 2 / 2) (Icc 0 l) := by
      have hsub : Icc 0 l ⊆ Ico (0 : ℝ) 1 := fun x hx ↦ ⟨hx.1, lt_of_le_of_lt hx.2 hl⟩
      have hfc : ContinuousOn f (Icc 0 l) :=
        (continuousOn_genFun hp hp1).mono fun x hx ↦ Ico_subset_Icc_self (hsub hx)
      refine ContinuousOn.sub (ContinuousOn.sub ?_ ?_) continuousOn_const
      · exact continuousOn_const.div (continuousOn_const.sub hfc) fun x hx ↦
          sub_ne_zero.2 (genFun_lt_one hp hp1 hp0 (hsub hx)).ne'
      · exact continuousOn_const.div (continuousOn_const.sub continuousOn_id) fun x hx ↦
          sub_ne_zero.2 (hsub hx).2.ne'
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    refine ⟨max C 1, fun x hx ↦ ?_⟩
    rcases le_or_gt x l with hxl | hxl
    · exact (hC x ⟨hx.1, hxl⟩).trans (le_max_left _ _)
    · exact (hle x ⟨hxl, hx.2⟩).trans (le_max_right _ _)
  obtain ⟨C, hC⟩ := hbound
  have hces : Tendsto (fun n : ℕ ↦ (∑ j ∈ range n, g (f^[j] (s n))) / n) atTop
      (𝓝 (σ ^ 2 / 2)) := by
    refine tendsto_sum_range_div_of_uniform (C := C) ?_ fun ε hε ↦ ?_
    · filter_upwards [hs] with n hn j
      exact hC _ (iterate_genFun_mem_Ico hp hp1 hp0 hn j)
    · obtain ⟨N, hN⟩ := htail ε hε
      exact ⟨N, by filter_upwards [hs] with n hn j hj using hN _ hn j hj⟩
  have hinv : Tendsto (fun n : ℕ ↦ 1 / (n * (1 - s n))) atTop (𝓝 (1 / t)) :=
    tendsto_const_nhds.div hst ht.ne'
  have hlim := (hinv.add hces).inv₀ (by positivity : 1 / t + σ ^ 2 / 2 ≠ 0)
  have hval : (1 / t + σ ^ 2 / 2)⁻¹ = t / (1 + t * σ ^ 2 / 2) := by
    field_simp
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [hs, eventually_ge_atTop 1] with n hn hn1
  have htel : ∑ j ∈ range n, g (f^[j] (s n)) = 1 / (1 - f^[n] (s n)) - 1 / (1 - s n) := by
    have : ∀ j, g (f^[j] (s n)) = 1 / (1 - f^[j + 1] (s n)) - 1 / (1 - f^[j] (s n)) :=
      fun j ↦ by rw [hg, Function.iterate_succ_apply']
    simp only [this]
    rw [sum_range_sub (fun j ↦ 1 / (1 - f^[j] (s n)))]
    simp
  have h1 : 1 - s n ≠ 0 := sub_ne_zero.2 hn.2.ne'
  have h2 : 1 - f^[n] (s n) ≠ 0 := sub_ne_zero.2 (iterate_genFun_mem_Ico hp hp1 hp0 hn n).2.ne'
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [htel, show 1 / (n * (1 - s n)) + (1 / (1 - f^[n] (s n)) - 1 / (1 - s n)) / n =
    (n * (1 - f^[n] (s n)))⁻¹ by field_simp; ring, inv_inv]

/-- `n (1 - exp (-t / n)) → t`. -/
theorem tendsto_natCast_mul_one_sub_exp_neg_div (t : ℝ) :
    Tendsto (fun n : ℕ ↦ n * (1 - Real.exp (-t / n))) atTop (𝓝 t) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  have hd := (Real.hasDerivAt_exp 0).tendsto_slope_zero
  simp only [Real.exp_zero, zero_add] at hd
  have hh : Tendsto (fun n : ℕ ↦ -t / n) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat (-t), ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n : ℝ) ≠ 0 := by positivity
    exact div_ne_zero (neg_ne_zero.2 ht) this
  have h := (hd.comp hh).const_mul t
  simp only [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have : (n : ℝ) ≠ 0 := by positivity
  simp only [Function.comp_apply, smul_eq_mul]
  field_simp
  ring

/-- At mean `1`, finite variance `σ ^ 2 ≠ 0` and `t ≥ 0`, the ratio
`(1 - (genFun p)^[n] (exp (-t / n))) / survivalProb p n` tends to
`(t σ ^ 2 / 2) / (1 + t σ ^ 2 / 2)`. Here `p` is nonnegative and sums to one. -/
theorem tendsto_one_sub_iterate_genFun_exp_div_survivalProb_critical {p : ℕ → ℝ} {σ t : ℝ}
    (hp : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1) (hmean : HasSum (fun k : ℕ ↦ (k : ℝ) * p k) 1)
    (hvar : HasSum (fun k : ℕ ↦ (k : ℝ) * (k - 1) * p k) (σ ^ 2)) (hσ : σ ≠ 0) (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ ↦ (1 - (genFun p)^[n] (Real.exp (-t / n))) / survivalProb p n) atTop
      (𝓝 (t * σ ^ 2 / 2 / (1 + t * σ ^ 2 / 2))) := by
  rcases ht.eq_or_lt with rfl | ht
  · have hfix : ∀ n, (genFun p)^[n] 1 = 1 := fun n ↦ Function.iterate_fixed (genFun_one hp1) n
    simp [hfix]
  have hs : ∀ᶠ n : ℕ in atTop, Real.exp (-t / n) ∈ Ico (0 : ℝ) 1 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (0 : ℝ) < n := by positivity
    exact ⟨(Real.exp_pos _).le, Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos (by linarith) this)⟩
  have h1 := tendsto_mul_one_sub_iterate_genFun_critical hp hp1 hmean hvar hσ hs ht
    (tendsto_natCast_mul_one_sub_exp_neg_div t)
  have h2 := tendsto_mul_survivalProb_critical hp hp1 hmean hvar hσ
  have h := h1.div h2 (by positivity)
  have hval : t / (1 + t * σ ^ 2 / 2) / (2 / σ ^ 2) = t * σ ^ 2 / 2 / (1 + t * σ ^ 2 / 2) := by
    have : σ ^ 2 ≠ 0 := by positivity
    field_simp
  rw [hval] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have : (n : ℝ) ≠ 0 := by positivity
  simp only [Pi.div_apply]
  rw [mul_div_mul_left _ _ this]

section Process

variable (μ : Measure ℕ) [IsProbabilityMeasure μ]

/-- **The generating function of `Z n` given survival**: for every offspring law with point masses
`p` and every `s ∈ [0, 1]`, `Z n` the size of generation `n`,
`𝔼[s ^ Z n | Z n > 0] = (f^[n](s) - f^[n](0)) / survivalProb p n`, `f` the offspring generating
function (both sides are `0` when `survivalProb p n = 0`). -/
theorem integral_cond_pow_generationSize {p : ℕ → ℝ} (hμ : ∀ k, μ.real {k} = p k) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    ∫ ω, s ^ generationSize n ω ∂(offspringArrayLaw μ)[|{ω | 0 < generationSize n ω}] =
      ((genFun p)^[n] s - (genFun p)^[n] 0) / survivalProb p n := by
  have hp : ∀ k, 0 ≤ p k := fun k ↦ hμ k ▸ measureReal_nonneg
  have hp1 : HasSum p 1 := hasSum_of_measureReal_singleton_eq hμ
  set P := offspringArrayLaw μ
  set B := {ω : ℕ → ℕ → ℕ | 0 < generationSize n ω} with hBdef
  have hB : MeasurableSet B := measurable_generationSize n measurableSet_Ioi
  have hPB : P.real B = survivalProb p n := by
    rw [measureReal_def, measure_generationSize_pos μ hμ, ENNReal.toReal_ofReal
      (show 0 ≤ survivalProb p n from sub_nonneg.2 (iterate_genFun_zero_mem_Icc hp hp1 n).2)]
  have hint : Integrable (fun ω ↦ s ^ generationSize n ω) P :=
    integrable_pow_of_mem_Icc (measurable_generationSize n) hs
  have hBc : Bᶜ = {ω | generationSize n ω = 0} := by
    ext ω
    simp [hBdef]
  have hcompl : ∫ ω in Bᶜ, s ^ generationSize n ω ∂P = (genFun p)^[n] 0 := by
    have : ∀ ω ∈ Bᶜ, s ^ generationSize n ω = 1 := fun ω hω ↦ by
      rw [hBc] at hω
      simp [hω.out]
    rw [setIntegral_congr_fun hB.compl this, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def, hBc, measure_generationSize_eq_zero μ hμ,
      ENNReal.toReal_ofReal (iterate_genFun_zero_mem_Icc hp hp1 n).1]
  have hsplit := integral_add_compl hB hint
  rw [integral_pow_generationSize μ hμ hs n, hcompl] at hsplit
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def, hPB,
    smul_eq_mul, div_eq_inv_mul]
  congr 1
  linarith

/-- **Yaglom's limit law** (Laplace form): at mean `1` and finite variance `σ ^ 2 ≠ 0`, for every
`t ≥ 0`, `𝔼[exp (-t Z n / n) | Z n > 0] → 1 / (1 + t σ ^ 2 / 2)`, the Laplace transform of the
exponential law of mean `σ ^ 2 / 2`. Here `Z n` is the size of generation `n`. -/
theorem tendsto_integral_cond_exp_neg_mul_generationSize_div_critical {p : ℕ → ℝ} {σ t : ℝ}
    (hμ : ∀ k, μ.real {k} = p k) (hmean : HasSum (fun k : ℕ ↦ (k : ℝ) * p k) 1)
    (hvar : HasSum (fun k : ℕ ↦ (k : ℝ) * (k - 1) * p k) (σ ^ 2)) (hσ : σ ≠ 0) (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ ↦ ∫ ω, Real.exp (-t * (generationSize n ω / n))
        ∂(offspringArrayLaw μ)[|{ω | 0 < generationSize n ω}]) atTop
      (𝓝 (1 / (1 + t * σ ^ 2 / 2))) := by
  have hp : ∀ k, 0 ≤ p k := fun k ↦ hμ k ▸ measureReal_nonneg
  have hp1 : HasSum p 1 := hasSum_of_measureReal_singleton_eq hμ
  have hp0 := (apply_zero_ne_one_and_apply_one_ne_one hp hp1 hvar (pow_ne_zero 2 hσ)).1
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_one_sub_iterate_genFun_exp_div_survivalProb_critical hp hp1 hmean hvar hσ ht)
  have hval : 1 - t * σ ^ 2 / 2 / (1 + t * σ ^ 2 / 2) = 1 / (1 + t * σ ^ 2 / 2) := by
    have : 1 + t * σ ^ 2 / 2 ≠ 0 := by positivity
    field_simp
    ring
  rw [hval] at h
  refine h.congr fun n ↦ ?_
  have hexp : ∀ ω, Real.exp (-t * (generationSize n ω / n)) =
      Real.exp (-t / n) ^ generationSize n ω := fun ω ↦ by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  simp_rw [hexp]
  have hs : Real.exp (-t / n) ∈ Icc (0 : ℝ) 1 := ⟨(Real.exp_pos _).le,
    Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg n))⟩
  rw [integral_cond_pow_generationSize μ hμ hs n]
  have hS : 1 - (genFun p)^[n] 0 ≠ 0 :=
    sub_ne_zero.2 (iterate_genFun_mem_Ico hp hp1 hp0 ⟨le_rfl, zero_lt_one⟩ n).2.ne'
  rw [survivalProb]
  field_simp
  ring

/-- **Yaglom's limit law** (Laplace form, limit named): at mean `1` and finite variance `σ ^ 2 ≠ 0`,
for every `t ≥ 0`, the Laplace transform of `Z n / n` given `Z n > 0` converges to that of the
exponential law `expMeasure (2 / σ ^ 2)` of mean `σ ^ 2 / 2`. Here `Z n` is the size of generation
`n`. -/
theorem tendsto_integral_cond_exp_neg_mul_generationSize_div_expMeasure {p : ℕ → ℝ} {σ t : ℝ}
    (hμ : ∀ k, μ.real {k} = p k) (hmean : HasSum (fun k : ℕ ↦ (k : ℝ) * p k) 1)
    (hvar : HasSum (fun k : ℕ ↦ (k : ℝ) * (k - 1) * p k) (σ ^ 2)) (hσ : σ ≠ 0) (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ ↦ ∫ ω, Real.exp (-t * (generationSize n ω / n))
        ∂(offspringArrayLaw μ)[|{ω | 0 < generationSize n ω}]) atTop
      (𝓝 (∫ x, Real.exp (-t * x) ∂(expMeasure (2 / σ ^ 2)))) := by
  have hσ2 : 0 < σ ^ 2 := by positivity
  rw [integral_exp_neg_mul_expMeasure (by positivity) ht,
    show 2 / σ ^ 2 / (2 / σ ^ 2 + t) = 1 / (1 + t * σ ^ 2 / 2) by field_simp]
  exact tendsto_integral_cond_exp_neg_mul_generationSize_div_critical μ hμ hmean hvar hσ ht

end Process

end GaltonWatson
