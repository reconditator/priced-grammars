/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The probability generating function of an offspring law

A law `p` on `ℕ` (`p k ≥ 0`, `∑ p k = 1`) is the offspring law of a single-type Galton–Watson
process. This module works at the level of its probability generating function
`genFun p s = ∑' k, p k * s ^ k` on `[0, 1]`: the elementary analytic properties of `genFun p`,
its slope and second-order expansion at `1` from the left in terms of the mean
`m = ∑ k p k` and the second factorial moment `∑ k (k - 1) p k`, and the extinction
probability as the least fixed point of `genFun p` in `[0, 1]`, reached by the iterates
`(genFun p)^[n] 0`.

## Main definitions

* `GaltonWatson.genFun` — the probability generating function `s ↦ ∑' k, p k * s ^ k`.
* `GaltonWatson.extinctionProb` — the supremum of the iterates `(genFun p)^[n] 0`.
* `GaltonWatson.survivalProb` — `1 - (genFun p)^[n] 0`, the survival probability of generation
  `n`.

## Main results

All results assume `p k ≥ 0` and `HasSum p 1`.

* `GaltonWatson.genFun_one`, `GaltonWatson.genFun_mem_Icc`, `GaltonWatson.monotoneOn_genFun`,
  `GaltonWatson.continuousOn_genFun`, `GaltonWatson.convexOn_genFun` — `genFun p 1 = 1`, and
  on `[0, 1]` the generating function takes values in `[0, 1]` and is monotone, continuous and
  convex.
* `GaltonWatson.one_sub_genFun_eq`, `GaltonWatson.genFun_sub_eq` — for `s ∈ [0, 1]`, under a
  finite mean `m` (and, for the second, a finite second factorial moment), exact factorisations
  of `1 - genFun p s` by `1 - s` and of `genFun p s - 1 + m (1 - s)` by `(1 - s) ^ 2`.
* `GaltonWatson.tendsto_one_sub_genFun_div`, `GaltonWatson.hasDerivWithinAt_genFun_one` — with
  finite mean `m`, `(1 - genFun p s) / (1 - s) → m` as `s → 1⁻`: `m` is the left derivative of
  `genFun p` at `1`.
* `GaltonWatson.tendsto_genFun_sub_div_sq` — with finite mean `m` and finite second factorial
  moment `v = ∑ k (k - 1) p k`, `(genFun p s - 1 + m (1 - s)) / (1 - s) ^ 2 → v / 2` as
  `s → 1⁻` (the second-order expansion of `genFun p` at `1` from the left).
* `GaltonWatson.tendsto_iterate_genFun_zero`, `GaltonWatson.isLeast_extinctionProb` — the
  iterates `(genFun p)^[n] 0` increase to `extinctionProb p`, the least fixed point of
  `genFun p` in `[0, 1]`.
* `GaltonWatson.extinctionProb_eq_one` — with finite mean `m ≤ 1` and `p 1 ≠ 1`, the extinction
  probability is `1`.
* `GaltonWatson.genFun_lt_one` — with `p 0 ≠ 1`, `genFun p s < 1` for `s ∈ [0, 1)`.

## Modeling decisions

* The law is a function `p : ℕ → ℝ` with `0 ≤ p k` and `HasSum p 1`, passed as hypotheses on
  each statement rather than bundled; `PMF ℕ` takes values in `ℝ≥0∞`, and the analysis here is
  on real power series.
* Moments enter as `HasSum` hypotheses (`HasSum (fun k ↦ k * p k) m`,
  `HasSum (fun k ↦ k * (k - 1) * p k) v`), so finiteness of the moment is part of the hypothesis
  and the value is named; nothing is assumed about moments not mentioned.
* No random process is constructed. The extinction and survival probabilities are defined
  through the generating-function identity of the Galton–Watson process (the generation-`n` size
  started from one individual has generating function `(genFun p)^[n]`), so
  `(genFun p)^[n] 0` stands for the probability that generation `n` is empty.
* `extinctionProb` is defined as a supremum (`⨆ n`), which is a limit by monotonicity; the
  least-fixed-point characterisation is a theorem.

## Scope

* Single-type processes only; the multitype polynomial systems of
  `PricedGrammars.Classical.PolynomialSystem.Basic` are finite-support and are not bridged here.
  Their offspring measures and the identification of their generating function with the real
  evaluation (`MonotonePolySystem.genFun_offspringMeasure`) are in
  `PricedGrammars/Classical/Probability/GaltonWatson/Multitype/GenFun.lean`.
* The generating function is studied on `[0, 1]` only; no analytic continuation or complex
  argument is considered.
* The extinction criterion is proved in the direction `m ≤ 1, p 1 ≠ 1 ⟹ extinctionProb p = 1`;
  the converse (`m > 1 ⟹ extinctionProb p < 1`) is `GaltonWatson.extinctionProb_lt_one` in
  `PricedGrammars/Classical/Probability/GaltonWatson/KestenStigumVariance.lean`.
* The left derivative at `1` is the only derivative statement; the second-order fact is the
  limit `tendsto_genFun_sub_div_sq`, not a statement about `deriv (deriv (genFun p))`.

## Tags

Galton–Watson process, probability generating function, extinction probability
-/

@[expose] public section

noncomputable section

open Filter Finset Set Topology

namespace GaltonWatson

variable {p : ℕ → ℝ}

/-- The **probability generating function** `s ↦ ∑ₖ pₖ sᵏ` of a law `p` on `ℕ`. JUNK VALUE: `0`
where the series does not converge. -/
def genFun (p : ℕ → ℝ) (s : ℝ) : ℝ := ∑' k, p k * s ^ k

/-- The series of `genFun p s` converges for `s ∈ [0, 1]`. Here `p` is nonnegative and sums to one.
-/
theorem summable_genFun (hp : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Summable fun k ↦ p k * s ^ k :=
  hp1.summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hp k) (pow_nonneg hs.1 k))
    fun k ↦ mul_le_of_le_one_right (hp k) (pow_le_one₀ hs.1 hs.2)

/-- **The generating function is `1` at `1`**: `genFun p 1 = 1` for `p` summing to one. -/
theorem genFun_one (hp1 : HasSum p 1) : genFun p 1 = 1 := by
  simp [genFun, hp1.tsum_eq]

theorem genFun_zero : genFun p 0 = p 0 := by
  rw [genFun, tsum_eq_single 0 fun k hk ↦ by simp [hk]]
  simp

theorem genFun_nonneg (hp : ∀ k, 0 ≤ p k) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ genFun p s :=
  tsum_nonneg fun k ↦ mul_nonneg (hp k) (pow_nonneg hs k)

theorem genFun_le_genFun (hp : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hst : s ≤ t) : genFun p s ≤ genFun p t :=
  (summable_genFun hp hp1 hs).tsum_le_tsum
    (fun k ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1 hst k) (hp k))
    (summable_genFun hp hp1 ht)

/-- The generating function is monotone on `[0, 1]`. Here `p` is nonnegative and sums to one. -/
theorem monotoneOn_genFun (hp : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1) :
    MonotoneOn (genFun p) (Icc 0 1) :=
  fun _ hs _ ht hst ↦ genFun_le_genFun hp hp1 hs ht hst

/-- The generating function maps `[0, 1]` into itself. Here `p` is nonnegative and sums to one. -/
theorem genFun_mem_Icc (hp : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : genFun p s ∈ Icc (0 : ℝ) 1 :=
  ⟨genFun_nonneg hp hs.1, genFun_one hp1 ▸
    genFun_le_genFun hp hp1 hs ⟨zero_le_one, le_rfl⟩ hs.2⟩

/-- The generating function is continuous on `[0, 1]`. Here `p` is nonnegative and sums to one. -/
theorem continuousOn_genFun (hp : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1) :
    ContinuousOn (genFun p) (Icc 0 1) :=
  continuousOn_tsum (fun k ↦ (continuous_const.mul (continuous_pow k)).continuousOn)
    hp1.summable fun k s hs ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hp k) (pow_nonneg hs.1 k))]
      exact mul_le_of_le_one_right (hp k) (pow_le_one₀ hs.1 hs.2)

/-- The generating function is convex on `[0, 1]`. Here `p` is nonnegative and sums to one. -/
theorem convexOn_genFun (hp : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1) :
    ConvexOn ℝ (Icc 0 1) (genFun p) := by
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxy : a • x + b • y ∈ Icc (0 : ℝ) 1 := convex_Icc 0 1 hx hy ha hb hab
  simp only [smul_eq_mul] at hxy ⊢
  have h1 := (summable_genFun hp hp1 hx).mul_left a
  have h2 := (summable_genFun hp hp1 hy).mul_left b
  rw [genFun, genFun, genFun, ← tsum_mul_left, ← tsum_mul_left, ← h1.tsum_add h2]
  refine (summable_genFun hp hp1 hxy).tsum_le_tsum (fun k ↦ ?_) (h1.add h2)
  have := (convexOn_pow (𝕜 := ℝ) k).2 (mem_Ici.2 hx.1) (mem_Ici.2 hy.1) ha hb hab
  simp only [smul_eq_mul] at this
  nlinarith [hp k]

/-! ### Factoring `1 - sᵏ` and its second-order remainder -/

/-- Gauss's sum in `ℝ`: `2 ∑_{i<k} i = k (k - 1)`. -/
theorem sum_range_natCast_mul_two (k : ℕ) : (∑ i ∈ range k, (i : ℝ)) * 2 = k * (k - 1) := by
  induction k with
  | zero => simp
  | succ n ih => rw [sum_range_succ, add_mul, ih]; push_cast; ring

/-- `k - ∑_{i<k} sⁱ = (1 - s) ∑_{i<k} ∑_{j<i} sʲ`. -/
theorem natCast_sub_geom_sum (s : ℝ) (k : ℕ) :
    (k : ℝ) - ∑ i ∈ range k, s ^ i = (1 - s) * ∑ i ∈ range k, ∑ j ∈ range i, s ^ j := by
  rw [mul_sum]
  simp_rw [mul_neg_geom_sum]
  simp [sum_sub_distrib]

/-- The second-order remainder of `sᵏ` at `1`:
`sᵏ - 1 + k (1 - s) = (1 - s)² ∑_{i<k} ∑_{j<i} sʲ`. -/
theorem pow_sub_one_add_mul_eq (s : ℝ) (k : ℕ) :
    s ^ k - 1 + k * (1 - s) = (1 - s) ^ 2 * ∑ i ∈ range k, ∑ j ∈ range i, s ^ j := by
  have h := natCast_sub_geom_sum s k
  have h' := mul_neg_geom_sum s k
  linear_combination (1 - s) * h + h'

theorem geom_sum_le_natCast {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (k : ℕ) :
    ∑ i ∈ range k, s ^ i ≤ k := by
  simpa using sum_le_sum fun i (_ : i ∈ range k) ↦ pow_le_one₀ hs.1 hs.2

theorem sum_geom_sum_nonneg {s : ℝ} (hs : 0 ≤ s) (k : ℕ) :
    0 ≤ ∑ i ∈ range k, ∑ j ∈ range i, s ^ j :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ pow_nonneg hs _

theorem sum_geom_sum_le {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (k : ℕ) :
    ∑ i ∈ range k, ∑ j ∈ range i, s ^ j ≤ ∑ i ∈ range k, (i : ℝ) :=
  sum_le_sum fun i _ ↦ geom_sum_le_natCast hs i

/-! ### The slope and the second-order expansion at `1` -/

theorem summable_mul_geom_sum (hp : ∀ k, 0 ≤ p k) {m : ℝ}
    (hm : HasSum (fun k : ℕ ↦ (k : ℝ) * p k) m)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : Summable fun k ↦ p k * ∑ i ∈ range k, s ^ i :=
  hm.summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hp k) (sum_nonneg fun _ _ ↦ pow_nonneg hs.1 _))
    fun k ↦ by
      rw [mul_comm (k : ℝ)]
      exact mul_le_mul_of_nonneg_left (geom_sum_le_natCast hs k) (hp k)

/-- The remainder polynomial lies in `[0, k(k-1)/2]` on `[0, 1]`. -/
theorem sum_geom_sum_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range i, x ^ j ∈
      Set.Icc (0 : ℝ) ((k : ℝ) * (k - 1) / 2) := by
  refine ⟨sum_geom_sum_nonneg hx.1 k, (sum_geom_sum_le hx k).trans_eq ?_⟩
  have := sum_range_natCast_mul_two k
  linarith

/-- The series `∑ᵢ p i ∑_{a < N i} ∑_{b < a} xᵇ` of the remainder polynomials converges for
`x ∈ [0, 1]`, for nonnegative `p` and counts `N` whose second factorial series
`∑ᵢ N i (N i − 1) p i` converges. -/
theorem summable_mul_sum_geom_sum_of_hasSum {ι : Type*} {p : ι → ℝ} {N : ι → ℕ}
    (hp : ∀ i, 0 ≤ p i) {v : ℝ}
    (hvar : HasSum (fun i => (N i : ℝ) * (N i - 1) * p i) v) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Summable fun i => p i * ∑ a ∈ Finset.range (N i), ∑ b ∈ Finset.range a, x ^ b := by
  refine Summable.of_nonneg_of_le (fun i => mul_nonneg (hp i) (sum_geom_sum_mem_Icc hx _).1)
    (fun i => ?_) (hvar.summable.div_const 2)
  have := mul_le_mul_of_nonneg_left (sum_geom_sum_mem_Icc hx (N i)).2 (hp i)
  linarith

/-- The case `N = id` of `GaltonWatson.summable_mul_sum_geom_sum_of_hasSum`. Here `p` is nonnegative
with a finite second factorial moment, and `s ∈ [0, 1]`. -/
theorem summable_mul_sum_geom_sum (hp : ∀ k, 0 ≤ p k) {v : ℝ}
    (hv : HasSum (fun k : ℕ ↦ (k : ℝ) * (k - 1) * p k) v) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Summable fun k ↦ p k * ∑ i ∈ range k, ∑ j ∈ range i, s ^ j :=
  summable_mul_sum_geom_sum_of_hasSum (N := id) hp hv hs

/-- **`1 - genFun p s` factors through `1 - s`**: the cofactor is `∑' k, p k * ∑_{i<k} sⁱ`. Here `p`
is nonnegative, sums to one and has a finite mean, and `s ∈ [0, 1]`. -/
theorem one_sub_genFun_eq (hp : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1) {m : ℝ}
    (hm : HasSum (fun k : ℕ ↦ (k : ℝ) * p k) m) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    1 - genFun p s = (1 - s) * ∑' k, p k * ∑ i ∈ range k, s ^ i := by
  have h := hp1.sub (summable_genFun hp hp1 hs).hasSum
  have e : (fun k ↦ p k - p k * s ^ k) = fun k ↦ (1 - s) * (p k * ∑ i ∈ range k, s ^ i) :=
    funext fun k ↦ by rw [mul_left_comm, mul_neg_geom_sum]; ring
  rw [e] at h
  exact h.unique ((summable_mul_geom_sum hp hm hs).hasSum.mul_left (1 - s))

/-- **The second-order remainder of `genFun p` at `1`** factors through `(1 - s) ^ 2`, the cofactor
being `∑' k, p k * ∑_{i<k} ∑_{j<i} sʲ`. Here `p` is nonnegative, sums to one and has a finite mean
and a finite second factorial moment, and `s ∈ [0, 1]`. -/
theorem genFun_sub_eq (hp : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1) {m v : ℝ}
    (hm : HasSum (fun k : ℕ ↦ (k : ℝ) * p k) m)
    (hv : HasSum (fun k : ℕ ↦ (k : ℝ) * (k - 1) * p k) v) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    genFun p s - 1 + m * (1 - s) =
      (1 - s) ^ 2 * ∑' k, p k * ∑ i ∈ range k, ∑ j ∈ range i, s ^ j := by
  have h := ((summable_genFun hp hp1 hs).hasSum.sub hp1).add (hm.mul_right (1 - s))
  have e : (fun k : ℕ ↦ p k * s ^ k - p k + k * p k * (1 - s)) =
      fun k ↦ (1 - s) ^ 2 * (p k * ∑ i ∈ range k, ∑ j ∈ range i, s ^ j) :=
    funext fun k ↦ by rw [mul_left_comm, ← pow_sub_one_add_mul_eq]; ring
  rw [e] at h
  exact h.unique ((summable_mul_sum_geom_sum hp hv hs).hasSum.mul_left ((1 - s) ^ 2))

theorem tendsto_tsum_mul_geom_sum (hp : ∀ k, 0 ≤ p k) {m : ℝ}
    (hm : HasSum (fun k : ℕ ↦ (k : ℝ) * p k) m) :
    Tendsto (fun s ↦ ∑' k, p k * ∑ i ∈ range k, s ^ i) (𝓝[<] 1) (𝓝 m) := by
  rw [← hm.tsum_eq]
  refine tendsto_tsum_of_dominated_convergence hm.summable (fun k ↦ ?_) ?_
  · have : Continuous fun s : ℝ ↦ p k * ∑ i ∈ range k, s ^ i := by fun_prop
    simpa [mul_comm] using this.continuousWithinAt.tendsto (x := 1) (s := Iio 1)
  · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with s hs k
    have hs' : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (hp k) (sum_nonneg fun _ _ ↦ pow_nonneg hs'.1 _)),
      mul_comm _ (p k)]
    exact mul_le_mul_of_nonneg_left (geom_sum_le_natCast hs' k) (hp k)

theorem tendsto_tsum_mul_sum_geom_sum (hp : ∀ k, 0 ≤ p k) {v : ℝ}
    (hv : HasSum (fun k : ℕ ↦ (k : ℝ) * (k - 1) * p k) v) :
    Tendsto (fun s ↦ ∑' k, p k * ∑ i ∈ range k, ∑ j ∈ range i, s ^ j) (𝓝[<] 1) (𝓝 (v / 2)) := by
  have hv' : HasSum (fun k ↦ p k * ∑ i ∈ range k, (i : ℝ)) (v / 2) := by
    have e : (fun k : ℕ ↦ (k : ℝ) * (k - 1) * p k / 2) =
        fun k ↦ p k * ∑ i ∈ range k, (i : ℝ) :=
      funext fun k ↦ by rw [← sum_range_natCast_mul_two]; ring
    simpa only [e] using hv.div_const 2
  rw [← hv'.tsum_eq]
  refine tendsto_tsum_of_dominated_convergence hv'.summable (fun k ↦ ?_) ?_
  · have : Continuous fun s : ℝ ↦ p k * ∑ i ∈ range k, ∑ j ∈ range i, s ^ j := by fun_prop
    simpa using this.continuousWithinAt.tendsto (x := 1) (s := Iio 1)
  · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with s hs k
    have hs' : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hp k) (sum_geom_sum_nonneg hs'.1 k))]
    exact mul_le_mul_of_nonneg_left (sum_geom_sum_le hs' k) (hp k)

/-- **The left slope at `1` is the mean**: `(1 - genFun p s) / (1 - s) → m` as `s → 1⁻`. Here `p` is
nonnegative, sums to one and has mean `m`. -/
theorem tendsto_one_sub_genFun_div (hp : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1) {m : ℝ}
    (hm : HasSum (fun k : ℕ ↦ (k : ℝ) * p k) m) :
    Tendsto (fun s ↦ (1 - genFun p s) / (1 - s)) (𝓝[<] 1) (𝓝 m) := by
  refine (tendsto_tsum_mul_geom_sum hp hm).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with s hs
  rw [one_sub_genFun_eq hp hp1 hm (Ioo_subset_Icc_self hs),
    mul_div_cancel_left₀ _ (sub_ne_zero.2 hs.2.ne')]

/-- The mean is the left derivative of the generating function at `1`. Here `p` is nonnegative, sums
to one and has a finite mean. -/
theorem hasDerivWithinAt_genFun_one (hp : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1) {m : ℝ}
    (hm : HasSum (fun k : ℕ ↦ (k : ℝ) * p k) m) : HasDerivWithinAt (genFun p) m (Iio 1) 1 := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp : (1 : ℝ) ∉ Set.Iio 1)]
  refine (tendsto_one_sub_genFun_div hp hp1 hm).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [slope_def_field, genFun_one hp1, ← neg_div_neg_eq]
  ring_nf

/-- **Second-order expansion at `1` from the left**: with finite mean `m` and finite second
factorial moment `v`, `(genFun p s - 1 + m (1 - s)) / (1 - s) ^ 2 → v / 2` as `s → 1⁻`. Here `p` is
nonnegative and sums to one. -/
theorem tendsto_genFun_sub_div_sq (hp : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1) {m v : ℝ}
    (hm : HasSum (fun k : ℕ ↦ (k : ℝ) * p k) m)
    (hv : HasSum (fun k : ℕ ↦ (k : ℝ) * (k - 1) * p k) v) :
    Tendsto (fun s ↦ (genFun p s - 1 + m * (1 - s)) / (1 - s) ^ 2) (𝓝[<] 1) (𝓝 (v / 2)) := by
  refine (tendsto_tsum_mul_sum_geom_sum hp hv).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with s hs
  rw [genFun_sub_eq hp hp1 hm hv (Ioo_subset_Icc_self hs),
    mul_div_cancel_left₀ _ (pow_ne_zero 2 (sub_ne_zero.2 hs.2.ne'))]

/-! ### Iterates from `0` and the extinction probability -/

theorem iterate_genFun_zero_mem_Icc (hp : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1) (n : ℕ) :
    (genFun p)^[n] 0 ∈ Icc (0 : ℝ) 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply']; exact genFun_mem_Icc hp hp1 ih

theorem monotone_iterate_genFun_zero (hp : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1) :
    Monotone fun n ↦ (genFun p)^[n] 0 := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  induction n with
  | zero => simpa using genFun_nonneg hp le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply' _ (n + 1)]
    rw [Function.iterate_succ_apply' _ n] at ih ⊢
    exact genFun_le_genFun hp hp1 (iterate_genFun_zero_mem_Icc hp hp1 n)
      (genFun_mem_Icc hp hp1 (iterate_genFun_zero_mem_Icc hp hp1 n)) ih

theorem iterate_genFun_zero_le (hp : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hfix : genFun p t = t) (n : ℕ) : (genFun p)^[n] 0 ≤ t := by
  induction n with
  | zero => exact ht.1
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← hfix]
    exact genFun_le_genFun hp hp1 (iterate_genFun_zero_mem_Icc hp hp1 n) ht ih

/-- The **extinction probability** of the Galton–Watson process with offspring law `p`: the supremum
(for a law, also the limit) of the probabilities `(genFun p)^[n] 0` that generation `n` is empty.
JUNK VALUE: `0` for a sequence `p`, not a law, at which these numbers are unbounded. -/
def extinctionProb (p : ℕ → ℝ) : ℝ := ⨆ n, (genFun p)^[n] 0

/-- The iterates `(genFun p)^[n] 0` converge to the extinction probability. Here `p` is nonnegative
and sums to one. -/
theorem tendsto_iterate_genFun_zero (hp : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1) :
    Tendsto (fun n ↦ (genFun p)^[n] 0) atTop (𝓝 (extinctionProb p)) :=
  tendsto_atTop_ciSup (monotone_iterate_genFun_zero hp hp1)
    ⟨1, by rintro _ ⟨n, rfl⟩; exact (iterate_genFun_zero_mem_Icc hp hp1 n).2⟩

theorem extinctionProb_mem_Icc (hp : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1) :
    extinctionProb p ∈ Icc (0 : ℝ) 1 :=
  isClosed_Icc.mem_of_tendsto (tendsto_iterate_genFun_zero hp hp1)
    (Eventually.of_forall (iterate_genFun_zero_mem_Icc hp hp1))

/-- The extinction probability is a fixed point of the generating function. Here `p` is nonnegative
and sums to one. -/
theorem genFun_extinctionProb (hp : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1) :
    genFun p (extinctionProb p) = extinctionProb p := by
  have h := tendsto_iterate_genFun_zero hp hp1
  have h1 : Tendsto (fun n ↦ genFun p ((genFun p)^[n] 0)) atTop
      (𝓝 (genFun p (extinctionProb p))) :=
    (continuousOn_genFun hp hp1 _ (extinctionProb_mem_Icc hp hp1)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨h, Eventually.of_forall (iterate_genFun_zero_mem_Icc hp hp1)⟩)
  have h2 : Tendsto (fun n ↦ genFun p ((genFun p)^[n] 0)) atTop (𝓝 (extinctionProb p)) := by
    simpa only [Function.comp_def, ← Function.iterate_succ_apply' (genFun p)] using
      h.comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique h1 h2

/-- **The extinction probability is the least fixed point** of the generating function in `[0, 1]`.
Here `p` is nonnegative and sums to one. -/
theorem isLeast_extinctionProb (hp : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1) :
    IsLeast {t ∈ Icc (0 : ℝ) 1 | genFun p t = t} (extinctionProb p) :=
  ⟨⟨extinctionProb_mem_Icc hp hp1, genFun_extinctionProb hp hp1⟩, fun _ ht ↦
    ciSup_le (iterate_genFun_zero_le hp hp1 ht.1 ht.2)⟩

theorem natCast_sub_geom_sum_pos {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) {k : ℕ} (hk : 2 ≤ k) :
    0 < (k : ℝ) - ∑ i ∈ range k, s ^ i := by
  rw [natCast_sub_geom_sum]
  refine mul_pos (sub_pos.2 hs.2) (lt_of_lt_of_le one_pos ?_)
  calc (1 : ℝ) = ∑ j ∈ range 1, s ^ j := by simp
    _ ≤ ∑ i ∈ range k, ∑ j ∈ range i, s ^ j :=
      single_le_sum (f := fun i ↦ ∑ j ∈ range i, s ^ j)
        (fun i _ ↦ sum_nonneg fun _ _ ↦ pow_nonneg hs.1 _) (mem_range.2 (by omega))

/-- **Extinction is certain at mean at most one**: for a law with `p 1 ≠ 1` and finite mean
`m ≤ 1`, the extinction probability is `1`. -/
theorem extinctionProb_eq_one (hp : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1) {m : ℝ}
    (hm : HasSum (fun k : ℕ ↦ (k : ℝ) * p k) m) (hm1 : m ≤ 1) (hp1' : p 1 ≠ 1) :
    extinctionProb p = 1 := by
  set q := extinctionProb p
  have hq := extinctionProb_mem_Icc hp hp1
  by_contra hne
  have hq' : q ∈ Ico (0 : ℝ) 1 := ⟨hq.1, lt_of_le_of_ne hq.2 hne⟩
  have hA : ∑' k, p k * ∑ i ∈ range k, q ^ i = 1 := by
    have h := one_sub_genFun_eq hp hp1 hm hq
    rw [genFun_extinctionProb hp hp1] at h
    have h0 : (1 - q) ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
    exact (mul_eq_left₀ h0).1 h.symm
  have hd := hm.sub (summable_mul_geom_sum hp hm hq).hasSum
  rw [hA] at hd
  have hnn : ∀ k : ℕ, 0 ≤ (k : ℝ) * p k - p k * ∑ i ∈ range k, q ^ i := fun k ↦ by
    rw [mul_comm (k : ℝ), ← mul_sub]
    exact mul_nonneg (hp k) (sub_nonneg.2 (geom_sum_le_natCast hq k))
  have hm' : m = 1 := le_antisymm hm1 (sub_nonneg.1 (hd.nonneg hnn))
  rw [hm', sub_self] at hd
  have hz := (hasSum_zero_iff_of_nonneg hnn).1 hd
  have hk : ∀ k : ℕ, k ≠ 1 → (k : ℝ) * p k = 0 := by
    intro k hk1
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · obtain rfl : k = 0 := by omega
      simp
    · have := congrFun hz k
      rw [mul_comm (k : ℝ), ← mul_sub] at this
      simp [(mul_eq_zero.1 this).resolve_right (natCast_sub_geom_sum_pos hq' hk2).ne']
  have := (hasSum_single 1 hk).unique hm
  simp only [Nat.cast_one, one_mul] at this
  exact hp1' (this.trans hm')

/-- Unless all mass sits at `0`, the generating function is `< 1` on `[0, 1)`. Here `p` is
nonnegative and sums to one. -/
theorem genFun_lt_one (hp : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1) (hp0 : p 0 ≠ 1) {s : ℝ}
    (hs : s ∈ Ico (0 : ℝ) 1) : genFun p s < 1 := by
  obtain ⟨k, hk0, hk⟩ : ∃ k, k ≠ 0 ∧ p k ≠ 0 := by
    by_contra h
    push Not at h
    exact hp0 ((hasSum_single 0 h).unique hp1)
  have h := hp1.sub (summable_genFun hp hp1 (Ico_subset_Icc_self hs)).hasSum
  have hnn : ∀ j, 0 ≤ p j - p j * s ^ j := fun j ↦ by
    rw [← mul_one_sub]
    exact mul_nonneg (hp j) (sub_nonneg.2 (pow_le_one₀ hs.1 hs.2.le))
  have hpos : 0 < p k - p k * s ^ k := by
    rw [← mul_one_sub]
    exact mul_pos ((hp k).lt_of_ne' hk) (sub_pos.2 (pow_lt_one₀ hs.1 hs.2 hk0))
  have := lt_of_lt_of_le hpos (le_hasSum h k fun j _ ↦ hnn j)
  rw [genFun]
  linarith

/-- The **survival probability** of generation `n` of the Galton–Watson process with offspring
law `p` started from one individual: `1 - (genFun p)^[n] 0`, the generating function of the
generation size being the `n`-th iterate of `genFun p`. -/
def survivalProb (p : ℕ → ℝ) (n : ℕ) : ℝ := 1 - (genFun p)^[n] 0

end GaltonWatson
