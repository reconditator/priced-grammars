/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.VaryingEnvironment
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.CharP.Defs
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import PricedGrammars.Classical.Analysis.DelayedSurvival

/-!
# Galton–Watson processes in a varying environment: the survival probabilities up to constants

For a Galton–Watson process in a varying environment (`VaryingGaltonWatson`: an individual of
generation `n` has `j` children with probability `p n j`) with offspring numbers at most `bd`, the
probability `s_n` that the line of one individual of generation `m` reaches generation `m + n` is
comparable to the inverse of
`B_n = 1/(m_m⋯m_{m+n−1}) + Σ_{k<n} f''_{m+k}(1)/(m_{m+k}²·m_m⋯m_{m+k−1})`, with constants
depending on `bd` only (Kersting). The inverse survival probability is squeezed exactly:
`1/μ_n + K_n/(2 bd) ≤ 1/s_n ≤ 1/μ_n + (bd/2)·K_n`, where `μ_n = m_m⋯m_{m+n−1}` and `K_n` is the
sum in `B_n`.

## Main definitions

* `VaryingGaltonWatson.survivalProb` — `s_n = 1 − (f_m ∘ ⋯ ∘ f_{m+n−1})(0)`.
* `VaryingGaltonWatson.secondFactorialMoment` — `f_n''(1) = Σ_j j(j−1)·p n j`.
* `VaryingGaltonWatson.kerstingSum` — `K_n = Σ_{k<n} f''_{m+k}(1)/(m_{m+k}²·m_m⋯m_{m+k−1})`.

## Main results

* `VaryingGaltonWatson.inv_prod_mean_add_div_le_inv_survivalProb` — for laws with offspring at
  most `bd`: `(m_m⋯m_{m+n−1})⁻¹ + K_n/(2 bd) ≤ s_n⁻¹`.
* `VaryingGaltonWatson.inv_survivalProb_le_inv_prod_mean_add` — for laws with offspring at most
  `bd`: `s_n⁻¹ ≤ (m_m⋯m_{m+n−1})⁻¹ + (bd/2)·K_n`.
* `VaryingGaltonWatson.survivalProb_bounds` — **Kersting's two-sided bound**, for laws with
  offspring at most `bd`: with `B_n = (m_m⋯m_{m+n−1})⁻¹ + K_n`,
  `B_n⁻¹/max(1, bd/2) ≤ s_n ≤ 2·max(1, bd)·B_n⁻¹`; no floor on the probability of no child, no
  finishing hypothesis.
* `VaryingGaltonWatson.inv_mul_add_le_inv_one_sub_genFun`,
  `VaryingGaltonWatson.inv_one_sub_genFun_le_inv_mul_add` — the one-generation steps, for laws with
  offspring at most `bd`:
  `(m y)⁻¹ + f''(1)/m²/(2 bd) ≤ (1 − f(1 − y))⁻¹ ≤ (m y)⁻¹ + (bd/2)·f''(1)/m²` for `y ≤ 1`.

## Modeling decisions

* **Values in `[0, ∞]`.** A generation of mean zero makes `μ_n = 0` and `s_n = 0`; both sides are
  then `∞` in the inverse forms, so no positivity of the means is assumed.
* **Exact constants.** The steps rest on the termwise bounds
  `(1 − y)^j ≥ 1 − j y + j(j−1)/(2 bd)·y²` (for `j ≤ bd`), `(1 − y)^j ≤ 1 − j y + j(j−1)/2·y²`
  and `1 − (1 − y)^j ≥ j y/bd`; the constants `1/(2 bd)` and `bd/2` are what they give.
* **Kersting's normalisation.** `f''(1)/m²` is the second factorial moment over the squared
  mean (Kersting's `2ν`); the sum `K_n` is written from generation `m`.

## Scope

* Only the two-sided bound is proved here: Kersting's exact asymptotic `s_n ~ 2/K_n` in the critical
  case and the exponential limit, in generating functions, of the conditioned generation size are
  proved in another module (`VaryingGaltonWatson.tendsto_survivalProb_mul_kerstingSum`,
  `VaryingGaltonWatson.tendsto_one_sub_iterate_exp_div_survivalProb`).
* Bounded offspring is assumed; Kersting's weaker uniformity condition on second moments is not
  covered.

## References

* G. Kersting, *A unifying approach to branching processes in a varying environment*,
  J. Appl. Probab. 57 (2020).
* A. Agresti, *Bounds on the extinction time distribution of a branching process*, Adv. Appl.
  Probab. 6 (1974).

## Tags

Galton–Watson process, varying environment, survival probability, second factorial moment
-/

@[expose] public section

noncomputable section

open Finset

open scoped ENNReal NNReal

namespace VaryingGaltonWatson

variable (p : ℕ → ℕ → ℝ≥0∞)

/-- **The survival probability** of the line of one individual of generation `m` up to generation
`m + n`: `1 − (f_m ∘ ⋯ ∘ f_{m+n−1})(0)`, `f_n` the generating function of `p n`. -/
def survivalProb (m n : ℕ) : ℝ≥0∞ := 1 - (generatingMap p)^[n] 0 m

/-- **The second factorial moment** `f_n''(1) = Σ_j j(j−1)·p n j` of the offspring of generation
`n`. -/
def secondFactorialMoment (n : ℕ) : ℝ≥0∞ := ∑' j : ℕ, (j.descFactorial 2 : ℝ≥0∞) * p n j

/-- **Kersting's sum** from generation `m` over `n` generations:
`Σ_{k<n} f''_{m+k}(1) / (m_{m+k}² · m_m⋯m_{m+k−1})`, the normalised second factorial moments divided
by the mean products. A term with a zero denominator is `⊤`, or `0` if its second factorial moment
is zero. -/
def kerstingSum (m n : ℕ) : ℝ≥0∞ :=
  ∑ k ∈ range n, secondFactorialMoment p (m + k) /
    (mean p (m + k) ^ 2 * ∏ i ∈ range k, mean p (m + i))

variable {p}

section Real

/-- `(j(j−1)) = j·(j−1)` in `ℝ`, at every `j`. -/
theorem descFactorial_two_cast (j : ℕ) : (j.descFactorial 2 : ℝ) = j * (j - 1) := by
  rcases j with _ | j
  · simp
  · simp [Nat.descFactorial]; ring

/-- `(1 − y)^j ≥ 1 − j y + j(j−1)/(2 bd)·y²` on `[0, 1]` for `j ≤ bd`. -/
theorem quadratic_div_le_one_sub_pow {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) {bd : ℕ} :
    ∀ j : ℕ, j ≤ bd → 1 - j * y + (j * (j - 1) / (2 * bd)) * y ^ 2 ≤ (1 - y) ^ j := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have hb : (0 : ℝ) < bd := by exact_mod_cast (Nat.succ_pos j).trans_le hj
    have hjb : (j : ℝ) + 1 ≤ bd := by exact_mod_cast hj
    have h := ih (Nat.le_of_succ_le hj)
    rw [pow_succ]
    have hC : 0 ≤ (j : ℝ) * (j - 1) / (2 * bd) := by
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · simp [h0]
      · have : (1 : ℝ) ≤ j := by exact_mod_cast h0
        positivity
    have hCy : (j : ℝ) * (j - 1) / (2 * bd) * y ≤ j * (1 - 1 / bd) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have hj0 : (0 : ℝ) ≤ j := j.cast_nonneg
      have e : (j : ℝ) * (1 - 1 / bd) * (2 * bd) = 2 * j * (bd - 1) := by field_simp
      rw [e]
      nlinarith [mul_le_mul_of_nonneg_left hy1 (mul_nonneg hj0 (by linarith : (0 : ℝ) ≤ bd - 1)),
        mul_nonneg hj0 hy0]
    calc 1 - ((j + 1 : ℕ) : ℝ) * y + (((j + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) - 1) / (2 * bd)) * y ^ 2
        ≤ (1 - j * y + (j * (j - 1) / (2 * bd)) * y ^ 2) * (1 - y) := by
          have e : ((j + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) - 1) / (2 * bd) =
              j * (j - 1) / (2 * bd) + j / bd := by push_cast; field_simp; ring
          rw [e]
          push_cast
          have e2 : (j : ℝ) / bd = j * (1 / bd) := by ring
          nlinarith [mul_le_mul_of_nonneg_right hCy (sq_nonneg y), sq_nonneg y]
      _ ≤ (1 - y) ^ j * (1 - y) := mul_le_mul_of_nonneg_right h (by linarith)

end Real

section Bounded

variable {bd : ℕ}

theorem secondFactorialMoment_eq_ofReal (hp : ∀ n, ∑' j, p n j = 1)
    (hbd : ∀ n j, bd < j → p n j = 0) (n : ℕ) :
    secondFactorialMoment p n =
      ENNReal.ofReal (∑ j ∈ range (bd + 1), (j.descFactorial 2 : ℝ) * (p n j).toReal) := by
  rw [secondFactorialMoment, tsum_eq_sum (s := range (bd + 1)) fun j hj => by
      rw [hbd n j (by simpa using hj), mul_zero],
    ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity]
  refine sum_congr rfl fun j _ => ?_
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_toReal (ne_top_of_tsum hp n j),
    ENNReal.ofReal_natCast]

theorem toReal_secondFactorialMoment (hp : ∀ n, ∑' j, p n j = 1)
    (hbd : ∀ n j, bd < j → p n j = 0) (n : ℕ) :
    (secondFactorialMoment p n).toReal =
      ∑ j ∈ range (bd + 1), (j.descFactorial 2 : ℝ) * (p n j).toReal := by
  rw [secondFactorialMoment_eq_ofReal hp hbd n,
    ENNReal.toReal_ofReal (sum_nonneg fun j _ => by positivity)]

theorem one_sub_toReal_genFun_eq (hp : ∀ n, ∑' j, p n j = 1) (hbd : ∀ n j, bd < j → p n j = 0)
    (n : ℕ) {y : ℝ} (hy1 : y ≤ 1) :
    1 - (genFun p n (ENNReal.ofReal (1 - y))).toReal =
      ∑ j ∈ range (bd + 1), (p n j).toReal * (1 - (1 - y) ^ j) := by
  rw [toReal_genFun_ofReal hp hbd n (by linarith)]
  simp_rw [mul_sub, mul_one]
  rw [sum_sub_distrib, sum_toReal_eq_one hp hbd n]

/-- With offspring at most `bd`, `1 − f_n(1 − y) ≤ m_n y` for `y ≤ 1`: the quadratic term of
`VaryingGaltonWatson.one_sub_toReal_genFun_le` is nonnegative, since `m_n + p_n(0) ≥ 1`. Here every
`p n` is a probability law, with generating function `f_n` and mean `m_n`. -/
theorem one_sub_toReal_genFun_le_mul (hp : ∀ n, ∑' j, p n j = 1)
    (hbd : ∀ n j, bd < j → p n j = 0) (n : ℕ) {y : ℝ} (hy1 : y ≤ 1) :
    1 - (genFun p n (ENNReal.ofReal (1 - y))).toReal ≤ (mean p n).toReal * y := by
  have h := one_sub_toReal_genFun_le hp hbd n hy1
  have hm : 1 ≤ (mean p n).toReal + (p n 0).toReal := by
    rw [toReal_mean hp hbd n, ← sum_toReal_eq_one hp hbd n, sum_range_succ', sum_range_succ']
    have : ∑ i ∈ range bd, (p n (i + 1)).toReal ≤
        ∑ i ∈ range bd, ((i + 1 : ℕ) : ℝ) * (p n (i + 1)).toReal :=
      sum_le_sum fun i _ => le_mul_of_one_le_left ENNReal.toReal_nonneg (by simp)
    simp only [Nat.cast_zero, zero_mul, add_zero]
    linarith
  nlinarith [sq_nonneg y]

/-- With offspring at most `bd`, `m_n y / bd ≤ 1 − f_n(1 − y)` for `y ∈ [0, 1]`. Here every `p n` is
a probability law, with generating function `f_n` and mean `m_n`. -/
theorem toReal_mean_mul_div_le (hp : ∀ n, ∑' j, p n j = 1) (hbd : ∀ n j, bd < j → p n j = 0)
    (n : ℕ) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (mean p n).toReal * y / bd ≤ 1 - (genFun p n (ENNReal.ofReal (1 - y))).toReal := by
  rw [one_sub_toReal_genFun_eq hp hbd n hy1, toReal_mean hp hbd n, sum_mul, sum_div]
  refine sum_le_sum fun j hj => ?_
  have hpj : 0 ≤ (p n j).toReal := ENNReal.toReal_nonneg
  have hjb : j ≤ bd := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · subst h0; simp
  · have hb : (0 : ℝ) < bd := by exact_mod_cast h0.trans_le hjb
    have h1 : (1 - y) ^ j ≤ 1 - y := pow_le_of_le_one (by linarith) (by linarith) h0.ne'
    have h2 : (j : ℝ) / bd ≤ 1 := (div_le_one hb).mpr (by exact_mod_cast hjb)
    rw [div_le_iff₀ hb]
    have : (j : ℝ) * y ≤ bd * y := mul_le_mul_of_nonneg_right (by exact_mod_cast hjb) hy0
    nlinarith [mul_le_mul_of_nonneg_left this hpj, mul_le_mul_of_nonneg_left
      (show y ≤ 1 - (1 - y) ^ j by linarith) (mul_nonneg hpj hb.le)]

/-- With offspring at most `bd`, `y² f_n''(1)/(2 bd) ≤ m_n y − (1 − f_n(1 − y))` on `[0, 1]`. Here
every `p n` is a probability law, with generating function `f_n` and mean `m_n`. -/
theorem sq_mul_div_le_mean_mul_sub (hp : ∀ n, ∑' j, p n j = 1)
    (hbd : ∀ n j, bd < j → p n j = 0) (n : ℕ) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    y ^ 2 * (secondFactorialMoment p n).toReal / (2 * bd) ≤
      (mean p n).toReal * y - (1 - (genFun p n (ENNReal.ofReal (1 - y))).toReal) := by
  rw [one_sub_toReal_genFun_eq hp hbd n hy1, toReal_mean hp hbd n,
    toReal_secondFactorialMoment hp hbd n, mul_sum, sum_div, sum_mul, ← sum_sub_distrib]
  refine sum_le_sum fun j hj => ?_
  have hpj : 0 ≤ (p n j).toReal := ENNReal.toReal_nonneg
  have hq := quadratic_div_le_one_sub_pow hy0 hy1 j (Nat.lt_succ_iff.mp (mem_range.mp hj))
  rw [descFactorial_two_cast]
  have e : y ^ 2 * ((j : ℝ) * (j - 1) * (p n j).toReal) / (2 * bd) =
      (p n j).toReal * ((j * (j - 1) / (2 * bd)) * y ^ 2) := by ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left hq hpj]

/-- With offspring at most `bd`, `m_n y − (1 − f_n(1 − y)) ≤ y² f_n''(1)/2` on `[0, 1]`. Here every
`p n` is a probability law, with generating function `f_n` and mean `m_n`. -/
theorem mean_mul_sub_le_sq_mul_div (hp : ∀ n, ∑' j, p n j = 1)
    (hbd : ∀ n j, bd < j → p n j = 0) (n : ℕ) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (mean p n).toReal * y - (1 - (genFun p n (ENNReal.ofReal (1 - y))).toReal) ≤
      y ^ 2 * (secondFactorialMoment p n).toReal / 2 := by
  rw [one_sub_toReal_genFun_eq hp hbd n hy1, toReal_mean hp hbd n,
    toReal_secondFactorialMoment hp hbd n, mul_sum, sum_div, sum_mul, ← sum_sub_distrib]
  refine sum_le_sum fun j _ => ?_
  have hpj : 0 ≤ (p n j).toReal := ENNReal.toReal_nonneg
  have hq := DelayedSurvival.one_sub_pow_le hy0 hy1 j
  rw [descFactorial_two_cast]
  nlinarith [mul_le_mul_of_nonneg_left hq hpj]

/-! ### The generation step in `[0, ∞]` -/

theorem iterate_generatingMap_le_one (hp : ∀ n, ∑' j, p n j = 1) (n : ℕ) :
    (generatingMap p)^[n] 0 ≤ 1 := by
  induction n with
  | zero => exact zero_le_one
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact fun m => ((generatingMap p).monotone ih m).trans (by
      simp [generatingMap_apply, genFun_one hp])

theorem survivalProb_zero (m : ℕ) : survivalProb p m 0 = 1 := by simp [survivalProb]

theorem survivalProb_le_one (m n : ℕ) : survivalProb p m n ≤ 1 := tsub_le_self

/-- `P(survive n + 1 generations from m) = 1 − f_m(1 − P(survive n generations from m + 1))`. Here
every `p n` is a probability law, with generating function `f_n`. -/
theorem survivalProb_succ (hp : ∀ n, ∑' j, p n j = 1) (m n : ℕ) :
    survivalProb p m (n + 1) = 1 - genFun p m (1 - survivalProb p (m + 1) n) := by
  rw [survivalProb, survivalProb, Function.iterate_succ_apply', generatingMap_apply,
    ENNReal.sub_sub_cancel ENNReal.one_ne_top (iterate_generatingMap_le_one hp n (m + 1))]

/-- A generation of mean zero has no child: its generating function is one. Here every `p n` is a
probability law. -/
theorem genFun_eq_one_of_mean_eq_zero (hp : ∀ n, ∑' j, p n j = 1) {n : ℕ} (hm : mean p n = 0)
    (s : ℝ≥0∞) : genFun p n s = 1 := by
  have hj : ∀ j, j ≠ 0 → p n j = 0 := fun j hj => by
    have := ENNReal.tsum_eq_zero.mp hm j
    simpa [hj] using this
  rw [genFun, tsum_eq_single 0 fun j h => by rw [hj j h, zero_mul], pow_zero, mul_one,
    ← hp n, tsum_eq_single 0 fun j h => hj j h]

theorem secondFactorialMoment_ne_top (hp : ∀ n, ∑' j, p n j = 1)
    (hbd : ∀ n j, bd < j → p n j = 0) (n : ℕ) : secondFactorialMoment p n ≠ ⊤ := by
  rw [secondFactorialMoment_eq_ofReal hp hbd n]; exact ENNReal.ofReal_ne_top

/-- **The lower step of Kersting's bound**: with offspring at most `bd`, for `y ≤ 1`,
`(m_n y)⁻¹ + f_n''(1)/m_n²/(2 bd) ≤ (1 − f_n(1 − y))⁻¹`. Here every `p n` is a probability law, with
generating function `f_n` and mean `m_n`. -/
theorem inv_mul_add_le_inv_one_sub_genFun (hp : ∀ n, ∑' j, p n j = 1)
    (hbd : ∀ n j, bd < j → p n j = 0) (n : ℕ) {y : ℝ≥0∞} (hy : y ≤ 1) :
    (mean p n * y)⁻¹ + secondFactorialMoment p n / mean p n ^ 2 / (2 * bd) ≤
      (1 - genFun p n (1 - y))⁻¹ := by
  by_cases hm : mean p n = 0
  · rw [genFun_eq_one_of_mean_eq_zero hp hm, tsub_self, ENNReal.inv_zero]; exact le_top
  by_cases hy0 : y = 0
  · rw [hy0, tsub_zero, genFun_one hp, tsub_self, ENNReal.inv_zero]; exact le_top
  have hyt : y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hy
  set yr := y.toReal with hyr
  have hyr0 : 0 < yr := ENNReal.toReal_pos hy0 hyt
  have hyr1 : yr ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hy
  set mr := (mean p n).toReal with hmr
  have hmr0 : 0 < mr := ENNReal.toReal_pos hm (mean_ne_top hp hbd n)
  set f2 := (secondFactorialMoment p n).toReal with hf2
  have hf20 : 0 ≤ f2 := ENNReal.toReal_nonneg
  have hb : (0 : ℝ) < bd := hmr0.trans_le (toReal_mean_le hp hbd n)
  set w := 1 - (genFun p n (ENNReal.ofReal (1 - yr))).toReal with hw
  have hwl := toReal_mean_mul_div_le hp hbd n hyr0.le hyr1
  have hwu := one_sub_toReal_genFun_le_mul hp hbd n hyr1
  have hA := sq_mul_div_le_mean_mul_sub hp hbd n hyr0.le hyr1
  rw [← hw, ← hmr] at hwl hwu hA
  rw [← hf2] at hA
  have hw0 : 0 < w := lt_of_lt_of_le (by positivity) hwl
  -- the real inequality
  have hreal : 1 / (mr * yr) + f2 / mr ^ 2 / (2 * bd) ≤ 1 / w := by
    have e1 : 1 / w - 1 / (mr * yr) = (mr * yr - w) / (w * (mr * yr)) := by
      field_simp
    have h1 : (mr * yr - w) / ((mr * yr) * (mr * yr)) ≤ (mr * yr - w) / (w * (mr * yr)) :=
      div_le_div_of_nonneg_left (by linarith) (by positivity)
        (mul_le_mul_of_nonneg_right hwu (by positivity))
    have h2 : f2 / mr ^ 2 / (2 * bd) ≤ (mr * yr - w) / ((mr * yr) * (mr * yr)) := by
      have e2 : f2 / mr ^ 2 / (2 * bd) = yr ^ 2 * f2 / (2 * bd) / ((mr * yr) * (mr * yr)) := by
        field_simp
      rw [e2]
      exact div_le_div_of_nonneg_right hA (by positivity)
    linarith
  -- back to `[0, ∞]`
  have hY : y = ENNReal.ofReal yr := (ENNReal.ofReal_toReal hyt).symm
  have hG : genFun p n (1 - y) = ENNReal.ofReal (1 - w) := by
    rw [hY, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hyr0.le, hw, sub_sub_cancel,
      ENNReal.ofReal_toReal]
    rw [genFun_ofReal hp hbd n (by linarith)]
    exact ENNReal.ofReal_ne_top
  have hW : 1 - genFun p n (1 - y) = ENNReal.ofReal w := by
    rw [hG, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by
      rw [hw, sub_sub_cancel]; exact ENNReal.toReal_nonneg), sub_sub_cancel]
  have hM : mean p n = ENNReal.ofReal mr := (ENNReal.ofReal_toReal (mean_ne_top hp hbd n)).symm
  have hF : secondFactorialMoment p n = ENNReal.ofReal f2 :=
    (ENNReal.ofReal_toReal (secondFactorialMoment_ne_top hp hbd n)).symm
  have hB : (2 * (bd : ℝ≥0∞)) = ENNReal.ofReal (2 * bd) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
  rw [hW, hM, hF, hY, hB, ← ENNReal.ofReal_mul hmr0.le, ← ENNReal.ofReal_pow hmr0.le,
    ← ENNReal.ofReal_div_of_pos (by positivity), ← ENNReal.ofReal_div_of_pos (by positivity),
    ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_inv_of_pos hw0,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  simpa only [one_div] using hreal

/-- **The upper step of Kersting's bound**: with offspring at most `bd`, for `y ≤ 1`,
`(1 − f_n(1 − y))⁻¹ ≤ (m_n y)⁻¹ + bd/2 · f_n''(1)/m_n²`. Here every `p n` is a probability law, with
generating function `f_n` and mean `m_n`. -/
theorem inv_one_sub_genFun_le_inv_mul_add (hp : ∀ n, ∑' j, p n j = 1)
    (hbd : ∀ n j, bd < j → p n j = 0) (n : ℕ) {y : ℝ≥0∞} (hy : y ≤ 1) :
    (1 - genFun p n (1 - y))⁻¹ ≤
      (mean p n * y)⁻¹ + bd / 2 * (secondFactorialMoment p n / mean p n ^ 2) := by
  by_cases hm : mean p n = 0
  · rw [hm, zero_mul, ENNReal.inv_zero, top_add]; exact le_top
  by_cases hy0 : y = 0
  · rw [hy0, mul_zero, ENNReal.inv_zero, top_add]; exact le_top
  have hyt : y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hy
  set yr := y.toReal with hyr
  have hyr0 : 0 < yr := ENNReal.toReal_pos hy0 hyt
  have hyr1 : yr ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hy
  set mr := (mean p n).toReal with hmr
  have hmr0 : 0 < mr := ENNReal.toReal_pos hm (mean_ne_top hp hbd n)
  set f2 := (secondFactorialMoment p n).toReal with hf2
  have hf20 : 0 ≤ f2 := ENNReal.toReal_nonneg
  have hb : (0 : ℝ) < bd := hmr0.trans_le (toReal_mean_le hp hbd n)
  set w := 1 - (genFun p n (ENNReal.ofReal (1 - yr))).toReal with hw
  have hwl := toReal_mean_mul_div_le hp hbd n hyr0.le hyr1
  have hA := mean_mul_sub_le_sq_mul_div hp hbd n hyr0.le hyr1
  rw [← hw, ← hmr] at hwl hA
  rw [← hf2] at hA
  have hw0 : 0 < w := lt_of_lt_of_le (by positivity) hwl
  have hreal : 1 / w ≤ 1 / (mr * yr) + bd / 2 * (f2 / mr ^ 2) := by
    have e1 : 1 / w - 1 / (mr * yr) = (mr * yr - w) / (w * (mr * yr)) := by
      field_simp
    have h1 : (mr * yr - w) / (w * (mr * yr)) ≤ yr ^ 2 * f2 / 2 / (w * (mr * yr)) :=
      div_le_div_of_nonneg_right hA (by positivity)
    have h2 : yr ^ 2 * f2 / 2 / (w * (mr * yr)) ≤
        yr ^ 2 * f2 / 2 / ((mr * yr / bd) * (mr * yr)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_right hwl (by positivity))
    have e2 : yr ^ 2 * f2 / 2 / ((mr * yr / bd) * (mr * yr)) = bd / 2 * (f2 / mr ^ 2) := by
      field_simp
    linarith
  have hY : y = ENNReal.ofReal yr := (ENNReal.ofReal_toReal hyt).symm
  have hG : genFun p n (1 - y) = ENNReal.ofReal (1 - w) := by
    rw [hY, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hyr0.le, hw, sub_sub_cancel,
      ENNReal.ofReal_toReal]
    rw [genFun_ofReal hp hbd n (by linarith)]
    exact ENNReal.ofReal_ne_top
  have hW : 1 - genFun p n (1 - y) = ENNReal.ofReal w := by
    rw [hG, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by
      rw [hw, sub_sub_cancel]; exact ENNReal.toReal_nonneg), sub_sub_cancel]
  have hM : mean p n = ENNReal.ofReal mr := (ENNReal.ofReal_toReal (mean_ne_top hp hbd n)).symm
  have hF : secondFactorialMoment p n = ENNReal.ofReal f2 :=
    (ENNReal.ofReal_toReal (secondFactorialMoment_ne_top hp hbd n)).symm
  have hB : ((bd : ℝ≥0∞) / 2) = ENNReal.ofReal (bd / 2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
  rw [hW, hM, hF, hY, hB, ← ENNReal.ofReal_mul hmr0.le, ← ENNReal.ofReal_pow hmr0.le,
    ← ENNReal.ofReal_div_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_inv_of_pos (mul_pos hmr0 hyr0), ← ENNReal.ofReal_inv_of_pos hw0,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  simpa only [one_div] using hreal

/-! ### Telescoping along the generations -/

theorem prod_range_succ_mean (m n : ℕ) :
    ∏ i ∈ range (n + 1), mean p (m + i) = mean p m * ∏ i ∈ range n, mean p (m + 1 + i) := by
  rw [prod_range_succ', mul_comm, add_zero]
  exact congrArg _ (prod_congr rfl fun i _ => by rw [show m + (i + 1) = m + 1 + i by omega])

theorem inv_prod_range_succ_mean (hp : ∀ n, ∑' j, p n j = 1)
    (hbd : ∀ n j, bd < j → p n j = 0) (m n : ℕ) :
    (∏ i ∈ range (n + 1), mean p (m + i))⁻¹ =
      (mean p m)⁻¹ * (∏ i ∈ range n, mean p (m + 1 + i))⁻¹ := by
  rw [prod_range_succ_mean, ENNReal.mul_inv
    (Or.inr (ENNReal.prod_ne_top fun i _ => mean_ne_top hp hbd _))
    (Or.inl (mean_ne_top hp hbd m))]

/-- Kersting's sum over `n + 1` generations from `m`, split at the first generation. Here every
`p n` is a probability law with offspring at most `bd`. -/
theorem kerstingSum_succ (hp : ∀ n, ∑' j, p n j = 1) (hbd : ∀ n j, bd < j → p n j = 0)
    (m n : ℕ) :
    kerstingSum p m (n + 1) = secondFactorialMoment p m / mean p m ^ 2 +
      (mean p m)⁻¹ * kerstingSum p (m + 1) n := by
  rw [kerstingSum, sum_range_succ', kerstingSum, mul_sum, add_comm]
  simp only [add_zero, prod_range_zero, mul_one]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [prod_range_succ_mean, show m + (k + 1) = m + 1 + k by omega]
  have ha : mean p (m + 1 + k) ^ 2 * ∏ i ∈ range k, mean p (m + 1 + i) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top (mean_ne_top hp hbd _))
      (ENNReal.prod_ne_top fun i _ => mean_ne_top hp hbd _)
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_left_comm (mean p (m + 1 + k) ^ 2) (mean p m),
    ENNReal.mul_inv (Or.inr ha) (Or.inl (mean_ne_top hp hbd m))]
  ring

/-- **Kersting's lower bound, exact form**: for laws with offspring at most `bd`,
`(m_m⋯m_{m+n−1})⁻¹ + K/(2 bd) ≤ P(survive n generations from m)⁻¹`, `K` Kersting's sum and `m_n` the
mean of `p n`. -/
theorem inv_prod_mean_add_div_le_inv_survivalProb (hp : ∀ n, ∑' j, p n j = 1)
    (hbd : ∀ n j, bd < j → p n j = 0) (m n : ℕ) :
    (∏ i ∈ range n, mean p (m + i))⁻¹ + kerstingSum p m n / (2 * bd) ≤
      (survivalProb p m n)⁻¹ := by
  induction n generalizing m with
  | zero => simp [kerstingSum, survivalProb_zero]
  | succ n ih =>
    have hs := survivalProb_le_one (p := p) (m + 1) n
    have hstep := inv_mul_add_le_inv_one_sub_genFun hp hbd m hs
    rw [survivalProb_succ hp]
    refine le_trans ?_ hstep
    rw [ENNReal.mul_inv (Or.inr (ne_top_of_le_ne_top ENNReal.one_ne_top hs))
      (Or.inl (mean_ne_top hp hbd m)), inv_prod_range_succ_mean hp hbd, kerstingSum_succ hp hbd]
    calc (mean p m)⁻¹ * (∏ i ∈ range n, mean p (m + 1 + i))⁻¹ +
          (secondFactorialMoment p m / mean p m ^ 2 + (mean p m)⁻¹ * kerstingSum p (m + 1) n) /
            (2 * bd)
        = (mean p m)⁻¹ * ((∏ i ∈ range n, mean p (m + 1 + i))⁻¹ +
            kerstingSum p (m + 1) n / (2 * bd)) +
          secondFactorialMoment p m / mean p m ^ 2 / (2 * bd) := by
          simp only [div_eq_mul_inv]; ring
      _ ≤ (mean p m)⁻¹ * (survivalProb p (m + 1) n)⁻¹ +
          secondFactorialMoment p m / mean p m ^ 2 / (2 * bd) := by
          gcongr; exact ih (m + 1)

/-- **Kersting's upper bound, exact form**: for laws with offspring at most `bd`,
`P(survive n generations from m)⁻¹ ≤ (m_m⋯m_{m+n−1})⁻¹ + bd/2 · K`, `K` Kersting's sum and `m_n` the
mean of `p n`. -/
theorem inv_survivalProb_le_inv_prod_mean_add (hp : ∀ n, ∑' j, p n j = 1)
    (hbd : ∀ n j, bd < j → p n j = 0) (m n : ℕ) :
    (survivalProb p m n)⁻¹ ≤
      (∏ i ∈ range n, mean p (m + i))⁻¹ + bd / 2 * kerstingSum p m n := by
  induction n generalizing m with
  | zero => simp [kerstingSum, survivalProb_zero]
  | succ n ih =>
    have hs := survivalProb_le_one (p := p) (m + 1) n
    have hstep := inv_one_sub_genFun_le_inv_mul_add hp hbd m hs
    rw [survivalProb_succ hp]
    refine le_trans hstep ?_
    rw [ENNReal.mul_inv (Or.inr (ne_top_of_le_ne_top ENNReal.one_ne_top hs))
      (Or.inl (mean_ne_top hp hbd m)), inv_prod_range_succ_mean hp hbd, kerstingSum_succ hp hbd]
    calc (mean p m)⁻¹ * (survivalProb p (m + 1) n)⁻¹ +
          bd / 2 * (secondFactorialMoment p m / mean p m ^ 2)
        ≤ (mean p m)⁻¹ * ((∏ i ∈ range n, mean p (m + 1 + i))⁻¹ +
            bd / 2 * kerstingSum p (m + 1) n) +
          bd / 2 * (secondFactorialMoment p m / mean p m ^ 2) := by
          gcongr; exact ih (m + 1)
      _ = _ := by simp only [div_eq_mul_inv]; ring

/-- **Kersting's two-sided bound** (Kersting 2020, the bound behind Lemma 6): for laws with
offspring at most `bd`, with `B = (m_m⋯m_{m+n−1})⁻¹ + K` (`K` Kersting's sum, `m_n` the mean of
`p n`), the probability that the line of an individual of generation `m` reaches generation `m + n`
lies between `B⁻¹/max(1, bd/2)` and `2·max(1, bd)·B⁻¹`. The constants depend on `bd` only. -/
theorem survivalProb_bounds (hp : ∀ n, ∑' j, p n j = 1) (hbd : ∀ n j, bd < j → p n j = 0)
    (m n : ℕ) :
    (max 1 ((bd : ℝ≥0∞) / 2))⁻¹ *
        ((∏ i ∈ range n, mean p (m + i))⁻¹ + kerstingSum p m n)⁻¹ ≤ survivalProb p m n ∧
      survivalProb p m n ≤
        2 * max 1 (bd : ℝ≥0∞) * ((∏ i ∈ range n, mean p (m + i))⁻¹ + kerstingSum p m n)⁻¹ := by
  set a := (∏ i ∈ range n, mean p (m + i))⁻¹
  set K := kerstingSum p m n
  constructor
  · set c := max 1 ((bd : ℝ≥0∞) / 2)
    have hc1 : 1 ≤ c := le_max_left _ _
    have hle : (survivalProb p m n)⁻¹ ≤ c * (a + K) := by
      refine (inv_survivalProb_le_inv_prod_mean_add hp hbd m n).trans ?_
      rw [mul_add]
      exact add_le_add (le_mul_of_one_le_left zero_le hc1)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) zero_le)
    have hct : c ≠ ⊤ := (max_lt ENNReal.one_lt_top
      (ENNReal.div_lt_top (ENNReal.natCast_ne_top bd) two_ne_zero)).ne
    have := ENNReal.inv_le_inv.mpr hle
    rwa [inv_inv, ENNReal.mul_inv (Or.inl (zero_lt_one.trans_le hc1).ne') (Or.inl hct)] at this
  · set c := 2 * max 1 (bd : ℝ≥0∞)
    have hc1 : 1 ≤ c := le_mul_of_one_le_of_le (by norm_num) (le_max_left _ _)
    have hct : c ≠ ⊤ := ENNReal.mul_ne_top (by simp) (by simp)
    have hge : (a + K) / c ≤ (survivalProb p m n)⁻¹ := by
      refine le_trans ?_ (inv_prod_mean_add_div_le_inv_survivalProb hp hbd m n)
      rw [ENNReal.add_div]
      refine add_le_add (ENNReal.div_le_of_le_mul (le_mul_of_one_le_right zero_le hc1))
        (ENNReal.div_le_div_left ?_ _)
      exact mul_le_mul' le_rfl (le_max_right _ _)
    have := ENNReal.inv_le_inv.mpr hge
    rwa [inv_inv, div_eq_mul_inv, ENNReal.mul_inv (Or.inr (ENNReal.inv_ne_top.mpr
      (zero_lt_one.trans_le hc1).ne')) (Or.inr (ENNReal.inv_ne_zero.mpr hct)), inv_inv,
      mul_comm] at this

end Bounded

end VaryingGaltonWatson
