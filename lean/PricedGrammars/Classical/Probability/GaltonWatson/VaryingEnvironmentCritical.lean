/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import PricedGrammars.Classical.Probability.GaltonWatson.VaryingEnvironmentSurvival
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Galton–Watson processes in a varying environment: the critical case

For a Galton–Watson process in a varying environment (`VaryingGaltonWatson`: an individual of
generation `n` has `j` children with probability `p n j`) with offspring numbers at most `bd`, read
from generation `m`, let `μ_n = m_m⋯m_{m+n−1}` be the mean products, `s_n` the survival probability
over `n` generations (`VaryingGaltonWatson.survivalProb`) and
`K_n = Σ_{k<n} f''_{m+k}(1)/(m_{m+k}²·μ_k)` Kersting's sum (`VaryingGaltonWatson.kerstingSum`). In
the critical case `μ_n K_n → ∞`, for a process that dies out, `s_n ~ 2/K_n`, and at `a_n = μ_n
K_n/2` the generating functions of the generation sizes have the limit that belongs to the
exponential law of mean one.

## Main results

Throughout the limit statements: laws with offspring at most `bd`, `μ_n K_n → ∞`, `s_n → 0`.

* `VaryingGaltonWatson.tendsto_survivalProb_mul_kerstingSum` — **the survival asymptotics**:
  `s_n K_n → 2`.
* `VaryingGaltonWatson.tendsto_one_sub_iterate_exp_div_survivalProb` — **the exponential limit in
  generating functions**: `(1 − (f_m ∘ ⋯ ∘ f_{m+n−1})(exp (−t/a_n)))/s_n → t/(1 + t)` for `t > 0`.
* `VaryingGaltonWatson.tendsto_one_sub_iterate_mul_kerstingSum` — the common form: for `t_n ∈
  (0, 1]` with `(μ_n t_n K_n)⁻¹ → r`, `(1 − (f_m ∘ ⋯ ∘ f_{m+n−1})(1 − t_n))·K_n → (r + 1/2)⁻¹`.
* `VaryingGaltonWatson.abs_inv_one_sub_iterate_sub_le` — the explicit error behind them, for laws
  with offspring at most `bd` and no vanishing mean from generation `m`: if `1/μ_k ≤ δ K_n` for
  `k ≤ n`, then the inverse of `1 − (f_m ∘ ⋯ ∘ f_{m+n−1})(1 − t)` is `(μ_n t)⁻¹ + K_n/2` up to
  `bd² (e + δ bd (1 + 2/e)) K_n`, for every `t ∈ (0, 1]` and `e > 0`.
* `VaryingGaltonWatson.abs_inv_one_sub_genFun_sub_le` — one generation, for laws with offspring at
  most `bd`, `m_n ≠ 0` and `y ∈ (0, 1]`: `(1 − f_n(1 − y))⁻¹` is `(m_n y)⁻¹ + f_n''(1)/m_n²/2` up to
  `bd² y f_n''(1)/m_n²`.
* `VaryingGaltonWatson.tendsto_prod_mean_mul_kerstingSum_iff` — for laws with offspring at most
  `bd`, `μ_n K_n → ∞` iff no mean vanishes and `1/μ_n = o(K_n)`;
  `VaryingGaltonWatson.tendsto_survivalProb_zero_iff` — in the critical case the process dies out
  iff `K_n → ∞`.

## Modeling decisions

* **The critical case** is stated as `μ_n K_n → ∞` in `[0, ∞]`. This excludes a vanishing mean by
  itself, where `1/μ_n = ∞` would make the quotient `(1/μ_n)/K_n` meaningless.
* **Dying out** is `s_n → 0`, for the line of one individual of generation `m`.
* **No random process is constructed**: the limit law appears through the generating functions; the
  value `t/(1 + t)` is one minus the Laplace transform `1/(1 + t)` of the exponential law of mean
  one.
* The error of a generation is weighted by the survival probability from the next one, which is not
  monotone in the generation; the sum is cut at the first generation from which the survival
  probability is at least `e`.

## Scope

* Bounded offspring is assumed; Kersting's weaker uniformity condition on second moments is not
  covered.
* No rate of convergence is stated beyond the explicit error above.

## References

* G. Kersting, *A unifying approach to branching processes in a varying environment*,
  J. Appl. Probab. 57 (2020).

## Tags

Galton–Watson process, varying environment, critical case, survival probability, exponential limit
-/

@[expose] public section

noncomputable section

open Finset Filter Topology

open scoped ENNReal NNReal

namespace VaryingGaltonWatson

variable {p : ℕ → ℕ → ℝ≥0∞}

section Real

/-- `(1 − y)^j ≥ 1 − j y + j(j−1)/2·y² − j(j−1)(j−2)/6·y³` on `[0, 1]`. -/
theorem cubic_le_one_sub_pow {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (j : ℕ) :
    1 - j * y + (j * (j - 1) / 2) * y ^ 2 - (j * (j - 1) * (j - 2) / 6) * y ^ 3 ≤
      (1 - y) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ (1 - y)]
    have hC : 0 ≤ (j : ℝ) * (j - 1) * (j - 2) := by
      rcases Nat.lt_or_ge j 2 with h | h
      · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
        all_goals simp
      · have : (2 : ℝ) ≤ j := by exact_mod_cast h
        have h1 : (0 : ℝ) ≤ j - 1 := by linarith
        have h2 : (0 : ℝ) ≤ j - 2 := by linarith
        positivity
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by linarith : (0 : ℝ) ≤ 1 - y))
    push_cast
    nlinarith [mul_nonneg hC (pow_nonneg hy0 4)]

/-- **The generation step to second order, in real numbers**: if
`f y²/2 − b f y³/6 ≤ m y − w ≤ f y²/2` and `w ≤ m y ≤ b w`, with `0 < m`, `0 < y`, `0 ≤ f ≤ b m` and
`b ≥ 1`, then `1/w` is `1/(m y) + (f/m²)/2` up to `b² y (f/m²)`. -/
theorem abs_inv_sub_inv_sub_half_le {m w y f b : ℝ} (hm : 0 < m) (hy0 : 0 < y)
    (hb : 1 ≤ b) (hf0 : 0 ≤ f) (hf : f ≤ b * m) (hw : m * y / b ≤ w) (hw' : w ≤ m * y)
    (hl : f / 2 * y ^ 2 - b * f / 6 * y ^ 3 ≤ m * y - w) (hu : m * y - w ≤ f / 2 * y ^ 2) :
    |w⁻¹ - (m * y)⁻¹ - f / m ^ 2 / 2| ≤ b ^ 2 * (y * (f / m ^ 2)) := by
  have hb0 : 0 < b := by linarith
  have hmy : 0 < m * y := by positivity
  have hw0 : 0 < w := lt_of_lt_of_le (by positivity) hw
  set D := m * y - w with hD
  have hD0 : 0 ≤ D := by linarith
  have e1 : w⁻¹ - (m * y)⁻¹ = D / (m * y) ^ 2 + D ^ 2 / (w * (m * y) ^ 2) := by
    have : m * y = D + w := by rw [hD]; ring
    rw [this] at hmy ⊢
    field_simp
    ring
  have h1 : D / (m * y) ^ 2 ≤ f / m ^ 2 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    calc D ≤ f / 2 * y ^ 2 := hu
      _ = f / m ^ 2 / 2 * (m * y) ^ 2 := by field_simp
  have h2 : f / m ^ 2 / 2 - b * (y * (f / m ^ 2)) / 6 ≤ D / (m * y) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    calc (f / m ^ 2 / 2 - b * (y * (f / m ^ 2)) / 6) * (m * y) ^ 2
        = f / 2 * y ^ 2 - b * f / 6 * y ^ 3 := by field_simp
      _ ≤ D := hl
  have h3 : D ^ 2 / (w * (m * y) ^ 2) ≤ b ^ 2 * (y * (f / m ^ 2)) / 4 := by
    have hs : D ^ 2 ≤ (f / 2 * y ^ 2) * (b * m / 2 * y ^ 2) := by
      rw [sq]
      exact mul_le_mul hu (hu.trans (by gcongr)) hD0 (by positivity)
    rw [div_le_iff₀ (by positivity)]
    calc D ^ 2 ≤ (f / 2 * y ^ 2) * (b * m / 2 * y ^ 2) := hs
      _ = b ^ 2 * (y * (f / m ^ 2)) / 4 * (m * y / b * (m * y) ^ 2) := by field_simp; ring
      _ ≤ _ := by gcongr
  have h4 : 0 ≤ D ^ 2 / (w * (m * y) ^ 2) := by positivity
  have hX : 0 ≤ y * (f / m ^ 2) := by positivity
  have h5 : b * (y * (f / m ^ 2)) ≤ b ^ 2 * (y * (f / m ^ 2)) := by
    apply mul_le_mul_of_nonneg_right _ hX; nlinarith
  have h6 : 0 ≤ b ^ 2 * (y * (f / m ^ 2)) := by positivity
  rw [e1, abs_le]
  constructor <;> linarith

/-- **The inverse survival probabilities summed along the generations.** Let `y_0, …, y_n ∈ (0, 1]`
satisfy `|1/y_k − 1/(m_k y_{k+1}) − κ_k/2| ≤ C y_{k+1} κ_k` and
`1/(m_k y_{k+1}) + κ_k/(2b) ≤ 1/y_k`, with `κ_k m_k ≤ b`, and write `M_k = m_0⋯m_{k−1}`,
`S_n = Σ_{k<n} κ_k/M_k`. If every `1/M_k`, `k ≤ n`, is at most `δ S_n`, then `1/y_0` is
`1/(M_n y_n) + S_n/2` up to `C (e + δ b (1 + 2/e)) S_n`, for every `e > 0`. Here `m_k > 0`,
`κ_k ≥ 0`, `b > 0` and `C ≥ 0`. -/
theorem abs_inv_sub_inv_prod_sub_half_sum_le {m κ y : ℕ → ℝ} {b C e δ : ℝ} (hm : ∀ k, 0 < m k)
    (hκ : ∀ k, 0 ≤ κ k) (hκb : ∀ k, κ k * m k ≤ b) (hb : 0 < b) (hC : 0 ≤ C) (he : 0 < e) {n : ℕ}
    (hy0 : ∀ k ≤ n, 0 < y k) (hy1 : ∀ k ≤ n, y k ≤ 1)
    (hstep : ∀ k < n, |(y k)⁻¹ - (m k * y (k + 1))⁻¹ - κ k / 2| ≤ C * (y (k + 1) * κ k))
    (hlow : ∀ k < n, (m k * y (k + 1))⁻¹ + κ k / (2 * b) ≤ (y k)⁻¹)
    (hδ : ∀ k ≤ n, (∏ i ∈ range k, m i)⁻¹ ≤ δ * ∑ k ∈ range n, κ k / ∏ i ∈ range k, m i) :
    |(y 0)⁻¹ - ((∏ i ∈ range n, m i) * y n)⁻¹ - (∑ k ∈ range n, κ k / ∏ i ∈ range k, m i) / 2| ≤
      C * (e + δ * (b * (1 + 2 / e))) * ∑ k ∈ range n, κ k / ∏ i ∈ range k, m i := by
  set M : ℕ → ℝ := fun k => ∏ i ∈ range k, m i with hM
  have hM0 : ∀ k, 0 < M k := fun k => prod_pos fun i _ => hm i
  have hMs : ∀ k, M (k + 1) = M k * m k := fun k => prod_range_succ _ _
  set S : ℕ → ℝ := fun n => ∑ k ∈ range n, κ k / M k with hS
  have hSs : ∀ k, S (k + 1) = S k + κ k / M k := fun k => sum_range_succ _ _
  have ha0 : ∀ k, 0 ≤ κ k / M k := fun k => div_nonneg (hκ k) (hM0 k).le
  have hS0 : 0 ≤ S n := sum_nonneg fun k _ => ha0 k
  set T : ℕ → ℝ := fun k => (M k * y k)⁻¹ with hT
  have hTs : ∀ k, T k - T (k + 1) = ((y k)⁻¹ - (m k * y (k + 1))⁻¹) / M k := fun k => by
    simp only [hT, hMs, mul_inv]
    rw [div_eq_mul_inv]; ring
  -- the weighted sum of the errors
  have hlowT : ∀ d j, j + d = n → (S n - S j) / (2 * b) ≤ T j := by
    intro d
    induction d with
    | zero =>
      intro j hj
      obtain rfl : j = n := by omega
      have : 0 < T j := inv_pos.2 (mul_pos (hM0 j) (hy0 j le_rfl))
      simpa using this.le
    | succ d ih =>
      intro j hj
      have h1 := ih (j + 1) (by omega)
      have h2 := hlow j (by omega)
      have h3 : κ j / M j / (2 * b) ≤ T j - T (j + 1) := by
        rw [hTs, div_right_comm]
        exact div_le_div_of_nonneg_right (by linarith) (hM0 j).le
      rw [hSs] at h1
      have : (S n - S j) / (2 * b) = (S n - (S j + κ j / M j)) / (2 * b) + κ j / M j / (2 * b) := by
        ring
      linarith
  have hW : ∑ k ∈ range n, y (k + 1) * (κ k / M k) ≤ (e + δ * (b * (1 + 2 / e))) * S n := by
    have hδ0 : 0 ≤ δ * S n := (inv_pos.2 (hM0 0)).le.trans (hδ 0 (Nat.zero_le _))
    have hE : 0 ≤ δ * (b * (1 + 2 / e)) * S n := by
      have : 0 ≤ b * (1 + 2 / e) := by positivity
      nlinarith [mul_nonneg hδ0 this]
    by_cases hex : ∃ k, k < n ∧ e ≤ y (k + 1)
    · classical
      set k₀ := Nat.find hex
      obtain ⟨hk₀, hyk⟩ := Nat.find_spec hex
      change k₀ < n at hk₀
      change e ≤ y (k₀ + 1) at hyk
      have hsplit : ∑ k ∈ range n, y (k + 1) * (κ k / M k) ≤
          ∑ k ∈ range n, e * (κ k / M k) + ∑ k ∈ Ico k₀ n, κ k / M k := by
        rw [← sum_range_add_sum_Ico _ hk₀.le, ← sum_range_add_sum_Ico _ hk₀.le, add_assoc]
        refine add_le_add (sum_le_sum fun k hk => ?_) ?_
        · have hk := mem_range.1 hk
          have := Nat.find_min hex hk
          have hlt : y (k + 1) < e := by
            by_contra h
            exact this ⟨by omega, not_lt.1 h⟩
          exact mul_le_mul_of_nonneg_right hlt.le (ha0 k)
        · refine le_trans (sum_le_sum fun k hk => ?_) (le_add_of_nonneg_left
            (sum_nonneg fun k _ => mul_nonneg he.le (ha0 k)))
          have := (mem_Ico.1 hk).2
          exact mul_le_of_le_one_left (ha0 k) (hy1 _ (by omega))
      have htail : ∑ k ∈ Ico k₀ n, κ k / M k = κ k₀ / M k₀ + (S n - S (k₀ + 1)) := by
        rw [sum_Ico_eq_sub _ hk₀.le, hSs]
        ring
      have h1 : κ k₀ / M k₀ ≤ b * (M (k₀ + 1))⁻¹ := by
        rw [hMs, ← div_eq_mul_inv, div_le_div_iff₀ (hM0 _) (mul_pos (hM0 _) (hm _))]
        nlinarith [mul_le_mul_of_nonneg_right (hκb k₀) (hM0 k₀).le]
      have h2 : S n - S (k₀ + 1) ≤ b * (2 / e) * (M (k₀ + 1))⁻¹ := by
        have h := hlowT (n - (k₀ + 1)) (k₀ + 1) (by omega)
        have h' : T (k₀ + 1) ≤ e⁻¹ * (M (k₀ + 1))⁻¹ := by
          simp only [hT, mul_inv]
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (inv_anti₀ he hyk) (inv_pos.2 (hM0 _)).le
        have h3 := h.trans h'
        rw [div_le_iff₀ (by positivity)] at h3
        calc _ ≤ _ := h3
          _ = _ := by field_simp
      have h3 := mul_le_mul_of_nonneg_left (hδ (k₀ + 1) hk₀)
        (by positivity : 0 ≤ b * (1 + 2 / e))
      rw [← mul_sum] at hsplit
      change _ ≤ e * S n + _ at hsplit
      change _ ≤ _ * (δ * S n) at h3
      change _ * (M (k₀ + 1))⁻¹ ≤ _ at h3
      nlinarith
    · push Not at hex
      calc _ ≤ ∑ k ∈ range n, e * (κ k / M k) := sum_le_sum fun k hk =>
            mul_le_mul_of_nonneg_right (hex k (mem_range.1 hk)).le (ha0 k)
        _ = e * S n := (mul_sum _ _ _).symm
        _ ≤ _ := by nlinarith
  have htel : (y 0)⁻¹ - (M n * y n)⁻¹ - S n / 2 =
      ∑ k ∈ range n, ((y k)⁻¹ - (m k * y (k + 1))⁻¹ - κ k / 2) / M k := by
    have h0 : (y 0)⁻¹ = T 0 := by simp [hT, hM]
    rw [h0, show (M n * y n)⁻¹ = T n from rfl, ← sum_range_sub' T n, hS, sum_div,
      ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [hTs]; ring
  change |(y 0)⁻¹ - (M n * y n)⁻¹ - S n / 2| ≤ C * (e + δ * (b * (1 + 2 / e))) * S n
  rw [htel, mul_assoc]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hW hC))
  rw [mul_sum]
  refine sum_le_sum fun k hk => ?_
  rw [abs_div, abs_of_pos (hM0 k)]
  calc _ ≤ C * (y (k + 1) * κ k) / M k :=
        div_le_div_of_nonneg_right (hstep k (mem_range.1 hk)) (hM0 k).le
    _ = _ := by ring

/-- If `S_n` is nondecreasing and tends to `∞`, every `M_k` is positive and `M_n S_n → ∞`, then the
largest `1/M_k` with `k ≤ n` is `o(S_n)`. -/
theorem eventually_forall_inv_le_mul {M S : ℕ → ℝ} (hM : ∀ k, 0 < M k) (hSmono : Monotone S)
    (hS : Tendsto S atTop atTop) (hMS : Tendsto (fun n => M n * S n) atTop atTop) {δ : ℝ}
    (hδ : 0 < δ) : ∀ᶠ n in atTop, ∀ k ≤ n, (M k)⁻¹ ≤ δ * S n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hMS.eventually_ge_atTop δ⁻¹)
  have hhead : ∀ᶠ n in atTop, ∀ k ∈ range N, (M k)⁻¹ ≤ δ * S n :=
    (Finset.eventually_all _).2 fun k _ => (hS.const_mul_atTop hδ).eventually_ge_atTop _
  filter_upwards [hhead] with n hn k hk
  rcases lt_or_ge k N with h | h
  · exact hn k (mem_range.2 h)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (hSmono hk) hδ.le)
    have := hN k h
    rw [inv_le_iff_one_le_mul₀ (hM k)]
    rw [inv_le_iff_one_le_mul₀ hδ] at this
    linarith

end Real

section Bounded

variable {bd : ℕ}

/-- With offspring at most `bd`, `f_n''(1) ≤ bd · m_n`. Here every `p n` is a probability law, with
generating function `f_n` and mean `m_n`. -/
theorem toReal_secondFactorialMoment_le (hp : ∀ n, ∑' j, p n j = 1)
    (hbd : ∀ n j, bd < j → p n j = 0) (n : ℕ) :
    (secondFactorialMoment p n).toReal ≤ bd * (mean p n).toReal := by
  rw [toReal_secondFactorialMoment hp hbd n, toReal_mean hp hbd n, mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hjb : (j : ℝ) ≤ bd := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [descFactorial_two_cast, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
  nlinarith [j.cast_nonneg (α := ℝ)]

/-- With offspring at most `bd`, `y² f_n''(1)/2 − bd·f_n''(1)/6·y³ ≤ m_n y − (1 − f_n(1 − y))` on
`[0, 1]`. Here every `p n` is a probability law, with generating function `f_n` and mean `m_n`. -/
theorem half_mul_sq_sub_le_mean_mul_sub (hp : ∀ n, ∑' j, p n j = 1)
    (hbd : ∀ n j, bd < j → p n j = 0) (n : ℕ) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (secondFactorialMoment p n).toReal / 2 * y ^ 2 -
        bd * (secondFactorialMoment p n).toReal / 6 * y ^ 3 ≤
      (mean p n).toReal * y - (1 - (genFun p n (ENNReal.ofReal (1 - y))).toReal) := by
  rw [one_sub_toReal_genFun_eq hp hbd n hy1, toReal_mean hp hbd n,
    toReal_secondFactorialMoment hp hbd n, sum_mul, ← sum_sub_distrib, mul_sum, sum_div, sum_div,
    sum_mul, sum_mul, ← sum_sub_distrib]
  refine sum_le_sum fun j hj => ?_
  have hpj : 0 ≤ (p n j).toReal := ENNReal.toReal_nonneg
  have hjb : (j : ℝ) ≤ bd := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hd : 0 ≤ (j : ℝ) * (j - 1) := by
    rw [← descFactorial_two_cast]; positivity
  have hq := cubic_le_one_sub_pow hy0 hy1 j
  have h3 : (j : ℝ) * (j - 1) * (j - 2) / 6 * y ^ 3 ≤ bd * (j * (j - 1)) / 6 * y ^ 3 := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hjb hd]
  rw [descFactorial_two_cast]
  have := mul_le_mul_of_nonneg_left (show 0 ≤ (1 - y) ^ j - (1 - j * y + (j * (j - 1) / 2) * y ^ 2 -
    bd * (j * (j - 1)) / 6 * y ^ 3) by linarith) hpj
  linarith

/-- With a positive generation mean and offspring at most `bd`, `1 ≤ bd`. Here every `p n` is a
probability law. -/
theorem one_le_cast_of_mean_ne_zero (hp : ∀ n, ∑' j, p n j = 1)
    (hbd : ∀ n j, bd < j → p n j = 0) {n : ℕ} (hm : mean p n ≠ 0) : (1 : ℝ) ≤ bd := by
  have h0 : 0 < (mean p n).toReal := ENNReal.toReal_pos hm (mean_ne_top hp hbd n)
  have hb : (0 : ℝ) < bd := h0.trans_le (toReal_mean_le hp hbd n)
  exact_mod_cast (show 0 < bd by exact_mod_cast hb)

/-- **The generation step to second order**: with offspring at most `bd` and `m_n ≠ 0`, for
`y ∈ (0, 1]`, `(1 − f_n(1 − y))⁻¹` is `(m_n y)⁻¹ + f_n''(1)/m_n²/2` up to `bd² y f_n''(1)/m_n²`.
Here every `p n` is a probability law, with generating function `f_n` and mean `m_n`. -/
theorem abs_inv_one_sub_genFun_sub_le (hp : ∀ n, ∑' j, p n j = 1)
    (hbd : ∀ n j, bd < j → p n j = 0) {n : ℕ} (hm : mean p n ≠ 0) {y : ℝ} (hy0 : 0 < y)
    (hy1 : y ≤ 1) :
    |(1 - (genFun p n (ENNReal.ofReal (1 - y))).toReal)⁻¹ - ((mean p n).toReal * y)⁻¹ -
        (secondFactorialMoment p n).toReal / (mean p n).toReal ^ 2 / 2| ≤
      bd ^ 2 * (y * ((secondFactorialMoment p n).toReal / (mean p n).toReal ^ 2)) :=
  abs_inv_sub_inv_sub_half_le (ENNReal.toReal_pos hm (mean_ne_top hp hbd n)) hy0
    (one_le_cast_of_mean_ne_zero hp hbd hm) ENNReal.toReal_nonneg
    (toReal_secondFactorialMoment_le hp hbd n) (toReal_mean_mul_div_le hp hbd n hy0.le hy1)
    (one_sub_toReal_genFun_le_mul hp hbd n hy1)
    (half_mul_sq_sub_le_mean_mul_sub hp hbd n hy0.le hy1)
    ((mean_mul_sub_le_sq_mul_div hp hbd n hy0.le hy1).trans_eq (by ring))

/-- The lower step of Kersting's bound in real numbers: with offspring at most `bd` and `m_n ≠ 0`,
for `y ∈ (0, 1]`, `(m_n y)⁻¹ + f_n''(1)/m_n²/(2 bd) ≤ (1 − f_n(1 − y))⁻¹`. Here every `p n` is a
probability law, with generating function `f_n` and mean `m_n`. -/
theorem inv_mul_add_le_inv_one_sub_toReal_genFun (hp : ∀ n, ∑' j, p n j = 1)
    (hbd : ∀ n j, bd < j → p n j = 0) {n : ℕ} (hm : mean p n ≠ 0) {y : ℝ} (hy0 : 0 < y)
    (hy1 : y ≤ 1) :
    ((mean p n).toReal * y)⁻¹ +
        (secondFactorialMoment p n).toReal / (mean p n).toReal ^ 2 / (2 * bd) ≤
      (1 - (genFun p n (ENNReal.ofReal (1 - y))).toReal)⁻¹ := by
  have hm0 := ENNReal.toReal_pos hm (mean_ne_top hp hbd n)
  have hb := one_le_cast_of_mean_ne_zero hp hbd hm
  have hwl := toReal_mean_mul_div_le hp hbd n hy0.le hy1
  have hwu := one_sub_toReal_genFun_le_mul hp hbd n hy1
  have hA := sq_mul_div_le_mean_mul_sub hp hbd n hy0.le hy1
  set w := 1 - (genFun p n (ENNReal.ofReal (1 - y))).toReal
  set a := (mean p n).toReal
  have hw0 : 0 < w := lt_of_lt_of_le (by positivity) hwl
  have hay : 0 < a * y := by positivity
  have h1 : (a * y - w) / ((a * y) * (a * y)) ≤ (a * y - w) / (w * (a * y)) :=
    div_le_div_of_nonneg_left (by linarith) (by positivity)
      (mul_le_mul_of_nonneg_right hwu hay.le)
  have e1 : w⁻¹ - (a * y)⁻¹ = (a * y - w) / (w * (a * y)) := by field_simp
  have h2 := div_le_div_of_nonneg_right hA (by positivity : 0 ≤ (a * y) * (a * y))
  have e2 : y ^ 2 * (secondFactorialMoment p n).toReal / (2 * bd) / ((a * y) * (a * y)) =
      (secondFactorialMoment p n).toReal / a ^ 2 / (2 * bd) := by field_simp
  rw [e2] at h2
  linarith

/-- Iterates of the generating map of probability laws send a vector at most one to a vector at most
one. -/
theorem iterate_generatingMap_le_one_of_le (hp : ∀ n, ∑' j, p n j = 1) {x : ℕ → ℝ≥0∞} (hx : x ≤ 1)
    (n : ℕ) : (generatingMap p)^[n] x ≤ 1 := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact fun m => ((generatingMap p).monotone ih m).trans (by
      simp [generatingMap_apply, genFun_one hp])

/-- Kersting's sum in real numbers, when no mean vanishes from generation `m`. Here every `p n` is a
probability law with offspring at most `bd`. -/
theorem toReal_kerstingSum (hp : ∀ n, ∑' j, p n j = 1) (hbd : ∀ n j, bd < j → p n j = 0) (m : ℕ)
    (hm : ∀ i, mean p (m + i) ≠ 0) (n : ℕ) :
    (kerstingSum p m n).toReal = ∑ k ∈ range n,
      (secondFactorialMoment p (m + k)).toReal / (mean p (m + k)).toReal ^ 2 /
        ∏ i ∈ range k, (mean p (m + i)).toReal := by
  rw [kerstingSum, ENNReal.toReal_sum fun k _ => ENNReal.div_ne_top
    (secondFactorialMoment_ne_top hp hbd _)
    (mul_ne_zero (pow_ne_zero 2 (hm k)) (prod_ne_zero_iff.2 fun i _ => hm i))]
  refine sum_congr rfl fun k _ => ?_
  rw [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_prod, div_div]

theorem kerstingSum_ne_top (hp : ∀ n, ∑' j, p n j = 1) (hbd : ∀ n j, bd < j → p n j = 0) (m : ℕ)
    (hm : ∀ i, mean p (m + i) ≠ 0) (n : ℕ) : kerstingSum p m n ≠ ⊤ :=
  ENNReal.sum_ne_top.2 fun k _ => ENNReal.div_ne_top (secondFactorialMoment_ne_top hp hbd _)
    (mul_ne_zero (pow_ne_zero 2 (hm k)) (prod_ne_zero_iff.2 fun i _ => hm i))

/-- **The inverse survival probability to second order, with an explicit error.** With offspring at
most `bd` and no vanishing mean from generation `m`, write `μ_k = m_m⋯m_{m+k−1}` and `K_n` for
Kersting's sum. If `1/μ_k ≤ δ K_n` for every `k ≤ n`, then for every `t ∈ (0, 1]` and `e > 0`,
`(1 − (f_m ∘ ⋯ ∘ f_{m+n−1})(1 − t))⁻¹` is `(μ_n t)⁻¹ + K_n/2` up to `bd² (e + δ bd (1 + 2/e)) K_n`.
Here every `p n` is a probability law, with generating function `f_n` and mean `m_n`. -/
theorem abs_inv_one_sub_iterate_sub_le (hp : ∀ n, ∑' j, p n j = 1)
    (hbd : ∀ n j, bd < j → p n j = 0) (m : ℕ) (hm : ∀ i, mean p (m + i) ≠ 0) {e δ t : ℝ}
    (he : 0 < e) (ht0 : 0 < t) (ht1 : t ≤ 1) {n : ℕ}
    (hδ : ∀ k ≤ n, (∏ i ∈ range k, (mean p (m + i)).toReal)⁻¹ ≤ δ * (kerstingSum p m n).toReal) :
    |(1 - ((generatingMap p)^[n] (fun _ => ENNReal.ofReal (1 - t)) m).toReal)⁻¹ -
        ((∏ i ∈ range n, (mean p (m + i)).toReal) * t)⁻¹ - (kerstingSum p m n).toReal / 2| ≤
      bd ^ 2 * (e + δ * (bd * (1 + 2 / e))) * (kerstingSum p m n).toReal := by
  have hb := one_le_cast_of_mean_ne_zero hp hbd (hm 0)
  have hm0 : ∀ i, 0 < (mean p (m + i)).toReal := fun i =>
    ENNReal.toReal_pos (hm i) (mean_ne_top hp hbd _)
  set x : ℕ → ℝ≥0∞ := fun _ => ENNReal.ofReal (1 - t) with hx
  have hx1 : x ≤ 1 := fun _ => ENNReal.ofReal_le_one.2 (by linarith)
  set u : ℕ → ℝ≥0∞ := fun k => (generatingMap p)^[n - k] x (m + k) with hu
  have hu1 : ∀ k, u k ≤ 1 := fun k => iterate_generatingMap_le_one_of_le hp hx1 _ _
  have hut : ∀ k, u k ≠ ⊤ := fun k => ne_top_of_le_ne_top ENNReal.one_ne_top (hu1 k)
  set y : ℕ → ℝ := fun k => 1 - (u k).toReal with hy
  have hun : ∀ k < n, u k = genFun p (m + k) (ENNReal.ofReal (1 - y (k + 1))) := fun k hk => by
    rw [hy]
    simp only [sub_sub_cancel]
    rw [ENNReal.ofReal_toReal (hut _)]
    simp only [hu]
    rw [show n - k = (n - (k + 1)) + 1 by omega, Function.iterate_succ_apply', generatingMap_apply]
    rfl
  have hy1 : ∀ k, y k ≤ 1 := fun k => by
    have : 0 ≤ (u k).toReal := ENNReal.toReal_nonneg
    simp only [hy]; linarith
  have hyn : y n = t := by
    simp only [hy, hu, hx, Nat.sub_self, Function.iterate_zero, id]
    rw [ENNReal.toReal_ofReal (by linarith)]; ring
  have hyk : ∀ k < n, y k = 1 - (genFun p (m + k) (ENNReal.ofReal (1 - y (k + 1)))).toReal :=
    fun k hk => by rw [← hun k hk]
  have hy0 : ∀ d k, k + d = n → 0 < y k := by
    intro d
    induction d with
    | zero => intro k hk; obtain rfl : k = n := by omega
              rwa [hyn]
    | succ d ih =>
      intro k hk
      have h := ih (k + 1) (by omega)
      rw [hyk k (by omega)]
      refine lt_of_lt_of_le ?_ (toReal_mean_mul_div_le hp hbd (m + k) h.le (hy1 _))
      have := hm0 k
      positivity
  have hy0' : ∀ k ≤ n, 0 < y k := fun k hk => hy0 (n - k) k (by omega)
  have hκb : ∀ k, (secondFactorialMoment p (m + k)).toReal / (mean p (m + k)).toReal ^ 2 *
      (mean p (m + k)).toReal ≤ bd := fun k => by
    have h1 := hm0 k
    have h2 := toReal_secondFactorialMoment_le hp hbd (m + k)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hK := toReal_kerstingSum hp hbd m hm n
  have key := abs_inv_sub_inv_prod_sub_half_sum_le (y := y) (C := (bd : ℝ) ^ 2) (δ := δ) hm0
    (fun k => by positivity) hκb (by linarith) (by positivity) he hy0' (fun k _ => hy1 k)
    (fun k hk => by
      rw [hyk k hk]
      exact abs_inv_one_sub_genFun_sub_le hp hbd (hm k) (hy0' _ hk) (hy1 _))
    (fun k hk => by
      rw [hyk k hk]
      exact inv_mul_add_le_inv_one_sub_toReal_genFun hp hbd (hm k) (hy0' _ hk) (hy1 _))
    (by rw [← hK]; exact hδ)
  rw [← hK, hyn] at key
  have hz : y 0 = 1 - ((generatingMap p)^[n] x m).toReal := by simp [hy, hu]
  rwa [hz] at key

/-- If `μ_n K_n → ∞` from generation `m`, no mean vanishes from generation `m`. Here `μ_n` is the
product of the `n` means from generation `m` and `K_n` is Kersting's sum. -/
theorem mean_ne_zero_of_tendsto_prod_mean_mul_kerstingSum {m : ℕ}
    (hcrit : Tendsto (fun n => (∏ i ∈ range n, mean p (m + i)) * kerstingSum p m n) atTop
      (𝓝 ⊤)) (i : ℕ) : mean p (m + i) ≠ 0 := fun h0 => by
  obtain ⟨n, hn, hin⟩ := ((hcrit.eventually (lt_mem_nhds (ENNReal.zero_lt_top))).and
    (eventually_gt_atTop i)).exists
  rw [prod_eq_zero (mem_range.2 hin) h0, zero_mul] at hn
  exact lt_irrefl _ hn

/-- **Kersting's critical case, two forms.** With offspring at most `bd`, `μ_n K_n → ∞` from
generation `m` iff no mean vanishes from generation `m` and `1/μ_n = o(K_n)`. Here every `p n` is a
probability law, `μ_n` is the product of the `n` means from generation `m` and `K_n` is Kersting's
sum. -/
theorem tendsto_prod_mean_mul_kerstingSum_iff (hp : ∀ n, ∑' j, p n j = 1)
    (hbd : ∀ n j, bd < j → p n j = 0) (m : ℕ) :
    Tendsto (fun n => (∏ i ∈ range n, mean p (m + i)) * kerstingSum p m n) atTop (𝓝 ⊤) ↔
      (∀ i, mean p (m + i) ≠ 0) ∧
        Tendsto (fun n => (∏ i ∈ range n, mean p (m + i))⁻¹ / kerstingSum p m n) atTop (𝓝 0) := by
  have key : (∀ i, mean p (m + i) ≠ 0) → ((fun n => (∏ i ∈ range n, mean p (m + i))⁻¹ /
      kerstingSum p m n) = fun n => ((∏ i ∈ range n, mean p (m + i)) * kerstingSum p m n)⁻¹) :=
    fun hm => funext fun n => by
      rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl (prod_ne_zero_iff.2 fun i _ => hm i))
        (Or.inl (ENNReal.prod_ne_top fun i _ => mean_ne_top hp hbd _))]
  constructor
  · intro h
    have hm := mean_ne_zero_of_tendsto_prod_mean_mul_kerstingSum h
    refine ⟨hm, ?_⟩
    rw [key hm, ← ENNReal.inv_top]
    exact tendsto_inv_iff.2 h
  · rintro ⟨hm, h⟩
    rw [key hm, ← ENNReal.inv_top] at h
    exact tendsto_inv_iff.1 h

theorem kerstingSum_mono (m : ℕ) : Monotone (kerstingSum p m) := fun _ _ h =>
  sum_le_sum_of_subset (range_mono h)

/-- **In the critical case dying out makes Kersting's sum diverge**: with offspring at most `bd`, if
`μ_n K_n → ∞` and the survival probability tends to zero, then `K_n → ∞`. Here every `p n` is a
probability law, `μ_n` is the product of the `n` means from generation `m` and `K_n` is Kersting's
sum. -/
theorem tendsto_kerstingSum_top (hp : ∀ n, ∑' j, p n j = 1) (hbd : ∀ n j, bd < j → p n j = 0)
    {m : ℕ} (hcrit : Tendsto (fun n => (∏ i ∈ range n, mean p (m + i)) * kerstingSum p m n) atTop
      (𝓝 ⊤)) (hdie : Tendsto (survivalProb p m) atTop (𝓝 0)) :
    Tendsto (kerstingSum p m) atTop (𝓝 ⊤) := by
  have hm := mean_ne_zero_of_tendsto_prod_mean_mul_kerstingSum hcrit
  have hinv : Tendsto (fun n => (survivalProb p m n)⁻¹) atTop (𝓝 ⊤) := by
    rw [← ENNReal.inv_zero]; exact tendsto_inv_iff.2 hdie
  have hc : (1 + (bd : ℝ≥0∞) / 2) ≠ ⊤ := by finiteness
  have hle : ∀ᶠ n in atTop, (survivalProb p m n)⁻¹ ≤ (1 + bd / 2) * kerstingSum p m n := by
    filter_upwards [hcrit.eventually (lt_mem_nhds ENNReal.one_lt_top)] with n hn
    refine (inv_survivalProb_le_inv_prod_mean_add hp hbd m n).trans ?_
    rw [add_mul, one_mul]
    refine add_le_add ?_ le_rfl
    rw [ENNReal.inv_le_iff_le_mul (fun _ => prod_ne_zero_iff.2 fun i _ => hm i)
      fun h => absurd h (ENNReal.prod_ne_top fun i _ => mean_ne_top hp hbd _)]
    exact hn.le
  have h := tendsto_nhds_top_mono hinv hle
  have h2 := ENNReal.Tendsto.const_mul (a := (1 + (bd : ℝ≥0∞) / 2)⁻¹) h (Or.inl ENNReal.top_ne_zero)
  rw [ENNReal.mul_top (ENNReal.inv_ne_zero.2 hc)] at h2
  refine h2.congr fun n => ?_
  rw [← mul_assoc, ENNReal.inv_mul_cancel (by positivity) hc, one_mul]

/-- **In the critical case the process dies out iff Kersting's sum diverges**: with offspring at
most `bd` and `μ_n K_n → ∞`, the survival probability tends to zero iff `K_n → ∞`. Here every `p n`
is a probability law, `μ_n` is the product of the `n` means from generation `m` and `K_n` is
Kersting's sum. -/
theorem tendsto_survivalProb_zero_iff (hp : ∀ n, ∑' j, p n j = 1)
    (hbd : ∀ n j, bd < j → p n j = 0) {m : ℕ}
    (hcrit : Tendsto (fun n => (∏ i ∈ range n, mean p (m + i)) * kerstingSum p m n) atTop
      (𝓝 ⊤)) :
    Tendsto (survivalProb p m) atTop (𝓝 0) ↔ Tendsto (kerstingSum p m) atTop (𝓝 ⊤) := by
  refine ⟨tendsto_kerstingSum_top hp hbd hcrit, fun h => ?_⟩
  rw [← ENNReal.inv_top]
  refine tendsto_inv_iff.1 ?_
  simp only [inv_inv]
  have h2 := ENNReal.Tendsto.div_const (b := 2 * (bd : ℝ≥0∞)) h (Or.inl ENNReal.top_ne_zero)
  rw [ENNReal.top_div_of_ne_top (by finiteness)] at h2
  exact tendsto_nhds_top_mono h2 (Eventually.of_forall fun n => le_add_self.trans
    (inv_prod_mean_add_div_le_inv_survivalProb hp hbd m n))

/-- **The survival asymptotics from a moving start.** With offspring at most `bd`, `μ_n K_n → ∞` and
the survival probability tending to zero, let `t_n ∈ (0, 1]` with `(μ_n t_n K_n)⁻¹ → r`. Then
`(1 − (f_m ∘ ⋯ ∘ f_{m+n−1})(1 − t_n))·K_n → (r + 1/2)⁻¹`. Here every `p n` is a probability law,
`μ_n` is the product of the `n` means from generation `m` and `K_n` is Kersting's sum; `f_n` is the
generating function of `p n`. -/
theorem tendsto_one_sub_iterate_mul_kerstingSum (hp : ∀ n, ∑' j, p n j = 1)
    (hbd : ∀ n j, bd < j → p n j = 0) {m : ℕ}
    (hcrit : Tendsto (fun n => (∏ i ∈ range n, mean p (m + i)) * kerstingSum p m n) atTop (𝓝 ⊤))
    (hdie : Tendsto (survivalProb p m) atTop (𝓝 0)) {t : ℕ → ℝ} {r : ℝ}
    (ht : ∀ᶠ n in atTop, 0 < t n ∧ t n ≤ 1)
    (hr : Tendsto (fun n => ((∏ i ∈ range n, (mean p (m + i)).toReal) * t n *
      (kerstingSum p m n).toReal)⁻¹) atTop (𝓝 r)) :
    Tendsto (fun n => (1 - ((generatingMap p)^[n] (fun _ => ENNReal.ofReal (1 - t n)) m).toReal) *
      (kerstingSum p m n).toReal) atTop (𝓝 (r + 1 / 2)⁻¹) := by
  have hm := mean_ne_zero_of_tendsto_prod_mean_mul_kerstingSum hcrit
  have hb := one_le_cast_of_mean_ne_zero hp hbd (hm 0)
  have hm0 : ∀ i, 0 < (mean p (m + i)).toReal := fun i =>
    ENNReal.toReal_pos (hm i) (mean_ne_top hp hbd _)
  have hKt := kerstingSum_ne_top hp hbd m hm
  set M : ℕ → ℝ := fun n => ∏ i ∈ range n, (mean p (m + i)).toReal with hM
  have hM0 : ∀ n, 0 < M n := fun n => prod_pos fun i _ => hm0 i
  set S : ℕ → ℝ := fun n => (kerstingSum p m n).toReal with hS
  have hSmono : Monotone S := fun a b h => ENNReal.toReal_mono (hKt b) (kerstingSum_mono m h)
  have hStop : Tendsto S atTop atTop := by
    rw [← ENNReal.tendsto_ofReal_nhds_top]
    exact (tendsto_kerstingSum_top hp hbd hcrit hdie).congr fun n =>
      (ENNReal.ofReal_toReal (hKt n)).symm
  have hMS : Tendsto (fun n => M n * S n) atTop atTop := by
    rw [← ENNReal.tendsto_ofReal_nhds_top]
    refine hcrit.congr fun n => ?_
    simp only [hM, hS]
    rw [← ENNReal.toReal_prod, ← ENNReal.toReal_mul, ENNReal.ofReal_toReal]
    exact ENNReal.mul_ne_top (ENNReal.prod_ne_top fun i _ => mean_ne_top hp hbd _) (hKt n)
  set g : ℕ → ℝ := fun n =>
    1 - ((generatingMap p)^[n] (fun _ => ENNReal.ofReal (1 - t n)) m).toReal with hg
  have hlim : Tendsto (fun n => (g n * S n)⁻¹) atTop (𝓝 (r + 1 / 2)) := by
    have hdiff : Tendsto (fun n => (g n * S n)⁻¹ - (M n * t n * S n)⁻¹ - 1 / 2) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      set e : ℝ := ε / (4 * bd ^ 2) with he
      have he0 : 0 < e := by positivity
      set δ : ℝ := e / (bd * (1 + 2 / e)) with hδ
      have hδ0 : 0 < δ := by positivity
      have heps : (bd : ℝ) ^ 2 * (e + δ * (bd * (1 + 2 / e))) < ε := by
        rw [hδ, div_mul_cancel₀ _ (by positivity), he]
        have : (bd : ℝ) ^ 2 * (ε / (4 * bd ^ 2) + ε / (4 * bd ^ 2)) = ε / 2 := by
          field_simp; ring
        linarith
      filter_upwards [ht, hStop.eventually_gt_atTop 0,
        eventually_forall_inv_le_mul hM0 hSmono hStop hMS hδ0] with n htn hSn hn
      have h := abs_inv_one_sub_iterate_sub_le hp hbd m hm he0 htn.1 htn.2 hn
      rw [Real.dist_eq, sub_zero]
      have hE : (g n * S n)⁻¹ - (M n * t n * S n)⁻¹ - 1 / 2 =
          ((g n)⁻¹ - (M n * t n)⁻¹ - S n / 2) / S n := by
        rw [mul_inv, mul_inv (M n * t n)]
        field_simp
      rw [hE, abs_div, abs_of_pos hSn, div_lt_iff₀ hSn]
      exact h.trans_lt (mul_lt_mul_of_pos_right heps hSn)
    have := (hdiff.add_const (1 / 2)).add hr
    simp only [zero_add] at this
    rw [add_comm r]
    refine this.congr fun n => by ring
  have hr0 : 0 ≤ r := by
    refine ge_of_tendsto hr ?_
    filter_upwards [ht] with n hn
    have h1 := hM0 n
    have h2 : 0 ≤ S n := ENNReal.toReal_nonneg
    have h3 := hn.1
    change 0 ≤ (M n * t n * S n)⁻¹
    positivity
  have := hlim.inv₀ (by positivity)
  simpa only [inv_inv] using this

/-- **Kersting's survival asymptotics.** With offspring at most `bd`, if `μ_n K_n → ∞` from
generation `m` and the line of an individual of generation `m` dies out, then `s_n K_n → 2`: the
survival probability is asymptotic to `2/K_n`. Here every `p n` is a probability law, `μ_n` is the
product of the `n` means from generation `m` and `K_n` is Kersting's sum. -/
theorem tendsto_survivalProb_mul_kerstingSum (hp : ∀ n, ∑' j, p n j = 1)
    (hbd : ∀ n j, bd < j → p n j = 0) {m : ℕ}
    (hcrit : Tendsto (fun n => (∏ i ∈ range n, mean p (m + i)) * kerstingSum p m n) atTop (𝓝 ⊤))
    (hdie : Tendsto (survivalProb p m) atTop (𝓝 0)) :
    Tendsto (fun n => survivalProb p m n * kerstingSum p m n) atTop (𝓝 2) := by
  have hm := mean_ne_zero_of_tendsto_prod_mean_mul_kerstingSum hcrit
  have hKt := kerstingSum_ne_top hp hbd m hm
  have hr : Tendsto (fun n => ((∏ i ∈ range n, (mean p (m + i)).toReal) * (1 : ℝ) *
      (kerstingSum p m n).toReal)⁻¹) atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      ((tendsto_inv_iff.2 hcrit).trans_eq (congrArg 𝓝 ENNReal.inv_top))
    refine h.congr fun n => ?_
    simp [ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_prod]
  have h := ENNReal.tendsto_ofReal (tendsto_one_sub_iterate_mul_kerstingSum hp hbd hcrit hdie
    (t := fun _ => 1) (Eventually.of_forall fun _ => ⟨one_pos, le_rfl⟩) hr)
  norm_num at h
  refine h.congr fun n => ?_
  have h1 := iterate_generatingMap_le_one hp n m
  rw [show (fun _ : ℕ => (0 : ℝ≥0∞)) = 0 from rfl, ENNReal.ofReal_mul
    (sub_nonneg.2 (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top h1)),
    ENNReal.ofReal_toReal (hKt n), ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one,
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top h1)]
  rfl

/-- No survival probability from generation `m` vanishes when no mean from generation `m` does. Here
every `p n` is a probability law with offspring at most `bd`. -/
theorem survivalProb_ne_zero (hp : ∀ n, ∑' j, p n j = 1) (hbd : ∀ n j, bd < j → p n j = 0)
    {m : ℕ} (hm : ∀ i, mean p (m + i) ≠ 0) (n : ℕ) : survivalProb p m n ≠ 0 := by
  rw [← ENNReal.inv_ne_top]
  refine ne_top_of_le_ne_top ?_ (inv_survivalProb_le_inv_prod_mean_add hp hbd m n)
  exact ENNReal.add_ne_top.2 ⟨ENNReal.inv_ne_top.2 (prod_ne_zero_iff.2 fun i _ => hm i),
    ENNReal.mul_ne_top (by finiteness) (kerstingSum_ne_top hp hbd m hm n)⟩

/-- If `a_n → ∞` and `t ≠ 0`, then `a_n (1 − exp (−t/a_n)) → t`. -/
theorem tendsto_mul_one_sub_exp_neg_div {ι : Type*} {l : Filter ι} {a : ι → ℝ}
    (ha : Tendsto a l atTop) {t : ℝ} (ht : t ≠ 0) :
    Tendsto (fun n => a n * (1 - Real.exp (-t / a n))) l (𝓝 t) := by
  have hd := (Real.hasDerivAt_exp 0).tendsto_slope_zero
  simp only [Real.exp_zero, zero_add] at hd
  have hh : Tendsto (fun n => -t / a n) l (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨ha.const_div_atTop (-t), ?_⟩
    filter_upwards [ha.eventually_gt_atTop 0] with n hn
    exact div_ne_zero (neg_ne_zero.2 ht) hn.ne'
  have h := (hd.comp hh).const_mul t
  simp only [mul_one] at h
  refine h.congr' ?_
  filter_upwards [ha.eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply, smul_eq_mul]
  field_simp
  ring

/-- **Kersting's exponential limit, in generating functions.** With offspring at most `bd`,
`μ_n K_n → ∞` from generation `m` and dying out, put `a_n = μ_n K_n/2`. For every `t > 0`,
`(1 − (f_m ∘ ⋯ ∘ f_{m+n−1})(exp (−t/a_n)))/s_n → t/(1 + t)`. Here every `p n` is a probability law,
`μ_n` is the product of the `n` means from generation `m` and `K_n` is Kersting's sum; `f_n` is the
generating function of `p n` and `s_n` the survival probability over `n` generations. -/
theorem tendsto_one_sub_iterate_exp_div_survivalProb (hp : ∀ n, ∑' j, p n j = 1)
    (hbd : ∀ n j, bd < j → p n j = 0) {m : ℕ}
    (hcrit : Tendsto (fun n => (∏ i ∈ range n, mean p (m + i)) * kerstingSum p m n) atTop (𝓝 ⊤))
    (hdie : Tendsto (survivalProb p m) atTop (𝓝 0)) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n => (1 - ((generatingMap p)^[n] (fun _ => ENNReal.ofReal (Real.exp
        (-t / ((∏ i ∈ range n, mean p (m + i)) * kerstingSum p m n / 2).toReal))) m).toReal) /
      (survivalProb p m n).toReal) atTop (𝓝 (t / (1 + t))) := by
  set a : ℕ → ℝ := fun n =>
    ((∏ i ∈ range n, mean p (m + i)) * kerstingSum p m n / 2).toReal with ha
  have hm := mean_ne_zero_of_tendsto_prod_mean_mul_kerstingSum hcrit
  have hKt := kerstingSum_ne_top hp hbd m hm
  have hfin : ∀ n, (∏ i ∈ range n, mean p (m + i)) * kerstingSum p m n / 2 ≠ ⊤ := fun n =>
    ENNReal.div_ne_top (ENNReal.mul_ne_top (ENNReal.prod_ne_top fun i _ => mean_ne_top hp hbd _)
      (hKt n)) two_ne_zero
  have hatop : Tendsto a atTop atTop := by
    rw [← ENNReal.tendsto_ofReal_nhds_top]
    have h := ENNReal.Tendsto.div_const (b := 2) hcrit (Or.inl ENNReal.top_ne_zero)
    rw [ENNReal.top_div_of_ne_top ENNReal.ofNat_ne_top] at h
    exact h.congr fun n => (ENNReal.ofReal_toReal (hfin n)).symm
  have hat := tendsto_mul_one_sub_exp_neg_div hatop ht.ne'
  have hr : Tendsto (fun n => ((∏ i ∈ range n, (mean p (m + i)).toReal) *
      (1 - Real.exp (-t / a n)) * (kerstingSum p m n).toReal)⁻¹) atTop (𝓝 (2 * t)⁻¹) := by
    refine ((hat.const_mul 2).inv₀ (by positivity)).congr fun n => ?_
    congr 1
    simp only [ha, ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_prod,
      ENNReal.toReal_ofNat]
    ring
  have h1 := tendsto_one_sub_iterate_mul_kerstingSum hp hbd hcrit hdie
    (t := fun n => 1 - Real.exp (-t / a n)) (by
      filter_upwards [hatop.eventually_gt_atTop 0] with n hn
      have h1 : Real.exp (-t / a n) < 1 :=
        Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos (by linarith) hn)
      exact ⟨by linarith, by linarith [Real.exp_pos (-t / a n)]⟩) hr
  have h2 := (ENNReal.tendsto_toReal ENNReal.ofNat_ne_top).comp
    (tendsto_survivalProb_mul_kerstingSum hp hbd hcrit hdie)
  have h := h1.div h2 (by norm_num)
  have e : ((2 * t)⁻¹ + 1 / 2)⁻¹ / (2 : ℝ≥0∞).toReal = t / (1 + t) := by
    rw [ENNReal.toReal_ofNat]; field_simp
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [(tendsto_kerstingSum_top hp hbd hcrit hdie).eventually
    (lt_mem_nhds ENNReal.zero_lt_top)] with n hn
  have hK0 : (kerstingSum p m n).toReal ≠ 0 := (ENNReal.toReal_pos hn.ne' (hKt n)).ne'
  simp only [sub_sub_cancel, Pi.div_apply, Function.comp_apply, ENNReal.toReal_mul]
  exact mul_div_mul_right _ _ hK0

end Bounded

end VaryingGaltonWatson
