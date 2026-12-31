/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log

/-!
# Erdős's lemma for completely additive functions

A function `f : ℕ → ℝ` is completely additive when `f (m * n) = f m + f n` for all positive
`m, n`, and slowly varying when its consecutive differences `f (n + 1) - f n` tend to `0`.
The logarithm is both. Erdős's lemma, in the completely additive form proved here, says it is
the only example up to a constant factor: such an `f` equals `(f 2 / log 2) * log n` on the
positive integers. The route is elementary, by peeling off base-`p` digits.

## Main results

* `ErdosAdditive.eq_mul_log_of_mul_add_of_tendsto_sub` — Erdős's lemma (completely additive
  form): a completely additive, slowly varying `f` satisfies `f n = f 2 / log 2 * log n` for
  every `n > 0`.
* `ErdosAdditive.exists_eq_mul_log_of_mul_add_of_tendsto_sub` — the same, as
  `∃ c, ∀ n > 0, f n = c * log n`.
* `ErdosAdditive.map_one`, `ErdosAdditive.map_pow` — complete additivity alone gives
  `f 1 = 0` and `f (p ^ k) = k * f p` for `p > 0`.
* `ErdosAdditive.abs_sub_le_of_abs_succ_sub_le` — differences at most `ε` from `N` on bound
  `|f b - f a|` by `(b - a) * ε` for `N ≤ a ≤ b`.
* `ErdosAdditive.exists_abs_sub_log_mul_le` — the digit-peeling estimate: with complete
  additivity and differences at most `ε` from some point on, for `p ≥ 2` there is `M` with
  `|f n - Nat.log p n * f p| ≤ M + Nat.log p n * ((p - 1) * ε)` for every `n > 0`.
* `ErdosAdditive.log_mul_log_le_log_lt` — `Nat.log p n * log p ≤ log n < (Nat.log p n + 1) *
  log p` for `p ≥ 2`, `n > 0`.
* `ErdosAdditive.exists_abs_sub_div_log_mul_log_le` — for such an `f` (completely additive and
  slowly varying), `p ≥ 2` and `ε > 0`, there is `M` with
  `|f n - f p / log p * log n| ≤ M + ε * log n` for every `n > 0`.
* `ErdosAdditive.tendsto_div_log` — for such an `f`, `f n / log n → f p / log p` for every `p ≥ 2`.
* `ErdosAdditive.div_log_eq` — for such an `f`, `f p / log p = f 2 / log 2` for every `p ≥ 2`.

## Modeling decisions

* `f` is a function on all of `ℕ`; its value at `0` is unconstrained and never read by any
  hypothesis or conclusion that matters (additivity is asked on positive arguments only, and
  every conclusion is stated for `n > 0`). The slow-variation hypothesis does involve
  `f 1 - f 0`, but only as one term of a sequence whose limit alone is used.
* Additivity is complete (no coprimality condition), asked for all positive `m, n`.
* Slow variation is the limit `Tendsto (fun n => f (n + 1) - f n) atTop (𝓝 0)`.
* `Real.log` is the natural logarithm; the constant is normalised at `2` as `f 2 / log 2`,
  and `ErdosAdditive.div_log_eq` shows any base `p ≥ 2` gives the same constant.

## Scope

* Only the forward direction is proved. The converse — that `c * log n` is completely
  additive and slowly varying — is not stated here.
* Only completely additive functions are treated. Erdős's theorem for additive functions
  (additivity only on coprime arguments), the multiplicative versions, and the variants under
  monotonicity or bounded variation in place of slow variation are not covered.
* The intermediate estimates carry constants `M` given only existentially; no rate of
  convergence of `f n / log n` is stated.

## References

* P. Erdős, *On the distribution function of additive functions*, Ann. of Math. (2) 47
  (1946), 1–20.
* A. Rényi, *On a theorem of P. Erdős and its application in information theory*, 1959.

## Tags

additive function, completely additive, logarithm, slowly varying, Erdős
-/

@[expose] public section

open Filter Topology

namespace ErdosAdditive

variable {f : ℕ → ℝ}

/-- A completely additive function vanishes at `1`. -/
theorem map_one (hmul : ∀ m n, 0 < m → 0 < n → f (m * n) = f m + f n) : f 1 = 0 := by
  have := hmul 1 1 one_pos one_pos
  simp only [mul_one] at this
  linarith

/-- A completely additive function turns powers of a positive base into multiples. -/
theorem map_pow (hmul : ∀ m n, 0 < m → 0 < n → f (m * n) = f m + f n) {p : ℕ} (hp : 0 < p)
    (k : ℕ) : f (p ^ k) = k * f p := by
  induction k with
  | zero => simp [map_one hmul]
  | succ k ih =>
    rw [pow_succ, hmul _ _ (pow_pos hp k) hp, ih]
    push_cast
    ring

/-- Increments bounded by `ε` from `N` on bound the change over `[a, b]` by `(b - a) * ε`. -/
theorem abs_sub_le_of_abs_succ_sub_le {ε : ℝ} {N : ℕ}
    (hinc : ∀ j, N ≤ j → |f (j + 1) - f j| ≤ ε) {a b : ℕ} (ha : N ≤ a) (hab : a ≤ b) :
    |f b - f a| ≤ ((b - a : ℕ) : ℝ) * ε := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have h1 := hinc b (ha.trans hab)
    have hcast : ((b + 1 - a : ℕ) : ℝ) = ((b - a : ℕ) : ℝ) + 1 := by
      rw [Nat.sub_add_comm hab]; push_cast; ring
    rw [hcast]
    calc |f (b + 1) - f a| = |(f (b + 1) - f b) + (f b - f a)| := by ring_nf
      _ ≤ |f (b + 1) - f b| + |f b - f a| := abs_add_le _ _
      _ ≤ ε + ((b - a : ℕ) : ℝ) * ε := add_le_add h1 ih
      _ = (((b - a : ℕ) : ℝ) + 1) * ε := by ring

/-- **The digit-peeling estimate.** If the increments of a completely additive `f` are at most `ε`
from some point on, then for `p ≥ 2`, `f n` stays within a constant plus `ε (p - 1)` per base-`p`
digit of `Nat.log p n * f p`. -/
theorem exists_abs_sub_log_mul_le (hmul : ∀ m n, 0 < m → 0 < n → f (m * n) = f m + f n)
    {p : ℕ} (hp : 2 ≤ p) {ε : ℝ} {N : ℕ} (hinc : ∀ j, N ≤ j → |f (j + 1) - f j| ≤ ε) :
    ∃ M : ℝ, ∀ n, 0 < n →
      |f n - Nat.log p n * f p| ≤ M + Nat.log p n * ((p - 1) * ε) := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hinc N le_rfl)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  set K := max N 1
  set g : ℕ → ℝ := fun n => |f n - Nat.log p n * f p|
  refine ⟨∑ m ∈ Finset.range (p * K), g m, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn
  have hM : 0 ≤ ∑ m ∈ Finset.range (p * K), g m :=
    Finset.sum_nonneg fun m _ => abs_nonneg _
  have hstep : 0 ≤ (Nat.log p n : ℝ) * ((p - 1) * ε) := by
    have : (0 : ℝ) ≤ p - 1 := by linarith
    positivity
  by_cases hsmall : n < p * K
  · have : g n ≤ ∑ m ∈ Finset.range (p * K), g m :=
      Finset.single_le_sum (f := g) (fun m _ => abs_nonneg _) (Finset.mem_range.2 hsmall)
    exact (this.trans (le_add_of_nonneg_right hstep))
  · rw [not_lt] at hsmall
    set q := n / p with hq
    have hKq : K ≤ q := (Nat.le_div_iff_mul_le (by omega)).2 (by rw [mul_comm]; exact hsmall)
    have hNq : N ≤ q := (le_max_left _ _).trans hKq
    have hq0 : 0 < q := lt_of_lt_of_le (by omega) hKq
    have hqn : q < n := Nat.div_lt_self hn (by omega)
    have hpn : p ≤ n := by
      have : p * 1 ≤ p * K := Nat.mul_le_mul_left _ (le_max_right _ _)
      omega
    have hlog : Nat.log p n = Nat.log p q + 1 := by
      have h1 := Nat.log_div_base p n
      have h2 := Nat.log_pos (by omega : 1 < p) hpn
      rw [← hq] at h1
      omega
    have hdiv : p * q + n % p = n := Nat.div_add_mod n p
    have hmod : n % p < p := Nat.mod_lt _ (by omega)
    have hpq : N ≤ p * q := hNq.trans (Nat.le_mul_of_pos_left q (by omega))
    have hinc' := abs_sub_le_of_abs_succ_sub_le hinc hpq (by omega : p * q ≤ n)
    have hrem : ((n - p * q : ℕ) : ℝ) ≤ p - 1 := by
      have : n - p * q ≤ p - 1 := by omega
      have : ((n - p * q : ℕ) : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast this
      rwa [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at this
    have hfpq : f (p * q) = f p + f q := hmul p q (by omega) hq0
    have hIH := ih q hqn hq0
    have key : f n - Nat.log p n * f p
        = (f q - Nat.log p q * f p) + (f n - f (p * q)) := by
      rw [hfpq, hlog]; push_cast; ring
    rw [key, hlog]
    calc |(f q - Nat.log p q * f p) + (f n - f (p * q))|
        ≤ |f q - Nat.log p q * f p| + |f n - f (p * q)| := abs_add_le _ _
      _ ≤ (∑ m ∈ Finset.range (p * K), g m + Nat.log p q * ((p - 1) * ε))
          + (p - 1) * ε := by
        exact add_le_add hIH (hinc'.trans (mul_le_mul_of_nonneg_right hrem hε))
      _ = _ := by push_cast; ring

/-- The base-`p` digit count against the natural logarithm: `p ^ L ≤ n < p ^ (L + 1)` read through
`Real.log`, with `L = Nat.log p n`. Here `p ≥ 2` and `n > 0`. -/
theorem log_mul_log_le_log_lt {p n : ℕ} (hp : 2 ≤ p) (hn : 0 < n) :
    (Nat.log p n : ℝ) * Real.log p ≤ Real.log n ∧
      Real.log n < ((Nat.log p n : ℝ) + 1) * Real.log p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · rw [← Real.log_pow]
    apply Real.log_le_log (pow_pos hp0 _)
    exact_mod_cast Nat.pow_log_le_self p hn.ne'
  · have h := Nat.lt_pow_succ_log_self (by omega : 1 < p) n
    have h' : (n : ℝ) < (p : ℝ) ^ (Nat.log p n + 1) := by exact_mod_cast h
    have := Real.log_lt_log hn0 h'
    rwa [Real.log_pow, Nat.cast_add, Nat.cast_one] at this

/-- **The linear-in-`log` estimate.** A completely additive, slowly varying `f` is, for every
base `p ≥ 2` and every `ε > 0`, within a constant plus `ε log n` of `(f p / log p) log n`. -/
theorem exists_abs_sub_div_log_mul_log_le
    (hmul : ∀ m n, 0 < m → 0 < n → f (m * n) = f m + f n)
    (hlim : Tendsto (fun n : ℕ => f (n + 1) - f n) atTop (𝓝 0))
    {p : ℕ} (hp : 2 ≤ p) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, ∀ n, 0 < n →
      |f n - f p / Real.log p * Real.log n| ≤ M + ε * Real.log n := by
  have hlogp : 0 < Real.log p := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  have hp1 : (0 : ℝ) < p - 1 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  set ε' := ε * Real.log p / (p - 1) with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim ε' hε'0
  have hinc : ∀ j, N ≤ j → |f (j + 1) - f j| ≤ ε' := fun j hj => by
    simpa [Real.dist_eq] using (hN j hj).le
  obtain ⟨M, hM⟩ := exists_abs_sub_log_mul_le hmul hp hinc
  refine ⟨M + |f p|, fun n hn => ?_⟩
  obtain ⟨hlo, hhi⟩ := log_mul_log_le_log_lt hp hn
  have h1 := hM n hn
  have hdig : (Nat.log p n : ℝ) * ((p - 1) * ε') ≤ ε * Real.log n := by
    have : (Nat.log p n : ℝ) * ((p - 1) * ε') = ε * ((Nat.log p n : ℝ) * Real.log p) := by
      rw [hε']; field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left hlo hε.le
  have h2 : |Nat.log p n * f p - f p / Real.log p * Real.log n| ≤ |f p| := by
    have : Nat.log p n * f p - f p / Real.log p * Real.log n
        = f p / Real.log p * ((Nat.log p n : ℝ) * Real.log p - Real.log n) := by
      field_simp
    rw [this, abs_mul, abs_div, abs_of_pos hlogp]
    have hb : |(Nat.log p n : ℝ) * Real.log p - Real.log n| ≤ Real.log p := by
      rw [abs_le]; constructor <;> nlinarith
    calc |f p| / Real.log p * |(Nat.log p n : ℝ) * Real.log p - Real.log n|
        ≤ |f p| / Real.log p * Real.log p := by gcongr
      _ = |f p| := by field_simp
  calc |f n - f p / Real.log p * Real.log n|
      = |(f n - Nat.log p n * f p) + (Nat.log p n * f p - f p / Real.log p * Real.log n)| := by
        ring_nf
    _ ≤ |f n - Nat.log p n * f p| + |Nat.log p n * f p - f p / Real.log p * Real.log n| :=
        abs_add_le _ _
    _ ≤ (M + ε * Real.log n) + |f p| := add_le_add (h1.trans (by linarith)) h2
    _ = M + |f p| + ε * Real.log n := by ring

/-- **The slope converges in every base.** For a completely additive, slowly varying `f` and
every `p ≥ 2`, `f n / log n → f p / log p`. -/
theorem tendsto_div_log (hmul : ∀ m n, 0 < m → 0 < n → f (m * n) = f m + f n)
    (hlim : Tendsto (fun n : ℕ => f (n + 1) - f n) atTop (𝓝 0)) {p : ℕ} (hp : 2 ≤ p) :
    Tendsto (fun n : ℕ => f n / Real.log n) atTop (𝓝 (f p / Real.log p)) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨M, hM⟩ := exists_abs_sub_div_log_mul_log_le hmul hlim hp (half_pos hδ)
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ n : ℕ in atTop, |M| / Real.log n < δ / 2 ∧ 0 < Real.log n ∧ 0 < n := by
    refine ((hlog.const_div_atTop |M|).eventually
      (gt_mem_nhds (half_pos hδ))).and
      ((hlog.eventually_gt_atTop 0).and (eventually_gt_atTop 0))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hN n hn
  rw [Real.dist_eq]
  have : f n / Real.log n - f p / Real.log p
      = (f n - f p / Real.log p * Real.log n) / Real.log n := by
    field_simp
  rw [this, abs_div, abs_of_pos h2, div_lt_iff₀ h2]
  have hb := hM n h3
  have : M ≤ |M| / Real.log n * Real.log n := by
    rw [div_mul_cancel₀ _ h2.ne']; exact le_abs_self M
  nlinarith

/-- The slope `f p / log p` does not depend on the base `p ≥ 2`, for a completely additive, slowly
varying `f`. -/
theorem div_log_eq (hmul : ∀ m n, 0 < m → 0 < n → f (m * n) = f m + f n)
    (hlim : Tendsto (fun n : ℕ => f (n + 1) - f n) atTop (𝓝 0)) {p : ℕ} (hp : 2 ≤ p) :
    f p / Real.log p = f 2 / Real.log 2 := by
  have := tendsto_nhds_unique (tendsto_div_log hmul hlim hp)
    (tendsto_div_log hmul hlim le_rfl)
  simpa using this

/-- **Erdős's lemma.** A completely additive `f : ℕ → ℝ` whose consecutive differences
`f (n + 1) - f n` tend to `0` is a multiple of the logarithm on the positive integers:
`f n = (f 2 / log 2) * log n`. -/
theorem eq_mul_log_of_mul_add_of_tendsto_sub
    (hmul : ∀ m n, 0 < m → 0 < n → f (m * n) = f m + f n)
    (hlim : Tendsto (fun n : ℕ => f (n + 1) - f n) atTop (𝓝 0)) :
    ∀ n, 0 < n → f n = f 2 / Real.log 2 * Real.log n := by
  intro n hn
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    simp [map_one hmul]
  · have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    rw [← div_log_eq hmul hlim h]
    field_simp

/-- **Erdős's lemma**, existential form: a completely additive, slowly varying `f : ℕ → ℝ` is
`c log n` on the positive integers for some constant `c`. -/
theorem exists_eq_mul_log_of_mul_add_of_tendsto_sub
    (hmul : ∀ m n, 0 < m → 0 < n → f (m * n) = f m + f n)
    (hlim : Tendsto (fun n : ℕ => f (n + 1) - f n) atTop (𝓝 0)) :
    ∃ c : ℝ, ∀ n, 0 < n → f n = c * Real.log n :=
  ⟨_, eq_mul_log_of_mul_add_of_tendsto_sub hmul hlim⟩

end ErdosAdditive
