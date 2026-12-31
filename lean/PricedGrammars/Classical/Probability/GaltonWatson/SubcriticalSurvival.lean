/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.KestenStigum

/-!
# Survival of a subcritical Galton–Watson process

For a single-type Galton–Watson process whose offspring law `p` has mean `0 < m < 1`, the
probability `survivalProb p n` that generation `n` is nonempty decays like `c m ^ n`:
`survivalProb p n / m ^ n` decreases to a limit `c ∈ [0, 1]`, and `c > 0` if and only if
`∑ j log j p j < ∞`, the `L log L` condition of the Kesten–Stigum theorem
(Heathcote, Seneta and Vere-Jones). Under `L log L`, `survivalProb p n ~ c m ^ n`; otherwise
`survivalProb p n = o(m ^ n)`. The same statements hold for `ℙ(Z n > 0)` on the process of
`PricedGrammars/Classical/Probability/GaltonWatson/Process.lean`.

The proof follows the survival probabilities `y n = survivalProb p n` through
`y (n + 1) = 1 - f (1 - y n) = y n · K (y n)`, where `K = GaltonWatson.chordSlope p` is the
chord slope of the generating function `f`, decreasing from `m` at `0` to `1 - p 0` at `1`.
Then `y n / m ^ n = ∏_{j < n} K (y j) / m`. The product stays positive exactly when the
defects `m - K (y j)` have a finite sum; since `c m ^ j ≤ y j ≤ m ^ j`, that sum is compared
with `∑_j (m - K (m ^ j))` in one direction and `∑_j (m - K (c m ^ j))` in the other, and
both are compared with `∑ k log k p k` by counting the `j` with `k m ^ j ≥ 1`.

## Main results

All results assume `p k ≥ 0`, `HasSum p 1` and a finite mean `HasSum (fun k ↦ k * p k) m`;
the `L log L` condition is `Summable fun j ↦ j * Real.log j * p j`.

* `GaltonWatson.survivalProb_succ` — `y (n + 1) = y n · chordSlope p (y n)`.
* `GaltonWatson.antitone_survivalProb_div_pow`, `GaltonWatson.tendsto_survivalProb_div_pow`
  — at a mean `m > 0` (no upper bound on `m`), `survivalProb p n / m ^ n` is non-increasing
  and converges to its infimum `⨅ n, survivalProb p n / m ^ n`, which lies in `[0, 1]`
  (`GaltonWatson.iInf_survivalProb_div_pow_mem_Icc`); also `survivalProb p n ≤ m ^ n`
  (`GaltonWatson.survivalProb_le_pow`).
* `GaltonWatson.iInf_survivalProb_div_pow_pos_iff` — **the Heathcote–Seneta–Vere-Jones
  criterion**: at a mean `0 < m < 1`, the limit is positive if and only if
  `∑ j log j p j < ∞`; the two directions are `GaltonWatson.iInf_survivalProb_div_pow_pos`
  and `GaltonWatson.summable_mul_log_of_iInf_survivalProb_div_pow_pos`.
* `GaltonWatson.isEquivalent_survivalProb` — at `0 < m < 1` under `L log L`,
  `survivalProb p n ~ c m ^ n` with `c = ⨅ n, survivalProb p n / m ^ n > 0`.
* `GaltonWatson.tendsto_survivalProb_div_pow_zero`, `GaltonWatson.isLittleO_survivalProb` —
  at `0 < m < 1` without `L log L`, `survivalProb p n / m ^ n → 0`, i.e.
  `survivalProb p n = o(m ^ n)`.
* `GaltonWatson.tendsto_measure_generationSize_pos_div_pow`,
  `GaltonWatson.isEquivalent_measure_generationSize_pos`,
  `GaltonWatson.isLittleO_measure_generationSize_pos` — the same three statements for
  `ℙ(Z n > 0)` under `offspringArrayLaw μ`, for a probability measure `μ` on `ℕ` with
  `μ.real {k} = p k`.
* `GaltonWatson.summable_sub_chordSlope_pow`,
  `GaltonWatson.summable_mul_log_of_sum_range_le_of_lt_one` — the two comparisons with the `L log L`
  series, at a mean `0 < m < 1`: under `L log L`, `∑ₙ (m - chordSlope p (m ^ n)) < ∞`; conversely,
  for `c > 0`, bounded sums `∑_{j < n} ∑_{k c m ^ j ≥ 2} k p k / 2` force `L log L`.

## Modeling decisions

* The law is a function `p : ℕ → ℝ` with `p k ≥ 0` and `HasSum p 1`, and the mean enters as
  `HasSum (fun k ↦ k * p k) m`, as in
  `PricedGrammars/Classical/Probability/GaltonWatson/ProbGenFun.lean`; the
  survival probability is `GaltonWatson.survivalProb p n = 1 - (genFun p)^[n] 0`, which is
  `ℙ(Z n > 0)` by `GaltonWatson.measure_generationSize_pos`.
* The limiting constant is written as the infimum `⨅ n, survivalProb p n / m ^ n`; it is the
  limit by monotonicity (`GaltonWatson.tendsto_survivalProb_div_pow`), and no separate name is
  introduced for it. The constant is not computed in closed form.
* The `L log L` condition is the summability of `j * Real.log j * p j`, the same series as in

  `PricedGrammars/Classical/Probability/GaltonWatson/KestenStigum.lean`; Mathlib's `Real.log`
  vanishes at `0` and
  `1`, so the terms are `j log⁺ j p j ≥ 0`.
* Mean `m > 0` excludes only the law concentrated at `0`, for which every survival probability
  after generation `0` is `0`.

## Scope

* The criterion and the asymptotic readings are for a mean `0 < m < 1`. The monotonicity and
  convergence statements are stated for every mean `m > 0`.
* The conditional law of `Z n` given `Z n > 0` (Yaglom's subcritical limit law) and the value
  of `c` beyond its positivity are not treated.
* Single-type processes from one individual only.

## References

* C. R. Heathcote, E. Seneta and D. Vere-Jones, *A refinement of two theorems in the theory of
  branching processes*, Teor. Veroyatnost. i Primenen. 12 (1967).
* R. Lyons, R. Pemantle and Y. Peres, *Conceptual proofs of L log L criteria for mean behavior
  of branching processes*, Ann. Probab. 23 (1995), Theorem B.
* K. B. Athreya, P. E. Ney, *Branching Processes*, Springer, 1972, Corollary I.11.1.

## Tags

Galton–Watson process, subcritical branching, survival probability, L log L
-/

@[expose] public section

noncomputable section

open Filter Finset Topology Asymptotics
open scoped ENNReal

namespace GaltonWatson

variable {p : ℕ → ℝ} {m : ℝ}

section Recursion

/-- The survival probability lies in `[0, 1]`. Here `p` is nonnegative and sums to one. -/
theorem survivalProb_mem_Icc (hp : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1) (n : ℕ) :
    survivalProb p n ∈ Set.Icc (0 : ℝ) 1 :=
  Set.Icc.mem_iff_one_sub_mem.1 (iterate_genFun_zero_mem_Icc hp hp1 n)

/-- Generation `0` survives with probability `1`. -/
@[simp] theorem survivalProb_zero : survivalProb p 0 = 1 := by simp [survivalProb]

/-- One generation of survival: `y (n + 1) = y n · chordSlope p (y n)`, where
`y n = survivalProb p n`, i.e. `y (n + 1) = 1 - f (1 - y n)`, `f` the generating function of `p`.
Here `p` is nonnegative, sums to one and has a finite mean. -/
theorem survivalProb_succ (hp : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1)
    (hm : HasSum (fun k : ℕ ↦ (k : ℝ) * p k) m) (n : ℕ) :
    survivalProb p (n + 1) = survivalProb p n * chordSlope p (survivalProb p n) := by
  rw [← one_sub_genFun_one_sub_eq hp hp1 hm (survivalProb_mem_Icc hp hp1 n)]
  simp only [survivalProb, sub_sub_cancel, Function.iterate_succ_apply']

/-- The chord slope at `s = 1` is `1 - f 0 = 1 - p 0`, `f` the generating function of `p`. Here `p`
is nonnegative, sums to one and has a finite mean. -/
theorem chordSlope_one (hp : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1)
    (hm : HasSum (fun k : ℕ ↦ (k : ℝ) * p k) m) : chordSlope p 1 = 1 - p 0 := by
  have h := one_sub_genFun_one_sub_eq hp hp1 hm (s := 1) ⟨zero_le_one, le_rfl⟩
  rw [sub_self, genFun_zero, one_mul] at h
  exact h.symm

/-- The chord slope is at least `1 - p 0` on `[0, 1]`. Here `p` is nonnegative, sums to one and has
a finite mean. -/
theorem one_sub_le_chordSlope (hp : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1)
    (hm : HasSum (fun k : ℕ ↦ (k : ℝ) * p k) m) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    1 - p 0 ≤ chordSlope p s :=
  chordSlope_one hp hp1 hm ▸ chordSlope_antitoneOn hp hm hs ⟨zero_le_one, le_rfl⟩ hs.2

/-- A law of positive mean is not the point mass at `0`. -/
theorem apply_zero_lt_one (hp : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1)
    (hm : HasSum (fun k : ℕ ↦ (k : ℝ) * p k) m) (hm0 : 0 < m) : p 0 < 1 := by
  refine lt_of_le_of_ne (le_hasSum hp1 0 fun j _ ↦ hp j) fun h0 ↦ hm0.ne' ?_
  have hk : ∀ k : ℕ, (k : ℝ) * p k = 0 := fun k ↦ by
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have := sum_le_hasSum {0, k} (fun i _ ↦ hp i) hp1
      rw [sum_pair hk.symm, h0] at this
      simp [le_antisymm (by linarith) (hp k)]
  exact hm.unique (by simp [hk])

/-- At a positive mean, every generation survives with positive probability. Here `p` is nonnegative
and sums to one. -/
theorem survivalProb_pos (hp : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1)
    (hm : HasSum (fun k : ℕ ↦ (k : ℝ) * p k) m) (hm0 : 0 < m) (n : ℕ) :
    0 < survivalProb p n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [survivalProb_succ hp hp1 hm]
    exact mul_pos ih (lt_of_lt_of_le (sub_pos.2 (apply_zero_lt_one hp hp1 hm hm0))
      (one_sub_le_chordSlope hp hp1 hm (survivalProb_mem_Icc hp hp1 n)))

/-- The survival probability of generation `n` is at most `m ^ n`. Here `p` is nonnegative, sums to
one and has mean `m`. -/
theorem survivalProb_le_pow (hp : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1)
    (hm : HasSum (fun k : ℕ ↦ (k : ℝ) * p k) m) (n : ℕ) : survivalProb p n ≤ m ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [survivalProb_succ hp hp1 hm, pow_succ]
    have hs := survivalProb_mem_Icc hp hp1 n
    exact mul_le_mul ih (chordSlope_le hp hm hs) (chordSlope_nonneg hp hs)
      (pow_nonneg (hm.nonneg fun k ↦ mul_nonneg k.cast_nonneg (hp k)) n)

/-- The ratio `survivalProb p n / m ^ n` is multiplied by `chordSlope p (y n) / m` in one
generation, `y n = survivalProb p n`. Here `p` is nonnegative, sums to one and has mean `m`. -/
theorem survivalProb_div_pow_succ (hp : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1)
    (hm : HasSum (fun k : ℕ ↦ (k : ℝ) * p k) m) (n : ℕ) :
    survivalProb p (n + 1) / m ^ (n + 1) =
      survivalProb p n / m ^ n * (chordSlope p (survivalProb p n) / m) := by
  rw [survivalProb_succ hp hp1 hm, pow_succ, mul_div_mul_comm]

/-- **Monotonicity**: at a finite mean `m > 0`, `survivalProb p n / m ^ n` is non-increasing. Here
`p` is nonnegative and sums to one. -/
theorem antitone_survivalProb_div_pow (hp : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1)
    (hm : HasSum (fun k : ℕ ↦ (k : ℝ) * p k) m) (hm0 : 0 < m) :
    Antitone fun n ↦ survivalProb p n / m ^ n := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  rw [survivalProb_div_pow_succ hp hp1 hm]
  refine mul_le_of_le_one_right (div_nonneg (survivalProb_mem_Icc hp hp1 n).1 (by positivity)) ?_
  exact (div_le_one hm0).2 (chordSlope_le hp hm (survivalProb_mem_Icc hp hp1 n))

/-- **The limit exists**: at a finite mean `m > 0`, `survivalProb p n / m ^ n` converges to its
infimum. Here `p` is nonnegative and sums to one. -/
theorem tendsto_survivalProb_div_pow (hp : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1)
    (hm : HasSum (fun k : ℕ ↦ (k : ℝ) * p k) m) (hm0 : 0 < m) :
    Tendsto (fun n ↦ survivalProb p n / m ^ n) atTop
      (𝓝 (⨅ n, survivalProb p n / m ^ n)) :=
  tendsto_atTop_ciInf (antitone_survivalProb_div_pow hp hp1 hm hm0)
    ⟨0, by rintro _ ⟨n, rfl⟩; exact div_nonneg (survivalProb_mem_Icc hp hp1 n).1 (by positivity)⟩

/-- The infimum `⨅ n, survivalProb p n / m ^ n` lies in `[0, 1]`. Here `p` is nonnegative and sums
to one, and `0 < m`. -/
theorem iInf_survivalProb_div_pow_mem_Icc (hp : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1) (hm0 : 0 < m) :
    ⨅ n, survivalProb p n / m ^ n ∈ Set.Icc (0 : ℝ) 1 := by
  have h : ∀ n, 0 ≤ survivalProb p n / m ^ n := fun n ↦
    div_nonneg (survivalProb_mem_Icc hp hp1 n).1 (by positivity)
  exact ⟨le_ciInf h, (ciInf_le ⟨0, by rintro _ ⟨n, rfl⟩; exact h n⟩ 0).trans (by simp)⟩

end Recursion

section Series

/-- `k - ∑_{i < k} (1 - s) ^ i ≤ k ^ 2 s` for `s ∈ [0, 1]`. -/
theorem natCast_sub_geom_sum_one_sub_le {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    (k : ℝ) - ∑ i ∈ range k, (1 - s) ^ i ≤ k ^ 2 * s := by
  rw [natCast_sub_geom_sum, sub_sub_cancel]
  have h1 := sum_geom_sum_le (Set.Icc.mem_iff_one_sub_mem.1 hs) k
  have h2 := sum_range_natCast_mul_two k
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have h3 : ∑ i ∈ range k, ∑ j ∈ range i, (1 - s) ^ j ≤ (k : ℝ) ^ 2 := by nlinarith
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right h3 hs.1

/-- **The chord-slope defects along `m ^ n` are summable under `L log L`**: for a mean `0 < m < 1`
and `∑ j log j p j < ∞`, `∑ₙ (m - chordSlope p (m ^ n)) < ∞`. Here `p` is nonnegative. -/
theorem summable_sub_chordSlope_pow (hp : ∀ k, 0 ≤ p k)
    (hm : HasSum (fun k : ℕ ↦ (k : ℝ) * p k) m) (hm0 : 0 < m) (hm1 : m < 1)
    (hlog : Summable fun j : ℕ ↦ (j : ℝ) * Real.log j * p j) :
    Summable fun n : ℕ ↦ m - chordSlope p (m ^ n) := by
  set M := m⁻¹ with hMdef
  have hM : 1 < M := (one_lt_inv₀ hm0).2 hm1
  have hlM : 0 < Real.log M := Real.log_pos hM
  have hpow : ∀ n : ℕ, m ^ n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦
    ⟨by positivity, pow_le_one₀ hm0.le hm1.le⟩
  have hpow' : ∀ n : ℕ, 1 - m ^ n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦
    Set.Icc.mem_iff_one_sub_mem.1 (hpow n)
  have hMn : ∀ n : ℕ, m ^ n = (M ^ n)⁻¹ := fun n ↦ by rw [hMdef, inv_pow, inv_inv]
  set g : ℕ → ℕ → ℝ := fun n k ↦ p k * ((k : ℝ) - ∑ i ∈ range k, (1 - m ^ n) ^ i) with hg
  have hgk : ∀ n k : ℕ, (k : ℝ) - ∑ i ∈ range k, (1 - m ^ n) ^ i ≤ k := fun n k ↦
    sub_le_self _ (sum_nonneg fun i _ ↦ pow_nonneg (hpow' n).1 i)
  have hg0 : ∀ n k, 0 ≤ g n k := fun n k ↦
    mul_nonneg (hp k) (sub_nonneg.2 (geom_sum_le_natCast (hpow' n) k))
  have hgs : ∀ n, Summable (g n) := fun n ↦
    hm.summable.of_nonneg_of_le (hg0 n) fun k ↦ by
      rw [mul_comm (k : ℝ)]
      exact mul_le_mul_of_nonneg_left (hgk n k) (hp k)
  have heq : ∀ n, m - chordSlope p (m ^ n) = ∑' k, g n k := fun n ↦ by
    rw [chordSlope, ← (hm.sub (summable_mul_geom_sum hp hm (hpow' n)).hasSum).tsum_eq]
    exact tsum_congr fun k ↦ by simp only [hg]; ring
  set T : ℕ → ℝ := fun k : ℕ ↦ p k * (k * (1 + Real.log k / Real.log M) + M * k / (M - 1)) with hT
  have hA : ∀ k : ℕ, 0 ≤ (k : ℝ) * (1 + Real.log k / Real.log M) := fun k ↦
    mul_nonneg k.cast_nonneg (add_nonneg zero_le_one
      (div_nonneg (Real.log_natCast_nonneg k) hlM.le))
  have hB : ∀ k : ℕ, 0 ≤ M * k / (M - 1) := fun k ↦
    div_nonneg (mul_nonneg (by linarith) k.cast_nonneg) (by linarith)
  have hT0 : ∀ k, 0 ≤ T k := fun k ↦ mul_nonneg (hp k) (add_nonneg (hA k) (hB k))
  have hTs : Summable T := by
    have e : T = fun k : ℕ ↦ (1 + M / (M - 1)) * ((k : ℝ) * p k) +
        (Real.log M)⁻¹ * ((k : ℝ) * Real.log k * p k) := funext fun k ↦ by
      have : M - 1 ≠ 0 := by linarith
      simp only [T]
      field_simp
      ring
    rw [e]
    exact (hm.summable.mul_left _).add (hlog.mul_left _)
  have hk : ∀ k, ∑' n, ENNReal.ofReal (g n k) ≤ ENNReal.ofReal (T k) := fun k ↦ by
    have hle : ∀ n, ENNReal.ofReal (g n k) ≤ ENNReal.ofReal (p k) *
        (ENNReal.ofReal k * (if M ^ n < k then 1 else 0) +
          (if (k : ℝ) ≤ M ^ n then ENNReal.ofReal ((k : ℝ) ^ 2 / M ^ n) else 0)) := fun n ↦ by
      by_cases h : M ^ n < k
      · rw [if_pos h, if_neg (not_le.2 h), mul_one, add_zero, ← ENNReal.ofReal_mul (hp k)]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hgk n k) (hp k))
      · rw [if_neg h, if_pos (not_lt.1 h), mul_zero, zero_add, ← ENNReal.ofReal_mul (hp k)]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (hp k))
        rw [div_eq_mul_inv, ← hMn]
        exact natCast_sub_geom_sum_one_sub_le (hpow n) k
    calc ∑' n, ENNReal.ofReal (g n k)
        ≤ ∑' n, ENNReal.ofReal (p k) * (ENNReal.ofReal k * (if M ^ n < k then 1 else 0) +
          (if (k : ℝ) ≤ M ^ n then ENNReal.ofReal ((k : ℝ) ^ 2 / M ^ n) else 0)) :=
          ENNReal.tsum_le_tsum hle
      _ = ENNReal.ofReal (p k) * (ENNReal.ofReal k * ∑' n, (if M ^ n < k then 1 else 0 : ℝ≥0∞) +
          ∑' n, (if (k : ℝ) ≤ M ^ n then ENNReal.ofReal ((k : ℝ) ^ 2 / M ^ n) else 0)) := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_add, ENNReal.tsum_mul_left]
      _ ≤ ENNReal.ofReal (p k) * (ENNReal.ofReal k * ENNReal.ofReal (1 + Real.log k / Real.log M)
          + ENNReal.ofReal (M * k / (M - 1))) := by
          gcongr
          exacts [ENNReal.tsum_ite_pow_lt_le hM k, ENNReal.tsum_ite_le_pow_le hM k]
      _ = ENNReal.ofReal (T k) := by
          rw [← ENNReal.ofReal_mul k.cast_nonneg, ← ENNReal.ofReal_add (hA k) (hB k),
            ← ENNReal.ofReal_mul (hp k)]
  have hfin : ∑' n, ENNReal.ofReal (m - chordSlope p (m ^ n)) ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ∑' k, T k)) ?_
    calc ∑' n, ENNReal.ofReal (m - chordSlope p (m ^ n))
        = ∑' n, ∑' k, ENNReal.ofReal (g n k) := tsum_congr fun n ↦ by
          rw [heq, ENNReal.ofReal_tsum_of_nonneg (hg0 n) (hgs n)]
      _ = ∑' k, ∑' n, ENNReal.ofReal (g n k) := ENNReal.tsum_comm
      _ ≤ ∑' k, ENNReal.ofReal (T k) := ENNReal.tsum_le_tsum hk
      _ = ENNReal.ofReal (∑' k, T k) := (ENNReal.ofReal_tsum_of_nonneg hT0 hTs).symm
  exact (ENNReal.summable_toReal hfin).congr fun n ↦
    ENNReal.toReal_ofReal (sub_nonneg.2 (chordSlope_le hp hm (hpow n)))

/-- **From the large counts to `L log L`, below criticality**: if, for a mean `0 < m < 1` and some
`c > 0`, the sums `∑_{j < n} ∑_{k c m ^ j ≥ 2} k p k / 2` are bounded, then `∑ k log k p k < ∞`.
Here `p` is nonnegative. -/
theorem summable_mul_log_of_sum_range_le_of_lt_one (hp : ∀ k, 0 ≤ p k)
    (hm : HasSum (fun k : ℕ ↦ (k : ℝ) * p k) m) (hm0 : 0 < m) (hm1 : m < 1) {c B : ℝ}
    (hc : 0 < c) (h : ∀ n, ∑ j ∈ range n, ∑' k : ℕ,
      (if 2 ≤ (k : ℝ) * (c * m ^ j) then (k : ℝ) * p k / 2 else 0) ≤ B) :
    Summable fun k : ℕ ↦ (k : ℝ) * Real.log k * p k := by
  set M := m⁻¹ with hMdef
  have hM : 1 < M := (one_lt_inv₀ hm0).2 hm1
  have hMm : 0 < M - m := by linarith
  set q : ℕ → ℝ := fun k ↦ p k + if k = 1 then M - m else 0 with hq
  have hpq : ∀ k, p k ≤ q k := fun k ↦
    le_add_of_nonneg_right (by split_ifs <;> linarith)
  have hq0 : ∀ k, 0 ≤ q k := fun k ↦ (hp k).trans (hpq k)
  have hqm : HasSum (fun k : ℕ ↦ (k : ℝ) * q k) M := by
    have := hm.add (hasSum_ite_eq 1 (M - m))
    rw [add_sub_cancel] at this
    convert this using 2 with k
    simp only [hq, mul_add]
    split_ifs with hk <;> simp [hk]
  set δ := min c 1
  have hδ : 0 < δ := lt_min hc one_pos
  have hsum : ∀ r : ℕ → ℝ, (∀ k, 0 ≤ r k) → Summable (fun k : ℕ ↦ (k : ℝ) * r k) →
      ∀ x : ℝ, Summable fun k : ℕ ↦ if 2 ≤ (k : ℝ) * x then (k : ℝ) * r k / 2 else 0 :=
    fun r hr hrs x ↦ by
      have h0 : ∀ k : ℕ, 0 ≤ (k : ℝ) * r k / 2 := fun k ↦
        div_nonneg (mul_nonneg k.cast_nonneg (hr k)) two_pos.le
      exact (hrs.div_const 2).of_nonneg_of_le (fun k ↦ by split_ifs; exacts [h0 k, le_rfl])
        (fun k ↦ by split_ifs; exacts [le_rfl, h0 k])
  have key : ∀ n, ∑ j ∈ range n, ∑' k : ℕ,
      (if 2 ≤ (k : ℝ) * (δ / M ^ (j + 1)) then (k : ℝ) * q k / 2 else 0) ≤ B := fun n ↦ by
    refine (sum_le_sum fun j _ ↦ ?_).trans (h n)
    have hs : δ / M ^ (j + 1) = δ * m * m ^ j := by
      rw [hMdef, inv_pow, div_inv_eq_mul, pow_succ]
      ring
    have hmj : m ^ j ≤ 1 := pow_le_one₀ hm0.le hm1.le
    have hs1 : δ * m * m ^ j ≤ c * m ^ j :=
      mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right hδ.le hm1.le).trans (min_le_left _ _))
        (by positivity)
    have hs2 : δ * m * m ^ j < 2 := by
      have h1 : δ * m ≤ 1 := (mul_le_of_le_one_right hδ.le hm1.le).trans (min_le_right _ _)
      nlinarith [pow_nonneg hm0.le j]
    refine Summable.tsum_le_tsum (fun k ↦ ?_) (hsum q hq0 hqm.summable _)
      (hsum p hp hm.summable _)
    rw [hs]
    rcases eq_or_ne k 1 with rfl | hk
    · rw [if_neg (by push_cast; linarith)]
      split_ifs
      exacts [div_nonneg (mul_nonneg (Nat.cast_nonneg 1) (hp 1)) two_pos.le, le_rfl]
    · have hqk : q k = p k := by simp [hq, hk]
      rw [hqk]
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (h1.trans (mul_le_mul_of_nonneg_left hs1 k.cast_nonneg)) h2
      · exact div_nonneg (mul_nonneg k.cast_nonneg (hp k)) two_pos.le
      · exact le_rfl
  have hkl : ∀ k : ℕ, 0 ≤ (k : ℝ) * Real.log k := fun k ↦
    mul_nonneg k.cast_nonneg (Real.log_natCast_nonneg k)
  exact (summable_mul_log_of_sum_range_le hq0 hqm hM hδ key).of_nonneg_of_le
    (fun k ↦ mul_nonneg (hkl k) (hp k)) fun k ↦ mul_le_mul_of_nonneg_left (hpq k) (hkl k)

end Series

section Limit

/-- **`L log L` gives a positive constant**: for a mean `0 < m < 1` and `∑ j log j p j < ∞`, the
limit of `survivalProb p n / m ^ n` is positive. Here `p` is nonnegative and sums to one. -/
theorem iInf_survivalProb_div_pow_pos (hp : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1)
    (hm : HasSum (fun k : ℕ ↦ (k : ℝ) * p k) m) (hm0 : 0 < m) (hm1 : m < 1)
    (hlog : Summable fun j : ℕ ↦ (j : ℝ) * Real.log j * p j) :
    0 < ⨅ n, survivalProb p n / m ^ n := by
  set δ := 1 - p 0
  have hδ : 0 < δ := sub_pos.2 (apply_zero_lt_one hp hp1 hm hm0)
  set u : ℕ → ℝ := fun j ↦ m - chordSlope p (survivalProb p j) with hu
  have hu0 : ∀ j, 0 ≤ u j := fun j ↦
    sub_nonneg.2 (chordSlope_le hp hm (survivalProb_mem_Icc hp hp1 j))
  have hus : Summable u := (summable_sub_chordSlope_pow hp hm hm0 hm1 hlog).of_nonneg_of_le hu0
    fun j ↦ sub_le_sub_left (chordSlope_antitoneOn hp hm (survivalProb_mem_Icc hp hp1 j)
      ⟨by positivity, pow_le_one₀ hm0.le hm1.le⟩ (survivalProb_le_pow hp hp1 hm j)) m
  have hstep : ∀ j, Real.exp (-u j / δ) ≤ chordSlope p (survivalProb p j) / m := fun j ↦ by
    have hs := survivalProb_mem_Icc hp hp1 j
    set K := chordSlope p (survivalProb p j)
    have hK : δ ≤ K := one_sub_le_chordSlope hp hp1 hm hs
    have hKpos : 0 < K := hδ.trans_le hK
    have h1 : u j / K ≤ u j / δ := div_le_div_of_nonneg_left (hu0 j) hδ hK
    have h2 : m / K ≤ Real.exp (u j / K) := by
      have := Real.add_one_le_exp (u j / K)
      have e : u j / K + 1 = m / K := by
        simp only [hu]
        field_simp
        ring
      linarith
    calc Real.exp (-u j / δ) ≤ Real.exp (-(u j / K)) := by
          rw [neg_div]
          exact Real.exp_le_exp.2 (neg_le_neg h1)
      _ = (Real.exp (u j / K))⁻¹ := Real.exp_neg _
      _ ≤ (m / K)⁻¹ := inv_anti₀ (by positivity) h2
      _ = K / m := inv_div _ _
  have hlow : ∀ n, Real.exp (-(∑ j ∈ range n, u j) / δ) ≤ survivalProb p n / m ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [survivalProb_div_pow_succ hp hp1 hm, sum_range_succ, neg_add, add_div, Real.exp_add]
      exact mul_le_mul ih (hstep n) (Real.exp_pos _).le
        (div_nonneg (survivalProb_mem_Icc hp hp1 n).1 (by positivity))
  refine lt_of_lt_of_le (Real.exp_pos (-(∑' j, u j) / δ)) (le_ciInf fun n ↦ (hlow n).trans' ?_)
  exact Real.exp_le_exp.2
    (div_le_div_of_nonneg_right (neg_le_neg (hus.sum_le_tsum _ fun j _ ↦ hu0 j)) hδ.le)

/-- **A positive constant forces `L log L`**: for a mean `0 < m < 1`, if the limit of
`survivalProb p n / m ^ n` is positive, then `∑ j log j p j < ∞`. Here `p` is nonnegative and sums
to one. -/
theorem summable_mul_log_of_iInf_survivalProb_div_pow_pos (hp : ∀ k, 0 ≤ p k)
    (hp1 : HasSum p 1) (hm : HasSum (fun k : ℕ ↦ (k : ℝ) * p k) m) (hm0 : 0 < m) (hm1 : m < 1)
    (hc : 0 < ⨅ n, survivalProb p n / m ^ n) :
    Summable fun j : ℕ ↦ (j : ℝ) * Real.log j * p j := by
  set c := ⨅ n, survivalProb p n / m ^ n
  have hbdd : BddBelow (Set.range fun n ↦ survivalProb p n / m ^ n) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact div_nonneg (survivalProb_mem_Icc hp hp1 n).1 (by positivity)⟩
  have hc1 : c ≤ 1 := (iInf_survivalProb_div_pow_mem_Icc hp hp1 hm0).2
  set u : ℕ → ℝ := fun j ↦ m - chordSlope p (survivalProb p j) with hu
  have hup : ∀ n, survivalProb p n / m ^ n ≤ Real.exp (-(∑ j ∈ range n, u j) / m) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [survivalProb_div_pow_succ hp hp1 hm, sum_range_succ, neg_add, add_div, Real.exp_add]
      refine mul_le_mul ih ?_
        (div_nonneg (chordSlope_nonneg hp (survivalProb_mem_Icc hp hp1 n)) hm0.le)
        (Real.exp_pos _).le
      have := Real.add_one_le_exp (chordSlope p (survivalProb p n) / m - 1)
      have e : chordSlope p (survivalProb p n) / m - 1 = -u n / m := by
        simp only [hu]
        field_simp
        ring
      rw [e] at this
      have e2 : -u n / m + 1 = chordSlope p (survivalProb p n) / m := by
        rw [← e]
        ring
      linarith
  have hS : ∀ n, ∑ j ∈ range n, u j ≤ -(m * Real.log c) := fun n ↦ by
    have h1 := (Real.log_le_iff_le_exp hc).2 ((ciInf_le hbdd n).trans (hup n))
    rw [le_div_iff₀ hm0] at h1
    linarith
  refine summable_mul_log_of_sum_range_le_of_lt_one hp hm hm0 hm1 hc (B := -(m * Real.log c))
    fun n ↦ (sum_le_sum fun j _ ↦ ?_).trans (hS n)
  have hmj : 0 < m ^ j := by positivity
  have hcj : c * m ^ j ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨by positivity, mul_le_one₀ hc1 hmj.le (pow_le_one₀ hm0.le hm1.le)⟩
  have hy : c * m ^ j ≤ survivalProb p j := (le_div_iff₀ hmj).1 (ciInf_le hbdd j)
  exact (tsum_ite_le_sub_chordSlope hp hm hcj).trans (sub_le_sub_left
    (chordSlope_antitoneOn hp hm ⟨hcj.1.le, hcj.2⟩ (survivalProb_mem_Icc hp hp1 j) hy) m)

/-- **The Heathcote–Seneta–Vere-Jones criterion**: for an offspring law of mean `0 < m < 1`,
the limit `lim_n survivalProb p n / m ^ n` is positive if and only if `∑ j log j p j < ∞`. -/
theorem iInf_survivalProb_div_pow_pos_iff (hp : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1)
    (hm : HasSum (fun k : ℕ ↦ (k : ℝ) * p k) m) (hm0 : 0 < m) (hm1 : m < 1) :
    0 < ⨅ n, survivalProb p n / m ^ n ↔ Summable fun j : ℕ ↦ (j : ℝ) * Real.log j * p j :=
  ⟨summable_mul_log_of_iInf_survivalProb_div_pow_pos hp hp1 hm hm0 hm1,
    iInf_survivalProb_div_pow_pos hp hp1 hm hm0 hm1⟩

/-- Under `L log L` at a mean `0 < m < 1`, `survivalProb p n ~ c m ^ n` with `c` the (positive)
limit of `survivalProb p n / m ^ n` (`GaltonWatson.iInf_survivalProb_div_pow_pos`). Here `p` is
nonnegative and sums to one. -/
theorem isEquivalent_survivalProb (hp : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1)
    (hm : HasSum (fun k : ℕ ↦ (k : ℝ) * p k) m) (hm0 : 0 < m) (hm1 : m < 1)
    (hlog : Summable fun j : ℕ ↦ (j : ℝ) * Real.log j * p j) :
    (fun n ↦ survivalProb p n) ~[atTop] fun n ↦ (⨅ k, survivalProb p k / m ^ k) * m ^ n := by
  have hc := iInf_survivalProb_div_pow_pos hp hp1 hm hm0 hm1 hlog
  refine isEquivalent_of_tendsto_one ?_
  have h := (tendsto_survivalProb_div_pow hp hp1 hm hm0).div_const (⨅ k, survivalProb p k / m ^ k)
  rw [div_self hc.ne'] at h
  refine h.congr fun n ↦ ?_
  simp only [Pi.div_apply]
  rw [mul_comm, div_div]

/-- Without `L log L`, at a mean `0 < m < 1`, `survivalProb p n / m ^ n → 0`. Here `p` is
nonnegative and sums to one. -/
theorem tendsto_survivalProb_div_pow_zero (hp : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1)
    (hm : HasSum (fun k : ℕ ↦ (k : ℝ) * p k) m) (hm0 : 0 < m) (hm1 : m < 1)
    (hlog : ¬Summable fun j : ℕ ↦ (j : ℝ) * Real.log j * p j) :
    Tendsto (fun n ↦ survivalProb p n / m ^ n) atTop (𝓝 0) := by
  have h0 : ⨅ n, survivalProb p n / m ^ n = 0 :=
    le_antisymm (not_lt.1 fun h ↦ hlog ((iInf_survivalProb_div_pow_pos_iff hp hp1 hm hm0 hm1).1 h))
      (iInf_survivalProb_div_pow_mem_Icc hp hp1 hm0).1
  simpa [h0] using tendsto_survivalProb_div_pow hp hp1 hm hm0

/-- Without `L log L`, at a mean `0 < m < 1`, `survivalProb p n = o(m ^ n)`. Here `p` is nonnegative
and sums to one. -/
theorem isLittleO_survivalProb (hp : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1)
    (hm : HasSum (fun k : ℕ ↦ (k : ℝ) * p k) m) (hm0 : 0 < m) (hm1 : m < 1)
    (hlog : ¬Summable fun j : ℕ ↦ (j : ℝ) * Real.log j * p j) :
    (fun n ↦ survivalProb p n) =o[atTop] fun n ↦ m ^ n :=
  (isLittleO_iff_tendsto fun n h ↦ absurd h (pow_ne_zero n hm0.ne')).2
    (tendsto_survivalProb_div_pow_zero hp hp1 hm hm0 hm1 hlog)

end Limit

section Process

open MeasureTheory

variable {μ : Measure ℕ} [IsProbabilityMeasure μ]

/-- `ℙ(Z n > 0) = survivalProb p n` as a real number. Here `Z n` is the size of generation `n` under
the offspring law `μ`, a probability law on `ℕ` with `μ.real {k} = p k`. -/
theorem measure_generationSize_pos_toReal (hμ : ∀ k, μ.real {k} = p k) (n : ℕ) :
    (offspringArrayLaw μ {ω | 0 < generationSize n ω}).toReal = survivalProb p n := by
  have hp : ∀ k, 0 ≤ p k := fun k ↦ hμ k ▸ measureReal_nonneg
  rw [measure_generationSize_pos μ hμ, ENNReal.toReal_ofReal
    (survivalProb_mem_Icc hp (hasSum_of_measureReal_singleton_eq hμ) n).1]

/-- **The survival probability of the process, normalised by `m ^ n`, converges**: at a finite mean
`m > 0`, `ℙ(Z n > 0) / m ^ n` converges to `inf_n survivalProb p n / m ^ n`. Here `Z n` is the size
of generation `n` under the offspring law `μ`, a probability law on `ℕ` with `μ.real {k} = p k`. -/
theorem tendsto_measure_generationSize_pos_div_pow (hμ : ∀ k, μ.real {k} = p k)
    (hm : HasSum (fun k : ℕ ↦ (k : ℝ) * p k) m) (hm0 : 0 < m) :
    Tendsto (fun n ↦ (offspringArrayLaw μ {ω | 0 < generationSize n ω}).toReal / m ^ n) atTop
      (𝓝 (⨅ n, survivalProb p n / m ^ n)) := by
  simp_rw [measure_generationSize_pos_toReal hμ]
  exact tendsto_survivalProb_div_pow (fun k ↦ hμ k ▸ measureReal_nonneg)
    (hasSum_of_measureReal_singleton_eq hμ) hm hm0

/-- **The subcritical survival law of the process**: at a mean `0 < m < 1` and under
`∑ j log j p j < ∞`, `ℙ(Z n > 0) ~ c m ^ n` with `c = inf_n survivalProb p n / m ^ n`, which is
positive (`GaltonWatson.iInf_survivalProb_div_pow_pos`). Here `Z n` is the size of generation `n`
under the offspring law `μ`, a probability law on `ℕ` with `μ.real {k} = p k`. -/
theorem isEquivalent_measure_generationSize_pos (hμ : ∀ k, μ.real {k} = p k)
    (hm : HasSum (fun k : ℕ ↦ (k : ℝ) * p k) m) (hm0 : 0 < m) (hm1 : m < 1)
    (hlog : Summable fun j : ℕ ↦ (j : ℝ) * Real.log j * p j) :
    (fun n ↦ (offspringArrayLaw μ {ω | 0 < generationSize n ω}).toReal) ~[atTop]
      fun n ↦ (⨅ k, survivalProb p k / m ^ k) * m ^ n := by
  simp_rw [measure_generationSize_pos_toReal hμ]
  exact isEquivalent_survivalProb (fun k ↦ hμ k ▸ measureReal_nonneg)
    (hasSum_of_measureReal_singleton_eq hμ) hm hm0 hm1 hlog

/-- Without `L log L`, at a mean `0 < m < 1`, `ℙ(Z n > 0) = o(m ^ n)`. Here `Z n` is the size of
generation `n` under the offspring law `μ`, a probability law on `ℕ` with `μ.real {k} = p k`. -/
theorem isLittleO_measure_generationSize_pos (hμ : ∀ k, μ.real {k} = p k)
    (hm : HasSum (fun k : ℕ ↦ (k : ℝ) * p k) m) (hm0 : 0 < m) (hm1 : m < 1)
    (hlog : ¬Summable fun j : ℕ ↦ (j : ℝ) * Real.log j * p j) :
    (fun n ↦ (offspringArrayLaw μ {ω | 0 < generationSize n ω}).toReal) =o[atTop]
      fun n ↦ m ^ n := by
  simp_rw [measure_generationSize_pos_toReal hμ]
  exact isLittleO_survivalProb (fun k ↦ hμ k ▸ measureReal_nonneg)
    (hasSum_of_measureReal_singleton_eq hμ) hm hm0 hm1 hlog

end Process

end GaltonWatson
