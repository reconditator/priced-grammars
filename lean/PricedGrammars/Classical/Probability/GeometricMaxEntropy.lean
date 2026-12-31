/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Probability.Distributions.Geometric
import PricedGrammars.Classical.InformationTheory.Gibbs

/-!
# The geometric law maximises entropy at a fixed mean

Among probability vectors on `ℕ` with a given mean `m > 0`, the geometric law of that mean has the
largest entropy, and it is the only one that attains it. With success probability `p ∈ (0, 1)` the
geometric law `g_n = (1 - p)^n p` (Mathlib's `ProbabilityTheory.geometricMeasure`) has mean
`(1 - p) / p` and entropy `-log p - ((1 - p) / p) log (1 - p)`; every probability vector of mean
`m` has entropy at most `-log p - m log (1 - p)`, for every `p ∈ (0, 1)`. At the mean-matched
`p = 1 / (1 + m)` the bound is `(1 + m) log (1 + m) - m log m`.

## Main results

* `ProbabilityTheory.hasSum_mul_geometricMeasure_real` — the mean of the geometric law.
* `ProbabilityTheory.hasSum_negMulLog_geometricMeasure_real` — its entropy.
* `ProbabilityTheory.summable_negMulLog_of_hasSum_mul` — a probability vector on `ℕ` with a finite
  mean has a convergent entropy series.
* `ProbabilityTheory.tsum_negMulLog_le_neg_log_sub_mul_log` — the family of bounds
  `H(q) ≤ -log p - m log (1 - p)` at a mean `m`, one for every `p ∈ (0, 1)`.
* `ProbabilityTheory.tsum_negMulLog_le_geometricMeasure_real`,
  `ProbabilityTheory.tsum_negMulLog_eq_geometricMeasure_real_iff` — **maximum entropy**: a
  probability vector with the mean of the geometric law has entropy at most the geometric one,
  with equality exactly at the geometric law.
* `ProbabilityTheory.tsum_negMulLog_le_of_hasSum_mul` — the closed form
  `H(q) ≤ (1 + m) log (1 + m) - m log m` at a mean `m > 0`.

## Modeling decisions

* **The geometric law** is Mathlib's `geometricMeasure p`, `p : unitInterval` the success
  probability, read through its point masses `(geometricMeasure p).real {n} = (1 - p)^n p`; the
  degenerate parameters `p = 0` and `p = 1` are excluded where a strictly positive law is needed.
* **Competitors are real probability vectors** `q : ℕ → ℝ`, `q ≥ 0`, `HasSum q 1`, with the mean
  `HasSum (fun n => n * q n) m`; the entropy is `∑' n, negMulLog (q n)`, its summability proved.
* **The route** is Gibbs' inequality (`Real.tsum_negMulLog_le_neg_tsum_mul_log`) against the
  geometric law, whose logarithm `n log (1 - p) + log p` is affine in `n`.

## Scope

Laws on `ℕ` only, with a finite mean; no statement is made about laws with an infinite mean or about
the parameter `p = 0`, and the entropy statements exclude `p = 1`, the Dirac law at `0`. The closed
form needs `m > 0`.

## References

* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley, 2006,
  Theorem 12.1.1 and Problem 12.2 (the geometric law is the maximum-entropy law on `ℕ` at a fixed
  mean).

## Tags

maximum entropy, geometric distribution, Gibbs inequality, entropy
-/

@[expose] public section

open MeasureTheory Real unitInterval

namespace ProbabilityTheory

variable {p : unitInterval}

/-- The point masses of the geometric law with success probability `p ≠ 0` form a probability
vector. -/
lemma hasSum_geometricMeasure_real (h0 : p ≠ 0) :
    HasSum (fun n : ℕ => (geometricMeasure p).real {n}) 1 := by
  simp_rw [geometricMeasure_real_singleton h0]
  exact hasSum_one_geometricMeasure h0

/-- The logarithm of a geometric point mass is affine in the index. Here the success probability `p`
is in `(0, 1)`. -/
lemma log_geometricMeasure_real_singleton (h0 : p ≠ 0) (h1 : p ≠ 1) (n : ℕ) :
    log ((geometricMeasure p).real {n}) = n * log (1 - p) + log p := by
  have hp0 : (0 : ℝ) < p := lt_of_le_of_ne p.2.1 (fun h => h0 (Subtype.ext h.symm))
  have hp1 : (p : ℝ) < 1 := lt_of_le_of_ne p.2.2 (fun h => h1 (Subtype.ext h))
  rw [geometricMeasure_real_singleton h0, log_mul (pow_ne_zero n (by linarith)) hp0.ne',
    log_pow]

/-- **The mean of the geometric law** with success probability `p ≠ 0` is `(1 - p) / p`. -/
theorem hasSum_mul_geometricMeasure_real (h0 : p ≠ 0) :
    HasSum (fun n : ℕ => n * (geometricMeasure p).real {n}) ((1 - p) / p) := by
  have hp0 : (0 : ℝ) < p := lt_of_le_of_ne p.2.1 (fun h => h0 (Subtype.ext h.symm))
  have hnorm : ‖(1 - p : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [p.2.2])]
    linarith
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).mul_right (p : ℝ)
  have hval : (1 - p : ℝ) / (1 - (1 - p)) ^ 2 * p = (1 - p) / p := by
    rw [sub_sub_cancel]
    field_simp
  rw [hval] at h
  have e : (fun n : ℕ => n * (geometricMeasure p).real {n}) =
      fun n : ℕ => n * (1 - p : ℝ) ^ n * p := by
    funext n
    rw [geometricMeasure_real_singleton h0]
    ring
  rw [e]
  exact h

/-- **The entropy of the geometric law** with success probability `p ∈ (0, 1)` is
`-log p - ((1 - p) / p) log (1 - p)`. -/
theorem hasSum_negMulLog_geometricMeasure_real (h0 : p ≠ 0) (h1 : p ≠ 1) :
    HasSum (fun n : ℕ => negMulLog ((geometricMeasure p).real {n}))
      (-log p - (1 - p) / p * log (1 - p)) := by
  have h := ((hasSum_geometricMeasure_real h0).mul_left (-log p)).add
    ((hasSum_mul_geometricMeasure_real h0).mul_left (-log (1 - p)))
  rw [show -log p - (1 - p) / p * log (1 - p) =
    -log (p : ℝ) * 1 + -log (1 - p : ℝ) * ((1 - p) / p) by ring]
  have e : (fun n : ℕ => negMulLog ((geometricMeasure p).real {n})) = fun n : ℕ =>
      -log (p : ℝ) * (geometricMeasure p).real {n} +
        -log (1 - p : ℝ) * (n * (geometricMeasure p).real {n}) := by
    funext n
    rw [negMulLog, log_geometricMeasure_real_singleton h0 h1]
    ring
  rw [e]
  exact h

variable {q : ℕ → ℝ} {m : ℝ}

/-- For a probability vector `q` of mean `m` and the geometric law `g`,
`Σ_n q_n log g_n = m log (1 - p) + log p`: the negative of the cross entropy. Here the success
probability `p` is in `(0, 1)`. -/
lemma hasSum_mul_log_geometricMeasure_real (h0 : p ≠ 0) (h1 : p ≠ 1) (hq : HasSum q 1)
    (hmean : HasSum (fun n : ℕ => n * q n) m) :
    HasSum (fun n => q n * log ((geometricMeasure p).real {n})) (m * log (1 - p) + log p) := by
  have h := (hmean.mul_right (log (1 - p : ℝ))).add (hq.mul_right (log (p : ℝ)))
  rw [one_mul] at h
  have e : (fun n => q n * log ((geometricMeasure p).real {n})) =
      fun n : ℕ => n * q n * log (1 - p : ℝ) + q n * log (p : ℝ) := by
    funext n
    rw [log_geometricMeasure_real_singleton h0 h1]
    ring
  rw [e]
  exact h

/-- **The family of entropy bounds.** For every success probability `p ∈ (0, 1)`, a probability
vector on `ℕ` of mean `m` has entropy at most `-log p - m log (1 - p)`. -/
theorem tsum_negMulLog_le_neg_log_sub_mul_log (h0 : p ≠ 0) (h1 : p ≠ 1) (hq0 : ∀ n, 0 ≤ q n)
    (hq : HasSum q 1) (hmean : HasSum (fun n : ℕ => n * q n) m) :
    ∑' n, negMulLog (q n) ≤ -log p - m * log (1 - p) := by
  have hlog := hasSum_mul_log_geometricMeasure_real h0 h1 hq hmean
  have h := tsum_negMulLog_le_neg_tsum_mul_log hq0 hq (geometricMeasure_real_singleton_pos h0 h1)
    (hasSum_geometricMeasure_real h0) hlog.summable
  rw [hlog.tsum_eq] at h
  linarith

/-- **Finite mean, finite entropy.** A probability vector on `ℕ` with a finite mean has a
convergent entropy series. -/
theorem summable_negMulLog_of_hasSum_mul (hq0 : ∀ n, 0 ≤ q n) (hq : HasSum q 1)
    (hmean : HasSum (fun n : ℕ => n * q n) m) : Summable fun n => negMulLog (q n) := by
  set p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have h0 : p ≠ 0 := fun h => by
    have := congrArg Subtype.val h
    norm_num [p] at this
  have h1 : p ≠ 1 := fun h => by
    have := congrArg Subtype.val h
    norm_num [p] at this
  exact summable_negMulLog_of_summable_mul_log hq0 hq (geometricMeasure_real_singleton_pos h0 h1)
    (hasSum_geometricMeasure_real h0) (hasSum_mul_log_geometricMeasure_real h0 h1 hq hmean).summable

/-- **Maximum entropy.** A probability vector on `ℕ` with the mean `(1 - p) / p` of the geometric
law has entropy at most that of the geometric law. Here the success probability `p` is in `(0, 1)`.
-/
theorem tsum_negMulLog_le_geometricMeasure_real (h0 : p ≠ 0) (h1 : p ≠ 1) (hq0 : ∀ n, 0 ≤ q n)
    (hq : HasSum q 1) (hmean : HasSum (fun n : ℕ => n * q n) ((1 - p) / p)) :
    ∑' n, negMulLog (q n) ≤ ∑' n, negMulLog ((geometricMeasure p).real {n}) := by
  rw [(hasSum_negMulLog_geometricMeasure_real h0 h1).tsum_eq]
  exact tsum_negMulLog_le_neg_log_sub_mul_log h0 h1 hq0 hq hmean

/-- **The maximiser is unique.** A probability vector on `ℕ` with the mean of the geometric law has
the entropy of the geometric law exactly when it is the geometric law. Here the success probability
`p` is in `(0, 1)`. -/
theorem tsum_negMulLog_eq_geometricMeasure_real_iff (h0 : p ≠ 0) (h1 : p ≠ 1)
    (hq0 : ∀ n, 0 ≤ q n) (hq : HasSum q 1) (hmean : HasSum (fun n : ℕ => n * q n) ((1 - p) / p)) :
    ∑' n, negMulLog (q n) = ∑' n, negMulLog ((geometricMeasure p).real {n}) ↔
      q = fun n => (geometricMeasure p).real {n} := by
  have hlog := hasSum_mul_log_geometricMeasure_real h0 h1 hq hmean
  have h := tsum_negMulLog_eq_neg_tsum_mul_log_iff hq0 hq
    (geometricMeasure_real_singleton_pos h0 h1) (hasSum_geometricMeasure_real h0) hlog.summable
  rw [hlog.tsum_eq, (hasSum_negMulLog_geometricMeasure_real h0 h1).tsum_eq] at *
  rw [← h]
  constructor <;> intro e <;> linarith

/-- **The closed form.** A probability vector on `ℕ` of mean `m > 0` has entropy at most
`(1 + m) log (1 + m) - m log m`, the entropy of the geometric law of mean `m`. -/
theorem tsum_negMulLog_le_of_hasSum_mul (hm : 0 < m) (hq0 : ∀ n, 0 ≤ q n) (hq : HasSum q 1)
    (hmean : HasSum (fun n : ℕ => n * q n) m) :
    ∑' n, negMulLog (q n) ≤ (1 + m) * log (1 + m) - m * log m := by
  have hm1 : (0 : ℝ) < 1 + m := by linarith
  set p : unitInterval := ⟨1 / (1 + m), by positivity, by
    rw [div_le_one hm1]; linarith⟩
  have hpv : (p : ℝ) = 1 / (1 + m) := rfl
  have h0 : p ≠ 0 := fun h => by
    have := congrArg Subtype.val h
    rw [hpv] at this
    simp at this
    linarith
  have h1 : p ≠ 1 := fun h => by
    have := congrArg Subtype.val h
    rw [hpv] at this
    simp at this
    linarith
  refine (tsum_negMulLog_le_neg_log_sub_mul_log h0 h1 hq0 hq hmean).trans (le_of_eq ?_)
  rw [hpv, show (1 : ℝ) - 1 / (1 + m) = m / (1 + m) by field_simp; ring, one_div, log_inv,
    log_div hm.ne' hm1.ne']
  ring

end ProbabilityTheory
