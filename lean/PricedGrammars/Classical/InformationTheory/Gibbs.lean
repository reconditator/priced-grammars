/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Star.Real

/-!
# Gibbs' inequality for real probability vectors

For a probability vector `q` and a strictly positive probability vector `p` on an arbitrary index
type, **Gibbs' inequality** says that the entropy `H(q) = Σ -q_i log q_i` is at most the cross
entropy `-Σ q_i log p_i`, with equality exactly when `q = p`. Its two standard consequences are
proved alongside it:

* the **finite log-sum-exp duality**: for positive masses `b` on a finite set,
  `H(q) + Σ q_i log b_i ≤ log Σ b_i`, with equality exactly at `q = b / Σ b`;
* the **maximum-entropy principle for an exponential family**: for a real statistic `Γ` and a
  real `θ` with `Z = Σ e^{-θΓ_i}` convergent, every probability vector of mean `c` has entropy at
  most `θ c + log Z`, with equality exactly at the Gibbs law `e^{-θΓ}/Z`, whose entropy is
  `θ c_θ + log Z` at its own mean `c_θ`.

All three rest on the pointwise inequality `-x log x ≤ y - x - x log y` (`x ≥ 0`, `y > 0`),
strict unless `x = y`.

## Main results

* `Real.negMulLog_le_sub_sub_mul_log`, `Real.negMulLog_lt_sub_sub_mul_log` — pointwise Gibbs, and
  its strict form off `x = y`.
* `Real.negMulLog_add_lt_add_negMulLog` — strict subadditivity of `negMulLog` on positive reals.
* `Real.sum_negMulLog_add_sum_mul_log_le`, `Real.sum_negMulLog_add_sum_mul_log_lt`,
  `Real.sum_negMulLog_add_sum_mul_log_eq_iff` — the finite log-sum-exp bound on a `Finset`, its
  strict form and its equality case.
* `Real.sum_mul_log_div_sum_sub_nonneg_and_eq` — Gibbs' inequality for counts: for a strictly
  positive probability vector `q` and counts `N ≥ 0` of positive total `S` on a finite type,
  `Σ_i N_i·(log(N_i/S) − log q_i) ≥ 0`, with equality only at `q = N/S`.
* `Real.sum_mul_log_div_sum_sub_log_nonneg`, `Real.eq_div_sum_of_prod_rpow_eq` — Gibbs' inequality
  for counts against a subprobability row positive where the counts are, and its equality case for
  a probability row with zero counts allowed (`0^0 = 1`).
* `Real.sum_mul_inv_mul_sub_le_sum_mul_log_sub` — for weights `N ≥ 0`, the log-ratio
  `Σ_i N_i·(ln a_i − ln b_i)` is at least `Σ_i N_i·a_i⁻¹·(a_i − b_i)`.
* `Real.eq_div_sum_of_sum_sum_mul_log_div_sum_sub_log_nonpos` — the equality case of Gibbs'
  inequality for counts over finitely many blocks.
* `Real.continuousAt_sum_mul_log_div_sum_sub_log` — the count Gibbs gap is continuous where the
  total count and every entry of the comparison row are nonzero.
* `Real.summable_negMulLog_of_summable_mul_log`, `Real.tsum_negMulLog_le_neg_tsum_mul_log`,
  `Real.tsum_negMulLog_eq_neg_tsum_mul_log_iff` — Gibbs' inequality on an arbitrary index type,
  where the cross-entropy series converges: the entropy series converges, it is at most the cross
  entropy, with equality iff `q = p`.
* `Real.tsum_exp_neg_mul_pos`, `Real.exp_neg_mul_div_tsum_pos`, `Real.hasSum_exp_neg_mul_div_tsum`
  — the partition sum is positive and the Gibbs law is a strictly positive probability vector.
* `Real.hasSum_negMulLog_exp_neg_mul_div_tsum` — the entropy of the Gibbs law.
* `Real.summable_negMulLog_of_summable_exp_neg_mul`, `Real.tsum_negMulLog_le_mul_add_log_tsum_exp`,
  `Real.tsum_negMulLog_eq_mul_add_log_tsum_exp_iff` — the maximum-entropy principle at a fixed
  mean, with its equality case.

## Modeling decisions

* **Probability vectors are real functions.** A probability vector is `q : ι → ℝ` with `q ≥ 0` and
  `HasSum q 1`; a mean is a `HasSum`; the entropy is `∑' i, negMulLog (q i)`, and each statement
  that reads it has a companion proving its `Summable` under the same hypotheses, so no junk value
  of `tsum` is read.
* **No countability is assumed.** Summable real families have countable support, so the countable
  statements hold on every index type.
* **The finite statements are on a `Finset`**, with hypotheses only on its members; the full
  `Fintype` form is the case `s = Finset.univ`.
* **The partition sum** is the real `∑' i, exp (-(θ * Γ i))` with its convergence a hypothesis.

## Scope

The comparison law `p` must be strictly positive everywhere, and the cross-entropy series
`Σ q_i log p_i` must converge (it is a hypothesis of the countable form, automatic in the
exponential-family form from the mean). No discrete `entropy` definition and no bridge to
`InformationTheory.klDiv` are given here. The equality clauses of the two countable forms are
equalities of functions.

## References

* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley, 2006,
  Theorem 2.6.3 (information inequality), Theorem 12.1.1 (maximum entropy).
* S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  Example 3.25 (log-sum-exp and negative entropy are conjugate).

## Tags

Gibbs inequality, information inequality, maximum entropy, exponential family, log-sum-exp
-/

@[expose] public section

open scoped BigOperators

namespace Real

variable {ι : Type*}

/-! ### Pointwise Gibbs -/

/-- **Pointwise Gibbs.** `-x log x ≤ y - x - x log y` for `x ≥ 0` and `y > 0`: this is
`log t ≤ t - 1` at `t = y / x`, scaled by `x`. -/
theorem negMulLog_le_sub_sub_mul_log {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    negMulLog x ≤ y - x - x * log y := by
  rcases eq_or_lt_of_le hx with h0 | hx'
  · rw [← h0]
    simp only [negMulLog_zero, sub_zero, zero_mul]
    exact hy.le
  · have hlog : log (y / x) ≤ y / x - 1 := log_le_sub_one_of_pos (div_pos hy hx')
    rw [log_div hy.ne' hx'.ne'] at hlog
    have hmul : x * (log y - log x) ≤ x * (y / x - 1) := mul_le_mul_of_nonneg_left hlog hx'.le
    have hxy : x * (y / x - 1) = y - x := by field_simp
    rw [hxy] at hmul
    simp only [negMulLog]
    nlinarith [hmul]

/-- **Pointwise Gibbs, strictly.** For `x ≥ 0` and `y > 0` with `x ≠ y`,
`-x log x < y - x - x log y`. -/
theorem negMulLog_lt_sub_sub_mul_log {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hxy : x ≠ y) :
    negMulLog x < y - x - x * log y := by
  rcases eq_or_lt_of_le hx with h0 | hx'
  · rw [← h0]
    simp only [negMulLog_zero, sub_zero, zero_mul]
    exact hy
  · have hne : y / x ≠ 1 := by
      intro h
      exact hxy (by field_simp at h; linarith)
    have hlog : log (y / x) < y / x - 1 := log_lt_sub_one_of_pos (div_pos hy hx') hne
    rw [log_div hy.ne' hx'.ne'] at hlog
    have hmul : x * (log y - log x) < x * (y / x - 1) := mul_lt_mul_of_pos_left hlog hx'
    have hxy2 : x * (y / x - 1) = y - x := by field_simp
    rw [hxy2] at hmul
    simp only [negMulLog]
    nlinarith [hmul]

/-- **Strict subadditivity of `negMulLog`** on positive reals:
`negMulLog (a + b) < negMulLog a + negMulLog b`. -/
theorem negMulLog_add_lt_add_negMulLog {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    negMulLog (a + b) < negMulLog a + negMulLog b := by
  have h1 : log a < log (a + b) := log_lt_log ha (by linarith)
  have h2 : log b < log (a + b) := log_lt_log hb (by linarith)
  have h3 : a * log a < a * log (a + b) := by nlinarith
  have h4 : b * log b < b * log (a + b) := by nlinarith
  simp only [negMulLog]
  nlinarith

/-! ### The finite log-sum-exp bound -/

section Finite

variable {s : Finset ι} {q b : ι → ℝ}

/-- The finite sum `Σ_{i ∈ s} (b_i / B - q_i - q_i log (b_i / B))` with `B = Σ b` and `Σ q = 1`,
rewritten as `log B - Σ q_i log b_i`. Here every `b_i` on `s` is positive, and so is the total `B`.
-/
lemma sum_sub_sub_mul_log_div (hq1 : ∑ i ∈ s, q i = 1) (hb : ∀ i ∈ s, 0 < b i)
    (hB : 0 < ∑ i ∈ s, b i) :
    ∑ i ∈ s, (b i / ∑ j ∈ s, b j - q i - q i * log (b i / ∑ j ∈ s, b j)) =
      log (∑ i ∈ s, b i) - ∑ i ∈ s, q i * log (b i) := by
  have hexp : ∀ i ∈ s, b i / ∑ j ∈ s, b j - q i - q i * log (b i / ∑ j ∈ s, b j) =
      b i / ∑ j ∈ s, b j - q i - q i * log (b i) + q i * log (∑ j ∈ s, b j) := by
    intro i hi
    rw [log_div (hb i hi).ne' hB.ne']
    ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, ← Finset.sum_div, div_self hB.ne', ← Finset.sum_mul, hq1]
  ring

/-- **The finite log-sum-exp bound.** For a probability vector `q` on a finite set `s` and
positive masses `b` on `s`, `Σ -q_i log q_i + Σ q_i log b_i ≤ log Σ b_i`. -/
theorem sum_negMulLog_add_sum_mul_log_le (hq0 : ∀ i ∈ s, 0 ≤ q i) (hq1 : ∑ i ∈ s, q i = 1)
    (hb : ∀ i ∈ s, 0 < b i) :
    ∑ i ∈ s, negMulLog (q i) + ∑ i ∈ s, q i * log (b i) ≤ log (∑ i ∈ s, b i) := by
  have hne : s.Nonempty := Finset.nonempty_of_sum_ne_zero (by rw [hq1]; exact one_ne_zero)
  have hB : 0 < ∑ i ∈ s, b i := Finset.sum_pos hb hne
  have hsum := Finset.sum_le_sum fun i hi =>
    negMulLog_le_sub_sub_mul_log (hq0 i hi) (div_pos (hb i hi) hB)
  rw [sum_sub_sub_mul_log_div hq1 hb hB] at hsum
  linarith

/-- **The finite log-sum-exp bound is strict** at a probability vector that differs from the
normalised masses `b / Σ b` at one point of `s`. Here the masses `b` are positive on `s`. -/
theorem sum_negMulLog_add_sum_mul_log_lt (hq0 : ∀ i ∈ s, 0 ≤ q i) (hq1 : ∑ i ∈ s, q i = 1)
    (hb : ∀ i ∈ s, 0 < b i) {i₀ : ι} (hi₀s : i₀ ∈ s) (hi₀ : q i₀ ≠ b i₀ / ∑ j ∈ s, b j) :
    ∑ i ∈ s, negMulLog (q i) + ∑ i ∈ s, q i * log (b i) < log (∑ i ∈ s, b i) := by
  have hB : 0 < ∑ i ∈ s, b i := Finset.sum_pos hb ⟨i₀, hi₀s⟩
  have hsum := Finset.sum_lt_sum
    (fun i hi => negMulLog_le_sub_sub_mul_log (hq0 i hi) (div_pos (hb i hi) hB))
    ⟨i₀, hi₀s, negMulLog_lt_sub_sub_mul_log (hq0 i₀ hi₀s) (div_pos (hb i₀ hi₀s) hB) hi₀⟩
  rw [sum_sub_sub_mul_log_div hq1 hb hB] at hsum
  linarith

/-- **The equality case of the finite log-sum-exp bound**: a probability vector on `s` attains
`log Σ b_i` exactly when it is the normalised mass vector `b / Σ b` on `s`. Here the masses `b` are
positive on `s`. -/
theorem sum_negMulLog_add_sum_mul_log_eq_iff (hq0 : ∀ i ∈ s, 0 ≤ q i) (hq1 : ∑ i ∈ s, q i = 1)
    (hb : ∀ i ∈ s, 0 < b i) :
    ∑ i ∈ s, negMulLog (q i) + ∑ i ∈ s, q i * log (b i) = log (∑ i ∈ s, b i) ↔
      ∀ i ∈ s, q i = b i / ∑ j ∈ s, b j := by
  constructor
  · intro heq i hi
    by_contra hne
    exact (sum_negMulLog_add_sum_mul_log_lt hq0 hq1 hb hi hne).ne heq
  · intro hq
    have hne : s.Nonempty := Finset.nonempty_of_sum_ne_zero (by rw [hq1]; exact one_ne_zero)
    have hB : 0 < ∑ i ∈ s, b i := Finset.sum_pos hb hne
    have hterm : ∀ i ∈ s, negMulLog (q i) = -(q i * log (b i)) + q i * log (∑ j ∈ s, b j) := by
      intro i hi
      rw [negMulLog, hq i hi, log_div (hb i hi).ne' hB.ne', ← hq i hi]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hq1, one_mul,
      Finset.sum_neg_distrib]
    ring

end Finite

/-- **Gibbs' inequality for counts, with its equality case**: for a strictly positive probability
vector `q` and counts `N ≥ 0` of positive total `S` on a finite type,
`Σ_i N_i·(log(N_i/S) − log q_i) ≥ 0`, and the sum is zero only at the count ratio `q = N/S`. -/
theorem sum_mul_log_div_sum_sub_nonneg_and_eq [Fintype ι] {q N : ι → ℝ} (hq : ∀ i, 0 < q i)
    (hqs : ∑ i, q i = 1) (hN : ∀ i, 0 ≤ N i) (hS : 0 < ∑ j, N j) :
    0 ≤ ∑ i, N i * (log (N i / ∑ j, N j) - log (q i)) ∧
      (∑ i, N i * (log (N i / ∑ j, N j) - log (q i)) ≤ 0 → ∀ i, q i = N i / ∑ j, N j) := by
  set S := ∑ j, N j with hSdef
  have hN' : ∀ i, N i = S * (N i / S) := fun i => by field_simp
  have key : ∀ i, N i - S * q i ≤ N i * (Real.log (N i / S) - Real.log (q i)) := by
    intro i
    have h := Real.negMulLog_le_sub_sub_mul_log (div_nonneg (hN i) hS.le) (hq i)
    rw [Real.negMulLog] at h
    have h2 := mul_le_mul_of_nonneg_left h hS.le
    have e := hN' i
    set y := N i / S
    rw [e]
    nlinarith [h2]
  have hzero : ∑ i, (N i - S * q i) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hqs, mul_one, sub_self]
  refine ⟨hzero ▸ Finset.sum_le_sum fun i _ => key i, fun hle i₀ => ?_⟩
  by_contra hne
  have hstrict : N i₀ - S * q i₀ < N i₀ * (Real.log (N i₀ / S) - Real.log (q i₀)) := by
    have h := Real.negMulLog_lt_sub_sub_mul_log (div_nonneg (hN i₀) hS.le) (hq i₀)
      (fun h => hne h.symm)
    rw [Real.negMulLog] at h
    have h2 := mul_lt_mul_of_pos_left h hS
    have e := hN' i₀
    set y := N i₀ / S
    rw [e]
    nlinarith [h2]
  have hlt := Finset.sum_lt_sum (fun i _ => key i) ⟨i₀, Finset.mem_univ _, hstrict⟩
  linarith

/-- **Gibbs' inequality for counts against a subprobability row**: for nonnegative counts `N` and
a nonnegative row `q` of total at most one, positive wherever `N` is,
`Σ_i N_i·(ln(N_i/S) − ln q_i) ≥ 0` with `S = Σ N`. -/
theorem sum_mul_log_div_sum_sub_log_nonneg [Fintype ι] {q N : ι → ℝ}
    (hq : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i ≤ 1) (hN : ∀ i, 0 ≤ N i)
    (hpos : ∀ i, 0 < N i → 0 < q i) :
    0 ≤ ∑ i, N i * (Real.log (N i / ∑ j, N j) - Real.log (q i)) := by
  classical
  set S := ∑ j, N j with hSdef
  rcases (Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hN j).eq_or_lt with hS0 | hS
  · have hz : ∀ i, N i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hN j).1 hS0.symm i (Finset.mem_univ i)
    simp [hz]
  set s : Finset ι := Finset.univ.filter fun i => 0 < N i with hsdef
  have hmem : ∀ i, i ∈ s ↔ 0 < N i := fun i => by simp [hsdef]
  have hoff : ∀ i, i ∉ s → N i = 0 := fun i hi =>
    le_antisymm (not_lt.mp fun h => hi ((hmem i).2 h)) (hN i)
  have hrestrict : ∑ i, N i * (Real.log (N i / S) - Real.log (q i)) =
      ∑ i ∈ s, N i * (Real.log (N i / S) - Real.log (q i)) :=
    (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => by rw [hoff i hi, zero_mul]).symm
  have hSs : ∑ i ∈ s, N i = S :=
    Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hoff i hi
  have hq1' : ∑ i ∈ s, N i / S = 1 := by rw [← Finset.sum_div, hSs, div_self hS.ne']
  have hbound := Real.sum_negMulLog_add_sum_mul_log_le (s := s)
    (fun i hi => div_nonneg (hN i) hS.le) hq1' fun i hi => hpos i ((hmem i).1 hi)
  have hqs_le : ∑ i ∈ s, q i ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun i _ _ => hq i).trans hq1
  have hlog : Real.log (∑ i ∈ s, q i) ≤ 0 :=
    Real.log_nonpos (Finset.sum_nonneg fun i _ => hq i) hqs_le
  have hexpand : ∑ i ∈ s, N i * (Real.log (N i / S) - Real.log (q i)) =
      S * -(∑ i ∈ s, Real.negMulLog (N i / S) + ∑ i ∈ s, N i / S * Real.log (q i)) := by
    rw [neg_add, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Real.negMulLog]
    have hSne : S ≠ 0 := hS.ne'
    field_simp
    ring
  rw [hrestrict, hexpand]
  exact mul_nonneg hS.le (by linarith)

/-- **Gibbs' inequality for counts with zeros, its equality case**: a probability row `x` with
`Π_i x_i^{N_i} = Π_i (N_i/S)^{N_i}` for nonnegative counts `N` of positive total `S` is the count
ratio `N/S` (with `0^0 = 1`). -/
theorem eq_div_sum_of_prod_rpow_eq [Fintype ι] {x N : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hx1 : ∑ i, x i = 1) (hN : ∀ i, 0 ≤ N i) (hS : 0 < ∑ j, N j)
    (heq : ∏ i, x i ^ N i = ∏ i, (N i / ∑ j, N j) ^ N i) (i : ι) : x i = N i / ∑ j, N j := by
  classical
  set S := ∑ j, N j with hSdef
  set s : Finset ι := Finset.univ.filter fun i => 0 < N i with hsdef
  have hmem : ∀ i, i ∈ s ↔ 0 < N i := fun i => by simp [hsdef]
  have hoff : ∀ i, i ∉ s → N i = 0 := fun i hi =>
    le_antisymm (not_lt.mp fun h => hi ((hmem i).2 h)) (hN i)
  have hfac : ∀ y : ι → ℝ, ∏ i, y i ^ N i = ∏ i ∈ s, y i ^ N i := fun y =>
    (Finset.prod_subset (Finset.subset_univ s) fun i _ hi => by
      rw [hoff i hi, Real.rpow_zero]).symm
  have hqpos : ∀ i ∈ s, 0 < N i / S := fun i hi => div_pos ((hmem i).1 hi) hS
  have hRpos : 0 < ∏ i, (N i / S) ^ N i := by
    rw [hfac]
    exact Finset.prod_pos fun i hi => Real.rpow_pos_of_pos (hqpos i hi) _
  have hxpos : ∀ i ∈ s, 0 < x i := by
    intro i hi
    by_contra hle
    have h0 : x i = 0 := le_antisymm (not_lt.mp hle) (hx i)
    have hL : ∏ j, x j ^ N j = 0 := Finset.prod_eq_zero (Finset.mem_univ i)
      (by rw [h0, Real.zero_rpow ((hmem i).1 hi).ne'])
    rw [hL] at heq
    exact hRpos.ne' heq.symm
  have hlog : ∑ i ∈ s, N i * Real.log (x i) = ∑ i ∈ s, N i * Real.log (N i / S) := by
    have h1 := congrArg Real.log heq
    rw [hfac x, hfac (fun i => N i / S),
      Real.log_prod (fun i hi => (Real.rpow_pos_of_pos (hxpos i hi) _).ne'),
      Real.log_prod (fun i hi => (Real.rpow_pos_of_pos (hqpos i hi) _).ne')] at h1
    rw [Finset.sum_congr rfl fun i hi => (Real.log_rpow (hxpos i hi) (N i)).symm,
      Finset.sum_congr rfl fun i hi => (Real.log_rpow (hqpos i hi) (N i)).symm]
    exact h1
  have hSs : ∑ i ∈ s, N i = S :=
    Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hoff i hi
  have hq1 : ∑ i ∈ s, N i / S = 1 := by rw [← Finset.sum_div, hSs, div_self hS.ne']
  have hqlog : ∑ i ∈ s, N i / S * Real.log (x i) = -∑ i ∈ s, Real.negMulLog (N i / S) := by
    simp only [Real.negMulLog, neg_mul, Finset.sum_neg_distrib, neg_neg]
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, hlog]
  have hbound := Real.sum_negMulLog_add_sum_mul_log_le (s := s) (fun i hi => (hqpos i hi).le) hq1
    hxpos
  rw [hqlog, add_neg_cancel] at hbound
  have hxs_le : ∑ i ∈ s, x i ≤ 1 :=
    hx1 ▸ Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun i _ _ => hx i
  have hne : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hSs
    exact hS.ne' hSs.symm
  have hxs_pos : 0 < ∑ i ∈ s, x i := Finset.sum_pos hxpos hne
  have hxs : ∑ i ∈ s, x i = 1 :=
    le_antisymm hxs_le ((Real.log_nonneg_iff hxs_pos).1 hbound)
  have hall : ∀ i ∈ s, N i / S = x i / ∑ j ∈ s, x j := by
    refine (Real.sum_negMulLog_add_sum_mul_log_eq_iff (fun i hi => (hqpos i hi).le) hq1
      hxpos).1 ?_
    rw [hqlog, add_neg_cancel, hxs, Real.log_one]
  by_cases hi : i ∈ s
  · rw [hall i hi, hxs, div_one]
  · rw [hoff i hi, zero_div]
    have hsplit := Finset.sum_add_sum_compl s x
    rw [hxs, hx1] at hsplit
    have hc : ∑ j ∈ sᶜ, x j = 0 := by linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hx j).1 hc i (Finset.mem_compl.2 hi)

/-- **The log-ratio bracket from below.** For weights `N ≥ 0` and tables `a`, `b` positive wherever
`N` is, `Σ_i N_i·a_i⁻¹·(a_i − b_i) ≤ Σ_i N_i·(ln a_i − ln b_i)`. -/
theorem sum_mul_inv_mul_sub_le_sum_mul_log_sub {ι : Type*} [Fintype ι]
    {N a b : ι → ℝ} (hN : ∀ i, 0 ≤ N i) (ha : ∀ i, 0 < N i → 0 < a i)
    (hb : ∀ i, 0 < N i → 0 < b i) :
    ∑ i, N i * ((a i)⁻¹ * (a i - b i)) ≤ ∑ i, N i * (Real.log (a i) - Real.log (b i)) := by
  refine Finset.sum_le_sum fun i _ => ?_
  rcases (hN i).eq_or_lt with h | h
  · rw [← h, zero_mul, zero_mul]
  · refine mul_le_mul_of_nonneg_left ?_ h.le
    have ha' := ha i h
    have hb' := hb i h
    have hlog := Real.log_le_sub_one_of_pos (div_pos hb' ha')
    rw [Real.log_div hb'.ne' ha'.ne'] at hlog
    have : (a i)⁻¹ * (a i - b i) = 1 - b i / a i := by
      field_simp
    linarith

/-- **The Gibbs equality case over finitely many blocks.** For weights `q_R` positive and summing
to one and counts `N_R ≥ 0`, if the summed gap `Σ_R Σ_p N_R(p)·(ln(N_R(p)/Σ N_R) − ln q_R(p))` is
not positive, then `q_R(p) = N_R(p)/Σ N_R` in every block `R` with `Σ N_R > 0`. -/
theorem eq_div_sum_of_sum_sum_mul_log_div_sum_sub_log_nonpos {ρ : Type*} [Fintype ρ]
    {κ : ρ → Type*} [∀ R, Fintype (κ R)] {q N : (R : ρ) → κ R → ℝ} (hq : ∀ R p, 0 < q R p)
    (hq1 : ∀ R, ∑ p, q R p = 1) (hN : ∀ R p, 0 ≤ N R p)
    (h : ∑ R, ∑ p, N R p * (Real.log (N R p / ∑ r, N R r) - Real.log (q R p)) ≤ 0)
    {R : ρ} (hR : 0 < ∑ p, N R p) (p : κ R) : q R p = N R p / ∑ r, N R r := by
  have hnn : ∀ R, 0 ≤ ∑ p, N R p * (Real.log (N R p / ∑ r, N R r) - Real.log (q R p)) := by
    intro R
    rcases (Finset.sum_nonneg (s := Finset.univ) fun p _ => hN R p).lt_or_eq with h | h
    · exact (Real.sum_mul_log_div_sum_sub_nonneg_and_eq (hq R) (hq1 R) (hN R) h).1
    · have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun p _ => hN R p).1 h.symm
      exact (Finset.sum_eq_zero fun p hp => by rw [h0 p hp, zero_mul]).ge
  exact (Real.sum_mul_log_div_sum_sub_nonneg_and_eq (hq R) (hq1 R) (hN R) hR).2
    ((Finset.single_le_sum (fun R _ => hnn R) (Finset.mem_univ R)).trans h) p

/-- **The count Gibbs gap is continuous.** For finitely many real functions `N p`, `Q p` continuous
at `x` with `Σ_p N_p(x) ≠ 0` and every `Q_p(x) ≠ 0`, the gap
`Σ_p N_p·(ln(N_p/Σ_q N_q) − ln Q_p)` is continuous at `x`; individual `N_p(x)` may vanish. -/
theorem continuousAt_sum_mul_log_div_sum_sub_log {X ι : Type*} [TopologicalSpace X]
    [Fintype ι] {N Q : ι → X → ℝ} {x : X} (hN : ∀ p, ContinuousAt (N p) x)
    (hQ : ∀ p, ContinuousAt (Q p) x) (hS : ∑ p, N p x ≠ 0) (hQ0 : ∀ p, Q p x ≠ 0) :
    ContinuousAt (fun y => ∑ p, N p y *
      (Real.log (N p y / ∑ q, N q y) - Real.log (Q p y))) x := by
  refine tendsto_finsetSum _ fun p _ => ?_
  have hsum : ContinuousAt (fun y => ∑ q, N q y) x := tendsto_finsetSum _ fun q _ => hN q
  have hc : ContinuousAt (fun y => N p y * Real.log (N p y) -
      N p y * Real.log (∑ q, N q y) - N p y * Real.log (Q p y)) x :=
    ((Real.continuous_mul_log.continuousAt.comp (hN p)).sub
      ((hN p).mul (hsum.log hS))).sub ((hN p).mul ((hQ p).log (hQ0 p)))
  refine hc.congr ?_
  filter_upwards [hsum.eventually_ne hS] with y hy
  rcases eq_or_ne (N p y) 0 with h | h
  · simp [h]
  · rw [Real.log_div h hy]
    ring

/-! ### Gibbs' inequality on an arbitrary index type -/

section Countable

variable {q p : ι → ℝ}

/-- For `q` and `p` that each sum to one with `Σ q_i log p_i` summable, the series
`p_i - q_i - q_i log p_i` has sum `-Σ q_i log p_i`; where `q ≥ 0` and `p > 0` it dominates the
entropy series of `q` termwise (`Real.negMulLog_le_sub_sub_mul_log`). -/
lemma hasSum_sub_sub_mul_log (hq : HasSum q 1) (hp : HasSum p 1)
    (hqp : Summable fun i => q i * log (p i)) :
    HasSum (fun i => p i - q i - q i * log (p i)) (-∑' i, q i * log (p i)) := by
  have h := (hp.sub hq).sub hqp.hasSum
  rwa [sub_self, zero_sub] at h

/-- **Gibbs' inequality, summability.** For probability vectors `q` and `p` with `p > 0` and
`Σ q_i log p_i` summable, the entropy series of `q` converges. -/
theorem summable_negMulLog_of_summable_mul_log (hq0 : ∀ i, 0 ≤ q i) (hq : HasSum q 1)
    (hp0 : ∀ i, 0 < p i) (hp : HasSum p 1) (hqp : Summable fun i => q i * log (p i)) :
    Summable fun i => negMulLog (q i) :=
  Summable.of_nonneg_of_le
    (fun i => negMulLog_nonneg (hq0 i) (le_hasSum hq i fun j _ => hq0 j))
    (fun i => negMulLog_le_sub_sub_mul_log (hq0 i) (hp0 i))
    (hasSum_sub_sub_mul_log hq hp hqp).summable

/-- **Gibbs' inequality.** For probability vectors `q` and `p` with `p > 0` and
`Σ q_i log p_i` summable, the entropy of `q` is at most the cross entropy `-Σ q_i log p_i`. -/
theorem tsum_negMulLog_le_neg_tsum_mul_log (hq0 : ∀ i, 0 ≤ q i) (hq : HasSum q 1)
    (hp0 : ∀ i, 0 < p i) (hp : HasSum p 1) (hqp : Summable fun i => q i * log (p i)) :
    ∑' i, negMulLog (q i) ≤ -∑' i, q i * log (p i) := by
  rw [← (hasSum_sub_sub_mul_log hq hp hqp).tsum_eq]
  exact (summable_negMulLog_of_summable_mul_log hq0 hq hp0 hp hqp).tsum_le_tsum
    (fun i => negMulLog_le_sub_sub_mul_log (hq0 i) (hp0 i))
    (hasSum_sub_sub_mul_log hq hp hqp).summable

/-- **The equality case of Gibbs' inequality.** For probability vectors `q` and `p` with `p > 0`
and `Σ q_i log p_i` summable, the entropy of `q` equals the cross entropy exactly when
`q = p`. -/
theorem tsum_negMulLog_eq_neg_tsum_mul_log_iff (hq0 : ∀ i, 0 ≤ q i) (hq : HasSum q 1)
    (hp0 : ∀ i, 0 < p i) (hp : HasSum p 1) (hqp : Summable fun i => q i * log (p i)) :
    ∑' i, negMulLog (q i) = -∑' i, q i * log (p i) ↔ q = p := by
  constructor
  · intro heq
    have hb := hasSum_sub_sub_mul_log hq hp hqp
    have hs := summable_negMulLog_of_summable_mul_log hq0 hq hp0 hp hqp
    have hgap : HasSum (fun i => p i - q i - q i * log (p i) - negMulLog (q i)) 0 := by
      have := hb.sub hs.hasSum
      rwa [heq, sub_self] at this
    have hzero := (hasSum_zero_iff_of_nonneg fun i =>
      sub_nonneg.2 (negMulLog_le_sub_sub_mul_log (hq0 i) (hp0 i))).1 hgap
    funext i
    by_contra hne
    have hlt := negMulLog_lt_sub_sub_mul_log (hq0 i) (hp0 i) hne
    have h0 := congrFun hzero i
    simp only [Pi.zero_apply] at h0
    linarith
  · rintro rfl
    rw [← tsum_neg]
    exact tsum_congr fun i => by rw [negMulLog, neg_mul]

end Countable

/-! ### The maximum-entropy principle for an exponential family -/

section ExponentialFamily

variable {Γ : ι → ℝ} {θ c : ℝ} {q : ι → ℝ}

/-- The partition sum `Σ e^{-θΓ_i}` is positive where it converges, on a nonempty index type. -/
theorem tsum_exp_neg_mul_pos [Nonempty ι] (hZ : Summable fun i => exp (-(θ * Γ i))) :
    0 < ∑' i, exp (-(θ * Γ i)) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact hZ.tsum_pos (fun j => (exp_pos _).le) i (exp_pos _)

/-- The Gibbs law `e^{-θΓ}/Z` is strictly positive. Here the partition sum `Z = Σ e^{-θΓ_i}`
converges. -/
theorem exp_neg_mul_div_tsum_pos [Nonempty ι] (hZ : Summable fun i => exp (-(θ * Γ i))) (i : ι) :
    0 < exp (-(θ * Γ i)) / ∑' j, exp (-(θ * Γ j)) :=
  div_pos (exp_pos _) (tsum_exp_neg_mul_pos hZ)

/-- The Gibbs law `e^{-θΓ}/Z` is a probability vector. Here the partition sum `Z = Σ e^{-θΓ_i}`
converges. -/
theorem hasSum_exp_neg_mul_div_tsum [Nonempty ι] (hZ : Summable fun i => exp (-(θ * Γ i))) :
    HasSum (fun i => exp (-(θ * Γ i)) / ∑' j, exp (-(θ * Γ j))) 1 := by
  have := hZ.hasSum.div_const (∑' j, exp (-(θ * Γ j)))
  rwa [div_self (tsum_exp_neg_mul_pos hZ).ne'] at this

/-- **The entropy of the Gibbs law.** If the Gibbs law `e^{-θΓ}/Z` has mean `c`, its entropy is
`θ c + log Z`. Here the partition sum `Z = Σ e^{-θΓ_i}` converges. -/
theorem hasSum_negMulLog_exp_neg_mul_div_tsum (hZ : Summable fun i => exp (-(θ * Γ i)))
    (hc : HasSum (fun i => exp (-(θ * Γ i)) / (∑' j, exp (-(θ * Γ j))) * Γ i) c) :
    HasSum (fun i => negMulLog (exp (-(θ * Γ i)) / ∑' j, exp (-(θ * Γ j))))
      (θ * c + log (∑' i, exp (-(θ * Γ i)))) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hc0 : c = 0 := hc.unique hasSum_empty
    simp [hc0, tsum_empty, hasSum_empty]
  set Z := ∑' i, exp (-(θ * Γ i)) with hZdef
  have hZpos : 0 < Z := tsum_exp_neg_mul_pos hZ
  have h := (hc.mul_left θ).add ((hasSum_exp_neg_mul_div_tsum hZ).mul_right (log Z))
  rw [show θ * c + log Z = θ * c + 1 * log Z by ring]
  have e : (fun i => negMulLog (exp (-(θ * Γ i)) / Z)) =
      fun i => θ * (exp (-(θ * Γ i)) / Z * Γ i) + exp (-(θ * Γ i)) / Z * log Z := by
    funext i
    rw [negMulLog, log_div (exp_pos _).ne' hZpos.ne', log_exp]
    ring
  rw [e]
  exact h

/-- At a convergent partition sum `Z = Σ e^{-θΓ_i}`, a vector `q` of total one and mean `c` has
cross entropy `θ c + log Z` against the Gibbs law. -/
lemma hasSum_mul_log_exp_neg_mul_div_tsum (hZ : Summable fun i => exp (-(θ * Γ i)))
    (hq : HasSum q 1) (hc : HasSum (fun i => q i * Γ i) c) :
    HasSum (fun i => q i * log (exp (-(θ * Γ i)) / ∑' j, exp (-(θ * Γ j))))
      (-(θ * c + log (∑' i, exp (-(θ * Γ i))))) := by
  have : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact zero_ne_one (hasSum_empty.unique hq)
  set Z := ∑' i, exp (-(θ * Γ i)) with hZdef
  have hZpos : 0 < Z := tsum_exp_neg_mul_pos hZ
  have h := (hc.mul_left (-θ)).sub (hq.mul_right (log Z))
  rw [show -(θ * c + log Z) = -θ * c - 1 * log Z by ring]
  have e : (fun i => q i * log (exp (-(θ * Γ i)) / Z)) =
      fun i => -θ * (q i * Γ i) - q i * log Z := by
    funext i
    rw [log_div (exp_pos _).ne' hZpos.ne', log_exp]
    ring
  rw [e]
  exact h

/-- **Maximum entropy at a fixed mean, summability.** At a convergent partition sum
`Z = Σ e^{-θΓ_i}`, every probability vector `q` of mean `Σ q_i Γ_i = c` has a convergent entropy
series. -/
theorem summable_negMulLog_of_summable_exp_neg_mul (hZ : Summable fun i => exp (-(θ * Γ i)))
    (hq0 : ∀ i, 0 ≤ q i) (hq : HasSum q 1) (hc : HasSum (fun i => q i * Γ i) c) :
    Summable fun i => negMulLog (q i) := by
  have : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact zero_ne_one (hasSum_empty.unique hq)
  exact summable_negMulLog_of_summable_mul_log hq0 hq (exp_neg_mul_div_tsum_pos hZ)
    (hasSum_exp_neg_mul_div_tsum hZ) (hasSum_mul_log_exp_neg_mul_div_tsum hZ hq hc).summable

/-- **Maximum entropy at a fixed mean.** At a convergent partition sum `Z = Σ e^{-θΓ_i}`, every
probability vector `q` of mean `Σ q_i Γ_i = c` has entropy at most `θ c + log Z`. -/
theorem tsum_negMulLog_le_mul_add_log_tsum_exp (hZ : Summable fun i => exp (-(θ * Γ i)))
    (hq0 : ∀ i, 0 ≤ q i) (hq : HasSum q 1) (hc : HasSum (fun i => q i * Γ i) c) :
    ∑' i, negMulLog (q i) ≤ θ * c + log (∑' i, exp (-(θ * Γ i))) := by
  have : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact zero_ne_one (hasSum_empty.unique hq)
  have hlog := hasSum_mul_log_exp_neg_mul_div_tsum hZ hq hc
  have h := tsum_negMulLog_le_neg_tsum_mul_log hq0 hq (exp_neg_mul_div_tsum_pos hZ)
    (hasSum_exp_neg_mul_div_tsum hZ) hlog.summable
  rwa [hlog.tsum_eq, neg_neg] at h

/-- **The equality case of maximum entropy at a fixed mean.** At a convergent partition sum, a
probability vector of mean `c` has entropy `θ c + log Z` exactly when it is the Gibbs law
`e^{-θΓ}/Z`. -/
theorem tsum_negMulLog_eq_mul_add_log_tsum_exp_iff (hZ : Summable fun i => exp (-(θ * Γ i)))
    (hq0 : ∀ i, 0 ≤ q i) (hq : HasSum q 1) (hc : HasSum (fun i => q i * Γ i) c) :
    ∑' i, negMulLog (q i) = θ * c + log (∑' i, exp (-(θ * Γ i))) ↔
      q = fun i => exp (-(θ * Γ i)) / ∑' j, exp (-(θ * Γ j)) := by
  have : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact zero_ne_one (hasSum_empty.unique hq)
  have hlog := hasSum_mul_log_exp_neg_mul_div_tsum hZ hq hc
  have h := tsum_negMulLog_eq_neg_tsum_mul_log_iff hq0 hq (exp_neg_mul_div_tsum_pos hZ)
    (hasSum_exp_neg_mul_div_tsum hZ) hlog.summable
  rwa [hlog.tsum_eq, neg_neg] at h

end ExponentialFamily

end Real
