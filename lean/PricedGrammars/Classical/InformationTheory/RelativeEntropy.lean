/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.InformationTheory.KullbackLeibler.KLFun

/-!
# Finite entropy and the Kullback–Leibler integrand

Two elementary layers of information theory, stated on bare real vectors. The first is the
entropy and cross entropy of a mass vector over a `Finset`, with Gibbs' inequality. The second
is the pointwise Kullback–Leibler integrand `a·ln(a/b) − a + b`, read in `ℝ≥0∞` so that its
boundary cases are explicit, with its nonnegativity and its equality case.

## Main definitions

* `InformationTheory.entropy`, `InformationTheory.crossEntropy` — `Σ_i −p_i·log p_i` and
  `Σ_i −p_i·log q_i` over an arbitrary `Finset` index.
* `InformationTheory.klTerm` — the integrand `a·ln(a/b) − a + b` in `ℝ≥0∞`: `ENNReal.ofReal b`
  at `a ≤ 0`, `⊤` at `a > 0 ≥ b`.

## Main results

* `InformationTheory.entropy_le_crossEntropy` — **Gibbs' inequality**, for a probability vector
  against a subprobability vector, with the support side condition that makes it true;
  `InformationTheory.mul_log_sub_le` is its pointwise form.
* `InformationTheory.continuous_entropy_univ` — the entropy of a vector on `Fin n` is continuous in
  the
  vector.
* `InformationTheory.klTerm_of_nonpos`, `InformationTheory.klTerm_of_pos_of_nonpos`,
  `InformationTheory.klTerm_of_pos` — the three cases of the integrand.
* `InformationTheory.sub_add_eq_mul_klFun` — on the interior the integrand is `b·klFun(a/b)`;
  `InformationTheory.sub_add_nonneg_of_pos`, `InformationTheory.sub_add_eq_zero_iff` — it is
  nonnegative there and vanishes only on the diagonal.
* `InformationTheory.klTerm_self_eq_zero`, `InformationTheory.klTerm_eq_zero_iff` — the
  equality case of the integrand (the strict Gibbs inequality, pointwise), for nonnegative
  arguments.

## Modeling decisions

* **Vectors, not laws.** `entropy` and `crossEntropy` take any real vector; normalisation and
  signs enter as hypotheses of the theorems that need them.
* **The support side condition is load-bearing.** `Real.log 0 = 0` in Lean, so an unguarded
  Gibbs inequality is false; `entropy_le_crossEntropy` assumes `q_i ≠ 0` wherever `p_i ≠ 0`.
* **Boundary values are explicit.** At `a ≤ 0` the integrand is `b` (read through
  `ENNReal.ofReal`, so `0` at a negative `b`), and at `a > 0, b ≤ 0` it is `⊤`.
* The declarations live in the namespace `InformationTheory`.

## Scope

Only finite sums and the pointwise integrand are treated: no countable entropy, no divergence of
two tables (that is `InformationTheory.discDiv`, in
`PricedGrammars.Classical.InformationTheory.DataProcessing`), and no strict form of
Gibbs' inequality for vectors here. The continuity statement is for the whole of `Fin n → ℝ`, with
no
normalisation.

## References

* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley, 2006

## Tags

entropy, cross-entropy, Gibbs inequality, Kullback–Leibler divergence
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology

namespace InformationTheory

/-! ### The Kullback–Leibler integrand -/

/-- **The Bregman integrand of the logarithm**, `a·ln(a/b) − a + b`, read in `ℝ≥0∞` with the two
boundary cases: at `a ≤ 0` the term is `ENNReal.ofReal b` (so `0` at a negative `b`), and at
`a > 0, b ≤ 0` it is `⊤`. It is nonnegative by construction and, for nonnegative arguments, vanishes
exactly on the diagonal (`klTerm_eq_zero_iff`). -/
noncomputable def klTerm (a b : ℝ) : ENNReal :=
  if a ≤ 0 then ENNReal.ofReal b
  else if b ≤ 0 then ⊤
  else ENNReal.ofReal (a * Real.log (a / b) - a + b)

/-- The integrand at a nonpositive first argument reads the second one: the
boundary case `a ≤ 0` of `klTerm`. -/
theorem klTerm_of_nonpos {a b : ℝ} (ha : a ≤ (0 : ℝ)) :
    InformationTheory.klTerm a b = ENNReal.ofReal b := by
  rw [klTerm, if_pos ha]

/-- The integrand is `⊤` at a positive first and a nonpositive second argument —
the "absolutely continuous or infinite" boundary case. -/
theorem klTerm_of_pos_of_nonpos {a b : ℝ} (ha : (0 : ℝ) < a) (hb : b ≤ (0 : ℝ)) :
    InformationTheory.klTerm a b = ⊤ := by
  rw [klTerm, if_neg (not_le.mpr ha), if_pos hb]

/-- On the interior `0 < a`, `0 < b` the integrand is the real formula
`a·ln(a/b) − a + b`. -/
theorem klTerm_of_pos {a b : ℝ} (ha : (0 : ℝ) < a) (hb : (0 : ℝ) < b) :
    InformationTheory.klTerm a b = ENNReal.ofReal (a * Real.log (a / b) - a
    + b) := by
  rw [klTerm, if_neg (not_le.mpr ha), if_neg (not_le.mpr hb)]

/-- For `b > 0` the integrand is mathlib's `klFun`, rescaled: `a·ln(a/b) − a + b = b·klFun(a/b)`.
Nonnegativity and the equality case are then `InformationTheory.klFun_nonneg` and
`InformationTheory.klFun_eq_zero_iff`, not rederived here. -/
theorem sub_add_eq_mul_klFun {a b : ℝ} (hb : (0 : ℝ) < b) : a * Real.log (a / b) -
    a + b = b * InformationTheory.klFun (a / b) := by
  rw [InformationTheory.klFun]
  field_simp
  ring

/-- The integrand is nonnegative as a real number at `a > 0`, `b > 0`: this is the pointwise Gibbs
inequality `a·ln(a/b) ≥ a − b`. -/
theorem sub_add_nonneg_of_pos {a b : ℝ} (ha : (0 : ℝ) < a) (hb : (0 : ℝ) < b) : (0
    : ℝ) ≤ a * Real.log (a / b) - a + b := by
  rw [sub_add_eq_mul_klFun hb]
  exact mul_nonneg hb.le (InformationTheory.klFun_nonneg (by positivity))

/-- For `a, b > 0` the real number `a·ln(a/b) − a + b` vanishes exactly when `a = b`. -/
theorem sub_add_eq_zero_iff {a b : ℝ} (ha : (0 : ℝ) < a) (hb : (0 : ℝ) < b) : a *
    Real.log (a / b) - a + b = (0 : ℝ) ↔ a = b := by
  rw [sub_add_eq_mul_klFun hb, mul_eq_zero]
  constructor
  · rintro (h | h)
    · exact absurd h (ne_of_gt hb)
    · have := (InformationTheory.klFun_eq_zero_iff (by positivity)).mp h
      field_simp at this
      linarith
  · rintro rfl
    right
    rw [div_self (ne_of_gt ha)]
    simp [InformationTheory.klFun]

/-- The integrand vanishes on the diagonal, for every nonnegative argument. -/
theorem klTerm_self_eq_zero {a : ℝ} (ha : (0 : ℝ) ≤ a) :
    InformationTheory.klTerm a a = (0 : ENNReal) := by
  rcases eq_or_lt_of_le ha with h | h
  · rw [klTerm_of_nonpos (le_of_eq h.symm), ← h, ENNReal.ofReal_zero]
  · rw [klTerm_of_pos h h, div_self (ne_of_gt h), Real.log_one, mul_zero]
    simp

/-- **The vanishing criterion, pointwise**: for `a, b ≥ 0` the integrand `klTerm a b` vanishes
exactly when `a = b`. -/
theorem klTerm_eq_zero_iff {a b : ℝ} (ha : (0 : ℝ) ≤ a) (hb : (0 : ℝ) ≤ b) :
    InformationTheory.klTerm a b = (0 : ENNReal) ↔ a = b := by
  constructor
  · intro h
    rcases eq_or_lt_of_le ha with hz | hpos
    · rw [klTerm_of_nonpos (le_of_eq hz.symm), ENNReal.ofReal_eq_zero] at h
      rw [← hz]
      exact (le_antisymm h hb).symm
    · rcases eq_or_lt_of_le hb with hbz | hbpos
      · rw [klTerm_of_pos_of_nonpos hpos (le_of_eq hbz.symm)] at h
        exact absurd h (by simp)
      · rw [klTerm_of_pos hpos hbpos, ENNReal.ofReal_eq_zero] at h
        have hge : 0 ≤ a * Real.log (a / b) - a + b := sub_add_nonneg_of_pos hpos hbpos
        exact (sub_add_eq_zero_iff hpos hbpos).mp (le_antisymm h hge)
  · rintro rfl
    exact klTerm_self_eq_zero ha

/-! ### Finite entropy and Gibbs' inequality -/

/-- The entropy of a mass vector over a finite index set. -/
noncomputable def entropy {ι : Type*} (τ : Finset ι) (p : ι → ℝ) : ℝ :=
  ∑ i ∈ τ, Real.negMulLog (p i)

/-- The cross entropy of a mass vector against another. A term with `q_i = 0` reads `0`. -/
noncomputable def crossEntropy {ι : Type*} (τ : Finset ι) (p q : ι → ℝ) : ℝ :=
  ∑ i ∈ τ, -(p i * Real.log (q i))

/-- The pointwise inequality behind Gibbs: for `p, q ≥ 0` with `q ≠ 0` where `p ≠ 0`,
`p·(log q − log p) ≤ q − p`. -/
theorem mul_log_sub_le {p q : ℝ} (hp : (0 : ℝ) ≤ p) (hq : (0 : ℝ) ≤ q)
    (hsupp : p ≠ (0 : ℝ) → q ≠ (0 : ℝ)) : p * (Real.log q - Real.log p) ≤ q - p := by
  rcases eq_or_lt_of_le hp with hp0 | hp0
  · rw [← hp0]
    simpa using hq
  · have hq0 : 0 < q := lt_of_le_of_ne hq (Ne.symm (hsupp hp0.ne'))
    have hlog : Real.log q - Real.log p = Real.log (q / p) := (Real.log_div hq0.ne' hp0.ne').symm
    have hle : Real.log (q / p) ≤ q / p - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hq0 hp0)
    rw [hlog]
    have := mul_le_mul_of_nonneg_left hle hp0.le
    calc p * Real.log (q / p) ≤ p * (q / p - 1) := this
      _ = q - p := by field_simp

/-- **Gibbs' inequality.** A probability vector has entropy at most its cross
entropy against any subprobability vector supported where it is. -/
theorem entropy_le_crossEntropy {ι : Type*} {τ : Finset ι} {p q : ι → ℝ}
    (hp : ∀ i ∈ τ, (0 : ℝ) ≤ p i) (hq : ∀ i ∈ τ, (0 : ℝ) ≤ q i) (hpsum : ∑ i ∈ τ, p i = (1 : ℝ))
    (hqsum : ∑ i ∈ τ, q i ≤ (1 : ℝ)) (hsupp : ∀ i ∈ τ, p i ≠ (0 : ℝ) → q i ≠ (0 : ℝ)) :
    InformationTheory.entropy τ p ≤
    InformationTheory.crossEntropy τ p q := by
  have hkey : ∑ i ∈ τ, (p i * Real.log (q i) - p i * Real.log (p i))
      ≤ ∑ i ∈ τ, (q i - p i) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have h := mul_log_sub_le (hp i hi) (hq i hi) (hsupp i hi)
    rw [mul_sub] at h
    exact h
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hpsum] at hkey
  have hE : entropy τ p + ∑ i ∈ τ, p i * Real.log (p i) = 0 := by
    rw [entropy, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ => by simp only [Real.negMulLog]; ring
  have hC : crossEntropy τ p q + ∑ i ∈ τ, p i * Real.log (q i) = 0 := by
    rw [crossEntropy, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ => by ring
  linarith

/-- The entropy of a vector on `Fin n` is continuous in the vector. -/
theorem continuous_entropy_univ (n : ℕ) :
    Continuous fun p : Fin n → ℝ => InformationTheory.entropy Finset.univ p := by
  refine continuous_finsetSum Finset.univ fun i _ => ?_
  exact Real.continuous_negMulLog.comp (continuous_apply i)

end InformationTheory
