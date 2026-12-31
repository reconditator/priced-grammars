/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Real.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.PSeries
import Mathlib.Probability.Moments.Basic

/-!
# A weighted strong law under uniform negligibility at rate `1/n`

With positive deterministic weights the relative *weighted* frequencies stay consistent
**provided the weights are uniformly negligible at rate `1/n`** —

`max_{i ≤ n} w_i / Σ_{i ≤ n} w_i = O(1/n)`

— and are independent of the samples they weigh. By Jamison, Orey and Pruitt (cited below, not
proved here) plain uniform negligibility (`max/Σ → 0`) does not suffice for the almost-sure
conclusion, and the sharp criterion is `N(x) := #{n : W_n/w_n < x} = O(x)`. The rate condition
above is a checkable hypothesis under which this file proves the strong law directly; its
relation to that criterion is not proved here.

This file proves the weighted strong law under that hypothesis.

## Main definitions

* `NegligibleRate w C` — the rate hypothesis
  `∀ n, ∀ i < n, n · w i ≤ C · Σ_{j < n} w j`, i.e. `max_{i<n} w_i / W_n ≤ C/n`,
  the rate condition with the implied constant named. The partial totals `W_n = Σ_{i<n} w_i` of
  the weight sequence are `Budget.spend`, defined here.
* `Budget.spend` — the partial sum of the first `n` terms of a real sequence.

## Main results

* `NegligibleRate.sum_sq_le` — `Σ_{i<n} w_i² ≤ C·W_n²/n`, the second-moment estimate behind
  the Chebyshev step.
* `NegligibleRate.wsum_sub_le` — the block estimate `W_N − W_M ≤ C·((N−M)/N)·W_N`, which is
  what makes the interpolation step work.
* `meas_ge_le` — Chebyshev for the weighted partial sum.
* `tendsto_div_wsum_of_monotone` — the **interpolation step**: for a monotone
  nonnegative numerator, convergence along the squares `(k+1)²` upgrades to
  convergence along all of `ℕ`. The square subsequence is dense enough that no
  `c ↓ 1` limit over geometric subsequences is needed.
* `ae_tendsto_weightedAverage_nonneg`, `ae_tendsto_weightedAverage` — **the weighted strong law**:
  for positive weights negligible at rate `1/n` and pairwise independent, identically distributed,
  square-integrable `X i`,

  `Σ_{i<n} w_i X_i / Σ_{i<n} w_i → 𝔼[X 0]` almost surely.

* `tendstoInMeasure_weightedAverage` — the weak law: convergence in probability, for positive
  weights whose squared-weight ratio `Σ w_i² / (Σ w_i)²` tends to zero.
* `ProbabilityTheory.measureReal_weightedSum_ge_le_of_expMoment` — a weighted Chernoff bound: for
  independent measurable `X_i` with `𝔼[exp(t₀ X_i)] ≤ m₀`, `t₀ > 0`, and weights in `[0, W]`,
  `W > 0`, on a finite index set, the weighted sum is at least `((m₀ − 1)/t₀ + c)·Σ w_i` with
  probability at most `exp(−(t₀ c/W)·Σ w_i)`.

## Modeling decisions

* **Pure probability.** The samples `X i` are real random variables on a probability space, and in
  the laws of large numbers the weights `w : ℕ → ℝ` are a deterministic sequence of strictly
  positive reals, hence independent of the samples.
* **The weight hypothesis of the strong law.** `ProbabilityTheory.NegligibleRate` with constant `C`
  bounds every one of the first `n` weights by `C/n` of their total `W_n`; it is a
  checkable condition, and the strong law is proved from it directly. The weak law
  `tendstoInMeasure_weightedAverage` asks only that the squared-weight ratio tend to zero.
* **The samples** of the laws of large numbers. Pairwise independent, identically distributed, and
  square-integrable.
* The partial sum `Budget.spend A n` sums the first `n` terms of an infinite real sequence,
  with no sign condition on the terms.

## Scope

The strong law here carries a **second-moment** hypothesis (`MemLp (X 0) 2 μ`), where finite first
moments would be the sharper ask. The second moment is what lets the Borel–Cantelli step run along
the *squares*; with first moments only, Etemadi's truncation forces a *geometric* subsequence
`⌊c^k⌋₊` and then a second limit `c ↓ 1` to interpolate, i.e. a `W_n`-denominator analogue of
mathlib's `tendsto_div_of_monotone_of_exists_subseq_tendsto_div` (which is stated for the
denominator `n` only). That analogue is not built here and nothing below claims it.

The Chernoff bound is a single-`n` tail bound with an exponential-moment hypothesis; it is not
used for the strong law. The weights are deterministic; random weights, even independent of the
samples, are not covered. Plain uniform negligibility (`max/Σ → 0`) is not claimed sufficient.

## Implementation notes

### The hypothesis

`NegligibleRate` with positive weights forces `1 ≤ C`; this is proved here rather than
assumed (`NegligibleRate.one_le`).

## References

* B. Jamison, S. Orey and W. Pruitt, *Convergence of weighted averages of independent random
  variables*, Z. Wahrscheinlichkeitstheorie verw. Gebiete 4 (1965), 40–44
* N. Etemadi, *An elementary proof of the strong law of large numbers*,
  Z. Wahrscheinlichkeitstheorie verw. Gebiete 55 (1981), 119–122

## Tags

strong law of large numbers, weighted average, Toeplitz, uniform negligibility,
Borel–Cantelli, partial sum

-/

@[expose] public section

/-! ### Partial sums of a real sequence -/
section

open scoped BigOperators

open Filter

namespace Budget

/-- The partial sum of the first `n` terms of `A`. -/
noncomputable def spend (A : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, A k

/-- The empty partial sum is zero. -/
@[simp] lemma spend_zero (A : ℕ → ℝ) : spend A 0 = 0 := by simp [spend]

end Budget

end

section

open Filter Finset MeasureTheory ProbabilityTheory

open scoped Topology ENNReal

namespace ProbabilityTheory

open Budget

/-! ### The weights -/

/-- **Uniform negligibility at rate `1/n`**: the largest of the first `n`
weights is at most `C/n` of their total. -/
def NegligibleRate (w : ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ n : ℕ, ∀ i < n, (n : ℝ) * w i ≤ C * spend w n

variable {w : ℕ → ℝ} {C : ℝ}

/-- Strictly positive weights give strictly positive totals from the first term on. -/
theorem WSum.pos (hw : ∀ i, 0 < w i) {n : ℕ} (hn : 0 < n) : 0 < spend w n :=
  Finset.sum_pos (fun i _ => hw i) (by simpa using hn.ne')

/-- The totals of a nonnegative weight sequence are monotone. -/
theorem WSum.mono (hw : ∀ i, 0 ≤ w i) : Monotone (spend w) := fun _ _ hmn =>
  Finset.sum_le_sum_of_subset_of_nonneg (range_mono hmn) fun i _ _ => hw i

/-- For strictly positive weights, negligibility at rate `1/n` with constant `C` forces `1 ≤ C`. -/
theorem NegligibleRate.one_le (hw : ∀ i, 0 < w i) (h : NegligibleRate w C) : 1 ≤ C := by
  have h1 := h 1 0 (by norm_num)
  rw [spend, Finset.sum_range_one, Nat.cast_one, one_mul] at h1
  exact le_of_mul_le_mul_right (by linarith) (hw 0)

/-- **The block estimate.** The weight mass added between `M` and `N` is at most a `C·(N−M)/N`
fraction of the total at `N`. Here `w` is negligible at rate `1/n` with constant `C`, `M ≤ N` and
`0 < N`. -/
theorem NegligibleRate.wsum_sub_le (h : NegligibleRate w C) {M N : ℕ} (hMN : M ≤ N) (hN : 0 < N) :
    spend w N - spend w M ≤ C * ((N - M : ℕ) : ℝ) / N * spend w N := by
  have hNpos : (0:ℝ) < N := by exact_mod_cast hN
  have hsplit : spend w N - spend w M = ∑ i ∈ Ico M N, w i := by
    rw [spend, spend, ← Finset.sum_range_add_sum_Ico w hMN]; ring
  rw [hsplit]
  have hb : ∀ i ∈ Ico M N, w i ≤ C * spend w N / N := by
    intro i hi
    have := h N i (Finset.mem_Ico.mp hi).2
    rw [le_div_iff₀ hNpos]
    linarith
  calc ∑ i ∈ Ico M N, w i ≤ ∑ _i ∈ Ico M N, C * spend w N / N := Finset.sum_le_sum hb
    _ = ((N - M : ℕ) : ℝ) * (C * spend w N / N) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    _ = C * ((N - M : ℕ) : ℝ) / N * spend w N := by ring

/-- **The square-sum bound.** `Σ_{i<n} w_i² ≤ C·W_n²/n`. Here `w` is strictly positive and
negligible at rate `1/n` with constant `C`, and `n > 0`. -/
theorem NegligibleRate.sum_sq_le (hw : ∀ i, 0 < w i) (h : NegligibleRate w C) {N : ℕ} (hN : 0 < N) :
    ∑ i ∈ range N, (w i) ^ 2 ≤ C * (spend w N) ^ 2 / N := by
  have hNpos : (0:ℝ) < N := by exact_mod_cast hN
  have hb : ∀ i ∈ range N, (w i) ^ 2 ≤ (C * spend w N / N) * w i := by
    intro i hi
    have := h N i (Finset.mem_range.mp hi)
    have hwi : w i ≤ C * spend w N / N := by rw [le_div_iff₀ hNpos]; linarith
    calc (w i) ^ 2 = w i * w i := sq (w i)
      _ ≤ (C * spend w N / N) * w i := mul_le_mul_of_nonneg_right hwi (hw i).le
  calc ∑ i ∈ range N, (w i) ^ 2 ≤ ∑ i ∈ range N, (C * spend w N / N) * w i :=
        Finset.sum_le_sum hb
    _ = (C * spend w N / N) * spend w N := by rw [← Finset.mul_sum, spend]
    _ = C * (spend w N) ^ 2 / N := by ring

/-! ### The interpolation step -/

/-- For strictly positive weights negligible at rate `1/n`, the totals along consecutive squares
have ratio tending to `1`. This is the block estimate at `M = (k+1)²`, `N = (k+2)²`, and it is where
the rate hypothesis (rather than bare negligibility) is doing the work. -/
theorem tendsto_wsum_sq_ratio (hw : ∀ i, 0 < w i) (h : NegligibleRate w C) :
    Tendsto (fun k : ℕ => spend w ((k + 1) ^ 2) / spend w ((k + 2) ^ 2)) atTop (𝓝 1) := by
  have hCnn : (0:ℝ) ≤ C := le_trans zero_le_one (NegligibleRate.one_le hw h)
  have hle : ∀ k : ℕ, (k + 1) ^ 2 ≤ (k + 2) ^ 2 := fun k => Nat.pow_le_pow_left (by omega) 2
  have hupper : ∀ k : ℕ, spend w ((k + 1) ^ 2) / spend w ((k + 2) ^ 2) ≤ 1 := by
    intro k
    have h1 : (0:ℝ) < spend w ((k + 2) ^ 2) := WSum.pos hw (by positivity)
    rw [div_le_one h1]
    exact WSum.mono (fun i => (hw i).le) (hle k)
  have hlower : ∀ k : ℕ,
      1 - 2 * C / ((k:ℝ) + 2) ≤ spend w ((k + 1) ^ 2) / spend w ((k + 2) ^ 2) := by
    intro k
    have h1 : (0:ℝ) < spend w ((k + 2) ^ 2) := WSum.pos hw (by positivity)
    have e1 : (k + 2) ^ 2 = k * k + 4 * k + 4 := by ring
    have e2 : (k + 1) ^ 2 = k * k + 2 * k + 1 := by ring
    have hcard : (k + 2) ^ 2 - (k + 1) ^ 2 = 2 * k + 3 := by omega
    have hblk := NegligibleRate.wsum_sub_le h (hle k) (by positivity)
    rw [hcard] at hblk
    have hcast : C * ((2 * k + 3 : ℕ) : ℝ) / (((k + 2) ^ 2 : ℕ) : ℝ) ≤ 2 * C / ((k:ℝ) + 2) := by
      have hk2 : (0:ℝ) < (k:ℝ) + 2 := by positivity
      rw [div_le_div_iff₀ (by push_cast; positivity) hk2]
      push_cast
      nlinarith [hCnn, hk2, sq_nonneg ((k:ℝ) + 2)]
    rw [le_div_iff₀ h1]
    have hstep : spend w ((k + 2) ^ 2) - spend w ((k + 1) ^ 2)
        ≤ (2 * C / ((k:ℝ) + 2)) * spend w ((k + 2) ^ 2) :=
      hblk.trans (mul_le_mul_of_nonneg_right hcast h1.le)
    linarith
  have hz : Tendsto (fun k : ℕ => 1 - 2 * C / ((k:ℝ) + 2)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun k : ℕ => 2 * C / ((k:ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.sub h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hz tendsto_const_nhds hlower hupper

/-- **The interpolation step.** For a monotone nonnegative numerator, weighted convergence along the
squares upgrades to convergence along all of `ℕ`. Here the weights are strictly positive and
negligible at rate `1/n`. -/
theorem tendsto_div_wsum_of_monotone (hw : ∀ i, 0 < w i) (h : NegligibleRate w C)
    {T : ℕ → ℝ} (hmono : Monotone T) (hT0 : 0 ≤ T 0) {m : ℝ}
    (hsq : Tendsto (fun k : ℕ => T ((k + 1) ^ 2) / spend w ((k + 1) ^ 2)) atTop (𝓝 m)) :
    Tendsto (fun n : ℕ => T n / spend w n) atTop (𝓝 m) := by
  have hTnn : ∀ n, 0 ≤ T n := fun n => hT0.trans (hmono (Nat.zero_le n))
  have hWnn : ∀ n, 0 ≤ spend w n := fun n => Finset.sum_nonneg fun i _ => (hw i).le
  have hratio := tendsto_wsum_sq_ratio hw h
  -- the shifted subsequence
  have hsq' : Tendsto (fun k : ℕ => T ((k + 2) ^ 2) / spend w ((k + 2) ^ 2)) atTop (𝓝 m) :=
    Tendsto.congr (fun _ => rfl) (hsq.comp (tendsto_add_atTop_nat 1))
  have hlow : Tendsto (fun k : ℕ => T ((k + 1) ^ 2) / spend w ((k + 2) ^ 2)) atTop (𝓝 m) := by
    have heq : ∀ k : ℕ, T ((k + 1) ^ 2) / spend w ((k + 2) ^ 2)
        = (T ((k + 1) ^ 2) / spend w ((k + 1) ^ 2))
            * (spend w ((k + 1) ^ 2) / spend w ((k + 2) ^ 2)) := by
      intro k
      have h1 : spend w ((k + 1) ^ 2) ≠ 0 := (WSum.pos hw (by positivity)).ne'
      field_simp
    simp_rw [heq]
    simpa using hsq.mul hratio
  have hhigh : Tendsto (fun k : ℕ => T ((k + 2) ^ 2) / spend w ((k + 1) ^ 2)) atTop (𝓝 m) := by
    have hinv : Tendsto (fun k : ℕ => (spend w ((k + 1) ^ 2) / spend w ((k + 2) ^ 2))⁻¹)
        atTop (𝓝 1) := by simpa using hratio.inv₀ one_ne_zero
    have heq : ∀ k : ℕ, T ((k + 2) ^ 2) / spend w ((k + 1) ^ 2)
        = (T ((k + 2) ^ 2) / spend w ((k + 2) ^ 2))
            * (spend w ((k + 1) ^ 2) / spend w ((k + 2) ^ 2))⁻¹ := by
      intro k
      have h1 : spend w ((k + 1) ^ 2) ≠ 0 := (WSum.pos hw (by positivity)).ne'
      have h2 : spend w ((k + 2) ^ 2) ≠ 0 := (WSum.pos hw (by positivity)).ne'
      field_simp
    simp_rw [heq]
    simpa using hsq'.mul hinv
  -- the index of the enclosing square block
  set k : ℕ → ℕ := fun n => Nat.sqrt n - 1 with hk
  have hkdef : ∀ n : ℕ, k n = Nat.sqrt n - 1 := fun _ => rfl
  have hktop : Tendsto k atTop atTop := by
    refine tendsto_atTop_atTop.2 fun b => ⟨(b + 1) ^ 2, fun n hn => ?_⟩
    have hb : b + 1 ≤ Nat.sqrt n := Nat.le_sqrt'.2 hn
    rw [hkdef]
    omega
  have hlo : ∀ n : ℕ, 1 ≤ n → (k n + 1) ^ 2 ≤ n := by
    intro n hn
    have h1 : 1 ≤ Nat.sqrt n := Nat.le_sqrt'.2 (by simpa using hn)
    have h2 : k n + 1 = Nat.sqrt n := by rw [hkdef]; omega
    rw [h2]
    exact Nat.sqrt_le' n
  have hhi : ∀ n : ℕ, 1 ≤ n → n < (k n + 2) ^ 2 := by
    intro n hn
    have h1 : 1 ≤ Nat.sqrt n := Nat.le_sqrt'.2 (by simpa using hn)
    have h2 : k n + 2 = Nat.sqrt n + 1 := by rw [hkdef]; omega
    rw [h2]
    exact Nat.lt_succ_sqrt' n
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (hlow.comp hktop) (hhigh.comp hktop) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have h1 : (0:ℝ) < spend w n := WSum.pos hw hn
    calc T ((k n + 1) ^ 2) / spend w ((k n + 2) ^ 2)
        ≤ T n / spend w ((k n + 2) ^ 2) := by
          have h2 : (0:ℝ) < spend w ((k n + 2) ^ 2) := WSum.pos hw (by positivity)
          exact div_le_div_of_nonneg_right (hmono (hlo n hn)) h2.le
      _ ≤ T n / spend w n := div_le_div_of_nonneg_left (hTnn n) h1
          (WSum.mono (fun i => (hw i).le) (le_of_lt (hhi n hn)))
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have h1 : (0:ℝ) < spend w n := WSum.pos hw hn
    have h3 : (0:ℝ) < spend w ((k n + 1) ^ 2) := WSum.pos hw (by positivity)
    calc T n / spend w n ≤ T ((k n + 2) ^ 2) / spend w n :=
          div_le_div_of_nonneg_right (hmono (le_of_lt (hhi n hn))) h1.le
      _ ≤ T ((k n + 2) ^ 2) / spend w ((k n + 1) ^ 2) :=
          div_le_div_of_nonneg_left (hTnn _) h3
            (WSum.mono (fun i => (hw i).le) (hlo n hn))

/-! ### The probabilistic layer -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : ℕ → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
/-- The weighted partial sum of a family of functions is the sum of the weighted
functions, pointwise. -/
theorem sum_apply_wpartial (w : ℕ → ℝ) (X : ℕ → Ω → ℝ) (N : ℕ) :
    (fun ω => ∑ i ∈ range N, w i * X i ω) = ∑ i ∈ range N, (fun ω => w i * X i ω) := by
  funext ω; simp [Finset.sum_apply]

omit [IsProbabilityMeasure μ] in
/-- A finite weighted sum of square-integrable variables is square-integrable. -/
theorem memLp_wpartial (hmem : ∀ i, MemLp (X i) 2 μ) (N : ℕ) :
    MemLp (fun ω => ∑ i ∈ range N, w i * X i ω) 2 μ := by
  rw [sum_apply_wpartial w X N]
  exact memLp_finsetSum' _ fun i _ => (hmem i).const_mul (w i)

omit [IsProbabilityMeasure μ] in
/-- Pairwise independence turns the variance of the weighted partial sum into the weighted sum of
variances, for square-integrable variables under a probability law. -/
theorem variance_wpartial (hmem : ∀ i, MemLp (X i) 2 μ)
    (hindep : Pairwise (fun i j => IndepFun (X i) (X j) μ)) (N : ℕ) :
    Var[fun ω => ∑ i ∈ range N, w i * X i ω; μ] = ∑ i ∈ range N, (w i) ^ 2 * Var[X i; μ] := by
  have hfun : (fun ω => ∑ i ∈ range N, w i * X i ω) = ∑ i ∈ range N, (w i • X i) := by
    funext ω; simp [Finset.sum_apply]
  rw [hfun, IndepFun.variance_sum (fun i _ => (hmem i).const_smul (w i))
    (fun i _ j _ hij => ((hindep hij).comp (measurable_const_mul (w i))
      (measurable_const_mul (w j))))]
  exact Finset.sum_congr rfl fun i _ => variance_smul (w i) (X i) μ

omit [IsProbabilityMeasure μ] in
/-- For integrable, identically distributed variables under a probability law, the mean of the
weighted partial sum is the total weight times the common mean. -/
theorem integral_wpartial (hint : ∀ i, Integrable (X i) μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (N : ℕ) :
    ∫ ω, (∑ i ∈ range N, w i * X i ω) ∂μ = spend w N * (∫ ω, X 0 ω ∂μ) := by
  rw [integral_finsetSum _ fun i _ => (hint i).const_mul (w i)]
  simp_rw [integral_const_mul, fun i => (hident i).integral_eq]
  rw [← Finset.sum_mul, spend]

/-- **Chebyshev for the weighted partial sum.** The rate hypothesis converts the weighted variance
into a `1/N` decay. Here `μ` is a probability law, the `X i` are square-integrable, pairwise
independent and identically distributed, `w` is strictly positive and negligible at rate `1/n` with
constant `C`, and `N, ε > 0`. -/
theorem meas_ge_le (hw : ∀ i, 0 < w i) (hrate : NegligibleRate w C)
    (hmem : ∀ i, MemLp (X i) 2 μ) (hindep : Pairwise (fun i j => IndepFun (X i) (X j) μ))
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) :
    μ {ω | ε * spend w N ≤ |(∑ i ∈ range N, w i * X i ω) - spend w N * (∫ ω, X 0 ω ∂μ)|}
      ≤ ENNReal.ofReal (C * Var[X 0; μ] / (ε ^ 2 * N)) := by
  have hNpos : (0:ℝ) < N := by exact_mod_cast hN
  have hWpos : 0 < spend w N := WSum.pos hw hN
  have hcheb := meas_ge_le_variance_div_sq (memLp_wpartial hmem N (w := w))
    (c := ε * spend w N) (by positivity)
  rw [integral_wpartial (fun i => (hmem i).integrable one_le_two) hident N] at hcheb
  refine hcheb.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [variance_wpartial hmem hindep N]
  simp_rw [fun i => (hident i).variance_eq]
  rw [← Finset.sum_mul]
  have hV : 0 ≤ Var[X 0; μ] := variance_nonneg _ _
  calc (∑ i ∈ range N, (w i) ^ 2) * Var[X 0; μ] / (ε * spend w N) ^ 2
      ≤ (C * (spend w N) ^ 2 / N * Var[X 0; μ]) / (ε * spend w N) ^ 2 := by
        gcongr
        exact NegligibleRate.sum_sq_le hw hrate hN
    _ = C * Var[X 0; μ] / (ε ^ 2 * N) := by field_simp

/-- Borel–Cantelli along the squares: the weighted average is within `ε` of the mean at every large
square index, almost surely. Here `μ` is a probability law, the `X i` are square-integrable,
pairwise independent and identically distributed, `w` is strictly positive and negligible at rate
`1/n` with constant `C`, and `ε > 0`. -/
theorem ae_eventually_abs_lt (hw : ∀ i, 0 < w i) (hrate : NegligibleRate w C)
    (hmem : ∀ i, MemLp (X i) 2 μ) (hindep : Pairwise (fun i j => IndepFun (X i) (X j) μ))
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∀ᶠ k : ℕ in atTop,
      |(∑ i ∈ range ((k + 1) ^ 2), w i * X i ω)
          - spend w ((k + 1) ^ 2) * (∫ ω, X 0 ω ∂μ)| < ε * spend w ((k + 1) ^ 2) := by
  set A : ℕ → Set Ω := fun k => {ω | ε * spend w ((k + 1) ^ 2) ≤
    |(∑ i ∈ range ((k + 1) ^ 2), w i * X i ω)
      - spend w ((k + 1) ^ 2) * (∫ ω, X 0 ω ∂μ)|} with hA
  have hV : 0 ≤ Var[X 0; μ] := variance_nonneg _ _
  have hC : (0:ℝ) < C := lt_of_lt_of_le one_pos (NegligibleRate.one_le hw hrate)
  set c₀ : ℝ := C * Var[X 0; μ] / ε ^ 2 with hc₀
  have hc₀nn : 0 ≤ c₀ := by positivity
  have hb : ∀ k : ℕ, μ (A k) ≤ ENNReal.ofReal (c₀ * (1 / ((k:ℝ) + 1) ^ 2)) := by
    intro k
    have := meas_ge_le hw hrate hmem hindep hident (N := (k + 1) ^ 2) (by positivity) hε
    refine this.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    push_cast
    rw [hc₀]
    field_simp
  have hsummable : Summable (fun k : ℕ => c₀ * (1 / ((k:ℝ) + 1) ^ 2)) := by
    refine Summable.mul_left _ ?_
    have h2 : Summable (fun n : ℕ => 1 / (n:ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr one_lt_two
    have := (summable_nat_add_iff 1).2 h2
    simpa using this
  have hsum : (∑' k, μ (A k)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hb)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsummable]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  filter_upwards [hω] with k hk
  simpa [hA, not_le] using hk

/-- The weighted average converges along the squares, almost surely. Here `μ` is a probability law,
the `X i` are square-integrable, pairwise independent and identically distributed, and `w` is
strictly positive and negligible at rate `1/n` with constant `C`. -/
theorem ae_tendsto_sq (hw : ∀ i, 0 < w i) (hrate : NegligibleRate w C)
    (hmem : ∀ i, MemLp (X i) 2 μ) (hindep : Pairwise (fun i j => IndepFun (X i) (X j) μ))
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun k : ℕ =>
        (∑ i ∈ range ((k + 1) ^ 2), w i * X i ω) / spend w ((k + 1) ^ 2))
      atTop (𝓝 (∫ ω, X 0 ω ∂μ)) := by
  obtain ⟨v, -, vpos, vlim⟩ :
      ∃ v : ℕ → ℝ, StrictAnti v ∧ (∀ n : ℕ, 0 < v n) ∧ Tendsto v atTop (𝓝 0) :=
    exists_seq_strictAnti_tendsto (0 : ℝ)
  have H : ∀ j, ∀ᵐ ω ∂μ, ∀ᶠ k : ℕ in atTop,
      |(∑ i ∈ range ((k + 1) ^ 2), w i * X i ω)
        - spend w ((k + 1) ^ 2) * (∫ ω, X 0 ω ∂μ)| < v j * spend w ((k + 1) ^ 2) :=
    fun j => ae_eventually_abs_lt hw hrate hmem hindep hident (vpos j)
  filter_upwards [ae_all_iff.2 H] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨j, hj⟩ : ∃ j, v j < ε := ((tendsto_order.1 vlim).2 ε hε).exists
  obtain ⟨K, hK⟩ := (hω j).exists_forall_of_atTop
  refine ⟨K, fun k hk => ?_⟩
  have hW : (0:ℝ) < spend w ((k + 1) ^ 2) := WSum.pos hw (by positivity)
  have hrw : (∑ i ∈ range ((k + 1) ^ 2), w i * X i ω) / spend w ((k + 1) ^ 2)
      - (∫ ω, X 0 ω ∂μ)
      = ((∑ i ∈ range ((k + 1) ^ 2), w i * X i ω)
          - spend w ((k + 1) ^ 2) * (∫ ω, X 0 ω ∂μ)) / spend w ((k + 1) ^ 2) := by
    field_simp
  rw [Real.dist_eq, hrw, abs_div, abs_of_pos hW, div_lt_iff₀ hW]
  calc |(∑ i ∈ range ((k + 1) ^ 2), w i * X i ω)
          - spend w ((k + 1) ^ 2) * (∫ ω, X 0 ω ∂μ)|
      < v j * spend w ((k + 1) ^ 2) := hK k hk
    _ ≤ ε * spend w ((k + 1) ^ 2) := mul_le_mul_of_nonneg_right hj.le hW.le

/-- **The weighted strong law, nonnegative case**: the weighted averages converge almost surely to
the mean. Here `μ` is a probability law, the `X i` are nonnegative, square-integrable, pairwise
independent and identically distributed, and `w` is strictly positive and negligible at rate `1/n`
with constant `C`. -/
theorem ae_tendsto_weightedAverage_nonneg (hw : ∀ i, 0 < w i) (hrate : NegligibleRate w C)
    (hmem : ∀ i, MemLp (X i) 2 μ) (hindep : Pairwise (fun i j => IndepFun (X i) (X j) μ))
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hnonneg : ∀ i ω, 0 ≤ X i ω) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (∑ i ∈ range n, w i * X i ω) / spend w n)
      atTop (𝓝 (∫ ω, X 0 ω ∂μ)) := by
  filter_upwards [ae_tendsto_sq hw hrate hmem hindep hident] with ω hω
  refine tendsto_div_wsum_of_monotone hw hrate
    (T := fun n => ∑ i ∈ range n, w i * X i ω) ?_ (by simp) hω
  intro a b hab
  exact Finset.sum_le_sum_of_subset_of_nonneg (range_mono hab)
    fun i _ _ => mul_nonneg (hw i).le (hnonneg i ω)

/-- **The weighted strong law.** For positive weights that are uniformly
negligible at rate `1/n`, and pairwise independent identically distributed
square-integrable samples independent of the weights, the weighted average
converges almost surely to the mean. -/
theorem ae_tendsto_weightedAverage (hw : ∀ i, 0 < w i) (hrate : NegligibleRate w C)
    (hmem : ∀ i, MemLp (X i) 2 μ) (hindep : Pairwise (fun i j => IndepFun (X i) (X j) μ))
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (∑ i ∈ range n, w i * X i ω) / spend w n)
      atTop (𝓝 (∫ ω, X 0 ω ∂μ)) := by
  let pos : ℝ → ℝ := fun x => max x 0
  let neg : ℝ → ℝ := fun x => max (-x) 0
  have posm : Measurable pos := measurable_id'.max measurable_const
  have negm : Measurable neg := measurable_id'.neg.max measurable_const
  have posc : Continuous pos := continuous_id.max continuous_const
  have negc : Continuous neg := continuous_id.neg.max continuous_const
  have hmemp : ∀ i, MemLp (pos ∘ X i) 2 μ := fun i => by
    refine (hmem i).mono (posc.comp_aestronglyMeasurable (hmem i).1) ?_
    filter_upwards with x
    simp only [pos, Function.comp_apply, Real.norm_eq_abs]
    rcases le_total (X i x) 0 with h | h
    · rw [max_eq_right h, abs_zero]; exact abs_nonneg _
    · rw [max_eq_left h]
  have hmemn : ∀ i, MemLp (neg ∘ X i) 2 μ := fun i => by
    refine (hmem i).mono (negc.comp_aestronglyMeasurable (hmem i).1) ?_
    filter_upwards with x
    simp only [neg, Function.comp_apply, Real.norm_eq_abs]
    rcases le_total (X i x) 0 with h | h
    · rw [max_eq_left (by linarith), abs_neg]
    · rw [max_eq_right (by linarith : -X i x ≤ 0), abs_zero]; exact abs_nonneg _
  have A := ae_tendsto_weightedAverage_nonneg (w := w) hw hrate hmemp
    (fun i j hij => (hindep hij).comp posm posm) (fun i => (hident i).comp posm)
    (fun i ω => le_max_right _ _)
  have B := ae_tendsto_weightedAverage_nonneg (w := w) hw hrate hmemn
    (fun i j hij => (hindep hij).comp negm negm) (fun i => (hident i).comp negm)
    (fun i ω => le_max_right _ _)
  filter_upwards [A, B] with ω hωpos hωneg
  have hsub := hωpos.sub hωneg
  have heq : ∀ n : ℕ,
      (∑ i ∈ range n, w i * (pos ∘ X i) ω) / spend w n
        - (∑ i ∈ range n, w i * (neg ∘ X i) ω) / spend w n
      = (∑ i ∈ range n, w i * X i ω) / spend w n := by
    intro n
    rw [div_sub_div_same, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [pos, neg, Function.comp_apply, ← mul_sub]
    rw [max_zero_sub_max_neg_zero_eq_self]
  have hint : (∫ x, (pos ∘ X 0) x ∂μ) - (∫ x, (neg ∘ X 0) x ∂μ) = ∫ x, X 0 x ∂μ := by
    rw [← integral_sub ((hmemp 0).integrable one_le_two) ((hmemn 0).integrable one_le_two)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [pos, neg, Function.comp_apply]
    exact max_zero_sub_max_neg_zero_eq_self _
  simp_rw [heq] at hsub
  rwa [hint] at hsub

/-! ### The weak law

Convergence in probability of the weighted averages needs neither the rate hypothesis nor the
square-subsequence argument: Chebyshev's inequality suffices once the squared-weight ratio
tends to zero. -/

open Topology in
open scoped BigOperators in
/-- **The weak law for weighted averages.** For pairwise independent, identically distributed,
square-integrable variables and positive weights whose squared-weight ratio
`Σ_{i<n} w_i² / (Σ_{i<n} w_i)²` tends to zero, the weighted averages converge in probability to
the common mean (Chebyshev's inequality). -/
theorem tendstoInMeasure_weightedAverage {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {w : ℕ → ℝ}
    (hw : ∀ (i : ℕ), (0 : ℝ) < w i)
    (hrat : Filter.Tendsto (fun n ↦ (∑ i ∈ Finset.range n, w i ^ (2 : ℕ)) /
      (∑ i ∈ Finset.range n, w i) ^ (2 : ℕ)) Filter.atTop (nhds (0 : ℝ)))
    (hmem : ∀ (i : ℕ), MeasureTheory.MemLp (X i) (2 : ENNReal) P)
    (hind : Pairwise fun i j ↦ ProbabilityTheory.IndepFun (X i) (X j) P)
    (hid : ∀ (i : ℕ), ProbabilityTheory.IdentDistrib (X i) (X (0 : ℕ)) P P) :
    MeasureTheory.TendstoInMeasure P (fun n ω ↦ (∑ i ∈ Finset.range n, w i * X i ω) / ∑ i ∈
    Finset.range n, w i) Filter.atTop fun _ ↦ ∫ (ω : Ω), X (0 : ℕ) ω ∂P := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  set m := ∫ ω, X 0 ω ∂P with hm
  have hint : ∀ i, Integrable (X i) P := fun i => (hmem i).integrable one_le_two
  have hbound : ∀ n : ℕ, 0 < n → P {ω | ε ≤ dist ((∑ i ∈ Finset.range n, w i * X i ω) /
      ∑ i ∈ Finset.range n, w i) m} ≤ ENNReal.ofReal (variance (X 0) P / ε ^ 2 *
        ((∑ i ∈ Finset.range n, w i ^ 2) / (∑ i ∈ Finset.range n, w i) ^ 2)) := by
    intro n hn
    have hW : 0 < ∑ i ∈ Finset.range n, w i :=
      Finset.sum_pos (fun i _ => hw i) (Finset.nonempty_range_iff.mpr hn.ne')
    have hmean : ∫ ω, (∑ i ∈ Finset.range n, w i * X i ω) ∂P =
        (∑ i ∈ Finset.range n, w i) * m := integral_wpartial hint hid n
    have hvar : variance (fun ω => ∑ i ∈ Finset.range n, w i * X i ω) P =
        (∑ i ∈ Finset.range n, w i ^ 2) * variance (X 0) P := by
      rw [variance_wpartial hmem hind n, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [(hid i).variance_eq]
    have hsub : {ω | ε ≤ dist ((∑ i ∈ Finset.range n, w i * X i ω) /
        ∑ i ∈ Finset.range n, w i) m} ⊆ {ω | ε * ∑ i ∈ Finset.range n, w i ≤
          |(∑ i ∈ Finset.range n, w i * X i ω) -
            ∫ ω', (∑ i ∈ Finset.range n, w i * X i ω') ∂P|} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Real.dist_eq] at hω ⊢
      rw [hmean]
      have : (∑ i ∈ Finset.range n, w i * X i ω) / (∑ i ∈ Finset.range n, w i) - m =
          ((∑ i ∈ Finset.range n, w i * X i ω) - (∑ i ∈ Finset.range n, w i) * m) /
            ∑ i ∈ Finset.range n, w i := by
        field_simp
      rw [this, abs_div, abs_of_pos hW, le_div_iff₀ hW] at hω
      exact hω
    refine (measure_mono hsub).trans ((meas_ge_le_variance_div_sq (memLp_wpartial hmem n)
      (mul_pos hε hW)).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)))
    rw [hvar]
    field_simp
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (variance (X 0) P / ε ^ 2 *
      ((∑ i ∈ Finset.range n, w i ^ 2) / (∑ i ∈ Finset.range n, w i) ^ 2))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    simpa using hrat.const_mul (variance (X 0) P / ε ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact hbound n hn

end ProbabilityTheory

/-! ### A weighted Chernoff bound under an exponential moment -/

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **A weighted Chernoff bound under an exponential moment.** For independent variables with
`𝔼[exp(t₀ X_i)] ≤ m₀` for `t₀ > 0`, and nonnegative weights at most `W > 0` on a finite index set,
the weighted sum is at least `((m₀ - 1)/t₀ + c)·Σ w_i` with probability at most
`exp(-(t₀ c/W) Σ w_i)`. -/
theorem measureReal_weightedSum_ge_le_of_expMoment {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hmeas : ∀ i, Measurable (X i)) {t0 m0 : ℝ} (ht0 : 0 < t0)
    (hint : ∀ i, Integrable (fun ω => Real.exp (t0 * X i ω)) P)
    (hm0 : ∀ i, ∫ ω, Real.exp (t0 * X i ω) ∂P ≤ m0) {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i)
    (s : Finset ℕ) {W : ℝ} (hW : 0 < W) (hwW : ∀ i ∈ s, w i ≤ W) (c : ℝ) :
    P.real {ω | ((m0 - 1) / t0 + c) * ∑ i ∈ s, w i ≤ ∑ i ∈ s, w i * X i ω} ≤
      Real.exp (-(t0 * c / W) * ∑ i ∈ s, w i) := by
  set θ := t0 / W with hθ
  have hθ0 : 0 ≤ θ := by positivity
  set Z : ℕ → Ω → ℝ := fun i ω => w i * X i ω with hZ
  have hZind : iIndepFun Z P := hind.comp (fun i x => w i * x) (fun i => by fun_prop)
  have hZmeas : ∀ i, Measurable (Z i) := fun i => (hmeas i).const_mul _
  have hdom : ∀ i ∈ s, ∀ ω, Real.exp (θ * Z i ω) ≤
      1 - w i / W + w i / W * Real.exp (t0 * X i ω) := by
    intro i hi ω
    have hs0 : 0 ≤ w i / W := div_nonneg (hw i) hW.le
    have hs1 : w i / W ≤ 1 := (div_le_one hW).mpr (hwW i hi)
    have hconv := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (t0 * X i ω))
      (sub_nonneg.mpr hs1) hs0 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
    have : θ * Z i ω = w i / W * (t0 * X i ω) := by rw [hθ, hZ]; field_simp
    rw [this]
    linarith
  have hintZ : ∀ i ∈ s, Integrable (fun ω => Real.exp (θ * Z i ω)) P := by
    intro i hi
    refine Integrable.mono' (((integrable_const 1).sub ((integrable_const (w i / W)))).add
      ((hint i).const_mul (w i / W))) (by fun_prop) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    simpa using hdom i hi ω
  have hmgf : ∀ i ∈ s, mgf (Z i) P θ ≤ Real.exp (w i / W * (m0 - 1)) := by
    intro i hi
    have hle : mgf (Z i) P θ ≤ 1 - w i / W + w i / W * m0 := by
      rw [mgf]
      calc ∫ ω, Real.exp (θ * Z i ω) ∂P
          ≤ ∫ ω, (1 - w i / W + w i / W * Real.exp (t0 * X i ω)) ∂P :=
            integral_mono (hintZ i hi) (((integrable_const _).add ((hint i).const_mul _)))
              (hdom i hi)
        _ = 1 - w i / W + w i / W * ∫ ω, Real.exp (t0 * X i ω) ∂P := by
            rw [integral_add (integrable_const _) ((hint i).const_mul _), integral_const,
              integral_const_mul]
            simp
        _ ≤ 1 - w i / W + w i / W * m0 := by
            gcongr
            · exact div_nonneg (hw i) hW.le
            · exact hm0 i
    refine hle.trans ?_
    have := Real.add_one_le_exp (w i / W * (m0 - 1))
    linarith
  have hY : ∀ ω, ∑ i ∈ s, w i * X i ω = (∑ i ∈ s, Z i) ω := fun ω => by
    rw [Finset.sum_apply]
  have hYint : Integrable (fun ω => Real.exp (θ * (∑ i ∈ s, Z i) ω)) P :=
    hZind.integrable_exp_mul_sum hZmeas hintZ
  have hch := measure_ge_le_exp_mul_mgf (μ := P) (X := ∑ i ∈ s, Z i)
    (((m0 - 1) / t0 + c) * ∑ i ∈ s, w i) hθ0 hYint
  rw [hZind.mgf_sum hZmeas] at hch
  have hprod : ∏ i ∈ s, mgf (Z i) P θ ≤ ∏ i ∈ s, Real.exp (w i / W * (m0 - 1)) :=
    Finset.prod_le_prod (fun i _ => mgf_nonneg) hmgf
  rw [← Real.exp_sum] at hprod
  simp_rw [← hY] at hch
  refine hch.trans ((mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [← Finset.sum_mul, ← Finset.sum_div, hθ]
  field_simp
  ring_nf
  rfl

end ProbabilityTheory

end
