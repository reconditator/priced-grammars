/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.SingularityAnalysis.CauchyProduct
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The convolution transfer

The coefficients of a product of power series are the Cauchy convolution of the two
coefficient sequences. This file bounds that convolution, and then proves the *asymptotic*
statement that sits on top of the bounds: if `a` decays geometrically at a radius strictly
beyond the geometric rate dominating `b`'s backward shifts (`hdom`), each fixed backward shift of
`b` is asymptotically neutral (`hshift`), and `∑' k, a k ≠ 0` (`hmass`), then

`∑_{k ≤ n} a k · b (n - k) ~ (∑' k, a k) · b n`.

Read on functions this says that multiplying a function `S` by a factor `A` that is analytic on
a disc of radius larger than `1` multiplies the coefficient asymptotics by `A 1`, the factor's
value at the point `1` where the singularity is normalised: `[z^n] (A · S) ~ A 1 · [z^n] S`. It
is the multiplicative counterpart of the subtracted-singularity transfer of
`PricedGrammars.Classical.SingularityAnalysis.SingularTransfer`, where the singular
part is separated additively instead.

## Main results

* `summable_norm_mul_pow` — a coefficient bound `‖a k‖ ≤ A / rho ^ k` makes `‖a k‖ · sigma ^ k`
  summable for every `0 ≤ sigma < rho`.
* `norm_cauchyConv_le_div_pow` — at distinct radii `0 < sigma < rho` the smaller radius wins
  outright, with the explicit constant `A B rho / (rho - sigma)` and **no** polynomial factor.
* `norm_cauchyConv_le_nsmul_div_pow` — at a common radius `rho > 0` the bound carries one
  factor `n + 1`.
* `norm_cauchyConv_le_mul_norm`, `isBigO_cauchyConv` — the `O`-composition lemma: under the
  domination hypothesis `hdom` at a rate `0 ≤ rho' < rho`, the convolution is `O(b)`.
* `eventually_ne_zero_of_shift` — the shift hypothesis at `k = 0` makes `b` eventually nonzero.
* `tendsto_cauchyConv_div` — the core limit `cauchyConv a b n / b n → ∑' k, a k`, under the
  geometric bound on `a`, `hshift` and `hdom`, with no hypothesis on the total mass.
* `isEquivalent_cauchyConv` — the asymptotic equivalence, adding `hmass : ∑' k, a k ≠ 0`.
* `tsum_seriesCoeff_eq` — the total mass of a coefficient sequence is the function's value at
  `1`, for a power series on a ball about `0` of radius exceeding `1`.
* `isEquivalent_seriesCoeff_mul` — the transfer read on a product of functions: `A` with a
  power series on a ball of radius `> 1`, `S` analytic at `0`, `A 1 ≠ 0`, the coefficient
  bound on `A` at `rho`, and `hshift`, `hdom` on the coefficients of `S`.

## Modeling decisions

* **Sequences, then functions.** The transfer is stated first on bare sequences `a`, `b`
  through `cauchyConv`, then read on coefficient sequences via `seriesCoeff_mul`; the
  function-level statement is normalised so that the reference point is `1`.
* **Scalars.** The convolution inequalities are stated over an arbitrary normed ring, since
  none of them uses division or commutativity; the transfer itself is stated over a complete
  nontrivially normed field, because it divides by `b n`.
* **The two hypotheses on `b`.** `hshift` says each fixed backward shift is asymptotically
  neutral, `b (n - k) / b n → 1`; `hdom` says the shifts are dominated geometrically,
  `‖b (n - k)‖ ≤ M · rho' ^ k · ‖b n‖`, at a rate `rho'` strictly inside `a`'s radius `rho`.
  Together they allow the interchange of limit and sum (Tannery's theorem, the
  counting-measure case of dominated convergence).
* **The dominator is the total mass `∑' k, ‖a k‖ · rho' ^ k`, not an unspecified constant**,
  so the constant in the `O`-composition lemma is explicit.
* **Redundant hypotheses are not asked for.** No separate `b n ≠ 0` hypothesis is taken:
  `eventually_ne_zero_of_shift` derives it from `hshift` at `k = 0`. No separate summability
  hypothesis on `a` is taken: the geometric bound supplies it
  (`summable_norm_of_norm_le_div_pow` for `rho > 1`, `summable_norm_mul_pow` in general).
* **Division by `b n`** uses the field's convention `x / 0 = 0`; the conclusions are
  asymptotic, and `b n ≠ 0` holds eventually.

## Scope

* The nonzero total mass `hmass` cannot be dropped from `isEquivalent_cauchyConv`
  (`Counterexample.not_isEquivalent_cauchyConv_of_tsum_eq_zero`); the core limit
  `tendsto_cauchyConv_div` holds without it.
* The factor `n + 1` of `norm_cauchyConv_le_nsmul_div_pow` cannot be replaced by a constant
  (`Counterexample.not_exists_norm_cauchyConv_le_div_pow_const`).
* The transfer assumes both `hshift` and `hdom` on `b`, and a strict gap `rho' < rho`; it does not
  cover a factor `A` whose radius equals the domination rate of `S`.
* The function-level statement does not verify `hshift` and `hdom` for any particular singular
  factor `S`; they are hypotheses here.
* The inequalities are upper bounds; the equivalences are first-order asymptotics with no
  error term.

## References

Flajolet and Sedgewick, *Analytic Combinatorics*, Chapter VI; the interchange step is
Tannery's theorem.

## Tags

convolution, transfer theorem, asymptotics, analytic combinatorics
-/

@[expose] public section

open Filter Topology Asymptotics

/-! ## The convolution inequalities -/

section Conv

variable {R : Type*} [NormedRing R]

/-- A geometric coefficient bound at radius `rho` is summable against every strictly smaller
geometric weight. This is the dominator a dominated-convergence argument needs. -/
theorem summable_norm_mul_pow {a : ℕ → R} {A rho sigma : ℝ}
    (hsigma : 0 ≤ sigma) (hlt : sigma < rho) (ha : ∀ k, ‖a k‖ ≤ A / rho ^ k) :
    Summable fun k => ‖a k‖ * sigma ^ k := by
  have hrho : 0 < rho := lt_of_le_of_lt hsigma hlt
  have hA : 0 ≤ A := by simpa using (norm_nonneg (a 0)).trans (ha 0)
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    ((summable_geometric_of_lt_one (by positivity) ((div_lt_one hrho).2 hlt)).mul_left A)
  calc ‖a k‖ * sigma ^ k ≤ (A / rho ^ k) * sigma ^ k :=
        mul_le_mul_of_nonneg_right (ha k) (by positivity)
    _ = A * (sigma / rho) ^ k := by rw [div_pow]; ring

/-- A coefficient bound at a radius **exceeding one** already forces absolute summability, so
a separate summability hypothesis is redundant whenever the radius hypothesis is `1 < rho`. -/
theorem summable_norm_of_norm_le_div_pow {a : ℕ → R} {A rho : ℝ} (hrho : 1 < rho)
    (ha : ∀ k, ‖a k‖ ≤ A / rho ^ k) : Summable fun k => ‖a k‖ := by
  refine (summable_norm_mul_pow zero_le_one hrho ha).congr fun k => ?_
  rw [one_pow, mul_one]

/-- **The convolution inequality at distinct radii.** The smaller radius wins outright: no
polynomial factor is lost, and the constant is explicit. Here `0 < sigma < rho`,
`‖a k‖ ≤ A / rho ^ k` and `‖b k‖ ≤ B / sigma ^ k`. -/
theorem norm_cauchyConv_le_div_pow {a b : ℕ → R} {A B rho sigma : ℝ}
    (hsigma : 0 < sigma) (hlt : sigma < rho)
    (ha : ∀ k, ‖a k‖ ≤ A / rho ^ k) (hb : ∀ k, ‖b k‖ ≤ B / sigma ^ k) (n : ℕ) :
    ‖cauchyConv a b n‖ ≤ A * B * rho / (rho - sigma) / sigma ^ n := by
  have hrho : 0 < rho := hsigma.trans hlt
  have hA : 0 ≤ A := by simpa using (norm_nonneg (a 0)).trans (ha 0)
  have hB : 0 ≤ B := by simpa using (norm_nonneg (b 0)).trans (hb 0)
  have hq : (0 : ℝ) ≤ sigma / rho := by positivity
  have hq1 : sigma / rho < 1 := (div_lt_one hrho).2 hlt
  refine (norm_cauchyConv_le a b n).trans ?_
  have hterm : ∀ k ∈ Finset.range (n + 1),
      ‖a k‖ * ‖b (n - k)‖ ≤ (A * B / sigma ^ n) * (sigma / rho) ^ k := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsplit : sigma ^ (n - k) * sigma ^ k = sigma ^ n := by
      rw [← pow_add]; congr 1; omega
    calc ‖a k‖ * ‖b (n - k)‖ ≤ (A / rho ^ k) * (B / sigma ^ (n - k)) :=
          mul_le_mul (ha k) (hb (n - k)) (norm_nonneg _) ((norm_nonneg (a k)).trans (ha k))
      _ = (A * B / sigma ^ n) * (sigma / rho) ^ k := by
          rw [div_pow, ← hsplit]
          field_simp
  calc ∑ k ∈ Finset.range (n + 1), ‖a k‖ * ‖b (n - k)‖
      ≤ ∑ k ∈ Finset.range (n + 1), (A * B / sigma ^ n) * (sigma / rho) ^ k :=
        Finset.sum_le_sum hterm
    _ = (A * B / sigma ^ n) * ∑ k ∈ Finset.range (n + 1), (sigma / rho) ^ k := by
        rw [Finset.mul_sum]
    _ ≤ (A * B / sigma ^ n) * (1 - sigma / rho)⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← tsum_geometric_of_lt_one hq hq1]
        exact Summable.sum_le_tsum _ (fun i _ => by positivity)
          (summable_geometric_of_lt_one hq hq1)
    _ = A * B * rho / (rho - sigma) / sigma ^ n := by
        rw [eq_div_iff (by positivity)]
        field_simp

/-- **The convolution inequality at a common radius.** The upper bound carries one factor of
`n + 1`, which no constant replaces (`Counterexample.not_exists_norm_cauchyConv_le_div_pow_const`).
Here `rho > 0`, `‖a k‖ ≤ A / rho ^ k` and `‖b k‖ ≤ B / rho ^ k`.
-/
theorem norm_cauchyConv_le_nsmul_div_pow {a b : ℕ → R} {A B rho : ℝ}
    (hrho : 0 < rho) (ha : ∀ k, ‖a k‖ ≤ A / rho ^ k) (hb : ∀ k, ‖b k‖ ≤ B / rho ^ k) (n : ℕ) :
    ‖cauchyConv a b n‖ ≤ (n + 1) * (A * B) / rho ^ n := by
  have hA : 0 ≤ A := by simpa using (norm_nonneg (a 0)).trans (ha 0)
  refine (norm_cauchyConv_le a b n).trans ?_
  have hterm : ∀ k ∈ Finset.range (n + 1), ‖a k‖ * ‖b (n - k)‖ ≤ A * B / rho ^ n := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsplit : rho ^ k * rho ^ (n - k) = rho ^ n := by
      rw [← pow_add]; congr 1; omega
    calc ‖a k‖ * ‖b (n - k)‖ ≤ (A / rho ^ k) * (B / rho ^ (n - k)) :=
          mul_le_mul (ha k) (hb (n - k)) (norm_nonneg _) ((norm_nonneg (a k)).trans (ha k))
      _ = A * B / rho ^ n := by
          rw [← hsplit]
          field_simp
  calc ∑ k ∈ Finset.range (n + 1), ‖a k‖ * ‖b (n - k)‖
      ≤ ∑ _k ∈ Finset.range (n + 1), A * B / rho ^ n := Finset.sum_le_sum hterm
    _ = (n + 1) * (A * B) / rho ^ n := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

/-- **The `O`-composition lemma.** If every backward shift of `b` is dominated by `b` itself at a
geometric rate `rho'` strictly inside `a`'s radius `rho`, then the convolution is bounded by a
constant multiple of `b`; the constant is `M` times the total mass `∑' k, ‖a k‖ · rho' ^ k`, where
`M ≥ 0` is the constant of the domination. Here `‖a k‖ ≤ A / rho ^ k` and `rho' ≥ 0`. -/
theorem norm_cauchyConv_le_mul_norm {a b : ℕ → R} {A M rho rho' : ℝ}
    (hrho' : 0 ≤ rho') (hlt : rho' < rho) (hM : 0 ≤ M)
    (ha : ∀ k, ‖a k‖ ≤ A / rho ^ k)
    (hdom : ∀ k m : ℕ, k ≤ m → ‖b (m - k)‖ ≤ M * rho' ^ k * ‖b m‖) (n : ℕ) :
    ‖cauchyConv a b n‖ ≤ M * (∑' k, ‖a k‖ * rho' ^ k) * ‖b n‖ := by
  have hsum : Summable fun k => ‖a k‖ * rho' ^ k := summable_norm_mul_pow hrho' hlt ha
  refine (norm_cauchyConv_le a b n).trans ?_
  have hterm : ∀ k ∈ Finset.range (n + 1),
      ‖a k‖ * ‖b (n - k)‖ ≤ (M * ‖b n‖) * (‖a k‖ * rho' ^ k) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    calc ‖a k‖ * ‖b (n - k)‖ ≤ ‖a k‖ * (M * rho' ^ k * ‖b n‖) :=
          mul_le_mul_of_nonneg_left (hdom k n hkn) (norm_nonneg _)
      _ = (M * ‖b n‖) * (‖a k‖ * rho' ^ k) := by ring
  calc ∑ k ∈ Finset.range (n + 1), ‖a k‖ * ‖b (n - k)‖
      ≤ ∑ k ∈ Finset.range (n + 1), (M * ‖b n‖) * (‖a k‖ * rho' ^ k) :=
        Finset.sum_le_sum hterm
    _ = (M * ‖b n‖) * ∑ k ∈ Finset.range (n + 1), ‖a k‖ * rho' ^ k := by rw [Finset.mul_sum]
    _ ≤ (M * ‖b n‖) * ∑' k, ‖a k‖ * rho' ^ k := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Summable.sum_le_tsum _ (fun i _ => by positivity) hsum
    _ = M * (∑' k, ‖a k‖ * rho' ^ k) * ‖b n‖ := by ring

/-- The `O`-composition lemma, read as a big-O statement: the convolution is `O(b)`. Here
`‖a k‖ ≤ A / rho ^ k`, and `‖b (m - k)‖ ≤ M · rho' ^ k · ‖b m‖` for `k ≤ m`, with `0 ≤ rho' < rho`
and `M ≥ 0`. -/
theorem isBigO_cauchyConv {a b : ℕ → R} {A M rho rho' : ℝ}
    (hrho' : 0 ≤ rho') (hlt : rho' < rho) (hM : 0 ≤ M)
    (ha : ∀ k, ‖a k‖ ≤ A / rho ^ k)
    (hdom : ∀ k m : ℕ, k ≤ m → ‖b (m - k)‖ ≤ M * rho' ^ k * ‖b m‖) :
    cauchyConv a b =O[atTop] b :=
  isBigO_of_le' atTop (c := M * ∑' k, ‖a k‖ * rho' ^ k) fun n =>
    norm_cauchyConv_le_mul_norm hrho' hlt hM ha hdom n

end Conv

/-! ## The redundant nonvanishing hypothesis -/

section Transfer

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- The shift hypothesis at `k = 0` already forces the sequence to be eventually nonzero: a
vanishing term would make `b n / b n` equal `0` rather than approach `1`. -/
theorem eventually_ne_zero_of_shift {b : ℕ → 𝕜}
    (hshift : Tendsto (fun n : ℕ => b (n - 0) / b n) atTop (𝓝 1)) :
    ∀ᶠ n in atTop, b n ≠ 0 := by
  have h : ∀ᶠ n in atTop, ‖b (n - 0) / b n - 1‖ < 1 := by
    have := hshift (Metric.ball_mem_nhds (1 : 𝕜) one_pos)
    filter_upwards [this] with n hn
    simpa [dist_eq_norm] using hn
  filter_upwards [h] with n hn hb
  rw [Nat.sub_zero, hb, div_zero] at hn
  simp at hn

variable [CompleteSpace 𝕜] {a b : ℕ → 𝕜} {A M rho rho' : ℝ}

/-- **The core limit.** The convolution, normalised by `b n`, converges to the total mass of `a`.
This is the interchange of limit and sum, and it needs no hypothesis on that mass. Here
`‖a k‖ ≤ A / rho ^ k`, each backward shift has `b (n - k) / b n → 1`, and
`‖b (n - k)‖ ≤ M · rho' ^ k · ‖b n‖` for `k ≤ n`, with `0 ≤ rho' < rho` and `M ≥ 0`. -/
theorem tendsto_cauchyConv_div
    (hrho' : 0 ≤ rho') (hlt : rho' < rho) (hM : 0 ≤ M)
    (ha : ∀ k, ‖a k‖ ≤ A / rho ^ k)
    (hshift : ∀ k : ℕ, Tendsto (fun n : ℕ => b (n - k) / b n) atTop (𝓝 1))
    (hdom : ∀ k n : ℕ, k ≤ n → ‖b (n - k)‖ ≤ M * rho' ^ k * ‖b n‖) :
    Tendsto (fun n : ℕ => cauchyConv a b n / b n) atTop (𝓝 (∑' k, a k)) := by
  set F : ℕ → ℕ → 𝕜 := fun n k => if k ≤ n then a k * (b (n - k) / b n) else 0 with hF
  have hFsum : ∀ n : ℕ, ∑' k, F n k = cauchyConv a b n / b n := by
    intro n
    rw [tsum_eq_sum (s := Finset.range (n + 1)) (fun k hk => ?_)]
    · rw [cauchyConv, Finset.sum_div]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [hF]
      simp only [hkn, if_pos]
      rw [mul_div_assoc]
    · have hnot : ¬ k ≤ n := fun h => hk (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
      simp [hF, hnot]
  have hsum : Summable fun k => M * (‖a k‖ * rho' ^ k) :=
    (summable_norm_mul_pow hrho' hlt ha).mul_left M
  have hbound : ∀ n : ℕ, ∀ k, ‖F n k‖ ≤ M * (‖a k‖ * rho' ^ k) := by
    intro n k
    by_cases hkn : k ≤ n
    · rw [hF]
      simp only [hkn, if_pos]
      by_cases hbn : b n = 0
      · rw [hbn, div_zero, mul_zero, norm_zero]
        exact mul_nonneg hM (mul_nonneg (norm_nonneg _) (pow_nonneg hrho' k))
      · rw [norm_mul, norm_div]
        calc ‖a k‖ * (‖b (n - k)‖ / ‖b n‖)
            ≤ ‖a k‖ * (M * rho' ^ k) := by
              gcongr
              rw [div_le_iff₀ (norm_pos_iff.mpr hbn)]
              exact hdom k n hkn
          _ = M * (‖a k‖ * rho' ^ k) := by ring
    · simp only [hF, hkn, if_false, norm_zero]
      exact mul_nonneg hM (mul_nonneg (norm_nonneg _) (pow_nonneg hrho' k))
  have hab : ∀ k : ℕ, Tendsto (fun n => F n k) atTop (𝓝 (a k)) := by
    intro k
    have hcongr : (fun n => F n k) =ᶠ[atTop] fun n => a k * (b (n - k) / b n) := by
      filter_upwards [eventually_ge_atTop k] with n hn
      rw [hF]
      simp only [hn, if_pos]
    refine Tendsto.congr' hcongr.symm ?_
    simpa using (tendsto_const_nhds (x := a k)).mul (hshift k)
  have hlim := tendsto_tsum_of_dominated_convergence hsum hab (.of_forall hbound)
  simpa only [hFsum] using hlim

/-- **The convolution transfer.** The convolution of a geometrically decaying sequence with one
whose backward shifts are asymptotically neutral and geometrically dominated is asymptotically the
total mass of the first times the second. Here the total mass `∑' k, a k` is not `0`, and the
domination has a constant `M ≥ 0` and a rate `rho' ≥ 0` strictly below the radius `rho` at which `a`
decays. -/
theorem isEquivalent_cauchyConv
    (hrho' : 0 ≤ rho') (hlt : rho' < rho) (hM : 0 ≤ M)
    (ha : ∀ k, ‖a k‖ ≤ A / rho ^ k)
    (hmass : ∑' k, a k ≠ 0)
    (hshift : ∀ k : ℕ, Tendsto (fun n : ℕ => b (n - k) / b n) atTop (𝓝 1))
    (hdom : ∀ k n : ℕ, k ≤ n → ‖b (n - k)‖ ≤ M * rho' ^ k * ‖b n‖) :
    IsEquivalent atTop (cauchyConv a b) (fun n : ℕ => (∑' k, a k) * b n) := by
  have hb0 : ∀ᶠ n in atTop, b n ≠ 0 := eventually_ne_zero_of_shift (hshift 0)
  have hz : ∀ᶠ n : ℕ in atTop, (∑' k, a k) * b n ≠ 0 := by
    filter_upwards [hb0] with n hn
    exact mul_ne_zero hmass hn
  rw [isEquivalent_iff_tendsto_one hz]
  have hcore := tendsto_cauchyConv_div hrho' hlt hM ha hshift hdom
  have hdiv := hcore.div_const (∑' k, a k)
  rw [div_self hmass] at hdiv
  refine hdiv.congr fun n => ?_
  rw [Pi.div_apply]
  field_simp

end Transfer

/-! ## The reading on a product of analytic functions -/

section Functions

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- The total mass of a function's coefficient sequence is its value at `1`, whenever the
radius of convergence exceeds `1`. -/
theorem tsum_seriesCoeff_eq {f : 𝕜 → 𝕜} {p : FormalMultilinearSeries 𝕜 𝕜 𝕜} {r : ENNReal}
    (hf : HasFPowerSeriesOnBall f p 0 r) (hr : 1 < r) :
    ∑' n, seriesCoeff f 0 n = f 1 := by
  have hy : ((‖(1 : 𝕜)‖₊ : ENNReal)) < r := by simpa using hr
  have h := hf.hasSum_coeff_mul_pow hy
  simp only [one_pow, mul_one, zero_add] at h
  have hcoeff : ∀ n, p.coeff n = seriesCoeff f 0 n :=
    fun n => (seriesCoeff_eq hf.hasFPowerSeriesAt n).symm
  simp only [hcoeff] at h
  exact h.tsum_eq

variable [CompleteSpace 𝕜]

/-- **The convolution transfer on functions.** If `A` is analytic on a disc of radius exceeding `1`,
its coefficients decay at a radius `rho` strictly beyond the domination rate of the singular factor
`S` (analytic at `0`, its coefficients satisfying the shift and domination hypotheses), and
`A 1 ≠ 0`, then `[z^n] (A · S) ~ A 1 · [z^n] S`. Here the domination has a constant `M ≥ 0` and a
rate `rho' ≥ 0`. -/
theorem isEquivalent_seriesCoeff_mul {A S : 𝕜 → 𝕜} {p : FormalMultilinearSeries 𝕜 𝕜 𝕜}
    {r : ENNReal} {C M rho rho' : ℝ}
    (hA : HasFPowerSeriesOnBall A p 0 r) (hr : 1 < r) (hSa : AnalyticAt 𝕜 S 0)
    (hrho' : 0 ≤ rho') (hlt : rho' < rho) (hM : 0 ≤ M)
    (hAb : ∀ k, ‖seriesCoeff A 0 k‖ ≤ C / rho ^ k) (hA1 : A 1 ≠ 0)
    (hshift : ∀ k : ℕ,
      Tendsto (fun n : ℕ => seriesCoeff S 0 (n - k) / seriesCoeff S 0 n) atTop (𝓝 1))
    (hdom : ∀ k n : ℕ, k ≤ n →
      ‖seriesCoeff S 0 (n - k)‖ ≤ M * rho' ^ k * ‖seriesCoeff S 0 n‖) :
    IsEquivalent atTop (fun n => seriesCoeff (fun z => A z * S z) 0 n)
      (fun n => A 1 * seriesCoeff S 0 n) := by
  have hmass : ∑' k, seriesCoeff A 0 k = A 1 := tsum_seriesCoeff_eq hA hr
  have hconv := isEquivalent_cauchyConv hrho' hlt hM hAb (by rw [hmass]; exact hA1) hshift hdom
  rw [hmass] at hconv
  refine hconv.congr_left (.of_forall fun n => ?_)
  exact (seriesCoeff_mul hA.analyticAt hSa n).symm

end Functions
