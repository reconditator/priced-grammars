/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Complex.Basic
public import PricedGrammars.Classical.SingularityAnalysis.CauchyProduct
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.Polynomial

/-!
# The tree function of a polynomial with nonnegative coefficients

Let `Φ(w) = ∑ φₖ w ^ k` be a real polynomial with nonnegative coefficients. The tree equation
`y = z Φ(y)` has a power-series solution `y(z) = ∑ yₙ z ^ n` with `y(0) = 0` and nonnegative
coefficients `yₙ`, the generating function of the simple variety of trees with degree function
`Φ`. This module builds it from the Picard iteration `y₍₀₎ = 0`, `y₍ⱼ₊₁₎ = z Φ(y₍ⱼ₎)` in `ℝ[X]`
and proves, for every radius `ρ ≥ 0` admitting a supersolution `τ ≥ 0` (`ρ Φ(τ) ≤ τ`), that the
series converges absolutely on the closed disc `‖z‖ ≤ ρ`, is bounded there by `τ`, is continuous
there and analytic inside, and solves the tree equation on the whole closed disc.

## Main definitions

* `Polynomial.treeIterate Φ j` — the `j`-th Picard iterate, a polynomial with `y₍₀₎ = 0`.
* `Polynomial.treeCoeff Φ n` — the coefficient `yₙ`, the `n`-th coefficient of `y₍ₙ₎`.
* `Polynomial.treeFunction Φ z` — the tree function `∑' n, yₙ z ^ n` on `ℂ`.

## Main results

The results on signs, bounds and the series assume `∀ n, 0 ≤ Φ.coeff n`; those at a radius `ρ`
assume a supersolution there, `0 ≤ τ` and `ρ * Φ.eval τ ≤ τ`, and `0 ≤ ρ` where no point
`‖z‖ ≤ ρ` is given (`0 < ρ` for the power series on the open disc).

* `Polynomial.coeff_treeIterate_of_le` — the coefficients stabilise along the iteration:
  `[zⁿ] y₍ⱼ₎ = yₙ` for `n ≤ j` (no sign hypothesis).
* `Polynomial.monotone_coeff_treeIterate`, `Polynomial.coeff_treeIterate_le_treeCoeff`,
  `Polynomial.treeCoeff_nonneg` — every coefficient increases along the iteration up to `yₙ ≥ 0`.
* `Polynomial.eval_treeIterate_mem_Icc` — the real iterates at every `x ≥ 0` with
  `x Φ(τ) ≤ τ` stay in `[0, τ]` (the supersolution bound).
* `Polynomial.summable_treeCoeff_mul_pow`, `Polynomial.tsum_treeCoeff_mul_pow_le` — the series
  `∑ yₙ ρ ^ n` converges, with sum at most `τ`.
* `Polynomial.hasSum_treeFunction`, `Polynomial.norm_treeFunction_le` — on `‖z‖ ≤ ρ` the series
  converges absolutely to `y(z)`, and `‖y(z)‖ ≤ τ`.
* `Polynomial.continuousOn_treeFunction` — `y` is continuous on `closedBall 0 ρ`.
* `Polynomial.tendsto_aeval_treeIterate` — on `‖z‖ ≤ ρ` the complex iterates converge to `y(z)`.
* `Polynomial.treeFunction_eq_mul_aeval` — **the tree equation** `y(z) = z Φ(y(z))` on `‖z‖ ≤ ρ`.
* `Polynomial.hasFPowerSeriesOnBall_treeFunction`, `Polynomial.analyticOnNhd_treeFunction`,
  `Polynomial.seriesCoeff_treeFunction` — for `ρ > 0`, `y` has the power series `∑ yₙ zⁿ` on the
  open disc of radius `ρ`, is analytic there, and its `n`-th Taylor coefficient at `0` is `yₙ`
  (`analyticOnNhd_treeFunction` needs no sign on `ρ`: the disc is empty for `ρ ≤ 0`).
* `Polynomial.treeFunction_zero`, `Polynomial.treeFunction_ofReal`,
  `Polynomial.exists_treeFunction_ofReal_eq` — `y(0) = 0`; at a real point `y` is the real
  series; on `[0, ρ]` its values are real and lie in `[0, τ]`.
* Supporting lemmas on real polynomials with nonnegative coefficients: products, powers and
  compositions keep the coefficients nonnegative and are monotone in each factor coefficientwise
  (`Polynomial.coeff_comp_le_coeff_comp`), evaluation is nonnegative and monotone on `[0, ∞)`, and
  `‖Φ(z)‖ ≤ Φ(‖z‖)` (`Polynomial.norm_aeval_le_eval_norm`); and `a - b ∣ p.comp a - p.comp b`
  (`Polynomial.sub_dvd_comp_sub_comp`, any commutative ring).

## Modeling decisions

* `Φ` is a polynomial over `ℝ`; its values at complex points are `aeval z Φ`. Nonnegativity of
  the coefficients is the hypothesis `∀ n, 0 ≤ Φ.coeff n`, carried by each theorem using it.
* The coefficients come from the polynomial iteration, not from Lagrange's formula or from an
  implicit function at `0`: `y₍ⱼ₊₁₎ − y₍ⱼ₎` is divisible by `X ^ (j + 1)`, so `yₙ` is the common
  `n`-th coefficient of all iterates from the `n`-th on, and `y` is the formal limit of the
  iteration. Nonnegativity, monotonicity and the bound by a supersolution follow by induction.
* `treeFunction Φ` is the sum `∑' n, yₙ z ^ n` on all of `ℂ`. Off the disc of convergence the sum
  is `0` by the convention for non-summable families; no statement here reads such a value: the
  statements about `y(z)` carry `‖z‖ ≤ ρ` (or `‖z‖ < ρ`) with a supersolution at `ρ`, except
  `y(0) = 0` and `Polynomial.treeFunction_ofReal`, an identity of the complex and the real sums
  at every real point.
* The radius is a parameter `ρ` with a supersolution `τ` (`ρ Φ(τ) ≤ τ`), not the radius of
  convergence: each result holds at every such pair. The characteristic point `Φ(τ) = τ Φ′(τ)`,
  `ρ Φ(τ) = τ` is one such pair; it is treated in
  `PricedGrammars/Classical/SingularityAnalysis/TreeFunctionCircle.lean`.

## Scope

* Polynomial `Φ` only; a power series `Φ` with a finite radius is not treated.
* The radius of convergence of `∑ yₙ zⁿ` is not identified: it is only shown to be at least every
  radius `ρ` with a supersolution.
* Uniqueness of the solution of the tree equation (formal or analytic) is not stated, and
  Lagrange's formula `yₙ = [w ^ (n - 1)] Φ(w) ^ n / n` is not proved.
* Nothing is claimed outside the closed disc `‖z‖ ≤ ρ`.

## References

* A. Meir, J. W. Moon, *On the altitude of nodes in random trees*, Canad. J. Math. 30 (1978).
* P. Flajolet, R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  §I.5 and §VII.3.

## Tags

tree function, simple variety of trees, Picard iteration, power series, nonnegative coefficients
-/

@[expose] public section

open Filter Finset Metric
open scoped Topology

noncomputable section

namespace Polynomial

/-! ### Polynomials with nonnegative coefficients -/

section Nonneg

variable {p p' q q' : ℝ[X]}

theorem coeff_mul_nonneg (hp : ∀ n, 0 ≤ p.coeff n) (hq : ∀ n, 0 ≤ q.coeff n) (n : ℕ) :
    0 ≤ (p * q).coeff n := by
  rw [coeff_mul]
  exact sum_nonneg fun x _ => mul_nonneg (hp _) (hq _)

/-- Multiplication of polynomials with nonnegative coefficients is monotone in each factor,
coefficientwise. -/
theorem coeff_mul_le_coeff_mul (hp : ∀ n, 0 ≤ p.coeff n) (hq : ∀ n, 0 ≤ q.coeff n)
    (hpp : ∀ n, p.coeff n ≤ p'.coeff n) (hqq : ∀ n, q.coeff n ≤ q'.coeff n) (n : ℕ) :
    (p * q).coeff n ≤ (p' * q').coeff n := by
  rw [coeff_mul, coeff_mul]
  exact sum_le_sum fun x _ => mul_le_mul (hpp _) (hqq _) (hq _) ((hp _).trans (hpp _))

theorem coeff_pow_nonneg (hq : ∀ n, 0 ≤ q.coeff n) (k : ℕ) : ∀ n, 0 ≤ (q ^ k).coeff n := by
  induction k with
  | zero => intro n; rw [pow_zero, coeff_one]; split_ifs <;> norm_num
  | succ k ih => intro n; rw [pow_succ]; exact coeff_mul_nonneg ih hq n

/-- Powers of a polynomial with nonnegative coefficients are monotone in it, coefficientwise. -/
theorem coeff_pow_le_coeff_pow (hq : ∀ n, 0 ≤ q.coeff n) (hqq : ∀ n, q.coeff n ≤ q'.coeff n)
    (k : ℕ) : ∀ n, (q ^ k).coeff n ≤ (q' ^ k).coeff n := by
  induction k with
  | zero => intro n; rfl
  | succ k ih =>
    intro n
    rw [pow_succ, pow_succ]
    exact coeff_mul_le_coeff_mul (coeff_pow_nonneg hq k) hq ih hqq n

theorem coeff_comp_nonneg (hp : ∀ n, 0 ≤ p.coeff n) (hq : ∀ n, 0 ≤ q.coeff n) (n : ℕ) :
    0 ≤ (p.comp q).coeff n := by
  rw [comp_eq_sum_left, sum_def, finsetSum_coeff]
  exact sum_nonneg fun k _ => by
    rw [coeff_C_mul]
    exact mul_nonneg (hp k) (coeff_pow_nonneg hq k n)

/-- Composition `p.comp q` with `p`, `q` of nonnegative coefficients is monotone in `q`,
coefficientwise. -/
theorem coeff_comp_le_coeff_comp (hp : ∀ n, 0 ≤ p.coeff n) (hq : ∀ n, 0 ≤ q.coeff n)
    (hqq : ∀ n, q.coeff n ≤ q'.coeff n) (n : ℕ) : (p.comp q).coeff n ≤ (p.comp q').coeff n := by
  rw [comp_eq_sum_left, comp_eq_sum_left, sum_def, sum_def, finsetSum_coeff, finsetSum_coeff]
  exact sum_le_sum fun k _ => by
    rw [coeff_C_mul, coeff_C_mul]
    exact mul_le_mul_of_nonneg_left (coeff_pow_le_coeff_pow hq hqq k n) (hp k)

theorem eval_nonneg_of_coeff_nonneg (hp : ∀ n, 0 ≤ p.coeff n) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ p.eval x := by
  rw [eval_eq_sum_range]
  exact sum_nonneg fun i _ => mul_nonneg (hp i) (pow_nonneg hx i)

theorem eval_le_eval_of_coeff_nonneg (hp : ∀ n, 0 ≤ p.coeff n) {x y : ℝ} (hx : 0 ≤ x)
    (hxy : x ≤ y) : p.eval x ≤ p.eval y := by
  rw [eval_eq_sum_range, eval_eq_sum_range]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy i) (hp i)

/-- A real polynomial with nonnegative coefficients satisfies `‖p(z)‖ ≤ p(‖z‖)` on `ℂ`. -/
theorem norm_aeval_le_eval_norm (hp : ∀ n, 0 ≤ p.coeff n) (z : ℂ) :
    ‖aeval z p‖ ≤ p.eval ‖z‖ := by
  rw [aeval_eq_sum_range, eval_eq_sum_range]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_smul, norm_pow, Real.norm_of_nonneg (hp i)]

end Nonneg

/-- `a - b` divides `p.comp a - p.comp b`. -/
theorem sub_dvd_comp_sub_comp {R : Type*} [CommRing R] (p a b : R[X]) :
    a - b ∣ p.comp a - p.comp b := by
  have h := sub_dvd_eval_sub a b (p.map C)
  rwa [eval_map, eval_map] at h

/-! ### The iterates and the coefficients -/

variable (Φ : ℝ[X])

/-- The Picard iterates of the tree equation `y = X · Φ(y)` from `0`, as polynomials:
`treeIterate Φ 0 = 0` and `treeIterate Φ (j + 1) = X * Φ.comp (treeIterate Φ j)`. -/
def treeIterate : ℕ → ℝ[X]
  | 0 => 0
  | j + 1 => X * Φ.comp (treeIterate j)

/-- The coefficients `yₙ` of the tree function: the `n`-th coefficient of the `n`-th
iterate, which no later iterate changes. -/
def treeCoeff (n : ℕ) : ℝ := (Φ.treeIterate n).coeff n

/-- The tree function of `Φ`: the complex power series `z ↦ ∑ yₙ z ^ n` of the coefficients
`treeCoeff Φ`; where the series is not summable the value is `0`. -/
def treeFunction (z : ℂ) : ℂ := ∑' n, (Φ.treeCoeff n : ℂ) * z ^ n

@[simp] theorem treeIterate_zero : Φ.treeIterate 0 = 0 := rfl

theorem treeIterate_succ (j : ℕ) : Φ.treeIterate (j + 1) = X * Φ.comp (Φ.treeIterate j) := rfl

variable {Φ}

theorem coeff_treeIterate_nonneg (hΦ : ∀ n, 0 ≤ Φ.coeff n) (j : ℕ) :
    ∀ n, 0 ≤ (Φ.treeIterate j).coeff n := by
  induction j with
  | zero => intro n; simp
  | succ j ih =>
    intro n
    rw [treeIterate_succ]
    exact coeff_mul_nonneg (fun m => by rw [coeff_X]; split_ifs <;> norm_num)
      (coeff_comp_nonneg hΦ ih) n

theorem coeff_treeIterate_le_succ (hΦ : ∀ n, 0 ≤ Φ.coeff n) (j : ℕ) :
    ∀ n, (Φ.treeIterate j).coeff n ≤ (Φ.treeIterate (j + 1)).coeff n := by
  induction j with
  | zero => intro n; simpa using coeff_treeIterate_nonneg hΦ 1 n
  | succ j ih =>
    intro n
    rw [treeIterate_succ, treeIterate_succ Φ (j + 1)]
    exact coeff_mul_le_coeff_mul (fun m => by rw [coeff_X]; split_ifs <;> norm_num)
      (coeff_comp_nonneg hΦ (coeff_treeIterate_nonneg hΦ j)) (fun _ => le_rfl)
      (coeff_comp_le_coeff_comp hΦ (coeff_treeIterate_nonneg hΦ j) ih) n

/-- **The coefficients increase along the iteration**: for `Φ` with nonnegative coefficients, each
coefficient of the iterate `y₍ⱼ₎` is nondecreasing in `j`. -/
theorem monotone_coeff_treeIterate (hΦ : ∀ n, 0 ≤ Φ.coeff n) (n : ℕ) :
    Monotone fun j => (Φ.treeIterate j).coeff n :=
  monotone_nat_of_le_succ fun j => coeff_treeIterate_le_succ hΦ j n

variable (Φ) in
/-- Consecutive iterates agree to order `j`: `X ^ (j + 1)` divides `y₍ⱼ₊₁₎ − y₍ⱼ₎`. -/
theorem X_pow_dvd_treeIterate_succ_sub (j : ℕ) :
    X ^ (j + 1) ∣ Φ.treeIterate (j + 1) - Φ.treeIterate j := by
  induction j with
  | zero => simp [treeIterate_succ]
  | succ j ih =>
    rw [treeIterate_succ, treeIterate_succ Φ j, ← mul_sub, pow_succ']
    exact mul_dvd_mul_left X (ih.trans (sub_dvd_comp_sub_comp Φ _ _))

variable (Φ) in
theorem coeff_treeIterate_succ {j n : ℕ} (hn : n ≤ j) :
    (Φ.treeIterate (j + 1)).coeff n = (Φ.treeIterate j).coeff n := by
  have h := X_pow_dvd_iff.1 (X_pow_dvd_treeIterate_succ_sub Φ j) n (Nat.lt_succ_of_le hn)
  rwa [coeff_sub, sub_eq_zero] at h

variable (Φ) in
/-- The `n`-th coefficient of every iterate `y₍ⱼ₎` with `j ≥ n` is `yₙ`. -/
theorem coeff_treeIterate_of_le {j n : ℕ} (hn : n ≤ j) :
    (Φ.treeIterate j).coeff n = Φ.treeCoeff n := by
  induction j, hn using Nat.le_induction with
  | base => rfl
  | succ j hnj ih => rw [coeff_treeIterate_succ Φ hnj, ih]

/-- For `Φ` with nonnegative coefficients, every iterate's coefficient is at most the limit
coefficient `yₙ`. -/
theorem coeff_treeIterate_le_treeCoeff (hΦ : ∀ n, 0 ≤ Φ.coeff n) (j n : ℕ) :
    (Φ.treeIterate j).coeff n ≤ Φ.treeCoeff n := by
  rcases le_total n j with h | h
  · exact (coeff_treeIterate_of_le Φ h).le
  · exact monotone_coeff_treeIterate hΦ n h

/-- **The coefficients of the tree function are nonnegative**: `0 ≤ yₙ` for `Φ` with nonnegative
coefficients. -/
theorem treeCoeff_nonneg (hΦ : ∀ n, 0 ≤ Φ.coeff n) (n : ℕ) : 0 ≤ Φ.treeCoeff n :=
  coeff_treeIterate_nonneg hΦ n n

variable (Φ) in
@[simp] theorem treeCoeff_zero : Φ.treeCoeff 0 = 0 := by simp [treeCoeff]

/-! ### The real iteration under a supersolution -/

/-- **The supersolution bound**: for `Φ` with nonnegative coefficients, if `x Φ(τ) ≤ τ` with
`x, τ ≥ 0`, every real iterate at `x` lies in `[0, τ]`. -/
theorem eval_treeIterate_mem_Icc (hΦ : ∀ n, 0 ≤ Φ.coeff n) {x τ : ℝ} (hx : 0 ≤ x)
    (hτ : 0 ≤ τ) (hxτ : x * Φ.eval τ ≤ τ) (j : ℕ) :
    (Φ.treeIterate j).eval x ∈ Set.Icc 0 τ := by
  induction j with
  | zero => simpa using hτ
  | succ j ih =>
    rw [treeIterate_succ, eval_mul, eval_X, eval_comp]
    exact ⟨mul_nonneg hx (eval_nonneg_of_coeff_nonneg hΦ ih.1),
      (mul_le_mul_of_nonneg_left (eval_le_eval_of_coeff_nonneg hΦ ih.1 ih.2) hx).trans hxτ⟩

/-- A partial sum of the tree series at `x ≥ 0` is at most the iterate of the same index at `x`, for
`Φ` with nonnegative coefficients. -/
theorem sum_range_treeCoeff_mul_pow_le (hΦ : ∀ n, 0 ≤ Φ.coeff n) {x : ℝ} (hx : 0 ≤ x)
    (N : ℕ) : ∑ n ∈ range N, Φ.treeCoeff n * x ^ n ≤ (Φ.treeIterate N).eval x := by
  rw [eval_eq_sum_range' (n := max N ((Φ.treeIterate N).natDegree + 1)) (by omega)]
  calc ∑ n ∈ range N, Φ.treeCoeff n * x ^ n
      = ∑ n ∈ range N, (Φ.treeIterate N).coeff n * x ^ n :=
        sum_congr rfl fun n hn => by rw [coeff_treeIterate_of_le Φ (mem_range.1 hn).le]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (le_max_left _ _))
        fun i _ _ => mul_nonneg (coeff_treeIterate_nonneg hΦ _ _) (pow_nonneg hx _)

variable {ρ τ : ℝ}

/-- The tree series converges at every radius `ρ ≥ 0` with a supersolution `τ ≥ 0`, for `Φ` with
nonnegative coefficients. -/
theorem summable_treeCoeff_mul_pow (hΦ : ∀ n, 0 ≤ Φ.coeff n) (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ)
    (hρτ : ρ * Φ.eval τ ≤ τ) : Summable fun n => Φ.treeCoeff n * ρ ^ n :=
  summable_of_sum_range_le (fun n => mul_nonneg (treeCoeff_nonneg hΦ n) (pow_nonneg hρ n))
    fun N => (sum_range_treeCoeff_mul_pow_le hΦ hρ N).trans
      (eval_treeIterate_mem_Icc hΦ hρ hτ hρτ N).2

/-- The tree series at a radius `ρ ≥ 0` with a supersolution `τ ≥ 0` sums to at most `τ`, for `Φ`
with nonnegative coefficients. -/
theorem tsum_treeCoeff_mul_pow_le (hΦ : ∀ n, 0 ≤ Φ.coeff n) (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ)
    (hρτ : ρ * Φ.eval τ ≤ τ) : ∑' n, Φ.treeCoeff n * ρ ^ n ≤ τ :=
  Real.tsum_le_of_sum_range_le (fun n => mul_nonneg (treeCoeff_nonneg hΦ n) (pow_nonneg hρ n))
    fun N => (sum_range_treeCoeff_mul_pow_le hΦ hρ N).trans
      (eval_treeIterate_mem_Icc hΦ hρ hτ hρτ N).2

/-! ### The complex tree function on the closed disc -/

theorem norm_treeCoeff_mul_pow_le (hΦ : ∀ n, 0 ≤ Φ.coeff n) {z : ℂ} (hz : ‖z‖ ≤ ρ) (n : ℕ) :
    ‖(Φ.treeCoeff n : ℂ) * z ^ n‖ ≤ Φ.treeCoeff n * ρ ^ n := by
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (treeCoeff_nonneg hΦ n)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz n)
    (treeCoeff_nonneg hΦ n)

/-- On the closed disc `‖z‖ ≤ ρ` of a supersolution radius the tree series converges (absolutely) to
`treeFunction Φ z`, for `Φ` with nonnegative coefficients. -/
theorem hasSum_treeFunction (hΦ : ∀ n, 0 ≤ Φ.coeff n) (hτ : 0 ≤ τ)
    (hρτ : ρ * Φ.eval τ ≤ τ) {z : ℂ} (hz : ‖z‖ ≤ ρ) :
    HasSum (fun n => (Φ.treeCoeff n : ℂ) * z ^ n) (Φ.treeFunction z) :=
  (Summable.of_norm_bounded (summable_treeCoeff_mul_pow hΦ ((norm_nonneg z).trans hz) hτ hρτ)
    (norm_treeCoeff_mul_pow_le hΦ hz)).hasSum

/-- On the closed disc `‖z‖ ≤ ρ` of a supersolution radius, `‖y(z)‖ ≤ τ`, for `Φ` with nonnegative
coefficients and `τ ≥ 0` with `ρ Φ(τ) ≤ τ`. -/
theorem norm_treeFunction_le (hΦ : ∀ n, 0 ≤ Φ.coeff n) (hτ : 0 ≤ τ)
    (hρτ : ρ * Φ.eval τ ≤ τ) {z : ℂ} (hz : ‖z‖ ≤ ρ) : ‖Φ.treeFunction z‖ ≤ τ := by
  have hρ := (norm_nonneg z).trans hz
  exact (tsum_of_norm_bounded (summable_treeCoeff_mul_pow hΦ hρ hτ hρτ).hasSum
    (norm_treeCoeff_mul_pow_le hΦ hz)).trans (tsum_treeCoeff_mul_pow_le hΦ hρ hτ hρτ)

/-- **Continuity on the closed disc**: the tree function is continuous on `closedBall 0 ρ` for a
supersolution radius `ρ ≥ 0` and `Φ` with nonnegative coefficients. -/
theorem continuousOn_treeFunction (hΦ : ∀ n, 0 ≤ Φ.coeff n) (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ)
    (hρτ : ρ * Φ.eval τ ≤ τ) : ContinuousOn Φ.treeFunction (closedBall 0 ρ) :=
  continuousOn_tsum (fun n => (continuous_const.mul (continuous_pow n)).continuousOn)
    (summable_treeCoeff_mul_pow hΦ hρ hτ hρτ)
    fun n _ hz => norm_treeCoeff_mul_pow_le hΦ (mem_closedBall_zero_iff.1 hz) n

variable (Φ) in
/-- A complex value of an iterate, written as the (finite) power series of its coefficients. -/
theorem aeval_treeIterate_eq_tsum (j : ℕ) (z : ℂ) :
    aeval z (Φ.treeIterate j) = ∑' n, ((Φ.treeIterate j).coeff n : ℂ) * z ^ n := by
  rw [aeval_eq_sum_range, tsum_eq_sum (s := range ((Φ.treeIterate j).natDegree + 1))]
  · simp [Complex.real_smul]
  · intro n hn
    rw [coeff_eq_zero_of_natDegree_lt (by simpa using hn)]
    simp

/-- For `Φ` with nonnegative coefficients, on the closed disc of a supersolution radius the complex
iterates converge to the tree function (dominated convergence for series). -/
theorem tendsto_aeval_treeIterate (hΦ : ∀ n, 0 ≤ Φ.coeff n) (hτ : 0 ≤ τ)
    (hρτ : ρ * Φ.eval τ ≤ τ) {z : ℂ} (hz : ‖z‖ ≤ ρ) :
    Tendsto (fun j => aeval z (Φ.treeIterate j)) atTop (𝓝 (Φ.treeFunction z)) := by
  simp_rw [aeval_treeIterate_eq_tsum]
  refine tendsto_tsum_of_dominated_convergence
    (summable_treeCoeff_mul_pow hΦ ((norm_nonneg z).trans hz) hτ hρτ) (fun n => ?_)
    (Eventually.of_forall fun j n => ?_)
  · exact tendsto_atTop_of_eventually_const (i₀ := n) fun j hj => by
      rw [coeff_treeIterate_of_le Φ hj]
  · rw [norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (coeff_treeIterate_nonneg hΦ j n)]
    exact mul_le_mul (coeff_treeIterate_le_treeCoeff hΦ j n)
      (pow_le_pow_left₀ (norm_nonneg z) hz n) (by positivity) (treeCoeff_nonneg hΦ n)

/-- **The tree equation on the closed disc**: `y(z) = z Φ(y(z))` for `‖z‖ ≤ ρ`, whenever
`ρ Φ(τ) ≤ τ` for some `τ ≥ 0`, `Φ` having nonnegative coefficients. -/
theorem treeFunction_eq_mul_aeval (hΦ : ∀ n, 0 ≤ Φ.coeff n) (hτ : 0 ≤ τ)
    (hρτ : ρ * Φ.eval τ ≤ τ) {z : ℂ} (hz : ‖z‖ ≤ ρ) :
    Φ.treeFunction z = z * aeval (Φ.treeFunction z) Φ := by
  have h := tendsto_aeval_treeIterate hΦ hτ hρτ hz
  have h1 := h.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun j => aeval z (Φ.treeIterate (j + 1))) atTop
      (𝓝 (z * aeval (Φ.treeFunction z) Φ)) := by
    simp only [treeIterate_succ, map_mul, aeval_X, aeval_comp]
    exact (((Polynomial.continuous_aeval Φ).tendsto _).comp h).const_mul z
  exact tendsto_nhds_unique h1 h2

variable (Φ) in
/-- **The tree function vanishes at `0`**: `y(0) = 0`. -/
@[simp] theorem treeFunction_zero : Φ.treeFunction 0 = 0 := by
  have h : ∀ n, (Φ.treeCoeff n : ℂ) * 0 ^ n = 0 := by
    intro n; cases n <;> simp
  simp [treeFunction, h]

variable (Φ) in
/-- At a real point the tree function is the real tree series (a junk `0` where it diverges). -/
theorem treeFunction_ofReal (x : ℝ) :
    Φ.treeFunction x = ((∑' n, Φ.treeCoeff n * x ^ n : ℝ) : ℂ) := by
  rw [Complex.ofReal_tsum]
  simp [treeFunction]

/-- For `Φ` with nonnegative coefficients and a supersolution radius `ρ > 0`, the tree function has
the power series `∑ yₙ zⁿ` on the open disc of radius `ρ`. -/
theorem hasFPowerSeriesOnBall_treeFunction (hΦ : ∀ n, 0 ≤ Φ.coeff n) (hρ : 0 < ρ) (hτ : 0 ≤ τ)
    (hρτ : ρ * Φ.eval τ ≤ τ) :
    HasFPowerSeriesOnBall Φ.treeFunction
      (FormalMultilinearSeries.ofScalars ℂ fun n => (Φ.treeCoeff n : ℂ)) 0
      (ENNReal.ofReal ρ) where
  r_le := by
    refine FormalMultilinearSeries.le_radius_of_summable_norm _ ?_
    simp only [FormalMultilinearSeries.ofScalars_norm, Complex.norm_real,
      Real.norm_of_nonneg (treeCoeff_nonneg hΦ _), Real.coe_toNNReal _ hρ.le]
    exact summable_treeCoeff_mul_pow hΦ hρ.le hτ hρτ
  r_pos := ENNReal.ofReal_pos.2 hρ
  hasSum := fun {y} hy => by
    rw [Metric.eball_ofReal, mem_ball_zero_iff] at hy
    simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add]
    exact hasSum_treeFunction hΦ hτ hρτ hy.le

/-- **Analyticity**: the tree function is analytic on the open disc of a supersolution radius, for
`Φ` with nonnegative coefficients. -/
theorem analyticOnNhd_treeFunction (hΦ : ∀ n, 0 ≤ Φ.coeff n) (hτ : 0 ≤ τ)
    (hρτ : ρ * Φ.eval τ ≤ τ) : AnalyticOnNhd ℂ Φ.treeFunction (ball 0 ρ) := by
  intro z hz
  have hρ : 0 < ρ := (norm_nonneg z).trans_lt (mem_ball_zero_iff.1 hz)
  exact (hasFPowerSeriesOnBall_treeFunction hΦ hρ hτ hρτ).analyticAt_of_mem
    (by rwa [Metric.eball_ofReal])

/-- The `n`-th Taylor coefficient of the tree function at `0` is `yₙ` (supersolution radius `ρ > 0`,
`Φ` with nonnegative coefficients). -/
theorem seriesCoeff_treeFunction (hΦ : ∀ n, 0 ≤ Φ.coeff n) (hρ : 0 < ρ) (hτ : 0 ≤ τ)
    (hρτ : ρ * Φ.eval τ ≤ τ) (n : ℕ) : seriesCoeff Φ.treeFunction 0 n = Φ.treeCoeff n := by
  rw [seriesCoeff_eq (hasFPowerSeriesOnBall_treeFunction hΦ hρ hτ hρτ).hasFPowerSeriesAt,
    FormalMultilinearSeries.coeff_ofScalars]

/-- On `[0, ρ]`, for a supersolution radius `ρ`, the tree function is real with values in `[0, τ]`,
for `Φ` with nonnegative coefficients and `τ ≥ 0` with `ρ Φ(τ) ≤ τ`. -/
theorem exists_treeFunction_ofReal_eq (hΦ : ∀ n, 0 ≤ Φ.coeff n) (hτ : 0 ≤ τ)
    (hρτ : ρ * Φ.eval τ ≤ τ) {x : ℝ} (hx : 0 ≤ x) (hxρ : x ≤ ρ) :
    ∃ t ∈ Set.Icc 0 τ, Φ.treeFunction x = t := by
  refine ⟨_, ⟨tsum_nonneg fun n => mul_nonneg (treeCoeff_nonneg hΦ n) (pow_nonneg hx n), ?_⟩,
    treeFunction_ofReal Φ x⟩
  have h := norm_treeFunction_le hΦ hτ hρτ (z := x) (by rwa [Complex.norm_real,
    Real.norm_of_nonneg hx])
  rwa [treeFunction_ofReal, Complex.norm_real, Real.norm_of_nonneg
    (tsum_nonneg fun n => mul_nonneg (treeCoeff_nonneg hΦ n) (pow_nonneg hx n))] at h

end Polynomial
