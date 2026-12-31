/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Algebra.Polynomial.Derivative
public import PricedGrammars.Classical.SingularityAnalysis.TreeFunction
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Topology.Algebra.Polynomial
import PricedGrammars.Classical.Calculus.ImplicitAnalytic

/-!
# The tree function on its circle: the Daffodil lemma and the regular points

Let `Φ` be a real polynomial with nonnegative coefficients, `Φ(0) = φ₀ > 0`, and APERIODIC: the
exponents `k` with `φₖ > 0` have greatest common divisor `1`. Let `τ > 0` solve the characteristic
equation `Φ(τ) = τ Φ′(τ)` and let `ρ Φ(τ) = τ`, so that `ρ = τ / Φ(τ)` and `ρ Φ′(τ) = 1`. The tree
function `y = Polynomial.treeFunction Φ`, `y = z Φ(y)`, is continuous on the closed disc
`‖z‖ ≤ ρ` and analytic inside (`PricedGrammars/Classical/SingularityAnalysis/TreeFunction.lean`).
This module proves
that `y(ρ) = τ`, that `‖y(z₀)‖ < τ` at every other point of the circle `‖z₀‖ = ρ` (the Daffodil
lemma), that `1 − z₀ Φ′(y(z₀)) ≠ 0` there, and hence, by the analytic implicit function theorem,
that `y` continues analytically across every point of the circle other than `ρ`: after the
rescaling `z ↦ ρ z` these are the analyticity and circle hypotheses of
`Complex.exists_analyticOnNhd_deltaDomain_of_local_extensions`.

## Main results

* `Polynomial.exists_eval_eq_mul_eval_derivative` — the characteristic equation has a root
  `τ > 0` (`φₖ ≥ 0`, `φ₀ > 0`, some `φₘ > 0` with `m ≥ 2`).
* `Polynomial.eq_of_eval_eq_mul_eval_derivative` — it has at most one root in `[0, ∞)`
  (`φₖ ≥ 0`, `φ₀ > 0`).
* `Polynomial.exists_coeff_pos_of_eval_eq_mul_eval_derivative` — a root forces `Φ` nonlinear:
  some `φₘ > 0` with `m ≥ 2` (`φₖ ≥ 0`, `φ₀ > 0`).
* `Polynomial.treeFunction_ofReal_eq` — `y(ρ) = τ` at the characteristic point.
* `Polynomial.eq_norm_of_norm_aeval_eq_eval_norm` — the equality case of `‖Φ(w)‖ ≤ Φ(‖w‖)`
  under aperiodicity and `φ₀ > 0`: equality forces `w = ‖w‖`.
* `Polynomial.norm_treeFunction_lt` — **the Daffodil lemma**: `‖z₀‖ = ρ`, `z₀ ≠ ρ` give
  `‖y(z₀)‖ < τ`. Hypotheses: `φₖ ≥ 0`, `φ₀ > 0`, aperiodicity, `τ ≥ 0`, `ρ Φ(τ) = τ`; the
  characteristic equation is not used.
* `Polynomial.one_sub_mul_aeval_derivative_treeFunction_ne_zero` — **the regular points**:
  `1 − z₀ Φ′(y(z₀)) ≠ 0` for `‖z₀‖ = ρ`, `z₀ ≠ ρ`, at the characteristic point; its pointwise
  form `Polynomial.one_sub_mul_aeval_derivative_ne_zero_of_norm_lt` (any `‖z‖ ≤ ρ`, `‖w‖ < τ`).
* `Polynomial.exists_analyticOnNhd_ball_eqOn_treeFunction` — at any `z₀` of the closed disc of a
  supersolution radius (`0 ≤ τ`, `ρ Φ(τ) ≤ τ`) with `1 − z₀ Φ′(y(z₀)) ≠ 0`, a function `g`
  analytic on a ball about `z₀`, solving `g = z Φ(g)` there and equal to `y` on the ball's part
  of the closed disc.
* `Polynomial.exists_local_extension_treeFunction` — **the continuation across the circle**: at the
  characteristic point, for every `‖z₀‖ = ρ`, `z₀ ≠ ρ`, such a `g` on a ball about `z₀`, equal to
  `y` on the ball's part of the open disc (the circle hypothesis of the gluing lemma, at radius
  `ρ`).
* `Complex.exists_local_extension_comp_ofReal_mul` — local extensions across the circle of radius
  `ρ > 0` (all points but `ρ`) become local extensions of `z ↦ f(ρ z)` across the unit circle (all
  points but `1`).
* `Polynomial.analyticOnNhd_treeFunction_comp_ofReal_mul`,
  `Polynomial.exists_local_extension_treeFunction_comp_ofReal_mul` — `z ↦ y(ρ z)` is analytic on
  the open unit disc and continues across every unit-circle point other than `1`: the analyticity
  and circle hypotheses of `Complex.exists_analyticOnNhd_deltaDomain_of_local_extensions`.
* Supporting lemmas: `Polynomial.eval_lt_eval_of_coeff_pos` (strict monotonicity on `[0, ∞)` of a
  polynomial with nonnegative coefficients and a positive coefficient of positive degree),
  `Polynomial.eval_derivative_lt_eval_derivative`, `Polynomial.mul_eval_derivative_eq_one`
  (`ρ Φ′(τ) = 1`), `Polynomial.mul_eval_derivative_sub_eval`, `Polynomial.aeval_ofReal_eq_eval`,
  `Polynomial.coeff_derivative_nonneg`, `Polynomial.eval_pos_of_coeff_zero_pos`.

## Modeling decisions

* Aperiodicity is `Φ.support.gcd id = 1`: the `Finset.gcd` of the exponents of the nonzero
  coefficients. The support contains `0` when `φ₀ > 0`, and `gcd 0 k = k`, so this is the gcd of
  `{k ≥ 1 : φₖ > 0}` equal to `1`, as in the classical condition.
* The point `τ` is a hypothesis with its defining equation `Φ(τ) = τ Φ′(τ)`; its existence
  (`Polynomial.exists_eval_eq_mul_eval_derivative`) and uniqueness
  (`Polynomial.eq_of_eval_eq_mul_eval_derivative`) are separate theorems. The radius enters
  through `ρ * Φ.eval τ = τ` rather than as the quotient `τ / Φ(τ)`; the two agree as `Φ(τ) > 0`.
* Nonlinearity of `Φ` is not a hypothesis of the circle results: it follows from the
  characteristic equation and `φ₀ > 0`
  (`Polynomial.exists_coeff_pos_of_eval_eq_mul_eval_derivative`).
* The Daffodil lemma is proved through the tree equation at `z₀`: `‖y(z₀)‖ = τ` would force
  equality in `‖Φ(y(z₀))‖ ≤ Φ(τ)`, which under aperiodicity forces `y(z₀) = τ` and then `z₀ = ρ`.
  The support of the coefficients of `y` is not used.
* A local extension is a function analytic on a ball that agrees with `y` where the ball meets the
  disc, as in `Complex.exists_analyticOnNhd_deltaDomain_of_local_extensions`; it also solves the
  tree equation on its whole ball. The general implicit-function form compares with `y` on the
  ball's part of the CLOSED disc, the circle form on its part of the open disc.

## Scope

* No continuation is proved at `z₀ = ρ`: there `1 − ρ Φ′(τ) = 0`, the implicit function theorem does
  not apply, and the square-root continuation of `y` into a notched neighbourhood of `ρ` (the
  remaining hypothesis of `Complex.exists_analyticOnNhd_deltaDomain_of_local_extensions`) is not
  derived here. No Δ-domain statement is made.
* Polynomial `Φ` only. The Daffodil lemma assumes aperiodicity; the periodic case (such as
  `Φ(w) = 1 + w ^ 2`) is not treated here.
* The local extensions are not shown to be unique or to agree with one another on overlaps
  outside the disc; their radii are not quantified.

## References

* P. Flajolet, R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Lemma IV.1 (the Daffodil lemma), Theorem VI.6 and §VII.3.
* A. Meir, J. W. Moon, *On the altitude of nodes in random trees*, Canad. J. Math. 30 (1978).

## Tags

tree function, Daffodil lemma, aperiodic, implicit function theorem, analytic continuation
-/

@[expose] public section

open Filter Finset Metric Set
open scoped Topology ComplexOrder

noncomputable section

namespace Polynomial

variable {Φ : ℝ[X]} {ρ τ : ℝ}

/-- A real polynomial at a real point, read in `ℂ`. -/
theorem aeval_ofReal_eq_eval (p : ℝ[X]) (x : ℝ) : aeval (x : ℂ) p = ((p.eval x : ℝ) : ℂ) := by
  simpa using aeval_ofReal (K := ℂ) p x

/-- A polynomial with nonnegative coefficients and a positive coefficient of positive degree is
strictly increasing on `[0, ∞)`. -/
theorem eval_lt_eval_of_coeff_pos {p : ℝ[X]} (hp : ∀ n, 0 ≤ p.coeff n) {m : ℕ} (hm : m ≠ 0)
    (hpm : 0 < p.coeff m) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) : p.eval x < p.eval y := by
  rw [eval_eq_sum_range, eval_eq_sum_range]
  exact sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy.le i) (hp i))
    ⟨m, mem_range.2 (Nat.lt_succ_of_le (le_natDegree_of_ne_zero hpm.ne')),
      mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hxy hx hm) hpm⟩

/-- **The derivative keeps nonnegative coefficients**: `Φ′` has nonnegative coefficients when `Φ`
has. -/
theorem coeff_derivative_nonneg (hΦ : ∀ n, 0 ≤ Φ.coeff n) (n : ℕ) :
    0 ≤ (derivative Φ).coeff n := by
  rw [coeff_derivative]
  exact mul_nonneg (hΦ _) (by positivity)

/-- `Φ′` is strictly increasing on `[0, ∞)` when `Φ` has nonnegative coefficients and some
`φₘ > 0` with `m ≥ 2`. -/
theorem eval_derivative_lt_eval_derivative (hΦ : ∀ n, 0 ≤ Φ.coeff n) {m : ℕ} (hm : 2 ≤ m)
    (hpos : 0 < Φ.coeff m) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    (derivative Φ).eval x < (derivative Φ).eval y := by
  refine eval_lt_eval_of_coeff_pos (m := m - 1) (coeff_derivative_nonneg hΦ) (by omega) ?_ hx hxy
  rw [coeff_derivative, Nat.sub_add_cancel (by omega)]
  exact mul_pos hpos (by positivity)

/-- A root of the characteristic equation `Φ(τ) = τ Φ′(τ)` forces `Φ` to be nonlinear when `Φ` has
nonnegative coefficients and `φ₀ > 0`. -/
theorem exists_coeff_pos_of_eval_eq_mul_eval_derivative (hΦ : ∀ n, 0 ≤ Φ.coeff n)
    (h0 : 0 < Φ.coeff 0) {τ : ℝ} (hchar : Φ.eval τ = τ * (derivative Φ).eval τ) :
    ∃ m, 2 ≤ m ∧ 0 < Φ.coeff m := by
  by_contra! h
  have hdeg : Φ.natDegree ≤ 1 := natDegree_le_iff_coeff_eq_zero.2 fun m hm =>
    le_antisymm (h m (by omega)) (hΦ m)
  rw [eq_X_add_C_of_natDegree_le_one hdeg] at hchar
  simp at hchar
  linarith

/-- At the characteristic point (`τ > 0`, `Φ(τ) = τ Φ′(τ)`, `ρ Φ(τ) = τ`), `ρ Φ′(τ) = 1`. -/
theorem mul_eval_derivative_eq_one (hτ : 0 < τ) (hchar : Φ.eval τ = τ * (derivative Φ).eval τ)
    (hρτ : ρ * Φ.eval τ = τ) : ρ * (derivative Φ).eval τ = 1 := by
  have h : τ * (ρ * (derivative Φ).eval τ) = τ * 1 := by
    rw [mul_one]; nth_rw 3 [← hρτ]; rw [hchar]; ring
  exact mul_left_cancel₀ hτ.ne' h

/-- **The aperiodic equality case.** For `Φ` with nonnegative coefficients, `φ₀ > 0` and
aperiodic support, `‖Φ(w)‖ = Φ(‖w‖)` holds only on the nonnegative real axis: `w = ‖w‖`. -/
theorem eq_norm_of_norm_aeval_eq_eval_norm (hΦ : ∀ n, 0 ≤ Φ.coeff n) (h0 : 0 < Φ.coeff 0)
    (hgcd : Φ.support.gcd id = 1) {w : ℂ} (hw : ‖aeval w Φ‖ = Φ.eval ‖w‖) : w = ‖w‖ := by
  set S := aeval w Φ with hS
  set t := ‖w‖ with ht
  have hS0 : 0 < ‖S‖ := by
    rw [hw]
    refine h0.trans_le ?_
    rw [coeff_zero_eq_eval_zero]
    exact eval_le_eval_of_coeff_nonneg hΦ le_rfl (norm_nonneg w)
  have hle : ∀ i ∈ range (Φ.natDegree + 1), Φ.coeff i * ((starRingEnd ℂ) S * w ^ i).re ≤
      Φ.coeff i * (‖S‖ * t ^ i) := fun i _ =>
    mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans
      (by rw [norm_mul, Complex.norm_conj, norm_pow])) (hΦ i)
  have hsum : ∑ i ∈ range (Φ.natDegree + 1), Φ.coeff i * ((starRingEnd ℂ) S * w ^ i).re =
      ∑ i ∈ range (Φ.natDegree + 1), Φ.coeff i * (‖S‖ * t ^ i) := by
    have h1 : ∑ i ∈ range (Φ.natDegree + 1), Φ.coeff i * ((starRingEnd ℂ) S * w ^ i).re =
        ((starRingEnd ℂ) S * S).re := by
      rw [show (starRingEnd ℂ) S * S = (starRingEnd ℂ) S *
          ∑ i ∈ range (Φ.natDegree + 1), Φ.coeff i • w ^ i by rw [← aeval_eq_sum_range],
        mul_sum, Complex.re_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_smul_comm, Complex.smul_re, smul_eq_mul]
    have h2 : ∑ i ∈ range (Φ.natDegree + 1), Φ.coeff i * (‖S‖ * t ^ i) = ‖S‖ * ‖S‖ := by
      rw [show ‖S‖ * ‖S‖ = ‖S‖ * Φ.eval t by rw [← hw], eval_eq_sum_range, mul_sum]
      exact sum_congr rfl fun i _ => by ring
    rw [h1, h2, Complex.conj_mul']
    norm_cast
    ring
  have heq := (sum_eq_sum_iff_of_le hle).1 hsum
  have hconj : (starRingEnd ℂ) S = ‖S‖ := by
    have h := heq 0 (by simp)
    simp only [pow_zero, mul_one] at h
    have hre : ((starRingEnd ℂ) S).re = ‖(starRingEnd ℂ) S‖ := by
      rw [Complex.norm_conj]; exact mul_left_cancel₀ h0.ne' h
    rw [Complex.eq_coe_norm_of_nonneg (Complex.re_eq_norm.1 hre), Complex.norm_conj]
  have hpow : ∀ i ∈ Φ.support, w ^ i = (t : ℂ) ^ i := by
    intro i hi
    have hpos : 0 < Φ.coeff i := (hΦ i).lt_of_ne' (mem_support_iff.1 hi)
    have h := heq i (mem_range.2 (Nat.lt_succ_of_le (le_natDegree_of_mem_supp i hi)))
    rw [hconj, Complex.re_ofReal_mul] at h
    have hre : (w ^ i).re = ‖w ^ i‖ := by
      rw [norm_pow]
      exact mul_left_cancel₀ hS0.ne' (mul_left_cancel₀ hpos.ne' h)
    rw [Complex.eq_coe_norm_of_nonneg (Complex.re_eq_norm.1 hre), norm_pow]
    push_cast
    rfl
  rcases eq_or_ne t 0 with h | h
  · have hw0 : w = 0 := norm_eq_zero.1 h
    simpa [h] using hw0
  · have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast h
    have hu : ∀ i ∈ Φ.support, (w / t) ^ i = 1 := fun i hi => by
      rw [div_pow, hpow i hi, div_self (pow_ne_zero _ ht0)]
    have hdvd : orderOf (w / t) ∣ Φ.support.gcd id :=
      Finset.dvd_gcd fun i hi => orderOf_dvd_of_pow_eq_one (hu i hi)
    rw [hgcd, Nat.dvd_one, orderOf_eq_one_iff, div_eq_one_iff_eq ht0] at hdvd
    exact hdvd

/-- `Φ(x) > 0` on `[0, ∞)`, for `Φ` with nonnegative coefficients and `φ₀ > 0`. -/
theorem eval_pos_of_coeff_zero_pos (hΦ : ∀ n, 0 ≤ Φ.coeff n) (h0 : 0 < Φ.coeff 0) {x : ℝ}
    (hx : 0 ≤ x) : 0 < Φ.eval x := by
  refine h0.trans_le ?_
  rw [coeff_zero_eq_eval_zero]
  exact eval_le_eval_of_coeff_nonneg hΦ le_rfl hx

/-- **The Daffodil lemma.** On the circle `‖z‖ = ρ` of a radius with `ρ Φ(τ) = τ`, `τ ≥ 0`, the
tree function of an aperiodic `Φ` with nonnegative coefficients and `φ₀ > 0` has modulus
`‖y(z)‖ < τ` at every point `z ≠ ρ`. -/
theorem norm_treeFunction_lt (hΦ : ∀ n, 0 ≤ Φ.coeff n) (h0 : 0 < Φ.coeff 0)
    (hgcd : Φ.support.gcd id = 1) (hτ : 0 ≤ τ) (hρτ : ρ * Φ.eval τ = τ) {z : ℂ}
    (hz : ‖z‖ = ρ) (hzρ : z ≠ ρ) : ‖Φ.treeFunction z‖ < τ := by
  have hle := norm_treeFunction_le hΦ hτ hρτ.le hz.le
  refine hle.lt_of_ne fun heq => hzρ ?_
  have hfe := treeFunction_eq_mul_aeval hΦ hτ hρτ.le hz.le
  have hρ0 : 0 < ρ := by
    refine (hz ▸ norm_nonneg z).lt_of_ne fun h => hzρ ?_
    rw [← h, norm_eq_zero.1 (hz.trans h.symm)]
    simp
  have hΦτ := eval_pos_of_coeff_zero_pos hΦ h0 hτ
  have hnorm : ‖aeval (Φ.treeFunction z) Φ‖ = Φ.eval ‖Φ.treeFunction z‖ := by
    have h := congrArg norm hfe
    rw [norm_mul, hz, heq, ← hρτ] at h
    rw [heq]
    exact (mul_left_cancel₀ hρ0.ne' h).symm
  have hw := eq_norm_of_norm_aeval_eq_eval_norm hΦ h0 hgcd hnorm
  rw [heq] at hw
  rw [hw, aeval_ofReal_eq_eval] at hfe
  have h1 : z * ((Φ.eval τ : ℝ) : ℂ) = (ρ : ℂ) * ((Φ.eval τ : ℝ) : ℂ) := by
    rw [← hfe]; exact_mod_cast hρτ.symm
  exact mul_right_cancel₀ (by exact_mod_cast hΦτ.ne') h1

/-- At the characteristic point (`τ > 0`, `Φ(τ) = τ Φ′(τ)`, `ρ Φ(τ) = τ`) of `Φ` with nonnegative
coefficients and `φ₀ > 0`, `1 − z Φ′(w) ≠ 0` whenever `‖z‖ ≤ ρ` and `‖w‖ < τ`. -/
theorem one_sub_mul_aeval_derivative_ne_zero_of_norm_lt (hΦ : ∀ n, 0 ≤ Φ.coeff n)
    (h0 : 0 < Φ.coeff 0) (hτ : 0 < τ) (hchar : Φ.eval τ = τ * (derivative Φ).eval τ)
    (hρτ : ρ * Φ.eval τ = τ) {z w : ℂ} (hz : ‖z‖ ≤ ρ) (hw : ‖w‖ < τ) :
    1 - z * aeval w (derivative Φ) ≠ 0 := by
  intro h
  obtain ⟨m, hm, hpos⟩ := exists_coeff_pos_of_eval_eq_mul_eval_derivative hΦ h0 hchar
  have hρ0 : 0 < ρ := by
    by_contra! hρ
    have := mul_nonpos_of_nonpos_of_nonneg hρ (eval_nonneg_of_coeff_nonneg hΦ hτ.le)
    linarith
  have hlt : ‖z * aeval w (derivative Φ)‖ < 1 := by
    rw [norm_mul]
    calc ‖z‖ * ‖aeval w (derivative Φ)‖ ≤ ρ * (derivative Φ).eval ‖w‖ :=
          mul_le_mul hz (norm_aeval_le_eval_norm (coeff_derivative_nonneg hΦ) w)
            (norm_nonneg _) hρ0.le
      _ < ρ * (derivative Φ).eval τ :=
          mul_lt_mul_of_pos_left (eval_derivative_lt_eval_derivative hΦ hm hpos
            (norm_nonneg w) hw) hρ0
      _ = 1 := mul_eval_derivative_eq_one hτ hchar hρτ
  rw [← sub_eq_zero.1 h, norm_one] at hlt
  exact lt_irrefl _ hlt

/-- **The regular points.** At the characteristic point (`τ > 0`, `Φ(τ) = τ Φ′(τ)`, `ρ Φ(τ) = τ`),
`1 − z Φ′(y(z)) ≠ 0` at every point `z ≠ ρ` of the circle `‖z‖ = ρ` (aperiodic `Φ`, nonnegative
coefficients, `φ₀ > 0`). -/
theorem one_sub_mul_aeval_derivative_treeFunction_ne_zero (hΦ : ∀ n, 0 ≤ Φ.coeff n)
    (h0 : 0 < Φ.coeff 0) (hgcd : Φ.support.gcd id = 1) (hτ : 0 < τ)
    (hchar : Φ.eval τ = τ * (derivative Φ).eval τ) (hρτ : ρ * Φ.eval τ = τ) {z : ℂ}
    (hz : ‖z‖ = ρ) (hzρ : z ≠ ρ) : 1 - z * aeval (Φ.treeFunction z) (derivative Φ) ≠ 0 :=
  one_sub_mul_aeval_derivative_ne_zero_of_norm_lt hΦ h0 hτ hchar hρτ hz.le
    (norm_treeFunction_lt hΦ h0 hgcd hτ.le hρτ hz hzρ)

/-- **The implicit-function continuation.** At a point `z₀` of the closed disc of a supersolution
radius where `1 − z₀ Φ′(y(z₀)) ≠ 0`, and for `Φ` with nonnegative coefficients, the tree function
continues to a solution `g = z Φ(g)` analytic on a ball about `z₀`, equal to `y` on the ball's part
of the closed disc. -/
theorem exists_analyticOnNhd_ball_eqOn_treeFunction (hΦ : ∀ n, 0 ≤ Φ.coeff n) (hτ : 0 ≤ τ)
    (hρτ : ρ * Φ.eval τ ≤ τ) {z₀ : ℂ} (hz₀ : ‖z₀‖ ≤ ρ)
    (hne : 1 - z₀ * aeval (Φ.treeFunction z₀) (derivative Φ) ≠ 0) :
    ∃ r > 0, ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball z₀ r) ∧
      EqOn Φ.treeFunction g (ball z₀ r ∩ closedBall 0 ρ) ∧
      ∀ z ∈ ball z₀ r, g z = z * aeval (g z) Φ := by
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans hz₀
  set w₀ := Φ.treeFunction z₀ with hw₀
  set F : ℂ × ℂ → ℂ := fun v => v.2 - v.1 * aeval v.2 Φ with hFdef
  have hF : AnalyticAt ℂ F (z₀, w₀) :=
    analyticAt_snd.sub (analyticAt_fst.mul (analyticAt_snd.aeval_polynomial Φ))
  set c := 1 - z₀ * aeval w₀ (derivative Φ) with hc
  have hJ : HasFDerivAt (fun w => F (z₀, w)) (ContinuousLinearMap.toSpanSingleton ℂ c) w₀ := by
    have h : HasDerivAt (fun w => w - z₀ * aeval w Φ) c w₀ := by
      simpa [hc] using
        (hasDerivAt_id' w₀).fun_sub ((Polynomial.hasDerivAt_aeval Φ w₀).const_mul z₀)
    exact h.hasFDerivAt
  have hinv : (ContinuousLinearMap.toSpanSingleton ℂ c).IsInvertible :=
    ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 c hne), by ext; simp⟩
  obtain ⟨ψ, hψa, -, hψeq, hψuniq⟩ := hF.exists_implicitFunction hJ hinv
  have hsol : ∀ z, ‖z‖ ≤ ρ → F (z, Φ.treeFunction z) = 0 := fun z hz => by
    simp only [hFdef]
    rw [sub_eq_zero]
    exact treeFunction_eq_mul_aeval hΦ hτ hρτ hz
  have hFu : F (z₀, w₀) = 0 := hsol z₀ hz₀
  have hcont : ContinuousWithinAt Φ.treeFunction (closedBall 0 ρ) z₀ :=
    continuousOn_treeFunction hΦ hρ hτ hρτ z₀ (mem_closedBall_zero_iff.2 hz₀)
  have htend : Tendsto (fun z => (z, Φ.treeFunction z)) (𝓝[closedBall 0 ρ] z₀)
      (𝓝 (z₀, w₀)) :=
    continuousWithinAt_id.prodMk hcont
  have h1 : ∀ᶠ z in 𝓝[closedBall 0 ρ] z₀, ψ z = Φ.treeFunction z := by
    filter_upwards [htend.eventually hψuniq, self_mem_nhdsWithin] with z hz hzB
    rw [hFu] at hz
    exact hz.1 (hsol z (mem_closedBall_zero_iff.1 hzB))
  rw [eventually_nhdsWithin_iff] at h1
  obtain ⟨r, hr, hball⟩ :=
    Metric.eventually_nhds_iff_ball.1 (h1.and (hψa.eventually_analyticAt.and hψeq))
  refine ⟨r, hr, ψ, fun z hz => (hball z hz).2.1, fun z hz => ((hball z hz.1).1 hz.2).symm,
    fun z hz => ?_⟩
  have h := (hball z hz).2.2
  rw [hFu] at h
  simp only [hFdef] at h
  exact sub_eq_zero.1 h

/-- **Continuation across the circle.** At the characteristic point (`τ > 0`, `Φ(τ) = τ Φ′(τ)`,
`ρ Φ(τ) = τ`), the tree function of an aperiodic `Φ` (nonnegative coefficients, `φ₀ > 0`) continues
analytically across every point `z₀ ≠ ρ` of the circle `‖z₀‖ = ρ`, by a local solution of the tree
equation. -/
theorem exists_local_extension_treeFunction (hΦ : ∀ n, 0 ≤ Φ.coeff n) (h0 : 0 < Φ.coeff 0)
    (hgcd : Φ.support.gcd id = 1) (hτ : 0 < τ) (hchar : Φ.eval τ = τ * (derivative Φ).eval τ)
    (hρτ : ρ * Φ.eval τ = τ) :
    ∀ z₀ : ℂ, ‖z₀‖ = ρ → z₀ ≠ ρ → ∃ r > 0, ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball z₀ r) ∧
      EqOn Φ.treeFunction g (ball z₀ r ∩ ball 0 ρ) ∧ ∀ z ∈ ball z₀ r, g z = z * aeval (g z) Φ := by
  intro z₀ hz₀ hne
  obtain ⟨r, hr, g, hg, hfg, hgeq⟩ := exists_analyticOnNhd_ball_eqOn_treeFunction hΦ hτ.le
    hρτ.le hz₀.le
    (one_sub_mul_aeval_derivative_treeFunction_ne_zero hΦ h0 hgcd hτ hchar hρτ hz₀ hne)
  exact ⟨r, hr, g, hg, hfg.mono (inter_subset_inter_right _ ball_subset_closedBall), hgeq⟩

/-- At the characteristic point (`τ > 0`, `Φ(τ) = τ Φ′(τ)`, `ρ Φ(τ) = τ`) of `Φ` with nonnegative
coefficients and `φ₀ > 0`, the tree function reaches `y(ρ) = τ`. -/
theorem treeFunction_ofReal_eq (hΦ : ∀ n, 0 ≤ Φ.coeff n) (h0 : 0 < Φ.coeff 0) (hτ : 0 < τ)
    (hchar : Φ.eval τ = τ * (derivative Φ).eval τ) (hρτ : ρ * Φ.eval τ = τ) :
    Φ.treeFunction ρ = τ := by
  obtain ⟨m, hm, hpos⟩ := exists_coeff_pos_of_eval_eq_mul_eval_derivative hΦ h0 hchar
  have hΦτ := eval_pos_of_coeff_zero_pos hΦ h0 hτ.le
  have hρ : 0 < ρ := by
    by_contra! hρ
    nlinarith
  obtain ⟨t, ⟨ht0, htτ⟩, ht⟩ :=
    exists_treeFunction_ofReal_eq hΦ hτ.le hρτ.le hρ.le le_rfl
  have hfe := treeFunction_eq_mul_aeval hΦ hτ.le hρτ.le (z := ρ)
    (by rw [Complex.norm_real, Real.norm_of_nonneg hρ.le])
  rw [ht, aeval_ofReal_eq_eval] at hfe
  have hfe' : t = ρ * Φ.eval t := by exact_mod_cast hfe
  rw [ht]
  congr 1
  by_contra hne
  have hlt : t < τ := lt_of_le_of_ne htτ hne
  obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_slope (fun x => Φ.eval x) hlt
    Φ.continuous.continuousOn Φ.differentiable.differentiableOn
  rw [Polynomial.deriv, eq_div_iff (sub_ne_zero.2 hlt.ne')] at hderiv
  have hcτ := eval_derivative_lt_eval_derivative hΦ hm hpos (ht0.trans hc.1.le) hc.2
  have h1 := mul_eval_derivative_eq_one hτ hchar hρτ
  nlinarith [mul_pos (mul_pos hρ (sub_pos.2 hlt)) (sub_pos.2 hcτ)]

/-- **Uniqueness of the characteristic point**: `Φ(τ) = τ Φ′(τ)` has at most one root in
`[0, ∞)` when `Φ` has nonnegative coefficients and `φ₀ > 0`. -/
theorem eq_of_eval_eq_mul_eval_derivative (hΦ : ∀ n, 0 ≤ Φ.coeff n) (h0 : 0 < Φ.coeff 0)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hs' : Φ.eval s = s * (derivative Φ).eval s)
    (ht' : Φ.eval t = t * (derivative Φ).eval t) : s = t := by
  obtain ⟨m, hm, hpos⟩ := exists_coeff_pos_of_eval_eq_mul_eval_derivative hΦ h0 hs'
  have key : ∀ {a b : ℝ}, 0 ≤ a → a < b → Φ.eval a = a * (derivative Φ).eval a →
      Φ.eval b = b * (derivative Φ).eval b → False := by
    intro a b ha hab ha' hb'
    obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_slope (fun x => Φ.eval x) hab
      Φ.continuous.continuousOn Φ.differentiable.differentiableOn
    rw [Polynomial.deriv, eq_div_iff (sub_ne_zero.2 hab.ne')] at hderiv
    have hcb := eval_derivative_lt_eval_derivative hΦ hm hpos (ha.trans hc.1.le) hc.2
    have hab' := eval_le_eval_of_coeff_nonneg (coeff_derivative_nonneg hΦ) ha hab.le
    nlinarith [mul_pos (sub_pos.2 hab) (sub_pos.2 hcb), mul_nonneg ha (sub_nonneg.2 hab')]
  rcases lt_trichotomy s t with h | h | h
  · exact (key hs h hs' ht').elim
  · exact h
  · exact (key ht h ht' hs').elim

/-- `x Φ′(x) − Φ(x) = ∑ φₙ (n − 1) xⁿ`. -/
theorem mul_eval_derivative_sub_eval (x : ℝ) :
    x * (derivative Φ).eval x - Φ.eval x = Φ.sum fun n a => a * ((n : ℝ) - 1) * x ^ n := by
  rw [derivative_eval, eval_eq_sum, sum_def, sum_def, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  rcases n with _ | n
  · simp
  · simp only [Nat.add_sub_cancel, pow_succ]
    push_cast
    ring

/-- **Existence of the characteristic point**: `Φ(τ) = τ Φ′(τ)` has a root `τ > 0` when `Φ` has
nonnegative coefficients, `φ₀ > 0` and some `φₘ > 0` with `m ≥ 2`. -/
theorem exists_eval_eq_mul_eval_derivative (hΦ : ∀ n, 0 ≤ Φ.coeff n) (h0 : 0 < Φ.coeff 0)
    {m : ℕ} (hm : 2 ≤ m) (hpos : 0 < Φ.coeff m) :
    ∃ τ, 0 < τ ∧ Φ.eval τ = τ * (derivative Φ).eval τ := by
  set G : ℝ → ℝ := fun x => x * (derivative Φ).eval x - Φ.eval x with hG
  have hGc : Continuous G := by fun_prop
  have hG0 : G 0 = -Φ.coeff 0 := by simp [hG, coeff_zero_eq_eval_zero]
  set x := 1 + Φ.coeff 0 / Φ.coeff m with hx
  have hx1 : 1 ≤ x := by have := div_pos h0 hpos; linarith
  have hGx : 0 ≤ G x := by
    have hsum : ∀ n ∈ Φ.support, 0 ≤ Φ.coeff n * ((n : ℝ) - 1) * x ^ n +
        (if n = 0 then Φ.coeff n else 0) := fun n _ => by
      rcases n with _ | n
      · simp
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, add_zero]
        push_cast
        exact mul_nonneg (mul_nonneg (hΦ _) (by simp)) (by positivity)
    have hle := single_le_sum hsum (mem_support_iff.2 hpos.ne')
    have hGsum : G x = ∑ n ∈ Φ.support, Φ.coeff n * ((n : ℝ) - 1) * x ^ n := by
      simp only [hG]
      rw [mul_eval_derivative_sub_eval, sum_def]
    rw [sum_add_distrib, sum_ite_eq', if_pos (mem_support_iff.2 h0.ne'), ← hGsum,
      if_neg (by omega)] at hle
    have hxm : x ≤ x ^ m := le_self_pow₀ hx1 (by omega)
    have hm1 : (1 : ℝ) ≤ (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have h1 : Φ.coeff m * x ≤ Φ.coeff m * ((m : ℝ) - 1) * x ^ m := by
      have := mul_le_mul hm1 hxm (by linarith) (by linarith)
      nlinarith
    have h2 : Φ.coeff m * x = Φ.coeff m + Φ.coeff 0 := by
      rw [hx, mul_add, mul_one, mul_div_cancel₀ _ hpos.ne']
    linarith
  obtain ⟨τ, hτ, hGτ⟩ := intermediate_value_Icc (zero_le_one.trans hx1) hGc.continuousOn
    ⟨hG0 ▸ neg_nonpos.2 h0.le, hGx⟩
  refine ⟨τ, hτ.1.lt_of_ne fun h => ?_, ?_⟩
  · rw [← h, hG0] at hGτ
    linarith
  · simp only [hG] at hGτ
    linarith

end Polynomial

namespace Complex

/-- **Rescaling to the unit circle.** If `ρ > 0` and `f` has a local analytic extension across every
point `z₀ ≠ ρ` of the circle `‖z₀‖ = ρ` (agreeing with `f` on the ball's part of the open disc of
radius `ρ`), then `z ↦ f(ρ z)` has one across every point `z₀ ≠ 1` of the unit circle. -/
theorem exists_local_extension_comp_ofReal_mul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℂ → E} {ρ : ℝ} (hρ : 0 < ρ)
    (h : ∀ z₀ : ℂ, ‖z₀‖ = ρ → z₀ ≠ ρ → ∃ r > 0, ∃ g : ℂ → E,
      AnalyticOnNhd ℂ g (ball z₀ r) ∧ EqOn f g (ball z₀ r ∩ ball 0 ρ)) :
    ∀ z₀ : ℂ, ‖z₀‖ = 1 → z₀ ≠ 1 → ∃ r > 0, ∃ g : ℂ → E,
      AnalyticOnNhd ℂ g (ball z₀ r) ∧ EqOn (fun z => f (ρ * z)) g (ball z₀ r ∩ ball 0 1) := by
  intro z₀ hz₀ hne
  have hρC : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hnorm : ∀ z : ℂ, ‖(ρ : ℂ) * z‖ = ρ * ‖z‖ := fun z => by
    rw [norm_mul, norm_real, Real.norm_of_nonneg hρ.le]
  obtain ⟨r, hr, g, hg, hfg⟩ := h (ρ * z₀) (by rw [hnorm, hz₀, mul_one]) fun h' =>
    hne (mul_left_cancel₀ hρC (by rw [h', mul_one]))
  have hmaps : ∀ z ∈ ball z₀ (r / ρ), (ρ : ℂ) * z ∈ ball ((ρ : ℂ) * z₀) r := fun z hz => by
    rw [mem_ball, dist_eq_norm, ← mul_sub, hnorm]
    rw [mem_ball, dist_eq_norm] at hz
    rwa [lt_div_iff₀' hρ] at hz
  refine ⟨r / ρ, div_pos hr hρ, fun z => g (ρ * z), fun z hz => ?_, fun z hz => ?_⟩
  · exact (hg _ (hmaps z hz)).comp (analyticAt_const.mul analyticAt_id)
  · refine hfg ⟨hmaps z hz.1, ?_⟩
    rw [mem_ball_zero_iff, hnorm]
    have := mem_ball_zero_iff.1 hz.2
    nlinarith

end Complex

namespace Polynomial

variable {Φ : ℝ[X]} {ρ τ : ℝ}

/-- The rescaled tree function `z ↦ y(ρ z)` is analytic on the open unit disc, for a supersolution
radius `ρ > 0` and `Φ` with nonnegative coefficients. -/
theorem analyticOnNhd_treeFunction_comp_ofReal_mul (hΦ : ∀ n, 0 ≤ Φ.coeff n) (hρ : 0 < ρ)
    (hτ : 0 ≤ τ) (hρτ : ρ * Φ.eval τ ≤ τ) :
    AnalyticOnNhd ℂ (fun z => Φ.treeFunction (ρ * z)) (ball 0 1) := by
  intro z hz
  refine (analyticOnNhd_treeFunction hΦ hτ hρτ _ ?_).comp (analyticAt_const.mul analyticAt_id)
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  have := mem_ball_zero_iff.1 hz
  nlinarith

/-- The rescaled tree function `z ↦ y(ρ z)` of an aperiodic `Φ` with nonnegative coefficients and
`φ₀ > 0`, at the characteristic point (`τ > 0`, `Φ(τ) = τ Φ′(τ)`, `ρ Φ(τ) = τ`), continues
analytically across every point `z₀ ≠ 1` of the unit circle: the circle hypothesis of
`Complex.exists_analyticOnNhd_deltaDomain_of_local_extensions`. -/
theorem exists_local_extension_treeFunction_comp_ofReal_mul (hΦ : ∀ n, 0 ≤ Φ.coeff n)
    (h0 : 0 < Φ.coeff 0) (hgcd : Φ.support.gcd id = 1) (hτ : 0 < τ)
    (hchar : Φ.eval τ = τ * (derivative Φ).eval τ) (hρτ : ρ * Φ.eval τ = τ) :
    ∀ z₀ : ℂ, ‖z₀‖ = 1 → z₀ ≠ 1 → ∃ r > 0, ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball z₀ r) ∧
      EqOn (fun z => Φ.treeFunction (ρ * z)) g (ball z₀ r ∩ ball 0 1) := by
  have hρ : 0 < ρ := by
    have := eval_pos_of_coeff_zero_pos hΦ h0 hτ.le
    by_contra! hρ
    nlinarith
  refine Complex.exists_local_extension_comp_ofReal_mul hρ fun z₀ hz₀ hne => ?_
  obtain ⟨r, hr, g, hg, hfg, -⟩ :=
    exists_local_extension_treeFunction hΦ h0 hgcd hτ hchar hρτ z₀ hz₀ hne
  exact ⟨r, hr, g, hg, hfg⟩

end Polynomial
