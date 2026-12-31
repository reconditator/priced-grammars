/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import PricedGrammars.Classical.SingularityAnalysis.TreeSystemCircle
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import PricedGrammars.Classical.NonnegMatrix.Perron
import PricedGrammars.Classical.NonnegMatrix.Primitive
import PricedGrammars.Classical.SingularityAnalysis.TreeFunction

/-!
# The tree function of a polynomial system

Let `𝔉` be a monotone polynomial system on a finite set `V` (nonnegative coefficients). The system
`Y = z 𝔉(Y)` has a solution `y(z) = (y_R(z))_R` in power series with `y(0) = 0` and nonnegative
coefficients, built here by Picard iteration in `ℝ[X]^V`. For every radius `ρ ≥ 0` with a
supersolution `τ ≥ 0`, `ρ 𝔉(τ) ≤ τ` coordinatewise, the series converge absolutely on the closed
disc `‖z‖ ≤ ρ`, are bounded there by `τ`, are continuous there and analytic inside, and `y` solves
`y(z) = z 𝔉(y(z))` on the whole closed disc. When every coordinate has two consecutive positive
coefficients, `‖y_R(z)‖ < τ_R` on the circle `‖z‖ = ρ` away from `ρ` (the multitype Daffodil lemma);
with moreover `τ > 0`, `τ = ρ 𝔉(τ)`, `ρ 𝔉′(τ)` irreducible and `𝔉` nonlinear, `y` continues
analytically across every such circle point when the spectral radius of `ρ 𝔉′(τ)` is at most `1`,
under the same coefficient hypothesis, and `y(ρ) = τ` when `ρ 𝔉′(τ)` fixes a strictly positive
vector.

## Main definitions

* `MonotonePolySystem.treeIterate` — the Picard iterates `y⁽ʲ⁾`, polynomials with `y⁽⁰⁾ = 0`.
* `MonotonePolySystem.treeCoeff` — the coefficient `[zⁿ] y_R`.
* `MonotonePolySystem.treeFunction` — the tree function `z ↦ (∑' n, [zⁿ] y_R zⁿ)_R` on `ℂ`.

## Main results

The results at a radius `ρ` assume a supersolution there, `0 ≤ τ` and `ρ 𝔉(τ) ≤ τ`
coordinatewise, with `0 ≤ ρ` where it is a hypothesis.

* `MonotonePolySystem.coeff_treeIterate_of_le`, `MonotonePolySystem.treeCoeff_nonneg`,
  `MonotonePolySystem.coeff_treeIterate_le_treeCoeff` — the coefficients stabilise along the
  iteration and increase to `[zⁿ] y_R ≥ 0`.
* `MonotonePolySystem.summable_treeCoeff_mul_pow`, `MonotonePolySystem.tsum_treeCoeff_mul_pow_le`
  — `∑ [zⁿ] y_R ρⁿ` converges, with sum at most `τ_R`.
* `MonotonePolySystem.treeFunction_eq_smul_evalComplex` — **the tree equation and the bound**:
  on `‖z‖ ≤ ρ`, `y(z) = z 𝔉(y(z))` and `‖y_R(z)‖ ≤ τ_R`.
* `MonotonePolySystem.hasFPowerSeriesOnBall_treeFunction`,
  `MonotonePolySystem.analyticOnNhd_treeFunction`, `MonotonePolySystem.continuousOn_treeFunction`
  — the power series of each coordinate on the open disc (`ρ > 0`), analyticity on the open
  disc, continuity on the closed disc.
* `MonotonePolySystem.norm_treeFunction_lt` — **the multitype Daffodil lemma**: `ρ > 0`, a
  supersolution, every coordinate with two consecutive positive coefficients, `‖z‖ = ρ`,
  `z ≠ ρ` give `‖y_R(z)‖ < τ_R` for every `R`.
* `MonotonePolySystem.exists_local_extension_treeFunction` — **the continuation across the
  circle**: `ρ > 0`, `τ > 0`, `τ = ρ 𝔉(τ)`, `ρ 𝔉′(τ)` irreducible of spectral radius at most `1`,
  a monomial of total degree at least two with positive coefficient, and the coefficient
  hypothesis of the Daffodil lemma give, at every `‖z₀‖ = ρ`, `z₀ ≠ ρ`, a function analytic on a
  ball about `z₀` equal to `y` on the ball's part of the open disc.
* `MonotonePolySystem.treeFunction_ofReal_eq` — `y(ρ) = τ` when `ρ > 0`, `τ > 0`,
  `τ = ρ 𝔉(τ)`, `ρ 𝔉′(τ)` irreducible with a strictly positive vector `v`, `ρ 𝔉′(τ) v = v`, and
  a monomial of total degree at least two with positive coefficient.
* `Complex.norm_tsum_ofReal_mul_pow_lt` — a power series with nonnegative coefficients, two of
  them consecutive and positive, summable at `ρ`, is strictly dominated at every point `z ≠ ρ`
  of the circle `‖z‖ = ρ` by its value at `ρ`.
* Supporting lemmas: `Polynomial.coeff_prod_nonneg`, `Polynomial.coeff_prod_le_coeff_prod`
  (finite products of real polynomials with nonnegative coefficients),
  `MonotonePolySystem.hasDerivAt_evalReal_add_smul` (the derivative of `𝔉_R` along a line is
  `(𝔉′ d)_R`), `MonotonePolySystem.X_pow_dvd_treeIterate_succ_sub`,
  `MonotonePolySystem.eval_treeIterate_mem_Icc`, `MonotonePolySystem.tendsto_aeval_treeIterate`.

## Modeling decisions

* The tree function is built as the single-type `Polynomial.treeFunction` is, coordinatewise:
  `y⁽ʲ⁺¹⁾_R = X · 𝔉_R(y⁽ʲ⁾)` in `ℝ[X]`. As `X ^ (j + 1)` divides `y⁽ʲ⁺¹⁾_R − y⁽ʲ⁾_R`, the
  `n`-th coefficient is the same in every iterate from the `n`-th on; `treeCoeff` reads it at
  `j = n + 1`.
* `treeFunction` is the sum `∑' n, [zⁿ] y_R zⁿ` on all of `ℂ`; off the disc of convergence the
  sum is `0` by the convention for non-summable families, and no statement here reads such a
  value: every statement about `y(z)` carries `‖z‖ ≤ ρ` (or `‖z‖ < ρ`) with a supersolution at
  `ρ`.
* The radius is a parameter `ρ` with a supersolution `τ`, not the radius of convergence. The
  characteristic point of the system (`τ = ρ 𝔉(τ)` and spectral radius `1` of `ρ 𝔉′(τ)`) is one
  such pair; it enters through the hypotheses of each theorem, not as a definition.
* Aperiodicity is stated through the tree function's coefficients: each coordinate has two
  consecutive positive coefficients. Its derivation from a condition on `𝔉` is not part of this
  module.
* `y(ρ) = τ` rests on a comparison of `τ − y(ρ)` with the Perron vectors of `ρ 𝔉′(τ)`; a left
  Perron vector is obtained from irreducibility, the right one `v` is a hypothesis.

## Scope

* No continuation is proved at `z₀ = ρ`: the square-root singularity is
  `Classical/SingularityAnalysis/TreeSystemIrreducibleSizeLaw.lean`'s, as are the analytic extension
  to a Δ-domain and the coefficient asymptotics.
* The radius of convergence is not identified; the solution of `Y = z 𝔉(Y)` is not shown unique,
  nor identified with `MonotonePolySystem.leastSolution` of the system `z 𝔉`.
* The local extensions are not shown here to agree with one another outside the disc (the
  Δ-domain gluing in `TreeSystemSimpleCriticalTransfer.lean` does that); their radii are not
  quantified.
* The Daffodil lemma keeps its coefficient hypothesis; a system without it (such as
  `𝔉(Y) = 1 + Y ^ 2`) is not treated here.
* Polynomial systems only.

## References

* P. Flajolet, R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Lemma IV.1 and §VII.6.
* M. Drmota, *Systems of functional equations*, Random Structures Algorithms 10 (1997).

## Tags

polynomial system, tree function, Picard iteration, Daffodil lemma, analytic continuation
-/

@[expose] public section

open Filter Finset Metric Polynomial Matrix
open scoped Topology

noncomputable section

namespace Polynomial

variable {ι : Type*}

/-- A finite product of real polynomials with nonnegative coefficients has nonnegative
coefficients. -/
theorem coeff_prod_nonneg (s : Finset ι) {p : ι → ℝ[X]} (hp : ∀ i ∈ s, ∀ n, 0 ≤ (p i).coeff n) :
    ∀ n, 0 ≤ (∏ i ∈ s, p i).coeff n :=
  Finset.prod_induction _ (fun q : ℝ[X] => ∀ n, 0 ≤ q.coeff n)
    (fun _ _ ha hb => coeff_mul_nonneg ha hb)
    (fun n => by rw [coeff_one]; split_ifs <;> norm_num) hp

/-- A finite product of real polynomials with nonnegative coefficients is monotone in each factor,
coefficientwise. -/
theorem coeff_prod_le_coeff_prod (s : Finset ι) {p q : ι → ℝ[X]}
    (hp : ∀ i ∈ s, ∀ n, 0 ≤ (p i).coeff n) (hpq : ∀ i ∈ s, ∀ n, (p i).coeff n ≤ (q i).coeff n) :
    ∀ n, (∏ i ∈ s, p i).coeff n ≤ (∏ i ∈ s, q i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => intro n; rfl
  | insert i s hi ih =>
    intro n
    rw [prod_insert hi, prod_insert hi]
    exact coeff_mul_le_coeff_mul (hp i (mem_insert_self i s))
      (coeff_prod_nonneg s fun j hj => hp j (mem_insert_of_mem hj))
      (hpq i (mem_insert_self i s))
      (ih (fun j hj => hp j (mem_insert_of_mem hj)) fun j hj => hpq j (mem_insert_of_mem hj)) n

end Polynomial

namespace Complex

/-- `‖a + b z‖ < a + b ρ` for `a, b > 0` at every point `z ≠ ρ` of the circle `‖z‖ = ρ`. -/
theorem norm_ofReal_add_mul_lt {a b ρ : ℝ} {z : ℂ} (ha : 0 < a) (hb : 0 < b) (hz : ‖z‖ = ρ)
    (hzρ : z ≠ ρ) : ‖(a : ℂ) + b * z‖ < a + b * ρ := by
  have h2 : z.re ^ 2 + z.im ^ 2 = ρ ^ 2 := by
    rw [← hz, Complex.sq_norm, normSq_apply]; ring
  have hre : z.re < ρ := by
    refine lt_of_le_of_ne (hz ▸ re_le_norm z) fun h => hzρ ?_
    have him : z.im = 0 := by
      have : z.im ^ 2 = 0 := by rw [h] at h2; linarith
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    exact Complex.ext (by simpa using h) (by simpa using him)
  have hρ : 0 ≤ ρ := hz ▸ norm_nonneg z
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  rw [Complex.sq_norm, normSq_apply]
  simp only [add_re, ofReal_re, mul_re, ofReal_im, zero_mul, sub_zero, add_im, mul_im, zero_add]
  have key : (a + b * z.re) * (a + b * z.re) + (b * z.im + 0) * (b * z.im + 0) =
      a ^ 2 + 2 * a * b * z.re + b ^ 2 * ρ ^ 2 := by
    rw [← h2]; ring
  rw [key]
  nlinarith [mul_pos (mul_pos ha hb) (sub_pos.2 hre)]

/-- **Strict domination on the circle.** A power series with nonnegative coefficients `aₙ`,
summable at `ρ`, with two consecutive positive coefficients, satisfies
`‖∑ aₙ zⁿ‖ < ∑ aₙ ρⁿ` at every point `z ≠ ρ` of the circle `‖z‖ = ρ`. -/
theorem norm_tsum_ofReal_mul_pow_lt {a : ℕ → ℝ} {ρ : ℝ} {z : ℂ} (ha : ∀ n, 0 ≤ a n)
    (hs : Summable fun n => a n * ρ ^ n) {m : ℕ} (hm : 0 < a m) (hm1 : 0 < a (m + 1))
    (hz : ‖z‖ = ρ) (hzρ : z ≠ ρ) : ‖∑' n, (a n : ℂ) * z ^ n‖ < ∑' n, a n * ρ ^ n := by
  have hnorm : ∀ n, ‖(a n : ℂ) * z ^ n‖ = a n * ρ ^ n := fun n => by
    rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg (ha n), hz]
  have hf : Summable fun n => (a n : ℂ) * z ^ n :=
    Summable.of_norm (by simpa only [hnorm] using hs)
  have hρ : 0 < ρ := by
    refine (hz ▸ norm_nonneg z : 0 ≤ ρ).lt_of_ne fun h => hzρ ?_
    subst h; simpa using hz
  rw [← hf.sum_add_tsum_compl (s := {m, m + 1}), ← hs.sum_add_tsum_compl (s := {m, m + 1})]
  refine (norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le ?_ ?_)
  · rw [sum_pair (by omega), sum_pair (by omega)]
    have h := norm_ofReal_add_mul_lt hm hm1 hz hzρ
    have hpow : 0 < ρ ^ m := pow_pos hρ m
    calc ‖(a m : ℂ) * z ^ m + (a (m + 1) : ℂ) * z ^ (m + 1)‖
        = ρ ^ m * ‖(a m : ℂ) + a (m + 1) * z‖ := by
          rw [← hz, ← norm_pow, ← norm_mul]; ring_nf
      _ < ρ ^ m * (a m + a (m + 1) * ρ) := mul_lt_mul_of_pos_left h hpow
      _ = a m * ρ ^ m + a (m + 1) * ρ ^ (m + 1) := by ring
  · refine (norm_tsum_le_tsum_norm ?_).trans (le_of_eq (tsum_congr fun n => hnorm n))
    exact (hs.subtype _).congr fun n => (hnorm n).symm

end Complex

namespace MonotonePolySystem

variable {V : Type*} [Fintype V] (F : MonotonePolySystem V)

/-- The Picard iterates `y⁽⁰⁾ = 0`, `y⁽ʲ⁺¹⁾_R = X · 𝔉_R(y⁽ʲ⁾)` in `ℝ[X]^V`. -/
noncomputable def treeIterate : ℕ → V → Polynomial ℝ
  | 0 => 0
  | j + 1 => fun R => Polynomial.X *
      ∑ k, Polynomial.C (F.coeff R k) * ∏ S, treeIterate j S ^ F.exponent R k S

/-- The `n`-th coefficient of the tree function's coordinate `R`. -/
noncomputable def treeCoeff (R : V) (n : ℕ) : ℝ :=
  (F.treeIterate (n + 1) R).coeff n

/-- The tree function `y(z)`: the power series `∑ [zⁿ] y_R zⁿ` with the Picard coefficients
`MonotonePolySystem.treeCoeff`; on the closed disc of a supersolution it satisfies
`y = z 𝔉(y)` (`MonotonePolySystem.treeFunction_eq_smul_evalComplex`). JUNK VALUE: `0` at a `z` where
the series is not summable. -/
noncomputable def treeFunction (z : ℂ) (R : V) : ℂ :=
  ∑' n, (F.treeCoeff R n : ℂ) * z ^ n

@[simp] theorem treeIterate_zero : F.treeIterate 0 = 0 := rfl

theorem treeIterate_succ (j : ℕ) (R : V) : F.treeIterate (j + 1) R =
    X * ∑ k, C (F.coeff R k) * ∏ S, F.treeIterate j S ^ F.exponent R k S := rfl

/-! ### Coefficients -/

theorem coeff_treeIterate_nonneg (j : ℕ) : ∀ R n, 0 ≤ (F.treeIterate j R).coeff n := by
  induction j with
  | zero => intro R n; simp
  | succ j ih =>
    intro R n
    rw [treeIterate_succ]
    refine coeff_mul_nonneg (fun m => by rw [coeff_X]; split_ifs <;> norm_num) (fun m => ?_) n
    rw [finsetSum_coeff]
    exact sum_nonneg fun k _ => by
      rw [coeff_C_mul]
      exact mul_nonneg (F.coeff_nonneg R k)
        (coeff_prod_nonneg _ (fun S _ => coeff_pow_nonneg (ih S) _) m)

theorem coeff_treeIterate_le_succ (j : ℕ) :
    ∀ R n, (F.treeIterate j R).coeff n ≤ (F.treeIterate (j + 1) R).coeff n := by
  induction j with
  | zero => intro R n; simpa using F.coeff_treeIterate_nonneg 1 R n
  | succ j ih =>
    intro R n
    rw [treeIterate_succ, treeIterate_succ F (j + 1)]
    refine coeff_mul_le_coeff_mul (fun m => by rw [coeff_X]; split_ifs <;> norm_num)
      (fun m => ?_) (fun _ => le_rfl) (fun m => ?_) n
    · rw [finsetSum_coeff]
      exact sum_nonneg fun k _ => by
        rw [coeff_C_mul]
        exact mul_nonneg (F.coeff_nonneg R k)
          (coeff_prod_nonneg _ (fun S _ => coeff_pow_nonneg (F.coeff_treeIterate_nonneg j S) _) m)
    · rw [finsetSum_coeff, finsetSum_coeff]
      exact sum_le_sum fun k _ => by
        rw [coeff_C_mul, coeff_C_mul]
        exact mul_le_mul_of_nonneg_left (coeff_prod_le_coeff_prod _
          (fun S _ => coeff_pow_nonneg (F.coeff_treeIterate_nonneg j S) _)
          (fun S _ => coeff_pow_le_coeff_pow (F.coeff_treeIterate_nonneg j S) (ih S) _) m)
          (F.coeff_nonneg R k)

theorem monotone_coeff_treeIterate (R : V) (n : ℕ) :
    Monotone fun j => (F.treeIterate j R).coeff n :=
  monotone_nat_of_le_succ fun j => F.coeff_treeIterate_le_succ j R n

/-- Consecutive iterates agree to order `j`: `X ^ (j + 1)` divides `y⁽ʲ⁺¹⁾_R − y⁽ʲ⁾_R`. -/
theorem X_pow_dvd_treeIterate_succ_sub (j : ℕ) :
    ∀ R, X ^ (j + 1) ∣ F.treeIterate (j + 1) R - F.treeIterate j R := by
  induction j with
  | zero => intro R; simp [treeIterate_succ]
  | succ j ih =>
    intro R
    rw [treeIterate_succ, treeIterate_succ F j, ← mul_sub, pow_succ']
    refine mul_dvd_mul_left X ?_
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
    have h : ∀ S, Ideal.Quotient.mk (Ideal.span {(X : ℝ[X]) ^ (j + 1)}) (F.treeIterate (j + 1) S)
        = Ideal.Quotient.mk (Ideal.span {(X : ℝ[X]) ^ (j + 1)}) (F.treeIterate j S) := fun S =>
      Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (ih S))
    simp only [map_sum, map_mul, map_prod, map_pow, h]

theorem coeff_treeIterate_succ {j n : ℕ} (hn : n ≤ j) (R : V) :
    (F.treeIterate (j + 1) R).coeff n = (F.treeIterate j R).coeff n := by
  have h := X_pow_dvd_iff.1 (F.X_pow_dvd_treeIterate_succ_sub j R) n (Nat.lt_succ_of_le hn)
  rwa [coeff_sub, sub_eq_zero] at h

/-- The `n`-th coefficient of every iterate `y⁽ʲ⁾_R` with `j ≥ n` is `[zⁿ] y_R`. -/
theorem coeff_treeIterate_of_le {j n : ℕ} (hn : n ≤ j) (R : V) :
    (F.treeIterate j R).coeff n = F.treeCoeff R n := by
  induction j, hn using Nat.le_induction with
  | base => exact (F.coeff_treeIterate_succ le_rfl R).symm
  | succ j hnj ih => rw [F.coeff_treeIterate_succ hnj, ih]

/-- **Every iterate's coefficient is at most the limit coefficient**: `[zⁿ] y⁽ʲ⁾_R ≤ [zⁿ] y_R`. -/
theorem coeff_treeIterate_le_treeCoeff (j n : ℕ) (R : V) :
    (F.treeIterate j R).coeff n ≤ F.treeCoeff R n := by
  rcases le_total n j with h | h
  · exact (F.coeff_treeIterate_of_le h R).le
  · exact (F.monotone_coeff_treeIterate R n h).trans (F.coeff_treeIterate_of_le le_rfl R).le

/-- **The coefficients of the tree function are nonnegative**: `0 ≤ [zⁿ] y_R`. -/
theorem treeCoeff_nonneg (R : V) (n : ℕ) : 0 ≤ F.treeCoeff R n :=
  F.coeff_treeIterate_nonneg (n + 1) R n

/-! ### The real iteration under a supersolution -/

variable {F}

variable (F) in
theorem eval_treeIterate_succ (j : ℕ) (x : ℝ) (R : V) :
    (F.treeIterate (j + 1) R).eval x = x * F.evalReal (fun S => (F.treeIterate j S).eval x) R := by
  simp [treeIterate_succ, eval_finsetSum, eval_prod, evalReal]

variable (F) in
theorem aeval_treeIterate_succ (j : ℕ) (z : ℂ) (R : V) :
    aeval z (F.treeIterate (j + 1) R) =
      z * F.evalComplex (fun S => aeval z (F.treeIterate j S)) R := by
  simp [treeIterate_succ, evalComplex]

variable {ρ : ℝ} {τ : V → ℝ}

/-- **The supersolution bound**: if `ρ 𝔉(τ) ≤ τ` with `ρ, τ ≥ 0`, every real iterate at `ρ`
lies in `[0, τ]` coordinatewise. -/
theorem eval_treeIterate_mem_Icc (hρ : 0 ≤ ρ) (hτ : ∀ S, 0 ≤ τ S)
    (hsup : ∀ R, ρ * F.evalReal τ R ≤ τ R) (j : ℕ) :
    ∀ R, (F.treeIterate j R).eval ρ ∈ Set.Icc 0 (τ R) := by
  induction j with
  | zero => intro R; simpa using hτ R
  | succ j ih =>
    intro R
    rw [eval_treeIterate_succ]
    exact ⟨mul_nonneg hρ (F.evalReal_nonneg (fun S => (ih S).1) R),
      (mul_le_mul_of_nonneg_left (evalReal_le_evalReal (fun S => (ih S).1) (fun S => (ih S).2) R)
        hρ).trans (hsup R)⟩

/-- A partial sum of the series of `y_R` at `x ≥ 0` is at most the iterate of the same index
at `x`. -/
theorem sum_range_treeCoeff_mul_pow_le {x : ℝ} (hx : 0 ≤ x) (N : ℕ) (R : V) :
    ∑ n ∈ range N, F.treeCoeff R n * x ^ n ≤ (F.treeIterate N R).eval x := by
  rw [eval_eq_sum_range' (n := max N ((F.treeIterate N R).natDegree + 1)) (by omega)]
  calc ∑ n ∈ range N, F.treeCoeff R n * x ^ n
      = ∑ n ∈ range N, (F.treeIterate N R).coeff n * x ^ n :=
        sum_congr rfl fun n hn => by rw [F.coeff_treeIterate_of_le (mem_range.1 hn).le]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (le_max_left _ _))
        fun i _ _ => mul_nonneg (F.coeff_treeIterate_nonneg _ _ _) (pow_nonneg hx _)

/-- **The series at a supersolution radius converges**: `∑ [zⁿ] y_R ρⁿ` is summable when `ρ ≥ 0`,
`τ ≥ 0` and `ρ 𝔉(τ) ≤ τ` coordinatewise. -/
theorem summable_treeCoeff_mul_pow (hρ : 0 ≤ ρ) (hτ : ∀ S, 0 ≤ τ S)
    (hsup : ∀ R, ρ * F.evalReal τ R ≤ τ R) (R : V) :
    Summable fun n => F.treeCoeff R n * ρ ^ n :=
  summable_of_sum_range_le (fun n => mul_nonneg (F.treeCoeff_nonneg R n) (pow_nonneg hρ n))
    fun N => (sum_range_treeCoeff_mul_pow_le hρ N R).trans
      (eval_treeIterate_mem_Icc hρ hτ hsup N R).2

/-- **The series at a supersolution radius is bounded**: `∑ [zⁿ] y_R ρⁿ ≤ τ_R` when `ρ ≥ 0`, `τ ≥ 0`
and `ρ 𝔉(τ) ≤ τ` coordinatewise. -/
theorem tsum_treeCoeff_mul_pow_le (hρ : 0 ≤ ρ) (hτ : ∀ S, 0 ≤ τ S)
    (hsup : ∀ R, ρ * F.evalReal τ R ≤ τ R) (R : V) :
    ∑' n, F.treeCoeff R n * ρ ^ n ≤ τ R :=
  Real.tsum_le_of_sum_range_le (fun n => mul_nonneg (F.treeCoeff_nonneg R n) (pow_nonneg hρ n))
    fun N => (sum_range_treeCoeff_mul_pow_le hρ N R).trans
      (eval_treeIterate_mem_Icc hρ hτ hsup N R).2

/-! ### The complex tree function on the closed disc -/

theorem norm_treeCoeff_mul_pow_le {z : ℂ} (hz : ‖z‖ ≤ ρ) (R : V) (n : ℕ) :
    ‖(F.treeCoeff R n : ℂ) * z ^ n‖ ≤ F.treeCoeff R n * ρ ^ n := by
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (F.treeCoeff_nonneg R n)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz n)
    (F.treeCoeff_nonneg R n)

theorem hasSum_treeFunction (hτ : ∀ S, 0 ≤ τ S) (hsup : ∀ R, ρ * F.evalReal τ R ≤ τ R)
    {z : ℂ} (hz : ‖z‖ ≤ ρ) (R : V) :
    HasSum (fun n => (F.treeCoeff R n : ℂ) * z ^ n) (F.treeFunction z R) :=
  (Summable.of_norm_bounded
    (summable_treeCoeff_mul_pow ((norm_nonneg z).trans hz) hτ hsup R)
    (norm_treeCoeff_mul_pow_le hz R)).hasSum

variable (F) in
theorem aeval_treeIterate_eq_tsum (j : ℕ) (z : ℂ) (R : V) :
    aeval z (F.treeIterate j R) = ∑' n, ((F.treeIterate j R).coeff n : ℂ) * z ^ n := by
  rw [aeval_eq_sum_range, tsum_eq_sum (s := range ((F.treeIterate j R).natDegree + 1))]
  · simp [Complex.real_smul]
  · intro n hn
    rw [coeff_eq_zero_of_natDegree_lt (by simpa using hn)]
    simp

/-- On the closed disc of a supersolution radius the complex iterates converge to the tree
function. -/
theorem tendsto_aeval_treeIterate (hτ : ∀ S, 0 ≤ τ S) (hsup : ∀ R, ρ * F.evalReal τ R ≤ τ R)
    {z : ℂ} (hz : ‖z‖ ≤ ρ) (R : V) :
    Tendsto (fun j => aeval z (F.treeIterate j R)) atTop (𝓝 (F.treeFunction z R)) := by
  simp_rw [aeval_treeIterate_eq_tsum]
  refine tendsto_tsum_of_dominated_convergence
    (summable_treeCoeff_mul_pow ((norm_nonneg z).trans hz) hτ hsup R) (fun n => ?_)
    (Eventually.of_forall fun j n => ?_)
  · exact tendsto_atTop_of_eventually_const (i₀ := n) fun j hj => by
      rw [F.coeff_treeIterate_of_le hj]
  · rw [norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (F.coeff_treeIterate_nonneg j R n)]
    exact mul_le_mul (F.coeff_treeIterate_le_treeCoeff j n R)
      (pow_le_pow_left₀ (norm_nonneg z) hz n) (by positivity) (F.treeCoeff_nonneg R n)

/-- **The tree equation and the bound on the closed disc.** For a supersolution `(ρ, τ)`, `ρ ≥ 0`,
`τ ≥ 0` and `ρ 𝔉(τ) ≤ τ` coordinatewise, and every `‖z‖ ≤ ρ`: `y(z) = z 𝔉(y(z))` and
`‖y_R(z)‖ ≤ τ_R`. -/
theorem treeFunction_eq_smul_evalComplex (hρ : 0 ≤ ρ) (hτ : ∀ S, 0 ≤ τ S)
    (hsup : ∀ R, ρ * F.evalReal τ R ≤ τ R) {z : ℂ} (hz : ‖z‖ ≤ ρ) :
    F.treeFunction z = z • F.evalComplex (F.treeFunction z) ∧
      ∀ R, ‖F.treeFunction z R‖ ≤ τ R := by
  refine ⟨?_, fun R => (tsum_of_norm_bounded (summable_treeCoeff_mul_pow hρ hτ hsup R).hasSum
    (norm_treeCoeff_mul_pow_le hz R)).trans (tsum_treeCoeff_mul_pow_le hρ hτ hsup R)⟩
  have h : Tendsto (fun j R => aeval z (F.treeIterate j R)) atTop (𝓝 (F.treeFunction z)) :=
    tendsto_pi_nhds.2 (tendsto_aeval_treeIterate hτ hsup hz)
  have h1 := h.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun j R => aeval z (F.treeIterate (j + 1) R)) atTop
      (𝓝 (z • F.evalComplex (F.treeFunction z))) := by
    have hc := ((F.analyticAt_evalComplex (F.treeFunction z)).continuousAt.tendsto.comp
      h).const_smul z
    refine hc.congr fun j => ?_
    funext R
    simp [aeval_treeIterate_succ]
  exact tendsto_nhds_unique h1 h2

/-- For `ρ > 0` and a supersolution `(ρ, τ)`, each coordinate of the tree function has the power
series `∑ [zⁿ] y_R zⁿ` on the open disc of radius `ρ`. -/
theorem hasFPowerSeriesOnBall_treeFunction (hρ : 0 < ρ) (hτ : ∀ S, 0 ≤ τ S)
    (hsup : ∀ R, ρ * F.evalReal τ R ≤ τ R) (R : V) :
    HasFPowerSeriesOnBall (fun z => F.treeFunction z R)
      (FormalMultilinearSeries.ofScalars ℂ fun n => (F.treeCoeff R n : ℂ)) 0
      (ENNReal.ofReal ρ) where
  r_le := by
    refine FormalMultilinearSeries.le_radius_of_summable_norm _ ?_
    simp only [FormalMultilinearSeries.ofScalars_norm, Complex.norm_real,
      Real.norm_of_nonneg (F.treeCoeff_nonneg R _), Real.coe_toNNReal _ hρ.le]
    exact summable_treeCoeff_mul_pow hρ.le hτ hsup R
  r_pos := ENNReal.ofReal_pos.2 hρ
  hasSum := fun {y} hy => by
    rw [Metric.eball_ofReal, mem_ball_zero_iff] at hy
    simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add]
    exact hasSum_treeFunction hτ hsup hy.le R

/-- **Analyticity** of the tree function on the open disc of a supersolution radius. -/
theorem analyticOnNhd_treeFunction (hτ : ∀ S, 0 ≤ τ S)
    (hsup : ∀ R, ρ * F.evalReal τ R ≤ τ R) :
    AnalyticOnNhd ℂ F.treeFunction (Metric.ball 0 ρ) := by
  intro z hz
  have hρ : 0 < ρ := (norm_nonneg z).trans_lt (mem_ball_zero_iff.1 hz)
  exact analyticAt_pi_iff.2 fun R =>
    (hasFPowerSeriesOnBall_treeFunction hρ hτ hsup R).analyticAt_of_mem
      (by rwa [Metric.eball_ofReal])

/-- **Continuity** of the tree function on the closed disc of a supersolution radius. -/
theorem continuousOn_treeFunction (hρ : 0 ≤ ρ) (hτ : ∀ S, 0 ≤ τ S)
    (hsup : ∀ R, ρ * F.evalReal τ R ≤ τ R) :
    ContinuousOn F.treeFunction (Metric.closedBall 0 ρ) :=
  continuousOn_pi.2 fun R => continuousOn_tsum
    (fun n => (continuous_const.mul (continuous_pow n)).continuousOn)
    (summable_treeCoeff_mul_pow hρ hτ hsup R)
    fun n _ hz => norm_treeCoeff_mul_pow_le (mem_closedBall_zero_iff.1 hz) R n

/-- **The multitype Daffodil lemma.** For `ρ > 0` and a supersolution `(ρ, τ)`, if every
coordinate of the tree function has two consecutive positive coefficients, then
`‖y_R(z)‖ < τ_R` at every point `z ≠ ρ` of the circle `‖z‖ = ρ` and every `R`. -/
theorem norm_treeFunction_lt (hρ : 0 < ρ) (hτ : ∀ S, 0 ≤ τ S)
    (hsup : ∀ R, ρ * F.evalReal τ R ≤ τ R)
    (haper : ∀ R, ∃ n, 0 < F.treeCoeff R n ∧ 0 < F.treeCoeff R (n + 1))
    {z : ℂ} (hz : ‖z‖ = ρ) (hzρ : z ≠ ρ) (R : V) : ‖F.treeFunction z R‖ < τ R := by
  obtain ⟨m, hm, hm1⟩ := haper R
  exact (Complex.norm_tsum_ofReal_mul_pow_lt (F.treeCoeff_nonneg R)
    (summable_treeCoeff_mul_pow hρ.le hτ hsup R) hm hm1 hz hzρ).trans_le
    (tsum_treeCoeff_mul_pow_le hρ.le hτ hsup R)

variable [DecidableEq V]

/-- **Continuation across the circle.** Let `ρ > 0` and `τ > 0` with `τ = ρ 𝔉(τ)`, the matrix
`ρ 𝔉′(τ)` irreducible of spectral radius at most `1`, `𝔉` nonlinear (a monomial of total degree
at least two with positive coefficient), and every coordinate of the tree function with two
consecutive positive coefficients. Then the tree function continues analytically across every
point `z₀ ≠ ρ` of the circle `‖z₀‖ = ρ`: a function analytic on a ball about `z₀` agrees with it
on the ball's part of the open disc. -/
theorem exists_local_extension_treeFunction (hρ : 0 < ρ)
    (hτ : ∀ S, 0 < τ S) (hfix : ∀ R, ρ * F.evalReal τ R = τ R)
    (hirr : (ρ • F.jacobian τ).IsIrreducible)
    (hrad : spectralRadius ℂ ((ρ • F.jacobian τ).map Complex.ofReal) ≤ 1)
    (hnl : ∃ R k, 0 < F.coeff R k ∧ 2 ≤ ∑ S, F.exponent R k S)
    (haper : ∀ R, ∃ n, 0 < F.treeCoeff R n ∧ 0 < F.treeCoeff R (n + 1))
    {z₀ : ℂ} (hz₀ : ‖z₀‖ = ρ) (hz₀ρ : z₀ ≠ ρ) :
    ∃ r > 0, ∃ g : ℂ → V → ℂ, AnalyticOnNhd ℂ g (Metric.ball z₀ r) ∧
      Set.EqOn F.treeFunction g (Metric.ball z₀ r ∩ Metric.ball 0 ρ) := by
  have hsup : ∀ R, ρ * F.evalReal τ R ≤ τ R := fun R => (hfix R).le
  have hτ0 : ∀ S, 0 ≤ τ S := fun S => (hτ S).le
  have hsol : ∀ z, ‖z‖ ≤ ρ → F.treeFunction z = z • F.evalComplex (F.treeFunction z) :=
    fun z hz => (treeFunction_eq_smul_evalComplex hρ.le hτ0 hsup hz).1
  obtain ⟨ψ, hψa, -, -, hψuniq⟩ := exists_analyticAt_eq_smul_evalComplex_of_norm_lt hρ hirr hrad
    hnl hz₀.le (norm_treeFunction_lt hρ hτ0 hsup haper hz₀ hz₀ρ) (hsol z₀ hz₀.le)
  have hcont : ContinuousWithinAt F.treeFunction (closedBall 0 ρ) z₀ :=
    continuousOn_treeFunction hρ.le hτ0 hsup z₀ (mem_closedBall_zero_iff.2 hz₀.le)
  have htend : Tendsto (fun z => (z, F.treeFunction z)) (𝓝[closedBall 0 ρ] z₀)
      (𝓝 (z₀, F.treeFunction z₀)) :=
    continuousWithinAt_id.prodMk hcont
  have h1 : ∀ᶠ z in 𝓝[closedBall 0 ρ] z₀, ψ z = F.treeFunction z := by
    filter_upwards [htend.eventually hψuniq, self_mem_nhdsWithin] with z hz hzB
    exact hz (hsol z (mem_closedBall_zero_iff.1 hzB))
  rw [eventually_nhdsWithin_iff] at h1
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and hψa.eventually_analyticAt)
  exact ⟨r, hr, ψ, fun z hz => (hball z hz).2,
    fun z hz => ((hball z hz.1).1 (ball_subset_closedBall hz.2)).symm⟩

variable (F) in
/-- The derivative of `s ↦ 𝔉_R(t + s d)` is `(𝔉′(t + s d) d)_R`. -/
theorem hasDerivAt_evalReal_add_smul (t d : V → ℝ) (R : V) (s : ℝ) :
    HasDerivAt (fun s : ℝ => F.evalReal (t + s • d) R) ((F.jacobian (t + s • d) *ᵥ d) R) s := by
  have hS : ∀ S, HasDerivAt (fun s : ℝ => (t + s • d) S) (d S) s := fun S => by
    simpa using ((hasDerivAt_id s).mul_const (d S)).const_add (t S)
  have h := HasDerivAt.fun_sum (u := univ) (x := s) fun k _ =>
    (HasDerivAt.fun_finsetProd (u := univ) (x := s) fun S _ =>
      (hS S).pow (F.exponent R k S)).const_mul (F.coeff R k)
  refine h.congr_deriv ?_
  simp only [mulVec, dotProduct, jacobian_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum,
    Pi.pow_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun k _ => ?_
  ring

/-- **The value at the radius.** If `ρ > 0`, `τ > 0`, `τ = ρ 𝔉(τ)`, `ρ 𝔉′(τ)` is irreducible
with a strictly positive vector `v`, `ρ 𝔉′(τ) v = v`, and `𝔉` has a monomial of total degree at
least two with positive coefficient, then `y(ρ) = τ`. -/
theorem treeFunction_ofReal_eq (hρ : 0 < ρ) (hτ : ∀ S, 0 < τ S)
    (hfix : ∀ R, ρ * F.evalReal τ R = τ R) (hirr : (ρ • F.jacobian τ).IsIrreducible)
    {v : V → ℝ} (hv : ∀ S, 0 < v S) (hAv : (ρ • F.jacobian τ) *ᵥ v = v)
    (hnl : ∃ R k, 0 < F.coeff R k ∧ 2 ≤ ∑ S, F.exponent R k S) (R : V) :
    F.treeFunction ρ R = τ R := by
  have : Nonempty V := ⟨R⟩
  have hτ0 : ∀ S, 0 ≤ τ S := fun S => (hτ S).le
  have hsup : ∀ R, ρ * F.evalReal τ R ≤ τ R := fun R => (hfix R).le
  set t : V → ℝ := fun S => ∑' n, F.treeCoeff S n * ρ ^ n with ht
  have hyt : F.treeFunction ρ = fun S => (t S : ℂ) := funext fun S => by
    simp [treeFunction, ht, Complex.ofReal_tsum]
  have ht0 : ∀ S, 0 ≤ t S := fun S =>
    tsum_nonneg fun n => mul_nonneg (F.treeCoeff_nonneg S n) (pow_nonneg hρ.le n)
  have htτ : ∀ S, t S ≤ τ S := fun S => tsum_treeCoeff_mul_pow_le hρ.le hτ0 hsup S
  have htfix : ∀ S, t S = ρ * F.evalReal t S := by
    intro S
    have h := congrFun (treeFunction_eq_smul_evalComplex hρ.le hτ0 hsup (z := ρ)
      (by rw [Complex.norm_real, Real.norm_of_nonneg hρ.le])).1 S
    rw [hyt] at h
    have he : F.evalComplex (fun S => (t S : ℂ)) S = (F.evalReal t S : ℂ) := by
      simp [evalComplex, evalReal]
    rw [Pi.smul_apply, he, smul_eq_mul] at h
    beta_reduce at h
    exact_mod_cast h
  set d : V → ℝ := τ - t with hd
  have hd0 : ∀ S, 0 ≤ d S := fun S => sub_nonneg.2 (htτ S)
  have hmvt : ∀ S, ∃ s ∈ Set.Ioo (0 : ℝ) 1,
      (F.jacobian (t + s • d) *ᵥ d) S = F.evalReal τ S - F.evalReal t S := by
    intro S
    have hder := F.hasDerivAt_evalReal_add_smul t d S
    obtain ⟨s, hs, h⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ => F.evalReal (t + s • d) S)
      (fun s => (F.jacobian (t + s • d) *ᵥ d) S) zero_lt_one
      (fun s _ => (hder s).continuousAt.continuousWithinAt) (fun s _ => hder s)
    refine ⟨s, hs, ?_⟩
    rw [h]
    simp [hd]
  have hξ : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ T, 0 ≤ (t + s • d) T := fun s hs T => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (ht0 T) (mul_nonneg hs.1.le (hd0 T))
  have hξτ : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ T, (t + s • d) T ≤ τ T := fun s hs T => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hd, Pi.sub_apply]
    nlinarith [mul_nonneg (sub_nonneg.2 hs.2.le) (sub_nonneg.2 (htτ T))]
  have hrow : ∀ S, ρ * (F.evalReal τ S - F.evalReal t S) = d S := fun S => by
    rw [mul_sub, hfix, ← htfix]; rfl
  have hAmul : ∀ S, ((ρ • F.jacobian τ) *ᵥ d) S = ρ * (F.jacobian τ *ᵥ d) S := fun S => by
    rw [smul_mulVec]; rfl
  have hle : ∀ S, d S ≤ ((ρ • F.jacobian τ) *ᵥ d) S := by
    intro S
    obtain ⟨s, hs, h⟩ := hmvt S
    rw [← hrow, ← h, hAmul]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun T _ => mul_le_mul_of_nonneg_right
      (jacobian_le_jacobian (hξ s hs) (hξτ s hs) S T) (hd0 T)) hρ.le
  obtain ⟨l, z, r, hl, hz, -, hlA, hAz, -, -⟩ := exists_perron_pair hirr
  have hr1 : r = 1 := by
    have h1 : l ⬝ᵥ ((ρ • F.jacobian τ) *ᵥ v) = (l ᵥ* (ρ • F.jacobian τ)) ⬝ᵥ v :=
      dotProduct_mulVec _ _ _
    have hlv : 0 < l ⬝ᵥ v := sum_pos (fun i _ => mul_pos (hl i) (hv i)) univ_nonempty
    have h2 : (l ᵥ* (ρ • F.jacobian τ)) = r • l := funext fun j => by
      rw [hlA j]; rfl
    rw [hAv, h2, smul_dotProduct, smul_eq_mul] at h1
    nlinarith
  have hAd : ∀ S, ((ρ • F.jacobian τ) *ᵥ d) S = d S :=
    mulVec_eq_of_le_mulVec hl (fun j => by rw [hlA j, hr1, one_mul]) hle
  obtain ⟨c, hc⟩ := hirr.eq_smul hv (fun i => by rw [hAv, one_mul]) (fun i => by rw [hAd, one_mul])
  have hdz : ∀ S, d S = 0 := by
    rcases lt_trichotomy c 0 with hc0 | hc0 | hc0
    · exact absurd (hd0 R) (by rw [hc R]; exact not_le.2 (mul_neg_of_neg_of_pos hc0 (hv R)))
    · intro S
      rw [hc S, hc0, zero_mul]
    · exfalso
      have hdpos : ∀ S, 0 < d S := fun S => by
        rw [hc S]
        exact mul_pos hc0 (hv S)
      obtain ⟨R₀, k, hk, hdeg⟩ := hnl
      obtain ⟨S₀, -, hS₀⟩ : ∃ S ∈ univ, F.exponent R₀ k S ≠ 0 := by
        by_contra hcon
        push Not at hcon
        rw [sum_eq_zero hcon] at hdeg
        omega
      obtain ⟨s, hs, h⟩ := hmvt R₀
      have hlt' : ∀ T, (t + s • d) T < τ T := fun T => by
        have h1 : s * d T < d T := mul_lt_of_lt_one_left (hdpos T) hs.2
        have h2 : d T = τ T - t T := rfl
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith
      have hlt : d R₀ < ((ρ • F.jacobian τ) *ᵥ d) R₀ := by
        rw [← hrow, ← h, hAmul]
        exact mul_lt_mul_of_pos_left (sum_lt_sum (fun T _ => mul_le_mul_of_nonneg_right
          (jacobian_le_jacobian (hξ s hs) (hξτ s hs) R₀ T) (hd0 T))
          ⟨S₀, mem_univ _, mul_lt_mul_of_pos_right
            (jacobian_lt_jacobian (hξ s hs) hlt' hk hS₀ hdeg) (hdpos S₀)⟩) hρ
      rw [hAd] at hlt
      exact lt_irrefl _ hlt
  have hR : τ R - t R = 0 := hdz R
  rw [hyt, sub_eq_zero.1 hR]

end MonotonePolySystem
