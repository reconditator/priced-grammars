/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.Polynomial.Wronskian
public import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The exponential and the logarithmic series are transcendental over the polynomials

Over a field `K` of characteristic zero, the formal power series `Σ aᵏ Xᵏ / k!` (`a ≠ 0`) and
`Σ_{k ≥ 1} cᵏ Xᵏ / k` (`c ≠ 0`) are not algebraic over `K[X]`: no nonzero polynomial
`P(X, Y)` vanishes at `Y = f`. Consequently, over `ℝ`, neither the probability generating
function of a Poisson law with rate `a > 0` nor that of a logarithmic law with parameter
`0 < c < 1` is algebraic over `ℝ[X]`. Everything is formal: power series are never evaluated.

The route is the derivative of a relation of least degree. If `u f′ = v + w f` with polynomials
`u, v, w`, the derivative of a least relation `P(f) = 0`, with its top term removed, is a relation
of smaller degree and so vanishes coefficient by coefficient. For the exponential (`u = 1`,
`v = 0`) one coefficient compares degrees through the Wronskian; for the logarithm
(`u = X − r`, `w = 0`) one coefficient exhibits a rational antiderivative of `k / (X − r)`, which
does not exist because a derivative of a Laurent series at `r` has no `(X − r)⁻¹` term.

## Main results

* `Polynomial.X_sub_C_mul_wronskian_ne_C_mul_sq` — over a field of characteristic zero, for
  `B ≠ 0` and `k ≠ 0`, `(X − r) · W(B, A) ≠ k · B²`: `k / (X − r)` has no rational
  antiderivative (the case `r = 0` is `Polynomial.X_mul_wronskian_ne_C_mul_sq`).
* `PowerSeries.exists_relation_of_mul_derivative_eq_add_mul` — over a commutative ring, if
  `u f′ = v + w f` and `f` is algebraic over `R[X]`, a nonzero relation of positive degree
  satisfies an explicit coefficient identity.
* `PowerSeries.not_isAlgebraic_of_derivative_eq_mul` — characteristic zero, `f ≠ 0`, `w ≠ 0`,
  `f′ = w f`: `f` is not algebraic over `K[X]`.
* `PowerSeries.not_isAlgebraic_of_X_sub_C_mul_derivative` — characteristic zero, `k ≠ 0`,
  `(X − r) f′ = k`: `f` is not algebraic over `K[X]`.
* `PowerSeries.not_isAlgebraic_mk_pow_div_factorial` — characteristic zero, `a ≠ 0`:
  `Σ aᵏ Xᵏ / k!` is not algebraic over `K[X]`.
* `PowerSeries.not_isAlgebraic_mk_pow_div` — characteristic zero, `c ≠ 0`: `Σ_{k ≥ 1} cᵏ Xᵏ / k`
  is not algebraic over `K[X]`.
* `ProbabilityTheory.not_isAlgebraic_mk_poissonMeasure_real` — `a > 0`: the series of the
  Poisson masses `(poissonMeasure a).real {k}` is not algebraic over `ℝ[X]`.
* `ProbabilityTheory.not_isAlgebraic_mk_pow_div_neg_mul_log` — `0 < c < 1`: the series of the
  logarithmic masses `cᵏ / (−k log(1 − c))` is not algebraic over `ℝ[X]`.

## Modeling decisions

* "Algebraic over the polynomials" is Mathlib's `IsAlgebraic K[X] f` for the algebra
  `PowerSeries.algebraPolynomial` (a polynomial acts on a power series through the coercion).
  Clearing denominators turns a relation with rational-function coefficients into one with
  polynomial coefficients, so this is the usual notion; the form over `K(X)`, which needs the
  Laurent series as ambient field, is not stated here.
* A series is given by its coefficient sequence, `PowerSeries.mk`. The logarithmic series is
  `mk fun k => cᵏ / k`; its `k = 0` coefficient is `c⁰ / 0 = 0` by the convention `x / 0 = 0`,
  which is the intended value. The logarithmic mass `cᵏ / (−k log(1 − c))` likewise reads `0` at
  `k = 0`.
* The Poisson masses are Mathlib's `(ProbabilityTheory.poissonMeasure a).real {k}`, equal to
  `e^{−a} aᵏ / k!` by `ProbabilityTheory.poissonMeasure_real_singleton`.
* Transcendence is stable under the operations a caller needs, all in Mathlib: a nonzero
  polynomial or scalar multiple (`IsAlgebraic.of_smul`, with `Algebra.smul_def`), and adding a
  polynomial (`IsAlgebraic.sub` with `isAlgebraic_algebraMap`). No separate lemma is stated.

## Scope

* The parameters cannot be dropped. At `a = 0` the exponential series and the Poisson series
  are the constant `1`, and at `c = 0` the logarithmic series is `0`; both are algebraic.
  Characteristic zero is used throughout: in characteristic `p` the coefficient `aᵏ / k!` of
  `mk fun k => aᵏ / k!` is `0` for `k ≥ p` (as `k! = 0`), so that series is a polynomial.
* The probabilistic statements are over `ℝ` and at the stated parameter ranges only (`a > 0`,
  `0 < c < 1`); the field-level statements are the general forms.
* Transcendence over several variables, and transcendence of other classical series (the
  dilogarithm, `(1 − X)^α` for irrational `α`), are not treated.

## References

* R. P. Stanley, *Enumerative Combinatorics, Vol. 2*, Cambridge University Press, 1999, §6.1
  (algebraic power series).

## Tags

transcendental power series, exponential series, logarithmic series, Wronskian, Poisson law,
logarithmic law, algebraic generating function
-/

@[expose] public section

noncomputable section

open Polynomial

variable {K : Type*} [Field K]

namespace Polynomial

/-- **`1/X` has no rational antiderivative.** Over a field of characteristic zero, no quotient
`A / B` of polynomials satisfies `(A / B)′ = k / X` with `k ≠ 0`: written without division,
`X · W(B, A) ≠ k · B²`, where `W(B, A) = B A′ − B′ A` is the Wronskian. -/
theorem X_mul_wronskian_ne_C_mul_sq [CharZero K] {A B : K[X]} {k : K} (hB : B ≠ 0)
    (hk : k ≠ 0) : X * wronskian B A ≠ C k * B ^ 2 := by
  intro hEq
  obtain ⟨B₁, hBf, hndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd B hB 0
  rw [map_zero, sub_zero] at hBf hndvd
  set μ := B.rootMultiplicity 0
  have hB₁0 : B₁.coeff 0 ≠ 0 := fun h => hndvd (X_dvd_iff.mpr h)
  -- move to power series
  have hPS := congrArg (fun p : K[X] => (p : PowerSeries K)) hEq
  simp only [wronskian, coe_mul, coe_sub, coe_pow, coe_X, coe_C] at hPS
  rw [← PowerSeries.derivative_coe, ← PowerSeries.derivative_coe, hBf, coe_mul, coe_pow,
    coe_X] at hPS
  set b : PowerSeries K := (B₁ : PowerSeries K)
  set a : PowerSeries K := (A : PowerSeries K)
  have hb0 : PowerSeries.constantCoeff b ≠ 0 := by
    rwa [constantCoeff_coe]
  obtain ⟨g, hag⟩ : ∃ g : PowerSeries K, a = g * b :=
    ⟨a * b⁻¹, by rw [mul_assoc, PowerSeries.inv_mul_cancel _ hb0, mul_one]⟩
  have hXpow : PowerSeries.X * PowerSeries.derivative K (PowerSeries.X ^ μ) =
      (μ : PowerSeries K) * PowerSeries.X ^ μ := by
    rcases Nat.eq_zero_or_pos μ with h0 | hpos
    · simp [h0]
    · rw [PowerSeries.derivative_pow, PowerSeries.derivative_X, mul_one]
      obtain ⟨j, hj⟩ : ∃ j, μ = j + 1 := ⟨μ - 1, by omega⟩
      rw [hj, Nat.add_sub_cancel, pow_succ]
      push_cast
      ring
  have hb : b ≠ 0 := fun h => hb0 (by rw [h, map_zero])
  have hkey : PowerSeries.X * PowerSeries.derivative K g - (μ : PowerSeries K) * g =
      PowerSeries.C k * PowerSeries.X ^ μ := by
    rw [hag] at hPS
    have hne : PowerSeries.X ^ μ * b ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ PowerSeries.X_ne_zero) (pow_ne_zero _ hb)
    apply mul_left_cancel₀ hne
    simp only [Derivation.leibniz, smul_eq_mul] at hPS
    linear_combination hPS + b ^ 2 * g * hXpow
  have hc := congrArg (PowerSeries.coeff μ) hkey
  rw [PowerSeries.coeff_C_mul_X_pow, if_pos rfl, map_sub, ← map_natCast (PowerSeries.C (R := K)),
    PowerSeries.coeff_C_mul] at hc
  apply hk
  rw [← hc]
  rcases Nat.eq_zero_or_pos μ with h0 | hpos
  · simp [h0]
  · obtain ⟨j, hj⟩ : ∃ j, μ = j + 1 := ⟨μ - 1, by omega⟩
    rw [hj, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    push_cast
    ring

/-- **`1/(X − r)` has no rational antiderivative.** Over a field of characteristic zero, for
every `r` and every `k ≠ 0`, no quotient `A / B` of polynomials (`B ≠ 0`) satisfies
`(A / B)′ = k / (X − r)`; written without division, `(X − r) · W(B, A) ≠ k · B²`. -/
theorem X_sub_C_mul_wronskian_ne_C_mul_sq [CharZero K] {A B : K[X]} (r : K) {k : K}
    (hB : B ≠ 0) (hk : k ≠ 0) : (X - C r) * wronskian B A ≠ C k * B ^ 2 := by
  intro hEq
  have hd : ∀ p : K[X], derivative (p.comp (X + C r)) = (derivative p).comp (X + C r) := by
    intro p
    rw [derivative_comp]
    simp
  have h := congrArg (fun p => p.comp (X + C r)) hEq
  simp only [wronskian, mul_comp, sub_comp, X_comp, C_comp, pow_comp, ← hd,
    add_sub_cancel_right] at h
  refine X_mul_wronskian_ne_C_mul_sq (A := A.comp (X + C r)) ?_ hk h
  rw [← taylor_apply, Ne, taylor_eq_zero]
  exact hB

end Polynomial

namespace PowerSeries

section CommRing

variable {R : Type*} [CommRing R]

/-- The algebra map from polynomials to power series is the coercion. -/
theorem algebraMap_polynomial_eq_coe (p : R[X]) : algebraMap R[X] R⟦X⟧ p = (p : R⟦X⟧) := by
  simp [algebraMap_apply']

/-- **Differentiating a polynomial with polynomial coefficients at a power series.** For
`P = Σ pᵢ Yⁱ` with `pᵢ ∈ R[X]` and a power series `f`, the derivative of `P(f)` is
`Pᵈ(f) + (∂P/∂Y)(f) · f′`, where `Pᵈ` differentiates every coefficient `pᵢ`. -/
theorem exists_derivative_aeval_eq (f : R⟦X⟧) (P : R[X][X]) :
    ∃ Pd : R[X][X], (∀ i, Pd.coeff i = Polynomial.derivative (P.coeff i)) ∧
      d⁄dX R (Polynomial.aeval f P) = Polynomial.aeval f Pd +
        Polynomial.aeval f (Polynomial.derivative P) * d⁄dX R f := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨pd, hpd, hp⟩ := hp
    obtain ⟨qd, hqd, hq⟩ := hq
    refine ⟨pd + qd, fun i => by simp [hpd, hqd], ?_⟩
    simp only [map_add, hp, hq, add_mul]
    ring
  | monomial n a =>
    refine ⟨Polynomial.monomial n (Polynomial.derivative a), fun i => ?_, ?_⟩
    · simp only [Polynomial.coeff_monomial]
      split_ifs <;> simp
    · simp only [Polynomial.aeval_monomial, Polynomial.derivative_monomial,
        algebraMap_polynomial_eq_coe, Derivation.leibniz, Derivation.leibniz_pow, derivative_coe,
        map_mul, map_natCast]
      simp only [smul_eq_mul, nsmul_eq_mul]
      ring

/-- **The derivative of a minimal relation.** Let `f` be a power series with `u f′ = v + w f` for
polynomials `u, v, w`. If `f` is algebraic over `R[X]`, it has a nonzero relation `P(f) = 0` of
positive degree `m` in `Y` whose coefficients `pᵢ` satisfy, for every `i`,
`pₘ (u pᵢ′ + i w pᵢ + (i + 1) v pᵢ₊₁) = (u pₘ′ + m w pₘ) pᵢ`: differentiating a relation of least
degree and removing its top term leaves a relation of lower degree, which must vanish. -/
theorem exists_relation_of_mul_derivative_eq_add_mul {f : R⟦X⟧} {u v w : R[X]}
    (hf : (u : R⟦X⟧) * d⁄dX R f = (v : R⟦X⟧) + (w : R⟦X⟧) * f)
    (halg : IsAlgebraic R[X] f) :
    ∃ P : R[X][X], P ≠ 0 ∧ Polynomial.aeval f P = 0 ∧ 0 < P.natDegree ∧
      ∀ i : ℕ, P.leadingCoeff * (u * Polynomial.derivative (P.coeff i) +
          (i : R[X]) * w * P.coeff i + ((i : R[X]) + 1) * v * P.coeff (i + 1)) =
        (u * Polynomial.derivative P.leadingCoeff + (P.natDegree : R[X]) * w * P.leadingCoeff) *
          P.coeff i := by
  classical
  have hex : ∃ n, ∃ P : R[X][X], P ≠ 0 ∧ Polynomial.aeval f P = 0 ∧ P.natDegree = n :=
    let ⟨P, hP, h⟩ := halg
    ⟨_, P, hP, h, rfl⟩
  obtain ⟨P, hP0, hPf, hPm⟩ := Nat.find_spec hex
  have hmin : ∀ Q : R[X][X], Q ≠ 0 → Polynomial.aeval f Q = 0 → Nat.find hex ≤ Q.natDegree :=
    fun Q hQ hQf => Nat.find_min' hex ⟨Q, hQ, hQf, rfl⟩
  set m := Nat.find hex with hm
  refine ⟨P, hP0, hPf, ?_, ?_⟩
  · rw [Nat.pos_iff_ne_zero]
    intro h0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.aeval_C,
      algebraMap_polynomial_eq_coe, Polynomial.coe_eq_zero_iff] at hPf
    exact hP0 (Polynomial.eq_C_of_natDegree_eq_zero h0 ▸ by simp [hPf])
  obtain ⟨Pd, hPd, hdP⟩ := exists_derivative_aeval_eq f P
  set T : R[X][X] := Polynomial.C u * Pd +
    (Polynomial.C w * Polynomial.X + Polynomial.C v) * Polynomial.derivative P with hT
  have hTf : Polynomial.aeval f T = 0 := by
    have h0 : d⁄dX R (Polynomial.aeval f P) = 0 := by rw [hPf, map_zero]
    rw [hdP] at h0
    simp only [hT, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      algebraMap_polynomial_eq_coe]
    linear_combination (u : R⟦X⟧) * h0 - Polynomial.aeval f (Polynomial.derivative P) * hf
  have hTc : ∀ i : ℕ, T.coeff i = u * Polynomial.derivative (P.coeff i) +
      (i : R[X]) * w * P.coeff i + ((i : R[X]) + 1) * v * P.coeff (i + 1) := by
    intro i
    rw [hT, add_mul, mul_assoc]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, hPd, Polynomial.coeff_derivative]
    rcases i with _ | j
    · simp
    · rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
      push_cast
      ring
  have hTm : T.coeff m = u * Polynomial.derivative P.leadingCoeff +
      (P.natDegree : R[X]) * w * P.leadingCoeff := by
    rw [hTc, Polynomial.leadingCoeff, hPm,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < m + 1)]
    ring
  set Q : R[X][X] := Polynomial.C P.leadingCoeff * T - Polynomial.C (T.coeff m) * P with hQ
  have hQc : ∀ i, Q.coeff i = P.leadingCoeff * T.coeff i - T.coeff m * P.coeff i := by
    intro i
    simp [hQ, Polynomial.coeff_C_mul]
  have hQhigh : ∀ i, m ≤ i → Q.coeff i = 0 := by
    intro i hi
    rcases hi.eq_or_lt with rfl | hlt
    · rw [hQc, Polynomial.leadingCoeff, hPm]
      ring
    · rw [hQc, hTc, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < i),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < i + 1)]
      simp
  have hQ0 : Q = 0 := by
    by_contra hQne
    have hQf : Polynomial.aeval f Q = 0 := by
      simp [hQ, hTf, hPf]
    have h1 := hmin Q hQne hQf
    exact Polynomial.leadingCoeff_ne_zero.mpr hQne (hQhigh _ h1)
  intro i
  have := hQc i
  rw [hQ0, Polynomial.coeff_zero, hTm, hTc] at this
  linear_combination -this

end CommRing

/-- **A nonzero solution of `f′ = w f` is transcendental.** Over a field of characteristic zero, a
nonzero power series whose derivative is `w f` for a nonzero polynomial `w` is not algebraic over
the polynomials. An example is the expansion of `exp(a X)` for `a ≠ 0` (`w = a`,
`PowerSeries.not_isAlgebraic_mk_pow_div_factorial`); the proof compares degrees in the derivative of
a relation of least degree. -/
theorem not_isAlgebraic_of_derivative_eq_mul [CharZero K] {f : K⟦X⟧} {w : K[X]} (hf0 : f ≠ 0)
    (hw : w ≠ 0) (hf : d⁄dX K f = (w : K⟦X⟧) * f) : ¬ IsAlgebraic K[X] f := by
  intro halg
  obtain ⟨P, hP0, hPf, hpos, hid⟩ :=
    exists_relation_of_mul_derivative_eq_add_mul (u := 1) (v := 0) (w := w) (by simpa using hf) halg
  set m := P.natDegree with hm
  set p := P.leadingCoeff with hp
  have hp0 : p ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
  obtain ⟨i, him, hi0⟩ : ∃ i < m, P.coeff i ≠ 0 := by
    by_contra! h
    have hPmon : P = Polynomial.monomial m p := by
      refine Polynomial.ext fun j => ?_
      rw [Polynomial.coeff_monomial]
      rcases lt_trichotomy j m with hj | rfl | hj
      · rw [if_neg hj.ne', h j hj]
      · rw [if_pos rfl]; rfl
      · rw [if_neg hj.ne, Polynomial.coeff_eq_zero_of_natDegree_lt hj]
    rw [hPmon, Polynomial.aeval_monomial, algebraMap_polynomial_eq_coe, mul_eq_zero,
      Polynomial.coe_eq_zero_iff, pow_eq_zero_iff hpos.ne'] at hPf
    exact hPf.elim hp0 hf0
  set q := P.coeff i with hq
  have hW : Polynomial.wronskian p q = Polynomial.C ((m : K) - i) * w * p * q := by
    have := hid i
    simp only [one_mul, zero_mul, mul_zero, add_zero] at this
    rw [Polynomial.wronskian, map_sub, map_natCast, map_natCast]
    linear_combination this
  have hc : Polynomial.C ((m : K) - i) ≠ 0 := by
    rw [Ne, Polynomial.C_eq_zero, sub_eq_zero, Nat.cast_inj]
    exact him.ne'
  have hR : Polynomial.C ((m : K) - i) * w * p * q ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hc hw) hp0) hi0
  have hlt := Polynomial.natDegree_wronskian_lt_add (hW ▸ hR)
  rw [hW, Polynomial.natDegree_mul (mul_ne_zero (mul_ne_zero hc hw) hp0) hi0,
    Polynomial.natDegree_mul (mul_ne_zero hc hw) hp0] at hlt
  omega

/-- The series `Σ aᵏ Xᵏ / k!` satisfies `E′ = a E`. Here `K` has characteristic zero. -/
theorem derivative_mk_pow_div_factorial [CharZero K] (a : K) :
    d⁄dX K (mk fun k : ℕ => a ^ k / (k.factorial : K)) =
      C a * mk fun k : ℕ => a ^ k / (k.factorial : K) := by
  ext n
  rw [coeff_derivative, coeff_C_mul, coeff_mk, coeff_mk, Nat.factorial_succ]
  have h1 : ((n : K) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  have h2 : (n.factorial : K) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  push_cast
  field_simp
  ring

/-- **The exponential series is transcendental.** Over a field of characteristic zero, for
`a ≠ 0`, the series `Σ aᵏ Xᵏ / k!` (the expansion of `exp(a X)`) is not algebraic over the
polynomials. -/
theorem not_isAlgebraic_mk_pow_div_factorial [CharZero K] {a : K} (ha : a ≠ 0) :
    ¬ IsAlgebraic K[X] (mk fun k : ℕ => a ^ k / (k.factorial : K)) := by
  refine not_isAlgebraic_of_derivative_eq_mul (w := Polynomial.C a) ?_ ?_ ?_
  · intro h
    have := congrArg (coeff 0) h
    simp at this
  · simpa using ha
  · rw [derivative_mk_pow_div_factorial, Polynomial.coe_C]

/-- **A power series with `(X − r) f′ = k ≠ 0` is transcendental.** Over a field of
characteristic zero, a power series `f` with `(X − r) f′ = k` for some `r` and some `k ≠ 0` is not
algebraic over the polynomials; the proof reads the derivative of a relation of least degree as a
rational antiderivative of `k / (X − r)`, which does not exist. -/
theorem not_isAlgebraic_of_X_sub_C_mul_derivative [CharZero K] {f : K⟦X⟧} (r : K) {k : K}
    (hk : k ≠ 0) (hf : (X - C r) * d⁄dX K f = C k) : ¬ IsAlgebraic K[X] f := by
  intro halg
  obtain ⟨P, hP0, -, hpos, hid⟩ := exists_relation_of_mul_derivative_eq_add_mul
    (u := Polynomial.X - Polynomial.C r) (v := Polynomial.C k) (w := 0)
    (by simpa [Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C] using hf) halg
  obtain ⟨j, hj⟩ : ∃ j, P.natDegree = j + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
  have hl : P.coeff (j + 1) = P.leadingCoeff := by rw [Polynomial.leadingCoeff, hj]
  have hp0 : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
  have h := hid j
  rw [hl] at h
  have hc : -(((j : K) + 1) * k) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (by exact_mod_cast
    j.succ_ne_zero) hk)
  refine Polynomial.X_sub_C_mul_wronskian_ne_C_mul_sq r (A := P.coeff j) hp0 hc ?_
  rw [Polynomial.wronskian]
  simp only [map_neg, map_mul, map_add, map_natCast, map_one]
  linear_combination h

/-- The derivative of `Σ_{k ≥ 1} cᵏ Xᵏ / k` is `Σ cᵏ⁺¹ Xᵏ`. Here `K` has characteristic zero. -/
theorem derivative_mk_pow_div [CharZero K] (c : K) :
    d⁄dX K (mk fun k : ℕ => c ^ k / (k : K)) = mk fun k : ℕ => c ^ (k + 1) := by
  ext n
  rw [coeff_derivative, coeff_mk, coeff_mk]
  have h1 : ((n : K) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  push_cast
  field_simp

/-- **The logarithmic series is transcendental.** Over a field of characteristic zero, for
`c ≠ 0`, the series `Σ_{k ≥ 1} cᵏ Xᵏ / k` (the expansion of `−log(1 − c X)`; its `k = 0`
coefficient is `c⁰ / 0 = 0`) is not algebraic over the polynomials. -/
theorem not_isAlgebraic_mk_pow_div [CharZero K] {c : K} (hc : c ≠ 0) :
    ¬ IsAlgebraic K[X] (mk fun k : ℕ => c ^ k / (k : K)) := by
  refine not_isAlgebraic_of_X_sub_C_mul_derivative c⁻¹ (k := -1) (by simp) ?_
  rw [derivative_mk_pow_div]
  ext n
  rw [sub_mul, map_sub, coeff_C_mul, coeff_C]
  rcases n with _ | j
  · simp [coeff_zero_X_mul, hc]
  · rw [coeff_succ_X_mul, coeff_mk, coeff_mk, if_neg j.succ_ne_zero]
    field_simp
    ring

end PowerSeries

namespace ProbabilityTheory

open scoped NNReal

/-- **The Poisson generating function is transcendental.** For a rate `a > 0`, the power series
whose `k`-th coefficient is the Poisson mass `e^{−a} aᵏ / k!` is not algebraic over `ℝ[X]`. -/
theorem not_isAlgebraic_mk_poissonMeasure_real {a : ℝ≥0} (ha : 0 < a) :
    ¬ IsAlgebraic ℝ[X] (PowerSeries.mk fun k : ℕ => (poissonMeasure a).real {k}) := by
  have heq : (PowerSeries.mk fun k : ℕ => (poissonMeasure a).real {k}) =
      Polynomial.C (Real.exp (-a)) •
        PowerSeries.mk fun k : ℕ => (a : ℝ) ^ k / (k.factorial : ℝ) := by
    ext k
    rw [Algebra.smul_def, PowerSeries.algebraMap_polynomial_eq_coe, Polynomial.coe_C,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      poissonMeasure_real_singleton, mul_div_assoc]
  rw [heq]
  intro h
  refine PowerSeries.not_isAlgebraic_mk_pow_div_factorial (K := ℝ) (a := (a : ℝ))
    (by exact_mod_cast ha.ne') (h.of_smul (mem_nonZeroDivisors_of_ne_zero ?_))
  exact Polynomial.C_ne_zero.mpr (Real.exp_pos _).ne'

/-- **The logarithmic-law generating function is transcendental.** For `0 < c < 1`, the power
series whose `k`-th coefficient is the logarithmic mass `cᵏ / (−k log(1 − c))` for `k ≥ 1` (and
`0` at `k = 0`, where the denominator vanishes) is not algebraic over `ℝ[X]`. -/
theorem not_isAlgebraic_mk_pow_div_neg_mul_log {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ¬ IsAlgebraic ℝ[X] (PowerSeries.mk fun k : ℕ => c ^ k / (-(k : ℝ) * Real.log (1 - c))) := by
  have hlog : Real.log (1 - c) ≠ 0 := (Real.log_neg (by linarith) (by linarith)).ne
  have heq : (PowerSeries.mk fun k : ℕ => c ^ k / (-(k : ℝ) * Real.log (1 - c))) =
      Polynomial.C (-(Real.log (1 - c))⁻¹) • PowerSeries.mk fun k : ℕ => c ^ k / (k : ℝ) := by
    ext k
    rw [Algebra.smul_def, PowerSeries.algebraMap_polynomial_eq_coe, Polynomial.coe_C,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    ring
  rw [heq]
  intro h
  refine PowerSeries.not_isAlgebraic_mk_pow_div (K := ℝ) hc0.ne'
    (h.of_smul (mem_nonZeroDivisors_of_ne_zero ?_))
  simpa using hlog

end ProbabilityTheory
