/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.RingTheory.Binomial
public import PricedGrammars.Classical.SingularityAnalysis.CauchyProduct
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Analytic.Binomial

/-!
# The standard function scale

The *standard function* of singularity analysis is `(1 - z)^(-a)`. Its power-series
coefficients at the origin are the generalized binomial coefficients
`Ring.choose (a + n - 1) n`, and this file proves the asymptotic law they obey,

`Ring.choose (a + n - 1) n ~ n ^ (a - 1) / Γ(a)` as `n → ∞`,

for every real `a` that is not a nonpositive integer. Read on the coefficients of the
standard function itself this says `[z^n] (1 - z)^(-a) ~ n ^ (a-1) / Γ(a)`: the scale against
which the coefficient asymptotics of a function with an isolated algebraic singularity are
measured. The file closes with the one-sided, quantified form a transfer argument uses —
an upper bound with an explicit threshold and an existential constant — and with the fences
showing where the hypotheses are sharp.

## Main definitions

* `standardFn a` — the standard function `z ↦ (1 - z) ^ (-a)` on `ℂ`.
* `standardFnReal a` — the same on `ℝ`, with `Real.rpow`.

## Main results

* `Ring.factorial_mul_choose_eq_prod`, `Ring.choose_eq_prod_div` — the arithmetic bridge,
  over an arbitrary characteristic-zero field, so that the real and complex readings are the
  same theorem. This is also what makes an individual coefficient an exact rational.
* `Ring.choose_eq_zero_of_neg_natCast` — at a nonpositive integer `-m` the coefficients vanish
  at every index past `m`. This is the degeneration `∀ m : ℕ, a ≠ -m` excludes.
* `Ring.choose_isEquivalent` — the scale, on the generalized binomial coefficient, for real `a`
  not a nonpositive integer.
* `Complex.seriesCoeff_standardFn`, `Real.seriesCoeff_standardFn` — the coefficients of the standard
  function *are* the generalized binomial coefficients.
* `Real.seriesCoeff_standardFn_isEquivalent`, `Complex.seriesCoeff_standardFn_isEquivalent` — the
  scale in coefficient form, over `ℝ` and over `ℂ` (at a real exponent), for `a` not a
  nonpositive integer.
* `Real.seriesCoeff_standardFn_neg_half_isEquivalent`, `Real.Gamma_neg_half`,
  `Real.neg_half_sub_one` — the square-root class
  `a = -1/2`, with exponent `-3/2` and constant `-1/(2√π)` evaluated.
* `Real.choose_one_add_natCast_sub_one`, `Complex.seriesCoeff_standardFn_pole` — the simple-pole
  class `a = 1`, whose
  coefficients are identically `1`.
* `Complex.exists_norm_seriesCoeff_standardFn_le`,
  `Complex.exists_forall_norm_seriesCoeff_standardFn_le` — the scale as a
  one-sided bound with some positive constant, from some index on and then at every index from
  `1` on, for `a` not a nonpositive integer.
* `Complex.not_exists_forall_norm_seriesCoeff_standardFn_le`,
  `Complex.not_exists_lower_bound_seriesCoeff_standardFn_zero` — the two
  fences: for `a ≠ 1` the threshold `n ≥ 1` cannot be dropped, and at the excluded exponent
  `a = 0` no positive lower bound by the scale holds.

## Modeling decisions

* **`(1 - z)^(-a)`, not `1 / (1 - z)^a`.** Mathlib supplies the series for the latter. The
  two agree — over `ℂ` identically, over `ℝ` on the unit ball, which is all a germ statement
  needs — and the negative-exponent form is the one whose exponent reads directly as the
  strength of the singularity, so it is the form defined here.
* **The exponent lives in `ℝ`, the function may live in `ℂ`.** The asymptotic is a statement
  about a real sequence, since `Ring.choose (a + n - 1) n` is real for real `a`;
  `Complex.seriesCoeff_standardFn_ofReal` records that the complex standard function at a real
  exponent has exactly those real numbers as coefficients, and the complex form of the scale
  is derived from the real one through it.
* **The classes are named by the exponent `a` of the standard function, not by the exponent
  of `n`.** The two differ by one: `a = -1/2` gives coefficient exponent `-3/2`.
  `Real.neg_half_sub_one` and `Real.one_sub_one_eq_zero` state the shift separately.
* **The upper bound's dominator is `n^(a-1)`, not `n^(a-1)/Γ(a)`.** The `Γ` factor is
  absorbed into the constant: comparing several exponents is easiest with one shape with a
  movable constant, not a shape carrying a transcendental denominator.
* **Junk values.** At `n = 0` the dominator `n^(a-1)` is `0` for `a ≠ 1` under `Real.rpow`'s
  convention, which is why the upper bound is stated from index `1` on.

## Scope

* **Real exponents only** for the asymptotic; the exact coefficient identities
  (`Complex.seriesCoeff_standardFn`) hold for complex `a`, but no asymptotic at a non-real exponent
  is
  stated.
* **Nonpositive integers are excluded** from the equivalence and the upper bound; there the
  standard function is a polynomial (`Ring.choose_eq_zero_of_neg_natCast`). At `a = 0` the upper
  bound still holds (`Complex.norm_seriesCoeff_standardFn_zero_le`) while the lower bound fails.
* **The upper-bound constants are existential**, not explicit.
* **No error term** is given for the asymptotic equivalence.

## Implementation notes

The proof is arithmetic plus Euler's limit formula. Writing
`Real.GammaSeq a n = n ^ a · n! / ∏_{j ≤ n} (a + j)` for mathlib's approximating sequence, the
identity `Ring.choose (a + n - 1) n · (a + n) · GammaSeq a n = n ^ a` is a rearrangement of the
descending-Pochhammer definition of `Ring.choose` for `a` not a nonpositive integer, and
`Real.GammaSeq_tendsto_Gamma` turns it into the asymptotic. No contour integral and no Stirling
approximation is used in this file. The series identity for `1 / (1 - z) ^ a` comes from mathlib's
analytic binomial series.

## References

Flajolet and Sedgewick, *Analytic Combinatorics*, Chapter VI (the standard function scale);
the asymptotic of the generalized binomial coefficient is Euler's limit formula for `Γ`.

## Tags

generalized binomial coefficient, standard function scale, asymptotics, Gamma function
-/

@[expose] public section

open Filter Asymptotics Topology
open scoped Nat

/-! ## The arithmetic bridge -/

namespace Polynomial

/-- The descending Pochhammer polynomial, evaluated at a ring element, is the falling
product `∏_{j < n} (r - j)`. -/
theorem smeval_descPochhammer_eq_prod {R : Type*} [CommRing R] (r : R) (n : ℕ) :
    (descPochhammer ℤ n).smeval r = ∏ j ∈ Finset.range n, (r - j) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [descPochhammer_succ_right, Polynomial.smeval_mul, ih,
        Finset.prod_range_succ, Polynomial.smeval_sub, Polynomial.smeval_X,
        Polynomial.smeval_natCast]
      simp

end Polynomial

namespace Ring

/-- `n!` times the generalized binomial coefficient `Ring.choose (a + n - 1) n` is the
*ascending* product `a (a+1) ⋯ (a+n-1)`. This identity is what the whole file rests on. -/
theorem factorial_mul_choose_eq_prod {R : Type*} [Field R] [CharZero R] (a : R) (n : ℕ) :
    (n ! : R) * Ring.choose (a + n - 1) n = ∏ j ∈ Finset.range n, (a + j) := by
  rw [Ring.choose_eq_smul, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (by exact_mod_cast (Nat.factorial_ne_zero n) : (n ! : R) ≠ 0), one_mul,
    Polynomial.smeval_descPochhammer_eq_prod, ← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hj' : j < n := Finset.mem_range.mp hj
  have hcast : ((n - 1 - j : ℕ) : R) = (n : R) - 1 - j := by
    have h1 : (1 : ℕ) ≤ n := by omega
    push_cast [Nat.cast_sub h1, Nat.cast_sub (by omega : j ≤ n - 1)]
    ring
  rw [hcast]; ring

/-- The generalized binomial coefficient as an explicit quotient of a finite product by a
factorial: the form in which a single coefficient evaluates to an exact rational. -/
theorem choose_eq_prod_div {R : Type*} [Field R] [CharZero R] (a : R) (n : ℕ) :
    Ring.choose (a + n - 1) n = (∏ j ∈ Finset.range n, (a + j)) / (n ! : R) := by
  rw [eq_div_iff (by exact_mod_cast (Nat.factorial_ne_zero n) : (n ! : R) ≠ 0),
    mul_comm, factorial_mul_choose_eq_prod]

/-- At the nonpositive integer `-m` the generalized binomial coefficients vanish for every
index past `m`: the standard function degenerates to a polynomial and has no scale. -/
theorem choose_eq_zero_of_neg_natCast (m : ℕ) {n : ℕ} (hn : m < n) :
    Ring.choose ((-(m : ℝ)) + n - 1) n = 0 := by
  have hfac : ((n ! : ℝ)) ≠ 0 := by positivity
  refine (mul_eq_zero.mp ?_).resolve_left hfac
  rw [factorial_mul_choose_eq_prod]
  refine Finset.prod_eq_zero (Finset.mem_range.mpr hn) ?_
  ring

/-! ## The scale on the generalized binomial coefficient -/

section Scale

variable {a : ℝ}

/-- Away from the nonpositive integers the ascending product does not vanish. -/
theorem prod_add_natCast_ne_zero (ha : ∀ m : ℕ, a ≠ -(m : ℝ)) (n : ℕ) :
    (∏ j ∈ Finset.range n, (a + (j : ℝ))) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ => fun h => ha j (by linarith)

/-- Away from the nonpositive integers no generalized binomial coefficient vanishes. -/
theorem choose_ne_zero (ha : ∀ m : ℕ, a ≠ -(m : ℝ)) (n : ℕ) :
    Ring.choose (a + (n : ℝ) - 1) n ≠ 0 := fun h =>
  prod_add_natCast_ne_zero ha n (by rw [← factorial_mul_choose_eq_prod a n, h, mul_zero])

/-- The key identity: mathlib's `Γ`-approximating sequence is exactly the reciprocal of the scale,
up to the factor `a + n`, for a real `a` that is not a nonpositive integer. -/
theorem choose_mul_gammaSeq_eq_rpow (ha : ∀ m : ℕ, a ≠ -(m : ℝ)) (n : ℕ) :
    Ring.choose (a + n - 1) n * ((a + n) * Real.GammaSeq a n) = (n : ℝ) ^ a := by
  have han : a + (n : ℝ) ≠ 0 := fun h => ha n (by linarith)
  have hfac : (n ! : ℝ) ≠ 0 := by positivity
  have hch := choose_ne_zero ha n
  rw [Real.GammaSeq, Finset.prod_range_succ, ← factorial_mul_choose_eq_prod a n]
  field_simp

/-- **The standard function scale**, on the generalized binomial coefficient: for a real `a`
that is not a nonpositive integer, `Ring.choose (a + n - 1) n ~ n ^ (a - 1) / Γ(a)`. -/
theorem choose_isEquivalent (ha : ∀ m : ℕ, a ≠ -(m : ℝ)) :
    IsEquivalent atTop (fun n : ℕ => Ring.choose (a + n - 1) n)
      (fun n : ℕ => (n : ℝ) ^ (a - 1) / Real.Gamma a) := by
  have hΓ : Real.Gamma a ≠ 0 := Real.Gamma_ne_zero ha
  have hG : Tendsto (Real.GammaSeq a) atTop (𝓝 (Real.Gamma a)) :=
    Real.GammaSeq_tendsto_Gamma a
  have hden : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (a - 1) / Real.Gamma a ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_ne_zero (ne_of_gt (Real.rpow_pos_of_pos (by exact_mod_cast hn) _)) hΓ
  have h2 := (tendsto_const_nhds (x := Real.Gamma a) (f := atTop (α := ℕ))).div hG hΓ
  rw [div_self hΓ] at h2
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) + a)) atTop (𝓝 1) :=
    tendsto_natCast_div_add_atTop a
  have hlim : Tendsto
      (fun n : ℕ => ((n : ℝ) / ((n : ℝ) + a)) * (Real.Gamma a / Real.GammaSeq a n))
      atTop (𝓝 1) := by simpa using h1.mul h2
  rw [isEquivalent_iff_tendsto_one hden]
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hnpos
  have han : a + (n : ℝ) ≠ 0 := fun h => ha n (by linarith)
  have hch := choose_ne_zero ha n
  have hid := choose_mul_gammaSeq_eq_rpow ha n
  have hGs : Real.GammaSeq a n ≠ 0 := by
    intro h
    rw [h, mul_zero, mul_zero] at hid
    exact absurd hid.symm (ne_of_gt (Real.rpow_pos_of_pos hnpos a))
  have hrpow : (n : ℝ) ^ (a - 1) = (n : ℝ) ^ a / (n : ℝ) := by
    rw [Real.rpow_sub hnpos, Real.rpow_one]
  simp only [Pi.div_apply, hrpow, ← hid]
  field_simp
  rw [add_comm (n : ℝ) a, div_self han]

end Scale

end Ring

/-! ## The standard function -/

/-- The **standard function** of singularity analysis, `z ↦ (1 - z) ^ (-a)` on `ℂ`. At `z = 1` the
value is that of the power at base `0`: `1` if `a = 0` and `0` otherwise. -/
noncomputable def Complex.standardFn (a : ℂ) (z : ℂ) : ℂ := (1 - z) ^ (-a)

/-- The standard function on the real line, `x ↦ (1 - x) ^ (-a)`. For `x > 1` the base is negative
and the value is that of `Real.rpow` at a negative base; at `x = 1` it is `1` if `a = 0` and `0`
otherwise. -/
noncomputable def Real.standardFn (a : ℝ) (x : ℝ) : ℝ := (1 - x) ^ (-a)

/-- The standard function's power series at the origin has the generalized binomial
coefficients. -/
theorem Complex.hasFPowerSeriesAt_standardFn (a : ℂ) :
    HasFPowerSeriesAt (standardFn a)
      (FormalMultilinearSeries.ofScalars ℂ fun n => Ring.choose (a + n - 1) n) 0 := by
  have h := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero a).hasFPowerSeriesAt
  refine h.congr (.of_forall fun z => ?_)
  simp only [standardFn, Complex.cpow_neg, one_div]

/-- The real standard function's power series at the origin. -/
theorem Real.hasFPowerSeriesAt_standardFn (a : ℝ) :
    HasFPowerSeriesAt (Real.standardFn a)
      (FormalMultilinearSeries.ofScalars ℝ fun n => Ring.choose (a + n - 1) n) 0 := by
  have h := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero a).hasFPowerSeriesAt
  refine h.congr ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with x hx
  have hx' : |x| < 1 := by simpa [Real.dist_eq] using hx
  have h1 : (0 : ℝ) ≤ 1 - x := by cases abs_lt.mp hx'; linarith
  simp only [Real.standardFn, Real.rpow_neg h1, one_div]

/-- The standard function is analytic at the origin. -/
theorem Complex.analyticAt_standardFn (a : ℂ) : AnalyticAt ℂ (standardFn a) 0 :=
  (Complex.hasFPowerSeriesAt_standardFn a).analyticAt

/-- **The coefficients of the standard function are the generalized binomial
coefficients.** -/
theorem Complex.seriesCoeff_standardFn (a : ℂ) (n : ℕ) :
    seriesCoeff (standardFn a) 0 n = Ring.choose (a + n - 1) n := by
  rw [seriesCoeff_eq (Complex.hasFPowerSeriesAt_standardFn a) n,
    FormalMultilinearSeries.coeff_ofScalars]

/-- The coefficients of the real standard function. -/
theorem Real.seriesCoeff_standardFn (a : ℝ) (n : ℕ) :
    seriesCoeff (Real.standardFn a) 0 n = Ring.choose (a + n - 1) n := by
  rw [seriesCoeff_eq (Real.hasFPowerSeriesAt_standardFn a) n,
    FormalMultilinearSeries.coeff_ofScalars]

/-- At a real exponent the complex standard function's coefficients are the real ones. -/
theorem Complex.seriesCoeff_standardFn_ofReal (a : ℝ) (n : ℕ) :
    seriesCoeff (standardFn (a : ℂ)) 0 n = ((seriesCoeff (Real.standardFn a) 0 n : ℝ) : ℂ) := by
  rw [seriesCoeff_standardFn, Real.seriesCoeff_standardFn]
  push_cast
  ring

/-- Asymptotic equivalence of real sequences transfers to their complex readings. -/
theorem Asymptotics.IsEquivalent.ofReal {u v : ℕ → ℝ} (h : IsEquivalent atTop u v) :
    IsEquivalent atTop (fun n : ℕ => ((u n : ℝ) : ℂ)) (fun n : ℕ => ((v n : ℝ) : ℂ)) := by
  rw [IsEquivalent] at h ⊢
  have hsub : ((fun n : ℕ => ((u n : ℝ) : ℂ)) - fun n : ℕ => ((v n : ℝ) : ℂ))
      = fun n : ℕ => (((u n - v n : ℝ)) : ℂ) := by
    funext n; simp only [Pi.sub_apply]; push_cast; ring
  rw [hsub, Asymptotics.isLittleO_iff]
  rw [Asymptotics.isLittleO_iff] at h
  intro c hc
  filter_upwards [h hc] with n hn
  simpa only [Complex.norm_real, Real.norm_eq_abs, Pi.sub_apply] using hn

/-- **The standard function scale, in coefficient form over `ℝ`:**
`[x^n] (1 - x)^(-a) ~ n ^ (a-1) / Γ(a)`, for `a` not a nonpositive integer. -/
theorem Real.seriesCoeff_standardFn_isEquivalent {a : ℝ} (ha : ∀ m : ℕ, a ≠ -(m : ℝ)) :
    IsEquivalent atTop (fun n : ℕ => seriesCoeff (Real.standardFn a) 0 n)
      (fun n : ℕ => (n : ℝ) ^ (a - 1) / Real.Gamma a) := by
  simpa only [Real.seriesCoeff_standardFn] using Ring.choose_isEquivalent ha

/-- **The standard function scale, in coefficient form over `ℂ`:**
`[z^n] (1 - z)^(-a) ~ n ^ (a-1) / Γ(a)`, at a real exponent `a` that is not a nonpositive integer.
-/
theorem Complex.seriesCoeff_standardFn_isEquivalent {a : ℝ} (ha : ∀ m : ℕ, a ≠ -(m : ℝ)) :
    IsEquivalent atTop (fun n : ℕ => seriesCoeff (standardFn (a : ℂ)) 0 n)
      (fun n : ℕ => (((n : ℝ) ^ (a - 1) / Real.Gamma a : ℝ) : ℂ)) := by
  simpa only [seriesCoeff_standardFn_ofReal] using
    Asymptotics.IsEquivalent.ofReal (Real.seriesCoeff_standardFn_isEquivalent ha)

/-! ## The square-root class, `a = -1/2` -/

/-- `-1/2` is not a nonpositive integer, so the scale applies at the square-root exponent. -/
theorem Real.neg_half_ne_neg_natCast : ∀ m : ℕ, (-(1/2) : ℝ) ≠ -(m : ℝ) := by
  intro m h
  have hm : (m : ℝ) = 1/2 := by linarith
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0; norm_num at hm
  · have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h0
    linarith

/-- The square-root class's coefficient exponent: `a - 1 = -3/2` at `a = -1/2`. -/
theorem Real.neg_half_sub_one : (-(1/2 : ℝ)) - 1 = -(3/2 : ℝ) := by norm_num

namespace Real

/-- `Γ(-1/2) = -2√π`. -/
theorem Gamma_neg_half : Real.Gamma (-(1/2) : ℝ) = -(2 * Real.sqrt Real.pi) := by
  have h := Real.Gamma_add_one (s := (-(1/2) : ℝ)) (by norm_num)
  norm_num [Real.Gamma_one_half_eq] at h
  linarith

end Real

/-- **The square-root class's coefficient asymptotic**, with exponent and constant evaluated:
`[x^n] (1 - x)^(1/2) ~ -n^(-3/2) / (2√π)`. The constant is negative, which is the arithmetic
reason a square-root singularity entering with a positive coefficient has eventually negative
Taylor coefficients. -/
theorem Real.seriesCoeff_standardFn_neg_half_isEquivalent :
    IsEquivalent atTop (fun n : ℕ => seriesCoeff (Real.standardFn (-(1/2) : ℝ)) 0 n)
      (fun n : ℕ => -((n : ℝ) ^ (-(3/2) : ℝ) / (2 * Real.sqrt Real.pi))) := by
  refine (Real.seriesCoeff_standardFn_isEquivalent neg_half_ne_neg_natCast).congr_right ?_
  refine .of_forall fun n => ?_
  rw [Real.Gamma_neg_half, Real.neg_half_sub_one]
  ring

/-- The square-root class's coefficient asymptotic, on the complex standard function. -/
theorem Complex.seriesCoeff_standardFn_neg_half_isEquivalent :
    IsEquivalent atTop (fun n : ℕ => seriesCoeff (standardFn ((-(1/2) : ℝ) : ℂ)) 0 n)
      (fun n : ℕ => ((-((n : ℝ) ^ (-(3/2) : ℝ) / (2 * Real.sqrt Real.pi)) : ℝ) : ℂ)) := by
  simpa only [seriesCoeff_standardFn_ofReal] using
    Asymptotics.IsEquivalent.ofReal Real.seriesCoeff_standardFn_neg_half_isEquivalent

/-! ## The simple-pole class, `a = 1` -/

/-- `1` is not a nonpositive integer, so the scale applies at the pole exponent. -/
theorem Real.one_ne_neg_natCast : ∀ m : ℕ, (1 : ℝ) ≠ -(m : ℝ) := by
  intro m h
  have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  linarith

/-- **The pole class's generalized binomial coefficients are identically `1`** — the class
carries no polynomial prefactor at all. -/
theorem Real.choose_one_add_natCast_sub_one (n : ℕ) : Ring.choose ((1 : ℝ) + n - 1) n = 1 := by
  have h : (1 : ℝ) + n - 1 = ((n : ℕ) : ℝ) := by ring
  rw [h, Ring.choose_natCast, Nat.choose_self, Nat.cast_one]

/-- The pole class's generalized binomial coefficients over `ℂ` are identically `1`. -/
theorem Complex.choose_one_add_natCast_sub_one (n : ℕ) : Ring.choose ((1 : ℂ) + n - 1) n = 1 := by
  have h : (1 : ℂ) + n - 1 = ((n : ℕ) : ℂ) := by ring
  rw [h, Ring.choose_natCast, Nat.choose_self, Nat.cast_one]

/-- The real pole class's coefficients. -/
theorem Real.seriesCoeff_standardFn_pole (n : ℕ) :
    seriesCoeff (Real.standardFn (1 : ℝ)) 0 n = 1 := by
  rw [Real.seriesCoeff_standardFn, Real.choose_one_add_natCast_sub_one]

/-- The complex pole class's coefficients. -/
theorem Complex.seriesCoeff_standardFn_pole (n : ℕ) :
    seriesCoeff (standardFn (1 : ℂ)) 0 n = 1 := by
  rw [seriesCoeff_standardFn, Complex.choose_one_add_natCast_sub_one]

/-- The pole class's coefficient exponent: `a - 1 = 0` at `a = 1`. -/
theorem Real.one_sub_one_eq_zero : (1 : ℝ) - 1 = 0 := by norm_num

/-- The scale's own value in the pole class is the constant `1`, matching
`Real.choose_one_add_natCast_sub_one` on the nose rather than merely asymptotically. -/
theorem Real.natCast_rpow_one_sub_one_div_Gamma_one (n : ℕ) : (n : ℝ) ^ ((1 : ℝ) - 1) / Real.Gamma 1
    = 1 := by
  rw [Real.one_sub_one_eq_zero, Real.rpow_zero, Real.Gamma_one, div_one]

/-! ## The scale as an upper bound -/

/-- **The standard scale from above.** The coefficients of `(1 - z)^(-a)` are dominated by the scale
`n^(a-1)`, with a constant depending on the exponent alone, from some index on, for a real `a` that
is not a nonpositive integer. -/
theorem Complex.exists_norm_seriesCoeff_standardFn_le {a : ℝ} (ha : ∀ m : ℕ, a ≠ -(m : ℝ)) :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧
      ∀ n ≥ N, ‖seriesCoeff (standardFn ((a : ℝ) : ℂ)) 0 n‖ ≤ C * (n : ℝ) ^ (a - 1) := by
  have hG : Real.Gamma a ≠ 0 := Real.Gamma_ne_zero ha
  have hGpos : 0 < |Real.Gamma a| := abs_pos.mpr hG
  have ho : (fun n : ℕ => seriesCoeff (standardFn ((a : ℝ) : ℂ)) 0 n
      - (((n : ℝ) ^ (a - 1) / Real.Gamma a : ℝ) : ℂ))
      =o[atTop] fun n : ℕ => (((n : ℝ) ^ (a - 1) / Real.Gamma a : ℝ) : ℂ) :=
    seriesCoeff_standardFn_isEquivalent ha
  have h1 : ∀ᶠ n : ℕ in atTop,
      ‖seriesCoeff (standardFn ((a : ℝ) : ℂ)) 0 n
        - (((n : ℝ) ^ (a - 1) / Real.Gamma a : ℝ) : ℂ)‖
      ≤ 1 * ‖(((n : ℝ) ^ (a - 1) / Real.Gamma a : ℝ) : ℂ)‖ :=
    (Asymptotics.isLittleO_iff.mp ho) one_pos
  obtain ⟨N, hN⟩ := eventually_atTop.mp h1
  refine ⟨2 / |Real.Gamma a|, N, by positivity, fun n hn => ?_⟩
  have hrp : (0 : ℝ) ≤ (n : ℝ) ^ (a - 1) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hv : ‖(((n : ℝ) ^ (a - 1) / Real.Gamma a : ℝ) : ℂ)‖
      = (n : ℝ) ^ (a - 1) / |Real.Gamma a| := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_nonneg hrp]
  have htri : ‖seriesCoeff (standardFn ((a : ℝ) : ℂ)) 0 n‖
      ≤ ‖seriesCoeff (standardFn ((a : ℝ) : ℂ)) 0 n
          - (((n : ℝ) ^ (a - 1) / Real.Gamma a : ℝ) : ℂ)‖
        + ‖(((n : ℝ) ^ (a - 1) / Real.Gamma a : ℝ) : ℂ)‖ := by
    simpa using
      norm_add_le (seriesCoeff (standardFn ((a : ℝ) : ℂ)) 0 n
        - (((n : ℝ) ^ (a - 1) / Real.Gamma a : ℝ) : ℂ))
        ((((n : ℝ) ^ (a - 1) / Real.Gamma a : ℝ) : ℂ))
  have hbound := hN n hn
  rw [hv] at htri hbound
  have hgoal : 2 / |Real.Gamma a| * (n : ℝ) ^ (a - 1)
      = 2 * ((n : ℝ) ^ (a - 1) / |Real.Gamma a|) := by
    field_simp
  rw [hgoal]
  linarith

/-- The square-root class's scale from above, at the evaluated exponent `-3/2`. -/
theorem Complex.exists_norm_seriesCoeff_standardFn_neg_half_le :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧
      ∀ n ≥ N, ‖seriesCoeff (standardFn ((-(1 / 2) : ℝ) : ℂ)) 0 n‖
        ≤ C * (n : ℝ) ^ (-(3 / 2) : ℝ) := by
  obtain ⟨C, N, hC, h⟩ := Complex.exists_norm_seriesCoeff_standardFn_le Real.neg_half_ne_neg_natCast
  exact ⟨C, N, hC, fun n hn => by simpa only [Real.neg_half_sub_one] using h n hn⟩

/-- **The threshold-removal bridge.** A bound holding from index `N` on becomes a bound holding at
every index `n ≥ M`, at the cost of enlarging the constant by the finite initial segment's worth of
quotients. The dominator must be positive on the whole range of the conclusion — that is what makes
each initial quotient meaningful. Here `u` is nonnegative, `C > 0` and `u n ≤ C * g n` for `n ≥ N`.
-/
theorem exists_forall_ge_of_eventually_le {u g : ℕ → ℝ} {C : ℝ} {N M : ℕ}
    (hu : ∀ n, 0 ≤ u n) (hg : ∀ n, M ≤ n → 0 < g n) (hC : 0 < C)
    (h : ∀ n ≥ N, u n ≤ C * g n) :
    ∃ C' : ℝ, 0 < C' ∧ C ≤ C' ∧ ∀ n, M ≤ n → u n ≤ C' * g n := by
  set S : ℝ := ∑ k ∈ Finset.Ico M N, u k / g k with hS
  have hS0 : 0 ≤ S := by
    refine Finset.sum_nonneg fun k hk => ?_
    exact div_nonneg (hu k) (hg k (Finset.mem_Ico.mp hk).1).le
  refine ⟨C + S, by linarith, by linarith, fun n hn => ?_⟩
  have hgn := hg n hn
  rcases Nat.lt_or_ge n N with hlt | hge
  · have hmem : n ∈ Finset.Ico M N := Finset.mem_Ico.mpr ⟨hn, hlt⟩
    have hle : u n / g n ≤ S := by
      refine Finset.single_le_sum (f := fun k => u k / g k) (fun k hk => ?_) hmem
      exact div_nonneg (hu k) (hg k (Finset.mem_Ico.mp hk).1).le
    rw [div_le_iff₀ hgn] at hle
    nlinarith
  · have := h n hge
    nlinarith

/-- **The standard scale from above, at every index from `1` on.** One constant, no threshold, for a
real `a` that is not a nonpositive integer. -/
theorem Complex.exists_forall_norm_seriesCoeff_standardFn_le {a : ℝ} (ha : ∀ m : ℕ, a ≠ -(m : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ‖seriesCoeff (standardFn ((a : ℝ) : ℂ)) 0 n‖ ≤ C * (n : ℝ) ^ (a - 1) := by
  obtain ⟨C, N, hC, h⟩ := Complex.exists_norm_seriesCoeff_standardFn_le ha
  obtain ⟨C', hC', -, hforall⟩ :=
    exists_forall_ge_of_eventually_le (M := 1) (N := N)
      (u := fun n => ‖seriesCoeff (standardFn ((a : ℝ) : ℂ)) 0 n‖)
      (g := fun n => (n : ℝ) ^ (a - 1))
      (fun n => norm_nonneg _)
      (fun n hn => Real.rpow_pos_of_pos (by exact_mod_cast hn) _) hC h
  exact ⟨C', hC', hforall⟩

/-! ## The fences -/

/-- **The obstruction at index `0`.** Away from the pole exponent the bound cannot hold at
every index: the dominator `n^(a-1)` vanishes at `n = 0` while the constant coefficient of
the standard function is `1`. The quantifier `∀ n ≥ 1` above is therefore sharp. -/
theorem Complex.not_exists_forall_norm_seriesCoeff_standardFn_le {a : ℝ} (ha : a ≠ 1) :
    ¬ ∃ C : ℝ, ∀ n : ℕ,
      ‖seriesCoeff (standardFn ((a : ℝ) : ℂ)) 0 n‖ ≤ C * (n : ℝ) ^ (a - 1) := by
  rintro ⟨C, h⟩
  have h0 := h 0
  have hz : ((0 : ℕ) : ℝ) ^ (a - 1) = 0 := by
    rw [Nat.cast_zero]
    exact Real.zero_rpow (sub_ne_zero.mpr ha)
  have hcoeff : seriesCoeff (standardFn ((a : ℝ) : ℂ)) 0 0 = 1 := by
    rw [seriesCoeff_standardFn, Ring.choose_zero_right]
  rw [hcoeff, hz, norm_one, mul_zero] at h0
  linarith

/-- At the excluded exponent `a = 0` the standard function is the constant `1`, so its
coefficients vanish from index `1` on and the upper bound survives with any positive
constant (stated here with constant `1`). The exclusion `∀ m, a ≠ -m` is therefore needed for
the reading of the scale as an equivalence, not for this inequality at `a = 0`. -/
theorem Complex.norm_seriesCoeff_standardFn_zero_le :
    ∀ n : ℕ, 1 ≤ n → ‖seriesCoeff (standardFn ((0 : ℝ) : ℂ)) 0 n‖
      ≤ 1 * (n : ℝ) ^ ((0 : ℝ) - 1) := by
  intro n hn
  have hcoeff : seriesCoeff (standardFn ((0 : ℝ) : ℂ)) 0 n = 0 := by
    rw [seriesCoeff_standardFn_ofReal, Real.seriesCoeff_standardFn]
    have h0 : (0 : ℝ) + n - 1 = (-((0 : ℕ) : ℝ)) + n - 1 := by norm_num
    rw [h0, Ring.choose_eq_zero_of_neg_natCast 0 (by omega : (0 : ℕ) < n),
      Complex.ofReal_zero]
  rw [hcoeff, norm_zero, one_mul]
  exact Real.rpow_nonneg (Nat.cast_nonneg n) _

/-- **The lower bound is what fails at the excluded exponent.** At `a = 0` no positive
constant and no threshold give `low · n^(a-1) ≤ ‖[z^n] (1 - z)^(-a)‖`, because the left side
is positive and the right side is zero. This asymmetry is what makes the exclusion
`∀ m, a ≠ -m` indispensable on the lower-bound side while the upper bound survives it. -/
theorem Complex.not_exists_lower_bound_seriesCoeff_standardFn_zero :
    ¬ ∃ (low : ℝ) (N : ℕ), 0 < low ∧
      ∀ n ≥ N, low * (n : ℝ) ^ ((0 : ℝ) - 1)
        ≤ ‖seriesCoeff (standardFn ((0 : ℝ) : ℂ)) 0 n‖ := by
  rintro ⟨low, N, hlow, h⟩
  have hn1 : 1 ≤ max N 1 := le_max_right _ _
  have hbig : N ≤ max N 1 := le_max_left _ _
  have hpos : (0 : ℝ) < ((max N 1 : ℕ) : ℝ) := by exact_mod_cast hn1
  have hcoeff : seriesCoeff (standardFn ((0 : ℝ) : ℂ)) 0 (max N 1) = 0 := by
    rw [seriesCoeff_standardFn_ofReal, Real.seriesCoeff_standardFn]
    have h0 : (0 : ℝ) + (max N 1 : ℕ) - 1 = (-((0 : ℕ) : ℝ)) + (max N 1 : ℕ) - 1 := by
      norm_num
    rw [h0, Ring.choose_eq_zero_of_neg_natCast 0 (by omega : (0 : ℕ) < max N 1),
      Complex.ofReal_zero]
  have hle := h (max N 1) hbig
  rw [hcoeff, norm_zero] at hle
  have hrp : (0 : ℝ) < ((max N 1 : ℕ) : ℝ) ^ ((0 : ℝ) - 1) := Real.rpow_pos_of_pos hpos _
  nlinarith
