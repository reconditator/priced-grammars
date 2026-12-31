/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.SingularityAnalysis.StandardScale
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.Calculus.Deriv.Abs
import PricedGrammars.Classical.SingularityAnalysis.SingularTransfer

/-!
# Witnesses: what fails, and where the statements are not vacuous

Most results of the singularity-analysis modules are implications, and an implication can be
true because its hypotheses are unsatisfiable or because its conclusion is degenerate. This file
collects controls against that: **refutations** showing that a hypothesis cannot be dropped or
weakened, **degenerations** showing what the excluded cases actually look like, and **exact
rows** pinning individual coefficients to rational numbers, so that a sign or an exponent error
in the asymptotic statements is caught by an exact equality.

## Main results

### The refutations

* `Counterexample.not_isEquivalent_seriesCoeff_rpow_at_zero` — **the bare power `n^(a-1)` is not
  the coefficient scale at a nonpositive integer.** At `a = 0` the coefficients of `(1 - x)^(-a)`
  vanish from index `1` on while `n^(a-1)` never does, so the two are not asymptotically
  equivalent. This does not refute the equivalences of
  `PricedGrammars.Classical.SingularityAnalysis.StandardScale` with `∀ m : ℕ, a ≠ -m`
  dropped: their scale `n^(a-1) / Γ(a)` carries the junk value `Γ(-m) = 0`, so at `a = -m` both
  sides are eventually `0` and the equivalence holds there too; the exclusion only removes the
  degenerate case.
* `Counterexample.not_isLittleO_geom_at_equal_radii` — the strict inequality `r < r'` in
  `isLittleO_geom_rpow_mul_geom` cannot be weakened to `r ≤ r'`: at equal radii the
  comparison is a sequence against itself.
* `Counterexample.not_exists_norm_cauchyConv_le_div_pow_const` — the factor `n + 1` in
  `norm_cauchyConv_le_nsmul_div_pow` is not removable: for the all-ones sequences at radius
  `1` the convolution is exactly `n + 1` and no constant dominates it.
* `Counterexample.not_isEquivalent_cauchyConv_of_tsum_eq_zero` — `hmass` in
  `isEquivalent_cauchyConv` is
  load-bearing. `Counterexample.massZeroSeq` and `Counterexample.linearSeq` satisfy **every other
  hypothesis** — `ha`,
  `hshift` and `hdom` as the named lemmas below, and the numeric side conditions at `rho = 2`,
  `rho' = 1`, `M = 1` directly — and the conclusion is false for them.

### The degenerations

* `Counterexample.seriesCoeff_standardFnReal_eq_zero_at_zero` — the vanishing that drives the first
  refutation, stated on its own.
* `Counterexample.seriesCoeff_standardFn_div_eq_zero_of_radius_zero` — at `ρ = 0` the rescaled
  singular
  shape collapses to the constant `1`; this is what `0 < ρ` in the transfer excludes.
* `Counterexample.seriesCoeff_abs_eq_zero` — `seriesCoeff` is junk off the analytic functions: on
  `x ↦ |x|`, which is not differentiable at `0`, it is identically `0`.

### The exact rows

* `Counterexample.seriesCoeff_standardFn_neg_half_one`,
  `Counterexample.seriesCoeff_standardFn_neg_half_two`,
  `Counterexample.seriesCoeff_standardFn_neg_half_three`,
  `Counterexample.seriesCoeff_standardFn_neg_half_two_neg` — the square-root
  class's first coefficients as exact rationals, and their sign at index `2`.
* `Counterexample.seriesCoeff_standardFn_pole_five`,
  `Counterexample.seriesCoeff_standardFn_pole_eq_scale` — the pole class, where neither side of the
  scale degenerates.
* `Counterexample.seriesCoeff_standardFn_sq` — the Cauchy product on a concrete pair: the
  coefficients of
  `(1 - z)^(-2)` computed as the convolution of two pole sequences are exactly `n + 1`.

## Modeling decisions

* Every control is a specific function, sequence or parameter value (`a = 0`, `a = 1`,
  `a = -1/2`, `ρ = 0`, `r = r' = 1`, the all-ones sequences, `Counterexample.massZeroSeq`,
  `Counterexample.linearSeq`); a
  refutation is stated as the negation of the conclusion of the theorem it tests, at that
  instance.
* `seriesCoeff` is defined on every function and returns `0` where there is no power series;
  `Counterexample.seriesCoeff_abs_eq_zero` exhibits this junk value.

## Scope

* This module is a witness: each refutation is one explicit sequence or function showing that a
  hypothesis of the singularity-analysis statements (a strict inequality of radii, the factor
  `n + 1`, the mass condition of the convolution) cannot be dropped, or (at `a = 0`) that the
  scale without `Γ(a)` fails; nothing here is a theorem about every power series.
* Each refutation shows that one hypothesis cannot be dropped **for one instance**; it does not
  classify all failures.
* The exact rows check finitely many coefficients; they do not replace the asymptotic statements
  they illustrate.
* A coefficient statement about `seriesCoeff` is meaningful only under a hypothesis that produces
  a power series; this file shows the junk value but does not audit the hypotheses of other
  modules.

## References

* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Chapter VI.

## Tags

witness, counterexample, sharpness, power series coefficient
-/

@[expose] public section

open Filter Topology Asymptotics

/-! ## The standard scale at a nonpositive integer -/

/-- At the excluded exponent `a = 0` the standard function is the constant `1`, so its
coefficients vanish from index `1` on. -/
theorem Counterexample.seriesCoeff_standardFnReal_eq_zero_at_zero {n : ℕ} (hn : 1 ≤ n) :
    seriesCoeff (Real.standardFn (0 : ℝ)) 0 n = 0 := by
  rw [Real.seriesCoeff_standardFn]
  have h0 : (0 : ℝ) + n - 1 = (-((0 : ℕ) : ℝ)) + n - 1 := by norm_num
  rw [h0, Ring.choose_eq_zero_of_neg_natCast 0 (by omega : (0 : ℕ) < n)]

/-- **The bare power fails at a nonpositive integer.** At `a = 0` the coefficients of `(1 - x)^(-a)`
are eventually zero while `n^(a-1)` is nonzero for `n ≥ 1`, so they are not asymptotically
equivalent. The standard-scale equivalences divide by `Γ(a)`, which is the junk value `0` at `a =
0`, so this does not show their exponent hypothesis is needed. -/
theorem Counterexample.not_isEquivalent_seriesCoeff_rpow_at_zero :
    ¬ IsEquivalent atTop (fun n : ℕ => seriesCoeff (Real.standardFn (0 : ℝ)) 0 n)
      (fun n : ℕ => (n : ℝ) ^ ((0 : ℝ) - 1)) := by
  intro h
  have hu : (fun n : ℕ => seriesCoeff (Real.standardFn (0 : ℝ)) 0 n) =ᶠ[atTop] 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact seriesCoeff_standardFnReal_eq_zero_at_zero hn
  have hu0 : IsEquivalent atTop (fun n : ℕ => seriesCoeff (Real.standardFn (0 : ℝ)) 0 n) 0 :=
    isEquivalent_zero_iff_eventually_zero.mpr hu
  have hv0 : IsEquivalent atTop (fun n : ℕ => (n : ℝ) ^ ((0 : ℝ) - 1)) 0 := h.symm.trans hu0
  have hv : (fun n : ℕ => (n : ℝ) ^ ((0 : ℝ) - 1)) =ᶠ[atTop] 0 :=
    isEquivalent_zero_iff_eventually_zero.mp hv0
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hv.and (eventually_ge_atTop 1))
  obtain ⟨hz, hn1⟩ := hN (max N 1) (le_max_left _ _)
  have hpos : (0 : ℝ) < ((max N 1 : ℕ) : ℝ) ^ ((0 : ℝ) - 1) :=
    Real.rpow_pos_of_pos (by exact_mod_cast hn1) _
  rw [Pi.zero_apply] at hz
  exact absurd hz (ne_of_gt hpos)

/-- The scale is inhabited where neither side degenerates: at the pole exponent `a = 1` both
the coefficient and the scale's value are the constant `1`. -/
theorem Counterexample.seriesCoeff_standardFn_pole_eq_scale (n : ℕ) :
    seriesCoeff (Real.standardFn (1 : ℝ)) 0 n = 1 ∧
      (n : ℝ) ^ ((1 : ℝ) - 1) / Real.Gamma 1 = 1 :=
  ⟨Real.seriesCoeff_standardFn_pole n, Real.natCast_rpow_one_sub_one_div_Gamma_one n⟩

/-! ## The exact rows of the square-root class -/

/-- `[x^1] (1 - x)^{1/2} = -1/2`. -/
theorem Counterexample.seriesCoeff_standardFn_neg_half_one : seriesCoeff (Real.standardFn (-(1/2) :
    ℝ)) 0 1 = -(1/2) := by
  rw [Real.seriesCoeff_standardFn, Ring.choose_eq_prod_div]
  norm_num [Finset.prod_range_succ]

/-- `[x^2] (1 - x)^{1/2} = -1/8`. -/
theorem Counterexample.seriesCoeff_standardFn_neg_half_two : seriesCoeff (Real.standardFn (-(1/2) :
    ℝ)) 0 2 = -(1/8) := by
  rw [Real.seriesCoeff_standardFn, Ring.choose_eq_prod_div]
  norm_num [Finset.prod_range_succ]

/-- `[x^3] (1 - x)^{1/2} = -1/16`. -/
theorem Counterexample.seriesCoeff_standardFn_neg_half_three : seriesCoeff (Real.standardFn (-(1/2)
    : ℝ)) 0 3 = -(1/16) := by
  rw [Real.seriesCoeff_standardFn, Ring.choose_eq_prod_div]
  norm_num [Finset.prod_range_succ]

/-- The square-root class's coefficients are negative at index `2`, matching the sign of
the constant `-1/(2√π)` in `Real.seriesCoeff_standardFn_neg_half_isEquivalent`. -/
theorem Counterexample.seriesCoeff_standardFn_neg_half_two_neg : seriesCoeff (Real.standardFn
    (-(1/2) : ℝ)) 0 2 < 0 := by
  rw [Counterexample.seriesCoeff_standardFn_neg_half_two]; norm_num

/-- `[z^5] (1 - z)^(-1) = 1`, over `ℂ`. -/
theorem Counterexample.seriesCoeff_standardFn_pole_five : seriesCoeff (Complex.standardFn (1 : ℂ)) 0
    5 = 1 :=
  Complex.seriesCoeff_standardFn_pole 5

/-! ## The Cauchy product on a concrete pair -/

/-- The convolution of the constant-one sequences is `n + 1`. -/
theorem Counterexample.cauchyConv_one_one {R : Type*} [Semiring R] (n : ℕ) :
    cauchyConv (fun _ : ℕ => (1 : R)) (fun _ : ℕ => (1 : R)) n = n + 1 := by
  simp [cauchyConv]

/-- **The Cauchy product, checked on a concrete pair**: squaring `(1 - z)^(-1)` gives
`(1 - z)^(-2)`, whose coefficients are `n + 1`. -/
theorem Counterexample.seriesCoeff_standardFn_sq (n : ℕ) :
    seriesCoeff (fun z => Complex.standardFn (1 : ℂ) z * Complex.standardFn (1 : ℂ) z) 0 n = n + 1
        := by
  rw [seriesCoeff_mul (Complex.analyticAt_standardFn 1) (Complex.analyticAt_standardFn 1) n]
  have hone : seriesCoeff (Complex.standardFn (1 : ℂ)) 0 = fun _ : ℕ => (1 : ℂ) :=
    funext Complex.seriesCoeff_standardFn_pole
  rw [hone, cauchyConv_one_one]

/-- **The factor `n + 1` in the common-radius convolution bound is not removable.** For the
all-ones sequences, which obey the bound `‖a k‖ ≤ 1 / 1 ^ k`, the convolution is exactly
`n + 1`, and no constant dominates it. -/
theorem Counterexample.not_exists_norm_cauchyConv_le_div_pow_const :
    ¬ ∃ C : ℝ, ∀ n : ℕ,
      ‖cauchyConv (fun _ : ℕ => (1 : ℝ)) (fun _ : ℕ => (1 : ℝ)) n‖ ≤ C / (1 : ℝ) ^ n := by
  rintro ⟨C, h⟩
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have hval := h n
  rw [cauchyConv_one_one, one_pow, div_one, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)] at hval
  linarith

/-! ## Equal radii -/

/-- **The strict separation of radii cannot be weakened.** At `r = r' = 1` and exponent
`α = 0` the comparison of `isLittleO_geom_rpow_mul_geom` is a sequence against itself. -/
theorem Counterexample.not_isLittleO_geom_at_equal_radii :
    ¬ ((fun _ : ℕ => ((1 : ℝ)⁻¹) ^ (1 : ℕ))
      =o[atTop] fun n : ℕ => (n : ℝ) ^ (0 : ℝ) * ((1 : ℝ)⁻¹) ^ n) := by
  intro h
  have hbound := (Asymptotics.isLittleO_iff.mp h) (c := 1/2) (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hbound
  have hval := hN N le_rfl
  simp only [inv_one, one_pow, Real.rpow_zero, one_mul, norm_one] at hval
  linarith

/-! ## The total mass hypothesis of the convolution transfer -/

/-- A sequence with total mass `0`: `1` at index `0`, `-1` at index `1`, zero after. -/
def Counterexample.massZeroSeq (k : ℕ) : ℝ := if k = 0 then 1 else if k = 1 then -1 else 0

/-- A sequence whose backward shifts are asymptotically neutral but which is not eventually
constant: `n ↦ n + 1`. -/
def Counterexample.linearSeq (n : ℕ) : ℝ := (n : ℝ) + 1

/-- `Counterexample.massZeroSeq` is supported on `{0, 1}`. -/
theorem Counterexample.massZeroSeq_eq_zero {k : ℕ} (hk : 2 ≤ k) : massZeroSeq k = 0 := by
  have h0 : k ≠ 0 := by omega
  have h1 : k ≠ 1 := by omega
  simp [massZeroSeq, h0, h1]

/-- The total mass of `Counterexample.massZeroSeq` is `0` — the one hypothesis of
`isEquivalent_cauchyConv`
that this pair violates. -/
theorem Counterexample.tsum_massZeroSeq : ∑' k, massZeroSeq k = 0 := by
  rw [tsum_eq_sum (s := Finset.range 2) fun k hk =>
    massZeroSeq_eq_zero (by simpa using Nat.not_lt.mp (fun h => hk (Finset.mem_range.mpr h)))]
  simp [massZeroSeq, Finset.sum_range_succ]

/-- `Counterexample.massZeroSeq` obeys the geometric coefficient bound at radius `2` — the
hypothesis `ha` of
`isEquivalent_cauchyConv`. -/
theorem Counterexample.norm_massZeroSeq_le (k : ℕ) : ‖massZeroSeq k‖ ≤ 2 / (2 : ℝ) ^ k := by
  rcases k with _ | k
  · simp [massZeroSeq]
  rcases k with _ | k
  · norm_num [massZeroSeq]
  · rw [massZeroSeq_eq_zero (by omega), norm_zero]
    positivity

/-- The backward shifts of `Counterexample.linearSeq` are geometrically dominated at rate `1` — the
hypothesis `hdom` of `isEquivalent_cauchyConv`, with `M = 1` and `rho' = 1`. -/
theorem Counterexample.norm_linearSeq_shift_le (k n : ℕ) :
    ‖linearSeq (n - k)‖ ≤ 1 * (1 : ℝ) ^ k * ‖linearSeq n‖ := by
  have hle : ((n - k : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.sub_le n k
  rw [linearSeq, linearSeq, one_pow, one_mul, one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  linarith

/-- The backward shifts of `Counterexample.linearSeq` are asymptotically neutral — the hypothesis
`hshift`
of `isEquivalent_cauchyConv`. -/
theorem Counterexample.tendsto_linearSeq_shift_div (k : ℕ) :
    Tendsto (fun n : ℕ => linearSeq (n - k) / linearSeq n) atTop (𝓝 1) := by
  have hden : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hk : Tendsto (fun n : ℕ => (k : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  have hlim : Tendsto (fun n : ℕ => 1 - (k : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hk
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := by
    push_cast [Nat.cast_sub hn]; ring
  have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [linearSeq, linearSeq, hcast]
  field_simp
  ring

/-- The convolution of `Counterexample.massZeroSeq` with `Counterexample.linearSeq` is the constant
`1` from index `1` on;
in particular it does not vanish eventually. -/
theorem Counterexample.cauchyConv_massZeroSeq_linearSeq {n : ℕ} (hn : 1 ≤ n) :
    cauchyConv massZeroSeq linearSeq n = 1 := by
  have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (n + 1) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
  have hzero : ∀ k ∈ Finset.range (n + 1), k ∉ ({0, 1} : Finset ℕ) →
      massZeroSeq k * linearSeq (n - k) = 0 := by
    intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [massZeroSeq_eq_zero (by omega), zero_mul]
  rw [cauchyConv, ← Finset.sum_subset hsub hzero]
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    push_cast [Nat.cast_sub hn]; ring
  rw [Finset.sum_insert (by simp), Finset.sum_singleton]
  simp only [massZeroSeq, linearSeq, Nat.sub_zero]
  norm_num [hcast]

/-- **The total-mass hypothesis of `isEquivalent_cauchyConv` is load-bearing.** The pair
`Counterexample.massZeroSeq`, `Counterexample.linearSeq` satisfies every other hypothesis —
`Counterexample.norm_massZeroSeq_le` at
`rho = 2`, `Counterexample.tendsto_linearSeq_shift_div`, `Counterexample.norm_linearSeq_shift_le` at
`rho' = 1 < 2` — and
the conclusion is false: the convolution is identically `1` from index `1` on, while the
claimed equivalent is identically `0`. -/
theorem Counterexample.not_isEquivalent_cauchyConv_of_tsum_eq_zero :
    ¬ IsEquivalent atTop (cauchyConv massZeroSeq linearSeq)
      (fun n : ℕ => (∑' k, massZeroSeq k) * linearSeq n) := by
  intro h
  have hrhs : (fun n : ℕ => (∑' k, massZeroSeq k) * linearSeq n) = 0 := by
    funext n; rw [tsum_massZeroSeq, zero_mul]; rfl
  rw [hrhs] at h
  have hev : cauchyConv massZeroSeq linearSeq =ᶠ[atTop] 0 :=
    isEquivalent_zero_iff_eventually_zero.mp h
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev.and (eventually_ge_atTop 1))
  obtain ⟨hz, hn1⟩ := hN (max N 1) (le_max_left _ _)
  rw [Pi.zero_apply, cauchyConv_massZeroSeq_linearSeq hn1] at hz
  exact one_ne_zero hz

/-! ## The degenerate radius, and the junk value -/

/-- At `ρ = 0` the rescaled singular shape collapses: its coefficients vanish from index `1`
on, so every asymptotic statement about it compares two eventually-zero sequences. This is
what the hypothesis `0 < ρ` in the transfer excludes. -/
theorem Counterexample.seriesCoeff_standardFn_div_eq_zero_of_radius_zero (a : ℂ) {n : ℕ} (hn : 1
    ≤ n) :
    seriesCoeff (fun z => Complex.standardFn a (z / 0)) 0 n = 0 := by
  rw [Complex.seriesCoeff_standardFn_div, zero_pow (by omega), div_zero]

/-- **The coefficient functional really is junk off the analytic functions.** On `x ↦ |x|`,
which is not differentiable at `0`, `seriesCoeff` is identically `0`. A coefficient statement
is therefore meaningful only under a hypothesis that *produces* a power series, such as the
holomorphy and decomposition hypotheses of the transfers. -/
theorem Counterexample.seriesCoeff_abs_eq_zero (n : ℕ) : seriesCoeff (fun x : ℝ => |x|) 0 n = 0
    := by
  have hno : ¬ ∃ p : FormalMultilinearSeries ℝ ℝ ℝ,
      HasFPowerSeriesAt (fun x : ℝ => |x|) p 0 := by
    rintro ⟨p, hp⟩
    exact not_differentiableAt_abs_zero hp.analyticAt.differentiableAt
  rw [seriesCoeff, dif_neg hno]
