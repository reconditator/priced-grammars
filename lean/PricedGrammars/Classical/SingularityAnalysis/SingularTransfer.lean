/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.SingularityAnalysis.StandardScale
import PricedGrammars.Classical.SingularityAnalysis.CauchyBound


/-!
# The coefficient transfer for a subtracted singularity

This file proves the coefficient transfer of singularity analysis in its *subtracted* form:
the singular part is known exactly, it is subtracted, and what remains extends to a strictly
larger disc. The input is a germ identity at the origin,

`f z = c · (1 - z / ρ)^(-a) + g z`,

with `g` differentiable on the disc of radius `r' > ρ` and continuous up to its boundary, and
`M` a bound for `‖g‖` on the circle of radius `r'`. The outputs, in order of increasing hypotheses:

* `Complex.norm_seriesCoeff_sub_singular_le` — **the explicit error**: the difference between
  `[z^n] f` and the singular part's coefficient is at most `M / r' ^ n`, for every complex `a`
  and `c`, with no constant lost;
* `Complex.norm_seriesCoeff_sub_singular_le_ratio` — the same, rewritten as the main scale `ρ^(-n)`
  times the **explicit geometric ratio** `(ρ / r')^n`, which is `< 1`, for `0 < ρ < r'`;
* `Complex.isLittleO_seriesCoeff_sub_singular` — the error is negligible against `n^α · ρ^(-n)` for
  *every* real `α`, negative ones included, for `0 < ρ < r'`;
* `Complex.isEquivalent_seriesCoeff_of_decomposition` and
  `Complex.isEquivalent_seriesCoeff_scale_of_decomposition` — the asymptotic
  `[z^n] f ~ c · n^(a-1) / Γ(a) · ρ^(-n)`, for real `a` not a nonpositive integer, `c ≠ 0` and
  `0 < ρ < r'`, with the scale left symbolic and with it evaluated.

The two classical specializations follow: `Complex.isEquivalent_seriesCoeff_pole` at `a = 1`, where
the singular part's coefficients are `c · ρ^(-n)` exactly, and
`Complex.isEquivalent_seriesCoeff_neg_half` at `a = -1/2`, where the exponent is `-3/2` and the
constant
is `-c/(2√π)`.

## Main results

* `Complex.analyticAt_standardFn_div`, `Complex.seriesCoeff_standardFn_div` — the rescaled singular
  shape and
  its coefficients, `Ring.choose (a + n - 1) n / ρ^n`, exactly, for every complex `a` and `ρ`.
* `Complex.seriesCoeff_standardFn_div_isEquivalent`, `Complex.isTheta_seriesCoeff_standardFn_div` —
  the
  rescaled scale at a real exponent not a nonpositive integer, and its `Θ` form for `c ≠ 0`.
* `Complex.seriesCoeff_eq_singular_add_remainder` — the decomposition read coefficient by
  coefficient.
* `Complex.norm_seriesCoeff_sub_singular_le`, `Complex.norm_seriesCoeff_sub_singular_le_ratio`,
  `Complex.isLittleO_seriesCoeff_sub_singular` — the error, three ways.
* `Complex.isEquivalent_seriesCoeff_of_decomposition`,
  `Complex.isEquivalent_seriesCoeff_scale_of_decomposition` — the transfer.
* `Complex.norm_seriesCoeff_sub_pole_le`, `Complex.isEquivalent_seriesCoeff_pole`,
  `Complex.isEquivalent_seriesCoeff_neg_half`
  — the two classical classes, with exponent and constant evaluated.

## Modeling decisions

* **The exponent convention is that of `Complex.standardFn`.** The shape is written with a
  *negative*
  exponent, `(1 - z/ρ)^(-a)`, so `a` reads directly as the strength of the singularity: the
  square-root class is `a = -1/2` and the simple pole is `a = 1`. The coefficient exponent is
  one less, `a - 1`, i.e. `-3/2` and `0`.
* **In the transfer statements the singularity sits at a real radius `ρ`** on the real axis;
  `ρ` and `r'` are real, `f`, `g` and `c` complex.
* **The remainder's regularity is `DiffContOnCl` on the larger ball, not analyticity on its
  closure.** That is the hypothesis under which Cauchy's inequality gives the bound on the circle
  of radius `r'`, and it is what a function continued up to a boundary circle satisfies.
* **The decomposition is a germ at the origin**, not a global identity, because `seriesCoeff`
  depends only on the germ (`seriesCoeff_congr`); a global identity supplies it with
  `Filter.Eventually.of_forall`.
* **Degenerate radius.** At `ρ = 0` the shape `(1 - z/0)^(-a)` is the constant `1` (division by
  `0` is `0`); the identity `Complex.seriesCoeff_standardFn_div` and the shape's analyticity hold
  there
  too and are stated for every `ρ`, so the positivity hypothesis appears only where it does work.

## Scope

* **The singular part must be known exactly and subtracted**, and the remainder must extend to a
  strictly larger disc (`ρ < r'`). This is the meromorphic / subtracted-singularity form of the
  transfer; a function whose singular expansion is known only up to an `O`-error near `ρ` is not
  covered here. The `O`-transfer on a Δ-domain is
  `PricedGrammars.Classical.SingularityAnalysis.DeltaTransferGeneral`, which this file
  does not use.
* **`0 < ρ` and `ρ < r'` are both load-bearing** for the asymptotic forms: the strict separation
  makes the remainder negligible, and at `ρ = 0` the comparison scale `(ρ⁻¹) ^ n` vanishes for every
  `n ≥ 1`.
* **Real exponents only** in the asymptotic forms; the exact coefficient identities hold for
  complex `a`. Nonpositive integer exponents are excluded from the asymptotic forms, where the
  shape is a polynomial.
* **One dominant singularity**: several singularities on the circle of radius `ρ` are not treated.

## Implementation notes

No contour beyond the circle that Cauchy's inequality already runs on is used: no keyhole, no
Hankel path, no winding number, and no analytic continuation. The extension of `g` past `ρ` is a
*hypothesis*, not something constructed here; that is why this transfer costs a bound rather than
a contour deformation.

## References

Flajolet and Odlyzko, *Singularity analysis of generating functions*, SIAM J. Discrete Math.
3 (1990); Flajolet and Sedgewick, *Analytic Combinatorics*, Chapter VI.

## Tags

singularity analysis, transfer theorem, asymptotics, analytic combinatorics
-/

@[expose] public section

open Filter Topology Asymptotics Complex Set Metric

/-! ## The singular shape at an arbitrary radius -/

/-- The rescaled singular shape `z ↦ (1 - z/ρ)^(-a)` is analytic at the origin, for every
`ρ` — at `ρ = 0` it degenerates to the constant `1`, which is analytic too. -/
theorem Complex.analyticAt_standardFn_div (a : ℂ) (rho : ℂ) :
    AnalyticAt ℂ (fun z : ℂ => standardFn a (z / rho)) 0 := by
  have h := (analyticAt_standardFn a).comp_mul rho⁻¹
  have hfun : (fun z : ℂ => standardFn a (rho⁻¹ * z))
      = fun z : ℂ => standardFn a (z / rho) := by funext z; rw [div_eq_inv_mul]
  rwa [hfun] at h

/-- The coefficients of a dilated singular shape. -/
theorem Complex.seriesCoeff_standardFn_comp_mul (a w : ℂ) (n : ℕ) :
    seriesCoeff (fun z => standardFn a (w * z)) 0 n = w ^ n * Ring.choose (a + n - 1) n := by
  rw [seriesCoeff_comp_mul' (analyticAt_standardFn a) w n, seriesCoeff_standardFn]

/-- **The coefficients of the singular shape at radius `ρ`**: the normalised generalized
binomial coefficients, divided by `ρ ^ n`, exactly. -/
theorem Complex.seriesCoeff_standardFn_div (a rho : ℂ) (n : ℕ) :
    seriesCoeff (fun z => standardFn a (z / rho)) 0 n
      = Ring.choose (a + n - 1) n / rho ^ n := by
  have hfun : (fun z : ℂ => standardFn a (z / rho)) = fun z => standardFn a (rho⁻¹ * z) := by
    funext z; rw [div_eq_inv_mul]
  rw [hfun, seriesCoeff_standardFn_comp_mul, inv_pow, div_eq_inv_mul]

/-- **The singular shape's coefficient asymptotic at radius `ρ`**, at a real exponent `a` that is
not a nonpositive integer: `[z^n] (1 - z/ρ)^(-a) ~ n^(a-1) / Γ(a) · ρ^(-n)`. -/
theorem Complex.seriesCoeff_standardFn_div_isEquivalent {a : ℝ} (ha : ∀ m : ℕ, a ≠ -(m : ℝ))
    (rho : ℝ) :
    IsEquivalent atTop
      (fun n : ℕ => seriesCoeff (fun z => standardFn ((a : ℝ) : ℂ) (z / (rho : ℂ))) 0 n)
      (fun n : ℕ => (((n : ℝ) ^ (a - 1) / Real.Gamma a * (rho⁻¹) ^ n : ℝ) : ℂ)) := by
  have hbase := seriesCoeff_standardFn_isEquivalent ha
  have hgeom : IsEquivalent atTop (fun n : ℕ => (((rho⁻¹) ^ n : ℝ) : ℂ))
      (fun n : ℕ => (((rho⁻¹) ^ n : ℝ) : ℂ)) := IsEquivalent.refl
  have hmul := hbase.mul hgeom
  refine hmul.congr_left ?_ |>.congr_right ?_
  · refine .of_forall fun n => ?_
    simp only [Pi.mul_apply]
    rw [seriesCoeff_standardFn_div, seriesCoeff_standardFn]
    push_cast
    rw [div_eq_mul_inv, ← inv_pow]
  · refine .of_forall fun n => ?_
    simp only [Pi.mul_apply]
    push_cast
    ring

/-- **The `Θ` form of the rescaled scale**, at a real exponent `a` that is not a nonpositive
integer. It is the hypothesis the absorption lemma takes. The caller's coefficient `c` on the
singular part must be nonzero: a vanishing one would leave no main term. -/
theorem Complex.isTheta_seriesCoeff_standardFn_div {a : ℝ} (ha : ∀ m : ℕ, a ≠ -(m : ℝ)) (rho : ℝ)
    {c : ℂ} (hc : c ≠ 0) :
    (fun n : ℕ => c * seriesCoeff (fun z => standardFn ((a : ℝ) : ℂ) (z / (rho : ℂ))) 0 n)
      =Θ[atTop] fun n : ℕ => (n : ℝ) ^ (a - 1) * (rho⁻¹) ^ n := by
  have hΓ : Real.Gamma a ≠ 0 := Real.Gamma_ne_zero ha
  have hcΓ : c / (Real.Gamma a : ℂ) ≠ 0 := div_ne_zero hc (by exact_mod_cast hΓ)
  refine isTheta_of_isEquivalent_const_mul hcΓ ?_
  have h := (IsEquivalent.refl (u := fun _ : ℕ => c)).mul
    (seriesCoeff_standardFn_div_isEquivalent ha rho)
  refine h.congr_right (.of_forall fun n => ?_)
  simp only [Pi.mul_apply]
  push_cast
  field_simp

/-- **The pole class at radius `ρ`**: the coefficients are `ρ^(-n)` exactly, with no
polynomial prefactor and no asymptotic error. -/
theorem Complex.seriesCoeff_standardFn_div_pole (rho : ℂ) (n : ℕ) :
    seriesCoeff (fun z => standardFn (1 : ℂ) (z / rho)) 0 n = 1 / rho ^ n := by
  rw [seriesCoeff_standardFn_div, Complex.choose_one_add_natCast_sub_one]

/-- **The square-root class's `Θ` form**, with the coefficient exponent evaluated to `-3/2`, for a
coefficient `c ≠ 0` on the singular part. -/
theorem Complex.isTheta_seriesCoeff_standardFn_neg_half_div (rho : ℝ) {c : ℂ} (hc : c ≠ 0) :
    (fun n : ℕ =>
        c * seriesCoeff (fun z => standardFn ((-(1 / 2) : ℝ) : ℂ) (z / (rho : ℂ))) 0 n)
      =Θ[atTop] fun n : ℕ => (n : ℝ) ^ (-(3 / 2) : ℝ) * (rho⁻¹) ^ n := by
  have heq : (fun n : ℕ => (n : ℝ) ^ ((-(1 / 2) : ℝ) - 1) * (rho⁻¹) ^ n)
      = fun n : ℕ => (n : ℝ) ^ (-(3 / 2) : ℝ) * (rho⁻¹) ^ n := by
    funext n; rw [Real.neg_half_sub_one]
  rw [← heq]
  exact isTheta_seriesCoeff_standardFn_div Real.neg_half_ne_neg_natCast rho hc

/-! ## The coefficientwise split -/

section Split

variable {f g : ℂ → ℂ} {c a : ℂ} {rho r' M : ℝ}

/-- The decomposition read coefficient by coefficient: `[z^n] f` is the singular part's coefficient
plus the remainder's. Here `f z = c * (1 - z / ρ) ^ (-a) + g z` near `0`, with `g` holomorphic on
the open disc of radius `r'` and continuous on its closure, and `r' > 0`. -/
theorem Complex.seriesCoeff_eq_singular_add_remainder (hr' : 0 < r')
    (hg : DiffContOnCl ℂ g (ball 0 r'))
    (hdecomp : ∀ᶠ z in 𝓝 (0 : ℂ), f z = c * standardFn a (z / (rho : ℂ)) + g z) (n : ℕ) :
    seriesCoeff f 0 n
      = c * Ring.choose (a + n - 1) n / (rho : ℂ) ^ n + seriesCoeff g 0 n := by
  have hgA : AnalyticAt ℂ g 0 := (DiffContOnCl.hasFPowerSeriesAt_cauchyPowerSeries hr'
      hg).analyticAt
  have hdivA : AnalyticAt ℂ (fun z : ℂ => standardFn a (z / (rho : ℂ))) 0 :=
    analyticAt_standardFn_div a (rho : ℂ)
  have hcmul : AnalyticAt ℂ (fun z : ℂ => c * standardFn a (z / (rho : ℂ))) 0 :=
    analyticAt_const.mul hdivA
  rw [seriesCoeff_congr hdecomp n, seriesCoeff_add hcmul hgA n,
    seriesCoeff_const_mul hdivA c n, seriesCoeff_standardFn_div, mul_div_assoc]

/-- **The transfer, explicit-error form.** The error is bounded by the caller's own sup bound for
the remainder on the circle of radius `r'`, at the rate `r'` sets, with no constant lost. Here
`f z = c * (1 - z / ρ) ^ (-a) + g z` near `0`, with `g` holomorphic on the open disc of radius `r'`
and continuous on its closure, `r' > 0` and `‖g‖ ≤ M` on the circle of radius `r'`; the error is at
most `M / r' ^ n`. -/
theorem Complex.norm_seriesCoeff_sub_singular_le (hr' : 0 < r')
    (hg : DiffContOnCl ℂ g (ball 0 r'))
    (hM : ∀ z ∈ sphere (0 : ℂ) r', ‖g z‖ ≤ M)
    (hdecomp : ∀ᶠ z in 𝓝 (0 : ℂ), f z = c * standardFn a (z / (rho : ℂ)) + g z) (n : ℕ) :
    ‖seriesCoeff f 0 n - c * Ring.choose (a + n - 1) n / (rho : ℂ) ^ n‖ ≤ M / r' ^ n := by
  rw [seriesCoeff_eq_singular_add_remainder hr' hg hdecomp n, add_sub_cancel_left]
  exact DiffContOnCl.norm_seriesCoeff_le hr' hg hM n

/-- **The transfer, geometric-ratio form.** The error is at most `M` times the main term's own scale
`ρ^(-n)` times the explicit ratio `(ρ / r')^n`, which is strictly less than one for `n ≥ 1`: the
bound is exponentially smaller than the scale, at a rate the caller reads off the two radii. Here
`0 < ρ < r'`, `f z = c * (1 - z / ρ) ^ (-a) + g z` near `0`, with `g` holomorphic on the open disc
of radius `r'` and continuous on its closure, and `‖g‖ ≤ M` on the circle of radius `r'`. -/
theorem Complex.norm_seriesCoeff_sub_singular_le_ratio (hrho : 0 < rho) (hlt : rho < r')
    (hg : DiffContOnCl ℂ g (ball 0 r'))
    (hM : ∀ z ∈ sphere (0 : ℂ) r', ‖g z‖ ≤ M)
    (hdecomp : ∀ᶠ z in 𝓝 (0 : ℂ), f z = c * standardFn a (z / (rho : ℂ)) + g z) (n : ℕ) :
    ‖seriesCoeff f 0 n - c * Ring.choose (a + n - 1) n / (rho : ℂ) ^ n‖
      ≤ M * (rho / r') ^ n / rho ^ n := by
  have hr' : 0 < r' := hrho.trans hlt
  refine (norm_seriesCoeff_sub_singular_le hr' hg hM hdecomp n).trans_eq ?_
  rw [div_pow]
  field_simp

/-- **The transfer, negligibility form.** The error is `o` of the scale `n^α · ρ^(-n)` for every
real `α` — including the negative exponents a square-root singularity contributes. Here
`0 < ρ < r'`, `f z = c * (1 - z / ρ) ^ (-a) + g z` near `0`, with `g` holomorphic on the open disc
of radius `r'` and continuous on its closure, and `‖g‖ ≤ M` on the circle of radius `r'`. -/
theorem Complex.isLittleO_seriesCoeff_sub_singular (hrho : 0 < rho) (hlt : rho < r') (alpha : ℝ)
    (hg : DiffContOnCl ℂ g (ball 0 r'))
    (hM : ∀ z ∈ sphere (0 : ℂ) r', ‖g z‖ ≤ M)
    (hdecomp : ∀ᶠ z in 𝓝 (0 : ℂ), f z = c * standardFn a (z / (rho : ℂ)) + g z) :
    (fun n : ℕ => seriesCoeff f 0 n - c * Ring.choose (a + n - 1) n / (rho : ℂ) ^ n)
      =o[atTop] fun n : ℕ => (n : ℝ) ^ alpha * (rho⁻¹) ^ n :=
  isLittleO_of_norm_le_div_pow hrho hlt
    (norm_seriesCoeff_sub_singular_le (hrho.trans hlt) hg hM hdecomp)

end Split

/-! ## The transfer -/

section Asymptotic

variable {f g : ℂ → ℂ} {c : ℂ} {a rho r' M : ℝ}

/-- **The transfer.** With the singular part subtracted exactly (`c ≠ 0`, real `a` not a
nonpositive integer, `0 < ρ`) and the remainder holomorphic on a strictly larger disc and
continuous up to its boundary, `[z^n] f` is asymptotically the singular part's coefficient. -/
theorem Complex.isEquivalent_seriesCoeff_of_decomposition
    (ha : ∀ m : ℕ, a ≠ -(m : ℝ)) (hc : c ≠ 0) (hrho : 0 < rho) (hlt : rho < r')
    (hg : DiffContOnCl ℂ g (ball 0 r'))
    (hM : ∀ z ∈ sphere (0 : ℂ) r', ‖g z‖ ≤ M)
    (hdecomp : ∀ᶠ z in 𝓝 (0 : ℂ),
      f z = c * standardFn ((a : ℝ) : ℂ) (z / (rho : ℂ)) + g z) :
    IsEquivalent atTop (fun n : ℕ => seriesCoeff f 0 n)
      (fun n : ℕ =>
        c * seriesCoeff (fun z => standardFn ((a : ℝ) : ℂ) (z / (rho : ℂ))) 0 n) := by
  have hr' : 0 < r' := hrho.trans hlt
  have hmain := isTheta_seriesCoeff_standardFn_div ha rho hc
  have hrem : ∀ n, ‖seriesCoeff g 0 n‖ ≤ M / r' ^ n :=
    fun n => DiffContOnCl.norm_seriesCoeff_le hr' hg hM n
  have habs := isEquivalent_add_of_norm_le_div_pow (C := M) hrho hlt hmain hrem
  refine habs.congr_left (.of_forall fun n => ?_)
  change c * seriesCoeff (fun z => standardFn ((a : ℝ) : ℂ) (z / (rho : ℂ))) 0 n
      + seriesCoeff g 0 n = seriesCoeff f 0 n
  rw [seriesCoeff_eq_singular_add_remainder hr' hg hdecomp n,
    seriesCoeff_standardFn_div, mul_div_assoc]

/-- **The transfer with the scale evaluated**: `[z^n] f ~ c · n^(a-1) / Γ(a) · ρ^(-n)`. Here `a` is
real and not a nonpositive integer, `c ≠ 0`, `0 < ρ < r'`, `f z = c * (1 - z / ρ) ^ (-a) + g z` near
`0`, with `g` holomorphic on the open disc of radius `r'` and continuous on its closure, and
`‖g‖ ≤ M` on the circle of radius `r'`. -/
theorem Complex.isEquivalent_seriesCoeff_scale_of_decomposition
    (ha : ∀ m : ℕ, a ≠ -(m : ℝ)) (hc : c ≠ 0) (hrho : 0 < rho) (hlt : rho < r')
    (hg : DiffContOnCl ℂ g (ball 0 r'))
    (hM : ∀ z ∈ sphere (0 : ℂ) r', ‖g z‖ ≤ M)
    (hdecomp : ∀ᶠ z in 𝓝 (0 : ℂ),
      f z = c * standardFn ((a : ℝ) : ℂ) (z / (rho : ℂ)) + g z) :
    IsEquivalent atTop (fun n : ℕ => seriesCoeff f 0 n)
      (fun n : ℕ => c * (((n : ℝ) ^ (a - 1) / Real.Gamma a * (rho⁻¹) ^ n : ℝ) : ℂ)) := by
  refine (isEquivalent_seriesCoeff_of_decomposition ha hc hrho hlt hg hM hdecomp).trans ?_
  exact (IsEquivalent.refl (u := fun _ : ℕ => c)).mul
    (seriesCoeff_standardFn_div_isEquivalent ha rho)

end Asymptotic

/-! ## The square-root class -/

section Fold

variable {f g : ℂ → ℂ} {c : ℂ} {rho r' M : ℝ}

/-- **The transfer at the square-root class.** A square-root singularity at `ρ`, with the singular
part subtracted exactly, gives `[z^n] f ~ -c · n^(-3/2) / (2√π) · ρ^(-n)`. Both the exponent and the
constant are evaluated, and the sign is explicit. Here `c ≠ 0`, `0 < ρ < r'`, `a = -1/2`,
`f z = c * (1 - z / ρ) ^ (-a) + g z` near `0`, with `g` holomorphic on the open disc of radius `r'`
and continuous on its closure, and `‖g‖ ≤ M` on the circle of radius `r'`. -/
theorem Complex.isEquivalent_seriesCoeff_neg_half
    (hc : c ≠ 0) (hrho : 0 < rho) (hlt : rho < r')
    (hg : DiffContOnCl ℂ g (ball 0 r'))
    (hM : ∀ z ∈ sphere (0 : ℂ) r', ‖g z‖ ≤ M)
    (hdecomp : ∀ᶠ z in 𝓝 (0 : ℂ),
      f z = c * standardFn ((-(1 / 2) : ℝ) : ℂ) (z / (rho : ℂ)) + g z) :
    IsEquivalent atTop (fun n : ℕ => seriesCoeff f 0 n)
      (fun n : ℕ =>
        c * ((-((n : ℝ) ^ (-(3 / 2) : ℝ) / (2 * Real.sqrt Real.pi)) * (rho⁻¹) ^ n : ℝ) : ℂ)) := by
  refine (isEquivalent_seriesCoeff_scale_of_decomposition Real.neg_half_ne_neg_natCast hc hrho hlt
    hg hM hdecomp).congr_right (.of_forall fun n => ?_)
  have hreal : (n : ℝ) ^ ((-(1 / 2) : ℝ) - 1) / Real.Gamma (-(1 / 2) : ℝ) * (rho⁻¹) ^ n
      = -((n : ℝ) ^ (-(3 / 2) : ℝ) / (2 * Real.sqrt Real.pi)) * (rho⁻¹) ^ n := by
    rw [Real.neg_half_sub_one, Real.Gamma_neg_half]
    ring
  simp only [hreal]

end Fold

/-! ## The simple-pole class -/

section Pole

variable {f g : ℂ → ℂ} {c : ℂ} {rho r' M : ℝ}

/-- **The transfer at the pole class, explicit-error form.** A simple pole at `ρ` gives
`[z^n] f = c · ρ^(-n) + O(r'^(-n))` with both terms explicit: the main term carries no polynomial
prefactor and no asymptotic error of its own. Here `a = 1`, `f z = c * (1 - z / ρ) ^ (-a) + g z`
near `0`, with `g` holomorphic on the open disc of radius `r'` and continuous on its closure,
`r' > 0` and `‖g‖ ≤ M` on the circle of radius `r'`. -/
theorem Complex.norm_seriesCoeff_sub_pole_le (hr' : 0 < r')
    (hg : DiffContOnCl ℂ g (ball 0 r'))
    (hM : ∀ z ∈ sphere (0 : ℂ) r', ‖g z‖ ≤ M)
    (hdecomp : ∀ᶠ z in 𝓝 (0 : ℂ), f z = c * standardFn 1 (z / (rho : ℂ)) + g z) (n : ℕ) :
    ‖seriesCoeff f 0 n - c / (rho : ℂ) ^ n‖ ≤ M / r' ^ n := by
  have h := norm_seriesCoeff_sub_singular_le hr' hg hM hdecomp n
  rwa [Complex.choose_one_add_natCast_sub_one, mul_one] at h

/-- **The transfer at the pole class, asymptotic form**: `[z^n] f ~ c · ρ^(-n)`. Here `a = 1`,
`c ≠ 0`, `0 < ρ < r'`, `f z = c * (1 - z / ρ) ^ (-a) + g z` near `0`, with `g` holomorphic on the
open disc of radius `r'` and continuous on its closure, and `‖g‖ ≤ M` on the circle of radius `r'`.
-/
theorem Complex.isEquivalent_seriesCoeff_pole
    (hc : c ≠ 0) (hrho : 0 < rho) (hlt : rho < r')
    (hg : DiffContOnCl ℂ g (ball 0 r'))
    (hM : ∀ z ∈ sphere (0 : ℂ) r', ‖g z‖ ≤ M)
    (hdecomp : ∀ᶠ z in 𝓝 (0 : ℂ),
      f z = c * standardFn ((1 : ℝ) : ℂ) (z / (rho : ℂ)) + g z) :
    IsEquivalent atTop (fun n : ℕ => seriesCoeff f 0 n) (fun n : ℕ => c / (rho : ℂ) ^ n) := by
  refine (isEquivalent_seriesCoeff_of_decomposition Real.one_ne_neg_natCast hc hrho hlt
    hg hM hdecomp).congr_right (.of_forall fun n => ?_)
  simp only [show ((1 : ℝ) : ℂ) = (1 : ℂ) by norm_num, seriesCoeff_standardFn_div_pole,
    mul_one_div]

end Pole
