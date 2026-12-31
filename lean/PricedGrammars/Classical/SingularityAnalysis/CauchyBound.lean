/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import PricedGrammars.Classical.SingularityAnalysis.CauchyProduct
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Cauchy's coefficient inequality, and the remainder it makes negligible

A function analytic on a disc has power-series coefficients that decay geometrically at the
rate the radius sets: `‖[z^n] f‖ ≤ M / R ^ n` when `‖f‖ ≤ M` on the circle of radius `R`.
This file proves that inequality on the coefficient functional of
`PricedGrammars.Classical.SingularityAnalysis.CauchyProduct`, and then draws the
consequence a transfer argument needs: a coefficient sequence obeying the bound at a radius `r'`
is *negligible* against the scale `n ^ α · r ^ (-n)` at any radius `0 < r < r'`, for **every**
real `α`, negative ones included.

## Main results

* `norm_coeff_cauchyPowerSeries_le` — Cauchy's inequality on Mathlib's Cauchy power series:
  `R > 0` and a bound `‖f‖ ≤ M` on the circle of radius `R` give `‖coeff n‖ ≤ M / R ^ n`.
* `DiffContOnCl.hasFPowerSeriesAt_cauchyPowerSeries` — for `R > 0`, `DiffContOnCl` on the open disc
  (`E`
  complete) produces the power-series witness, so the bounds below do not hold for the
  junk-value reason.
* `DiffContOnCl.norm_seriesCoeff_le`, `DifferentiableOn.norm_seriesCoeff_le` —
  Cauchy's inequality on `[z^n]`, with the caller's own constant and no loss, under
  `DiffContOnCl` on the open disc, respectively differentiability on the closed disc, `R > 0`.
* `DifferentiableOn.exists_norm_seriesCoeff_le` — the constant supplied by compactness of
  the circle.
* `FormalMultilinearSeries.exists_norm_coeff_le_div_pow`,
  `HasFPowerSeriesAt.exists_norm_seriesCoeff_le_div_pow` — the radius form:
  for `0 < r` strictly below the radius of convergence, some `C > 0` gives `C / r ^ n`.
* `Asymptotics.isBigO_of_norm_le_div_pow` — a geometric coefficient bound read as a big-O statement.
* `isLittleO_geom_rpow_mul_geom`, `Asymptotics.isLittleO_of_norm_le_div_pow` — for `0 < r < r'` and
  every
  real `α`, a remainder bounded by `C / r' ^ n` is `o(n ^ α · r ^ (-n))`.
* `Asymptotics.isEquivalent_add_of_isLittleO`, `Asymptotics.isEquivalent_add_of_norm_le_div_pow` —
  the absorption
  lemma: given a main term of order exactly `Θ` of the scale, such a remainder does not change
  the asymptotic equivalence class.
* `Asymptotics.isTheta_of_isEquivalent_const_mul` — a complex sequence equivalent to `c · g n` with
  `c ≠ 0` is `Θ(g)`, supplying the hypothesis of the absorption lemma.

## Modeling decisions

* **The sup bound, not the mean bound.** `norm_coeff_cauchyPowerSeries_le` takes a pointwise
  bound `∀ z ∈ sphere c R, ‖f z‖ ≤ M` and has no integrability hypothesis. This is the form
  usable by a caller who knows `f` is bounded on a circle; a mean bound would demand
  integrability.
* **Statements about `seriesCoeff` always carry a hypothesis that produces the series.**
  `seriesCoeff` is total and junk off the analytic functions, so a bound on it could hold
  for a trivial reason. Every statement here about `seriesCoeff` carries `DiffContOnCl` on an
  open disc or `DifferentiableOn` on a closed disc, of positive radius, or a supplied
  `HasFPowerSeriesAt`.
* **Absorption takes the main term's order as a `Θ` hypothesis rather than deriving it.**
  That hypothesis matters: a sequence is asymptotically equivalent to `0` only when it
  vanishes eventually, so a main term allowed to be `o` of its own scale would make the
  conclusion say nothing. `Asymptotics.isTheta_of_isEquivalent_const_mul` supplies the hypothesis
  from a
  nonzero-constant equivalence, which is the shape a coefficient asymptotic takes.
* **Real exponents.** The scale is `n ^ α` with `α : ℝ` (the real power function), so the
  negative exponents produced by an algebraic singularity of exponent smaller than `1` are
  covered; radii are real numbers, with `r⁻¹ ^ n` written for `r ^ (-n)`.

## Scope

* Every bound here is an upper bound; no lower bound on coefficients is claimed.
* The strict gap `r < r'` between the two radii is needed in `isLittleO_geom_rpow_mul_geom`
  (`Counterexample.not_isLittleO_geom_at_equal_radii`);
  `Asymptotics.isLittleO_of_norm_le_div_pow` is not claimed at `r = r'` either.
* The absorption lemma needs the main term's `Θ` order as a hypothesis; the file does not
  derive it from the function being transferred.
* The Cauchy-inequality statements are over `ℂ` (complex differentiability); the radius form
  holds over any nontrivially normed field; `Asymptotics.isBigO_of_norm_le_div_pow`,
  `Asymptotics.isLittleO_of_norm_le_div_pow` and the absorption lemmas are for sequences in any
  normed group,
  `isLittleO_geom_rpow_mul_geom` compares real sequences, and
  `Asymptotics.isTheta_of_isEquivalent_const_mul` is for complex sequences.

## Implementation notes

Mathlib bounds a circle integral by a pointwise bound on the circle, and `cauchyPowerSeries` is
the integral whose value is the coefficient; `norm_coeff_cauchyPowerSeries_le` is the two put
together, in the sup-bound form (Mathlib's own Cauchy estimate for this series is the
mean-bound form). The radius form is Mathlib's geometric coefficient bound below the radius of
convergence, read on `FormalMultilinearSeries.coeff`. The negligibility statement is at a
**real** exponent `α`; it is derived from Mathlib's comparison at a natural-number power of `n`
by rounding `-α` up.

## References

Cauchy's coefficient inequality is in Chapter IV of Flajolet and Sedgewick,
*Analytic Combinatorics*, Cambridge University Press, 2009; the negligibility of an
exponentially smaller remainder against the main scale is the elementary half of the transfer
machinery of Chapter VI.

## Tags

Cauchy inequality, power series coefficient, asymptotics
-/

@[expose] public section

open Filter Topology Asymptotics Complex Set Metric

/-! ## Cauchy's inequality -/

section Cauchy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Cauchy's inequality**, on mathlib's Cauchy power series: a sup bound `M` for `f` on the circle
of radius `R > 0` about `c` bounds the `n`-th coefficient by `M / R ^ n`. -/
theorem norm_coeff_cauchyPowerSeries_le (f : ℂ → E) (c : ℂ) {R M : ℝ} (hR : 0 < R)
    (hM : ∀ z ∈ sphere c R, ‖f z‖ ≤ M) (n : ℕ) :
    ‖(cauchyPowerSeries f c R).coeff n‖ ≤ M / R ^ n := by
  rw [← FormalMultilinearSeries.norm_apply_eq_norm_coef]
  have hp : ∀ z ∈ sphere c R, ‖(z - c)⁻¹ ^ n • (z - c)⁻¹ • f z‖ ≤ M / (R ^ n * R) := by
    intro z hz
    have hzc : ‖z - c‖ = R := by simpa [Complex.dist_eq] using mem_sphere_iff_norm.1 hz
    rw [norm_smul, norm_smul, norm_pow, norm_inv, hzc]
    have hrw : R⁻¹ ^ n * (R⁻¹ * ‖f z‖) = ‖f z‖ / (R ^ n * R) := by
      rw [inv_pow, ← div_eq_inv_mul, ← div_eq_inv_mul, div_div, mul_comm R (R ^ n)]
    rw [hrw]
    gcongr
    exact hM z hz
  have hcirc := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
    (f := fun z => (z - c)⁻¹ ^ n • (z - c)⁻¹ • f z) (c := c) (R := R)
    (C := M / (R ^ n * R)) hR.le hp
  calc ‖cauchyPowerSeries f c R n‖
      = ‖(2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(c, R), (z - c)⁻¹ ^ n • (z - c)⁻¹ • f z‖ := by
        simp [cauchyPowerSeries]
    _ ≤ R * (M / (R ^ n * R)) := hcirc
    _ = M / R ^ n := by field_simp

variable [CompleteSpace E]

/-- Differentiability on the open disc of radius `R > 0` together with continuity up to its closure
*produces* the power-series witness at the centre. This is what keeps the bounds below from holding
for the junk-value reason. -/
theorem DiffContOnCl.hasFPowerSeriesAt_cauchyPowerSeries {f : ℂ → E} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DiffContOnCl ℂ f (ball c R)) :
    HasFPowerSeriesAt f (cauchyPowerSeries f c R) c := by
  lift R to NNReal using hR.le
  have hR' : 0 < R := by exact_mod_cast hR
  exact (hf.hasFPowerSeriesOnBall hR').hasFPowerSeriesAt

/-- **Cauchy's inequality for `[(z - c)^n]`**, sharp form: the caller's own sup bound on the circle
of radius `R` passes through to the coefficients at the rate `R ^ (-n)`, with no loss of constant.
Here `R > 0`, and `f` is differentiable on the open disc of radius `R` about `c` and continuous up
to its closure. -/
theorem DiffContOnCl.norm_seriesCoeff_le {f : ℂ → E} {c : ℂ} {R M : ℝ} (hR : 0 < R)
    (hf : DiffContOnCl ℂ f (ball c R)) (hM : ∀ z ∈ sphere c R, ‖f z‖ ≤ M) (n : ℕ) :
    ‖seriesCoeff f c n‖ ≤ M / R ^ n := by
  rw [seriesCoeff_eq (DiffContOnCl.hasFPowerSeriesAt_cauchyPowerSeries hR hf)]
  exact norm_coeff_cauchyPowerSeries_le f c hR hM n

/-- Cauchy's inequality from differentiability on the closed disc of radius `R > 0` about `c`: a
bound `M` of `‖f z‖` on its circle bounds the `n`-th coefficient by `M / R ^ n`. -/
theorem DifferentiableOn.norm_seriesCoeff_le {f : ℂ → E} {c : ℂ} {R M : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (closedBall c R)) (hM : ∀ z ∈ sphere c R, ‖f z‖ ≤ M) (n : ℕ) :
    ‖seriesCoeff f c n‖ ≤ M / R ^ n :=
  DiffContOnCl.norm_seriesCoeff_le hR
    ((hf.mono closure_ball_subset_closedBall).diffContOnCl) hM n

/-- The bound with its constant supplied by compactness of the circle: analyticity on a closed disc
of radius `R > 0` already forces the coefficients to decay at the rate `R ^ (-n)`. -/
theorem DifferentiableOn.exists_norm_seriesCoeff_le {f : ℂ → E} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (closedBall c R)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n, ‖seriesCoeff f c n‖ ≤ M / R ^ n := by
  obtain ⟨M, hMs⟩ := (isCompact_sphere c R).exists_bound_of_continuousOn
    (hf.continuousOn.mono sphere_subset_closedBall)
  have hM0 : 0 ≤ M := by
    have hz : c + ((R : ℝ) : ℂ) ∈ sphere c R := by
      simp [abs_of_pos hR]
    exact le_trans (norm_nonneg _) (hMs _ hz)
  exact ⟨M, hM0, fun n => DifferentiableOn.norm_seriesCoeff_le hR hf hMs n⟩

end Cauchy

/-! ## The radius form -/

section Radius

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E]

/-- **The radius form of the coefficient bound**: at a radius `r > 0` strictly below the radius of
convergence some constant works, which is all a big-O statement needs. -/
theorem FormalMultilinearSeries.exists_norm_coeff_le_div_pow {p : FormalMultilinearSeries 𝕜 𝕜 E} {r
    : ℝ}
    (hr : 0 < r) (hlt : ENNReal.ofReal r < p.radius) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, ‖p.coeff n‖ ≤ C / r ^ n := by
  lift r to NNReal using hr.le
  have hr' : 0 < r := by exact_mod_cast hr
  rw [ENNReal.ofReal_coe_nnreal] at hlt
  obtain ⟨C, hC, hCp⟩ := p.norm_le_div_pow_of_pos_of_lt_radius hr' hlt
  exact ⟨C, hC, fun n => by
    rw [← FormalMultilinearSeries.norm_apply_eq_norm_coef]; exact hCp n⟩

/-- The radius form, read on the coefficient functional: at a radius `r > 0` strictly below the
radius of convergence of a power series of `f` at `x`, the `n`-th coefficient is at most `C / r ^ n`
in norm for some constant `C > 0`. -/
theorem HasFPowerSeriesAt.exists_norm_seriesCoeff_le_div_pow {f : 𝕜 → E} {p :
    FormalMultilinearSeries 𝕜 𝕜 E}
    {x : 𝕜} (hp : HasFPowerSeriesAt f p x) {r : ℝ} (hr : 0 < r)
    (hlt : ENNReal.ofReal r < p.radius) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, ‖seriesCoeff f x n‖ ≤ C / r ^ n := by
  obtain ⟨C, hC, hCp⟩ := FormalMultilinearSeries.exists_norm_coeff_le_div_pow hr hlt
  exact ⟨C, hC, fun n => by rw [seriesCoeff_eq hp]; exact hCp n⟩

end Radius

/-! ## The big-O reading -/

section BigO

variable {E : Type*} [NormedAddCommGroup E]

/-- A geometric coefficient bound is a big-O statement against the geometric sequence, at a radius
`r > 0`. -/
theorem Asymptotics.isBigO_of_norm_le_div_pow {u : ℕ → E} {C r : ℝ} (hr : 0 < r)
    (hu : ∀ n, ‖u n‖ ≤ C / r ^ n) :
    u =O[atTop] fun n : ℕ => (r⁻¹) ^ n := by
  refine isBigO_of_le' (c := C) atTop fun n => ?_
  have h1 : ‖(r⁻¹ : ℝ) ^ n‖ = (r⁻¹) ^ n := by
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [h1]
  calc ‖u n‖ ≤ C / r ^ n := hu n
    _ = C * r⁻¹ ^ n := by rw [inv_pow, div_eq_mul_inv]

end BigO

/-! ## Negligibility of a geometric remainder -/

/-- A geometric sequence at radius `r'` is negligible against `n ^ α / r ^ n` for **every**
real `α`, whenever `0 < r < r'`. The exponent may be negative, which is the case an algebraic
singularity of exponent smaller than `1` produces. -/
theorem isLittleO_geom_rpow_mul_geom {r r' α : ℝ} (hr : 0 < r) (hlt : r < r') :
    (fun n : ℕ => (r'⁻¹) ^ n) =o[atTop] fun n : ℕ => (n : ℝ) ^ α * (r⁻¹) ^ n := by
  have hr' : 0 < r' := hr.trans hlt
  set k : ℕ := ⌈-α⌉₊ with hkdef
  have hkα : -α ≤ (k : ℝ) := Nat.le_ceil _
  have hq : |r / r'| < 1 := by
    rw [abs_of_pos (by positivity)]
    exact (div_lt_one hr').2 hlt
  have htend : Tendsto (fun n : ℕ => (n : ℝ) ^ k * (r / r') ^ n) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_abs_lt_one k hq
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have h1 : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ k * (r / r') ^ n < c :=
    htend.eventually (gt_mem_nhds hc)
  filter_upwards [h1, eventually_ge_atTop 1] with n hn hn1
  have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn1'
  have hnpow : (0 : ℝ) < (n : ℝ) ^ α := Real.rpow_pos_of_pos hn0 α
  have hkey : (r / r') ^ n ≤ c * (n : ℝ) ^ α := by
    rw [← div_le_iff₀ hnpow, div_eq_mul_inv, ← Real.rpow_neg hn0.le]
    calc (r / r') ^ n * (n : ℝ) ^ (-α)
        ≤ (r / r') ^ n * (n : ℝ) ^ ((k : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1' hkα)
            (by positivity)
      _ = (n : ℝ) ^ k * (r / r') ^ n := by rw [Real.rpow_natCast]; ring
      _ ≤ c := hn.le
  have hexp : (r'⁻¹ : ℝ) ^ n = (r⁻¹) ^ n * (r / r') ^ n := by
    rw [← mul_pow]
    congr 1
    field_simp
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity),
    abs_of_pos (by positivity), hexp]
  calc (r⁻¹ : ℝ) ^ n * (r / r') ^ n
      ≤ (r⁻¹ : ℝ) ^ n * (c * (n : ℝ) ^ α) := by gcongr
    _ = c * ((n : ℝ) ^ α * (r⁻¹) ^ n) := by ring

section Remainder

variable {E : Type*} [NormedAddCommGroup E]

/-- **The remainder estimate.** A sequence obeying Cauchy's bound at the larger radius `r'`
is negligible against the scale `n ^ α / r ^ n` at the smaller radius `r`. -/
theorem Asymptotics.isLittleO_of_norm_le_div_pow {u : ℕ → E} {C r r' α : ℝ} (hr : 0 < r) (hlt : r
    < r')
    (hu : ∀ n, ‖u n‖ ≤ C / r' ^ n) :
    u =o[atTop] fun n : ℕ => (n : ℝ) ^ α * (r⁻¹) ^ n :=
  (isBigO_of_norm_le_div_pow (hr.trans hlt) hu).trans_isLittleO
    (isLittleO_geom_rpow_mul_geom hr hlt)

end Remainder

/-! ## Absorption -/

section Absorption

variable {E : Type*} [NormedAddCommGroup E]

/-- **The absorption lemma.** A remainder negligible against the main term's order does not
change the asymptotic equivalence class. -/
theorem Asymptotics.isEquivalent_add_of_isLittleO {main rem : ℕ → E} {g : ℕ → ℝ}
    (hmain : main =Θ[atTop] g) (hrem : rem =o[atTop] g) :
    IsEquivalent atTop (fun n => main n + rem n) main :=
  IsEquivalent.add_isLittleO IsEquivalent.refl (hrem.trans_isTheta hmain.symm)

/-- **Absorption of an analytic remainder.** If the main term has the order of the scale
`n ^ α · r ^ (-n)`, and the remainder obeys Cauchy's bound at a strictly larger radius `r'`,
then the sum is asymptotically the main term. -/
theorem Asymptotics.isEquivalent_add_of_norm_le_div_pow {main rem : ℕ → E} {C r r' α : ℝ}
    (hr : 0 < r) (hlt : r < r')
    (hmain : main =Θ[atTop] fun n : ℕ => (n : ℝ) ^ α * (r⁻¹) ^ n)
    (hrem : ∀ n, ‖rem n‖ ≤ C / r' ^ n) :
    IsEquivalent atTop (fun n => main n + rem n) main :=
  isEquivalent_add_of_isLittleO hmain (isLittleO_of_norm_le_div_pow hr hlt hrem)

/-- The bridge from an asymptotic equivalence with a nonzero constant to the `Θ` hypothesis
the absorption lemma takes. -/
theorem Asymptotics.isTheta_of_isEquivalent_const_mul {main : ℕ → ℂ} {g : ℕ → ℝ} {c : ℂ} (hc : c ≠
    0)
    (h : IsEquivalent atTop main (fun n : ℕ => c * ((g n : ℝ) : ℂ))) :
    main =Θ[atTop] g :=
  h.isTheta.trans ((isTheta_const_mul_left hc).2 (Complex.isTheta_ofReal g atTop))

end Absorption
