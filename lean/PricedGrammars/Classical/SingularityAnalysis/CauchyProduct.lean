/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# The Cauchy product of two power series

The product of two functions analytic at a point is analytic there, and its power series is
the *Cauchy product* of the two factors' series: the `n`-th coefficient of `f * g` is the
convolution `∑_{k ≤ n} [z^k] f · [z^{n-k}] g`. This file supplies that operation on
`FormalMultilinearSeries`, proves it represents the product on the common ball, and reads the
result off a coefficient functional `seriesCoeff`. The product statements are for scalar-valued
functions `𝕜 → 𝕜` over a complete nontrivially normed field `𝕜`.

The analytic input is Mathlib's Cauchy product formula for absolutely convergent series,
written on `Finset.range (n + 1)` with `ℕ`-subtraction; this file adds the multiplication of
one-variable formal multilinear series and the statement that a product of analytic functions
has the convolved coefficients.

## Main definitions

* `cauchyConv a b` — the Cauchy convolution `n ↦ ∑_{k ≤ n} a k * b (n - k)` of two sequences
  in a (possibly noncommutative, non-unital, non-associative) semiring.
* `FormalMultilinearSeries.cauchyProduct p q` — the Cauchy product of two one-variable
  scalar power series.
* `seriesCoeff f x n` — the coefficient functional `[(z - x)^n] f`, the `n`-th power-series
  coefficient of `f` at the point `x`. It is well defined because a power series is
  determined by the function it represents (uniqueness of power series, from Mathlib);
  on a function with no power series at `x` it takes the junk value `0`, so statements about
  it carry an analyticity or power-series hypothesis and are read through `seriesCoeff_eq`.

## Main results

* `HasFPowerSeriesOnBall.mul` — if `p` and `q` represent `f` and `g` on the *same* ball of
  radius `r` about `x`, the Cauchy product represents `f * g` there (`𝕜` complete).
* `HasFPowerSeriesAt.mul`, `AnalyticAt.mul_series` — the germ form: power series for each
  factor at the same point suffice, the radii being intersected.
* `FormalMultilinearSeries.min_radius_le_radius_cauchyProduct` — the Cauchy product converges
  at least as far as both factors do.
* `seriesCoeff_mul` — `[(z-x)^n] (f · g)` is the convolution of the two coefficient
  sequences, for `f g : 𝕜 → 𝕜` analytic at `x`.
* `seriesCoeff_add`, `seriesCoeff_const_smul`, `seriesCoeff_const_mul` — linearity of the
  coefficient functional on functions analytic at `x`.
* `seriesCoeff_comp_mul` — the dilation rule `[z^n] f(w · z) = w ^ n • [z^n] f`, at centre `0`
  for `f` analytic at `0` and every `w`; it moves a statement normalised at radius `1` to
  another radius.

## Modeling decisions

* **The coefficient functional is total, and carries its centre.** Rather than bundle a
  power-series witness into the type, `seriesCoeff f x n` is defined by choice on the
  witness and is junk (`0`) off the functions with a power series at `x`. That keeps the
  coefficient of a concrete function a bare term, so it can be compared and rewritten without
  carrying a proof along; uniqueness of the power series of a function makes the choice
  immaterial (`seriesCoeff_eq`). The centre `x` is a parameter rather than fixed at `0`; the
  dilation rule is stated at centre `0` only.
* **Scalar-valued, over a complete normed field.** The Cauchy product is stated for
  `f g : 𝕜 → 𝕜` with `𝕜` a complete nontrivially normed field, so that multiplication of
  values is the field's own. The convolution `cauchyConv` itself is stated over an arbitrary
  (possibly non-unital, non-associative) semiring, its norm inequality over a normed ring.
* **The radius bound avoids evaluating at points.** `min_radius_le_radius_cauchyProduct`
  compares the *sequence* bounds `‖p.coeff n‖ * t ^ n` rather than summing the series at a
  point of norm `t`; a general normed field need not contain an element of every norm, so
  the pointwise route would restrict the statement to fields such as `ℝ` and `ℂ`.

## Scope

* The Cauchy product is defined only for one-variable *scalar* series
  (`FormalMultilinearSeries 𝕜 𝕜 𝕜`); products of vector-valued series, or of a scalar series
  with a vector-valued one, are not covered (a scope decision).
* `min_radius_le_radius_cauchyProduct` is a lower bound on the radius only; no equality is claimed.
* Every identity for `seriesCoeff` here assumes analyticity of the factors at the centre (except
  `seriesCoeff_congr`, which needs only equality of germs); nothing is claimed about the junk value
  of `seriesCoeff` under the product or linearity rules.

## References

The Cauchy product of power series and the coefficient functional `[z^n]` are the basic
apparatus of singularity analysis; see Flajolet and Sedgewick, *Analytic Combinatorics*,
Chapter IV.

## Tags

power series, Cauchy product, coefficient, analytic function
-/

@[expose] public section

open Filter Topology Asymptotics

/-! ## The Cauchy convolution of two sequences -/

section CauchyConv

variable {R : Type*}

section NonUnital

variable [NonUnitalNonAssocSemiring R]

/-- The **Cauchy convolution** of two sequences, `n ↦ ∑_{k ≤ n} a k * b (n - k)`. This is the
coefficient sequence of a product of power series. It is written on `Finset.range (n + 1)`
with `ℕ`-subtraction, matching mathlib's Cauchy product formula. -/
def cauchyConv (a b : ℕ → R) (n : ℕ) : R :=
  ∑ k ∈ Finset.range (n + 1), a k * b (n - k)

/-- The defining sum of `cauchyConv`, available for rewriting. -/
theorem cauchyConv_apply (a b : ℕ → R) (n : ℕ) :
    cauchyConv a b n = ∑ k ∈ Finset.range (n + 1), a k * b (n - k) := rfl

/-- The convolution written on the antidiagonal, without `ℕ`-subtraction. Note the spelling:
the bare name `Finset.antidiagonal` is the antidiagonal of a partially well-ordered set, a
different declaration. -/
theorem cauchyConv_eq_sum_antidiagonal (a b : ℕ → R) (n : ℕ) :
    cauchyConv a b n = ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, a kl.1 * b kl.2 := by
  rw [cauchyConv, ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun k l => a k * b l]

/-- The convolution at index `0` is the product of the two initial terms. -/
theorem cauchyConv_zero (a b : ℕ → R) : cauchyConv a b 0 = a 0 * b 0 := by
  simp [cauchyConv]

end NonUnital

/-- The Cauchy convolution is commutative when the ring is. -/
theorem cauchyConv_comm {R : Type*} [NonUnitalCommSemiring R] (a b : ℕ → R) (n : ℕ) :
    cauchyConv a b n = cauchyConv b a n := by
  rw [cauchyConv_eq_sum_antidiagonal, cauchyConv_eq_sum_antidiagonal,
    ← Finset.Nat.sum_antidiagonal_swap]
  exact Finset.sum_congr rfl fun kl _ => mul_comm _ _

/-- The triangle inequality for the convolution: its norm is at most the convolution of the
norms. -/
theorem norm_cauchyConv_le {R : Type*} [NormedRing R] (a b : ℕ → R) (n : ℕ) :
    ‖cauchyConv a b n‖ ≤ ∑ k ∈ Finset.range (n + 1), ‖a k‖ * ‖b (n - k)‖ :=
  (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_mul_le _ _)

end CauchyConv

/-! ## The coefficient functional -/

section SeriesCoeff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E]

open scoped Classical in
/-- The **coefficient functional** `[(z - x)^n] f`: the `n`-th coefficient of the power series
of `f` at `x`, and `0` when `f` has no power series there. -/
noncomputable def seriesCoeff (f : 𝕜 → E) (x : 𝕜) (n : ℕ) : E :=
  if h : ∃ p : FormalMultilinearSeries 𝕜 𝕜 E, HasFPowerSeriesAt f p x then h.choose.coeff n
  else 0

/-- The coefficient functional is read off any power-series witness for `f` at `x`. Statements
about `seriesCoeff` under an analyticity hypothesis are read through this lemma. -/
theorem seriesCoeff_eq {f : 𝕜 → E} {p : FormalMultilinearSeries 𝕜 𝕜 E} {x : 𝕜}
    (hp : HasFPowerSeriesAt f p x) (n : ℕ) : seriesCoeff f x n = p.coeff n := by
  have hex : ∃ p : FormalMultilinearSeries 𝕜 𝕜 E, HasFPowerSeriesAt f p x := ⟨p, hp⟩
  rw [seriesCoeff, dif_pos hex]
  rw [hex.choose_spec.eq_formalMultilinearSeries hp]

/-- The coefficient functional depends only on the germ of `f` at `x`. -/
theorem seriesCoeff_congr {f g : 𝕜 → E} {x : 𝕜} (h : ∀ᶠ z in 𝓝 x, f z = g z) (n : ℕ) :
    seriesCoeff f x n = seriesCoeff g x n := by
  by_cases hex : ∃ p : FormalMultilinearSeries 𝕜 𝕜 E, HasFPowerSeriesAt f p x
  · obtain ⟨p, hp⟩ := hex
    rw [seriesCoeff_eq hp, seriesCoeff_eq (hp.congr h)]
  · have hex' : ¬ ∃ p : FormalMultilinearSeries 𝕜 𝕜 E, HasFPowerSeriesAt g p x := by
      rintro ⟨p, hp⟩
      exact hex ⟨p, hp.congr (h.mono fun z hz => hz.symm)⟩
    rw [seriesCoeff, seriesCoeff, dif_neg hex, dif_neg hex']

/-- The coefficient functional is additive on functions analytic at `x`. -/
theorem seriesCoeff_add {f g : 𝕜 → E} {x : 𝕜} (hf : AnalyticAt 𝕜 f x) (hg : AnalyticAt 𝕜 g x)
    (n : ℕ) : seriesCoeff (fun z => f z + g z) x n = seriesCoeff f x n + seriesCoeff g x n := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  have h : HasFPowerSeriesAt (fun z => f z + g z) (p + q) x := hp.add hq
  rw [seriesCoeff_eq h n, seriesCoeff_eq hp n, seriesCoeff_eq hq n]
  rfl

/-- The coefficient functional commutes with a scalar multiple of an `f` analytic at `x`. -/
theorem seriesCoeff_const_smul {f : 𝕜 → E} {x : 𝕜} (hf : AnalyticAt 𝕜 f x) (c : 𝕜) (n : ℕ) :
    seriesCoeff (fun z => c • f z) x n = c • seriesCoeff f x n := by
  obtain ⟨p, hp⟩ := hf
  have h : HasFPowerSeriesAt (fun z => c • f z) (c • p) x := hp.const_smul (c := c)
  rw [seriesCoeff_eq h n, seriesCoeff_eq hp n]
  rfl

/-- The scalar-multiple rule in multiplicative form, for a scalar-valued function analytic at `x`.
-/
theorem seriesCoeff_const_mul {f : 𝕜 → 𝕜} {x : 𝕜} (hf : AnalyticAt 𝕜 f x) (c : 𝕜) (n : ℕ) :
    seriesCoeff (fun z => c * f z) x n = c * seriesCoeff f x n := by
  simpa only [smul_eq_mul] using seriesCoeff_const_smul hf c n

/-- The power series of a function precomposed with the dilation `z ↦ w * z`, at the origin,
obtained by composing with the continuous linear map `w • id`. -/
theorem HasFPowerSeriesAt.comp_mul {f : 𝕜 → E} {p : FormalMultilinearSeries 𝕜 𝕜 E}
    (hp : HasFPowerSeriesAt f p 0) (w : 𝕜) :
    HasFPowerSeriesAt (fun z => f (w * z))
      (p.compContinuousLinearMap (w • ContinuousLinearMap.id 𝕜 𝕜)) 0 := by
  set u : 𝕜 →L[𝕜] 𝕜 := w • ContinuousLinearMap.id 𝕜 𝕜 with hu
  have hp' : HasFPowerSeriesAt f p (u 0) := by simpa [hu] using hp
  have h := hp'.compContinuousLinearMap (u := u)
  have hfun : (f ∘ u) = fun z => f (w * z) := by funext z; simp [hu, smul_eq_mul]
  rwa [hfun] at h

/-- A dilation preserves analyticity at the origin. -/
theorem AnalyticAt.comp_mul {f : 𝕜 → E} (hf : AnalyticAt 𝕜 f 0) (w : 𝕜) :
    AnalyticAt 𝕜 (fun z => f (w * z)) 0 :=
  ⟨_, (hf.choose_spec).comp_mul w⟩

/-- **The dilation rule for the coefficient functional**: `[z^n] f(w · z) = w ^ n • [z^n] f`, for
`f` analytic at `0`. It holds for every `w`, including `w = 0`, where both sides are the constant
function's coefficient sequence. -/
theorem seriesCoeff_comp_mul {f : 𝕜 → E} (hf : AnalyticAt 𝕜 f 0) (w : 𝕜) (n : ℕ) :
    seriesCoeff (fun z => f (w * z)) 0 n = w ^ n • seriesCoeff f 0 n := by
  obtain ⟨p, hp⟩ := hf
  set u : 𝕜 →L[𝕜] 𝕜 := w • ContinuousLinearMap.id 𝕜 𝕜 with hu
  have hcoeff : (p.compContinuousLinearMap u).coeff n = w ^ n • p.coeff n := by
    calc (p.compContinuousLinearMap u).coeff n
        = p n (⇑u ∘ fun _ : Fin n => (1 : 𝕜)) :=
          FormalMultilinearSeries.compContinuousLinearMap_apply _ _ _ _
      _ = p n (fun _ : Fin n => w) := by
          congr 1
          funext i
          simp [hu, smul_eq_mul]
      _ = w ^ n • p.coeff n := FormalMultilinearSeries.apply_eq_pow_smul_coeff
  rw [seriesCoeff_eq (hp.comp_mul w) n, seriesCoeff_eq hp n, hcoeff]

/-- The dilation rule in multiplicative form, for a scalar-valued function. -/
theorem seriesCoeff_comp_mul' {f : 𝕜 → 𝕜} (hf : AnalyticAt 𝕜 f 0) (w : 𝕜) (n : ℕ) :
    seriesCoeff (fun z => f (w * z)) 0 n = w ^ n * seriesCoeff f 0 n := by
  simpa only [smul_eq_mul] using seriesCoeff_comp_mul hf w n

end SeriesCoeff

/-! ## The Cauchy product of two formal multilinear series -/

namespace FormalMultilinearSeries

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- The **Cauchy product** of two one-variable scalar power series: the series whose
coefficients are the Cauchy convolution of the two coefficient sequences. -/
noncomputable def cauchyProduct (p q : FormalMultilinearSeries 𝕜 𝕜 𝕜) :
    FormalMultilinearSeries 𝕜 𝕜 𝕜 :=
  .ofScalars 𝕜 (cauchyConv p.coeff q.coeff)

/-- The coefficients of a Cauchy product are the convolution of the factors' coefficients. -/
@[simp]
theorem coeff_cauchyProduct (p q : FormalMultilinearSeries 𝕜 𝕜 𝕜) (n : ℕ) :
    (p.cauchyProduct q).coeff n = cauchyConv p.coeff q.coeff n := by
  rw [cauchyProduct, FormalMultilinearSeries.coeff_ofScalars]

/-- The norm of the `n`-th term of a Cauchy product is the norm of its `n`-th coefficient. -/
theorem norm_cauchyProduct_apply (p q : FormalMultilinearSeries 𝕜 𝕜 𝕜) (n : ℕ) :
    ‖(p.cauchyProduct q) n‖ = ‖cauchyConv p.coeff q.coeff n‖ := by
  rw [cauchyProduct, FormalMultilinearSeries.ofScalars_norm]

/-- Absolute summability of a one-variable series' coefficients against a geometric weight
strictly inside the radius of convergence. -/
theorem summable_norm_coeff_mul_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (p : FormalMultilinearSeries 𝕜 𝕜 E) {t : NNReal} (ht : (t : ENNReal) < p.radius) :
    Summable fun n : ℕ => ‖p.coeff n‖ * (t : ℝ) ^ n :=
  (p.summable_norm_mul_pow ht).congr fun n => by
    rw [FormalMultilinearSeries.norm_apply_eq_norm_coef]

/-- **The Cauchy product converges at least as far as both factors do.** -/
theorem min_radius_le_radius_cauchyProduct (p q : FormalMultilinearSeries 𝕜 𝕜 𝕜) :
    min p.radius q.radius ≤ (p.cauchyProduct q).radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun t ht => ?_
  have hp : Summable fun n : ℕ => ‖p.coeff n‖ * (t : ℝ) ^ n :=
    p.summable_norm_coeff_mul_pow (ht.trans_le (min_le_left _ _))
  have hq : Summable fun n : ℕ => ‖q.coeff n‖ * (t : ℝ) ^ n :=
    q.summable_norm_coeff_mul_pow (ht.trans_le (min_le_right _ _))
  set u : ℕ → ℝ := fun n => ‖p.coeff n‖ * (t : ℝ) ^ n with hudef
  set v : ℕ → ℝ := fun n => ‖q.coeff n‖ * (t : ℝ) ^ n with hvdef
  have hu0 : ∀ n, 0 ≤ u n := fun n => by positivity
  have hv0 : ∀ n, 0 ≤ v n := fun n => by positivity
  have hun : Summable fun n => ‖u n‖ := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hu0 _)] using hp
  have hvn : Summable fun n => ‖v n‖ := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hv0 _)] using hq
  have hdom : Summable fun n : ℕ => ‖∑ k ∈ Finset.range (n + 1), u k * v (n - k)‖ :=
    summable_norm_sum_mul_range_of_summable_norm hun hvn
  refine FormalMultilinearSeries.le_radius_of_summable_norm _ ?_
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hdom
  rw [norm_cauchyProduct_apply]
  have hbound : ‖cauchyConv p.coeff q.coeff n‖ * (t : ℝ) ^ n
      ≤ ∑ k ∈ Finset.range (n + 1), u k * v (n - k) := by
    have h1 := norm_cauchyConv_le p.coeff q.coeff n
    calc ‖cauchyConv p.coeff q.coeff n‖ * (t : ℝ) ^ n
        ≤ (∑ k ∈ Finset.range (n + 1), ‖p.coeff k‖ * ‖q.coeff (n - k)‖) * (t : ℝ) ^ n := by
          gcongr
      _ = ∑ k ∈ Finset.range (n + 1), ‖p.coeff k‖ * ‖q.coeff (n - k)‖ * (t : ℝ) ^ n := by
          rw [Finset.sum_mul]
      _ = ∑ k ∈ Finset.range (n + 1), u k * v (n - k) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hsplit : (t : ℝ) ^ k * (t : ℝ) ^ (n - k) = (t : ℝ) ^ n := by
            rw [← pow_add]; congr 1; omega
          rw [hudef, hvdef]
          simp only
          rw [← hsplit]
          ring
  refine le_trans hbound ?_
  exact Real.le_norm_self _

end FormalMultilinearSeries

/-! ## The Cauchy product represents the product -/

section Mul

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- The coefficient series of `f` sums to `f` strictly inside the ball. -/
theorem HasFPowerSeriesOnBall.hasSum_coeff_mul_pow {f : 𝕜 → 𝕜}
    {p : FormalMultilinearSeries 𝕜 𝕜 𝕜} {x : 𝕜} {r : ENNReal}
    (hf : HasFPowerSeriesOnBall f p x r) {y : 𝕜} (hy : (‖y‖₊ : ENNReal) < r) :
    HasSum (fun n => p.coeff n * y ^ n) (f (x + y)) := by
  have hmem : y ∈ Metric.eball (0 : 𝕜) r := by
    rw [mem_eball_zero_iff]
    simpa [enorm_eq_nnnorm] using hy
  have h := hf.hasSum hmem
  have hfun : (fun n => (p n) fun _ => y) = fun n => p.coeff n * y ^ n := by
    funext n
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, mul_comm]
  rwa [hfun] at h

variable [CompleteSpace 𝕜]

/-- **The Cauchy product of two power series on a common ball.** If `f` and `g` are
represented by `p` and `q` on the ball of radius `r` about `x`, then `f * g` is represented
there by the Cauchy product `p.cauchyProduct q`. -/
theorem HasFPowerSeriesOnBall.mul {f g : 𝕜 → 𝕜} {p q : FormalMultilinearSeries 𝕜 𝕜 𝕜}
    {x : 𝕜} {r : ENNReal} (hf : HasFPowerSeriesOnBall f p x r)
    (hg : HasFPowerSeriesOnBall g q x r) :
    HasFPowerSeriesOnBall (fun z => f z * g z) (p.cauchyProduct q) x r := by
  refine ⟨le_trans (le_min hf.r_le hg.r_le) (p.min_radius_le_radius_cauchyProduct q),
    hf.r_pos, fun {y} hy => ?_⟩
  rw [mem_eball_zero_iff] at hy
  have hy' : (‖y‖₊ : ENNReal) < r := by simpa [enorm_eq_nnnorm] using hy
  have hA : Summable fun n => ‖p.coeff n * y ^ n‖ := by
    refine ((p.summable_norm_coeff_mul_pow (t := ‖y‖₊) (hy'.trans_le hf.r_le)).congr
      fun n => ?_)
    rw [norm_mul, norm_pow, coe_nnnorm]
  have hB : Summable fun n => ‖q.coeff n * y ^ n‖ := by
    refine ((q.summable_norm_coeff_mul_pow (t := ‖y‖₊) (hy'.trans_le hg.r_le)).congr
      fun n => ?_)
    rw [norm_mul, norm_pow, coe_nnnorm]
  have hsf : HasSum (fun n => p.coeff n * y ^ n) (f (x + y)) := hf.hasSum_coeff_mul_pow hy'
  have hsg : HasSum (fun n => q.coeff n * y ^ n) (g (x + y)) := hg.hasSum_coeff_mul_pow hy'
  have hrw : ∀ n : ℕ,
      (∑ k ∈ Finset.range (n + 1), (p.coeff k * y ^ k) * (q.coeff (n - k) * y ^ (n - k)))
        = ((p.cauchyProduct q) n) fun _ => y := by
    intro n
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff,
      FormalMultilinearSeries.coeff_cauchyProduct, smul_eq_mul, cauchyConv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hysplit : y ^ k * y ^ (n - k) = y ^ n := by
      rw [← pow_add]; congr 1; omega
    calc (p.coeff k * y ^ k) * (q.coeff (n - k) * y ^ (n - k))
        = (p.coeff k * q.coeff (n - k)) * (y ^ k * y ^ (n - k)) := by ring
      _ = y ^ n * (p.coeff k * q.coeff (n - k)) := by rw [hysplit]; ring
  have hprod := hasSum_sum_range_mul_of_summable_norm hA hB
  rw [hsf.tsum_eq, hsg.tsum_eq, funext hrw] at hprod
  exact hprod

/-- **The Cauchy product as a germ statement.** The two radii are intersected here, so a
caller supplies nothing but a power series for each factor at the same point. -/
theorem HasFPowerSeriesAt.mul {f g : 𝕜 → 𝕜} {p q : FormalMultilinearSeries 𝕜 𝕜 𝕜} {x : 𝕜}
    (hf : HasFPowerSeriesAt f p x) (hg : HasFPowerSeriesAt g q x) :
    HasFPowerSeriesAt (fun z => f z * g z) (p.cauchyProduct q) x := by
  obtain ⟨r₁, h₁⟩ := hf
  obtain ⟨r₂, h₂⟩ := hg
  have hpos : 0 < min r₁ r₂ := lt_min h₁.r_pos h₂.r_pos
  exact ⟨min r₁ r₂, (h₁.mono hpos (min_le_left _ _)).mul (h₂.mono hpos (min_le_right _ _))⟩

/-- **The coefficients of a product are the convolution of the coefficients.** The caller
supplies bare analyticity at `x`; the common radius is found here. -/
theorem seriesCoeff_mul {f g : 𝕜 → 𝕜} {x : 𝕜} (hf : AnalyticAt 𝕜 f x) (hg : AnalyticAt 𝕜 g x)
    (n : ℕ) :
    seriesCoeff (fun z => f z * g z) x n
      = cauchyConv (seriesCoeff f x) (seriesCoeff g x) n := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  rw [seriesCoeff_eq (hp.mul hq) n, FormalMultilinearSeries.coeff_cauchyProduct, cauchyConv,
    cauchyConv]
  exact Finset.sum_congr rfl fun k _ => by rw [seriesCoeff_eq hp, seriesCoeff_eq hq]

/-- A product of functions analytic at a point is analytic there, with the Cauchy product as
its series. -/
theorem AnalyticAt.mul_series {f g : 𝕜 → 𝕜} {x : 𝕜} (hf : AnalyticAt 𝕜 f x)
    (hg : AnalyticAt 𝕜 g x) :
    ∃ p q : FormalMultilinearSeries 𝕜 𝕜 𝕜,
      HasFPowerSeriesAt f p x ∧ HasFPowerSeriesAt g q x ∧
        HasFPowerSeriesAt (fun z => f z * g z) (p.cauchyProduct q) x := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p, q, hp, hq, hp.mul hq⟩

end Mul
