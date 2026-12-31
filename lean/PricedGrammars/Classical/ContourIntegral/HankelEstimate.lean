/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.ContourIntegral.Affine
public import PricedGrammars.Classical.ContourIntegral.Hankel
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.ContourIntegral.Cauchy

/-!
# Estimates on the Hankel contour, the fixed-angle Hankel representation, and the radial limit

`Hankel` shows that the Hankel contour integrates a function holomorphic on the slit disc
to zero. This file adds four things: **length·sup bounds for each of the four pieces**; the
**representation** of the circle `|z| = r < 1` in terms of the outer arc, the two radial pieces
and the small circle about the singularity; the Hankel contour at a general centre and
direction; and the **radial limit**: as the gap angle `δ` tends to `0⁺`, the two radial pieces
converge to ordinary integrals, along `[1 + ε, R]`, of the boundary values of `f` on the two
edges of the slit.

## Main definitions

* `Complex.hankelPathFrom c u R ε δ δ'`, `Complex.slitDiscFrom c u R₂` — the Hankel contour
  and the slit disc transported by `z ↦ u z + c`.
* `Complex.upperHalf`, `Complex.lowerHalf` — the open upper and lower half-planes, within which
  the boundary values `f⁺` and `f⁻` are taken.

## Main results

* `Complex.c1Length_arc` — an arc of radius `R` between angles `θ₀` and `θ₁` has length
  `|θ₁ − θ₀| · |R|`.
* `Complex.norm_contourIntegral_arc_le`, `Complex.norm_contourIntegral_segment_le` — the `ML`-bound
  on an arc and on a segment, with `M` a bound on `‖f‖` over the image of the path; and three
  specialisations, for nonnegative radii: `Complex.norm_contourIntegral_smallCircle_le` (`M · 2πε`,
  for `0 ≤ δ' ≤ π`), `Complex.norm_contourIntegral_outerArc_le` (`M · 2πR`, for `0 ≤ δ ≤ π`) and
  `Complex.norm_contourIntegral_radial_le` (`M · 2R`, for `1 + ε ≤ R`).
* `Complex.contourIntegral_realSegment` — a segment along the real axis is the interval
  integral `∫_a^b f(x) dx`.
* `Complex.hankel_representation` — for `f` holomorphic on the slit disc, `0 < r < 1` and the
  parameter hypotheses of `Complex.contourIntegral_hankelPath_eq_zero`, the circle of radius `r`
  equals the outer arc plus the two radial pieces minus the small circle. Under these
  hypotheses both sides are `0` (`Complex.contourIntegral_circle_eq_zero_of_lt_one`); the
  substantive identity is `Complex.contourIntegral_hankelPath_pieces_eq_of_eq_zero`, which
  needs only continuity of `f` and the vanishing of the Hankel integral.
* `Complex.contourIntegral_hankelPathFrom_eq_zero` — the Hankel deformation for `f` holomorphic on
  `Complex.slitDiscFrom c u R₂`, under the same parameter hypotheses, by affine transport.
* `Complex.tendsto_contourIntegral_segment` — on a convex set `S` where `f` is continuous,
  bounded by `M` and has a boundary value `fp x` at every real `x`, the integral along a
  segment whose endpoints stay in `S` and tend to real points `a`, `b` tends to `∫_a^b fp`.
* `Complex.tendsto_radial_upper`, `Complex.tendsto_radial_lower`,
  `Complex.tendsto_radial_jump` — with the same gap angle `δ` on the outer arc and on the small
  circle, as `δ → 0⁺` the two radial pieces tend to `∫_{1+ε}^R f⁺ − ∫_{1+ε}^R f⁻`, provided
  `f` is continuous and bounded by `M` on the open upper and on the open lower half-plane and
  has a boundary value from each side at every real point (`0 < ε`, `0 < R`).

## Modeling decisions

* The boundary values `f⁺`, `f⁻` are functions `ℝ → E` supplied as hypotheses: `f⁺ x` is the
  limit of `f` at `x` within `Complex.upperHalf`, `f⁻ x` the limit within `Complex.lowerHalf`.
  They are not constructed from `f` in this file.
* The radial limit is taken along the filter `𝓝[>] 0`, on the diagonal `δ' = δ` of the two
  gap angles of `Complex.hankelPath`.
* The bounds take `M` as a bound on `‖f‖` over the range of the piece, and lengths are
  `Path.c1Length`. `Complex.contourIntegral_realSegment` is the parametrisation in the radius
  variable: a segment of the real axis gives the interval integral. It is not applied here to
  the radial pieces of `Complex.hankelPath`, which this file does not evaluate at `δ = 0`.
* `Complex.hankelPathFrom c u` is the image of `Complex.hankelPath` under `z ↦ u z + c`, and
  `Complex.slitDiscFrom c u R₂` the image of the slit disc; no hypothesis on `u` is needed for
  the transported vanishing.

## Scope

* The limit of the two **arcs** as `δ → 0⁺` is not in this file (it is in `HankelLimit`);
  the limit statements here concern only the radial pieces.
* The radial limits assume `f` continuous and bounded on the whole open upper and lower
  half-planes, with a boundary value at every real point. This is a stronger hypothesis than
  holomorphy on the slit disc; a function unbounded near the singularity, or not defined off
  the disc, is not covered as stated. This is a scope decision of the statements.
* `Complex.tendsto_radial_jump` gives the limit as a difference of two interval integrals;
  merging it into `∫_{1+ε}^R (f⁺ − f⁻)` needs integrability of both boundary values, which is
  not proved here.
* `Complex.hankel_representation` assumes `f` holomorphic on the whole slit disc, so its left
  side is `0`; the case of a pole at the origin (a coefficient integral) is not stated here.
* The `ML`-bounds are upper bounds only. `Counterexample.smallCircle_bound_sharp` in
  `ContourIntegralWitness`
  shows the small-circle bound attained for `(z − 1)⁻¹`.

## References

* P. Flajolet and A. Odlyzko, *Singularity analysis of generating functions* (1990), §3.
* P. Flajolet and R. Sedgewick, *Analytic Combinatorics* (2009), Chapter VI.2.

## Tags

Hankel contour, ML-bound, boundary value, jump, singularity analysis

-/

@[expose] public section

open Set MeasureTheory Metric intervalIntegral
open scoped Topology

noncomputable section

namespace Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable {f : ℂ → E}

/-! ### The length of an arc -/

omit [CompleteSpace E] in
/-- The length of the arc of radius `R` from angle `θ₀` to angle `θ₁` is `|θ₁ − θ₀| · |R|`. -/
theorem c1Length_arc (c : ℂ) (R θ₀ θ₁ : ℝ) :
    (Path.arc c R θ₀ θ₁).c1Length = |θ₁ - θ₀| * |R| := by
  rw [Path.c1Length_def]
  rw [intervalIntegral.integral_congr (g := fun _ : ℝ ↦ |θ₁ - θ₀| * |R|) ?_]
  · simp
  · intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    change ‖(Path.arc c R θ₀ θ₁).velocity t‖ = |θ₁ - θ₀| * |R|
    rw [Path.velocity_arc c R θ₀ θ₁ ht, norm_smul, norm_mul, norm_circleMap_zero]
    simp [Real.norm_eq_abs]

/-! ### The piece bounds -/

omit [CompleteSpace E] in
/-- The `ML`-bound for a `C¹` path, with the sup hypothesis stated over the image of the path. -/
theorem norm_contourIntegral_le_of_range {a b : ℂ} {γ : Path a b} {M : ℝ} (hγ : γ.IsC1)
    (hf : ∀ z ∈ range γ, ‖f z‖ ≤ M) : ‖contourIntegral γ f‖ ≤ M * γ.c1Length := by
  refine norm_contourIntegral_le hγ fun t ht ↦ hf _ ?_
  exact ⟨⟨t, ht⟩, (Path.extend_apply γ ht).symm⟩

omit [CompleteSpace E] in
/-- **The bound on an arc**: `‖∫_arc f‖ ≤ M · |θ₁ − θ₀| · |R|`, where `M` bounds `‖f‖` on the arc.
-/
theorem norm_contourIntegral_arc_le {c : ℂ} {R θ₀ θ₁ M : ℝ}
    (hf : ∀ z ∈ range (Path.arc c R θ₀ θ₁), ‖f z‖ ≤ M) :
    ‖contourIntegral (Path.arc c R θ₀ θ₁) f‖ ≤ M * (|θ₁ - θ₀| * |R|) := by
  have h := norm_contourIntegral_le_of_range (Path.isC1_arc c R θ₀ θ₁) hf
  rwa [c1Length_arc] at h

omit [CompleteSpace E] in
/-- **The bound on a segment**: `‖∫_{[a,b]} f‖ ≤ M · ‖b − a‖`, where `M` bounds `‖f‖` on the
segment. -/
theorem norm_contourIntegral_segment_le {a b : ℂ} {M : ℝ}
    (hf : ∀ z ∈ range (Path.segment a b), ‖f z‖ ≤ M) :
    ‖contourIntegral (Path.segment a b) f‖ ≤ M * ‖b - a‖ := by
  have h := norm_contourIntegral_le_of_range (Path.isC1_segment a b) hf
  rwa [Path.c1Length_segment] at h

omit [CompleteSpace E] in
/-- **The small circle**: the arc of radius `ε ≥ 0` about the singularity from angle `δ'` to
`2π − δ'`, with `0 ≤ δ' ≤ π`, is bounded by `2πε · M`, where `M ≥ 0` bounds `‖f‖` on it. -/
theorem norm_contourIntegral_smallCircle_le {ε δ' M : ℝ} (hε : 0 ≤ ε) (hδ' : 0 ≤ δ')
    (hδ'π : δ' ≤ Real.pi) (hM : 0 ≤ M)
    (hf : ∀ z ∈ range (Path.arc 1 ε δ' (2 * Real.pi - δ')), ‖f z‖ ≤ M) :
    ‖contourIntegral (Path.arc 1 ε δ' (2 * Real.pi - δ')) f‖ ≤ M * (2 * Real.pi * ε) := by
  refine (norm_contourIntegral_arc_le hf).trans ?_
  have habs : |2 * Real.pi - δ' - δ'| ≤ 2 * Real.pi := by
    rw [abs_le]
    constructor <;> [linarith [Real.pi_pos]; linarith]
  have : |2 * Real.pi - δ' - δ'| * |ε| ≤ 2 * Real.pi * ε := by
    rw [abs_of_nonneg hε]
    nlinarith [abs_nonneg (2 * Real.pi - δ' - δ')]
  nlinarith

omit [CompleteSpace E] in
/-- **The outer arc**: the arc of radius `R ≥ 0` about the origin from angle `δ` to `2π − δ`, with
`0 ≤ δ ≤ π`, is bounded by `2πR · M`, where `M ≥ 0` bounds `‖f‖` on it. -/
theorem norm_contourIntegral_outerArc_le {R δ M : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (hδπ : δ ≤ Real.pi) (hM : 0 ≤ M)
    (hf : ∀ z ∈ range (Path.arc 0 R δ (2 * Real.pi - δ)), ‖f z‖ ≤ M) :
    ‖contourIntegral (Path.arc 0 R δ (2 * Real.pi - δ)) f‖ ≤ M * (2 * Real.pi * R) := by
  refine (norm_contourIntegral_arc_le hf).trans ?_
  have habs : |2 * Real.pi - δ - δ| ≤ 2 * Real.pi := by
    rw [abs_le]
    constructor <;> [linarith [Real.pi_pos]; linarith]
  have : |2 * Real.pi - δ - δ| * |R| ≤ 2 * Real.pi * R := by
    rw [abs_of_nonneg hR]
    nlinarith [abs_nonneg (2 * Real.pi - δ - δ)]
  nlinarith

omit [CompleteSpace E] in
/-- **A radial segment**: it joins the outer circle to the small circle, so its length is at most
`2R`, and the bound is `2R · M`, where `M ≥ 0` bounds `‖f‖` on the segment. Here `0 ≤ ε` and
`1 + ε ≤ R`. -/
theorem norm_contourIntegral_radial_le {R ε δ δ' M : ℝ} (hR : 0 ≤ R) (hε : 0 ≤ ε)
    (hε1 : 1 + ε ≤ R) (hM : 0 ≤ M)
    (hf : ∀ z ∈ range (Path.segment (circleMap 0 R δ) (circleMap 1 ε δ')), ‖f z‖ ≤ M) :
    ‖contourIntegral (Path.segment (circleMap 0 R δ) (circleMap 1 ε δ')) f‖
      ≤ M * (2 * R) := by
  refine (norm_contourIntegral_segment_le hf).trans ?_
  have h1 : ‖circleMap 0 R δ‖ = |R| := by simp
  have h2 : ‖circleMap 1 ε δ'‖ ≤ 1 + ε := by
    have hc : (1 : ℂ) + circleMap 0 ε δ' = circleMap 1 ε δ' := by simp [circleMap]
    have h3 := norm_add_le (1 : ℂ) (circleMap 0 ε δ')
    rw [hc, norm_one, norm_circleMap_zero, abs_of_nonneg hε] at h3
    exact h3
  have hle : ‖circleMap 1 ε δ' - circleMap 0 R δ‖ ≤ 2 * R := by
    refine (norm_sub_le _ _).trans ?_
    rw [h1, abs_of_nonneg hR]
    linarith
  nlinarith

/-! ### A segment along the real axis -/

/-- A circle point at angle `0` is real. -/
theorem circleMap_angle_zero (c : ℂ) (ρ : ℝ) : circleMap c ρ 0 = c + (ρ : ℂ) := by
  simp [circleMap]

omit [CompleteSpace E] in
/-- **A segment along the real axis is an ordinary interval integral.** This is the
parametrisation "in the radius variable": the contour integral along the segment from `a` to
`b` is `∫_a^b f(x) dx`. -/
theorem contourIntegral_realSegment (a b : ℝ) (f : ℂ → E) :
    contourIntegral (Path.segment (a : ℂ) (b : ℂ)) f = ∫ x in a..b, f (x : ℂ) := by
  set g : ℝ → E := fun x ↦ f (x : ℂ) with hgdef
  rw [contourIntegral_segment]
  have hkey : ∀ t ∈ uIcc (0 : ℝ) 1,
      ((b : ℂ) - (a : ℂ)) • f (AffineMap.lineMap (a : ℂ) (b : ℂ) t)
        = (b - a) • g ((b - a) * t + a) := by
    intro t _
    have hlm : AffineMap.lineMap (a : ℂ) (b : ℂ) t = (((b - a) * t + a : ℝ) : ℂ) := by
      rw [AffineMap.lineMap_apply_module]
      simp only [Complex.real_smul]
      push_cast
      ring
    rw [hlm, hgdef]
    have hsc : ((b : ℂ) - (a : ℂ)) = (((b - a : ℝ)) : ℂ) := by push_cast; ring
    rw [hsc, Complex.coe_smul]
  rw [intervalIntegral.integral_congr hkey, intervalIntegral.integral_smul,
    intervalIntegral.smul_integral_comp_mul_add]
  norm_num

/-! ### The Hankel representation at fixed angles -/

/-- A small circle about the origin lies inside the slit disc, so a function holomorphic there
integrates to zero around it. Here the circle has radius `0 < r < 1` and the slit disc radius
`R₂ > 1`. -/
theorem contourIntegral_circle_eq_zero_of_lt_one {R₂ r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (h1R₂ : 1 < R₂) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) R₂ \ slitRay)) :
    contourIntegral (Path.circle (0 : ℂ) r) f = 0 := by
  refine contourIntegral_eq_zero_of_starConvex (starConvex_slitDisc R₂) (isOpen_slitDisc R₂) hf
    (Path.isPwC1_circle 0 r) fun t ↦ ?_
  have hn : ‖Path.circle (0 : ℂ) r t‖ = r := by
    rw [Path.circle_apply, norm_circleMap_zero, abs_of_pos hr]
  constructor
  · rw [mem_ball, dist_eq_norm, sub_zero, hn]
    linarith
  · rintro ⟨-, hre⟩
    have := Complex.re_le_norm (Path.circle (0 : ℂ) r t)
    rw [hn] at this
    linarith

omit [CompleteSpace E] in
/-- **The four-term Hankel identity.** The outer arc and the two radial pieces add up to the small
circle about the singularity. Here `f` is continuous on the slit disc and integrates to zero around
the Hankel contour, `0 < ε`, `1 + ε < R < R₂` and `δ, δ' ∈ (0, π)`. -/
theorem contourIntegral_hankelPath_pieces_eq_of_eq_zero {R₂ R ε δ δ' : ℝ} (hR : 0 < R)
    (hRR₂ : R < R₂) (hε : 0 < ε)
    (hε1 : 1 + ε < R) (hδ : 0 < δ) (hδπ : δ < Real.pi) (hδ' : 0 < δ') (hδ'π : δ' < Real.pi)
    (hfc : ContinuousOn f (ball (0 : ℂ) R₂ \ slitRay))
    (hzero : contourIntegral (hankelPath R ε δ δ') f = 0) :
    contourIntegral (Path.arc 0 R δ (2 * Real.pi - δ)) f
        + contourIntegral (Path.segment (circleMap 0 R (2 * Real.pi - δ))
            (circleMap 1 ε (2 * Real.pi - δ'))) f
        + contourIntegral (Path.segment (circleMap 1 ε δ') (circleMap 0 R δ)) f
      = contourIntegral (Path.arc 1 ε δ' (2 * Real.pi - δ')) f := by
  have h := contourIntegral_hankelPath (R₂ := R₂) hR hRR₂ hε hε1 hδ hδπ hδ' hδ'π hfc
  rw [hzero] at h
  linear_combination (norm := abel) -h

/-- **The Hankel representation.** For `f` holomorphic on the slit disc and `0 < r < 1`, the circle
of radius `r` — which is where a coefficient integral starts — is the outer arc plus the two radial
pieces minus the small circle about the singularity. Here `0 < ε`, `1 + ε < R < R₂` and
`δ, δ' ∈ (0, π)`.


Both sides vanish when `f` is holomorphic on the whole slit disc, as it is here; the four-term
identity is `Complex.contourIntegral_hankelPath_pieces_eq_of_eq_zero`. A pole at the origin is not
covered by this statement. -/
theorem hankel_representation {R₂ R ε δ δ' r : ℝ} (hR : 0 < R) (hRR₂ : R < R₂) (hε : 0 < ε)
    (hε1 : 1 + ε < R) (hδ : 0 < δ) (hδπ : δ < Real.pi) (hδ' : 0 < δ') (hδ'π : δ' < Real.pi)
    (hr : 0 < r) (hr1 : r < 1) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) R₂ \ slitRay)) :
    contourIntegral (Path.circle (0 : ℂ) r) f
      = contourIntegral (Path.arc 0 R δ (2 * Real.pi - δ)) f
        + contourIntegral (Path.segment (circleMap 0 R (2 * Real.pi - δ))
            (circleMap 1 ε (2 * Real.pi - δ'))) f
        + contourIntegral (Path.segment (circleMap 1 ε δ') (circleMap 0 R δ)) f
        - contourIntegral (Path.arc 1 ε δ' (2 * Real.pi - δ')) f := by
  have h1R₂ : (1 : ℝ) < R₂ := by linarith
  have hzero := contourIntegral_hankelPath_eq_zero hR hRR₂ hε hε1 hδ hδπ hδ' hδ'π hf
  have h4 := contourIntegral_hankelPath_pieces_eq_of_eq_zero (R₂ := R₂) hR hRR₂ hε hε1 hδ hδπ
    hδ' hδ'π hf.continuousOn hzero
  rw [contourIntegral_circle_eq_zero_of_lt_one hr hr1 h1R₂ hf, h4]
  abel

/-! ### The Hankel contour at a general centre and direction -/

/-- The Hankel contour, transported by `z ↦ u z + c`. -/
def hankelPathFrom (c u : ℂ) (R ε δ δ' : ℝ) :
    Path (u * circleMap 0 R δ + c) (u * circleMap 0 R δ + c) :=
  (hankelPath R ε δ δ').map (continuous_affine u c)

/-- The slit disc at a general centre and direction. -/
def slitDiscFrom (c u : ℂ) (R₂ : ℝ) : Set ℂ := (fun z ↦ u * z + c) '' (ball (0 : ℂ) R₂ \ slitRay)

/-- **The Hankel deformation at a general centre and direction**, by affine transport. Here `f` is
holomorphic on `slitDiscFrom c u R₂`, `0 < ε`, `1 + ε < R < R₂` and `δ, δ' ∈ (0, π)`. -/
theorem contourIntegral_hankelPathFrom_eq_zero {c u : ℂ} {R₂ R ε δ δ' : ℝ} (hR : 0 < R)
    (hRR₂ : R < R₂) (hε : 0 < ε) (hε1 : 1 + ε < R) (hδ : 0 < δ) (hδπ : δ < Real.pi)
    (hδ' : 0 < δ') (hδ'π : δ' < Real.pi) (hf : DifferentiableOn ℂ f (slitDiscFrom c u R₂)) :
    contourIntegral (hankelPathFrom c u R ε δ δ') f = 0 := by
  rw [hankelPathFrom, contourIntegral_comp_affine]
  refine contourIntegral_hankelPath_eq_zero hR hRR₂ hε hε1 hδ hδπ hδ' hδ'π ?_
  intro z hz
  have hmaps : MapsTo (fun w : ℂ ↦ u * w + c) (ball (0 : ℂ) R₂ \ slitRay) (slitDiscFrom c u R₂) :=
    fun w hw ↦ ⟨w, hw, rfl⟩
  have h1 : DifferentiableWithinAt ℂ f (slitDiscFrom c u R₂) (u * z + c) := hf _ (hmaps hz)
  have h2 : DifferentiableWithinAt ℂ (fun w : ℂ ↦ u * w + c) (ball (0 : ℂ) R₂ \ slitRay) z :=
    ((differentiableAt_id.const_mul u).add_const c).differentiableWithinAt
  exact ((h1.comp z h2 hmaps).const_smul u)

/-! ### The limit `δ → 0`: the radial pieces become the jump across the slit -/

omit [CompleteSpace E] in
/-- **The radial limit.** Let `S` be a convex set — in practice an open half-plane on one side
of the slit — on which `f` is continuous and bounded by `M`, and suppose `f` has the boundary
value `fp x` as `S ∋ z → x` for every real `x`. If two families of endpoints `A δ, B δ` lie in
`S` and converge to the real points `a` and `b` as `δ → 0⁺`, then the contour integral along
the segment joining them converges to the ordinary integral `∫_a^b fp`.

This is the dominated-convergence step of the Hankel representation: applied on the upper
half-plane it produces `∫ fp` along the top edge of the slit, and on the lower half-plane
`∫ fm` along the bottom edge. -/
theorem tendsto_contourIntegral_segment {A B : ℝ → ℂ} {a b M : ℝ} {fp : ℝ → E} {S : Set ℂ}
    (hS : Convex ℝ S)
    (hA : Filter.Tendsto A (𝓝[>] (0 : ℝ)) (𝓝 ((a : ℝ) : ℂ)))
    (hB : Filter.Tendsto B (𝓝[>] (0 : ℝ)) (𝓝 ((b : ℝ) : ℂ)))
    (hAS : ∀ᶠ δ in 𝓝[>] (0 : ℝ), A δ ∈ S) (hBS : ∀ᶠ δ in 𝓝[>] (0 : ℝ), B δ ∈ S)
    (hcont : ContinuousOn f S) (hbound : ∀ z ∈ S, ‖f z‖ ≤ M)
    (hlim : ∀ x : ℝ, Filter.Tendsto f (𝓝[S] ((x : ℝ) : ℂ)) (𝓝 (fp x))) :
    Filter.Tendsto (fun δ ↦ contourIntegral (Path.segment (A δ) (B δ)) f) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x in a..b, fp x)) := by
  -- both sides as integrals over `Ioc 0 1`
  have hLHS : ∀ δ : ℝ, contourIntegral (Path.segment (A δ) (B δ)) f
      = ∫ t in Ioc (0 : ℝ) 1, (B δ - A δ) • f (AffineMap.lineMap (A δ) (B δ) t) := by
    intro δ
    rw [contourIntegral_segment, intervalIntegral.integral_of_le zero_le_one]
  have hRHS : (∫ t in Ioc (0 : ℝ) 1, (((b - a : ℝ)) : ℂ) • fp ((b - a) * t + a))
      = ∫ x in a..b, fp x := by
    have h1 : ∀ t : ℝ, (((b - a : ℝ)) : ℂ) • fp ((b - a) * t + a)
        = (b - a) • fp ((b - a) * t + a) := fun t ↦ Complex.coe_smul _ _
    simp only [h1]
    rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_smul,
      intervalIntegral.smul_integral_comp_mul_add]
    norm_num
  simp only [hLHS]
  rw [← hRHS]
  -- the eventual facts about the endpoints
  have hAB : ∀ᶠ δ in 𝓝[>] (0 : ℝ), A δ ∈ S ∧ B δ ∈ S := hAS.and hBS
  have hnorm : Filter.Tendsto (fun δ ↦ ‖B δ - A δ‖) (𝓝[>] (0 : ℝ))
      (𝓝 ‖((b : ℝ) : ℂ) - ((a : ℝ) : ℂ)‖) := (hB.sub hA).norm
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ‖B δ - A δ‖ ≤ ‖((b : ℝ) : ℂ) - ((a : ℝ) : ℂ)‖ + 1 := by
    have := hnorm.eventually (eventually_lt_nhds (lt_add_one _))
    exact this.mono fun δ hδ ↦ hδ.le
  -- the segment stays in `S`
  have hseg : ∀ δ : ℝ, A δ ∈ S → B δ ∈ S → ∀ t ∈ Icc (0 : ℝ) 1,
      AffineMap.lineMap (A δ) (B δ) t ∈ S := fun δ hA' hB' t ht ↦ hS.lineMap_mem hA' hB' ht
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ (‖((b : ℝ) : ℂ) - ((a : ℝ) : ℂ)‖ + 1) * M) ?_ ?_ ?_ ?_
  · -- measurability
    filter_upwards [hAB] with δ hδ
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    refine ContinuousOn.smul continuousOn_const ?_
    refine hcont.comp (by fun_prop) ?_
    exact fun t ht ↦ hseg δ hδ.1 hδ.2 t (Ioc_subset_Icc_self ht)
  · -- domination
    filter_upwards [hAB, hsmall] with δ hδ hδ'
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr
      (Filter.Eventually.of_forall fun t ht ↦ ?_)
    rw [norm_smul]
    exact mul_le_mul hδ' (hbound _ (hseg δ hδ.1 hδ.2 t (Ioc_subset_Icc_self ht)))
      (norm_nonneg _) (by positivity)
  · exact (MeasureTheory.integrableOn_const (by simp)).integrable
  · -- pointwise convergence
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr
      (Filter.Eventually.of_forall fun t ht ↦ ?_)
    have htIcc : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
    have hpt : Filter.Tendsto (fun δ ↦ AffineMap.lineMap (A δ) (B δ) t) (𝓝[>] (0 : ℝ))
        (𝓝[S] ((((b - a) * t + a : ℝ)) : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hlm : Filter.Tendsto (fun δ ↦ AffineMap.lineMap (A δ) (B δ) t) (𝓝[>] (0 : ℝ))
            (𝓝 (AffineMap.lineMap ((a : ℝ) : ℂ) ((b : ℝ) : ℂ) t)) := by
          simp only [AffineMap.lineMap_apply_module]
          exact ((hA.const_smul _).add (hB.const_smul _))
        have hval : AffineMap.lineMap ((a : ℝ) : ℂ) ((b : ℝ) : ℂ) t
            = ((((b - a) * t + a : ℝ)) : ℂ) := by
          rw [AffineMap.lineMap_apply_module]
          simp only [Complex.real_smul]
          push_cast
          ring
        rwa [hval] at hlm
      · filter_upwards [hAB] with δ hδ
        exact hseg δ hδ.1 hδ.2 t htIcc
    have hfl : Filter.Tendsto (fun δ ↦ f (AffineMap.lineMap (A δ) (B δ) t)) (𝓝[>] (0 : ℝ))
        (𝓝 (fp ((b - a) * t + a))) := (hlim _).comp hpt
    have hsc : Filter.Tendsto (fun δ ↦ B δ - A δ) (𝓝[>] (0 : ℝ))
        (𝓝 ((((b - a : ℝ))) : ℂ)) := by
      have := hB.sub hA
      rwa [← Complex.ofReal_sub] at this
    exact hsc.smul hfl

/-- The upper half-plane, the side of the slit on which `f⁺` is taken. -/
def upperHalf : Set ℂ := {z : ℂ | 0 < z.im}

/-- The lower half-plane, the side of the slit on which `f⁻` is taken. -/
def lowerHalf : Set ℂ := {z : ℂ | z.im < 0}

/-- A circle point tends to its angle-`0` value as the angle tends to `0` from above. -/
theorem tendsto_circleMap_zero (c : ℂ) (ρ : ℝ) :
    Filter.Tendsto (fun δ : ℝ ↦ circleMap c ρ δ) (𝓝[>] (0 : ℝ)) (𝓝 (c + (ρ : ℂ))) := by
  have h : Filter.Tendsto (fun δ : ℝ ↦ circleMap c ρ δ) (𝓝[>] (0 : ℝ))
      (𝓝 (circleMap c ρ 0)) :=
    ((differentiable_circleMap c ρ).continuous.tendsto 0).mono_left nhdsWithin_le_nhds
  rwa [circleMap_angle_zero] at h

/-- A circle point tends to its angle-`0` value as the angle tends to `2π` from below. -/
theorem tendsto_circleMap_two_pi (c : ℂ) (ρ : ℝ) :
    Filter.Tendsto (fun δ : ℝ ↦ circleMap c ρ (2 * Real.pi - δ)) (𝓝[>] (0 : ℝ))
      (𝓝 (c + (ρ : ℂ))) := by
  have hin : Filter.Tendsto (fun δ : ℝ ↦ 2 * Real.pi - δ) (𝓝[>] (0 : ℝ))
      (𝓝 (2 * Real.pi)) := by
    have : Filter.Tendsto (fun δ : ℝ ↦ 2 * Real.pi - δ) (𝓝 (0 : ℝ)) (𝓝 (2 * Real.pi)) := by
      have h0 : Filter.Tendsto (fun δ : ℝ ↦ 2 * Real.pi - δ) (𝓝 (0 : ℝ))
          (𝓝 (2 * Real.pi - 0)) :=
        (tendsto_const_nhds (x := (2 * Real.pi : ℝ))).sub Filter.tendsto_id
      simpa using h0
    exact this.mono_left nhdsWithin_le_nhds
  have h := (differentiable_circleMap c ρ).continuous.tendsto (2 * Real.pi) |>.comp hin
  have hper : circleMap c ρ (2 * Real.pi) = c + (ρ : ℂ) := by
    have := (periodic_circleMap c ρ) 0
    simpa [circleMap_angle_zero] using this
  rwa [hper, Function.comp_def] at h

/-- Small angles are eventually in `(0, π)`. -/
theorem eventually_lt_pi : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < Real.pi :=
  (eventually_lt_nhds Real.pi_pos).filter_mono nhdsWithin_le_nhds

omit [CompleteSpace E] in
/-- **The upper radial piece tends to `∫ f⁺`.** The segment from the small circle out to the outer
circle, taken on the upper edge of the slit, converges to the ordinary integral of the upper
boundary value over `[1 + ε, R]`. Here `f` is continuous and bounded by `M` on the open upper
half-plane, has the boundary value `fp x` from there at every real `x`, `0 < ε` and `0 < R`. -/
theorem tendsto_radial_upper {ε R M : ℝ} {fp : ℝ → E} (hε : 0 < ε)
    (hcont : ContinuousOn f upperHalf) (hbound : ∀ z ∈ upperHalf, ‖f z‖ ≤ M)
    (hlim : ∀ x : ℝ, Filter.Tendsto f (𝓝[upperHalf] ((x : ℝ) : ℂ)) (𝓝 (fp x)))
    (hR : 0 < R) :
    Filter.Tendsto
      (fun δ : ℝ ↦ contourIntegral (Path.segment (circleMap 1 ε δ) (circleMap 0 R δ)) f)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ x in (1 + ε)..R, fp x)) := by
  have hA : Filter.Tendsto (fun δ : ℝ ↦ circleMap 1 ε δ) (𝓝[>] (0 : ℝ))
      (𝓝 (((1 + ε : ℝ)) : ℂ)) := by
    have h := tendsto_circleMap_zero 1 ε
    have he : (1 : ℂ) + (ε : ℂ) = (((1 + ε : ℝ)) : ℂ) := by push_cast; ring
    rwa [he] at h
  have hB : Filter.Tendsto (fun δ : ℝ ↦ circleMap 0 R δ) (𝓝[>] (0 : ℝ))
      (𝓝 ((R : ℝ) : ℂ)) := by
    have h := tendsto_circleMap_zero 0 R
    rwa [zero_add] at h
  refine tendsto_contourIntegral_segment (convex_halfSpace_im_gt 0) hA hB ?_ ?_ hcont hbound hlim
  · filter_upwards [eventually_lt_pi, self_mem_nhdsWithin] with δ hδπ hδ0
    show 0 < (circleMap 1 ε δ).im
    rw [circleMap_im]
    simpa using mul_pos hε (Real.sin_pos_of_pos_of_lt_pi hδ0 hδπ)
  · filter_upwards [eventually_lt_pi, self_mem_nhdsWithin] with δ hδπ hδ0
    show 0 < (circleMap 0 R δ).im
    rw [circleMap_im]
    simpa using mul_pos hR (Real.sin_pos_of_pos_of_lt_pi hδ0 hδπ)

omit [CompleteSpace E] in
/-- **The lower radial piece tends to `−∫ f⁻`.** The segment from the outer circle in to the small
circle, taken on the lower edge of the slit, converges to `∫_R^{1+ε} f⁻`. Here `f` is continuous and
bounded by `M` on the open lower half-plane, has the boundary value `fm x` from there at every real
`x`, `0 < ε` and `0 < R`. -/
theorem tendsto_radial_lower {ε R M : ℝ} {fm : ℝ → E} (hε : 0 < ε)
    (hcont : ContinuousOn f lowerHalf) (hbound : ∀ z ∈ lowerHalf, ‖f z‖ ≤ M)
    (hlim : ∀ x : ℝ, Filter.Tendsto f (𝓝[lowerHalf] ((x : ℝ) : ℂ)) (𝓝 (fm x)))
    (hR : 0 < R) :
    Filter.Tendsto
      (fun δ : ℝ ↦ contourIntegral (Path.segment (circleMap 0 R (2 * Real.pi - δ))
        (circleMap 1 ε (2 * Real.pi - δ))) f)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ x in R..(1 + ε), fm x)) := by
  have hA : Filter.Tendsto (fun δ : ℝ ↦ circleMap 0 R (2 * Real.pi - δ)) (𝓝[>] (0 : ℝ))
      (𝓝 ((R : ℝ) : ℂ)) := by
    have h := tendsto_circleMap_two_pi 0 R
    rwa [zero_add] at h
  have hB : Filter.Tendsto (fun δ : ℝ ↦ circleMap 1 ε (2 * Real.pi - δ)) (𝓝[>] (0 : ℝ))
      (𝓝 (((1 + ε : ℝ)) : ℂ)) := by
    have h := tendsto_circleMap_two_pi 1 ε
    have he : (1 : ℂ) + (ε : ℂ) = (((1 + ε : ℝ)) : ℂ) := by push_cast; ring
    rwa [he] at h
  have hsin : ∀ δ : ℝ, Real.sin (2 * Real.pi - δ) = -Real.sin δ := by
    intro δ
    rw [Real.sin_sub, Real.sin_two_pi, Real.cos_two_pi]
    ring
  refine tendsto_contourIntegral_segment (convex_halfSpace_im_lt 0) hA hB ?_ ?_ hcont hbound hlim
  · filter_upwards [eventually_lt_pi, self_mem_nhdsWithin] with δ hδπ hδ0
    show (circleMap 0 R (2 * Real.pi - δ)).im < 0
    rw [circleMap_im, hsin]
    have := mul_pos hR (Real.sin_pos_of_pos_of_lt_pi hδ0 hδπ)
    simp only [Complex.zero_im, zero_add]
    nlinarith
  · filter_upwards [eventually_lt_pi, self_mem_nhdsWithin] with δ hδπ hδ0
    show (circleMap 1 ε (2 * Real.pi - δ)).im < 0
    rw [circleMap_im, hsin]
    have := mul_pos hε (Real.sin_pos_of_pos_of_lt_pi hδ0 hδπ)
    simp only [Complex.one_im, zero_add]
    nlinarith

omit [CompleteSpace E] in
/-- **The two radial pieces of the Hankel contour tend to the jump across the slit.** Their sum
converges to `∫_{1+ε}^{R} f⁺ − ∫_{1+ε}^{R} f⁻`, which is `∫_{1+ε}^{R} (f⁺ − f⁻)` whenever both
boundary values are integrable there. This is the singularity-side content of the Hankel
representation. Here `f` is continuous and bounded by `M` on both open half-planes, has the boundary
values `fp` and `fm` from them at every real point, `0 < ε` and `0 < R`. -/
theorem tendsto_radial_jump {ε R M : ℝ} {fp fm : ℝ → E} (hε : 0 < ε) (hR : 0 < R)
    (hcontp : ContinuousOn f upperHalf) (hboundp : ∀ z ∈ upperHalf, ‖f z‖ ≤ M)
    (hlimp : ∀ x : ℝ, Filter.Tendsto f (𝓝[upperHalf] ((x : ℝ) : ℂ)) (𝓝 (fp x)))
    (hcontm : ContinuousOn f lowerHalf) (hboundm : ∀ z ∈ lowerHalf, ‖f z‖ ≤ M)
    (hlimm : ∀ x : ℝ, Filter.Tendsto f (𝓝[lowerHalf] ((x : ℝ) : ℂ)) (𝓝 (fm x))) :
    Filter.Tendsto
      (fun δ : ℝ ↦ contourIntegral (Path.segment (circleMap 0 R (2 * Real.pi - δ))
          (circleMap 1 ε (2 * Real.pi - δ))) f
        + contourIntegral (Path.segment (circleMap 1 ε δ) (circleMap 0 R δ)) f)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((∫ x in (1 + ε)..R, fp x) - ∫ x in (1 + ε)..R, fm x)) := by
  have hlow := tendsto_radial_lower (f := f) (M := M) hε hcontm hboundm hlimm hR
  have hup := tendsto_radial_upper (f := f) (M := M) hε hcontp hboundp hlimp hR
  have hswap : (∫ x in R..(1 + ε), fm x) = -∫ x in (1 + ε)..R, fm x :=
    intervalIntegral.integral_symm _ _
  rw [hswap] at hlow
  have := hlow.add hup
  simpa [sub_eq_neg_add] using this

end Complex
