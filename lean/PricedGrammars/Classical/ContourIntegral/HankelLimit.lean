/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.ContourIntegral.HankelEstimate


/-!
# The arc limits, and the assembled Hankel representation

`HankelEstimate` proves the radial half of the limit `δ → 0⁺`. This file supplies the arc
half and assembles the two. The angular integrand of an arc whose endpoint sits **on** the slit
is continuous only on the *open* interval `(0, 2π)`, so `ContinuousOn.intervalIntegrable` does
not apply and integrability is obtained from boundedness plus continuity off the endpoints.
With that in hand the arc limit is elementary: split `∫_δ^{2π−δ}` off `∫_0^{2π}` and bound the
two end pieces by `C · δ`.

## Main results

* `Complex.intervalIntegrable_of_bounded_of_continuousOn_Ioo` — for `a ≤ b`, a function
  continuous on `(a, b)` and bounded on `(a, b]` is interval integrable on `[a, b]`.
* `Complex.tendsto_contourIntegral_arc` — if the angular integrand
  `θ ↦ (circleMap c R)'(θ) • f (circleMap c R θ)` is continuous on `(0, 2π)` and bounded by `C`
  on `[0, 2π]`, the integral over the arc from `δ` to `2π − δ` tends, as `δ → 0⁺`, to the
  full circle integral `∮ z in C(c, R), f z`.
* `Complex.hankel_representation_limit` — for `f` holomorphic on the slit disc
  `ball 0 R₂ ∖ [1, ∞)`, `0 < r < 1`, `0 < ε`, `1 + ε < R < R₂`, angular integrands on
  `|z| = R` and `|z − 1| = ε` continuous on `(0, 2π)` and bounded by `M`, and `f` continuous,
  bounded by `M` and with boundary values `fp`, `fm` on the open upper and lower half-planes:
  the circle of radius `r` equals the full outer circle, plus `∫_{1+ε}^R fp − ∫_{1+ε}^R fm`,
  minus the full small circle about the singularity.

## Modeling decisions

* The full circles are Mathlib's `circleIntegral`; the arcs are `Path.arc` with the gap angle
  `δ` at both ends, and the limit is along `𝓝[>] 0`, on the diagonal `δ' = δ` of
  `Complex.hankel_representation`.
* The hypotheses on the arcs are stated on the angular integrand
  `θ ↦ deriv (circleMap c R) θ • f (circleMap c R θ)`, continuous on the open interval only, so
  that a circle passing through the slit (the outer circle at angle `0`) is admitted.
* One constant `M` bounds the two angular integrands and `f` on both half-planes; the boundary
  values `fp`, `fm` are hypotheses, as in `HankelEstimate`.

## Scope

* In `Complex.hankel_representation_limit`, `f` is holomorphic on the whole slit disc, so the
  left side is `0` (`Complex.contourIntegral_circle_eq_zero_of_lt_one`): the theorem is the
  relation `0 = outer circle + jump − small circle`. The coefficient-integral case, with a pole
  at the origin, is not stated here.
* The continuity and boundedness hypotheses on the whole open half-planes are stronger than
  holomorphy on the slit disc; this is a scope decision inherited from
  `Complex.tendsto_radial_jump`.
* The jump appears as a difference of two interval integrals; no integrability of `fp − fm` is
  proved.
* No estimate as `ε → 0` or `R → ∞`, and no coefficient asymptotics, is proved in this file.

## References

* P. Flajolet and A. Odlyzko, *Singularity analysis of generating functions* (1990), §3.

## Tags

Hankel contour, interval integral, limit, singularity analysis

-/

@[expose] public section

open Set MeasureTheory Metric intervalIntegral
open scoped Topology

noncomputable section

namespace Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable {f : ℂ → E}

/-! ### Integrability from boundedness and continuity on the open interval -/

omit [NormedSpace ℂ E] [CompleteSpace E] in
/-- **A bounded function continuous on the open interval is interval integrable.** The two endpoints
are a null set, so continuity there is not needed — which is exactly the situation of an arc whose
endpoint lies on the slit. Here `a ≤ b`, and the bound holds on `(a, b]`. -/
theorem intervalIntegrable_of_bounded_of_continuousOn_Ioo {h : ℝ → E} {a b C : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn h (Ioo a b)) (hbd : ∀ t ∈ Ioc a b, ‖h t‖ ≤ C) :
    IntervalIntegrable h volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hmeas : AEStronglyMeasurable h (volume.restrict (Ioc a b)) := by
    have h1 : AEStronglyMeasurable h (volume.restrict (Ioo a b)) :=
      hcont.aestronglyMeasurable measurableSet_Ioo
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h1
  have hbdd : ∀ᵐ t ∂(volume.restrict (Ioc a b)), ‖h t‖ ≤ C :=
    (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall hbd)
  exact ⟨hmeas, MeasureTheory.HasFiniteIntegral.restrict_of_bounded (C := C)
    measure_Ioc_lt_top hbdd⟩

/-! ### The arc limit -/

/-- Small angles are eventually at most `π`. -/
theorem eventually_le_pi : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ≤ Real.pi :=
  ((eventually_lt_nhds Real.pi_pos).filter_mono nhdsWithin_le_nhds).mono fun _ h ↦ h.le

omit [CompleteSpace E] in
/-- **The arc integral tends to the full circle integral.** As the gap angle `δ` shrinks to zero,
the arc from `δ` to `2π − δ` sweeps the whole circle, and the two end pieces are bounded by `C · δ`.
Here the angular integrand `θ ↦ (circleMap c R)'(θ) • f (circleMap c R θ)` is continuous on
`(0, 2π)` and bounded by `C` on `[0, 2π]`. -/
theorem tendsto_contourIntegral_arc {c : ℂ} {R C : ℝ}
    (hcont : ContinuousOn (fun θ : ℝ ↦ deriv (circleMap c R) θ • f (circleMap c R θ))
      (Ioo 0 (2 * Real.pi)))
    (hbd : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
      ‖deriv (circleMap c R) θ • f (circleMap c R θ)‖ ≤ C) :
    Filter.Tendsto (fun δ : ℝ ↦ contourIntegral (Path.arc c R δ (2 * Real.pi - δ)) f)
      (𝓝[>] (0 : ℝ)) (𝓝 (∮ z in C(c, R), f z)) := by
  set h : ℝ → E := fun θ ↦ deriv (circleMap c R) θ • f (circleMap c R θ) with hdef
  have h2π : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hC : 0 ≤ C := le_trans (norm_nonneg _) (hbd 0 ⟨le_rfl, h2π⟩)
  have hint : IntervalIntegrable h volume 0 (2 * Real.pi) :=
    intervalIntegrable_of_bounded_of_continuousOn_Ioo h2π hcont
      fun t ht ↦ hbd t (Ioc_subset_Icc_self ht)
  have hsub : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 2 * Real.pi →
      IntervalIntegrable h volume x y := fun x y hx hxy hy ↦
    hint.mono_set (by
      rw [uIcc_of_le hxy, uIcc_of_le h2π]
      exact Icc_subset_Icc hx hy)
  -- split the full circle into the arc and the two end pieces
  have hsplit : ∀ δ : ℝ, 0 < δ → δ ≤ Real.pi →
      contourIntegral (Path.arc c R δ (2 * Real.pi - δ)) f
        = (∫ θ in (0 : ℝ)..(2 * Real.pi), h θ)
          - (∫ θ in (0 : ℝ)..δ, h θ) - ∫ θ in (2 * Real.pi - δ)..(2 * Real.pi), h θ := by
    intro δ hδ hδπ
    have hpi := Real.pi_pos
    have hd1 : δ ≤ 2 * Real.pi - δ := by linarith
    have hi1 := hsub 0 δ le_rfl hδ.le (by linarith)
    have hi3 := hsub δ (2 * Real.pi - δ) hδ.le hd1 (by linarith)
    have hi4 := hsub (2 * Real.pi - δ) (2 * Real.pi) (by linarith) (by linarith) le_rfl
    have e1 := intervalIntegral.integral_add_adjacent_intervals hi1 hi3
    have e2 := intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi3) hi4
    rw [contourIntegral_arc, ← e2, ← e1]
    abel
  -- each end piece is `O(δ)`
  have hzero : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 2 * Real.pi →
      ‖∫ θ in x..y, h θ‖ ≤ C * (y - x) := by
    intro x y hx hxy hy
    have hb : ∀ θ ∈ Set.uIoc x y, ‖h θ‖ ≤ C := by
      intro θ hθ
      rw [uIoc_of_le hxy] at hθ
      exact hbd θ ⟨le_trans hx hθ.1.le, le_trans hθ.2 hy⟩
    have := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rwa [abs_of_nonneg (by linarith : (0:ℝ) ≤ y - x)] at this
  have hlin : Filter.Tendsto (fun δ : ℝ ↦ C * δ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have : Filter.Tendsto (fun δ : ℝ ↦ C * δ) (𝓝 (0 : ℝ)) (𝓝 (C * 0)) :=
      tendsto_const_nhds.mul Filter.tendsto_id
    simpa using this.mono_left nhdsWithin_le_nhds
  have hend1 : Filter.Tendsto (fun δ : ℝ ↦ ∫ θ in (0 : ℝ)..δ, h θ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlin
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [self_mem_nhdsWithin, eventually_le_pi] with δ hδ hδπ
    have hδ0 : (0:ℝ) < δ := hδ
    have := hzero 0 δ le_rfl hδ0.le (by linarith [Real.pi_pos])
    simpa using this
  have hend2 : Filter.Tendsto
      (fun δ : ℝ ↦ ∫ θ in (2 * Real.pi - δ)..(2 * Real.pi), h θ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlin
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [self_mem_nhdsWithin, eventually_le_pi] with δ hδ hδπ
    have hδ0 : (0:ℝ) < δ := hδ
    have hpi := Real.pi_pos
    have hz := hzero (2 * Real.pi - δ) (2 * Real.pi) (by linarith) (by linarith) le_rfl
    have hsimp : 2 * Real.pi - (2 * Real.pi - δ) = δ := by ring
    rwa [hsimp] at hz
  -- assemble
  have hgoal : Filter.Tendsto
      (fun δ : ℝ ↦ (∫ θ in (0 : ℝ)..(2 * Real.pi), h θ)
        - (∫ θ in (0 : ℝ)..δ, h θ) - ∫ θ in (2 * Real.pi - δ)..(2 * Real.pi), h θ)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ θ in (0 : ℝ)..(2 * Real.pi), h θ)) := by
    have hc : Filter.Tendsto (fun _ : ℝ ↦ (∫ θ in (0 : ℝ)..(2 * Real.pi), h θ))
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ θ in (0 : ℝ)..(2 * Real.pi), h θ)) := tendsto_const_nhds
    have hh := (hc.sub hend1).sub hend2
    simpa using hh
  have heq : (fun δ : ℝ ↦ (∫ θ in (0 : ℝ)..(2 * Real.pi), h θ)
        - (∫ θ in (0 : ℝ)..δ, h θ) - ∫ θ in (2 * Real.pi - δ)..(2 * Real.pi), h θ)
      =ᶠ[𝓝[>] (0 : ℝ)] fun δ : ℝ ↦ contourIntegral (Path.arc c R δ (2 * Real.pi - δ)) f := by
    filter_upwards [self_mem_nhdsWithin, eventually_le_pi] with δ hδ hδπ
    have hδ0 : (0:ℝ) < δ := hδ
    exact (hsplit δ hδ0 hδπ).symm
  have hfin := Filter.Tendsto.congr' heq hgoal
  rw [circleIntegral]
  exact hfin

/-! ### The assembled representation -/

/-- **The Hankel representation in the limit.** For `f` holomorphic on the disc of radius `R₂` off
the slit, `1 + ε < R < R₂`, bounded by `M` and continuous on both open half-planes with boundary
values `f⁺` and `f⁻` there, its angular integrands on the circles of radius `R` about `0` and `ε`
about `1` continuous off the slit and bounded by `M`: with the gap angles closed up, the circle of
radius `r < 1` equals the full outer circle, plus the jump `f⁺ − f⁻` across the slit, minus the full
small circle about the singularity.

The three limits are `Complex.tendsto_contourIntegral_arc` twice (outer and small circles) and
`Complex.tendsto_radial_jump` once; the fixed-angle identity is
`Complex.hankel_representation`, applied along the diagonal `δ' = δ`. -/
theorem hankel_representation_limit {R₂ R ε r M : ℝ} {fp fm : ℝ → E} (hR : 0 < R)
    (hRR₂ : R < R₂) (hε : 0 < ε) (hε1 : 1 + ε < R) (hr : 0 < r) (hr1 : r < 1)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) R₂ \ slitRay))
    (hcontR : ContinuousOn (fun θ : ℝ ↦ deriv (circleMap 0 R) θ • f (circleMap 0 R θ))
      (Ioo 0 (2 * Real.pi)))
    (hbdR : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
      ‖deriv (circleMap 0 R) θ • f (circleMap 0 R θ)‖ ≤ M)
    (hcontε : ContinuousOn (fun θ : ℝ ↦ deriv (circleMap 1 ε) θ • f (circleMap 1 ε θ))
      (Ioo 0 (2 * Real.pi)))
    (hbdε : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
      ‖deriv (circleMap 1 ε) θ • f (circleMap 1 ε θ)‖ ≤ M)
    (hcontp : ContinuousOn f upperHalf) (hboundp : ∀ z ∈ upperHalf, ‖f z‖ ≤ M)
    (hlimp : ∀ x : ℝ, Filter.Tendsto f (𝓝[upperHalf] ((x : ℝ) : ℂ)) (𝓝 (fp x)))
    (hcontm : ContinuousOn f lowerHalf) (hboundm : ∀ z ∈ lowerHalf, ‖f z‖ ≤ M)
    (hlimm : ∀ x : ℝ, Filter.Tendsto f (𝓝[lowerHalf] ((x : ℝ) : ℂ)) (𝓝 (fm x))) :
    contourIntegral (Path.circle (0 : ℂ) r) f
      = (∮ z in C((0 : ℂ), R), f z)
        + ((∫ x in (1 + ε)..R, fp x) - ∫ x in (1 + ε)..R, fm x)
        - ∮ z in C((1 : ℂ), ε), f z := by
  have hEq : (fun _ : ℝ ↦ contourIntegral (Path.circle (0 : ℂ) r) f)
      =ᶠ[𝓝[>] (0 : ℝ)] fun δ : ℝ ↦
        contourIntegral (Path.arc 0 R δ (2 * Real.pi - δ)) f
          + (contourIntegral (Path.segment (circleMap 0 R (2 * Real.pi - δ))
                (circleMap 1 ε (2 * Real.pi - δ))) f
             + contourIntegral (Path.segment (circleMap 1 ε δ) (circleMap 0 R δ)) f)
          - contourIntegral (Path.arc 1 ε δ (2 * Real.pi - δ)) f := by
    filter_upwards [self_mem_nhdsWithin, eventually_lt_pi] with δ hδ hδπ
    have hδ0 : (0 : ℝ) < δ := hδ
    have hrep := hankel_representation hR hRR₂ hε hε1 hδ0 hδπ hδ0 hδπ hr hr1 hf
    rw [hrep]
    abel
  have hconst : Filter.Tendsto (fun _ : ℝ ↦ contourIntegral (Path.circle (0 : ℂ) r) f)
      (𝓝[>] (0 : ℝ)) (𝓝 (contourIntegral (Path.circle (0 : ℂ) r) f)) := tendsto_const_nhds
  have hT := ((tendsto_contourIntegral_arc (f := f) (c := (0 : ℂ)) (R := R) (C := M)
      hcontR hbdR).add
    (tendsto_radial_jump (f := f) (M := M) (fp := fp) (fm := fm) hε hR hcontp hboundp hlimp
      hcontm hboundm hlimm)).sub
    (tendsto_contourIntegral_arc (f := f) (c := (1 : ℂ)) (R := ε) (C := M) hcontε hbdε)
  exact tendsto_nhds_unique (Filter.Tendsto.congr' hEq hconst) hT

end Complex
