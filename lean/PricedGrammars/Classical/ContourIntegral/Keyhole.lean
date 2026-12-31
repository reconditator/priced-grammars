/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.ContourIntegral.Integral
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.ContourIntegral.Cauchy

/-!
# Circular arcs, annular sectors, and the keyhole deformation

This file builds the contour that singularity analysis deforms onto: an outer arc, a radial
segment inwards, an inner arc traversed backwards, and a radial segment outwards. The tool is
the **annular sector**: a sector of angular width less than `π` and of radii bounded away from
the centre lies inside an open **half-plane intersected with a disc**, which is convex, so
Cauchy's theorem applies to its boundary directly.

The deformation is then a telescoping sum over an `n`-fold angular subdivision: the radial
segments shared by adjacent sectors occur once forwards and once backwards and cancel, leaving
the two arcs. Closing the subdivision up (`θ_n = θ_0 + 2π`) gives a second proof that
concentric circles carry the same integral, independent of Mathlib's annulus theorem; leaving
a gap of angle `2δ` around the slit `[1, ∞)` gives the keyhole.

## Main definitions

* `Path.arc c R θ₀ θ₁` — the circular arc, a `C¹` path.
* `Complex.halfPlane c u a` — the open half-plane `{z : a < ⟪u, z − c⟫}`.
* `Complex.sectorPath c r R θ₀ θ₁` — the boundary of the annular sector, a closed piecewise
  `C¹` path.
* `Complex.slitRay`, `Complex.slitAnnulus r₂ R₂` — the slit `[1, ∞)` and the slit annulus
  `{r₂ < |z| < R₂} ∖ [1, ∞)`.
* `Complex.keyholePath r R δ` — the keyhole contour.

## Main results

* `Complex.contourIntegral_arc` — the arc integral as an integral in the angle, for every `f`.
* `Complex.sector_identity` — Cauchy's theorem on a closed annular sector (`r ≤ R`,
  `θ₀ ≤ θ₁`), given an open convex set `V` containing the sector on which `f` is holomorphic.
* `Complex.contourIntegral_arc_sub_arc` — the telescoping deformation over an `n`-fold
  subdivision (`0 < n`), each sub-sector contained in its own open convex set carrying `f`.
* `Complex.contourIntegral_circle_eq_of_annulus'` — for `0 ≤ r₂ < r ≤ R < R₂` and `f`
  holomorphic on the open annulus `r₂ < |z − c| < R₂`, the circles of radii `R` and `r` carry
  the same integral; proved by subdivision.
* `Complex.contourIntegral_keyholePath_eq_zero` — for `0 ≤ r₂ < r ≤ R < R₂`, `0 < δ < π` and
  `f` holomorphic on the slit annulus, the keyhole contour integrates `f` to zero.

## Modeling decisions

* Half-planes, not "two star-shaped halves". The obvious decomposition of a slit annulus into
  two half-annuli fails: a half-annulus is star-shaped about no point once `R/r` is close to
  `1` (a segment from any interior centre to a point near the inner boundary and near the cut
  dips inside the inner disc) — a geometric remark, not proved in this library. Sectors of width
  `< π` are used instead (`Counterexample.sector_width_pi_escapes_halfPlane` in
  `ContourIntegralWitness` shows
  width `π` does not fit the half-plane), and each is handled
  by a convex neighbourhood: `Complex.sectorNbhd`, a half-plane at level `r₂` intersected with
  the ball of radius `R₂`.
* `Path.arc c R θ₀ θ₁` is `circleMap c R` reparametrised affinely onto `[0, 1]`; it is defined
  for any two angles, and runs clockwise when `θ₁ < θ₀`.
* The subdivision is uniform (`Complex.subAngle`). `Complex.exists_fine_subdivision` chooses
  `n ≥ 3` with `r₂ < r cos(π/n)`, which makes every sub-sector fit its half-plane.
* For the keyhole, each sub-sector's neighbourhood (`Complex.keyholeNbhd`) adds a second
  half-plane whose normal angle `Complex.keyAngle` is clamped into `[π/2, 3π/2]`: its normal
  then has non-positive real part, so the neighbourhood misses the slit.
* The keyhole is centred at `0` with the slit `[1, ∞)` (`Complex.slitRay`); both arcs are
  about the origin, from angle `δ` to `2π − δ`.

## Scope

* `Complex.sector_identity` takes the convex neighbourhood `V` as a hypothesis; it is supplied
  only for sectors of width less than `π` whose radii exceed the half-plane level.
  `Counterexample.sector_width_pi_escapes_halfPlane` (in `ContourIntegralWitness`) shows that
  width `π` does not fit.
* The keyhole deformation needs `0 < δ < π` and `r₂ < r`; the case `δ = 0` is not covered.
  `Counterexample.circleMap_zero_mem_slitRay` records why for a circle of radius at least `1`:
  its point at angle `0` lies on the slit.
* Only the vanishing of the closed contour integral is proved: no bound on the pieces and no
  limit `δ → 0` for the keyhole appear in this file. The inner arc is about the origin, not
  about the singularity; the contour with a small circle about `1` is the Hankel contour of
  `Hankel`.
* The keyhole is fixed at centre `0` and slit `[1, ∞)`; other positions are not stated here.

## References

* L. V. Ahlfors, *Complex Analysis*, 3rd ed., Chapter 4 §§4–5.
* P. Flajolet and A. Odlyzko, *Singularity analysis of generating functions* (1990), §3.

## Tags

keyhole contour, annular sector, deformation, slit plane, contour integral

-/

@[expose] public section

open Set MeasureTheory Metric intervalIntegral
open scoped Topology

noncomputable section

namespace Path

/-- The circular arc of centre `c` and radius `R`, from angle `θ₀` to angle `θ₁`. -/
protected def arc (c : ℂ) (R θ₀ θ₁ : ℝ) : Path (circleMap c R θ₀) (circleMap c R θ₁) where
  toFun t := circleMap c R (θ₀ + t * (θ₁ - θ₀))
  continuous_toFun := by unfold circleMap; fun_prop
  source' := by simp
  target' := by norm_num

/-- Values of `Path.arc`. -/
@[simp]
theorem arc_apply (c : ℂ) (R θ₀ θ₁ : ℝ) (t : unitInterval) :
    Path.arc c R θ₀ θ₁ t = circleMap c R (θ₀ + t * (θ₁ - θ₀)) := rfl

/-- On `[0, 1]` the extension of an arc is the affinely reparametrised `circleMap`. -/
theorem eqOn_extend_arc (c : ℂ) (R θ₀ θ₁ : ℝ) :
    EqOn (Path.arc c R θ₀ θ₁).extend
      (fun t : ℝ ↦ circleMap c R (θ₀ + t * (θ₁ - θ₀))) unitInterval :=
  fun _ ht ↦ Path.extend_apply _ ht

/-- An arc is a `C¹` path. -/
theorem isC1_arc (c : ℂ) (R θ₀ θ₁ : ℝ) : (Path.arc c R θ₀ θ₁).IsC1 := by
  refine ContDiffOn.congr (f := fun t : ℝ ↦ circleMap c R (θ₀ + t * (θ₁ - θ₀))) ?_
    (eqOn_extend_arc c R θ₀ θ₁)
  exact ((contDiff_circleMap c R).comp
    (by fun_prop : ContDiff ℝ 1 fun t : ℝ ↦ θ₀ + t * (θ₁ - θ₀))).contDiffOn

/-- An arc is piecewise `C¹`. -/
theorem isPwC1_arc (c : ℂ) (R θ₀ θ₁ : ℝ) : (Path.arc c R θ₀ θ₁).IsPwC1 :=
  (isC1_arc c R θ₀ θ₁).isPwC1

/-- The velocity of an arc at a time in `[0, 1]`. -/
theorem velocity_arc (c : ℂ) (R θ₀ θ₁ : ℝ) {t : ℝ} (ht : t ∈ unitInterval) :
    (Path.arc c R θ₀ θ₁).velocity t
      = (θ₁ - θ₀) • (circleMap 0 R (θ₀ + t * (θ₁ - θ₀)) * Complex.I) := by
  have h := eqOn_extend_arc c R θ₀ θ₁
  have hd : HasDerivAt (fun t : ℝ ↦ circleMap c R (θ₀ + t * (θ₁ - θ₀)))
      ((θ₁ - θ₀) • (circleMap 0 R (θ₀ + t * (θ₁ - θ₀)) * Complex.I)) t := by
    have h1 : HasDerivAt (circleMap c R) (circleMap 0 R (θ₀ + t * (θ₁ - θ₀)) * Complex.I)
        (θ₀ + t * (θ₁ - θ₀)) := by
      simpa [deriv_circleMap] using
        (differentiable_circleMap c R (θ₀ + t * (θ₁ - θ₀))).hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ ↦ θ₀ + t * (θ₁ - θ₀)) (θ₁ - θ₀) t := by
      simpa using ((hasDerivAt_id t).mul_const (θ₁ - θ₀)).const_add θ₀
    simpa [Function.comp_def, smul_eq_mul, mul_comm] using h1.scomp t h2
  rw [Path.velocity_def, derivWithin_congr h (h ht),
    hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one t ht)]

/-- The image of an arc consists of points `circleMap c R φ` with `φ` between the two angles, for
`θ₀ ≤ θ₁`. -/
theorem range_arc_subset (c : ℂ) (R : ℝ) {θ₀ θ₁ : ℝ} (h : θ₀ ≤ θ₁) :
    range (Path.arc c R θ₀ θ₁) ⊆ circleMap c R '' Icc θ₀ θ₁ := by
  rintro z ⟨t, rfl⟩
  refine ⟨θ₀ + (t : ℝ) * (θ₁ - θ₀), ⟨?_, ?_⟩, rfl⟩
  · nlinarith [t.2.1, t.2.2]
  · nlinarith [t.2.1, t.2.2]

end Path

namespace Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-! ### The arc integral in the angle variable -/

omit [CompleteSpace E] in
/-- The contour integral along an arc is the integral in the angle, over `[θ₀, θ₁]`. This is
the bridge to `circleIntegral`, whose defining formula is exactly the case `[0, 2π]`. -/
theorem contourIntegral_arc (c : ℂ) (R θ₀ θ₁ : ℝ) (f : ℂ → E) :
    contourIntegral (Path.arc c R θ₀ θ₁) f
      = ∫ θ in θ₀..θ₁, deriv (circleMap c R) θ • f (circleMap c R θ) := by
  set g : ℝ → E := fun θ ↦ deriv (circleMap c R) θ • f (circleMap c R θ) with hgdef
  have key : ∀ t ∈ uIcc (0 : ℝ) 1,
      (Path.arc c R θ₀ θ₁).velocity t • f ((Path.arc c R θ₀ θ₁).extend t)
        = (θ₁ - θ₀) • g ((θ₁ - θ₀) * t + θ₀) := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    rw [Path.velocity_arc c R θ₀ θ₁ ht, Path.eqOn_extend_arc c R θ₀ θ₁ ht]
    simp only [hgdef, deriv_circleMap, smul_assoc]
    ring_nf
  rw [contourIntegral_eq, intervalIntegral.integral_congr key,
    intervalIntegral.integral_smul, intervalIntegral.smul_integral_comp_mul_add]
  norm_num

omit [CompleteSpace E] in
/-- The full circle is the arc from `0` to `2π`. -/
theorem contourIntegral_arc_full (c : ℂ) (R : ℝ) (f : ℂ → E) :
    contourIntegral (Path.arc c R 0 (2 * Real.pi)) f = ∮ z in C(c, R), f z := by
  rw [contourIntegral_arc, circleIntegral]

/-! ### Half-planes -/

/-- The open half-plane `{z : a < ⟪u, z − c⟫}`, where `⟪u, w⟫ = u.re · w.re + u.im · w.im`
is the real inner product. For `u` on the unit circle at angle `θ` this is
`{z : a < |z − c| cos(arg(z − c) − θ)}`. -/
def halfPlane (c u : ℂ) (a : ℝ) : Set ℂ :=
  {z : ℂ | a < u.re * (z - c).re + u.im * (z - c).im}

/-- A half-plane is open. -/
theorem isOpen_halfPlane (c u : ℂ) (a : ℝ) : IsOpen (halfPlane c u a) :=
  isOpen_lt continuous_const (by fun_prop)

/-- A half-plane is convex. -/
theorem convex_halfPlane (c u : ℂ) (a : ℝ) : Convex ℝ (halfPlane c u a) := by
  intro x hx y hy s t hs ht hst
  have hx' : a < u.re * (x - c).re + u.im * (x - c).im := hx
  have hy' : a < u.re * (y - c).re + u.im * (y - c).im := hy
  change a < u.re * ((s • x + t • y) - c).re + u.im * ((s • x + t • y) - c).im
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul] at hx' hy' ⊢
  have key : u.re * (s * x.re + t * y.re - c.re) + u.im * (s * x.im + t * y.im - c.im)
      = s * (u.re * (x.re - c.re) + u.im * (x.im - c.im))
        + t * (u.re * (y.re - c.re) + u.im * (y.im - c.im)) := by
    linear_combination (u.re * c.re + u.im * c.im) * hst
  rw [key]
  have hsa : s * a + t * a = a := by rw [← add_mul, hst, one_mul]
  rcases eq_or_lt_of_le hs with hs0 | hs0
  · have hs' : s = 0 := hs0.symm
    have ht1 : t = 1 := by linarith
    subst hs'
    subst ht1
    simpa using hy'
  · have h1 : s * a < s * (u.re * (x.re - c.re) + u.im * (x.im - c.im)) :=
      mul_lt_mul_of_pos_left hx' hs0
    have h2 : t * a ≤ t * (u.re * (y.re - c.re) + u.im * (y.im - c.im)) :=
      mul_le_mul_of_nonneg_left hy'.le ht
    linarith

/-- Points of a half-plane at level `a` with a unit normal `u` are at distance more than `a` from
the centre. -/
theorem halfPlane_subset_norm {c u : ℂ} {a : ℝ} (hu : ‖u‖ = 1) {z : ℂ}
    (hz : z ∈ halfPlane c u a) : a < ‖z - c‖ := by
  have h1 : u.re * (z - c).re + u.im * (z - c).im = ((starRingEnd ℂ) u * (z - c)).re := by
    simp [Complex.mul_re]
  have h2 : ((starRingEnd ℂ) u * (z - c)).re ≤ ‖(starRingEnd ℂ) u * (z - c)‖ :=
    Complex.re_le_norm _
  rw [norm_mul, Complex.norm_conj, hu, one_mul] at h2
  exact lt_of_lt_of_le (h1 ▸ hz) h2

/-- The real part of `circleMap 0 ρ φ`. -/
theorem circleMap_zero_re (ρ φ : ℝ) : (circleMap 0 ρ φ).re = ρ * Real.cos φ := by
  simp [circleMap, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- The imaginary part of `circleMap 0 ρ φ`. -/
theorem circleMap_zero_im (ρ φ : ℝ) : (circleMap 0 ρ φ).im = ρ * Real.sin φ := by
  simp [circleMap, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- The unit vector at angle `θ` has norm one. -/
theorem norm_circleMap_one (θ : ℝ) : ‖circleMap 0 1 θ‖ = 1 := by
  simp

/-- **Membership criterion for a half-plane at a point of a circle**: `c + ρ e^{iφ}` lies in the
half-plane at level `a` with normal `e^{iθ}` when `a < ρ·cos(φ − θ)`. -/
theorem circleMap_mem_halfPlane {c : ℂ} {a ρ φ θ : ℝ}
    (h : a < ρ * Real.cos (φ - θ)) : circleMap c ρ φ ∈ halfPlane c (circleMap 0 1 θ) a := by
  have hsub : circleMap c ρ φ - c = circleMap 0 ρ φ := circleMap_sub_center c ρ φ
  have hone : (circleMap 0 1 θ).re = Real.cos θ := by rw [circleMap_zero_re]; ring
  have hone' : (circleMap 0 1 θ).im = Real.sin θ := by rw [circleMap_zero_im]; ring
  have hexp : Real.cos θ * (ρ * Real.cos φ) + Real.sin θ * (ρ * Real.sin φ)
      = ρ * (Real.cos φ * Real.cos θ + Real.sin φ * Real.sin θ) := by ring
  change a < (circleMap 0 1 θ).re * (circleMap c ρ φ - c).re
    + (circleMap 0 1 θ).im * (circleMap c ρ φ - c).im
  rw [hsub, hone, hone', circleMap_zero_re, circleMap_zero_im, hexp]
  rw [Real.cos_sub] at h
  exact h

/-! ### The annular sector -/

/-- A point of the radial segment at angle `θ` is a point of a circle of intermediate radius, for
`r ≤ R`. -/
theorem exists_circleMap_of_mem_segment {c : ℂ} {r R θ : ℝ} (hrR : r ≤ R) {z : ℂ}
    (hz : z ∈ segment ℝ (circleMap c R θ) (circleMap c r θ)) :
    ∃ ρ ∈ Icc r R, z = circleMap c ρ θ := by
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := hz
  have h1 : u * r + v * r = r := by rw [← add_mul, huv, one_mul]
  have h2 : u * R + v * R = R := by rw [← add_mul, huv, one_mul]
  have h3 : u * r ≤ u * R := mul_le_mul_of_nonneg_left hrR hu
  have h4 : v * r ≤ v * R := mul_le_mul_of_nonneg_left hrR hv
  refine ⟨u * R + v * r, ⟨by linarith, by linarith⟩, ?_⟩
  have huv' : (u : ℂ) + (v : ℂ) = 1 := by exact_mod_cast huv
  simp only [circleMap, Complex.real_smul]
  push_cast
  linear_combination c * huv'

/-- The boundary of the annular sector `{r ≤ |z − c| ≤ R, θ₀ ≤ arg(z − c) ≤ θ₁}`, positively
oriented: the outer arc, the radial segment inwards at `θ₁`, the inner arc backwards, and the
radial segment outwards at `θ₀`. -/
def sectorPath (c : ℂ) (r R θ₀ θ₁ : ℝ) : Path (circleMap c R θ₀) (circleMap c R θ₀) :=
  ((Path.arc c R θ₀ θ₁).trans (Path.segment (circleMap c R θ₁) (circleMap c r θ₁))).trans
    ((Path.arc c r θ₀ θ₁).symm.trans (Path.segment (circleMap c r θ₀) (circleMap c R θ₀)))

/-- The sector boundary is a closed piecewise `C¹` path. -/
theorem isPwC1_sectorPath (c : ℂ) (r R θ₀ θ₁ : ℝ) : (sectorPath c r R θ₀ θ₁).IsPwC1 :=
  ((Path.isPwC1_arc c R θ₀ θ₁).trans (Path.isPwC1_segment _ _)).trans
    (((Path.isC1_arc c r θ₀ θ₁).symm).isPwC1.trans (Path.isPwC1_segment _ _))

/-- Every point of an arc of the sector lies in a set that contains all the sector's points. Here
`θ₀ ≤ θ₁` and the arc's radius lies in `[r, R]`. -/
theorem arc_mem_of_mem {c : ℂ} {ρ r R θ₀ θ₁ : ℝ} {V : Set ℂ} (hθ : θ₀ ≤ θ₁) (hρ : ρ ∈ Icc r R)
    (hmem : ∀ ρ' ∈ Icc r R, ∀ φ ∈ Icc θ₀ θ₁, circleMap c ρ' φ ∈ V) :
    ∀ t, Path.arc c ρ θ₀ θ₁ t ∈ V := by
  intro t
  obtain ⟨φ, hφ, hz⟩ := Path.range_arc_subset c ρ hθ (mem_range_self t)
  rw [← hz]
  exact hmem ρ hρ φ hφ

/-- Every point of a radial segment of the sector lies in a set that contains all the sector's
points. -/
theorem seg_mem_of_mem {c : ℂ} {r R θ₀ θ₁ φ : ℝ} {V : Set ℂ} (hrR : r ≤ R) (hφ : φ ∈ Icc θ₀ θ₁)
    (hmem : ∀ ρ' ∈ Icc r R, ∀ φ' ∈ Icc θ₀ θ₁, circleMap c ρ' φ' ∈ V) :
    (∀ t, Path.segment (circleMap c R φ) (circleMap c r φ) t ∈ V) ∧
      (∀ t, Path.segment (circleMap c r φ) (circleMap c R φ) t ∈ V) := by
  have key : ∀ z ∈ segment ℝ (circleMap c R φ) (circleMap c r φ), z ∈ V := by
    intro z hz
    obtain ⟨ρ, hρ, rfl⟩ := exists_circleMap_of_mem_segment hrR hz
    exact hmem ρ hρ φ hφ
  constructor
  · intro t
    refine key _ ?_
    rw [← Path.range_segment]
    exact mem_range_self t
  · intro t
    refine key _ ?_
    rw [← Path.range_segment, ← Path.symm_range, Path.segment_symm]
    exact mem_range_self t

omit [CompleteSpace E] in
/-- The four pieces of the sector boundary, as an identity between contour integrals. Only
continuity of `f` on a set containing the sector is needed. Here `r ≤ R` and `θ₀ ≤ θ₁`. -/
theorem contourIntegral_sectorPath {c : ℂ} {r R θ₀ θ₁ : ℝ} {V : Set ℂ} {f : ℂ → E}
    (hrR : r ≤ R) (hθ : θ₀ ≤ θ₁) (hf : ContinuousOn f V)
    (hmem : ∀ ρ ∈ Icc r R, ∀ φ ∈ Icc θ₀ θ₁, circleMap c ρ φ ∈ V) :
    contourIntegral (sectorPath c r R θ₀ θ₁) f
      = contourIntegral (Path.arc c R θ₀ θ₁) f
        + contourIntegral (Path.segment (circleMap c R θ₁) (circleMap c r θ₁)) f
        - contourIntegral (Path.arc c r θ₀ θ₁) f
        + contourIntegral (Path.segment (circleMap c r θ₀) (circleMap c R θ₀)) f := by
  have hrmem : r ∈ Icc r R := ⟨le_rfl, hrR⟩
  have hRmem : R ∈ Icc r R := ⟨hrR, le_rfl⟩
  have hθ₀ : θ₀ ∈ Icc θ₀ θ₁ := ⟨le_rfl, hθ⟩
  have hθ₁ : θ₁ ∈ Icc θ₀ θ₁ := ⟨hθ, le_rfl⟩
  have hA : ∀ t, Path.arc c R θ₀ θ₁ t ∈ V := arc_mem_of_mem hθ hRmem hmem
  have hC : ∀ t, Path.arc c r θ₀ θ₁ t ∈ V := arc_mem_of_mem hθ hrmem hmem
  have hB := (seg_mem_of_mem hrR hθ₁ hmem).1
  have hD := (seg_mem_of_mem hrR hθ₀ hmem).2
  have hiA : ContourIntegrable (Path.arc c R θ₀ θ₁) f :=
    ContourIntegrable.of_isPwC1 hf (Path.isPwC1_arc c R θ₀ θ₁) hA
  have hiC : ContourIntegrable (Path.arc c r θ₀ θ₁) f :=
    ContourIntegrable.of_isPwC1 hf (Path.isPwC1_arc c r θ₀ θ₁) hC
  have hiB : ContourIntegrable (Path.segment (circleMap c R θ₁) (circleMap c r θ₁)) f :=
    ContourIntegrable.of_isPwC1 hf (Path.isPwC1_segment _ _) hB
  have hiD : ContourIntegrable (Path.segment (circleMap c r θ₀) (circleMap c R θ₀)) f :=
    ContourIntegrable.of_isPwC1 hf (Path.isPwC1_segment _ _) hD
  rw [sectorPath, contourIntegral_trans (hiA.trans hiB) (hiC.symm.trans hiD),
    contourIntegral_trans hiA hiB, contourIntegral_trans hiC.symm hiD, contourIntegral_symm]
  abel

/-- Every point of the sector boundary lies in a set containing the closed sector. Here `r ≤ R` and
`θ₀ ≤ θ₁`. -/
theorem sectorPath_mem_of_mem {c : ℂ} {r R θ₀ θ₁ : ℝ} {V : Set ℂ} (hrR : r ≤ R) (hθ : θ₀ ≤ θ₁)
    (hmem : ∀ ρ ∈ Icc r R, ∀ φ ∈ Icc θ₀ θ₁, circleMap c ρ φ ∈ V) :
    ∀ t, sectorPath c r R θ₀ θ₁ t ∈ V := by
  have hA : ∀ t, Path.arc c R θ₀ θ₁ t ∈ V := arc_mem_of_mem hθ ⟨hrR, le_rfl⟩ hmem
  have hC : ∀ t, Path.arc c r θ₀ θ₁ t ∈ V := arc_mem_of_mem hθ ⟨le_rfl, hrR⟩ hmem
  have hB := (seg_mem_of_mem hrR ⟨hθ, le_rfl⟩ hmem).1
  have hD := (seg_mem_of_mem hrR ⟨le_rfl, hθ⟩ hmem).2
  intro t
  have hmemr : (sectorPath c r R θ₀ θ₁) t ∈
      (range (Path.arc c R θ₀ θ₁) ∪ range (Path.segment (circleMap c R θ₁) (circleMap c r θ₁)))
      ∪ (range (Path.arc c r θ₀ θ₁).symm ∪
          range (Path.segment (circleMap c r θ₀) (circleMap c R θ₀))) := by
    rw [← Path.trans_range, ← Path.trans_range, ← Path.trans_range]
    exact mem_range_self t
  rcases hmemr with (⟨s, hs⟩ | ⟨s, hs⟩) | (⟨s, hs⟩ | ⟨s, hs⟩)
  · rw [← hs]; exact hA s
  · rw [← hs]; exact hB s
  · rw [← hs]
    have hmem' : (Path.arc c r θ₀ θ₁).symm s ∈ range (Path.arc c r θ₀ θ₁).symm := mem_range_self s
    rw [Path.symm_range] at hmem'
    obtain ⟨s', hs'⟩ := hmem'
    rw [← hs']
    exact hC s'
  · rw [← hs]; exact hD s

/-- **Cauchy's theorem on an annular sector.** If a set `V` is open and convex, contains every
point `circleMap c ρ φ` of the closed sector, and `f` is holomorphic on it, then the four
contributions to the sector's boundary integral cancel.

The sector's geometry enters only through `hmem`; `Complex.sectorNbhd` supplies it for a sector
of angular width less than `π` whose radii are bounded away from `c`. -/
theorem sector_identity {c : ℂ} {r R θ₀ θ₁ : ℝ} {V : Set ℂ} {f : ℂ → E} (hrR : r ≤ R)
    (hθ : θ₀ ≤ θ₁) (hV : Convex ℝ V) (hVo : IsOpen V) (hf : DifferentiableOn ℂ f V)
    (hmem : ∀ ρ ∈ Icc r R, ∀ φ ∈ Icc θ₀ θ₁, circleMap c ρ φ ∈ V) :
    contourIntegral (Path.arc c R θ₀ θ₁) f
        + contourIntegral (Path.segment (circleMap c R θ₁) (circleMap c r θ₁)) f
        - contourIntegral (Path.arc c r θ₀ θ₁) f
        + contourIntegral (Path.segment (circleMap c r θ₀) (circleMap c R θ₀)) f = 0 := by
  rw [← contourIntegral_sectorPath hrR hθ hf.continuousOn hmem]
  exact contourIntegral_eq_zero_of_convex hV hVo hf (isPwC1_sectorPath c r R θ₀ θ₁)
    (sectorPath_mem_of_mem hrR hθ hmem)

/-! ### The telescoping subdivision -/

/-- The `k`-th angle of the `n`-fold subdivision of `[α, β]`. JUNK VALUE: `α` at `n = 0`. -/
def subAngle (α β : ℝ) (n k : ℕ) : ℝ := α + k * ((β - α) / n)

/-- The subdivision starts at `α`. -/
@[simp]
theorem subAngle_zero (α β : ℝ) (n : ℕ) : subAngle α β n 0 = α := by simp [subAngle]

/-- The subdivision ends at `β`, when `0 < n`. -/
theorem subAngle_self (α β : ℝ) {n : ℕ} (hn : 0 < n) : subAngle α β n n = β := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  unfold subAngle
  field_simp
  ring

/-- The subdivision is increasing when `α ≤ β` and `0 < n`. -/
theorem subAngle_le_subAngle {α β : ℝ} (hαβ : α ≤ β) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    subAngle α β n k ≤ subAngle α β n (k + 1) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h : 0 ≤ (β - α) / n := by positivity
  simp only [subAngle]
  push_cast
  nlinarith

omit [CompleteSpace E] in
/-- Adjacent arcs of a subdivision add up to the whole arc. Here `0 < n` and the angular integrand
of `f` is interval integrable on every piece. -/
theorem sum_contourIntegral_arc {c : ℂ} {ρ α β : ℝ} {f : ℂ → E} {n : ℕ}
    (hint : ∀ k < n, IntervalIntegrable
      (fun θ ↦ deriv (circleMap c ρ) θ • f (circleMap c ρ θ)) volume
      (subAngle α β n k) (subAngle α β n (k + 1))) (hn : 0 < n) :
    ∑ k ∈ Finset.range n,
        contourIntegral (Path.arc c ρ (subAngle α β n k) (subAngle α β n (k + 1))) f
      = contourIntegral (Path.arc c ρ α β) f := by
  simp only [contourIntegral_arc]
  rw [intervalIntegral.sum_integral_adjacent_intervals hint, subAngle_zero,
    subAngle_self α β hn]


/-- **The telescoping deformation.** Subdivide `[α, β]` into `n` angular pieces, each carrying its
own open convex neighbourhood `V k` on which `f` is holomorphic and which contains the closed
sub-sector. The radial segments interior to the subdivision each occur once forwards and once
backwards, so they cancel, leaving the outer arc, the inner arc and the two extreme radial segments.
Here `0 < n`, `r ≤ R` and `α ≤ β`.
-/
theorem contourIntegral_arc_sub_arc {c : ℂ} {r R α β : ℝ} {f : ℂ → E} {n : ℕ} (hn : 0 < n)
    (hrR : r ≤ R)
    (hαβ : α ≤ β) (V : ℕ → Set ℂ) (hVc : ∀ k, Convex ℝ (V k)) (hVo : ∀ k, IsOpen (V k))
    (hVf : ∀ k, DifferentiableOn ℂ f (V k))
    (hmem : ∀ k < n, ∀ ρ ∈ Icc r R, ∀ φ ∈ Icc (subAngle α β n k) (subAngle α β n (k + 1)),
      circleMap c ρ φ ∈ V k) :
    contourIntegral (Path.arc c R α β) f - contourIntegral (Path.arc c r α β) f
      = contourIntegral (Path.segment (circleMap c R α) (circleMap c r α)) f
        - contourIntegral (Path.segment (circleMap c R β) (circleMap c r β)) f := by
  have hle : ∀ k, subAngle α β n k ≤ subAngle α β n (k + 1) := subAngle_le_subAngle hαβ hn
  -- integrability of the angular integrand on each piece, at either radius
  have hint : ∀ ρ ∈ Icc r R, ∀ k < n, IntervalIntegrable
      (fun θ' ↦ deriv (circleMap c ρ) θ' • f (circleMap c ρ θ')) volume
      (subAngle α β n k) (subAngle α β n (k + 1)) := by
    intro ρ hρ k hk
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (hle k)]
    refine ContinuousOn.smul ?_ ?_
    · have hcont : ContinuousOn (fun θ' : ℝ ↦ circleMap 0 ρ θ' * Complex.I)
          (Icc (subAngle α β n k) (subAngle α β n (k + 1))) :=
        (by unfold circleMap; fun_prop : Continuous fun θ' : ℝ ↦
          circleMap 0 ρ θ' * Complex.I).continuousOn
      exact hcont.congr fun θ' _ ↦ deriv_circleMap c ρ θ'
    · refine (hVf k).continuousOn.comp ?_ ?_
      · exact (by unfold circleMap; fun_prop :
          Continuous fun θ' : ℝ ↦ circleMap c ρ θ').continuousOn
      · exact fun φ hφ ↦ hmem k hk ρ hρ φ hφ
  -- the per-sector identity, rearranged
  have hstep : ∀ k < n,
      contourIntegral (Path.arc c R (subAngle α β n k) (subAngle α β n (k + 1))) f
          - contourIntegral (Path.arc c r (subAngle α β n k) (subAngle α β n (k + 1))) f
        = contourIntegral (Path.segment (circleMap c R (subAngle α β n k))
            (circleMap c r (subAngle α β n k))) f
          - contourIntegral (Path.segment (circleMap c R (subAngle α β n (k + 1)))
            (circleMap c r (subAngle α β n (k + 1)))) f := by
    intro k hk
    have hid := sector_identity (c := c) (r := r) (R := R) (f := f) hrR (hle k) (hVc k) (hVo k)
      (hVf k) (hmem k hk)
    have hrev : contourIntegral (Path.segment (circleMap c r (subAngle α β n k))
        (circleMap c R (subAngle α β n k))) f
        = -contourIntegral (Path.segment (circleMap c R (subAngle α β n k))
            (circleMap c r (subAngle α β n k))) f := by
      rw [← Path.segment_symm, contourIntegral_symm]
    rw [hrev] at hid
    rw [← sub_eq_zero, ← hid]
    abel
  have hsum := Finset.sum_range_sub' (fun k ↦ contourIntegral (Path.segment
    (circleMap c R (subAngle α β n k)) (circleMap c r (subAngle α β n k))) f) n
  have hL : ∑ k ∈ Finset.range n,
      (contourIntegral (Path.arc c R (subAngle α β n k) (subAngle α β n (k + 1))) f
        - contourIntegral (Path.arc c r (subAngle α β n k) (subAngle α β n (k + 1))) f)
      = contourIntegral (Path.segment (circleMap c R α) (circleMap c r α)) f
        - contourIntegral (Path.segment (circleMap c R β) (circleMap c r β)) f := by
    rw [Finset.sum_congr rfl fun k hk ↦ hstep k (Finset.mem_range.mp hk), hsum, subAngle_zero,
      subAngle_self α β hn]
  rw [Finset.sum_sub_distrib, sum_contourIntegral_arc (hint R ⟨hrR, le_rfl⟩) hn,
    sum_contourIntegral_arc (hint r ⟨le_rfl, hrR⟩) hn] at hL
  exact hL

/-! ### The concentric-circle deformation, by subdivision -/

/-- **A fine enough subdivision exists**: for `r₂ < r` some `n ≥ 3` has `r₂ < r·cos(π/n)`. -/
theorem exists_fine_subdivision {r₂ r : ℝ} (h₂r : r₂ < r) :
    ∃ n : ℕ, 3 ≤ n ∧ r₂ < r * Real.cos (Real.pi / n) := by
  have htend : Filter.Tendsto (fun n : ℕ ↦ r * Real.cos (Real.pi / n)) Filter.atTop (𝓝 r) := by
    have h0 : Filter.Tendsto (fun n : ℕ ↦ Real.pi / n) Filter.atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat Real.pi
    have h1 : Filter.Tendsto (fun n : ℕ ↦ Real.cos (Real.pi / n)) Filter.atTop (𝓝 1) := by
      simpa [Function.comp_def] using (Real.continuous_cos.tendsto 0).comp h0
    simpa using h1.const_mul r
  have hev : ∀ᶠ n : ℕ in Filter.atTop, r₂ < r * Real.cos (Real.pi / n) :=
    htend.eventually (eventually_gt_nhds h₂r)
  obtain ⟨n, hn1, hn2⟩ := (hev.and (Filter.eventually_ge_atTop 3)).exists
  exact ⟨n, hn2, hn1⟩

/-- The half-plane–ball neighbourhood of the `k`-th sub-sector. -/
def sectorNbhd (c : ℂ) (r₂ R₂ α β : ℝ) (n k : ℕ) : Set ℂ :=
  halfPlane c (circleMap 0 1 ((subAngle α β n k + subAngle α β n (k + 1)) / 2)) r₂ ∩ ball c R₂

/-- The neighbourhood is open. -/
theorem isOpen_sectorNbhd (c : ℂ) (r₂ R₂ α β : ℝ) (n k : ℕ) :
    IsOpen (sectorNbhd c r₂ R₂ α β n k) :=
  (isOpen_halfPlane _ _ _).inter isOpen_ball

/-- The neighbourhood is convex. -/
theorem convex_sectorNbhd (c : ℂ) (r₂ R₂ α β : ℝ) (n k : ℕ) :
    Convex ℝ (sectorNbhd c r₂ R₂ α β n k) :=
  (convex_halfPlane _ _ _).inter (convex_ball _ _)

/-- The neighbourhood sits inside the open annulus `r₂ < |z − c| < R₂`. -/
theorem sectorNbhd_subset (c : ℂ) (r₂ R₂ α β : ℝ) (n k : ℕ) :
    sectorNbhd c r₂ R₂ α β n k ⊆ {z : ℂ | r₂ < ‖z - c‖} ∩ ball c R₂ := by
  rintro z ⟨hz₁, hz₂⟩
  exact ⟨halfPlane_subset_norm (norm_circleMap_one _) hz₁, hz₂⟩

/-- **The concentric-circle deformation, proved by angular subdivision.** If `f` is holomorphic on
the open annulus `r₂ < |z − c| < R₂` and `0 ≤ r₂ < r ≤ R < R₂`, the two circles carry the same
integral. This is a proof of the annulus case of Cauchy's theorem by angular subdivision,
independent of Mathlib's proof of the same statement. -/
theorem contourIntegral_circle_eq_of_annulus' {c : ℂ} {r R r₂ R₂ : ℝ} {f : ℂ → E}
    (hr₂ : 0 ≤ r₂) (h₂r : r₂ < r) (hrR : r ≤ R) (hR₂ : R < R₂)
    (hf : DifferentiableOn ℂ f ({z : ℂ | r₂ < ‖z - c‖} ∩ ball c R₂)) :
    (∮ z in C(c, R), f z) = ∮ z in C(c, r), f z := by
  obtain ⟨n, hn3, hcos⟩ := exists_fine_subdivision h₂r
  have hn : 0 < n := by omega
  have hrpos : 0 < r := lt_of_le_of_lt hr₂ h₂r
  have hcospos : 0 < Real.cos (Real.pi / n) := by nlinarith
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hd : (2 * Real.pi - 0) / n / 2 = Real.pi / n := by field_simp; ring
  have hmem : ∀ k < n, ∀ ρ ∈ Icc r R, ∀ φ ∈ Icc (subAngle 0 (2 * Real.pi) n k)
      (subAngle 0 (2 * Real.pi) n (k + 1)),
      circleMap c ρ φ ∈ sectorNbhd c r₂ R₂ 0 (2 * Real.pi) n k := by
    intro k _ ρ hρ φ hφ
    have hρ0 : 0 < ρ := lt_of_lt_of_le hrpos hρ.1
    constructor
    · -- the half-plane
      refine circleMap_mem_halfPlane ?_
      set m : ℝ := (subAngle 0 (2 * Real.pi) n k + subAngle 0 (2 * Real.pi) n (k + 1)) / 2 with hm
      have hdiff : subAngle 0 (2 * Real.pi) n (k + 1) - subAngle 0 (2 * Real.pi) n k
          = 2 * Real.pi / n := by
        simp only [subAngle]
        push_cast
        ring
      have habs : |φ - m| ≤ Real.pi / n := by
        set d : ℝ := 2 * Real.pi / n with hdef
        have hsk : subAngle 0 (2 * Real.pi) n k = (k : ℝ) * d := by
          simp only [subAngle, hdef]; ring
        have hsk1 : subAngle 0 (2 * Real.pi) n (k + 1) = (k : ℝ) * d + d := by
          simp only [subAngle, hdef]; push_cast; ring
        have hmv : m = (k : ℝ) * d + d / 2 := by rw [hm, hsk, hsk1]; ring
        have hpi : Real.pi / n = d / 2 := by rw [hdef]; ring
        have h1 : (k : ℝ) * d ≤ φ := hsk ▸ hφ.1
        have h2 : φ ≤ (k : ℝ) * d + d := hsk1 ▸ hφ.2
        rw [abs_le, hmv, hpi]
        constructor <;> linarith
      have hcmp : Real.cos (Real.pi / n) ≤ Real.cos (φ - m) := by
        rw [← Real.cos_abs (φ - m)]
        refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) ?_ habs
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have : Real.pi / n ≤ Real.pi := by
          rw [div_le_iff₀ hnR]
          nlinarith [Real.pi_pos]
        exact this
      nlinarith [hρ.1, hcmp, hcospos, hcos]
    · -- the ball
      rw [mem_ball, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hρ0]
      exact lt_of_le_of_lt hρ.2 hR₂
  have hmain := contourIntegral_arc_sub_arc (c := c) (r := r) (R := R) (f := f) hn hrR
    (by positivity : (0:ℝ) ≤ 2 * Real.pi) (sectorNbhd c r₂ R₂ 0 (2 * Real.pi) n)
    (fun k ↦ convex_sectorNbhd _ _ _ _ _ _ _) (fun k ↦ isOpen_sectorNbhd _ _ _ _ _ _ _)
    (fun k ↦ hf.mono (sectorNbhd_subset _ _ _ _ _ _ _)) hmem
  have hper : ∀ ρ : ℝ, circleMap c ρ (2 * Real.pi) = circleMap c ρ 0 := by
    intro ρ
    simpa using (periodic_circleMap c ρ) 0
  have hseg : contourIntegral (Path.segment (circleMap c R (2 * Real.pi))
      (circleMap c r (2 * Real.pi))) f
      = contourIntegral (Path.segment (circleMap c R 0) (circleMap c r 0)) f := by
    rw [← Path.cast_segment (hper R) (hper r)]
    exact curveIntegral_cast _ _ _ _
  rw [hseg, sub_self] at hmain
  rw [← contourIntegral_arc_full c R f, ← contourIntegral_arc_full c r f]
  exact sub_eq_zero.mp hmain

/-! ### The keyhole -/

/-- The slit: the ray `{x : x ≥ 1}` on the positive real axis, which a Δ-domain removes. -/
def slitRay : Set ℂ := {z : ℂ | z.im = 0 ∧ 1 ≤ z.re}

/-- The slit annulus `{r₂ < |z| < R₂} ∖ [1, ∞)`, the domain of the keyhole deformation. -/
def slitAnnulus (r₂ R₂ : ℝ) : Set ℂ := ({z : ℂ | r₂ < ‖z‖} ∩ ball 0 R₂) \ slitRay

/-- **The keyhole contour**: the boundary of the annular sector of radii `r ≤ R` running from
angle `δ` to angle `2π − δ` — an outer arc, a radial segment inwards, an inner arc traversed
backwards, and a radial segment outwards, with a wedge of angle `2δ` left open along the
slit. -/
def keyholePath (r R δ : ℝ) : Path (circleMap 0 R δ) (circleMap 0 R δ) :=
  sectorPath 0 r R δ (2 * Real.pi - δ)

/-- The keyhole contour is a closed piecewise `C¹` path. -/
theorem isPwC1_keyholePath (r R δ : ℝ) : (keyholePath r R δ).IsPwC1 :=
  isPwC1_sectorPath 0 r R δ (2 * Real.pi - δ)

/-- The angle of the extra half-plane used to keep the `k`-th sub-sector off the slit: the
mid-angle, clamped into `[π/2, 3π/2]`. Clamping is what makes the half-plane avoid the slit —
its normal then has non-positive real part — while still containing the sub-sector. -/
def keyAngle (δ : ℝ) (n k : ℕ) : ℝ :=
  max (Real.pi / 2) (min (3 * Real.pi / 2)
    ((subAngle δ (2 * Real.pi - δ) n k + subAngle δ (2 * Real.pi - δ) n (k + 1)) / 2))

/-- The clamped angle lies in `[π/2, 3π/2]`. -/
theorem keyAngle_mem (δ : ℝ) (n k : ℕ) :
    Real.pi / 2 ≤ keyAngle δ n k ∧ keyAngle δ n k ≤ 3 * Real.pi / 2 := by
  constructor
  · exact le_max_left _ _
  · refine max_le ?_ (min_le_left _ _)
    nlinarith [Real.pi_pos]

/-- The cosine of the clamped angle `keyAngle δ n k` is non-positive. -/
theorem cos_keyAngle_nonpos (δ : ℝ) (n k : ℕ) : Real.cos (keyAngle δ n k) ≤ 0 := by
  obtain ⟨h1, h2⟩ := keyAngle_mem δ n k
  refine Real.cos_nonpos_of_pi_div_two_le_of_le h1 ?_
  nlinarith [Real.pi_pos]

/-- The neighbourhood of the `k`-th sub-sector of the keyhole. -/
def keyholeNbhd (r₂ R₂ δ : ℝ) (n k : ℕ) : Set ℂ :=
  sectorNbhd 0 r₂ R₂ δ (2 * Real.pi - δ) n k ∩
    halfPlane 0 (circleMap 0 1 (keyAngle δ n k)) 0

/-- The neighbourhood is open. -/
theorem isOpen_keyholeNbhd (r₂ R₂ δ : ℝ) (n k : ℕ) : IsOpen (keyholeNbhd r₂ R₂ δ n k) :=
  (isOpen_sectorNbhd _ _ _ _ _ _ _).inter (isOpen_halfPlane _ _ _)

/-- The neighbourhood is convex. -/
theorem convex_keyholeNbhd (r₂ R₂ δ : ℝ) (n k : ℕ) : Convex ℝ (keyholeNbhd r₂ R₂ δ n k) :=
  (convex_sectorNbhd _ _ _ _ _ _ _).inter (convex_halfPlane _ _ _)

/-- **The neighbourhood misses the slit.** Its extra half-plane has a normal with non-positive
real part, and every point of the slit has real part at least `1`. -/
theorem keyholeNbhd_subset (r₂ R₂ δ : ℝ) (n k : ℕ) :
    keyholeNbhd r₂ R₂ δ n k ⊆ slitAnnulus r₂ R₂ := by
  rintro z ⟨hz₁, hz₂⟩
  refine ⟨?_, ?_⟩
  · simpa using sectorNbhd_subset 0 r₂ R₂ δ (2 * Real.pi - δ) n k hz₁
  rintro ⟨him, hre⟩
  have hcos : (circleMap 0 1 (keyAngle δ n k)).re = Real.cos (keyAngle δ n k) := by
    rw [circleMap_zero_re]; ring
  have hsin : (circleMap 0 1 (keyAngle δ n k)).im = Real.sin (keyAngle δ n k) := by
    rw [circleMap_zero_im]; ring
  have hlt : 0 < (circleMap 0 1 (keyAngle δ n k)).re * (z - 0).re
      + (circleMap 0 1 (keyAngle δ n k)).im * (z - 0).im := hz₂
  rw [hcos, hsin] at hlt
  simp only [sub_zero, him, mul_zero, add_zero] at hlt
  nlinarith [cos_keyAngle_nonpos δ n k, hre]

/-- A point of a sub-sector is within half the sub-sector's angular width of its mid-angle.
Pure arithmetic on the subdivision, used in `Complex.circleMap_mem_sectorNbhd`. -/
theorem abs_sub_subAngle_mid_le {α β φ : ℝ} {n k : ℕ}
    (hφ : φ ∈ Icc (subAngle α β n k) (subAngle α β n (k + 1))) :
    |φ - (subAngle α β n k + subAngle α β n (k + 1)) / 2| ≤ (β - α) / (2 * n) := by
  have hsk1 : subAngle α β n (k + 1) = subAngle α β n k + (β - α) / n := by
    simp only [subAngle]; push_cast; ring
  have hhalf : (β - α) / (2 * n) = (β - α) / n / 2 := by ring
  have h1 : subAngle α β n k ≤ φ := hφ.1
  have h2 : φ ≤ subAngle α β n k + (β - α) / n := hsk1 ▸ hφ.2
  rw [abs_le, hsk1, hhalf]
  constructor <;> linarith

/-- The scalar step of `Complex.circleMap_mem_sectorNbhd`: a radius `ρ ≥ r` times a cosine
`cos x ≥ cos h` exceeds `r₂`, when `0 ≤ r₂`, `0 < r` and `r₂ < r·cos h`. -/
theorem lt_mul_cos_of_cos_le {r₂ r ρ h x : ℝ} (hr₂ : 0 ≤ r₂) (h0r : 0 < r) (hrρ : r ≤ ρ)
    (hcos : r₂ < r * Real.cos h) (hcmp : Real.cos h ≤ Real.cos x) : r₂ < ρ * Real.cos x := by
  have hcospos : 0 < Real.cos h := by nlinarith
  nlinarith

/-- **Membership criterion for the `k`-th sub-sector neighbourhood.** Here `0 ≤ r₂`,
`0 < r ≤ ρ < R₂`, the angle `φ` lies in the `k`-th piece, the half-width `(β − α)/(2n)` is at most
`π`, and `r₂ < r·cos((β − α)/(2n))`. -/
theorem circleMap_mem_sectorNbhd {c : ℂ} {r₂ R₂ r α β ρ φ : ℝ} {n k : ℕ}
    (hr₂ : 0 ≤ r₂) (h0r : 0 < r) (hrρ : r ≤ ρ) (hρR : ρ < R₂)
    (hφ : φ ∈ Icc (subAngle α β n k) (subAngle α β n (k + 1)))
    (hhw : (β - α) / (2 * n) ≤ Real.pi)
    (hcos : r₂ < r * Real.cos ((β - α) / (2 * n))) :
    circleMap c ρ φ ∈ sectorNbhd c r₂ R₂ α β n k := by
  have hρ0 : 0 < ρ := lt_of_lt_of_le h0r hrρ
  have habs := abs_sub_subAngle_mid_le hφ
  have hcmp : Real.cos ((β - α) / (2 * n))
      ≤ Real.cos (φ - (subAngle α β n k + subAngle α β n (k + 1)) / 2) := by
    rw [← Real.cos_abs (φ - _)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hhw habs
  refine ⟨circleMap_mem_halfPlane (lt_mul_cos_of_cos_le hr₂ h0r hrρ hcos hcmp), ?_⟩
  rw [mem_ball, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hρ0]
  exact hρR

/-- The keyhole's own sector lies in the slit annulus: the only angle in `[δ, 2π − δ]` with zero
sine is `π`, and there the real part is negative, so the slit is missed. Here `0 ≤ r₂ < ρ < R₂`,
`0 < δ` and `δ ≤ φ ≤ 2π − δ`. -/
theorem circleMap_mem_slitAnnulus {r₂ R₂ ρ φ δ : ℝ} (hr₂ : 0 ≤ r₂) (hr : r₂ < ρ) (hR : ρ < R₂)
    (hδ : 0 < δ) (h₁ : δ ≤ φ) (h₂ : φ ≤ 2 * Real.pi - δ) :
    circleMap 0 ρ φ ∈ slitAnnulus r₂ R₂ := by
  have hρ0 : 0 < ρ := lt_of_le_of_lt hr₂ hr
  have hnorm : ‖circleMap 0 ρ φ‖ = ρ := by
    rw [norm_circleMap_zero, abs_of_pos hρ0]
  refine ⟨⟨show r₂ < ‖circleMap 0 ρ φ‖ by rw [hnorm]; exact hr, ?_⟩, ?_⟩
  · rw [mem_ball, dist_eq_norm, sub_zero, hnorm]
    exact hR
  · rintro ⟨him, hre⟩
    rw [circleMap_zero_im] at him
    have hsin : Real.sin φ = 0 := by
      rcases mul_eq_zero.mp him with h | h
      · exact absurd h hρ0.ne'
      · exact h
    have hshift : Real.sin (φ - Real.pi) = 0 := by
      rw [Real.sin_sub_pi, hsin, neg_zero]
    have hφπ : φ - Real.pi = 0 := by
      refine (Real.sin_eq_zero_iff_of_lt_of_lt ?_ ?_).mp hshift
      · linarith
      · linarith
    have hφ : φ = Real.pi := by linarith
    rw [circleMap_zero_re, hφ, Real.cos_pi] at hre
    nlinarith [hρ0]

/-- **Membership of the `k`-th keyhole sub-sector in its convex neighbourhood**, used in
`Complex.contourIntegral_keyholePath_eq_zero`. The three cases are the sub-sector lying in the upper
half-plane, straddling the angle `π`, and lying in the lower half-plane. Here `0 < n`, `0 ≤ r₂`,
`0 < r`, `R < R₂`, `0 < δ < π`, the half-width `(π − δ)/n` is at most `π/3`, and
`r₂ < r·cos((π − δ)/n)`. -/
theorem circleMap_mem_keyholeNbhd {r₂ R₂ r R δ : ℝ} {n : ℕ} (hn : 0 < n) (hr₂ : 0 ≤ r₂)
    (h0r : 0 < r) (hR₂ : R < R₂) (hδ : 0 < δ) (hδπ : δ < Real.pi)
    (hhwsmall : (Real.pi - δ) / n ≤ Real.pi / 3)
    (hcos' : r₂ < r * Real.cos ((Real.pi - δ) / n)) :
    ∀ k < n, ∀ ρ ∈ Icc r R, ∀ φ ∈ Icc (subAngle δ (2 * Real.pi - δ) n k)
      (subAngle δ (2 * Real.pi - δ) n (k + 1)), circleMap 0 ρ φ ∈ keyholeNbhd r₂ R₂ δ n k := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hhw : (2 * Real.pi - δ - δ) / (2 * n) = (Real.pi - δ) / n := by field_simp; ring
  have hhwpi : (Real.pi - δ) / n ≤ Real.pi := hhwsmall.trans (by linarith [Real.pi_pos])
  intro k _ ρ hρ φ hφ
  have hρ0 : 0 < ρ := lt_of_lt_of_le h0r hρ.1
  have hsector : circleMap 0 ρ φ ∈ sectorNbhd 0 r₂ R₂ δ (2 * Real.pi - δ) n k := by
    refine circleMap_mem_sectorNbhd hr₂ h0r hρ.1 (lt_of_le_of_lt hρ.2 hR₂) hφ ?_ ?_
    · rw [hhw]; exact hhwpi
    · rw [hhw]; exact hcos'
  refine ⟨hsector, ?_⟩
  -- the extra half-plane
  set m : ℝ := (subAngle δ (2 * Real.pi - δ) n k + subAngle δ (2 * Real.pi - δ) n (k + 1)) / 2
    with hm
  set d : ℝ := (2 * Real.pi - δ - δ) / n with hdef
  have hsk : subAngle δ (2 * Real.pi - δ) n k = δ + (k : ℝ) * d := rfl
  have hsk1 : subAngle δ (2 * Real.pi - δ) n (k + 1) = δ + (k : ℝ) * d + d := by
    simp only [subAngle, hdef]; push_cast; ring
  have hmv : m = δ + (k : ℝ) * d + d / 2 := by rw [hm, hsk, hsk1]; ring
  have hd2 : d / 2 = (Real.pi - δ) / n := by rw [hdef]; field_simp; ring
  have h1 : δ + (k : ℝ) * d ≤ φ := hsk ▸ hφ.1
  have h2 : φ ≤ δ + (k : ℝ) * d + d := hsk1 ▸ hφ.2
  have habs : |φ - m| ≤ (Real.pi - δ) / n := by
    rw [abs_le, hmv, ← hd2]
    constructor <;> linarith
  have habs' := abs_le.mp habs
  have hd0 : (0 : ℝ) ≤ d := by
    rw [hdef]
    exact div_nonneg (by linarith) hnR.le
  have hφlo : δ ≤ φ := by
    have hkd : (0 : ℝ) ≤ (k : ℝ) * d := mul_nonneg (Nat.cast_nonneg k) hd0
    linarith
  have hφhi : φ ≤ 2 * Real.pi - δ := by
    have hkn : ((k : ℝ) + 1) * d ≤ (n : ℝ) * d := by
      have hk : ((k : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt ‹k < n›
      nlinarith
    have hnd : (n : ℝ) * d = 2 * Real.pi - δ - δ := by rw [hdef]; field_simp
    nlinarith
  have hkey : 0 < ρ * Real.cos (φ - keyAngle δ n k) := by
    rcases lt_or_ge m (Real.pi / 2) with hcase | hcase
    · -- the sub-sector is in the upper half-plane
      have hw : keyAngle δ n k = Real.pi / 2 := by
        rw [keyAngle, ← hm, min_eq_right (by linarith [Real.pi_pos] : m ≤ 3 * Real.pi / 2),
          max_eq_left hcase.le]
      rw [hw, Real.cos_sub_pi_div_two]
      have hlt : φ < Real.pi := by linarith [Real.pi_pos, habs'.2, hhwsmall]
      exact mul_pos hρ0 (Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le hδ hφlo) hlt)
    · rcases le_or_gt m (3 * Real.pi / 2) with hcase2 | hcase2
      · -- the clamped angle is the mid-angle itself
        have hw : keyAngle δ n k = m := by
          rw [keyAngle, ← hm, min_eq_right hcase2, max_eq_right hcase]
        rw [hw]
        have := hsector.1
        have hval : r₂ < ρ * Real.cos (φ - m) := by
          have hmm : (subAngle δ (2 * Real.pi - δ) n k
            + subAngle δ (2 * Real.pi - δ) n (k + 1)) / 2 = m := hm.symm
          have hcrit := this
          rw [halfPlane, mem_ofPred_eq] at hcrit
          have hre : (circleMap 0 1 ((subAngle δ (2 * Real.pi - δ) n k
              + subAngle δ (2 * Real.pi - δ) n (k + 1)) / 2)).re = Real.cos m := by
            rw [circleMap_zero_re, hmm]; ring
          have him : (circleMap 0 1 ((subAngle δ (2 * Real.pi - δ) n k
              + subAngle δ (2 * Real.pi - δ) n (k + 1)) / 2)).im = Real.sin m := by
            rw [circleMap_zero_im, hmm]; ring
          rw [hre, him, sub_zero, circleMap_zero_re, circleMap_zero_im] at hcrit
          have hexp : Real.cos m * (ρ * Real.cos φ) + Real.sin m * (ρ * Real.sin φ)
              = ρ * Real.cos (φ - m) := by rw [Real.cos_sub]; ring
          rw [hexp] at hcrit
          exact hcrit
        linarith
      · -- the sub-sector is in the lower half-plane
        have hw : keyAngle δ n k = 3 * Real.pi / 2 := by
          rw [keyAngle, ← hm, min_eq_left hcase2.le,
            max_eq_right (by linarith [Real.pi_pos] : Real.pi / 2 ≤ 3 * Real.pi / 2)]
        have hc32 : Real.cos (3 * Real.pi / 2) = 0 := by
          have he : (3 * Real.pi / 2) = Real.pi + Real.pi / 2 := by ring
          rw [he, Real.cos_add, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two,
            Real.sin_pi_div_two]
          ring
        have hs32 : Real.sin (3 * Real.pi / 2) = -1 := by
          have he : (3 * Real.pi / 2) = Real.pi + Real.pi / 2 := by ring
          rw [he, Real.sin_add, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two,
            Real.sin_pi_div_two]
          ring
        have hcosw : Real.cos (φ - 3 * Real.pi / 2) = -Real.sin φ := by
          rw [Real.cos_sub, hc32, hs32]; ring
        rw [hw, hcosw]
        have hgt : Real.pi < φ := by linarith [Real.pi_pos, habs'.1, hhwsmall]
        have hlt : φ < 2 * Real.pi := by linarith
        have hsinneg : Real.sin φ < 0 := by
          have hpos : 0 < Real.sin (φ - Real.pi) :=
            Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
          rw [Real.sin_sub_pi] at hpos
          linarith
        nlinarith [hρ0, hsinneg]
  exact circleMap_mem_halfPlane hkey

/-- **The keyhole deformation.** If `f` is holomorphic on the slit annulus
`{r₂ < |z| < R₂} ∖ [1, ∞)` with `0 ≤ r₂ < r ≤ R < R₂`, and the gap angle `δ` satisfies `0 < δ < π`,
then its integral around the keyhole contour vanishes: the outer arc is deformed onto the inner arc,
the two radial segments accounting for the difference.

In a Δ-domain singularity analysis one takes `r < 1 < R`: the outer arc runs just inside the
disc of radius `R`, the radial segments run along either side of the slit `[1, R)`, and the
inner arc lies on the circle the coefficient integral starts on. -/
theorem contourIntegral_keyholePath_eq_zero {r R r₂ R₂ δ : ℝ} {f : ℂ → E} (hr₂ : 0 ≤ r₂)
    (h₂r : r₂ < r) (hrR : r ≤ R) (hR₂ : R < R₂) (hδ : 0 < δ) (hδπ : δ < Real.pi)
    (hf : DifferentiableOn ℂ f (slitAnnulus r₂ R₂)) :
    contourIntegral (keyholePath r R δ) f = 0 := by
  have h0r : 0 < r := lt_of_le_of_lt hr₂ h₂r
  have hαβ : δ ≤ 2 * Real.pi - δ := by linarith
  obtain ⟨n, hn3, hcos⟩ := exists_fine_subdivision h₂r
  have hn : 0 < n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn3R : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  -- the half-width of a sub-sector
  have hhwle : (Real.pi - δ) / n ≤ Real.pi / n := by
    gcongr
    linarith
  have hhw0 : 0 ≤ (Real.pi - δ) / n := by positivity
  have hhwsmall : (Real.pi - δ) / n ≤ Real.pi / 3 := by
    rw [div_le_div_iff₀ hnR (by norm_num : (0:ℝ) < 3)]
    nlinarith [Real.pi_pos]
  have hcos' : r₂ < r * Real.cos ((Real.pi - δ) / n) := by
    have hmono : Real.cos (Real.pi / n) ≤ Real.cos ((Real.pi - δ) / n) := by
      refine Real.cos_le_cos_of_nonneg_of_le_pi hhw0 ?_ hhwle
      rw [div_le_iff₀ hnR]; nlinarith [Real.pi_pos]
    nlinarith [hcos, h0r, hmono]
  -- the whole sector lies in the slit annulus
  have hVmem : ∀ ρ ∈ Icc r R, ∀ φ ∈ Icc δ (2 * Real.pi - δ),
      circleMap 0 ρ φ ∈ slitAnnulus r₂ R₂ := fun ρ hρ φ hφ ↦
    circleMap_mem_slitAnnulus hr₂ (lt_of_lt_of_le h₂r hρ.1) (lt_of_le_of_lt hρ.2 hR₂) hδ
      hφ.1 hφ.2
  -- each sub-sector lies in its convex neighbourhood
  have hmem := circleMap_mem_keyholeNbhd hn hr₂ h0r hR₂ hδ hδπ hhwsmall hcos'
  -- the telescoping identity
  have hmain := contourIntegral_arc_sub_arc (c := (0 : ℂ)) (r := r) (R := R) (f := f) hn hrR hαβ
    (keyholeNbhd r₂ R₂ δ n) (fun k ↦ convex_keyholeNbhd _ _ _ _ _)
    (fun k ↦ isOpen_keyholeNbhd _ _ _ _ _)
    (fun k ↦ hf.mono (keyholeNbhd_subset _ _ _ _ _)) hmem
  -- decompose the keyhole contour and cancel
  have hdec := contourIntegral_sectorPath (c := (0 : ℂ)) (f := f) hrR hαβ hf.continuousOn hVmem
  have hrev : contourIntegral (Path.segment (circleMap 0 r δ) (circleMap 0 R δ)) f
      = -contourIntegral (Path.segment (circleMap 0 R δ) (circleMap 0 r δ)) f := by
    rw [← Path.segment_symm, contourIntegral_symm]
  rw [keyholePath, hdec, hrev]
  rw [sub_eq_iff_eq_add] at hmain
  rw [hmain]
  abel

end Complex
