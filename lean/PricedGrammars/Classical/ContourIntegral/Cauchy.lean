/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Topology.Homotopy.Affine
public import PricedGrammars.Classical.ContourIntegral.Integral
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import PricedGrammars.Classical.ContourIntegral.FTC

/-!
# Cauchy's theorem for contour integrals

A holomorphic function integrates to zero around every closed piecewise `C¹` path in an open
**convex** set, and more generally in an open **star-shaped** set. The convex case is the
fundamental theorem of `PricedGrammars.Classical.ContourIntegral.FTC` applied to the
primitive given by Mathlib's Poincaré lemma `Convex.exists_forall_hasDerivWithinAt`. The
star-shaped case obtains the primitive `z ↦ ∫_{[p,z]} f` from the additivity of segment
integrals over the *triangle* spanned by the star centre and a short segment, which is convex
even when the ambient set is not.

The deformation of one circle onto a concentric one and Cauchy's integral formula are Mathlib's
`circleIntegral` results transported along `Complex.contourIntegral_circle`.

## Main results

* `Complex.isExactOn_of_convex` — a function complex-differentiable on an open convex set has a
  primitive there.
* `Complex.contourIntegral_eq_zero_of_convex` — **Cauchy's theorem** on an open convex set, for
  closed piecewise `C¹` paths inside it.
* `Complex.contourIntegral_eq_contourIntegral_of_convex` — path independence on an open convex
  set, for piecewise `C¹` paths inside it with the same endpoints.
* `Complex.isExactOn_of_starConvex`, `Complex.contourIntegral_eq_zero_of_starConvex` — the
  same on an open set star-shaped about some point.
* `Complex.contourIntegral_eq_zero_of_ball` — the disc case.
* `Complex.contourIntegral_circle_eq_of_annulus` — for `0 < r ≤ R`, `f` continuous on the closed
  annulus and complex-differentiable on the open annulus, the circles of radii `R` and `r` about
  the same centre carry the same integral.
* `Complex.contourIntegral_circle_sub_inv_smul` — Cauchy's integral formula, in contour form,
  for `f` complex-differentiable on the closed disc and `w` in the open disc.

## Modeling decisions

* "Holomorphic on `s`" is `DifferentiableOn ℂ f s` together with `IsOpen s`; functions take
  values in a complete complex normed space `E`.
* `Complex.IsExactOn f s` (a primitive `F` with `HasDerivAt F (f z) z` on `s`) is the bridge:
  each Cauchy theorem here is the statement that a primitive exists, followed by the
  fundamental theorem for piecewise `C¹` paths.
* `contourIntegral_segment_add_of_range_subset` takes as hypothesis that the triangle swept by
  the affine homotopy from `[p, z]` to `[p, w]` lies in `s`, in place of convexity of `s`; this
  is the form the star-shaped case needs.
* Paths are Mathlib `Path`s with the piecewise `C¹` predicate `Path.IsPwC1` of this library;
  circles are `Path.circle c R`.

## Scope

* Only convex and star-shaped domains are covered; Cauchy's theorem for general simply connected
  domains or for null-homotopic paths is not proved here.
* The circle deformation and the integral formula are for circles only. No witness that
  holomorphy on the whole annulus cannot be dropped from the deformation is stated here.

## References

* L. V. Ahlfors, *Complex Analysis*, 3rd ed., Chapter 4 §§1–4.
* J. B. Conway, *Functions of One Complex Variable I*, Chapter IV §§2, 5.

## Tags

Cauchy's theorem, contour integral, star-shaped, primitive

-/

@[expose] public section

open Set MeasureTheory Metric AffineMap
open scoped Topology

noncomputable section

namespace Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable {a b c : ℂ} {f : ℂ → E}

/-! ### The convex case -/

/-- **A holomorphic function on an open convex set has a primitive there.**

This is Mathlib's Poincaré lemma `Convex.exists_forall_hasDerivWithinAt` upgraded from
`HasDerivWithinAt` to `HasDerivAt` using openness, i.e. restated as `Complex.IsExactOn`. -/
theorem isExactOn_of_convex {s : Set ℂ} (hs : Convex ℝ s) (hso : IsOpen s)
    (hf : DifferentiableOn ℂ f s) : IsExactOn f s := by
  obtain ⟨g, hg⟩ := hs.exists_forall_hasDerivWithinAt hf
  exact ⟨g, fun z hz ↦ (hg z hz).hasDerivAt (hso.mem_nhds hz)⟩

/-- **Cauchy's theorem on an open convex set.** A holomorphic function integrates to zero
around every closed piecewise `C¹` path contained in an open convex set. -/
theorem contourIntegral_eq_zero_of_convex {s : Set ℂ} {γ : Path a a} (hs : Convex ℝ s)
    (hso : IsOpen s) (hf : DifferentiableOn ℂ f s) (hγ : γ.IsPwC1) (hγs : ∀ t, γ t ∈ s) :
    contourIntegral γ f = 0 :=
  contourIntegral_eq_zero_of_isExactOn hf.continuousOn (isExactOn_of_convex hs hso hf) hγ hγs

/-- **Cauchy's theorem on a disc.** A function holomorphic on an open disc integrates to zero around
every closed piecewise `C¹` path in the disc. -/
theorem contourIntegral_eq_zero_of_ball {p : ℂ} {r : ℝ} {γ : Path a a}
    (hf : DifferentiableOn ℂ f (ball p r)) (hγ : γ.IsPwC1) (hγs : ∀ t, γ t ∈ ball p r) :
    contourIntegral γ f = 0 :=
  contourIntegral_eq_zero_of_convex (convex_ball p r) isOpen_ball hf hγ hγs

/-- The contour integral of a holomorphic function between two points of an open convex set is
independent of the piecewise `C¹` path joining them, as long as the path stays in the set. -/
theorem contourIntegral_eq_contourIntegral_of_convex {s : Set ℂ} {γ δ : Path a b}
    (hs : Convex ℝ s) (hso : IsOpen s) (hf : DifferentiableOn ℂ f s) (hγ : γ.IsPwC1)
    (hδ : δ.IsPwC1) (hγs : ∀ t, γ t ∈ s) (hδs : ∀ t, δ t ∈ s) :
    contourIntegral γ f = contourIntegral δ f := by
  obtain ⟨F, hF⟩ := isExactOn_of_convex hs hso hf
  rw [contourIntegral_eq_sub hf.continuousOn hF hγ hγs,
    contourIntegral_eq_sub hf.continuousOn hF hδ hδs]

/-! ### The star-shaped case -/

/-- The affine homotopy between the segments `[p, z]` and `[p, w]` sweeps out the triangle
with vertices `p`, `z`, `w`: at parameters `(u, t)` its value is the point of `[p, y]` at
time `t`, where `y` is the point of `[z, w]` at time `u`. -/
theorem lineMap_lineMap_lineMap (p z w : ℂ) (u t : ℝ) :
    lineMap (lineMap p z t) (lineMap p w t) u = lineMap p (lineMap z w u : ℂ) t := by
  simp only [lineMap_apply_module]
  module

omit [CompleteSpace E] in
/-- `∫_{[p,z]} f + ∫_{[z,w]} f = ∫_{[p,w]} f` whenever the triangle swept out by the affine
homotopy from `[p, z]` to `[p, w]` lies inside an open set on which `f` is holomorphic.

Compare Mathlib's `Convex.curveIntegral_segment_add_eq_of_hasFDerivWithinAt_symmetric`, which
assumes the ambient set convex; here the hypothesis is only that the triangle lies inside, which
is what the star-shaped case can supply. -/
theorem contourIntegral_segment_add_of_range_subset {s : Set ℂ} {p z w : ℂ} (hso : IsOpen s)
    (hf : DifferentiableOn ℂ f s)
    (hsub : range (ContinuousMap.Homotopy.affine (Path.segment p z : C(unitInterval, ℂ))
      (Path.segment p w : C(unitInterval, ℂ))) ⊆ s) :
    contourIntegral (Path.segment p z) f + contourIntegral (Path.segment z w) f
      = contourIntegral (Path.segment p w) f := by
  set φ := ContinuousMap.Homotopy.affine (Path.segment p z : C(unitInterval, ℂ))
    (Path.segment p w : C(unitInterval, ℂ)) with hφ
  set ω : ℂ → ℂ →L[ℂ] E := contourForm f with hωdef
  set dω : ℂ → ℂ →L[ℝ] ℂ →L[ℂ] E := fun x ↦
    (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
      (ContinuousLinearMap.smulRightL ℂ ℂ E 1 (deriv f x))).restrictScalars ℝ with hdωdef
  have hωs : ∀ x ∈ s, HasFDerivWithinAt ω (dω x) s x := by
    intro x hx
    have hd : HasDerivAt f (deriv f x) x := (hf.differentiableAt (hso.mem_nhds hx)).hasDerivAt
    have h2 : HasDerivAt ω (ContinuousLinearMap.smulRightL ℂ ℂ E 1 (deriv f x)) x :=
      (ContinuousLinearMap.smulRightL ℂ ℂ E 1).hasFDerivAt.comp_hasDerivAt x hd
    exact (h2.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have hval : ∀ x u v : ℂ, dω x u v = u • v • deriv f x := by
    intro x u v
    simp [hdωdef]
  have := φ.curveIntegral_add_curveIntegral_eq_of_hasFDerivWithinAt (t := range φ) (ω := ω)
    (dω := dω) ?_ ?_ ?_ ?_ ?_
  · have h1 : ((Path.segment p z : C(unitInterval, ℂ)) 1) = z := by simp
    have h1' : ((Path.segment p w : C(unitInterval, ℂ)) 1) = w := by simp
    have h0 : ((Path.segment p z : C(unitInterval, ℂ)) 0) = p := by simp
    have h0' : ((Path.segment p w : C(unitInterval, ℂ)) 0) = p := by simp
    have e1 : (∫ᶜ x in φ.evalAt 1, ω x) = curveIntegral ω (Path.segment z w) := by
      rw [hφ, ContinuousMap.Homotopy.evalAt_affine, ← Path.cast_segment h1 h1', curveIntegral_cast]
    have e0 : (∫ᶜ x in φ.evalAt 0, ω x) = 0 := by
      rw [hφ, ContinuousMap.Homotopy.evalAt_affine, ← Path.cast_segment h0 h0', curveIntegral_cast,
        Path.segment_same, curveIntegral_refl]
    rw [e1, e0, add_zero] at this
    simpa only [contourIntegral, hωdef] using this
  · intros
    apply mem_range_self
  · exact fun x hx ↦ (hωs x (hsub hx)).mono hsub
  · rw [(isCompact_range <| map_continuous _).isClosed.closure_eq]
    exact fun x hx ↦ (hωs x (hsub hx)).continuousWithinAt.mono hsub
  · intro x _ u _ v _
    rw [hval, hval, smul_comm]
  · have heq : EqOn (fun x : ℝ × ℝ ↦ Set.IccExtend zero_le_one (φ.extend x.1) x.2)
        (fun x ↦ lineMap (lineMap p z x.2) (lineMap p w x.2) x.1) (Icc 0 1) := by
      rw [Icc_prod_eq]
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      lift x to unitInterval using hx
      lift y to unitInterval using hy
      simp [φ]
    exact .congr (by fun_prop) heq

/-- **A holomorphic function on an open star-shaped set has a primitive there.**

The primitive is `z ↦ ∫_{[p,z]} f`, with `p` the star centre. The
identity `∫_{[p,z]} f + ∫_{[z,w]} f = ∫_{[p,w]} f`, which is what makes `z ↦ ∫_{[p,z]} f` a
primitive, only needs the *triangle* `p z w` to lie in the set — and for `w` close enough to
`z` the segment `[z, w]` lies in the set, hence so does the whole triangle, by star-shapedness
about `p`. -/
theorem isExactOn_of_starConvex {s : Set ℂ} {p : ℂ} (hs : StarConvex ℝ p s) (hso : IsOpen s)
    (hf : DifferentiableOn ℂ f s) : IsExactOn f s := by
  refine ⟨fun z ↦ contourIntegral (Path.segment p z) f, fun z hz ↦ ?_⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hso z hz
  have key : ∀ w ∈ ball z ρ, contourIntegral (Path.segment p w) f
      = contourIntegral (Path.segment p z) f + contourIntegral (Path.segment z w) f := by
    intro w hw
    have hseg : segment ℝ z w ⊆ s :=
      subset_trans ((convex_ball z ρ).segment_subset (mem_ball_self hρ) hw) hball
    refine (contourIntegral_segment_add_of_range_subset hso hf ?_).symm
    rw [range_subset_iff]
    rintro ⟨u, t⟩
    have hval : (ContinuousMap.Homotopy.affine (Path.segment p z : C(unitInterval, ℂ))
        (Path.segment p w : C(unitInterval, ℂ))) (u, t)
        = lineMap (lineMap p z (t : ℝ)) (lineMap p w (t : ℝ)) (u : ℝ) := rfl
    have hy : (lineMap z w (u : ℝ) : ℂ) ∈ segment ℝ z w := by
      rw [lineMap_apply_module]
      exact ⟨1 - (u : ℝ), (u : ℝ), by linarith [u.2.2], u.2.1, by ring, rfl⟩
    rw [hval, lineMap_lineMap_lineMap, lineMap_apply_module]
    exact hs (hseg hy) (by linarith [t.2.2]) t.2.1 (by ring)
  have hcst : HasDerivAt (fun w ↦ contourIntegral (Path.segment z w) f) (f z) z := by
    have hconv : Convex ℝ (ball z ρ) := convex_ball z ρ
    have hcont : ContinuousOn (contourForm f) (ball z ρ) :=
      (ContinuousLinearMap.smulRightL ℂ ℂ E 1).continuous.comp_continuousOn
        (hf.continuousOn.mono hball)
    have h := HasFDerivWithinAt.curveIntegral_segment_source hconv hcont (mem_ball_self hρ)
    have h2 : HasFDerivAt (fun w ↦ contourIntegral (Path.segment z w) f) (contourForm f z) z :=
      h.hasFDerivAt (Metric.ball_mem_nhds z hρ)
    simpa using h2.hasDerivAt
  have hfinal : HasDerivAt (fun w ↦ contourIntegral (Path.segment p z) f
      + contourIntegral (Path.segment z w) f) (f z) z := by
    simpa using hcst.const_add (contourIntegral (Path.segment p z) f)
  exact hfinal.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds z hρ) key)

/-- **Cauchy's theorem on an open star-shaped set.** A holomorphic function integrates to zero
around every closed piecewise `C¹` path contained in an open star-shaped set. -/
theorem contourIntegral_eq_zero_of_starConvex {s : Set ℂ} {p : ℂ} {γ : Path a a}
    (hs : StarConvex ℝ p s) (hso : IsOpen s) (hf : DifferentiableOn ℂ f s) (hγ : γ.IsPwC1)
    (hγs : ∀ t, γ t ∈ s) : contourIntegral γ f = 0 :=
  contourIntegral_eq_zero_of_isExactOn hf.continuousOn (isExactOn_of_starConvex hs hso hf) hγ hγs

/-! ### Deformation of a circle -/

omit [CompleteSpace E] in
/-- **Deformation of one circle onto a concentric one.** If `f` is continuous on the closed annulus
`r ≤ ‖z − c‖ ≤ R` with `0 < r ≤ R` and holomorphic in its interior, the two circles carry the same
contour integral. This is Mathlib's Cauchy–Goursat theorem for an annulus, transported to
`Complex.contourIntegral` along `Complex.contourIntegral_circle`. -/
theorem contourIntegral_circle_eq_of_annulus {c : ℂ} {r R : ℝ} (h0 : 0 < r) (hle : r ≤ R)
    (hc : ContinuousOn f (closedBall c R \ ball c r))
    (hd : ∀ z ∈ ball c R \ closedBall c r, DifferentiableAt ℂ f z) :
    contourIntegral (Path.circle c R) f = contourIntegral (Path.circle c r) f := by
  rw [contourIntegral_circle, contourIntegral_circle]
  exact circleIntegral_eq_of_differentiable_on_annulus_off_countable h0 hle countable_empty hc
    fun z hz ↦ hd z hz.1

/-! ### Cauchy's integral formula -/

/-- **Cauchy's integral formula**, in contour form: if `f` is holomorphic on the closed disc
of centre `c` and radius `R`, then for `w` in the open disc

`∫_{|z − c| = R} (z − w)⁻¹ f(z) dz = 2πi · f(w)`. -/
theorem contourIntegral_circle_sub_inv_smul {c w : ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f (closedBall c R)) (hw : w ∈ ball c R) :
    contourIntegral (Path.circle c R) (fun z ↦ (z - w)⁻¹ • f z)
      = (2 * Real.pi * Complex.I) • f w := by
  rw [contourIntegral_circle]
  exact hf.circleIntegral_sub_inv_smul hw

end Complex
