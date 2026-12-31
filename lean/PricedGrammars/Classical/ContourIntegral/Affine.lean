/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.ContourIntegral.Keyhole


/-!
# Contour integrals under an affine change of variables, and the general keyhole

The contours of `PricedGrammars.Classical.ContourIntegral.Keyhole` and
`PricedGrammars.Classical.ContourIntegral.Hankel` are concrete: centre `0`, slit along
`[1, ∞)`. Every other centre and direction is an affine image, and a contour integral transforms
under `z ↦ a z + b` by the substitution rule

`∫_{a·γ + b} f(z) dz = ∫_γ a · f(a z + b) dz`.

This file proves that rule (`Complex.contourIntegral_comp_affine`) and uses it to transport the
keyhole theorem to an arbitrary centre `c` and direction `u`, the slit being the ray from `c + u`
in the direction `u` (`Complex.slitRayFrom_eq`).

## Main definitions

* `Complex.slitRayFrom c u`, `Complex.slitAnnulusFrom c u r₂ R₂` — the slit and the slit annulus
  at a general centre and direction, as images of `Complex.slitRay` and `Complex.slitAnnulus` of
  `PricedGrammars.Classical.ContourIntegral.Keyhole` under `z ↦ u z + c`.
* `Complex.keyholePathFrom c u r R δ` — the keyhole contour there, the image of
  `Complex.keyholePath` of `PricedGrammars.Classical.ContourIntegral.Keyhole`.

## Main results

* `Complex.contourIntegral_comp_affine` — the substitution rule, for every path `γ` and every
  `a b : ℂ`, with no regularity hypothesis on `γ` or `f`.
* `Complex.velocity_map_affine`, `Complex.isPwC1_map_affine` — the image path's velocity is `a`
  times the velocity, and piecewise `C¹` paths map to piecewise `C¹` paths.
* `Complex.slitRayFrom_eq` — `slitRayFrom c u = {c + t u : t ≥ 1}`: the ray starts at `c + u`.
* `Complex.contourIntegral_keyholePathFrom_eq_zero` — for `0 ≤ r₂ < r ≤ R < R₂`, `0 < δ < π` and
  `f` complex-differentiable on `slitAnnulusFrom c u r₂ R₂`, the integral over
  `keyholePathFrom c u r R δ` is `0`.

## Modeling decisions

* `contourIntegral γ f` is `∫₀¹ γ'(t) • f(γ(t)) dt` with `γ'` the one-sided derivative of the
  extended path on `[0, 1]`; it is meaningful when `γ` is piecewise `C¹`. The substitution rule
  is an identity between these defining integrals, which is why it needs no hypothesis.
* `derivWithin_affine_comp` holds without differentiability because Mathlib's `derivWithin` is
  `0` at points of non-differentiability, and `a g + b` is differentiable exactly where `g` is
  (for `a ≠ 0`).
* The general slit, slit annulus and keyhole are defined as affine images of the concrete ones
  rather than by new formulas; the radii `r₂, r, R, R₂` are those of the concrete picture (the
  image annulus has radii scaled by `‖u‖`).

## Scope

* The general keyhole theorem has no `u ≠ 0` hypothesis; at `u = 0` the contour is constant and
  the statement is trivial, so it is informative only for `u ≠ 0`.
* Only affine maps `z ↦ a z + b` are treated; no general conformal change of variables is
  proved here.
* The keyhole theorem is a vanishing statement (Cauchy's theorem for that contour); limits as the
  radii or the angle shrink are not taken here.

## References

* L. V. Ahlfors, *Complex Analysis*, 3rd ed., Chapter 4 §1.

## Tags

affine map, change of variables, contour integral, keyhole

-/

@[expose] public section

open Set MeasureTheory Metric
open scoped Topology

noncomputable section

namespace Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-! ### Pushing a path forward along an affine map -/

/-- The affine map `z ↦ a z + b` is continuous. -/
theorem continuous_affine (a b : ℂ) : Continuous fun z : ℂ ↦ a * z + b := by fun_prop

/-- The extension of an affine image of a path is the affine image of its extension. -/
theorem eqOn_extend_map_affine {x y : ℂ} (γ : Path x y) (a b : ℂ) :
    EqOn (γ.map (continuous_affine a b)).extend (fun s : ℝ ↦ a * γ.extend s + b) univ :=
  fun _ _ ↦ rfl

omit [CompleteSpace E] in
/-- An affine image of a `C¹` path is `C¹`. -/
theorem isC1_map_affine {x y : ℂ} {γ : Path x y} (hγ : γ.IsC1) (a b : ℂ) :
    (γ.map (continuous_affine a b)).IsC1 := by
  refine ContDiffOn.congr (f := fun s : ℝ ↦ a * γ.extend s + b) ?_
    ((eqOn_extend_map_affine γ a b).mono (subset_univ _))
  exact ((contDiff_const.mul contDiff_id).comp_contDiffOn hγ).add contDiffOn_const

/-- An affine image of a piecewise `C¹` path is piecewise `C¹`. -/
theorem isPwC1_map_affine (a b : ℂ) :
    ∀ {x y : ℂ} {γ : Path x y}, γ.IsPwC1 → (γ.map (continuous_affine a b)).IsPwC1 := by
  intro x y γ hγ
  induction hγ with
  | of_isC1 h => exact (isC1_map_affine h a b).isPwC1
  | @trans x y z γ₁ γ₂ _ _ ih₁ ih₂ =>
      rw [Path.map_trans]
      exact ih₁.trans ih₂

/-- **The derivative of an affine composition, without a differentiability hypothesis.** None is
needed: where `g` fails to be differentiable so does `a g + b` (for `a ≠ 0`), and both sides
are then `0`; for `a = 0` both sides are `0` as well. -/
theorem derivWithin_affine_comp (a b : ℂ) (g : ℝ → ℂ) (s : Set ℝ) (t : ℝ) :
    derivWithin (fun r ↦ a * g r + b) s t = a * derivWithin g s t := by
  by_cases hd : DifferentiableWithinAt ℝ g s t
  · rw [derivWithin_add_const, derivWithin_const_mul a hd]
  · rcases eq_or_ne a 0 with rfl | ha
    · simp
    · rw [derivWithin_zero_of_not_differentiableWithinAt hd, mul_zero,
        derivWithin_zero_of_not_differentiableWithinAt]
      intro hcon
      refine hd ?_
      have hinv : DifferentiableWithinAt ℝ (fun r ↦ a⁻¹ * (a * g r + b - b)) s t :=
        (hcon.sub_const b).const_mul a⁻¹
      have heq : (fun r ↦ a⁻¹ * (a * g r + b - b)) = g := by
        funext r
        rw [add_sub_cancel_right, inv_mul_cancel_left₀ ha]
      rwa [heq] at hinv

/-- The velocity of an affine image of a path is `a` times the velocity; no smoothness is assumed.
-/
theorem velocity_map_affine {x y : ℂ} (γ : Path x y) (a b : ℂ) (t : ℝ) :
    (γ.map (continuous_affine a b)).velocity t = a * γ.velocity t := by
  have hall : ∀ s : ℝ, (γ.map (continuous_affine a b)).extend s = a * γ.extend s + b :=
    fun _ ↦ rfl
  rw [Path.velocity_def, derivWithin_congr (fun s _ ↦ hall s) (hall t),
    derivWithin_affine_comp, ← Path.velocity_def]

/-! ### The substitution rule -/

omit [CompleteSpace E] in
/-- **The substitution rule.** Pushing a path forward along `z ↦ a z + b` multiplies the
integrand by `a` and precomposes it with the map. No hypothesis on the path is needed: the
identity is between the two defining interval integrals. -/
theorem contourIntegral_comp_affine {x y : ℂ} (γ : Path x y) (a b : ℂ) (f : ℂ → E) :
    contourIntegral (γ.map (continuous_affine a b)) f
      = contourIntegral γ (fun z ↦ a • f (a * z + b)) := by
  rw [contourIntegral_eq, contourIntegral_eq]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [velocity_map_affine γ a b t]
  change (a * γ.velocity t) • f (a * γ.extend t + b)
    = γ.velocity t • (a • f (a * γ.extend t + b))
  rw [mul_comm, mul_smul]

/-! ### The general slit and the general keyhole -/

/-- The slit is the image of `[1, ∞) ⊆ ℝ` in `ℂ`. -/
theorem slitRay_eq : slitRay = (fun t : ℝ ↦ (t : ℂ)) '' Ici 1 := by
  ext z
  constructor
  · rintro ⟨him, hre⟩
    refine ⟨z.re, hre, ?_⟩
    apply Complex.ext <;> simp [him]
  · rintro ⟨t, ht, rfl⟩
    exact ⟨by simp, by simpa using ht⟩

/-- The slit at a general centre and direction: the affine image of `slitRay`. -/
def slitRayFrom (c u : ℂ) : Set ℂ := (fun z ↦ u * z + c) '' slitRay

/-- **The ray's parametrisation.** `slitRayFrom c u` is the ray `{c + t u : t ≥ 1}` — it *starts*
at `c + u` and runs off in the direction `u`. -/
theorem slitRayFrom_eq (c u : ℂ) :
    slitRayFrom c u = {z : ℂ | ∃ t : ℝ, 1 ≤ t ∧ z = c + (t : ℂ) * u} := by
  rw [slitRayFrom, slitRay_eq]
  ext z
  constructor
  · rintro ⟨w, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨t, ht, by ring⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨(t : ℂ), ⟨t, ht, rfl⟩, by ring⟩

/-- The slit annulus at a general centre and direction. -/
def slitAnnulusFrom (c u : ℂ) (r₂ R₂ : ℝ) : Set ℂ := (fun z ↦ u * z + c) '' slitAnnulus r₂ R₂

/-- The keyhole contour at a general centre and direction. -/
def keyholePathFrom (c u : ℂ) (r R δ : ℝ) :
    Path (u * circleMap 0 R δ + c) (u * circleMap 0 R δ + c) :=
  (keyholePath r R δ).map (continuous_affine u c)

/-- The general keyhole contour is a closed piecewise `C¹` path. -/
theorem isPwC1_keyholePathFrom (c u : ℂ) (r R δ : ℝ) : (keyholePathFrom c u r R δ).IsPwC1 :=
  isPwC1_map_affine u c (isPwC1_keyholePath r R δ)

/-- **The keyhole deformation at a general centre and direction.** Obtained from the concrete case
by the substitution `z ↦ u z + c`. The integral of `f` over `keyholePathFrom c u r R δ` vanishes.
Here `0 ≤ r₂ < r ≤ R < R₂`, `0 < δ < π` and `f` is holomorphic on `slitAnnulusFrom c u r₂ R₂`. -/
theorem contourIntegral_keyholePathFrom_eq_zero {c u : ℂ} {r R r₂ R₂ δ : ℝ} {f : ℂ → E}
    (hr₂ : 0 ≤ r₂) (h₂r : r₂ < r) (hrR : r ≤ R) (hR₂ : R < R₂) (hδ : 0 < δ)
    (hδπ : δ < Real.pi) (hf : DifferentiableOn ℂ f (slitAnnulusFrom c u r₂ R₂)) :
    contourIntegral (keyholePathFrom c u r R δ) f = 0 := by
  rw [keyholePathFrom, contourIntegral_comp_affine]
  refine contourIntegral_keyholePath_eq_zero hr₂ h₂r hrR hR₂ hδ hδπ ?_
  intro z hz
  have hmaps : MapsTo (fun w : ℂ ↦ u * w + c) (slitAnnulus r₂ R₂) (slitAnnulusFrom c u r₂ R₂) :=
    fun w hw ↦ ⟨w, hw, rfl⟩
  have h1 : DifferentiableWithinAt ℂ f (slitAnnulusFrom c u r₂ R₂) (u * z + c) := hf _ (hmaps hz)
  have h2 : DifferentiableWithinAt ℂ (fun w : ℂ ↦ u * w + c) (slitAnnulus r₂ R₂) z :=
    ((differentiableAt_id.const_mul u).add_const c).differentiableWithinAt
  exact ((h1.comp z h2 hmaps).const_smul u)

end Complex
